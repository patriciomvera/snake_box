import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2394460 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1360113478899417126) (lf 15571148966) (lf 141838208024582)) (node (lf 113811198713999) (lf 8120639543) (lf 66527500640313) (lf 113811198713999)) (node (lf 101715631349911) (lf 6241755211) (lf 3473729) (lf 101715631349911)) (node (lf 1008894837821505688) (lf 14832804051) (lf 136349106503696) (lf 1008894837821505688))) (node (node (lf 11208351879) (lf 7583703085) (lf 136905372803273) (lf 11208351879)) (node (lf 7674566190327676371080) (lf 4094074909) (lf 16443482301) (lf 7674566190327676371080)) (node (lf 86871821664394) (lf 113813078204559) (lf 3490139) (lf 86871821664394)) (node (lf 127005338443943) (lf 66526963769417) (lf 1294366) (lf 127005338443943))) (node (node (lf 10403029131) (lf 1080961228892078224) (lf 132507057627309) (lf 10403029131)) (node (lf 14161436819) (lf 1630279) (lf 3482023) (lf 14161436819)) (node (lf 87971601760398) (lf 53331750395921) (lf 3309933) (lf 87971601760398)) (node (lf 12416589993) (lf 15101305045) (lf 1835104) (lf 12416589993))) (node (node (lf 918828891648401546) (lf 16443187381) (lf 132506990739632) (lf 918828891648401546)) (node (lf 100615582834835) (lf 7047094345) (lf 3326245) (lf 100615582834835)) (node (lf 6509830173) (lf 123709085524113) (lf 3383707) (lf 6509830173)) (node (lf 4094009387) (lf 106390194929471084095537184) (lf 4094009387) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 96218744414351) (lf 62129454243913) (lf 9799024774)) (node (lf 96217938911367) (lf 8120639529) (lf 136905641238713) (lf 96217938911367)) (node (lf 828746454143238280) (lf 14832738507) (lf 3195205) (lf 828746454143238280)) (node (lf 160532187676712) (lf 14832803989) (lf 1245208) (lf 160532187676712))) (node (node (lf 13356032135) (lf 91882494582086001678942224) (lf 1117024664621220008) (lf 13356032135)) (node (lf 1204243) (lf 12684992669) (lf 8658034801) (lf 1204243)) (node (lf 8117414157133615939724) (lf 114363102445710) (lf 3490145) (lf 8117414157133615939724)) (node (lf 127005338427527) (lf 1558297154291384394) (lf 131951999451166) (lf 127005338427527))) (node (node (lf 11476787339) (lf 100617462112403) (lf 62129722695729) (lf 11476787339)) (node (lf 117110136316053) (lf 13893181639) (lf 3293449) (lf 117110136316053)) (node (lf 18144022470673) (lf 132505178595533) (lf 3482023) (lf 18144022470673)) (node (lf 15637881001) (lf 15101304989) (lf 123159127523406) (lf 15637881001))) (node (node (lf 43433863553039) (lf 1396146674501828646) (lf 203417436569682) (lf 43433863553039)) (node (lf 10671562903) (lf 15638012103) (lf 3309867) (lf 10671562903)) (node (lf 6509830161) (lf 8855378520966094717072) (lf 3506559) (lf 6509830161)) (node (lf 7315365933) (lf 15101296848) (lf 7315365933) (lf 7315365933)))) (node (node (node (lf 2617368583) (lf 96768768655502) (lf 66528037642313) (lf 2617368583)) (node (lf 6420178585566483398790) (lf 136901614297257) (lf 136905574121656) (lf 6420178585566483398790)) (node (lf 1946378251) (lf 14027432077) (lf 3342661) (lf 1946378251)) (node (lf 12081004712) (lf 1720518) (lf 136349643374616) (lf 12081004712))) (node (node (lf 900812294115631238) (lf 132503030849705) (lf 199018852991018) (lf 900812294115631238)) (node (lf 10134659219) (lf 1441222253529727008) (lf 1056881) (lf 10134659219)) (node (lf 17044242358287) (lf 62127843434573) (lf 3424615) (lf 17044242358287)) (node (lf 1035927981128999046) (lf 1810525) (lf 131953073193006) (lf 1035927981128999046))) (node (node (lf 13624500363) (lf 7852171315) (lf 13577380161132188991536) (lf 13624500363)) (node (lf 1237015) (lf 15503843527) (lf 3408159) (lf 1237015)) (node (lf 2214846489) (lf 114912858284177) (lf 3252619) (lf 2214846489)) (node (lf 3154468875) (lf 794719) (lf 126458870415456) (lf 3154468875))) (node (node (lf 43433863667727) (lf 101167352135846) (lf 8121131093) (lf 43433863667727)) (node (lf 10671546515) (lf 1663051) (lf 3211569) (lf 10671546515)) (node (lf 88521357598865) (lf 679955) (lf 86871082516496) (lf 88521357598865)) (node (lf 12685025453) (lf 1892455) (lf 12685025453) (lf 12685025453)))) (node (node (node (lf 4765048839) (lf 3288719401) (lf 132506789404873) (lf 4765048839)) (node (lf 82209907429036952849072136) (lf 833265998702641304) (lf 2007261) (lf 82209907429036952849072136)) (node (lf 87421711769739) (lf 12322848423588720623630) (lf 3457359) (lf 87421711769739)) (node (lf 56628540203047) (lf 1622166) (lf 123155772080156) (lf 56628540203047))) (node (node (lf 2885902347) (lf 797232803100295312) (lf 7584194605) (lf 2885902347)) (node (lf 12013723795) (lf 1679561) (lf 3293443) (lf 12013723795)) (node (lf 10551960966121102950414) (lf 62128917192783) (lf 3441003) (lf 10551960966121102950414)) (node (lf 7046897705) (lf 6241820701) (lf 126456051843126) (lf 7046897705))) (node (node (lf 112710479126669) (lf 12148170901) (lf 132507057856689) (lf 112710479126669)) (node (lf 30238247673863) (lf 1646665) (lf 3178789) (lf 30238247673863)) (node (lf 6509830175) (lf 132506252353741) (lf 3187075) (lf 6509830175)) (node (lf 11544125578) (lf 6375989279) (lf 136354877866086) (lf 11544125578))) (node (node (lf 87420906365063) (lf 1515577) (lf 16712114357) (lf 87420906365063)) (node (lf 12282224791) (lf 614411) (lf 3277117) (lf 12282224791)) (node (lf 123705863938201) (lf 6241820755) (lf 113259361976336) (lf 123705863938201)) (node (lf 8707709976289488486540) (lf 1612345848116068390) (lf 8707709976289488486540) (lf 8707709976289488486540))))) (node (node (node (node (lf 1138823) (lf 1360113478899417102) (lf 15503769766) (lf 1138823)) (node (lf 96217938911371) (lf 3825639449) (lf 13872528070710125199448) (lf 96217938911371)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3522881) (lf 6789122479188201341064)) (node (lf 1008894837821505680) (lf 16443416787) (lf 85772107743256) (lf 1008894837821505680))) (node (node (lf 13355835527) (lf 3288670225) (lf 136905372803241) (lf 13355835527)) (node (lf 7674638247921714299016) (lf 4094009373) (lf 134156258083004) (lf 7674638247921714299016)) (node (lf 1286173) (lf 114363102478534) (lf 3318163) (lf 1286173)) (node (lf 127005875314855) (lf 53332287234073) (lf 113260301500446) (lf 127005875314855))) (node (node (lf 11476770955) (lf 1466419) (lf 131957301805228) (lf 11476770955)) (node (lf 1220629) (lf 56630151012359) (lf 3514795) (lf 1220629)) (node (lf 87421510402190) (lf 62128917192777) (lf 3285391) (lf 87421510402190)) (node (lf 11879653513) (lf 123709890928797) (lf 1884262) (lf 11879653513))) (node (node (lf 1171471) (lf 1499191) (lf 132506990543024) (lf 1171471)) (node (lf 10268893331) (lf 7047159881) (lf 3211559) (lf 10268893331)) (node (lf 2214797329) (lf 132505178546321) (lf 3408255) (lf 2214797329)) (node (lf 3020251149) (lf 106390194929471084095471648) (lf 3020251149) (lf 3020251149)))) (node (node (node (lf 1105927) (lf 792729753094504590) (lf 62129454243881) (lf 1105927)) (node (lf 113810124955783) (lf 8120639513) (lf 16712106216) (lf 113810124955783)) (node (lf 828750302635278472) (lf 15906480331) (lf 3227973) (lf 828750302635278472)) (node (lf 1417385) (lf 16443416725) (lf 113259898847256) (lf 1417385))) (node (node (lf 9740205152083657170950) (lf 97318524526737) (lf 7315480619) (lf 9740205152083657170950)) (node (lf 1812127763) (lf 103915929829532) (lf 8658034785) (lf 1812127763)) (node (lf 8117414155484147122316) (lf 113813011087502) (lf 3514795) (lf 8117414155484147122316)) (node (lf 127005875298439) (lf 1558297154291384346) (lf 136350046027806) (lf 127005875298439))) (node (node (lf 13624270987) (lf 12081062034) (lf 62129722499121) (lf 13624270987)) (node (lf 117110136348821) (lf 127007486189767) (lf 3490065) (lf 117110136348821)) (node (lf 2214846493) (lf 114912858316945) (lf 3506545) (lf 2214846493)) (node (lf 15637749897) (lf 14832803997) (lf 126457662455886) (lf 15637749897))) (node (node (lf 43432789794827) (lf 1396146674501828630) (lf 203417436569650) (lf 43432789794827)) (node (lf 10268893319) (lf 15638077641) (lf 3457327) (lf 10268893319)) (node (lf 88521357631641) (lf 8855446076609772716176) (lf 3539327) (lf 88521357631641)) (node (lf 11879686315) (lf 15101296800) (lf 11879686315) (lf 11879686315)))) (node (node (node (lf 4764852231) (lf 96218677297294) (lf 13282196222757367775272) (lf 4764852231)) (node (lf 7600770206283894702214) (lf 136901614297241) (lf 16712007864) (lf 7600770206283894702214)) (node (lf 2080595987) (lf 8707854109071898132620) (lf 3211591) (lf 2080595987)) (node (lf 1368103) (lf 14094483606) (lf 86871887822876) (lf 1368103))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 199018181902378) (lf 900812294652502150)) (node (lf 10403094675) (lf 1441222253529661472) (lf 1056865) (lf 10403094675)) (node (lf 86441664234464075638292494) (lf 53331750412361) (lf 3457383) (lf 86441664234464075638292494)) (node (lf 1035927981531652230) (lf 6510321749) (lf 1490998) (lf 1035927981531652230))) (node (node (lf 86321394720907) (lf 4094107701) (lf 13577380161132188794928) (lf 86321394720907)) (node (lf 17044108140563) (lf 13893165191) (lf 3473695) (lf 17044108140563)) (node (lf 53328528793625) (lf 132506252353743) (lf 3375481) (lf 53328528793625)) (node (lf 1342097980676988938) (lf 6510338127) (lf 131956428636256) (lf 1342097980676988938))) (node (node (lf 87420906365067) (lf 101167352135830) (lf 8121131061) (lf 87420906365067)) (node (lf 12282159251) (lf 5302231115) (lf 3359031) (lf 12282159251)) (node (lf 123705863954585) (lf 14295916691) (lf 95667175669776) (lf 123705863954585)) (node (lf 11879686285) (lf 57731273252903) (lf 11879686285) (lf 11879686285)))) (node (node (node (lf 10134560903) (lf 3288719377) (lf 132506789404841) (lf 10134560903)) (node (lf 114908697059465) (lf 1116994424628740264) (lf 1941725) (lf 114908697059465)) (node (lf 86871888846994) (lf 12322848423588720590862) (lf 3490127) (lf 86871888846994)) (node (lf 56628003266567) (lf 14094483606) (lf 126454307012636) (lf 56628003266567))) (node (node (lf 5033385995) (lf 1080961229026328744) (lf 1639371844329504812) (lf 5033385995)) (node (lf 14161207443) (lf 1745097) (lf 3326211) (lf 14161207443)) (node (lf 88521357582479) (lf 53331750412305) (lf 3457387) (lf 88521357582479)) (node (lf 11879653543) (lf 6241755165) (lf 131953610063926) (lf 11879653543))) (node (node (lf 112711552868493) (lf 16443154611) (lf 132507057660081) (lf 112711552868493)) (node (lf 30238650327059) (lf 5973286983) (lf 3195173) (lf 30238650327059)) (node (lf 18143888220177) (lf 123709085556881) (lf 3219847) (lf 18143888220177)) (node (lf 11678343306) (lf 1843297) (lf 136355548954736) (lf 11678343306))) (node (node (lf 113809185431687) (lf 3825655861) (lf 16443416757) (lf 113809185431687)) (node (lf 12282159239) (lf 113813212455051) (lf 3350935) (lf 12282159239)) (node (lf 123705863938193) (lf 7852433491) (lf 123154966773776) (lf 123705863938193)) (node (lf 1433647) (lf 1612345298024710182) (lf 1433647) (lf 1433647))))) (node (node (node (node (lf 1204359) (lf 1360113478899384334) (lf 1908841) (lf 1204359)) (node (lf 113810124955787) (lf 8120639541) (lf 13872528070710125199416) (lf 113810124955787)) (node (lf 720660063086346376) (lf 7315628109) (lf 3547567) (lf 720660063086346376)) (node (lf 1008894837821472912) (lf 14295916693) (lf 86871619387416) (lf 1008894837821472912))) (node (node (lf 11208417415) (lf 7583703081) (lf 1080992019110232232) (lf 11208417415)) (node (lf 7674638256168252850316) (lf 1423171020843745308) (lf 1056863) (lf 7674638256168252850316)) (node (lf 8117288054694580748428) (lf 936862535504150670) (lf 3375457) (lf 8117288054694580748428)) (node (lf 100617059360903) (lf 66526963769369) (lf 123155906297886) (lf 100617059360903))) (node (node (lf 13624254603) (lf 3691421747) (lf 1974385) (lf 13624254603)) (node (lf 86321931657363) (lf 1468216364308684806) (lf 3547567) (lf 86321931657363)) (node (lf 1318945) (lf 62128917192721) (lf 3375473) (lf 1318945)) (node (lf 15637815465) (lf 15101305037) (lf 1966192) (lf 15637815465))) (node (node (lf 25840603766799) (lf 31339772796967) (lf 132506722107568) (lf 25840603766799)) (node (lf 87421443301511) (lf 5973286921) (lf 3162411) (lf 87421443301511)) (node (lf 53328528744465) (lf 132506252353681) (lf 3441023) (lf 53328528744465)) (node (lf 7315234859) (lf 106390194929471083827036192) (lf 7315234859) (lf 7315234859)))) (node (node (node (lf 2617319431) (lf 96768768688294) (lf 66527500755017) (lf 2617319431)) (node (lf 113811198697607) (lf 101717107974297) (lf 136905574121656) (lf 113811198697607)) (node (lf 1269787) (lf 14832771277) (lf 3260741) (lf 1269787)) (node (lf 1482921) (lf 1098999269653364884) (lf 123155503644696) (lf 1482921))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 199018853187658) (lf 92919001391241)) (node (lf 3422740499) (lf 4094107697) (lf 1056889) (lf 3422740499)) (node (lf 8117414157133615890572) (lf 1712209) (lf 3539297) (lf 8117414157133615890572)) (node (lf 819750800968704134) (lf 1558297154291318810) (lf 100067235512366) (lf 819750800968704134))) (node (node (lf 11476885643) (lf 1482805) (lf 62129454063665) (lf 11476885643)) (node (lf 954862087250813074) (lf 15503794375) (lf 3375385) (lf 954862087250813074)) (node (lf 53328528793629) (lf 123709085573321) (lf 3424627) (lf 53328528793629)) (node (lf 1400875) (lf 14832738461) (lf 131955220676686) (lf 1400875))) (node (node (lf 25840603750407) (lf 1396146674501730326) (lf 203416228479026) (lf 25840603750407)) (node (lf 12282175639) (lf 14027399305) (lf 3506479) (lf 12282175639)) (node (lf 88521357631633) (lf 1728595) (lf 83572547584016) (lf 88521357631633)) (node (lf 12684992683) (lf 15101198496) (lf 12684992683) (lf 12684992683)))) (node (node (node (lf 2617434119) (lf 1450033) (lf 13282196226605859799080) (lf 2617434119)) (node (lf 7600842263877932630150) (lf 136901614280857) (lf 136905574121656) (lf 7600842263877932630150)) (node (lf 2080595979) (lf 1695823) (lf 3359055) (lf 2080595979)) (node (lf 56628003282983) (lf 1720470) (lf 1277980) (lf 56628003282983))) (node (node (lf 1138699) (lf 132503030833297) (lf 1941613) (lf 1138699)) (node (lf 14161191059) (lf 1441222253261226016) (lf 3162371) (lf 14161191059)) (node (lf 10551960966121102983190) (lf 62127843434569) (lf 3342697) (lf 10551960966121102983190)) (node (lf 1384489) (lf 6510321741) (lf 113261912113206) (lf 1384489))) (node (node (lf 95117487743115) (lf 12416622771) (lf 13577380161131920359472) (lf 95117487743115)) (node (lf 17044108140551) (lf 15503777927) (lf 3490079) (lf 17044108140551)) (node (lf 2214846481) (lf 123709085573265) (lf 3424633) (lf 2214846481)) (node (lf 96218878664843) (lf 778319) (lf 136354475212896) (lf 96218878664843))) (node (node (lf 96216999387275) (lf 101167352037526) (lf 1675405039931916340) (lf 96216999387275)) (node (lf 100615985488007) (lf 647243) (lf 3424567) (lf 100615985488007)) (node (lf 123705863954577) (lf 14228807826) (lf 100065222246416) (lf 123705863954577)) (node (lf 15906250925) (lf 1612345848116297798) (lf 15906250925) (lf 15906250925)))) (node (node (node (lf 13355786375) (lf 7583703087) (lf 136904835915977) (lf 13355786375)) (node (lf 114910844690577) (lf 1116994424494424216) (lf 1941693) (lf 114910844690577)) (node (lf 86871888846986) (lf 12322848423038629232654) (lf 3539279) (lf 86871888846986)) (node (lf 10846928735012546469894) (lf 66526963769429) (lf 136349911810076) (lf 10846928735012546469894))) (node (node (lf 5033517067) (lf 1080961229026328720) (lf 16175177933) (lf 5033517067)) (node (lf 12013756563) (lf 1745101) (lf 3350935) (lf 12013756563)) (node (lf 87971601793174) (lf 62127843434513) (lf 3506539) (lf 87971601793174)) (node (lf 12416524455) (lf 53332555767837) (lf 136351656640566) (lf 12416524455))) (node (node (lf 112711552966797) (lf 12685090997) (lf 132506789224625) (lf 112711552966797)) (node (lf 30238650327047) (lf 7047028807) (lf 3260709) (lf 30238650327047)) (node (lf 2214830105) (lf 132505178579089) (lf 3416479) (lf 2214830105)) (node (lf 1417261) (lf 53332555800657) (lf 1417261) (lf 1417261))) (node (node (lf 96217938927759) (lf 3825655849) (lf 136355885252788) (lf 96217938927759)) (node (lf 6715326495144419672198) (lf 13691871370) (lf 3375425) (lf 6715326495144419672198)) (node (lf 123705863905425) (lf 6241853525) (lf 126453501706256) (lf 123705863905425)) (node (lf 26941189349415) (lf 128108608413863) (lf 26941189349415) (lf 26941189349415))))) (node (node (node (node (lf 1204363) (lf 97318524477583) (lf 66528037642343) (lf 1204363)) (node (lf 113811198697611) (lf 3825541145) (lf 13872528070709319761976) (lf 113811198697611)) (node (lf 828750302635278484) (lf 14027432139) (lf 3178821) (lf 828750302635278484)) (node (lf 1008894837687255184) (lf 16443482325) (lf 100065759117336) (lf 1008894837687255184))) (node (node (lf 13355901063) (lf 7583703057) (lf 1117020816129196200) (lf 13355901063)) (node (lf 7674638256168252850312) (lf 12685058205) (lf 25636634718) (lf 7674638256168252850312)) (node (lf 8117414157133615939732) (lf 114363102478478) (lf 3473761) (lf 8117414157133615939732)) (node (lf 127005875364007) (lf 6241738779) (lf 126454441230366) (lf 127005875364007))) (node (node (lf 10403045515) (lf 3691405331) (lf 62129722695761) (lf 10403045515)) (node (lf 117108525703317) (lf 1468229558448218118) (lf 3383707) (lf 117108525703317)) (node (lf 18144022470681) (lf 123709085573325) (lf 3457393) (lf 18144022470681)) (node (lf 12416524425) (lf 123709890863261) (lf 2031736) (lf 12416524425))) (node (node (lf 43432789811215) (lf 30239992635415) (lf 1085497268139327664) (lf 43432789811215)) (node (lf 100615985504407) (lf 14027399367) (lf 3244331) (lf 100615985504407)) (node (lf 6509830169) (lf 8265082710607389065360) (lf 3473791) (lf 6509830169)) (node (lf 4094042157) (lf 123709890896033) (lf 4094042157) (lf 4094042157)))) (node (node (node (lf 1543626759) (lf 96768768688270) (lf 66527500754985) (lf 1543626759)) (node (lf 113811198828687) (lf 136901614297269) (lf 16712106168) (lf 113811198828687)) (node (lf 2080612379) (lf 15906513101) (lf 3293509) (lf 2080612379)) (node (lf 1482925) (lf 14161600663) (lf 126454038577176) (lf 1482925))) (node (node (lf 110511187435657) (lf 97318524493969) (lf 199018853187626) (lf 110511187435657)) (node (lf 5570224147) (lf 4094042145) (lf 8657969249) (lf 5570224147)) (node (lf 1302559) (lf 53331750412365) (lf 3359079) (lf 1302559)) (node (lf 1035923583082487942) (lf 1558297153620230170) (lf 1425454) (lf 1035923583082487942))) (node (node (lf 13624369291) (lf 4094074931) (lf 13577380161132188991568) (lf 13624369291)) (node (lf 954862087519248530) (lf 13490512007) (lf 3359007) (lf 954862087519248530)) (node (lf 18144022437905) (lf 132505178595529) (lf 3277173) (lf 18144022437905)) (node (lf 3154485291) (lf 1008927826794610844) (lf 136353267253326) (lf 3154485291))) (node (node (lf 43432789794823) (lf 101717107859607) (lf 2007157) (lf 43432789794823)) (node (lf 100615985488019) (lf 15638012041) (lf 3522863) (lf 100615985488019)) (node (lf 123705863954589) (lf 696403) (lf 85771570872336) (lf 123705863954589)) (node (lf 15906218155) (lf 843875) (lf 15906218155) (lf 15906218155)))) (node (node (node (lf 4764917767) (lf 3288719405) (lf 136905372803303) (lf 4764917767)) (node (lf 82209907429036952849072140) (lf 136901614182553) (lf 2007277) (lf 82209907429036952849072140)) (node (lf 87421711769747) (lf 12322848423588720623686) (lf 3440975) (lf 87421711769747)) (node (lf 56628540153895) (lf 14094483606) (lf 113260167282716) (lf 56628540153895))) (node (node (lf 2885804043) (lf 132503030800529) (lf 7584194637) (lf 2885804043)) (node (lf 10403111059) (lf 178126521466952) (lf 3187075) (lf 10403111059)) (node (lf 10551960966121102983182) (lf 44535523123217) (lf 3391851) (lf 10551960966121102983182)) (node (lf 3825541159) (lf 6510321693) (lf 123157516910646) (lf 3825541159))) (node (node (lf 95118293082253) (lf 12685058227) (lf 132507057856721) (lf 95118293082253)) (node (lf 30238650343447) (lf 1035941177416278150) (lf 3522847) (lf 30238650343447)) (node (lf 53328528793617) (lf 132505178595473) (lf 3449251) (lf 53328528793617)) (node (lf 11678351531) (lf 778271) (lf 131956831289446) (lf 11678351531))) (node (node (lf 113809185431691) (lf 100617260679318) (lf 16712114389) (lf 113809185431691)) (node (lf 10671546503) (lf 5302214667) (lf 3522871) (lf 10671546503)) (node (lf 88521223381137) (lf 1744981) (lf 1179664) (lf 88521223381137)) (node (lf 15906349229) (lf 1612345848116297766) (lf 15906349229) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 3288702993) (lf 136904835915945) (lf 10134610055)) (node (lf 6493974569610265067656) (lf 1548349) (lf 16443613405) (lf 6493974569610265067656)) (node (lf 85772310036618) (lf 114912858267791) (lf 3391835) (lf 85772310036618)) (node (lf 100617059377319) (lf 53332287332377) (lf 100066161770526) (lf 100617059377319))) (node (node (lf 9597722763) (lf 1080961229026295952) (lf 16175177901) (lf 9597722763)) (node (lf 14161240211) (lf 14228750536) (lf 3449251) (lf 14161240211)) (node (lf 87971601793166) (lf 62128917192781) (lf 3178861) (lf 87971601793166)) (node (lf 15637749927) (lf 53332555702301) (lf 1687630) (lf 15637749927))) (node (node (lf 918820095555379338) (lf 12416622741) (lf 132506990739664) (lf 918820095555379338)) (node (lf 87421443301523) (lf 5973352521) (lf 3309861) (lf 87421443301523)) (node (lf 2214830097) (lf 132506252353737) (lf 3359103) (lf 2214830097)) (node (lf 3288703019) (lf 53332287299617) (lf 3288703019) (lf 3288703019))) (node (node (lf 113810124972175) (lf 3825655833) (lf 2039929) (lf 113810124972175)) (node (lf 84628054252200188107210772) (lf 5436448843) (lf 3440961) (lf 84628054252200188107210772)) (node (lf 725166411895472272) (lf 7852499029) (lf 131951059927056) (lf 725166411895472272)) (node (lf 26941189316623) (lf 15571148998) (lf 26941189316623) (lf 26941189316623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ce113821d0ae5 0x177619582e7064d 0x133a2efc5610a5d 0x101c2ea44cf8ac2) (w 0xe942c745e18ba2 0x17962b084fc8bc7 0x1742281c4c50a05 0x15522f1c5d90bc6)) (q (w 0x13fe27f85558aae 0xad22f3c2b5090a 0x101c24145e9844e 0x133e26785248907) (w 0x131e263855f094d 0x14942f5c5610abd 0x17be1f285ed894e 0x624287852309bd))) (q (q (w 0x130429945f1856e 0x9ca2f9c3fb0a67 0x17ac2a945f5837a 0x6fc21445eb894e) (w 0x17e600f83288bef 0x157c2fdc5610a89 0xd2c1a882be8bfb 0x180617d82be8bff)) (q (w 0x132a26bc4c509ad 0x66410044cb8a56 0x181610e82b48c07 0x130c2b4c569094d) (w 0x1524269460789aa 0x3ac1cc460989d6 0x5640aa857a8c17 0x120624084548c1b)))) (q (q (q (w 0x14942a282b507ca 0x5d40a0460f89fa 0x184e07c81428c23 0x109a30ac28104d1) (w 0xe6230bc2e907fa 0x17ec297461985ce 0x17ee1a482be8a5f 0x100230dc2e705ae)) (q (w 0x3a409e461d834e 0x188607481408c3f 0x187a311c08f027d 0x20c004462582e6) (w 0x14a22d6c5ad0c4f 0x152428c46298a56 0x18ae1af83ec8a33 0x1632316c4b30b49))) (q (q (w 0x14ac28d462f8966 0x18ce25f84f48c63 0x1702267c4cf07c5 0x46400446358966) (w 0xafa31cc1170c6f 0xfb41e283c1069a 0xb44191463b87d6 0x15962b284a68c7b)) (q (w 0xf0415f44bf897e 0x130427543c5878a 0x190628082050c7f 0x190e00480850b91) (w 0x46e08e80070235 0x13ca08ec347057d 0x131427744f38ac2 0x13be0d38276898b))))) (q (q (q (q (w 0x83a26ac4c309a9 0x141c15b4645811e 0x62425e84e08c8f 0x1386041813e897b) (w 0x50a324c0830285 0x158428a464b811e 0x15862ae851e8a2b 0xf1415f835907d1)) (q (w 0x124c326c4770842 0xc6c2d1464f891e 0x194e28c84d28ca3 0x195625984ad0ba9) (w 0x134c28d81390ca1 0x13ac27684c10986 0xc8c02580908987 0x155c28b44eb8652))) (q (q (w 0xacc2f2855e89db 0xf5c2d54517894e 0x157e20383f88a37 0x179610286090271) (w 0x4aa328c61b08c9 0xe5232bc3cd0552 0xbac213465986e6 0x4e232dc46308c2)) (q (w 0x13042a3465d8c0e 0xaec15e836a8cbf 0x198e10d82b48cc3 0x129410d86410569) (w 0x15362ab854c8c83 0x1996074816b0279 0x199e0c5818f0535 0x22334c553090d)))) (q (q (q (w 0x12d2335c0f701e2 0x426c866d8ab2 0x73c0e8866f8312 0x168403f85768ce3) (w 0x12d400046738b7e 0x7ac0ec44b5896e 0x9fc1408590896f 0x19d61a782be8b23)) (q (w 0x140233bc08b0281 0x14ea260c5470982 0x7c410745018a92 0x6ec10741ed83da) (w 0x14de2ae85368a77 0x110a2a3c357030d 0xf442e0445b88b6 0x19e61a983e88a93))) (q (q (w 0x15fa2f4c4a50bd1 0x8742d8c5b10436 0x15cc2d8467b83f6 0x19f616483988b63) (w 0x6ba2abc5570a61 0xb4419545f58bea 0x1a0604783268cff 0xe62341c2c90645)) (q (w 0x109a342c0250052 0x1a1e22f8463038a 0xa72344c0bf023d 0xe0415f468b8316) (w 0x8fc0c5823c8d1b 0x8fe0e08298847b 0x1a3e13c84050925 0x122c24781c90849)))))) (q (q (q (q (q (w 0x10c628084308d23 0xcaa08ec34d0239 0x6f40d74693811e 0x17d62fa82768d2b) (w 0xadc000866d0a0d 0x173e1ea85ce8a0f 0x4fa336c35f057d 0xf542c5469780e6)) (q (w 0xfb418683ea8d33 0x152e295854a8d37 0x1a7624581c9091d 0xf82268c55d09a1) (w 0x15842b143e18bda 0x1a7e1c7838c8abb 0x147a350c41708c9 0x101423244d189a2))) (q (q (w 0xad424382150a3f 0xd6433646a38516 0xbd408783ac86b3 0x15b40a485828cdb) (w 0xe6e168839a8293 0xc9a29dc53b0425 0xc2352c04f008e 0x5c40a041c7838e)) (q (w 0x14a62a585288d4f 0x9ae13584bf09e9 0xf9225fc6070269 0x158c25344f58666) (w 0x144628882b68a97 0x50a2b1c32d07d1 0x115c2454607810a 0x113c29783f48d53)))) (q (q (q (w 0x13de28284f6889f 0x9e1c880270729 0x141601382d70721 0x114a297c2910925) (w 0x17ac24146ab8672 0x9cc01281ae8907 0x1aa41f445eb84e2 0x17f62fe84a68d5b)) (q (w 0x9ca357c40707e9 0x6f424946b18176 0x1002359c41f0802 0x142c15b46b58346) (w 0xffc2fb84028a17 0x1ade20b848a8bef 0xada35cc1bf0849 0x1e4004450f8a1e))) (q (q (w 0x148629585208d77 0xf8a276c4ed0a61 0x15741d5452b8bda 0xb441c84531894e) (w 0x17b620b845e8abb 0x4da35ec0670cb9 0xb0418d46bf80ce 0x1b0e13f82b48d83)) (q (w 0x195a362c0e30cb1 0x12b4307465780ba 0x12e625c80008c1f 0x622000c4bb0001) (w 0x136c0c444bb89b2 0x136e26e818889b3 0xada0c4c4df0311 0x143415b44dd8a12))))) (q (q (q (q (w 0x137e2b584a6856f 0x1392253c567094d 0x156c26c44e58ab2 0x13762ad84dc89b3) (w 0x136a284c5510a15 0x150c15b44db8a86 0x132629184c8856f 0x143a25cc5230971)) (q (w 0x13ec000450b8a46 0x13ee0df86168003 0xfa222dc30f08b5 0xf141f4450d8612) (w 0x1405d85f48a1f 0x150e26384fc8a47 0xbf22a8c43d0d0d 0x156619483230096))) (q (q (w 0xad22adc22708a5 0x13fc24345678a86 0x3e41cc44ff856a 0x185e06883988ad7) (w 0x11a2363c0210011 0x12c00446c988de 0x1e603c81408d97 0x1882366c0310211)) (q (w 0x130422a46cf82e6 0x30429144c1856a 0x4a405980cc8a47 0xdb41c846d1825a) (w 0x79421d46d38582 0x3a41ca46d5885a 0xf2c1e682be8daf 0xe4405d8374879b)))) (q (q (q (w 0x1b6e16686d98732 0x1b6236ec41907fd 0xb341ff46df85d2 0xba4173845e8dc3) (w 0x118c17584608dc7 0x1b9e16083988dcb 0xc0618283010859 0x1002182c4bd0a69)) (q (w 0xe62374c40305d2 0x13f415a46eb85aa 0x1bbe05e82728ddb 0x1bc615d82e70db1) (w 0x115236dc2bb0db5 0xc62379c33d044e 0x3dc37546f58ca6 0xffc01481ac8def))) (q (q (w 0x95412546f98802 0x6ac37dc27704ea 0xb341cc46fd81ea 0xe6403186c08dff) (w 0x108415f46c18286 0x1c0e20e83fe8e03 0x9d2370c41d0dc1 0x3b4249839907fa)) (q (w 0xa3c24647058526 0x13940e9470788f2 0x153423447098976 0x11dc245470b8aca) (w 0x1c3e20f852e8e1b 0x642388c3070a19 0x1b62389c2a70552 0x8d423347158582))))))) (q (q (q (q (q (q (w 0x17f62fe84548e2f 0xfd238cc2d107fd 0x1364278471b87de 0x17e41cc42298452) (w 0x11dc34844f185a6 0x113415a45f98576 0x1c761c182be889b 0x1c7e2118417035d)) (q (w 0x11a4236825108e9 0x11a623b82be84a3 0x13c4390c6cb0651 0xe6231ec2d10c7a) (w 0x1574168863d0176 0xaec16486d88c7b 0x1c9602483268e47 0xf3a26ec4dd0a25))) (q (q (w 0x89425e43cf8576 0x65c1fb45138442 0xd2433a4197881e 0x1a0e1a786828ceb) (w 0x1c9e195804f027d 0xfd2184c3090d19 0x2ec2ae42e185c2 0x1572394c2d10732)) (q (w 0xe6a395c4a30706 0xbf21cdc0bf016e 0x9bc247472d860e 0x107c14b84928e5f) (w 0xb2e16587028e63 0xafa381c1bb0359 0x11342434733861e 0x18a42aa84fd07ca)))) (q (q (q (w 0x11362b48565098e 0x4f2243c52908a9 0x1c8c1e2452981de 0x1cde23c848e8e6b) (w 0xf9239cc49f0915 0x39c0a0473b890e 0x1cfe05d80088e7b 0xb4c1cc4741804a)) (q (w 0x1d1614585bc8e87 0x223a3c0e90b0d 0xe943a34749809a 0xf0c15f47478b7a) (w 0xc0c21d474b878e 0x8410387028877 0x1d36119820e8e07 0x84a3a7c0870655))) (q (q (w 0x84a3a8c53b0362 0xca225bc211096e 0x101c27f4753811e 0x2cc09644ff843a) (w 0x6fc0d847558252 0x1d660f884628eaf 0x43c3adc3d7026d 0xb4c03d83288ebb)) (q (w 0xb4e2ab83f680f7 0x1d061c887410731 0x1d7e0c5822d0cb5 0x17ee19186830bf5) (w 0xca23b0c0b90011 0x2fc1ca472d8e5a 0x4223b2c0090ec7 0x12da064c0c9051a))))) (q (q (q (q (w 0x19ba3b3c213009a 0x69c13a476983c2 0x1db607b87428ed7 0x1440d882d10d25) (w 0x23c108820f037a 0xb4402887508edf 0x1c9a3b8c329064e 0x6fc0d64727810a)) (q (w 0x17d20d6c3ff0806 0x58c2f44773817a 0x1dde078813c8eeb 0x6b23bcc2d10805) (w 0x92c139477b85a2 0x1bec0d7818d037a 0x80610e82008efb 0x6560cd81950cdd))) (q (q (w 0x1b0a0cdc4dd0589 0xb441cc42c5843a 0x1b0e37183988cdf 0xa623bfc2e90731) (w 0x1e06247869d04ba 0x1e0e3be80210df5 0x9d413880f50ec1 0x1e1e20b84008f0b)) (q (w 0x47228fc32d0a3d 0x6421e1c3ed0786 0x108422f478983f2 0x1a403885708f17) (w 0x168c03285788f1b 0xcf422a478d8f1a 0x1e46038865c8f1f 0x12e60e984b909d1)))) (q (q (q (w 0x13a607280890281 0x83c10680470d8d 0x1e4e1c083748d8f 0x1e5613b80bd0a51) (w 0x1e5e0e081bd0419 0x17323afc43f0ebd 0x160a3ccc33b068a 0x122a2cec59d074a)) (q (w 0x1dfc1f4879b8932 0x1e761cc82d70de2 0x11923cfc77f084d 0x69437d47a186b2) (w 0x17041db85948f47 0x1e9e17a83168f4b 0x189a3bbc1170eed 0x1a7414c40898112))) (q (q (w 0x1ea60d282768c4f 0x50a35dc0730d75 0x2540a147ab8046 0x1eae07b87aa8f5b) (w 0x3f23d7c3ef0b71 0xafa3d8c395004e 0x8421adc35b06c2 0xaa3d9c01f004a)) (q (w 0x622006c2e5001a 0x2640f1800d0992 0xaf41b3400d812e 0x25e19c83e28057) (w 0x266108804903b1 0x7040de818b0f2e 0x78e2038450837b 0x105c23042e5843a)))))) (q (q (q (q (q (w 0x13261ac83e888a3 0x11e4251825d0919 0x1ed617a83ac8f2f 0xb5a3dbc363057d) (w 0x1ee61ba86d9000a 0x48220fc41f0801 0xaa425147bb809e 0x9fc2b347bd879a)) (q (w 0x129a3dfc1670966 0x10a22f9c3ef0be6 0x3bc3ca47c185d6 0x1f0e060824a8f2b) (w 0xaf41b447c584b6 0x1f141ca47c78576 0x1f2612d82708f8b 0x14123e5c0f30011))) (q (q (w 0x8323e6c39105d2 0x2e412547cf8092 0x128a05cc27504e2 0x1f4615e83c10886) (w 0x1dc23e9c3850dad 0x1f3c1084771810e 0xd4c1b2878c8f9f 0x15c40b485a48fab)) (q (w 0xce42da460d8c1a 0x7d422d47d78b76 0x1f6605f879288b7 0x19b23d4c0fb0f51) (w 0xf6435f466d87aa 0x25e25780968d7f 0x1bf2172c4a905c9 0xc3b746fd800a)))) (q (q (q (w 0x1dc600187708edf 0x1a8a241c4a90905 0xf4c04b46a3895a 0xb1625882c4812f) (w 0x110a27fc4b109fd 0x940a0444383de 0x1f760f485f08fb7 0x17c23efc3ef07ed)) (q (w 0xff43ab45f1886e 0xcec2cb43fd8052 0x7bc0ec45978ade 0x1f823f1c0510fc3) (w 0x8423f0c20d0f9e 0x6ba3f2c0630326 0xe620d7c24b000a 0x67c32d47e785ae))) (q (q (w 0x45c29447e9834e 0x1fb602686c68fd7 0x10a620086e90851 0x1ba607786ef0a51) (w 0x1fbe0418119027d 0xaf41c0836907d1 0x39c09e43698576 0x1fce271819c8fe3)) (q (w 0x22209c3050825 0x223fac785034a 0x17223fbc0ef01ea 0x18422e4c57b067a) (w 0x21c004461180fa 0x96c13947f9811a 0x3b42c2448d891a 0x192c07786ee8ff7))))) (q (q (q (q (w 0x1daa377c7f50fee 0xbd421947f581f2 0x1ff61c183948fef 0x4ce09982f50de9) (w 0x28a37ac2ef0065 0x1e7c23247ff8102 0x200607682728f3f 0x1c22401c05f03f1)) (q (w 0x136c27c480583c2 0x1216203848489f3 0x1442403c0f304e5 0x1ea43e548098a26) (w 0x1f2e26c87f28f53 0x1fce2b486310639 0x1be2405c3c507d5 0x76c401480d882e))) (q (q (w 0x200e255852a83b7 0x4b4093804100c1 0x203e25585ee80c3 0xc01081d9041d) (w 0xf541eb85a28043 0x204e08785949023 0x20560a781530af5 0x179240bc0f90281)) (q (w 0x168406b80650332 0x17962c485770b86 0x195240cc21d0565 0x26c018465588f2) (w 0x4f4059810505da 0x1e2204dc0df0282 0x176a059c049007e 0x8ea2edc4b1095a)))) (q (q (q (w 0x70e05280a10386 0x1d3211dc2810acd 0x5cc1f6456780fa 0x1a2e0c7868a8f13) (w 0x13d240dc3b10251 0x104428844f58742 0x4fe03e813e8823 0x83a217c501085d)) (q (w 0x46434b481d810e 0x107e0d0841e903f 0xfb2410c36508c5 0x18c108482386aa) (w 0x82e0c9820a904b 0x202206ec0dd0969 0xdec23a4809867e 0x209e21087a088eb))) (q (q (w 0x1052414c3b70a55 0xfee1fb83fb05ba 0x19d206dc0db01b9 0x11d423640dd88ee) (w 0xd4c232447588d6 0x119422087009057 0xd743db444188c6 0x1d823dbc4410e03)) (q (w 0x1dac13887cf0f66 0x72435a47b3834e 0x12f429a83fa8393 0x20b60cf80b88d6b) (w 0x16ba417c17d07d5 0x18c0c981ff0422 0x88c15a41ff842a 0xa9627c82a49063)))))))) (q (q (q (q (q (q (q (w 0x7c422844f9849e 0xbbc01841f783ee 0x15e419c857e85df 0x1d142c3457f8f32) (w 0x87428b45918b22 0x11e414a848e8e8b 0x1aae10e86aa8f33 0x198a1b3c30d06cd)) (q (w 0xef428848338a86 0x9e424943bd877e 0x20d60d180b8877f 0xad40c9827904e9) (w 0x105c2494275840a 0x20e60898506906f 0xeb241dc4d50eb9 0x152c295856105fe))) (q (q (w 0x15c094483d876a 0xc0028120907f 0x16602c81249083 0x20fa421c477091d) (w 0x31c092483f8552 0xa5c2118492908b 0x212600182d6908f 0x212e256821d0475)) (q (w 0x1d12426c1e90549 0x5a42b747458962 0xe24082484f82c2 0x214e153819090a3) (w 0x19b242ac43d0bd9 0x7ac0c8466d876e 0x19b6336859490af 0x171a42cc1990fbd)))) (q (q (q (w 0x12162e185c5090a 0x133e1db84cf0eb9 0x216e2df80710b41 0x21760ac81670b09) (w 0x171a42fc3390bdd 0xa3c39b4861874a 0x218643085888e6f 0x55e0ab81650b09)) (q (w 0x55c2b881530ad9 0x4dc26887b482a7 0x55e3c885be826f 0x1346137838f0805) (w 0x218e09c80650aed 0x17de16886db0bed 0x219637d81ab0011 0x148c37d80290ef9))) (q (q (w 0x20d60c6883490cf 0xb442ae83830db1 0x19a6263866890d3 0x19a2435c85b0271) (w 0x1ff423e486d880e 0x17f620385fc8ffb 0x6be2f581af0171 0x1e122f5c3850211)) (q (w 0x205a0d5c0090356 0xe6c00446bb8d76 0xca1cdc047012a 0x27e04f80a505da) (w 0x219439480bf0f59 0x29607c83950dfa 0x3e409e839b0281 0xe6e0e586f485db))))) (q (q (q (q (w 0x1bca37ac3d50f4d 0x5b440f46f38962 0x1236147848c8e53 0x13d2302c4b10c09) (w 0x12a40f143d387a6 0x26e002809a83c7 0x1e4227ac2bb104d 0xf4426743d987b2)) (q (w 0x133e1ea87f287a3 0x1ed21e9c4ab07a5 0x12c4355478587aa 0x8ee256823a8d57) (w 0xf423c8c2350f6d 0xaec015414d829a 0xf4601183988057 0xe523d3c43f08c5))) (q (q (w 0x6aa3dac2730f86 0x1ca400441ab8dd2 0x53e0a7856e8f6f 0x53a0a4c1490b09) (w 0x10a20a3c149028e 0x43c099414f834e 0x10a616086168267 0x20b201ec03d0e11)) (q (w 0x12433f418d831a 0x15dc032875c8c2f 0x56c2b8475d8b2a 0x51e0a381490b26) (w 0x157a04cc0990419 0x16820a4c2c10326 0x67c3e7415b8eba 0x28c02981808ebb)))) (q (q (q (w 0x59c2c440a3814e 0x6060b68528814f 0x1a5637486950f29 0x51407380890281) (w 0x1a9e03e86a68113 0x1e5613b80c10df5 0x20e23e1c07d030d 0x11c41da834300da)) (q (w 0xf84407865d097e 0x13fc14585850906 0x16bc07c85c310c2 0x1b607680d1006a) (w 0xcfc14482850fb9 0x1514307860505ca 0x874263874509fa 0xbc1e6883e85cb))) (q (q (w 0x1df2050c0a10386 0xafa036c00700da 0xd441a583cd108a 0x28602980770142) (w 0x70e3f886970ad9 0x168c19c85fd0b4d 0x217430685930142 0x5a40ac81670386)) (q (w 0x1b40a2821d02c2 0x120a050c5af07b6 0xd0c172839d08e2 0x40a0e1c21d0bfa) (w 0x16ba081c0c502ee 0x49a0e1c5c30386 0xbc1e6883f10a6 0x38408180c5005a)))))) (q (q (q (q (q (w 0x14a442e860d0b26 0xf6c33482790012 0x17f41ef8407028a 0x56400485290b4e) (w 0x8740e1814502c2 0x17d2016c5af0142 0xb400480bd016e 0x2dc004402f80da)) (q (w 0x464073858280db 0x284076885c8143 0xbc0b381610efa 0x19ca081c02d000e) (w 0x5a410e85fd0672 0x45c2cd41c382b2 0x5140a081c30012 0x40c2d0806d02c2))) (q (q (w 0xb401781590b5e 0x2dc3b1402d8b8a 0x145c0f481e2805f 0xdfc2888513097a) (w 0x21b42418289050a 0xd0c2e184c70a8a 0x1b640783e1067e 0x1bea081c0ed10c1)) (q (w 0xb042e1855f0326 0x1c03681030732 0x1fea036c5650aae 0x1e520e1c0d1097e) (w 0x3cc1ca83990292 0x170c2b285570012 0xbc004406d80da 0x5840ac85928293)))) (q (q (q (w 0xcfe37383f885cb 0x101c37d834b8326 0xd2a1bfc5650aae 0xdfa1a5c85d01da) (w 0x514270885d01da 0xf7e0ac85a686ff 0x240a284e106fe 0xd2c3ca839486ff)) (q (w 0x38420385650aae 0xf7c0a2852910ba 0x514016837f0a52 0x59c2c140e180da) (w 0x1c044811902c2 0x5660ac85a08113 0x3e43b240898112 0x2240a4434b8112))) (q (q (w 0x1714036802d01c2 0x3bc325402d8b8e 0x2260b587f080db 0x3861ba82bb0fcd) (w 0x1d320a4c0510e49 0x854328437f80ea 0x16221efc543056a 0x15942aa80ed0d46)) (q (w 0x203c19684c709fa 0x1c016877d07f3 0x11c4081877c88e3 0x3841ca4471800e) (w 0x4ac2f9859a81c3 0x9e4139824b04b2 0x85428b82b5053e 0xca410780450582))))) (q (q (q (q (w 0x21c0a48193064e 0xcb41fc80e10df6 0xf8440783b1076e 0x96626384fd000e) (w 0x170a241c2891061 0x1bec16081930be6 0x1c12c81030732 0x642081c471005a)) (q (w 0xc41168109051a 0xafa12cc37f041e 0x8c43ae44718aa2 0x144e291839489ff) (w 0xc2c343454381e6 0xc2e2ac83230572 0x11c615e834908e1 0x201c27d827907bd))) (q (q (w 0xe641b980c10f2a 0x40c00480f3072a 0x95c2514103805a 0x1ac212bc24b04b6) (w 0x1a94070425b8182 0x47c2f7832d01f2 0xf7e08186370206 0xb419383f901c1)) (q (w 0x40c09080470f76 0xf7e1ef85ef065a 0x5041c28259030d 0xdd40cf85dd06fe) (w 0x13c023804d0232 0xe5437d80e10efa 0x9661ed80f90012 0x116c153c2a70945)))) (q (q (q (w 0x67c3af86c70322 0xe0c02686fb0efa 0x3843ec83750d4a 0xe9408681c3072a) (w 0xf7c12c81210236 0x40c017802d0206 0x1860c280608207 0x70e0b481670ad9)) (q (w 0x240a280e70d2e 0x5640a28529027a 0x59c05042598206 0x514023814102c2) (w 0x3e43b980088143 0x28612c81030142 0x2407083570d49 0x217407683db0c1a))) (q (q (w 0x28442e80ed0ee6 0x286081802d04b2 0x221bfc3ef0fed 0x1834119802f0fda) (w 0x40c1ed82590696 0x171c017c02d0142 0x21040b781408143 0x140018549023e)) (q (w 0x69404684b68207 0x96610a84c0811b 0x20421a5c3d70b4d 0x184a1edc0fb0e86) (w 0x172a081c0fb0206 0xf4408143df87aa 0x1732081c3db01f6 0xf5c2d443d187aa))))))) (q (q (q (q (q (q (w 0xfe6025832887b7 0x130227dc3d70b09 0x143c2a445558516 0x336066812a8abf) (w 0x4122d1c5e90aed 0x4742af45a7870a 0x16c22e5c5490bf2 0xa2c2608215041e)) (q (w 0x101c252804b00a2 0xfac0a28355065a 0x152440883e90696 0x13ec08180f30012) (w 0x12e1ed839901da 0x12c3a785730aa9 0x3cc076800909f6 0xcb420384a50732))) (q (q (w 0x40c40883e906aa 0x15241ed83eb028a 0x9740c8404b8696 0x128c0cf81ed04e6) (w 0xe0c433879504ae 0x5fa0f6c373071e 0x7540c8847b054e 0x16bc3e7820f033e)) (q (w 0x3cc07680090cf6 0x115410a81ed072a 0x113c2ef84350a8a 0x12c160831f0d5e) (w 0xd2c20384a507de 0xfa408e8355065a 0xf6c1f581031022 0x204439183c50a92)))) (q (q (q (w 0x172c28d404b8a92 0x12e40887230096 0x12c07c806d0a25 0x3e408180090ec6) (w 0xe0c251406d8096 0x9040f8837503ea 0x14ec1f386c7072a 0x1343be81750d02)) (q (w 0x2143098141009e 0x152407c806d000e 0xcfa036c04b0206 0x5fe27e85df080e) (w 0x168c0bf879d0b9d 0x64c0a283df0a92 0x9dc30882790a52 0x304291825b017e))) (q (q (w 0xf4407c839501c2 0x40c2a4804b00da 0xd4c391855e8097 0x2044036c04b0a92) (w 0x5fe1ea85be8183 0x1b0a0f6c3e90a91 0x7b42a483c50936 0x95e02580c101f2)) (q (w 0xd7c16b856b0181 0x1524025806d04ae 0x1d043bc404b8206 0x18f4025406d85a2) (w 0x95e1ea85788183 0x15241cc82cd0789 0x30440881ed01f2 0x11c00440c18096))))) (q (q (q (q (w 0x4f40a080bf03db 0x15241a9881084ef 0x134424740c18182 0x21a4153c55d0bee) (w 0x30402582d10732 0x40c13b40c19022 0x1a42df41038182 0x1adc2e3828b0c82)) (q (w 0xdd41b483830b5e 0x64c0d380a5000e 0x5cc34c81450f2a 0xe54081817504ae) (w 0x152406080f90096 0x30402580f90cde 0x2960e488348097 0x1682060c6bb05d9))) (q (q (w 0xb241e2410387ae 0x9de0af856c8393 0x152203cc0f700f1 0x1e242c842cd878a) (w 0xbb6081804b0a92 0x1a9a19fc14507d9 0x58c2b7434b81d2 0x9dc2c143d582ba)) (q (w 0x396072867684ef 0x101c27e85df0e35 0xb0437183d10eea 0x126c36d86d907be) (w 0x1a640ba82570576 0x40c3c483e907da 0x15242af85cf05da 0xca409d867c84af)))) (q (q (q (w 0x40c12b82c907da 0xe4a12bc55f0a92 0x1db408142ed859e 0x1b64174879a8727) (w 0xf462a483c1078a 0x16d42ba86f30b75 0xfa41e8825687af 0x1bc416642578a92)) (q (w 0x5cc1f542cd84ae 0xf6e081854907a3 0x17121efc6a90945 0x152412b817f06a6) (w 0xf9c20385c687cf 0x89c2bb444f8b86 0xcb4252844f0982 0x51412b817f06aa))) (q (q (w 0xd4c2fb83e70a92 0xb341ed859102fe 0xfac2a482570096 0x1a42166c2cd0a92) (w 0xe1e1c083870aba 0x1dbc202827904b1 0x21a43bd83ff091e 0x12c25282d100da)) (q (w 0x5141c9832d0206 0xd3408e838707d6 0x15240bf825706a6 0x4742fc83e7059a) (w 0xb3412b817f06a6 0xbf4195404b8a92 0x40e173839080db 0x414085825f019d)))))) (q (q (q (q (q (w 0x42e1ea8276819f 0x5fe2c4815d0b29 0x118a12bc04b098d 0x7c1cc42598fc2) (w 0x52c2b740238046 0x8c16b427782aa 0xb3607c86130732 0x54c2c688150b49)) (q (w 0xb5e0a8858282a7 0x70c2c681630af5 0xe1e211852e8387 0x14aa1c9c2931001) (w 0x52c16b43d58096 0xd840be83ec85af 0xb3e167860a87b7 0x3e408f88490731))) (q (q (w 0x52c2d242cd859a 0x8420a5c2e50b32 0xae41e742e58466 0xf9e2c882b4879f) (w 0x164a227c04b0a2d 0xb5e16b858502ba 0x100a09bc04b026d 0x14120d4c2d50352)) (q (w 0x6642dd447b8702 0x19c2bb44a58bae 0x13460258564898f 0xd861b0817507d9) (w 0x15c211dc04b0475 0x14c227dc59302be 0x1f0c0a145138096 0x9dc27d4517827a)))) (q (q (q (w 0x5141f6836504ef 0x141423d87b889f7 0x854031820a88f7 0x13dc15a813904da) (w 0x82e025850309ae 0x4e209ac04b0269 0x12c1f241398096 0xeb602583ac87cb)) (q (w 0xea21d5c04b0755 0x12c1f143a98096 0xebe02583ae87c7 0xc6228dc04b0c1d) (w 0x12c18d43198096 0xc5e02583168637 0x130a18ec04b0639 0x12c32e44c38096))) (q (q (w 0xf8602583e08a47 0x137a135c04b04d5 0x12c2a544df8096 0x14ae02585688a53) (w 0x12fa253c04b094d 0x12c36044bf8096 0x14ee02585ee8a63 0x1c2a2a4c04b0be5)) (q (w 0x12c3df454b8096 0x157e02585e48aab 0x200a2b2c04b101d 0x12c41445698096) (w 0x15be025883c8ad7 0x212a2b9c04b0d79 0x12c43645938096 0x4ce02581328b47))))) (q (q (q (q (w 0x19a22e5c04b10c5 0x12c0ab45cf8096 0x175e025886a82af 0xba2efc04b0e75) (w 0x12c419402f8096 0xb6025802c8bcb 0x11322f4c04b10bd 0x12c050444d8096)) (q (w 0x28641d852a8097 0x16ca2f7c20f0b5d 0x8fc233455f8abe 0x17ce4098134847f) (w 0xc6a2fec0670271 0x14c09244298852 0xe7c1d1851080a7 0x183e13082988c17))) (q (q (w 0x9e410a87b30b5d 0x18de15988190562 0x190614787c9091d 0x201a328c0770651) (w 0x3cc32c42498492 0x197607d87428cb3 0x124c24784210e39 0x19de038831a8cd3)) (q (w 0x1a0619783b507c5 0x234bc77f0849 0x6dc3b4469981a6 0x80c0558039002a) (w 0x131409c875b040a 0x1d6200ac25309ae 0x11dc35b40ab887e 0x17b40fa86a0836f)))) (q (q (q (w 0x104e0dc84128d47 0x140c15a80150565 0x140c2628274802b 0x1ac626b84de84eb) (w 0xcaa35ec0070fd9 0x69c20146c18e5a 0x1b1e04e836a8d87 0x1c2e17d84990625)) (q (w 0x18d438ec7350cf1 0xca436583228e4b 0xe441cc80bb09e2 0x12cc25885d28647) (w 0x1cb408e83228e5b 0x1cb408e83e90392 0x63c3e841c98e4a 0x1a7415382990f02))) (q (q (w 0x18ec23b848f0202 0x176c2fc866f0e5a 0x100a0e4c1c90e4a 0x12b42e342a7840e) (w 0x176e25985b68647 0x125632a82950929 0xfda32ac4b10b89 0x18c0c9831909da)) (q (w 0xc62106c20f041a 0x155c31883f70fca 0xfbc3fb85390a7a 0x73410643f785ea) (w 0x83617a83ef07ee 0xfde2ba823b0b01 0xf24276c17b07d5 0x5d41b0880a8a73))))))))) (q (q (q (q (q (q (q (q (w 0x14f624480b886c3 0xfaa11fc49f047d 0x122a2c0c3c902de 0x18ac40547258f9a) (w 0x1324244823e8e5b 0x11dc23c864f06b2 0x1ee211fc64f0c4e 0x115c287462788ee)) (q (w 0x1ce426444578842 0x1c3431a865508ae 0x115e32a863508ae 0x117a39ac70d0991) (w 0x126439a473b86b2 0x1cd624586550c6a 0xb323a1c3590bd9 0x5cc12e823f0cb2))) (q (q (w 0xf1439684c90946 0x10842c081c9091e 0x115c39a864d082e 0x1b6211fc6550c6a) (w 0x8fc19142cd8dc6 0x115e17a8318847f 0x1084245849f0e75 0x8322c0c3c1078a)) (q (w 0x122c2be840508ba 0x19c1ac8477036e 0xd943ea85af0b42 0x18d42c083e9065a) (w 0x836191823f0caa 0x18ba2bec73908cd 0xc722c0c62d02a2 0x35c17a81390ca6)))) (q (q (q (w 0x132431782c10bb6 0x124c23b82970db2 0x16841c3820d0d3a 0xc8c32a8423047e) (w 0x1bc40e0857c852f 0x1acc211847b0926 0xc8c32a81c9052e 0x13ee1e484fa852f)) (q (w 0x8fc32a88470b01 0x51439682970646 0xfaa14bc655052e 0x51411f865509f6) (w 0x10fc11a846089f7 0xc8c32a84950322 0x13ec2c0860d052e 0x11dc3c84495847e))) (q (q (w 0x176e21f87bd0afb 0x10842ed87990321 0x18340a58581092a 0xc8c11f865509f6) (w 0x204c09b4495852e 0x13ee26483b10792 0x18d423b83c10d59 0x168427d86550646)) (q (w 0x83424a8635047e 0x6dc3a144fb8caa 0xfa419683188b03 0x4dc26983b10a32) (w 0x141209bc2f50eb6 0x13ec2c083e906be 0xc8c32a86350392 0x128c1af862689a7))))) (q (q (q (q (w 0xf2438983e909a6 0x160409b810f0b2a 0x8fc0e485a109f6 0x18d424a8297041a) (w 0x16fa09bc6550646 0xafa09bc1370392 0x19d42f6843d0596 0x1bb20e4c1b70b7e)) (q (w 0x125c245420d84ae 0x10fc0c8423f88be 0xb2e11f8423052f 0xc8e11f84230321) (w 0x128c14c83810dad 0x184c15f8477091e 0x214352832705f6 0xf14306820c892b))) (q (q (w 0x4dc13c84890946 0x1c2c15f44978842 0x125c24744d388ee 0x7cc11a821509a6) (w 0x2ac004849508c6 0x108421182cb0646 0x51410640ab847e 0xe5405a8105092b)) (q (w 0x108c13c829901c6 0x125e09b8463042a 0x195c08481470abd 0xc8405f80b50286) (w 0x56a0a3c6d9072a 0x2dc058860d0cae 0xafc189814701e2 0x123c32784770932)))) (q (q (q (w 0x108c01881f3092e 0x16bc29584d50842 0x8d411680ab0a86 0x118c10a8323047e) (w 0x163a055c1370596 0x2c62e885b90aaa 0x56a055c4f10155 0x1dc030c15300c2)) (q (w 0x51c0518060828f 0x14ac35284d50c0e 0x16bc34f83730012 0x9642ac8679071a) (w 0x97c0c781370936 0x10f415f845904ba 0xa3c21181b10842 0x1e641cd8479091e))) (q (q (w 0x832030c23f0156 0x51e16b80a3826e 0x54e3b8808f096d 0x2c416085570e35) (w 0x8e403f832909a2 0x8541e6814702a6 0x6c403084630946 0x101409b871d09e2)) (q (w 0x9e43cc818f0846 0x11e4247825d051e 0x72411f84210156 0xac412b84fc80c3) (w 0xa7c30680ab826e 0x51e09b82568163 0x4dc0a9c3d50b81 0xd5c1a9860d065a)))))) (q (q (q (q (q (w 0x8e623b83de82b7 0x8fe1a78675079a 0x2aa0adc15b00c1 0x9e40584257853e) (w 0xf7c247835706a6 0xac2058c3b101ba 0x2c40ad425f826e 0x51405540b180c2)) (q (w 0x188204dc29f0136 0x394004815b810a 0xa6404d8257028a 0xa6204dc27904ba) (w 0x3960c781db02b6 0x3940c882950385 0x8fc1d88153028a 0x1a7422e809b07be))) (q (q (w 0x374354848b091e 0xd5c196813703f6 0x1b0204dc34906a6 0x1d5c1fe80e58006) (w 0x374245845d0422 0x26e04d85af011e 0x9bc3de81870281 0x54e04782110322)) (q (w 0x1c7c014800300d9 0x1407a86fa82b7 0x8fe32c800883b7 0x8fc00380f90ef9) (w 0x56e245815b03b6 0x64434a87bd030d 0x56c04580f90f06 0xd4c1ab867502a6)))) (q (q (q (w 0x1aa41c38349069e 0xa4c147848b08ba 0x2c406e809b091e 0x16fc030c1c900c2) (w 0x26e10e84c08117 0x120206ec65f094d 0x54e253820d0cbe 0x129a0adc35708c5)) (q (w 0x1d2c1f541c98862 0x106c23241db8c56 0x122c3078492847f 0xac628084a684af) (w 0xf12165c1730c75 0xf92189c82f07b6 0x10643d043218672 0x76a191c3c50782))) (q (q (w 0x9941fd434f82f2 0xe6e318852a871b 0x117c10a84050bcd 0x1c0c19443db88c6) (w 0x72617a81c887f7 0x81220cc2f5075d 0xcc428844238cf6 0x4dc2274331866a)) (q (w 0x10c610a820c866b 0x116607980fb0011 0x10ca232c1370a51 0xa042e342b18562) (w 0x1174028820e8867 0x3e43b887190cfe 0x10fc32d44798106 0x1c418e44818316))))) (q (q (q (q (w 0xb4e16984d0863b 0x21742c681510b49 0x12661f785d0892f 0x472269c74b09d9) (w 0x4dc29144ed8bf2 0x13ee09b852a89e3 0x123c291c38306e9 0xf6609b83d88a53)) (q (w 0x15562bf85c90ba5 0x1560018055013d 0x115204fc21d0419 0xc6a2afc137043a) (w 0x5ec411457f867a 0x1726149849282f7 0x23c31180b70281 0x1af404e86a4816f))) (q (q (w 0x6440cf80988bcf 0xcac18383288bdb 0x18618a8060860f 0x1712275c65109d5) (w 0x45c0c04607843a 0x183e25888188303 0xba190c4af0641 0x5f4411402f8956)) (q (w 0x120e256848282fb 0x175a02ac18b00a9 0x12bc2ef44ab825e 0x177e00286948baf) (w 0x1302275c00309d5 0x12c431b44c18962 0x1136259844c8c43 0xf6a04dc4b10135)))) (q (q (q (w 0x4dc15943db895a 0xbe23f802e8567 0x17a2254c4a90b45 0x19142d744ad895e) (w 0xad43028215095f 0x12ce140859e8963 0x1d022d1c2151049 0x1dec3bc82d10006)) (q (w 0x177439983268bd3 0xeec1dc850a8bbb 0xea4086881a8773 0x126416943bb875e) (w 0x29c2e042d38ba2 0x46c020812c814f 0xa2c2e340418242 0x941cb411b8b12))) (q (q (w 0x1d6a090c2d50806 0x1c049428b9026 0x1ac43ad4093800a 0xe5e113815285ab) (w 0x16ca259c4b30b55 0x89c2b844338866 0x10409345a98b52 0x49e1a981488083)) (q (w 0x213c2cc815f0af5 0x189e2d8844e82bf 0xb2433a83f90d05 0xfe62b084648593) (w 0x1096175845d0849 0x97412084d30555 0x9760e284890946 0xfa40e2835b0481))))))) (q (q (q (q (q (q (w 0x105c1e2825d1086 0x131c14541c5883a 0x16fc09b84df09ae 0x9760a282418b42) (w 0x1ee428242ab813a 0x69c29e861c898f 0x11f41a382b9098e 0x134e11e818f057a)) (q (w 0x84c04985230f61 0x24c1fe86d88127 0xaac0bc84d304ae 0xaf423e81eb0316) (w 0x27411e8347031e 0x197c22a85c48127 0x95c2028137094e 0x109424487f48557))) (q (q (w 0x187426343fd8316 0x24c1e882ab07fa 0xcb40c58215047a 0x11f415c83eb013a) (w 0xd1c0c784a3057a 0x24e0f881f507d2 0x62c17584690f81 0x27439587c68557)) (q (w 0x7c40fa83e907d6 0x9c18f875087fb 0x128c1c181eb0722 0xfa41f5809d0f8e) (w 0x8f41fe81f103ea 0x7ae1f483eb013a 0xa640bc81730481 0x7ac23e811d0926)))) (q (q (q (w 0x2740a2818b031e 0xfa404982ab07d6 0x7ae0f881f50946 0x17c2120c6f1057d) (w 0x1154229840b0812 0x12f421b84108533 0x114c14c81b90bb2 0x113c12985c508aa)) (q (w 0x1c34253865f0146 0x8f430e824106ee 0x24c15581eb026e 0xcb425181dd042a) (w 0xfa41f5809d028a 0x812049c1f103ea 0x34407c878d0986 0x1be416081930ffa))) (q (q (w 0x16bc28283ff0802 0xd7c1a983830e1a 0x24c264845d045a 0x128c0c5818f042a) (w 0xfac04e8145065a 0x24e0f881f507d2 0x24c1e086df0789 0x7d60a280a283d7)) (q (w 0xf14173827907da 0x8540f586d90926 0xfb20f5c0930782 0xe641e282e7092a) (w 0x4dc345866701da 0x7ac049821504f2 0xc4c0d783e6847b 0x62c10a825d0456))))) (q (q (q (q (w 0x514391823d0792 0x137c28186f107da 0x7ac09b83c50db6 0x1ed2120c18f0126) (w 0x9043c483e701f2 0xfb40a284df0a06 0xf1411e82150de2 0x63c04981eb026e)) (q (w 0x4ce03381328127 0x165a11ec33d0ab5 0x9061f0853b076e 0x97617f83030859) (w 0xa66228830f0d41 0xaae2c181610b19 0xaac0b3815d0b31 0x59e1f785c282bb))) (q (q (w 0x84c3a8802901c9 0x37c3a440e5811e 0x1a9c09f856709d2 0xd541a9867a81bf) (w 0x72e0e582ee8557 0x14ea177c7e90421 0x11520b2c33b02ca 0x19400a40dd81ba)) (q (w 0x16c410642ff8436 0xbfe17f84de8607 0xc2a18fc0050f45 0xc046430b8cea) (w 0xd7e10e85d6811b 0x19a41c182fb0bf5 0x54c2b243e78722 0x11741fd4153843a)))) (q (q (q (w 0xfee16887190ef2 0x1faa081c1030a09 0x121c1f143fd82de 0x554113820c87ff) (w 0xf241f5420d826e 0x102609b85e48803 0x44c25f80af075d 0x12fa057c52b0a42)) (q (w 0x9542774411826e 0x10960b0856a84ab 0x113e19580510d81 0x712243c6990c15) (w 0xa9c19481eb08b6 0x71616887190bee 0x1464153c137094d 0x1d3a24ac6f50913))) (q (q (w 0xfa2253c81d00a2 0x126c33c44bf8792 0x134e15c85508987 0x10a62fe80670851) (w 0xc62164c2bb0591 0xd4c31e44ef874e 0xe6e1cd86f48a47 0xb5a295c3c90ac5)) (q (w 0x191a200c1450802 0x221d9c3b3076a 0x1e639480790eee 0x1622266c4f30999) (w 0xd4c19344f381ae 0xaec174830a8a7b 0xb841cd42bb884e 0x12e427382c30a12)))))) (q (q (q (q (q (w 0x155c17a82b103a6 0x28a170c13709a2 0xb52174c4b30b52 0x37216ac13700e2) (w 0x5442b640dd826e 0x5542c241518ae2 0x170a0a8c15102c6 0xad20aac5c50d5e)) (q (w 0x4dc1f24163826e 0xc2e09b8452856b 0x11521cdc13707c5 0x4dc1f043e3826e) (w 0x9ae09b826a87c3 0x13421f2c13709bd 0x4dc29d4427826e 0x115609b854888a7))) (q (q (w 0x1e3a259c1370a95 0x4dc1ea44d1826e 0x133e09b84ce87ab 0x15ba26fc1370cc5) (w 0x4dc2b944e7826e 0x121609b84848a13 0x173a0a6c1370299 0x4dc0ab453b826e)) (q (w 0xb609b802c82af 0x82a025c1370095 0x4dc289420b826e 0x152609b86808a27) (w 0x9d200ac1370029 0x4dc0504275826e 0xac609b82b08143 0x12c20e4c1370391)))) (q (q (q (w 0x4dc16944b1826e 0x90609b824085a7 0xe5a2a5c1370c4d 0x4dc11e4397826e) (w 0x10c609b8430847b 0x27a17fc13705fd 0x4dc181409f826e 0xffe09b83fe8607)) (q (w 0x5920a9c13702a5 0x4dc0574165826e 0x4de09b8424815f 0x1f12212c5f30b41) (w 0xa4c247839301da 0x154631984268727 0x19221b4c36906e9 0x144322455b8232))) (q (q (w 0x1586047867f0012 0x1924068855104d9 0x64c05182150d7a 0x1fbc074817e8aa3) (w 0x20c2a881450282 0x2740e2836a82ff 0x158423c87270de2 0xb443378753060e)) (q (w 0x27604180070006 0x85402681f509c1 0x20c0bf87cf0426 0x5fe2c880a28107) (w 0x716074827f0b11 0x6a40e280830011 0xfbc217408381e2 0x32c09541a9854e))))) (q (q (q (q (w 0x7160e485be8197 0x13f20e4c1cd086a 0x1f8c30b41f5828e 0xb460f781d90392) (w 0x170409b84550b35 0xfbe22a85c286d7 0x178c13684cd01fd 0x34422a85b90b1e)) (q (w 0x31c0a283950b22 0x4a42f680c3070a 0x1841b580cb0256 0xb043e7819305a2) (w 0xcac2ee832d08b6 0x10c0248149024e 0x7640eb87e3009a 0x7240f7849d0936))) (q (q (w 0xc3c0a481d88087 0x7bc0e480430886 0x12620387de8087 0x30e2e188590b65) (w 0xf82065c3431011 0x11d207fc5c10f4a 0x12b42df41298a9e 0x5020a4c5c50b82)) (q (w 0xe2c23e41c98046 0x7be08c861e83af 0x1b42168c3c307d5 0x1e941ea405d80ba) (w 0xefc218430f8b82 0xd0e210843f08ce 0x118a1b1c3630e2d 0x1ef40af835d046a)))) (q (q (q (w 0x10fc0c7847d057e 0x5143e9810686bb 0x1d640ae870101d2 0xaa421f815f0296) (w 0x1cb40c5818f0536 0x1cb21b5c14504c6 0xb341e643bf828a 0x75c09642cd8796)) (q (w 0x7cc0af82cd0946 0x10fc0a2818f046a 0x240598054825b 0x62c0c786d701e2) (w 0x15c3aa804080ab 0x48401580550296 0xe2c1c187fd10d2 0x15e0a2818f0946))) (q (q (w 0x52c09080550729 0x15c1e5838102be 0x1e9c372848106ba 0xefc0a2843f025a) (w 0x5842e0405586d6 0xefc15480578b2a 0x4861e7847a8167 0x1144090857d0945)) (q (w 0x2cc0af823502b6 0xd8a059c43f00aa 0x48621f85db0842 0x15da096c4e90b5d) (w 0x154059812102d2 0x131a02ac3bf0b82 0x2032059c3150de2 0x4860c58451045a)))))))) (q (q (q (q (q (q (q (w 0x484059878b098d 0x128c23b808b062a 0x586154843f04c6 0x58402a83430799) (w 0xf2c38a849483af 0x5840eb832d0116 0xf3437186dc82c3 0xcb424a41d7887e)) (q (w 0x98c21985bf07b6 0x1541c882c10aba 0x63c23e838308de 0xaa40eb84a302c2) (w 0x75e0b085c7087e 0x120410a823b0b8d 0x5860b0805503ae 0xe520ebc27b0549))) (q (q (w 0xcb418741f38bd6 0x60c11a82cd88c6 0x60e0b08055087e 0x7ce37581cb03e5) (w 0x16842bb81330b7d 0xd640f980d10b2a 0x118c2308523065a 0x60c04988210902)) (q (w 0xa6c0b08055087e 0x4ce0c58263031e 0xdd405a81cb0211 0x3a436b86f703e6) (w 0xa6c21f848108c2 0x4260c7818b04c6 0x2d43ec87ab0d99 0x1b5c1cc838106ea)))) (q (q (q (w 0x4240f884a3079e 0x5cc0b880e90ffa 0xa6c0b0843f0266 0x2d60c58263031e) (w 0x426131821502fd 0x9b405181ff08ad 0xa9c28c83e509ee 0x60e37384948267)) (q (w 0x98c2c8813301a2 0xd4c2a34133865a 0x42423181330b7e 0x2d40b08055087e) (w 0x1cb421882cc816b 0x15421f82630866 0x207205ac0b502c2 0x2cc045410983aa))) (q (q (w 0x98c05a8121057a 0x11d2059c43f08c6 0x12f42a78535071a 0x4ce13d827d09b6) (w 0x170423b83c107bd 0xcb40598137057e 0x2ac3728463053e 0x155c2a681330862)) (q (w 0x16542e18167084e 0x111405a847f0242 0x15421f81dd04c6 0x86435a405582c2) (w 0x41c0e388508167 0x94c15240b58712 0x183c1af81e90372 0x140c19c86ab0c0a))))) (q (q (q (q (w 0xc84293865f0a5a 0x1adc1308190820f 0x8c41168161906e 0x6e63598256831f) (w 0x97a0e3c09f0ba5 0x23401741cb8502 0x3ee07d831e83ab 0xb2065c0cb07a9)) (q (w 0x1cbc3bc41f18cba 0x18042fd41f38d22 0x1dc00441ff8592 0x8c632e80bb0656) (w 0x514306811d07d9 0x168411880d109e2 0x344278423580c6 0x9da130c0630b42))) (q (q (w 0x98414dc145024a 0xe141188047007e 0x2ec00482350702 0x19427842318cba) (w 0x8c6118832a846b 0x3b40a882350aed 0x47211ac0d10b42 0xeec0958185070a)) (q (w 0xebc1d488130762 0x98614f83f906da 0x11413081510669 0x13c10782150652) (w 0x2ec32e800900a2 0xbc407682350b5e 0x2ec36585a10462 0x1cfa0a8c2310cba)))) (q (q (q (w 0x27c2e2420f8cba 0x1a4402581c6846b 0x1de42d784970706 0xd542ff835706a2) (w 0x3b432e83290426 0x54403b826f04f2 0x8c41078051041e 0x1714202855e81db)) (q (w 0x11b424c802d0922 0x51c21385450a9a 0x1de413885af0486 0xcb432e836d0426) (w 0x101c16941c78706 0x12c2ea85d30ba2 0x83e0c986b90922 0x71c10781f30bed))) (q (q (w 0xd5c1a883830cba 0x3b419483550bfe 0x8c4028815100ee 0x546409841081db) (w 0x2ec32e80ed0011 0x11c01f829a81db 0x1140278124838f 0x14a107c17903e7)) (q (w 0xe3c076405382ee 0xaac03283f681db 0x113c109406586aa 0x1dec1fd84a68463) (w 0x10cc10583e48487 0x113c3a842618b66 0x1d0412181b3010e 0x14c0a581508367)))))) (q (q (q (q (q (w 0x198403b832b009e 0x9407e85590366 0x168407680d10e82 0xe041c282bd0176) (w 0x8c2012c38f0db2 0x14c2f94077810e 0xfc19540538b96 0xeaa092c12503e6)) (q (w 0x51409288130f4a 0x13c195405380a6 0x13542908053008e 0x3f403b85af09f6) (w 0x16841b680d10006 0x1b641c083850176 0x960768025071e 0xbf4004801f0655))) (q (q (w 0x1b6415e80bb004a 0x2ec3fc4025871e 0xbf2029c38f0d82 0x1b203bc3250a1a) (w 0x242036c077068e 0x1b400f80fd02fa 0xe3c07680bb00a6 0x194278401f804a)) (q (w 0xd4c1aa85af05d2 0x4741c083eb028a 0x7c1c780d109d6 0xfa2029c02501da) (w 0x19601280bb0f26 0xe04294810107d5 0x940298065023a 0x3b400f800301fa)))) (q (q (q (w 0x83c19540538176 0xba2032c1c704ee 0xfac080848f04c2 0xc241c2838300ca) (w 0xd341aa811d06a6 0x21c3a7832900a2 0x7c00180fd00a6 0x344076838f004a)) (q (w 0x2743a8401f8176 0xe3c004869300a2 0x7c04780bb01ee 0x1dec348817e804b) (w 0xd340a2817301ee 0x474155838306a6 0x9601285af003e 0xfaa029c38f0e4d))) (q (q (w 0x9608e8381004a 0xe3c1f6813b0651 0x7c07c8025003e 0x19607c801e804b) (w 0x16ba036c1f50961 0x122c22e84090ede 0x1de1ab857b0cd2 0x2ac23982231009)) (q (w 0x102415884b302fe 0x16dc2c6827f0932 0x20c0d640878baa 0xd5c2bd8077010e) (w 0x174c0ff83290706 0xd417d805100da 0x3dc1c7866b0c86 0xc542db858d04fe))))) (q (q (q (q (w 0x9400f80bb06da 0x1672036c2f100ca 0xe6c14f83b70256 0x13f4292825f056a) (w 0xbf40278045028e 0x19d41a483850702 0x3dc05d8721065a 0x1b4030801f071e)) (q (w 0x123c1f38008808b 0x9e42c880f7071e 0x19400f80bb008a 0x7c07b873e808b) (w 0x164405d852880db 0x344136807784f2 0x1294162858e810f 0x27a043c0870332))) (q (q (w 0x18cc04385bb00ee 0x1de0a384fd084e 0x1dc043c7510b5d 0x1b404280f700ca) (w 0x1b1c2704077803e 0x1c643bd82eb0ac2 0x9405d80770c7a 0x7c03680f700ca)) (q (w 0x1b402782fb00a2 0x9600f80e9008a 0x3dc19580850011 0x7c05d8025071e) (w 0x940a28052804b 0xdd200fc01f00da 0x7c3374025857a 0x1b8c343401f8aba)))) (q (q (q (w 0x58c2d18138808b 0xfa2027c50309ae 0x4543ad4051893e 0xcbc1cd405380d6) (w 0x1ae1ab807a80cb 0xa941db82af0195 0x1eb2036c221044a 0x45c00380050302)) (q (w 0x1c400a407781de 0x36c1d9407b87ca 0xf8426a833300a6 0x1252048c4fb08a6) (w 0x2761ee83b305b6 0x17d205dc4890ced 0x2fc36b40cb83f6 0x3be0b6813e81db))) (q (q (w 0xb4207ec1450eed 0x1b543fb410182f2 0x8404c411585ea 0x4761a984ec8043) (w 0x1fdc21681e50971 0x1a4101412585ea 0x14cc153412b8436 0x8cc12c413b8fbe)) (q (w 0x1f6c004413f834e 0x5e61a585ae82a3 0xc8412982e30825 0x13f429282b302c6) (w 0x5fe12a876a82fb 0xdc428882f90001 0x144c27383ad001e 0x148408780a10822))))))) (q (q (q (q (q (q (w 0x8dc11f400189f6 0x3541da8486801f 0xb1c17984dc8143 0x149428a831b0632) (w 0x4e406a80a10736 0xe8c1cf84d700a6 0x7a40be40a18672 0x115a06ac3e30616)) (q (w 0x28619c80a10a3a 0xeca09cc4ef0ad1 0xc6400982db096a 0x14c08983a7062e) (w 0x2441ce864682fb 0x13ec26a805301b6 0x36e00a83e48123 0xe520d6c6f10e95))) (q (q (w 0x722067c0cf0b4e 0x16ba07bc0f7028a 0x5642e041b3896e 0x7400d839882b3) (w 0x7607b84008037 0x84410981c110ad 0x1d2c1ba82ec8383 0x41400280c707d6)) (q (w 0x6c0a2801d01d6 0x51400e80eb019e 0xafa00ec01b000a 0x141678027004a) (w 0x5140758105018e 0x740a584970036 0x3b408f400581ee 0x3a40a2813d02ba)))) (q (q (q (w 0x1cc0a0401b82ba 0x5740af80e90036 0x51403c401b828a 0x3f4004401d8036) (w 0x70c0a281ef000a 0xfaa002c01b003a 0x1864346401b835a 0x6c08580e90dae)) (q (w 0x1a2200ec14507d6 0x1b5c367813d008e 0x72012c10b01d2 0xcfc0a283eb078e) (w 0x760028145004a 0x12012c5670b5d 0xb5a002c01d06c2 0x7618980050a72))) (q (q (w 0x7413b81450035 0x6e0028159000a 0xcfa00ec0810b5d 0x1600281590036) (w 0xe5415f80bf00b1 0x6e07180c50d8a 0x1e2013c2330b5d 0x9fc11a405982da)) (q (w 0x1e610e80da80e7 0xc3428023096d 0x114c28f853a8007 0x4400984548047) (w 0xe401d82b08023 0xe611685ae8027 0x53a01dc2c10d85 0x7043b54081814a))))) (q (q (q (q (w 0x3163038204814b 0x2960d3817f0149 0xcb419d813f0aed 0x292063c5c1092a) (w 0x10443ad80d100c6 0x31a052c4fb09aa 0x1bc283403b8076 0x24401184f1073a)) (q (w 0x171c05183d3042a 0x44c2d985490866 0x135402986290b82 0xf4c04840c789f6) (w 0x18a42a485c70b66 0x1704208809189f6 0xee002803b018e 0x9343388017099d))) (q (q (w 0x10fc0c881c505ea 0xc54231823f086a 0x85410c832d018f 0x44c2e380150272) (w 0xc5416a84ab0b82 0x1c427d863109aa 0x141f2803b0b5e 0x24604885c08077)) (q (w 0x133c08d8131009d 0x1b0c40982c1069e 0x13e1f281a7014a 0x1424067c5390aed) (w 0x15da06dc34f09e6 0x17cc35f84f3105e 0x85419180db1026 0xbd402785b30476)))) (q (q (q (w 0x13e2e384fb09aa 0x15dc10a8365018d 0xbfc00a82190226 0x16bc03882d507b2) (w 0x1401d83e5009e 0xc4c2bb40158b7e 0x5600f80148077 0x18c42d7817d0149)) (q (w 0x13ec0a983d509aa 0x17042e28339095a 0x16ba027c5bf0b8e 0x13a052c2d5014a) (w 0x914036404f802a 0x8ec04880ab04d6 0x10cc2e085c5073a 0x5242df85c70b66))) (q (q (w 0xdd41c28040818f 0x5dc1ca86db0036 0x13c00a80c68037 0x8f4142884c8083) (w 0x51c2a2820d0906 0x1714409810f019e 0xf942818621014a 0x542df85c70b8a)) (q (w 0x14e42f9404f8082 0x15dc052c31309e6 0x13ec10684d5018f 0x13c2d984330b8a) (w 0x146a00ac041002a 0x52020c227068a 0x11342e04015803e 0x52027c5c70866)))))) (q (q (q (q (q (w 0x1b4c37a4015800a 0x36e19c8152819f 0x1e52040c0810b5d 0x36c2e240e3871e) (w 0x16ba06dc5bf0b82 0x216c03c40e985de 0x170203cc12f0b8a 0x14fa075c5bf0cda)) (q (w 0x454057800b096a 0x152417a8053005e 0x171c2e085b302ce 0x13540a385250b7e) (w 0xc7c2d7400b89f6 0x3de07d802e81db 0x5423285370015 0x1484075400b888a))) (q (q (w 0x77c27c40eb89f6 0x72c1bf819704d6 0x170c0b380910476 0x98c2df85c70866) (w 0x109c2ab814709fa 0x48c00a84650a6e 0xef4032409181d6 0xa840c484bd0a16)) (q (w 0x11cc127846a80cb 0x24400540eb854a 0xbfc03585768017 0x171c017808d0b5e) (w 0x1e94000859480d7 0x48c07540018b82 0x8c1ce83a10002 0x65c0e5821503ce)))) (q (q (q (w 0x1ac2d984330476 0x59c2e185c10016 0x155c2e383e50a06 0x600a84270a9a) (w 0x12141ce847300d9 0x10cc027823b0396 0xed4288400b8b66 0x3dc06d85ae80d7)) (q (w 0x3ae00080150b8e 0x24607580910b65 0x24400a800103e1 0x171c00585c48123) (w 0x2440a3855309fa 0x16ba000c0150002 0x42e0400b8462 0xe84180819a8003))) (q (q (w 0x17fc229856906ee 0x16ba048c315065a 0x19c14540eb83aa 0x1c742df4067869e) (w 0x1354189857700ce 0xf4216406789f6 0x1f7c21a840f0352 0x7ec04c81930fd2)) (q (w 0x16fc09381d8807b 0x13cc11485090416 0xa8401e85b3032e 0x155c1f284450b2a) (w 0x28c0f38215084e 0xf207bc1fb0236 0x9aa01ec5ed049a 0x65c27982a5049e))))) (q (q (q (q (w 0x3dc091803d0b66 0x170c21385570ebe 0x28c0f3821502ce 0xa2a07bc0670236) (w 0x6a207ec12f10b6 0x101421a813b03fa 0x41610a882b02b6 0x15dc082853901f9)) (q (w 0x28c07b85af05fe 0x13ec26a80670236 0x1d7c01e40678b86 0x15dc17f821f0b5e) (w 0x10cc08d82150626 0x59c03380ab066a 0x155c00085c70b86 0x542328537084e))) (q (q (w 0x46c113803a807b 0x1f2a01dc0ab066a 0x78c2bb843905fe 0xa1414482ad0626) (w 0x51c2a2811b0502 0x2940ce403b8076 0x11cc2bb84d909c6 0x12141068221044a)) (q (w 0x6401d82350146 0x17140b3804902aa 0xf42e380010b86 0x13ec26a81470aa6) (w 0x600a84270aae 0x10ec1ce850b0a81 0xf541f0825d05be 0xd1411384c08077)))) (q (q (q (w 0x19e20c85b4807b 0x1622046c08d0b5d 0x2052c5770626 0x6dc15f4001800a) (w 0x814304828a81ef 0x16bc0c2878d0da2 0x4840fb822d0b92 0x8540dd87970322)) (q (w 0x215421e830d0622 0x1b8407b82bd0532 0x1e1c0c98417025e 0x1c1c40640f78002) (w 0x1a8400781910466 0x1c02007c4170d46 0x3dc007c00f036e 0x12542bc40f78002))) (q (q (w 0x51c2a283e3044e 0x11dc20286d90582 0x15da07ec001091e 0x101407e8279007a) (w 0x1bd42bc403d8b8a 0xb0427d820d0c62 0x122c23b82790db2 0x17042e2803d0926)) (q (w 0xf600080f70aaa 0x38c03a84590729 0x171419c85be81fb 0x42e2e080f7020b) (w 0x2e40e080fd0805 0x28408340fd834e 0x53403885c50b12 0x286038870507e2)))))))))) (q (q (q (q (w 0xa0c1ff84bd00d5 0x7741d1839f050e 0x6441af809b043a 0x1c3c05085cd0b16) (w 0x1712035c7050e6e 0x19dc28e85030c0a 0x11dc36c82c10b7e 0x1014249848b04f2)) (q (w 0x3f42d785c100d6 0x6c2c4406b8e6e 0x4d438980d101ae 0x18c41d887a502fa) (w 0x52427d83d509aa 0x26200dc12f0b66 0x6c0c581a1045e 0x401e810b00d6))) (q (q (w 0x16fa00dc5bf01ee 0x6c2d7821d00f6 0x6e07b85c50b82 0xf613e822502c5) (w 0x12d40e982c30639 0x4540f2853f09ca 0x14dc2a48053085a 0x149426a86310562)) (q (w 0x13ec17a8465015e 0x170c2df8167028e 0xa3c124406b888a 0x1ae00d806a80f7) (w 0xb0c05780530969 0xf5417a84d5013a 0x41427d8453092a 0x1ac00d85c30b7e)))) (q (q (w 0x38c201401b8b82 0x26e148818c80d7 0x95c14a829708a1 0x105c3598837031e) (w 0x151406a8334813b 0xdb436440a1828e 0xfba057c5050d22 0x5443b340d58dce)) (w 0x134311808f016e 0x522026c62301ca 0xdb412840b790c2 0x6bc47f0e4a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031647),(1,1433735),(2,33),(5,932353985658077230),(6,3033022500816123363345640462213086264139325454),(7,136905372786833),(8,6912335879),(9,6576889867),(10,16644890655),(13,123159126999071),(14,113809185431598),(15,1892559),(16,96768768704647),(17,72844274430684240670031904),(18,1085460979356147758),(19,132503030603822),(21,1008923428546789520),(22,9150666050926625734753),(23,1035928528602734689),(28,132503030833198),(29,7342531891865356536319212098256928),(30,1441214006856851488),(32,15200662114420499152913),(33,1941675),(34,9150670557827942711495),(36,1612355194636263462),(37,1117019163707097185),(38,8486434619096562925727),(39,9150593966939610742816),(40,134706081046736),(41,1288072926284996619),(42,16174653495),(43,15033663521),(44,10671595665),(46,4462655061344409536269463927890072),(48,16712081615),(50,58487999416265658161285799028348682269),(51,12766074740591309537306),(53,127007754477734),(54,4169401056005796036657),(57,1080894150293061657),(59,7600882812768327278739),(60,1080977163420958751),(61,136901480063123),(64,1117024664486862894),(65,1040427731861561399),(67,8486322022506594091054),(68,824246153520562329),(69,16712081486),(70,113811735502894),(72,60151806345425610737677810501297635334),(73,15100944557),(75,12987016787981905813536),(76,96768768704678),(77,136901480013993),(78,1121528813870039215),(79,62126165450784),(80,297139765346468063436345835552),(81,3758489632),(82,15099691024),(83,15033630753),(85,4026990624),(87,111834825873892274249203810),(88,1121528812259229774),(89,59485386977857125768472550465236992038),(90,547233880043450850055872970886),(91,74962256262181965846552608),(92,101167352152230),(93,360331405596942367),(96,69822218374790119299367046),(97,1612415122650497071),(98,1360219032015650830),(99,10552550950316739387408),(100,7859137233648148988040),(101,8486326530504804843567),(102,4462655056206179551408873255616652),(103,183624012529743),(106,15436267558),(107,921139224054214831197706272852),(109,8855446074954933985312),(110,62129386946608),(111,8892118861434395500689),(112,1035941174060400774),(113,116011832893606),(114,8486434619096563007647),(116,74962293209700666021363758),(117,8486434619642694344750),(118,100615381377070),(119,788217356501598353),(125,12282355847),(127,123155772014624),(128,123708950945945),(129,126457931768014),(130,131955220553809),(132,932341891634405515),(141,16644243513),(142,1121522766153654479),(146,109411402592772047920775174),(148,14759061656807043137586),(149,1360130521329647633),(150,720663361822449710),(153,7505377954691153512173338444095532),(155,6510215197),(163,413),(164,1080987069696376864),(169,4464621025927287398432),(171,927767363909312534),(172,15033679905),(176,1121528813869957288),(178,436897547668365329),(179,1884259),(188,87421443252270),(189,123708950945937),(191,1040432131384664214),(192,824246153520504977),(193,10066985039),(196,222104838832168),(202,31131758528153741401669642),(212,7248601130),(213,8523224525001301680266),(215,8486331036855224877224),(217,91268995694638),(220,1121523866067714200),(222,12416573609),(224,833264898855452814),(235,2250759512410848296988),(237,132506251952285),(245,136904298602669),(246,85221950218374),(251,1121528813870096557),(256,1360149213027319846),(262,62126165319697),(282,131945153814560),(284,9187564037178127950012),(285,66524144861216),(286,1657386792527716369),(288,7600761199081552543776),(301,116010826260627),(314,130872972157180921396854798),(325,1288115257482665998),(331,132507057422504),(338,274748167525040156),(339,424),(347,220457719136328),(349,9150670556178675261608),(354,11806425144171730042905),(357,123708950962329),(368,2089330850814179127970169289326602),(370,1085463728604979342),(383,25840670990353),(384,199018182058061),(385,1080959577744670752),(386,198465338834984),(387,113813212414094),(396,1504246261309063182),(408,1837530776011939919),(410,4026925088),(423,132506251927705),(428,132506252378321),(429,123709286916241),(432,15100797073),(435,8265136755452319170704),(436,8855450581309045489808),(447,199018517487658),(451,136905372393641),(457,16711606425),(459,4464621021529240764433),(471,190221015138330),(476,222657346338845),(478,1837521980522823709),(482,15101305032),(486,14832697501),(488,123709823377561),(490,53332488618016),(491,111230030769542853118722102),(498,432),(503,15435612198),(510,1013410532143898771),(516,30789479956497),(520,17594266632214),(527,136904701239465),(529,11142914363599129722894),(530,1288116365315801110),(531,420),(532,100955857835763100998164497),(537,16644489273),(544,9187564032779745624237),(551,113812742430862),(554,6912786470),(562,416),(564,136905641001160),(568,9150670554527864299720),(577,1441218403963764753),(582,1121523862846480534),(588,126458870390880),(596,544997684231733304),(599,932341891298746414),(601,7785431122),(602,213856219643910),(605,213308745809960),(606,224853617901608),(607,15101198493),(609,132507057791183),(610,3547439),(612,132506252443860),(613,3514641),(616,13577312602188029493265),(617,1117025214175772877),(618,3514655),(619,3547423),(621,220455571390504),(623,1441182670238515217),(634,1121528813467541680),(635,3547447),(637,428),(639,1085468127255666827),(640,3481963),(647,15101198536),(648,224306009833544),(651,67706302975003145121497238),(652,3481935),(656,3514715),(661,15100780625),(663,136904768413865),(664,12323141198251194712143),(667,3416427),(668,15100780689),(670,1085491219147604110),(673,126456119541907),(677,1080959577744703520),(678,3449203),(683,3449191),(685,788217356501565579),(690,544988887132012576),(703,12322933991431280402446),(704,1121528814205984993),(712,136351656902713),(713,544997681010171936),(726,55011991514685236757053486),(751,8486326528306452881555),(752,9150621011627119288416),(755,7637740264971633303691),(756,127007486034094),(758,824257699667894444),(759,96768432914478),(761,1288115257482666006),(763,136355549864143),(764,136905305669845),(767,116562259992721),(769,11142297321521979711530),(770,1441214006924009504),(775,1441214007192444960),(776,1013406134097330321),(777,100615985512590),(778,1396182408629731366),(781,8892366588004559020166),(782,127558852468911),(783,87971601793177),(786,123705729695897),(788,3514721),(789,132506252288160),(792,3514703),(796,87421711769734),(799,3481903),(800,136901480063142),(805,932341340804694166),(812,14295687315),(814,13893034119),(815,3481969),(818,87421711761561),(823,15503843478),(824,1918673076490464280582),(825,78620316123152),(829,131951059410991),(830,13893181590),(839,16710967353),(840,1121530463741853896),(843,1080992019109970070),(845,15101173920),(849,1121528813870252205),(857,16711999657),(861,824246703410528401),(876,1736902),(880,16711999689),(884,828762947488833683),(887,7637780809464249835658),(889,1657386792259280913),(893,100616455241874),(894,127005875232903),(895,15503794326),(899,136904768413877),(900,1918668573440794230794),(904,15101173963),(913,1695945),(918,16175079584),(920,136904701190297),(923,16711606453),(926,824246703410585742),(931,74960116147105199498666038),(934,1085463728873414798),(937,936862535235526815),(943,1117025214175502509),(944,98416425255046),(947,96218408771726),(956,15503843494),(958,8486326528305781686406),(962,190221686267930),(970,116010759012502),(975,74962293182692812152701078),(980,824256600088961162),(983,126456051818550),(987,716158662213771398),(988,1035944476689416392),(1003,8855364996965891448886),(1007,196819561537574),(1018,1040432681274695839),(1019,199018181943338),(1023,62871780364736984255660168),(1030,9187564043223361241256),(1033,10469236763),(1051,136905372786872),(1057,16711852216),(1072,136349643186265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394460,get4 s2394460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x35c23780cf0965 0x2bc16c82b70a9e 0x41404b837d0602 0x18c42e281670292) (w 0x109c2a684fb0c52 0x3fa04bc4650a6e 0x21840b240af90c2 0x33e2c485770b7e)) (q (w 0x16ba06bc19f0b5d 0x7ec04a40f7834a 0x3f60d385ae812b 0x16ba03ec07d0b5d) (w 0x81c2d740ff8412 0x23e04785ae820f 0x16ba03ac0750b5d 0x7ec3be410b8456))) (q (q (w 0x44e3af85ae821f 0x16ba08ac64b0b5d 0x1d342d7411f8dde 0x49e3a985ae8243) (w 0x16ba097c7ff0b5d 0x1fd42d741318c22 0x8601085ae826b 0x16ba09cc1fb1019)) (q (w 0x6f42d7413b8f52 0x5260fd81ae827f 0x3020a5c1fb0bbd 0x13fc2d740c183f6) (w 0x53e28b85ae829b 0x150a0a8c41f0b5d 0x179c2d7415583f6 0x5762f685ae82b7)))) (q (q (q (w 0x152a0afc1fb0bd1 0x7ec181416383f6 0x39607285ae82cb 0x16ba06fc0df0b5d) (w 0x20c2d7416d85ca 0x42608485ae8107 0x16ba0bbc55b0b5d 0x2642d7417d8ece)) (q (w 0x1de0fd80768133 0x16ba077c0ef0b5d 0x5fc2d7418b8382 0xe00185ae82ff) (w 0x16ba0c6c61d0b5d 0x1342d7409b8136 0x3ee07d85ae809b 0x123a04ec09d0b5d))) (q (q (w 0x15da0c7c41d08d2 0x21842c9819782f2 0x51c25480050082 0x171c2e285c30b82) (w 0xcd20cdc2630866 0x1642bb419d853e 0x5be0b781da833f 0xafa0d0c01b0b41)) (q (w 0x10a20d2c7230bf2 0x16fc2d080c7067a 0xbfc05240c78b8a 0x3ba039c5a100e6) (w 0x5a409685770c72 0x5142e080a700ae 0x162413f820c80af 0x29e0bd81010aee))))) (q (q (q (q (w 0x65a06fc17101bd 0x171c02780b7072e 0x13e2e081050b8a 0x18e205bc2270145) (w 0x4060b58665025a 0x2820a2c18f0925 0x17142df8105043a 0x15e02b81588143)) (q (w 0x20dc39882950321 0x5a600085a082b3 0xdbc055806d0145 0x11ac2598265048a) (w 0x1a44160846f08aa 0x69439182bd0db2 0x59c2e184270a9a 0x6840b485c10b8a))) (q (q (w 0x25c2df406d800a 0x4dc0eb40978b82 0x112422383350146 0x6a4160843907ea) (w 0x23c07281cd089e 0x109c2ab8263012e 0x1b40cd81670b86 0x13f42e2803d0b82)) (q (w 0x352036c005028e 0x25e20880d104ce 0x16242bb827f016d 0x1c8c34840e582ea) (w 0x204a09bc46b08de 0x409b8097014e 0x17140b384270a9a 0xb2c072804c812f)))) (q (q (q (w 0x171413180970b42 0x674251404d80da 0x1e1418c83b10896 0x11bc1708013006e) (w 0x11b4235837b06e2 0x153427d85210c62 0x10e421a837f084e 0x14dc17a842d086e)) (q (w 0xde4198406d88ca 0xdc3c283af0632 0x91438484bd0026 0xbd4216843900da) (w 0x18c402685bf06fe 0x119429b84fb0a42 0x171401e81670b86 0x4e002814709fa))) (q (q (w 0x19c426d82470251 0x31410081e10022 0x101c205860f04f6 0x30c2e282350332) (w 0x13f413185c302ce 0x155c1f284c5028e 0x1400984270a9a 0x17dc1b0804e8023)) (q (w 0x168411d82270aee 0x4413180150b8e 0x7c0d040138b8a 0x4140c140158022) (w 0x54041866f0b7e 0xda201bc5c10022 0xd841ca8531017e 0xfa419680c70106)))))) (q (q (q (q (q (w 0x1b8400f83c50b7e 0x13ec31883e509ae 0x1401b80130022 0x5600a80730027) (w 0xde1f8815f0141 0xdc2e081730d35 0x18142198279028a 0x16240a384fd0b8a)) (q (w 0x98c2e28593058a 0x4c0a384fd0022 0xc62008c005002a 0x8f4034833d0856) (w 0x5f408a40138256 0xd041ea4015811e 0x120c25e83bd0a22 0x40412285770b2a))) (q (q (w 0xe741d0861502f2 0x264011819310c2 0x13f427b821503ce 0x51c1f2823b0156) (w 0x10cc2e3801100aa 0x170400085a104c6 0x5cc396403780ae 0xcdc1dc8784807b)) (q (w 0x16fc17b83190222 0x7642f784af00c6 0x162406c84b5006a 0xa9425d8189007a) (w 0x34409885770446 0x9a41368247048a 0x8540f380990326 0x2ac27b86310a42)))) (q (q (q (w 0xf9427d80050476 0x10cc2e3801100aa 0xdc00085a104c6 0x10240cf8168806b) (w 0x6a201bc281006a 0x5c1de86710076 0x2b412284bd081a 0x59c2ca80c307de)) (q (w 0x170c0cc826d0c2a 0xa04008844504c6 0x109c2ab83e509ee 0x86410b84650a6e) (w 0x1942ca40178476 0xe741d0801f0b7e 0xdc2e080170046 0x13ec31482810156))) (q (q (w 0x86410b82150022 0x142e380350476 0x5a41b08576802f 0xd41408409002e) (w 0x2c200bc0050b8e 0x6c0088017062a 0x91415240358b42 0x6c413481b5006f)) (q (w 0x79c04c80210326 0x98c05580a3042a 0xf9427b801100aa 0xd4080858904fe) (w 0x5440b0403b8246 0x5c02a803b007b 0xc1420a403b8022 0xfbc3ef81b505ba))))) (q (q (q (q (w 0x26401081930362 0x28c15182a1042a 0x11fc02a84450156 0x5c21385570b86) (w 0x15da010c2630022 0xa8c06f8335043e 0x8413f81330b12 0x155c2a68167006a)) (q (w 0x11fc22285c3084e 0xec2ca8011002e 0x5c0088055007a 0x79c10c80368043) (w 0x13dc05580a304d2 0x85c301403587ca 0xa840594037839e 0x4cc05580a3006a))) (q (q (w 0x11fc008844502ce 0x109c2a685570332 0x5c1f284c5006e 0x1acc09c40358b86) (w 0x98c0108035006f 0x1322010c0170022 0x13d41e283e90472 0x2ac14f80a3042a)) (q (w 0xd600880170042 0xd3c19a82a30b29 0x4cc0528589043e 0x59c2e1803504fe) (w 0x8423f8011088a 0x5c213854d0aae 0x105c0ac81b88043 0x4402a82630042)))) (q (q (q (w 0x1102008c005002e 0x3dc0d940178072 0x45404781170012 0x16ac07585a48043) (w 0xd600080110b3e 0x641608091024d 0x12420383f50aea 0x16f42dc87af0082)) (q (w 0x51c00885bb0b6e 0x119429b84270aae 0xb040054019806a 0x178402483f50326) (w 0x174c2e885d50932 0x23c00c808d005a 0x2e2138557006a 0x2a00cc1770041))) (q (q (w 0x442d9400b8bee 0x64c0c580b88043 0xb618382c107de 0x61415483cd00b9) (w 0xb4031801d0516 0x1c8c0d28393057a 0x8439b809b0322 0x16841f284d70016)) (q (w 0x17fc02d812e803b 0xaf401981870216 0xe4c39181410032 0x64432e80f9034a) (w 0x7404d808f0e6e 0x572005c00b0042 0x7c00540198212 0x7607e87788017))))))) (q (q (q (q (q (q (w 0x2da005c0050015 0xb62e285770236 0x1c4417e81eb0031 0x1cdc08e8191064e) (w 0x143a00cc09b0016 0x5a40058723023a 0x641b0802c8067 0xcc1658021011e)) (q (w 0x2e00f80050016 0xbc421684350089 0x661a9853d0652 0xc540b480b10015) (w 0xc406481868067 0x504309815b0232 0xc615f808f01f2 0xa3408b8121030d))) (q (q (w 0xc408f800903b2 0x50400a80d70322 0x2c07c86130cfa 0x19f4238808d011e) (w 0x56005811301f2 0x53415d84c308bd 0xd4c29e84d305fa 0x23c010800b002a)) (q (w 0x2c18a808b0066 0x43a005c021003a 0x3e430980cb017a 0x2a40ca40158016) (w 0x8400a8168803b 0x170c00e8008802b 0x58c12981e103a2 0x108c33d820302ca)))) (q (q (q (w 0x54031807f010a 0x2c1f284c502d2 0x5432e8020802b 0x760738274802b) (w 0x6200ac0050029 0x46a00ac01502ce 0x5433984090596 0xc542e3802f0b82)) (q (w 0x119429b81690002 0x8432e80210016 0x18400ac01f000a 0x5240df852e8033) (w 0x2c00a87370172 0x442d9823504f2 0x1400c801f0016 0xe543b0813a8017))) (q (q (w 0x6600581a0802b 0x3f407d806b0029 0x6e005801a802b 0x1e540c980f901a9) (w 0x6400fc0f9072a 0x1ac1ca402f8042 0x6407c802f01fa 0x3f4070402f8042)) (q (w 0x2c07d80f90df6 0x27c34780dc8063 0x1f5c0a985bd043a 0x442dd800b005e) (w 0x2c06d85c68067 0x1cdc1254035805e 0x18c1398613017a 0x87404f827504f2))))) (q (q (q (q (w 0xcc07c802f07ca 0x17042e280350032 0xbe00585be8033 0x101c2a2836107ad) (w 0x16ec2dc85bd028e 0x2c00c80110b3e 0x189401640018002 0xe5409880e1017e)) (q (w 0x400c80fb01f2 0xfba000c00b02d2 0xe643ca82c10326 0x1092016c021072a) (w 0xdd408183e90792 0xb406880f30bf2 0x2c01083e509ae 0x4c2016c0190002))) (q (q (w 0xce016801901f2 0x3fc02f84a103f1 0x184c15c83e900a2 0x1ee424582e70126) (w 0x1a5c1cc8795017e 0x1ec0c88659072a 0xc407c800707fa 0x3b201ac09b0016)) (q (w 0xcc01a403981ea 0xb400c80010042 0x2c03c85a08003 0x1aea019c001005b) (w 0x8401981750296 0x1bea019c0190002 0x5541cc80e10052 0xd6a014c00b01f2)))) (q (q (q (w 0x27c13c83ed1086 0x15fc1f98204806b 0x170c2bb86f300d2 0x19ec32f800b0b7e) (w 0xcc153863f0a32 0x204000c5c50002 0x1d40c540338042 0x3f432080b9002a)) (q (w 0x1a3c05140158002 0x16fc2bb822709a2 0x54153865f0016 0x562e280210066) (w 0x189439e80470355 0x27c13c811b02e6 0x8400081690032 0x52000c5c5002a))) (q (q (w 0x5d401a402d805a 0xbc00985768067 0x18c400c802d0066 0xa9c31f865f09f6) (w 0x62e280150002 0x7b2009c1810f6d 0xa4c30f873d0dd2 0x60028000802b)) (q (w 0x5a400cc3930041 0xbe0458000805b 0x12fc19684290aed 0x14641f284d70a72) (w 0x34c0924033854e 0xa2c2f9805300de 0x135c016858902ce 0xcc232853707ca)))))) (q (q (q (q (q (w 0xb60b4801b005e 0x1c405d852b0515 0xb0427d84d5005e 0x2c0ab80d10732) (w 0x16840b4801b005a 0x105c0c6809c805b 0xa5c2c0402f8002 0xce20b8707070e)) (q (w 0x5a4016801b0042 0x6e00285a10002 0x16442c383a50045 0x400885b70b7a) (w 0x402180e88047 0x1f406f80270046 0x8e000801b004a 0xe54086836d00cd))) (q (q (w 0x14842b287470a62 0xa9c27d833b0a32 0x16dc2da85bd0aea 0x12a012c00b0022) (w 0x8c01285c101f6 0xa1400640238036 0x120c09582050aca 0x1a410d833b0812)) (q (w 0x132c00585bf0aee 0x13140a384fd09f6 0xa4010400d87ca 0x16ca011c01b0046) (w 0x4403e816d01fa 0xe52013c01b0002 0x3f420180f901c6 0x8c00d8027004a)))) (q (q (q (w 0x4f405f86ba804b 0x2bc07c8171072a 0x8400d86fd0026 0x33a009c5c10046) (w 0x1dc00481190112 0x8437e80250016 0x8e009801b0046 0x9042e383a50019)) (q (w 0x4c012800b0046 0xd8400d400d8b82 0x2d41e84013801a 0x5cc31583ed06b2) (w 0x6c0b9812d01ce 0x41c3cf40238002 0x2fc309813f06b2 0xe5412d83730f2a))) (q (q (w 0x400d80f90062 0xa72012c00d0042 0x106c07c813502fe 0x40128023031a) (w 0x6c00680210026 0x15dc08d84de801b 0x1a410d801c8047 0x2c2df85770046)) (q (w 0x4c0a383e509fa 0x1400d8021001a 0x1ebc0e687f6800b 0x14c407885ad010e) (w 0x18e407785750676 0x1464008800b0b6a 0x16dc00182a70a02 0x52001c02f0022))))) (q (q (q (q (w 0x186c1cc400d82d6 0x1ec1b98191002e 0xbc07c8031072a 0x5bc00180390136) (w 0xe00d80050002 0x7dc01583670199 0x123401f81910d46 0x105c37f81a30286)) (q (w 0x2408786fb0232 0x1dc000805901f2 0x40b7800d0016 0xc00d8021000a) (w 0x2437e80288013 0xe00d80030042 0x53a004c0190009 0x3e40188395017e))) (q (q (w 0x2400d80030042 0x6441ac80168013 0x4018807b0cb2 0x1400d80210136) (w 0x7c01040098012 0xdc000400d8036 0x50400380948023 0x3e400581870182)) (q (w 0x340078000800f 0xcc003400b800a 0x4437e83930016 0xc00080050036) (w 0xd0012 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h32 h55 h59 h61 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u45 := (R (R (R Z4055 u29 29) u93 93) u109 109)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have u53 := (R (R (R Z4060 u29 29) u93 93) u117 117)
  have u57 := (R (R (R Z4062 u29 29) u93 93) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394460 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1151 u31 31) u55 55),(R (R (R Z2642 u113 113) u119 119) u123 123),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z336,(R u32 Z1401 32),Z3091,Z336⟩,⟨Z597,(R u34 Z1910 34),Z3617,Z597⟩,⟨(R Z826 u96 96),(R u98 Z2148 98),Z3916,(R Z826 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1197 32),Z2690,(R u65 Z126 65)⟩,⟨Z401,(R u32 Z1512 32),(R u126 Z3222 126),Z401⟩,⟨(R (R Z670 u93 93) u109 109),Z1997,Z3739,(R (R Z670 u93 93) u109 109)⟩,⟨Z950,Z2240,(R (R Z3965 u29 29) u93 93),Z950⟩⟩,⟨⟨(R u65 Z225 65),(R Z1234 u96 96),Z2795,(R u65 Z225 65)⟩,⟨(R u65 Z452 65),Z1746,Z3335,(R u65 Z452 65)⟩,⟨(R (R Z775 u95 95) u111 111),Z2026,Z3816,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),(R u126 Z2367 126),(R (R Z4056 u29 29) u93 93),(R u82 Z1007 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1329 82),(R (R Z2907 u119 119) u128 128),(R Z296 u66 66)⟩,⟨Z541,(R u34 Z1811 34),Z3496,Z541⟩,⟨(R u32 Z793 32),Z2055,Z3881,(R u32 Z793 32)⟩,⟨(R u18 Z1081 18),Z2458,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1167,Z2653,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z343,(R u32 Z1412 32),Z3112,Z343⟩,⟨(R Z615 u108 108),(R u98 Z1936 98),Z3633,(R Z615 u108 108)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2161 98),(R (R Z3924 u29 29) u93 93),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z130 65),Z1205,(R Z2699 u114 114),(R u65 Z130 65)⟩,⟨Z406,(R u126 Z1546 126),(R u63 Z3269 63),Z406⟩,⟨Z721,(R (R Z2009 u111 111) u119 119),Z3762,Z721⟩,⟨Z962,(R (R u45 Z2297 45) u61 61),Z3977,Z962⟩⟩,⟨⟨(R u65 Z232 65),Z1264,Z2872,(R u65 Z232 65)⟩,⟨Z501,(R u107 Z1777 107),Z3357,Z501⟩,⟨Z779,Z2040,Z3830,Z779⟩,⟨(R u82 Z1011 82),(R u126 Z2371 126),Z4105,(R u82 Z1011 82)⟩⟩,⟨⟨Z310,(R (R Z1363 u31 31) u59 59),(R (R (R u57 Z2933 57) u59 59) u61 61),Z310⟩,⟨(R u107 Z545 107),(R u98 Z1828 98),Z3524,(R u107 Z545 107)⟩,⟨(R u32 Z797 32),Z2060,Z3885,(R u32 Z797 32)⟩,⟨(R u18 Z1094 18),(R (R (R Z2482 u108 108) u111 111) u128 128),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1180 u95 95) u119 119),Z2664,(R u1 Z100 1)⟩,⟨Z347,Z1429,(R (R Z3121 u108 108) u123 123),Z347⟩,⟨(R u45 Z627 45),(R u98 Z1944 98),Z3641,(R u45 Z627 45)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3938,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z190 u66 66),Z1215,(R (R (R u53 Z2724 53) u55 55) u61 61),(R Z190 u66 66)⟩,⟨(R u65 Z434 65),(R u32 (R Z1629 u31 31) 32),(R u63 (R u32 Z3273 32) 63),(R u65 Z434 65)⟩,⟨Z735,Z2014,Z3787,Z735⟩,⟨(R Z967 u81 81),Z2329,Z4030,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1297 18),(R Z2881 u55 55),(R u65 Z239 65)⟩,⟨Z512,(R u107 Z1789 107),Z3462,Z512⟩,⟨(R u32 Z783 32),Z2044,Z3854,(R u32 Z783 32)⟩,⟨(R u53 Z1039 53),(R u63 (R u45 Z2385 45) 63),Z4135,(R u53 Z1039 53)⟩⟩,⟨⟨Z320,(R (R Z1389 u95 95) u123 123),(R u57 Z2968 57),Z320⟩,⟨(R u107 Z551 107),Z1852,Z3546,(R u107 Z551 107)⟩,⟨Z808,(R u57 (R u45 Z2083 45) 57),Z3897,Z808⟩,⟨(R u82 Z1113 82),Z2594,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1187 32),Z2679,(R u1 Z104 1)⟩,⟨Z378,(R Z1441 u96 96),(R u126 (R u125 Z3209 125) 126),Z378⟩,⟨Z646,(R Z1982 u55 55),Z3684,Z646⟩,⟨Z935,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3952,Z935⟩⟩,⟨⟨(R u1 Z211 1),(R Z1229 u96 96),(R u53 Z2757 53),(R u1 Z211 1)⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),Z3325,(R u65 Z446 65)⟩,⟨(R Z749 u31 31),Z2019,Z3805,(R Z749 u31 31)⟩,⟨(R u18 Z985 18),(R u45 Z2336 45),Z4044,(R u18 Z985 18)⟩⟩,⟨⟨Z288,(R u82 Z1322 82),Z2898,Z288⟩,⟨Z520,Z1799,Z3488,Z520⟩,⟨(R u32 Z787 32),Z2051,Z3866,(R u32 Z787 32)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R u63 Z2402 63),Z4156,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z331,Z1394,(R u126 Z3004 126),Z331⟩,⟨(R u107 Z557 107),(R u53 (R u45 Z1872 45) 53),Z3602,(R u107 Z557 107)⟩,⟨Z816,(R u34 Z2122 34),Z3906,Z816⟩,⟨Z1126,(R (R Z2619 u55 55) u59 59),Z1126,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u55 55),(R (R (R Z2646 u113 113) u119 119) u123 123),(R u65 Z24 65)⟩,⟨Z340,(R u32 Z1406 32),(R Z3092 u59 59),Z340⟩,⟨Z612,(R u34 Z1917 34),Z3619,Z612⟩,⟨(R Z827 u96 96),(R u98 Z2151 98),Z3918,(R Z827 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1199 32),Z2691,(R u65 Z127 65)⟩,⟨Z402,(R u32 Z1514 32),(R (R u126 Z3229 126) u128 128),Z402⟩,⟨Z671,(R (R Z2005 u111 111) u119 119),Z3756,Z671⟩,⟨Z952,Z2241,Z3969,Z952⟩⟩,⟨⟨(R u65 Z226 65),Z1235,(R (R Z2802 u114 114) u117 117),(R u65 Z226 65)⟩,⟨Z459,Z1765,Z3337,Z459⟩,⟨(R (R Z776 u95 95) u111 111),Z2028,Z3823,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1008 82),Z2368,(R (R Z4059 u29 29) u93 93),(R u82 Z1008 82)⟩⟩,⟨⟨Z300,Z1341,(R (R Z2909 u119 119) u128 128),Z300⟩,⟨(R u107 Z542 107),(R u34 Z1813 34),Z3500,(R u107 Z542 107)⟩,⟨(R u32 Z794 32),Z2056,Z3882,(R u32 Z794 32)⟩,⟨(R u18 Z1082 18),Z2459,(R u18 Z1082 18),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1176 u95 95),Z2654,Z88⟩,⟨Z344,(R u32 Z1413 32),(R (R (R Z3118 u108 108) u123 123) u128 128),Z344⟩,⟨(R Z616 u108 108),(R u98 Z1937 98),Z3635,(R Z616 u108 108)⟩,⟨(R u82 Z906 82),(R u98 Z2163 98),Z3928,(R u82 Z906 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1211,(R u53 Z2710 53),(R Z165 u2 2)⟩,⟨(R u1 Z417 1),(R (R Z1547 u93 93) u96 96),(R u63 Z3270 63),(R u1 Z417 1)⟩,⟨Z722,(R (R Z2010 u111 111) u119 119),Z3763,Z722⟩,⟨Z963,(R (R u45 Z2299 45) u61 61),Z3979,Z963⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2875,(R u65 Z233 65)⟩,⟨Z504,Z1778,Z3397,Z504⟩,⟨(R u32 Z780 32),Z2041,Z3831,(R u32 Z780 32)⟩,⟨(R u82 Z1012 82),(R u126 Z2374 126),Z4108,(R u82 Z1012 82)⟩⟩,⟨⟨Z315,(R (R Z1364 u31 31) u59 59),(R (R (R u57 Z2934 57) u59 59) u61 61),Z315⟩,⟨(R u107 Z547 107),(R u98 Z1837 98),Z3540,(R u107 Z547 107)⟩,⟨Z804,Z2063,Z3886,Z804⟩,⟨(R u82 Z1103 82),(R (R (R Z2484 u108 108) u111 111) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1181 u95 95) u119 119),(R Z2671 u50 50),(R u1 Z101 1)⟩,⟨Z348,Z1430,(R (R (R Z3122 u108 108) u123 123) u128 128),Z348⟩,⟨(R u45 Z631 45),Z1955,Z3644,(R u45 Z631 45)⟩,⟨Z917,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3940,Z917⟩⟩,⟨⟨(R Z191 u66 66),Z1218,(R (R (R u53 Z2726 53) u55 55) u61 61),(R Z191 u66 66)⟩,⟨(R u65 Z437 65),(R u32 (R Z1630 u31 31) 32),(R u63 (R u32 Z3274 32) 63),(R u65 Z437 65)⟩,⟨Z746,Z2016,Z3789,Z746⟩,⟨(R Z969 u81 81),(R u45 Z2330 45),(R (R Z4034 u29 29) u93 93),(R Z969 u81 81)⟩⟩,⟨⟨Z275,(R u18 Z1299 18),(R Z2883 u55 55),Z275⟩,⟨Z513,(R u107 Z1790 107),Z3464,Z513⟩,⟨Z784,Z2045,Z3858,Z784⟩,⟨(R (R Z1044 u17 17) u29 29),(R u63 Z2390 63),Z4137,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨Z328,(R (R Z1390 u95 95) u123 123),(R u57 Z2969 57),Z328⟩,⟨(R u107 Z554 107),(R u45 Z1854 45),Z3572,(R u107 Z554 107)⟩,⟨Z810,(R u107 Z2094 107),Z3900,Z810⟩,⟨(R u82 Z1114 82),Z2604,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u32 Z1190 32),Z2680,(R u65 Z116 65)⟩,⟨Z386,(R Z1442 u96 96),(R u126 (R u125 Z3211 125) 126),Z386⟩,⟨(R (R Z667 u93 93) u109 109),(R Z1983 u55 55),Z3686,(R (R Z667 u93 93) u109 109)⟩,⟨Z936,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3955,Z936⟩⟩,⟨⟨(R u1 Z212 1),(R Z1230 u96 96),(R (R Z2779 u50 50) u62 62),(R u1 Z212 1)⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z3327,(R u65 Z447 65)⟩,⟨Z755,Z2020,Z3806,Z755⟩,⟨(R u82 Z997 82),(R u45 Z2338 45),Z4046,(R u82 Z997 82)⟩⟩,⟨⟨Z289,(R u82 Z1323 82),Z2901,Z289⟩,⟨Z524,(R u34 Z1801 34),Z3489,Z524⟩,⟨Z788,Z2052,Z3868,Z788⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2435,Z4163,(R (R (R Z1075 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z333,(R u32 Z1395 32),(R u126 Z3010 126),Z333⟩,⟨(R u107 Z558 107),Z1882,Z3613,(R u107 Z558 107)⟩,⟨Z818,(R u34 Z2125 34),Z3909,Z818⟩,⟨Z1129,(R (R Z2620 u55 55) u59 59),Z1129,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u55 55),Z2647,(R u65 Z25 65)⟩,⟨Z341,(R u32 Z1407 32),(R Z3093 u59 59),Z341⟩,⟨(R Z613 u108 108),(R u34 Z1922 34),Z3620,(R Z613 u108 108)⟩,⟨(R Z828 u96 96),(R u98 Z2152 98),Z3919,(R Z828 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1200 32),(R Z2696 u114 114),(R u65 Z128 65)⟩,⟨Z403,(R (R Z1525 u29 29) u62 62),(R u63 Z3235 63),Z403⟩,⟨Z719,(R Z2006 u111 111),Z3758,Z719⟩,⟨Z960,Z2242,Z3972,Z960⟩⟩,⟨⟨(R u65 Z227 65),(R u57 Z1239 57),Z2859,(R u65 Z227 65)⟩,⟨Z486,(R (R Z1768 u33 33) u43 43),Z3339,Z486⟩,⟨Z777,Z2031,Z3826,Z777⟩,⟨(R u82 Z1009 82),(R u126 Z2369 126),(R (R Z4061 u29 29) u93 93),(R u82 Z1009 82)⟩⟩,⟨⟨Z308,Z1343,(R (R Z2910 u119 119) u128 128),Z308⟩,⟨Z543,(R u34 Z1814 34),Z3517,Z543⟩,⟨Z795,Z2057,Z3883,Z795⟩,⟨(R u18 Z1083 18),Z2460,(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1177 u95 95) u119 119),Z2655,(R u1 Z91 1)⟩,⟨Z345,Z1423,(R (R Z3119 u123 123) u128 128),Z345⟩,⟨Z618,(R u98 Z1942 98),Z3637,Z618⟩,⟨(R u82 Z907 82),(R Z2166 u108 108),Z3931,(R u82 Z907 82)⟩⟩,⟨⟨Z184,Z1212,(R (R (R u53 Z2721 53) u55 55) u61 61),Z184⟩,⟨(R u1 Z420 1),(R u32 Z1617 32),(R u63 (R u32 Z3271 32) 63),(R u1 Z420 1)⟩,⟨Z723,Z2011,Z3764,Z723⟩,⟨(R Z964 u81 81),(R (R u45 Z2300 45) u61 61),Z4017,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),Z1288,Z2878,(R u65 Z237 65)⟩,⟨(R Z509 u66 66),(R u107 Z1780 107),Z3432,(R Z509 u66 66)⟩,⟨Z781,Z2042,Z3837,Z781⟩,⟨Z1023,(R u126 Z2375 126),Z4110,Z1023⟩⟩,⟨⟨Z317,(R (R Z1366 u31 31) u59 59),(R (R (R u57 Z2938 57) u59 59) u61 61),Z317⟩,⟨(R u107 Z548 107),(R u98 Z1838 98),Z3542,(R u107 Z548 107)⟩,⟨Z805,Z2064,Z3895,Z805⟩,⟨(R u82 Z1107 82),(R (R (R Z2486 u108 108) u111 111) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1182,(R Z2673 u50 50),(R u1 Z102 1)⟩,⟨Z349,Z1436,(R (R Z3123 u108 108) u128 128),Z349⟩,⟨(R u45 Z633 45),Z1958,Z3680,(R u45 Z633 45)⟩,⟨Z924,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),(R (R Z3945 u29 29) u93 93),Z924⟩⟩,⟨⟨Z194,Z1224,Z2753,Z194⟩,⟨(R u65 Z441 65),(R u32 (R Z1631 u31 31) 32),Z3317,(R u65 Z441 65)⟩,⟨(R Z747 u31 31),Z2017,Z3800,(R Z747 u31 31)⟩,⟨Z970,(R u45 Z2331 45),Z4038,Z970⟩⟩,⟨⟨Z276,(R u82 Z1316 82),(R Z2884 u55 55),Z276⟩,⟨Z517,(R u107 Z1792 107),Z3465,Z517⟩,⟨(R u32 Z785 32),Z2046,Z3860,(R u32 Z785 32)⟩,⟨Z1052,(R u63 (R u45 Z2396 45) 63),Z4139,Z1052⟩⟩,⟨⟨Z329,(R (R Z1392 u95 95) u123 123),(R (R Z2991 u50 50) u62 62),Z329⟩,⟨Z555,(R u53 (R u45 Z1866 45) 53),Z3575,Z555⟩,⟨Z812,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3901,Z812⟩,⟨(R u82 Z1115 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1191 32),Z2681,(R u65 Z118 65)⟩,⟨Z399,(R Z1446 u96 96),(R u126 (R u125 Z3212 125) 126),Z399⟩,⟨(R (R Z668 u93 93) u109 109),(R Z1984 u55 55),Z3688,(R (R Z668 u93 93) u109 109)⟩,⟨(R Z938 u17 17),Z2235,Z3959,(R Z938 u17 17)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1232 u96 96),(R u126 Z2793 126),(R u1 Z213 1)⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z3328,(R u65 Z449 65)⟩,⟨(R (R Z773 u95 95) u111 111),Z2021,Z3808,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z998 82),Z2342,Z4048,(R u82 Z998 82)⟩⟩,⟨⟨Z293,(R u82 Z1325 82),Z2904,Z293⟩,⟨Z529,(R u34 Z1802 34),Z3493,Z529⟩,⟨(R u32 Z789 32),Z2053,Z3875,(R u32 Z789 32)⟩,⟨Z1076,Z2446,Z1076,Z1076⟩⟩,⟨⟨Z334,(R u32 Z1399 32),(R (R Z3015 u114 114) u121 121),Z334⟩,⟨Z559,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3614,Z559⟩,⟨Z821,(R u34 Z2128 34),Z3912,Z821⟩,⟨Z1130,Z2630,Z1130,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1161,Z2652,(R u65 Z28 65)⟩,⟨Z342,(R u32 Z1411 32),(R Z3096 u59 59),Z342⟩,⟨(R Z614 u108 108),(R u98 Z1932 98),Z3632,(R Z614 u108 108)⟩,⟨(R Z829 u96 96),(R u98 Z2160 98),Z3923,(R Z829 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1202 32),(R Z2697 u114 114),(R u65 Z129 65)⟩,⟨Z404,(R u126 Z1545 126),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z404⟩,⟨Z720,(R (R Z2008 u111 111) u119 119),Z3761,Z720⟩,⟨Z961,(R u45 Z2285 45),Z3975,Z961⟩⟩,⟨⟨(R u65 Z231 65),(R u57 Z1251 57),Z2871,(R u65 Z231 65)⟩,⟨Z498,(R (R Z1770 u33 33) u43 43),Z3341,Z498⟩,⟨Z778,Z2039,Z3829,Z778⟩,⟨(R u82 Z1010 82),Z2370,(R (R Z4063 u29 29) u93 93),(R u82 Z1010 82)⟩⟩,⟨⟨Z309,Z1355,(R Z2911 u128 128),Z309⟩,⟨Z544,(R u98 Z1826 98),Z3521,Z544⟩,⟨(R u32 Z796 32),Z2059,Z3884,(R u32 Z796 32)⟩,⟨(R u18 Z1087 18),Z2476,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1179 u95 95) u119 119),Z2656,(R u1 Z99 1)⟩,⟨Z346,Z1424,(R (R (R Z3120 u108 108) u123 123) u128 128),Z346⟩,⟨(R u45 Z622 45),(R u98 Z1943 98),Z3639,(R u45 Z622 45)⟩,⟨(R u82 Z910 82),(R u107 Z2211 107),Z3934,(R u82 Z910 82)⟩⟩,⟨⟨Z185,Z1214,(R (R (R u53 Z2722 53) u55 55) u61 61),Z185⟩,⟨(R u1 Z421 1),(R u32 Z1620 32),(R u63 Z3272 63),(R u1 Z421 1)⟩,⟨Z724,Z2013,Z3784,Z724⟩,⟨(R Z966 u81 81),(R (R u45 Z2302 45) u61 61),(R (R Z4018 u29 29) u93 93),(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1293 18),(R Z2880 u55 55),(R u65 Z238 65)⟩,⟨(R Z510 u66 66),(R u107 Z1781 107),Z3460,(R Z510 u66 66)⟩,⟨Z782,Z2043,Z3847,Z782⟩,⟨(R u53 Z1027 53),(R Z2377 u109 109),Z4112,(R u53 Z1027 53)⟩⟩,⟨⟨Z318,Z1375,Z2965,Z318⟩,⟨Z550,(R u98 Z1841 98),Z3543,Z550⟩,⟨Z807,(R u57 (R u45 Z2070 45) 57),Z3896,Z807⟩,⟨(R u82 Z1109 82),(R u57 (R u53 Z2499 53) 57),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1184 32),Z2678,(R u1 Z103 1)⟩,⟨Z377,Z1440,(R u126 (R u125 Z3208 125) 126),Z377⟩,⟨Z645,(R Z1979 u55 55),Z3683,Z645⟩,⟨Z926,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3949,Z926⟩⟩,⟨⟨(R u1 Z206 1),Z1227,(R u53 Z2756 53),(R u1 Z206 1)⟩,⟨(R u65 Z443 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3318,(R u65 Z443 65)⟩,⟨(R Z748 u31 31),Z2018,Z3803,(R Z748 u31 31)⟩,⟨(R u18 Z972 18),(R u45 Z2333 45),Z4041,(R u18 Z972 18)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2897,Z287⟩,⟨Z518,(R Z1795 u97 97),Z3467,Z518⟩,⟨Z786,Z2047,Z3861,Z786⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R u63 (R u45 Z2398 45) 63),Z4154,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z330,(R (R Z1393 u95 95) u123 123),(R u126 Z3003 126),Z330⟩,⟨(R u107 Z556 107),(R u53 Z1868 53),Z3579,(R u107 Z556 107)⟩,⟨Z814,Z2117,(R (R Z3902 u29 29) u93 93),Z814⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1196 32),Z2682,(R u65 Z125 65)⟩,⟨Z400,Z1500,(R u126 Z3220 126),Z400⟩,⟨(R (R Z669 u93 93) u109 109),Z1991,Z3735,(R (R Z669 u93 93) u109 109)⟩,⟨Z948,Z2236,Z3964,Z948⟩⟩,⟨⟨(R u65 Z221 65),(R Z1233 u96 96),(R u126 Z2794 126),(R u65 Z221 65)⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3333,(R u65 Z450 65)⟩,⟨(R (R Z774 u95 95) u111 111),Z2025,Z3810,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z2344,(R (R Z4053 u29 29) u93 93),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1328 82),(R (R Z2906 u119 119) u128 128),(R Z295 u66 66)⟩,⟨Z539,(R u34 Z1810 34),Z3495,Z539⟩,⟨(R u32 Z791 32),Z2054,Z3880,(R u32 Z791 32)⟩,⟨(R u18 Z1077 18),Z2453,(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z335,(R u32 Z1400 32),Z3071,Z335⟩,⟨Z588,(R u34 Z1906 34),Z3616,Z588⟩,⟨(R Z824 u96 96),(R u34 Z2134 34),Z3914,(R Z824 u96 96)⟩,⟨Z1135,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1135,Z1135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
