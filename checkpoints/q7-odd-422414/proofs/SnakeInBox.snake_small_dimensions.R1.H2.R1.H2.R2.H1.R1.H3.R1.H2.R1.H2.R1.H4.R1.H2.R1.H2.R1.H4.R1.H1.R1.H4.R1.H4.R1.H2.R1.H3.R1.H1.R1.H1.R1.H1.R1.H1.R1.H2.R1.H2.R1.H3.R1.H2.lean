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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123155503644696) (lf 90119) (lf 90119)) (lf 88521357631633) (lf 56630151028807) (lf 62129722695761)) (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 11879653543) (lf 113813078204559) (lf 8657969249)) (node (node (lf 14161240211) (lf 1876082) (lf 14161240211) (lf 14161240211)) (lf 7583703085) (lf 1720518) (lf 3473723)) (node (lf 1946378251) (lf 1515577) (lf 106994141370980030466244642) (lf 3391851))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 352291) (lf 7047028807) (lf 1085497268139327664)) (node (node (lf 96217938927759) (lf 12214640694) (lf 96217938927759) (lf 96217938927759)) (lf 7181000715) (lf 62127843418129) (lf 3162383)) (node (lf 954862087519248530) (lf 1080961228892078224) (lf 51133398212635) (lf 3342661)) (node (lf 1286173) (lf 136901614297241) (lf 1612345848116297766) (lf 3424627))) (node (node (node (lf 900812294652502150) (lf 10604027934) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876149) (lf 58829174300683) (lf 16443416757)) (node (node (lf 82209907429036952849072136) (lf 16643981379) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992683) (lf 123709085556881) (lf 3473695)) (node (lf 10671562903) (lf 3825639475) (lf 123709890928797) (lf 3162451)) (node (lf 10551960965571011592206) (lf 499765) (lf 108807456308923179341512744) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 1335386) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005875314855) (lf 14027432139) (lf 16712007864)) (node (node (lf 3422724115) (lf 933978) (lf 3422724115) (lf 3422724115)) (lf 1360113478899384334) (lf 14228807826) (lf 3457327)) (node (lf 84628054252200188107210772) (lf 9002857885867424759956) (lf 53332555735073) (lf 3440993)) (node (lf 2214846489) (lf 581699) (lf 59930564976683) (lf 9664503824)))) (node (node (node (node (lf 1138823) (lf 10201415704) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 13893181639) (lf 13577380161132188991568)) (node (node (lf 43433863536651) (lf 123156980039726) (lf 43433863536651) (lf 43433863536651)) (lf 12416589993) (lf 114363102445710) (lf 3187075)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (lf 91882494582086001678942224) (lf 1622166) (lf 3375425)) (node (lf 2080595979) (lf 8120639543) (lf 860261) (lf 3178861))) (node (node (node (lf 10134610055) (lf 10469851164) (lf 10134610055) (lf 10134610055)) (lf 1400995) (lf 14027399367) (lf 1666395641519816754)) (node (node (lf 113810124955787) (lf 131953610063926) (lf 113810124955787) (lf 113810124955787)) (lf 94569476931722) (lf 62128917192721) (lf 3277077)) (node (lf 17044108140551) (lf 3557187603) (lf 12765570287955624935450) (lf 3162443)) (node (lf 6936696433977169445004) (lf 1116994424628740264) (lf 127558852821190) (lf 3277173))) (node (node (node (lf 5033287691) (lf 131951999451166) (lf 5033287691) (lf 5033287691)) (lf 56628003282983) (lf 113813212455051) (lf 66528306077753)) (node (node (lf 97317584773263) (lf 15369617486) (lf 97317584773263) (lf 97317584773263)) (lf 15906250925) (lf 132505178546321) (lf 3195173)) (node (lf 100615985488019) (lf 4094107701) (lf 14832803997) (lf 3211609)) (node (lf 720663361889681550) (lf 12685058205) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 112711552835723) (lf 1335397) (lf 112711552835723) (lf 112711552835723)) (lf 127005875298439) (lf 15906513101) (lf 2007229)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 792729753094504590) (lf 6241853525) (lf 3162419)) (node (lf 6789122479188201341064) (lf 31339772698647) (lf 106390194929471084095471648) (lf 3162467)) (node (lf 6509830175) (lf 630851) (lf 1630362445917274154) (lf 131951059927056)))) (node (node (node (node (lf 1335435) (lf 86871887822876) (lf 1335435) (lf 1335435)) (lf 123705863905425) (lf 13490512007) (lf 132507057856721)) (node (node (lf 43433863667727) (lf 11677810734) (lf 43433863667727) (lf 43433863667727)) (lf 15637881001) (lf 62127843434573) (lf 3293443)) (node (node (lf 86321931657363) (lf 933994) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 66526426865689) (lf 3506497)) (node (lf 6107127819) (lf 3825541145) (lf 1908965) (lf 3285391))) (node (node (node (lf 13355901063) (lf 10603487262) (lf 13355901063) (lf 13355901063)) (lf 1384611) (lf 14027399305) (lf 2007157)) (node (node (lf 113811198697607) (lf 737347) (lf 113811198697607) (lf 113811198697607)) (lf 4094009387) (lf 114912858316945) (lf 3162395)) (node (lf 30238650327047) (lf 7717969971) (lf 53332555817037) (lf 3408207)) (node (lf 8117414155484147122316) (lf 4093992987) (lf 127008761233574) (lf 3375481))) (node (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (lf 56628003266567) (lf 5436448843) (lf 13872528070710125199416)) (node (node (lf 114910844690577) (lf 13825359950) (lf 114910844690577) (lf 114910844690577)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 3326245)) (node (lf 10671546503) (lf 93091568025198314593337364) (lf 6510338139) (lf 3440987)) (node (lf 87971601760398) (lf 4094107681) (lf 136905372803273) (lf 9663963152))) (node (node (node (lf 112711552966797) (lf 868387) (lf 112711552966797) (lf 112711552966797)) (lf 8486322024707295297670) (lf 1695823) (lf 16443613405)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 96218677297294) (lf 14832804051) (lf 3424567)) (node (lf 828750302635278472) (lf 1396146124410372118) (lf 15101296800) (lf 3408231)) (node (lf 2214830097) (lf 1679561) (lf 62129722712109) (lf 86871619387416)))) (node (node (node (node (lf 2617368583) (lf 100066027552796) (lf 2617368583) (lf 2617368583)) (lf 1008894837821472912) (lf 1035941177416278150) (lf 132506990739664)) (node (node (lf 113809185431691) (lf 12214362166) (lf 113809185431691) (lf 113809185431691)) (lf 3154485291) (lf 53331750412305) (lf 3482023)) (node (node (lf 117110136316053) (lf 16643981426) (lf 117110136316053) (lf 117110136316053)) (lf 797232803100295312) (lf 12691792317210304249880) (lf 3195205)) (node (lf 86871888846994) (lf 101717107974297) (lf 57731273482311) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 10603749406) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 50033081294923) (lf 13724904574675183108148)) (node (node (lf 7600842263877932630150) (lf 15435874371) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288702989) (lf 132506252353743) (lf 3522845)) (node (lf 100615582834835) (lf 100617462112403) (lf 53332555767837) (lf 3539279)) (node (lf 17044242358287) (lf 172627352502298) (lf 62129454243881) (lf 3219847))) (node (node (node (lf 13624270987) (lf 1335363) (lf 13624270987) (lf 13624270987)) (lf 88859811120682653817520134) (lf 7315529805) (lf 16712106216)) (node (node (lf 7674638256168252850316) (lf 1876058) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189316623) (lf 63228026183699) (lf 3309867)) (node (lf 1253401) (lf 16443154611) (lf 6376087583) (lf 3244381)) (node (lf 18144022470673) (lf 1441222253529727024) (lf 8855486620552901755048) (lf 9664225296))) (node (node (node (lf 17043571204107) (lf 933923) (lf 17043571204107) (lf 17043571204107)) (lf 7046766631) (lf 12322848423588720623630) (lf 25636634718)) (node (node (lf 10403111059) (lf 1876074) (lf 10403111059) (lf 10403111059)) (lf 3288719377) (lf 14832803989) (lf 3211577)) (node (lf 2080612379) (lf 101167352135846) (lf 1859683) (lf 3211625)) (node (lf 53328528744465) (lf 1876173) (lf 16175177901) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 10201374744) (lf 155655) (lf 155655)) (lf 123705863954589) (lf 56630151012359) (lf 62129722695729)) (node (node (lf 43433863553039) (lf 11677491246) (lf 43433863553039) (lf 43433863553039)) (lf 12416524455) (lf 114363102478534) (lf 1056881)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 3288670225) (lf 14094483606) (lf 3506491)) (node (lf 6107144219) (lf 3825655861) (lf 15302680738) (lf 3441003))) (node (node (node (lf 10134560903) (lf 10469810204) (lf 10134560903) (lf 10134560903)) (lf 417827) (lf 5973352521) (lf 64329148555347)) (node (node (lf 113810124972175) (lf 15369420854) (lf 113810124972175) (lf 113810124972175)) (lf 90068884478223274941366282) (lf 62128917192777) (lf 3244303)) (node (lf 1237015) (lf 1466419) (lf 50033349713947) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 136901614280857) (lf 1612345848116068390) (lf 3539315))) (node (node (node (lf 1138699) (lf 15369224222) (lf 1138699) (lf 1138699)) (lf 1026919682631073954) (lf 58829979607051) (lf 1117027413064843444)) (node (node (lf 82209907429036952849055752) (lf 13825163342) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218155) (lf 132505178579089) (lf 3490079)) (node (lf 100615582834823) (lf 4094074931) (lf 15101305037) (lf 3293523)) (node (lf 88521357615255) (lf 499757) (lf 108807751456828358694338600) (lf 3441023))) (node (node (node (lf 86321394720907) (lf 15033172003) (lf 86321394720907) (lf 86321394720907)) (lf 100617059360903) (lf 14832738507) (lf 136905574121656)) (node (node (lf 5570207763) (lf 16643981402) (lf 5570207763) (lf 5570207763)) (lf 1360112928808026126) (lf 1744981) (lf 3506479)) (node (lf 84122774184073) (lf 1499191) (lf 53332287299617) (lf 3490145)) (node (lf 53328528793625) (lf 614467) (lf 58830516477995) (lf 15369109520)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 127007486189767) (lf 13577380161132188991536)) (node (node (lf 25840603750407) (lf 11677769774) (lf 25840603750407) (lf 25840603750407)) (lf 11879653513) (lf 113813011087502) (lf 3195139)) (node (node (lf 46732801122323) (lf 15435972710) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526737) (lf 14094483606) (lf 3408193)) (node (lf 50029859659787) (lf 66524279136281) (lf 893029) (lf 3244397))) (node (node (node (lf 11208351879) (lf 131951865233436) (lf 11208351879) (lf 11208351879)) (lf 1466531) (lf 15638012103) (lf 1666395641519685682)) (node (node (lf 113811198697611) (lf 12214747190) (lf 113811198697611) (lf 113811198697611)) (lf 95668988559498) (lf 101553901283135817486237712) (lf 3162391)) (node (lf 30238650343447) (lf 7717953587) (lf 12765570287405265141786) (lf 3293515)) (node (lf 8117288054694580748428) (lf 1116994424494424216) (lf 127558852821158) (lf 3309941))) (node (node (node (lf 2885902347) (lf 10604134430) (lf 2885902347) (lf 2885902347)) (lf 56628540153895) (lf 13826097355) (lf 66528305946681)) (node (node (lf 114909770817679) (lf 126457662455886) (lf 114909770817679) (lf 114909770817679)) (lf 12684992653) (lf 132506252353681) (lf 3227941)) (node (lf 10671546515) (lf 3825639445) (lf 14832738461) (lf 3342681)) (node (lf 720663361889681550) (lf 12684992669) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 95118293082253) (lf 1876131) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 14027432077) (lf 1941725)) (node (node (lf 3422773267) (lf 15033253984) (lf 3422773267) (lf 3422773267)) (lf 96768768688294) (lf 7852466261) (lf 3391797)) (node (lf 720660063086346376) (lf 1396146674501828646) (lf 106390194929471083827036192) (lf 3309923)) (node (lf 18143888220177) (lf 696387) (lf 1630361895557480490) (lf 9664610320)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 725166411895472272) (lf 15503843527) (lf 132507057856689)) (node (node (lf 81605370723237347941498886) (lf 131953073193006) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15637749897) (lf 53331750412361) (lf 3326211)) (node (node (lf 117108525670547) (lf 16643981418) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849681) (lf 66526963769417) (lf 3522881)) (node (lf 85232590831888008332066826) (lf 8120639529) (lf 1941733) (lf 3375473))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 15638012041) (lf 66528306159701)) (node (node (lf 113811198828687) (lf 15033172035) (lf 113811198828687) (lf 113811198828687)) (lf 3020251149) (lf 123709085573321) (lf 3375389)) (node (lf 10256524826167014998022) (lf 63225610002451) (lf 53332555816989) (lf 3440975)) (node (lf 8117414157133615890572) (lf 3422904347) (lf 1908841) (lf 3424633))) (node (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (lf 56628540137479) (lf 6241755211) (lf 13872528070710125068344)) (node (node (lf 6493974569610265067656) (lf 136353267253326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 1728595) (lf 3162407)) (node (lf 12282224791) (lf 12416622771) (lf 6510338127) (lf 3473755)) (node (lf 87421510402190) (lf 4094042145) (lf 136905372803241) (lf 10939924496))) (node (node (node (lf 918820095555379338) (lf 1335402) (lf 918820095555379338) (lf 918820095555379338)) (lf 1384489) (lf 44535523139655) (lf 16443482301)) (node (node (lf 10403094675) (lf 15435874405) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 16443416787) (lf 3473719)) (node (lf 828750302635262088) (lf 101717107957927) (lf 123709823778976) (lf 3424615)) (node (lf 53328528777233) (lf 1745097) (lf 13429720636300764741676) (lf 10200834072)))) (node (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 1008894837687255184) (lf 1646665) (lf 132506990739632)) (node (node (lf 87420906365063) (lf 113261912113206) (lf 87420906365063) (lf 87420906365063)) (lf 7181017131) (lf 62127843434513) (lf 3514795)) (node (lf 117110136348821) (lf 1080961229026328744) (lf 12691900403601361141784) (lf 3227973)) (node (lf 86871888846986) (lf 136901614297269) (lf 57731273482279) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 113260301500446) (lf 110511187435657) (lf 110511187435657)) (lf 1876137) (lf 58829979623499) (lf 13724918087123332661300)) (node (node (lf 1187857) (lf 868419) (lf 1187857) (lf 1187857)) (lf 7315267629) (lf 123709085573265) (lf 3359007)) (node (lf 10268893331) (lf 98968060313746) (lf 53332555702301) (lf 3178833)) (node (lf 10551960966121102983190) (lf 172627352436762) (lf 66527500755017) (lf 3416479))) (node (node (node (lf 11476885643) (lf 13825064995) (lf 11476885643) (lf 11476885643)) (lf 100617059377319) (lf 5436448781) (lf 136905574121656)) (node (node (lf 7674638256168252850312) (lf 15435874394) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 25841409253391) (lf 12470404363979179180050) (lf 3359023)) (node (lf 48932092846103) (lf 12685090997) (lf 6375989279) (lf 3342685)) (node (lf 2214846493) (lf 1441222253529727008) (lf 9150634525732254580904) (lf 113259361976336))) (node (node (node (lf 17043571204103) (lf 1335410) (lf 17043571204103) (lf 17043571204103)) (lf 3825606697) (lf 12322848423588720590862) (lf 8658034801)) (node (node (lf 12013723795) (lf 16107044965) (lf 12013723795) (lf 12013723795)) (lf 7583703087) (lf 16443416725) (lf 3359035)) (node (lf 50029859676187) (lf 101167352135830) (lf 63229100089443) (lf 3228009)) (node (lf 6509830169) (lf 1876181) (lf 132507057627309) (lf 10201096216))))) (node (node (node (node (node (lf 548871) (lf 15369175064) (lf 548871) (lf 548871)) (lf 88521357598865) (lf 12027628456416746422278) (lf 62129722499121)) (node (node (lf 25840603750411) (lf 113261375242286) (lf 25840603750411) (lf 25840603750411)) (lf 11342766217) (lf 936862535504150670) (lf 1056865)) (node (node (lf 7748434236364146507923) (lf 16644874360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703081) (lf 1720470) (lf 3522875)) (node (lf 2080595987) (lf 3825655849) (lf 1876069) (lf 3457387))) (node (node (node (lf 11208302727) (lf 15369207836) (lf 11208302727) (lf 11208302727)) (lf 811043) (lf 7047094345) (lf 64329148424243)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 96218878664843) (lf 53331750363153) (lf 3490065)) (node (lf 17044108140563) (lf 3691421747) (lf 12765570287955625001034) (lf 3211591)) (node (lf 85837127663781805736280076) (lf 136901614182553) (lf 1612345298024710182) (lf 3178869))) (node (node (node (lf 1812062219) (lf 126454441230366) (lf 1812062219) (lf 1812062219)) (lf 1368103) (lf 99740291179273090748661770) (lf 2039929)) (node (node (lf 97316511015049) (lf 123159127523406) (lf 97316511015049) (lf 97316511015049)) (lf 12685025453) (lf 132506252353737) (lf 3522847)) (node (lf 10268893319) (lf 3557187605) (lf 123709890863261) (lf 3342675)) (node (lf 88521357582479) (lf 499741) (lf 108807751488355205353373736) (lf 3473791))) (node (node (node (lf 95117487743115) (lf 15033720928) (lf 95117487743115) (lf 95117487743115)) (lf 127005875364007) (lf 15906480331) (lf 2007277)) (node (node (lf 1812127763) (lf 15033213024) (lf 1812127763) (lf 1812127763)) (lf 97318524477583) (lf 5973385299) (lf 3522863)) (node (lf 101715094462613) (lf 31339772796967) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 2214846481) (lf 680003) (lf 1630362445917470794) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 10201481240) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 113812943986823) (lf 13577380161132188794928)) (node (node (lf 43432789794823) (lf 15369355310) (lf 43432789794823) (lf 43432789794823)) (lf 15637815465) (lf 1712209) (lf 3219847)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 66526963769429) (lf 3440961)) (node (lf 6107160603) (lf 3825639449) (lf 958565) (lf 3309933))) (node (node (node (lf 13355835527) (lf 10469916700) (lf 13355835527) (lf 13355835527)) (lf 1859747) (lf 13490512009) (lf 13651113095330339110962)) (node (node (lf 96217938911367) (lf 136351656640566) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 123709085573325) (lf 3211543)) (node (lf 30238247673863) (lf 63225475784723) (lf 1810525) (lf 3342667)) (node (lf 8117414157133615939732) (lf 4094058539) (lf 1044962122311188646) (lf 3342709))) (node (node (node (lf 9597722763) (lf 136350046027806) (lf 9597722763) (lf 9597722763)) (lf 30239724199943) (lf 13691871370) (lf 66527500640313)) (node (node (lf 114909770817677) (lf 13825294414) (lf 114909770817677) (lf 114909770817677)) (lf 15906349229) (lf 8265082710607389065360) (lf 3260709)) (node (lf 12282159251) (lf 7852204085) (lf 1008927826794610844) (lf 3359067)) (node (lf 87971601793174) (lf 103915929829532) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 15906611405) (lf 1941693)) (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 96768768688270) (lf 5973385237) (lf 3359031)) (node (lf 828750302635278484) (lf 1396146674501828630) (lf 123709890896033) (lf 3342691)) (node (lf 2214830105) (lf 696397) (lf 1941613) (lf 136349106503696)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 1008894837821505688) (lf 13893165191) (lf 132507057660081)) (node (node (lf 87420906365067) (lf 11677876270) (lf 87420906365067) (lf 87420906365067)) (lf 8560118009301034123400) (lf 62127843434569) (lf 3350935)) (node (node (lf 99516339658901) (lf 16107061360) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 53332287234073) (lf 3547567)) (node (lf 87421711769747) (lf 8120639513) (lf 2007269) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482915) (lf 1044949476249747592) (lf 66528306159669)) (node (node (lf 6420178585566483398790) (lf 827459) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315234859) (lf 132505178595529) (lf 3391773)) (node (lf 10256632912558071889926) (lf 7717937171) (lf 51133398294557) (lf 3457359)) (node (lf 1302559) (lf 1414163271698956314) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 10403045515) (lf 12215148598) (lf 10403045515) (lf 10403045515)) (lf 88858040197222780681601030) (lf 7315497035) (lf 13872528070709319761976)) (node (node (lf 7674566190327676371080) (lf 15033172058) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189349415) (lf 63228026200147) (lf 3211559)) (node (lf 12282159239) (lf 12685058227) (lf 6510338079) (lf 3490139)) (node (lf 1318945) (lf 3825606689) (lf 132506789159081) (lf 95667175669776))) (node (node (node (lf 918828891648401546) (lf 16107044899) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288670247) (lf 44535523139599) (lf 134156258083004)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 3288719405) (lf 14295916693) (lf 3506487)) (node (lf 1269787) (lf 101717107859607) (lf 15101198496) (lf 3457383)) (node (lf 6509830173) (lf 1876169) (lf 13429734148748914294828) (lf 10939990040)))) (node (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 1335331) (lf 5436416071) (lf 132506990543024)) (node (node (lf 96216999387271) (lf 12214550582) (lf 96216999387271) (lf 96216999387271)) (lf 3154468875) (lf 62128917192781) (lf 3547567)) (node (lf 810733705035423890) (lf 1080961229026328720) (lf 51133398278219) (lf 3260741)) (node (lf 85772310036618) (lf 101717107875993) (lf 57731273252903) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 10603937822) (lf 110512261177481) (lf 110512261177481)) (lf 1482925) (lf 58829979639883) (lf 16712114389)) (node (node (lf 44533509398543) (lf 16107044931) (lf 44533509398543) (lf 44533509398543)) (lf 7315365933) (lf 132505178595473) (lf 3408159)) (node (lf 87421443301511) (lf 100067571941522) (lf 12839352759550854397980) (lf 3211601)) (node (lf 10551960966121102983182) (lf 172626681348122) (lf 66527500754985) (lf 3359103))) (node (node (node (lf 13624369291) (lf 13825761358) (lf 13624369291) (lf 13624369291)) (lf 127005338443943) (lf 7315628109) (lf 16712106168)) (node (node (lf 7674638256168252833928) (lf 868442) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360113478899417126) (lf 12470512450370236071954) (lf 3408175)) (node (lf 48932092846101) (lf 12416622741) (lf 1843297) (lf 3318163)) (node (lf 53328528793629) (lf 1441222253529661472) (lf 9150666052578913616040) (lf 9664413712))) (node (node (node (lf 43431850270727) (lf 16643981347) (lf 43431850270727) (lf 43431850270727)) (lf 7046832169) (lf 12322848423038629232654) (lf 8658034785)) (node (node (lf 14161207443) (lf 16108003440) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 1098999269653364884) (lf 3391803)) (node (lf 1946378259) (lf 101167352037526) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 6509830161) (lf 125358554317000) (lf 1080994217999302828) (lf 113259898847256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954585) (lf 12027736542807803314182) (lf 62129454063665)) (node (node (lf 43432789794827) (lf 11677679662) (lf 43432789794827) (lf 43432789794827)) (lf 15637749927) (lf 114363102478478) (lf 3162371)) (node (node (lf 1220629) (lf 15435907174) (lf 1220629) (lf 1220629)) (lf 7583703057) (lf 14094483606) (lf 3350935)) (node (lf 50029859659795) (lf 3825655833) (lf 827491) (lf 3506539))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 1368227) (lf 7047159881) (lf 1666395641519816786)) (node (node (lf 96217938911371) (lf 12214681654) (lf 96217938911371) (lf 96217938911371)) (lf 95669055742114) (lf 62127843385361) (lf 3522833)) (node (lf 30238247673875) (lf 63225610018867) (lf 12765570287955625000986) (lf 3342663)) (node (lf 121508719730837) (lf 833265998702641304) (lf 128108608413863) (lf 3228021))) (node (node (node (lf 2885804043) (lf 10604068894) (lf 2885804043) (lf 2885804043)) (lf 30239724216359) (lf 99740291233316286277107722) (lf 66528306077785)) (node (node (lf 114908697059465) (lf 13825253454) (lf 114908697059465) (lf 114908697059465)) (lf 11879686285) (lf 123709085524113) (lf 3178789)) (node (lf 12282175639) (lf 7852171315) (lf 15101304989) (lf 3178841)) (node (lf 87421577519247) (lf 4094074909) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 95118293049483) (lf 1876003) (lf 95118293049483) (lf 95118293049483)) (lf 127005338427527) (lf 14832771277) (lf 2007261)) (node (node (lf 3422740499) (lf 15369764960) (lf 3422740499) (lf 3422740499)) (lf 96218744414351) (lf 7852433491) (lf 3211569)) (node (lf 101715631349911) (lf 31339772796951) (lf 106390194929471084095537184) (lf 3539297)) (node (lf 53328528793617) (lf 811075) (lf 1630362445917470762) (lf 9664544784)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 123705863938193) (lf 15503794375) (lf 13577380161131920359472)) (node (node (lf 43433863536647) (lf 126455514972206) (lf 43433863536647) (lf 43433863536647)) (lf 12416524425) (lf 53331750412365) (lf 3227907)) (node (node (lf 10182981059645284720658) (lf 16107044970) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 97318524493969) (lf 53332287332377) (lf 3473729)) (node (lf 6107127827) (lf 8120639541) (lf 1876195) (lf 3342701))) (node (node (node (lf 11208417415) (lf 136349911810076) (lf 11208417415) (lf 11208417415)) (lf 10773348927599370633250) (lf 15638077641) (lf 1666395090623021106)) (node (node (lf 113810124955783) (lf 13825065027) (lf 113810124955783) (lf 113810124955783)) (lf 3288703019) (lf 132505178595533) (lf 3375385)) (node (lf 30238650327059) (lf 3691405331) (lf 53332555817045) (lf 3359055)) (node (lf 8117414157133615939724) (lf 4094058523) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 10403029131) (lf 11677319203) (lf 10403029131) (lf 10403029131)) (lf 56628540203047) (lf 1679437) (lf 13872528070710125199448)) (node (node (lf 114909770817673) (lf 131955220676686) (lf 114909770817673) (lf 114909770817673)) (lf 15906218125) (lf 8855378520966094717072) (lf 3309861)) (node (lf 100615985488007) (lf 7852236853) (lf 53332690034767) (lf 3391835)) (node (lf 87971601793166) (lf 4094107697) (lf 136904835915945) (lf 86871082516496))) (node (node (node (lf 112711552868493) (lf 15436374118) (lf 112711552868493) (lf 112711552868493)) (lf 8486322021408760414342) (lf 8707854109071898132620) (lf 1810621)) (node (node (lf 5570453523) (lf 15033319520) (lf 5570453523) (lf 5570453523)) (lf 96768768655502) (lf 7852499029) (lf 3408183)) (node (lf 828746454143238280) (lf 1396146674501730326) (lf 15101296848) (lf 3359079)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 62129722712141) (lf 85772107743256)))) (node (node (node (node (lf 1543626759) (lf 95667980976156) (lf 1543626759) (lf 1543626759)) (lf 1008894837821505680) (lf 15503777927) (lf 132506789224625)) (node (node (lf 96216999387275) (lf 136351119769646) (lf 96216999387275) (lf 96216999387275)) (lf 1400875) (lf 62128917192783) (lf 3449251)) (node (node (lf 117108525703317) (lf 136355548954736) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 66526963769369) (lf 3178821)) (node (lf 87421711769739) (lf 94300641405253634983526424) (lf 1892455) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 1417385) (lf 1663051) (lf 66528305913909)) (node (node (lf 7600770206283894702214) (lf 1876035) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4094042157) (lf 114912858284177) (lf 3490077)) (node (lf 87421443301523) (lf 92487031301390908245950482) (lf 51133398229021) (lf 3490127)) (node (lf 18144022454287) (lf 172627352502314) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 11476787339) (lf 548899) (lf 11476787339) (lf 11476787339)) (lf 88859811084653856798556166) (lf 6241787981) (lf 136905641238713)) (node (node (lf 7674638247921714299016) (lf 827482) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189349391) (lf 63227623530515) (lf 3244331)) (node (lf 6715326495144419672198) (lf 12148170901) (lf 6376087631) (lf 3539291)) (node (lf 18144022470681) (lf 1441184869865881632) (lf 136904835670185) (lf 100065222246416))) (node (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 3825541159) (lf 12322848423588720623686) (lf 1056863)) (node (node (lf 14161191059) (lf 868453) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 16443482325) (lf 3522871)) (node (lf 17044376608779) (lf 828762948696850582) (lf 123709823778976) (lf 3539303)) (node (lf 2214797329) (lf 1745101) (lf 16175177933) (lf 95667712540696)))) (node (node (node (node (lf 4764917767) (lf 10469720092) (lf 4764917767) (lf 4764917767)) (lf 319523) (lf 5973286983) (lf 132506722107568)) (node (node (lf 113809185431687) (lf 123157516910646) (lf 113809185431687) (lf 113809185431687)) (lf 7181033515) (lf 53331750395921) (lf 3383707)) (node (lf 954862087250813074) (lf 1080961229026295952) (lf 51133398278171) (lf 3293509)) (node (lf 86871821664394) (lf 136901614297257) (lf 1612345848116297798) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 123155906297886) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876141) (lf 50033081278475) (lf 16712114357)) (node (node (lf 44533509398541) (lf 933955) (lf 44533509398541) (lf 44533509398541)) (lf 11879686315) (lf 132506252353741) (lf 3440927)) (node (lf 100615985504407) (lf 1482805) (lf 15101305045) (lf 3244369)) (node (lf 10551960966121102950414) (lf 1548349) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 13624500363) (lf 737315) (lf 13624500363) (lf 13624500363)) (lf 100616656707719) (lf 6241755149) (lf 136905574121656)) (node (node (lf 1204243) (lf 16107044954) (lf 1204243) (lf 1204243)) (lf 1360113478899417102) (lf 14295916691) (lf 3440943)) (node (lf 48932092846089) (lf 16443187381) (lf 53332555800657) (lf 3375457)) (node (lf 18144022437905) (lf 1441222253261226016) (lf 59930565173291) (lf 123154966773776))) (node (node (node (lf 25840603766799) (lf 16644333688) (lf 25840603766799) (lf 25840603766799)) (lf 7046897705) (lf 114912858267791) (lf 1056889)) (node (node (lf 12013756563) (lf 933989) (lf 12013756563) (lf 12013756563)) (lf 3288702993) (lf 14161600663) (lf 3440955)) (node (lf 50029725442067) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 88521357631641) (lf 1630279) (lf 1974385) (lf 10201284632))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5248dc58b0be5 0x11da48ec30705f6 0x238c469854f092e 0x11da2a7c91711e2) (w 0x167a48fc4970aa6 0x1682490c3e107ce 0x121a491c21f044a 0x1fb2492c48b0852)) (q (w 0x24743074927860e 0x24ae3df876e9253 0x1c2435dc7bf0d75 0x1b7e3da86de925b) (w 0x16d4478492f8ee6 0x145c403493191d2 0x24d63df87089267 0x245c47685171015))) (q (q (w 0x24e60c681ba926f 0x238c426855103d2 0x1c4e34e87129277 0x24ce486893311d1) (w 0x1b0c1ef869b0e21 0x1ece3da87b2927b 0xc1c1ef493f8e1a 0x250e3df86da9283)) (q (w 0x25160f485550ad5 0x236a4a3c5b50c9d 0x1ef433c4949831a 0x1efc3af469f8d3e) (w 0x25363df87bc9297 0x15ac4a7c6790ebe 0x1bee3df86fa92a3 0x254e48484a90fc9)))) (q (q (q (w 0x255642484a90f9d 0x8bc38f875d0d9d 0x1dd24acc3ef12af 0x25762d2895b8d32) (w 0x1f924afc28306f5 0x25343d8496180fe 0x1b6a4b1c679129b 0xe041bd46db926a)) (q (w 0x259e14385dc92cb 0x1e4a4b4c0290911 0x25b63de896b8f7e 0x25be25884b707f9) (w 0x1e2a362c69d0d89 0x17cc36589718f5e 0x17cc4b8871a92e7 0x1d9435245f387de))) (q (q (w 0x25c612782dc8d4b 0x20aa4bac2fb07bd 0x19e24bbc8df0a66 0x1b0c34d87c78f8e) (w 0x1b843cb86c092f3 0x25f61e2882a92f7 0x25fe1ed83c5103d 0x26062d2824506fd)) (q (w 0x6f24c1c1450a11 0x261e0f48985831a 0x20f24c4c5b51251 0x20fa4c5c5510aaa) (w 0x26364c588d50ab2 0x1f7a4c7c29f05bd 0x183a4c8c1e903ca 0xf7c2b589938c9a))))) (q (q (q (q (w 0x2656384875f0f26 0x12224cbc41311b5 0x8240e849998976 0x1b1c3db86e89337) (w 0x74a19bc22f066e 0xe241b546e982a6 0x10ac2d385da933b 0x12bc2248482933f)) (q (w 0x9601280409343 0x1dba4d1c4290a11 0x12bc1fe476f92d6 0x269e2148419134b) (w 0x1c224d4c97b0379 0x12e430c49ab8df6 0x26be13285aa935b 0x19624d8c4b90ae9))) (q (q (w 0x1d2428d49b38ba2 0x5040e6468d8d1a 0x26d60a081d08e93 0x73a4dbc7491069) (w 0x81c3a449b98166 0x215405380149377 0x1d943b149bd9102 0x1cd24e0c711137f)) (q (w 0x270e3e287358f2e 0x20fa4e2c4c50ae9 0x1a1440049c78d0a 0x272e3b287369393) (w 0x1a5c37849cd8dc6 0x1d363df874c939f 0x1eec37e49d18ebe 0x274e34288d48dfb)))) (q (q (q (w 0x52430c8610029 0x1e44366486590ca 0x43e087822f0d52 0x150c29f84b307f9) (w 0x27562b885750d53 0x19e24ebc4130905 0x1a5e34b87c38f86 0x150c4ecc53f07f9)) (q (w 0x221c05988c293b7 0x218405488c293bb 0x278634c86e093bf 0x23124f1c70f05c2) (w 0x22224f2c8650152 0x6624f3c8c50166 0xff20ccc19b001e 0x21ac00a419b895a))) (q (q (w 0x154446c486b87fa 0x1efc37649e991ce 0xdbc4f5c7090ddb 0x27be34d86f493db) (w 0x1e6a4f8c9cf0d7d 0xdc24f9c60f0d3a 0x524f7c6c313de 0x1e5c3e2485590aa)) (q (w 0x27de33c86e113eb 0x1a7437249f985c2 0x27f6132837e93f7 0x23c2361c69b0d85) (w 0x280644f89ff8712 0x8bc37c87b90d91 0x280e05481ce8df3 0xfba502c0b305d9)))))) (q (q (q (q (q (w 0x1a543684a078e2e 0xd2c4ab4695845e 0x29c0e746d187de 0x282609b81cc92af) (w 0x282e432855110c1 0xdfa506c9c107b9 0x74a507c2270456 0x2cc0e94a11814e)) (q (w 0x25ce4b9822e9427 0x1cba50ac9e307b9 0x28663af8a178f7e 0x1d3a50dc4c513b5) (w 0x286c4244a1d8f76 0x19fc4264a1f9086 0xff425f856e9443 0x198431e85d113b6))) (q (q (w 0x286c4544a238cba 0x11ec41d4a1b9146 0x289e39a86c0944b 0x1a044784a2988f6) (w 0x19fc4784a2b8cf6 0x4ec0b74a2d8d0a 0x1b7e36f86f0945f 0x1a361f7868d0e31)) (q (w 0x1b0439b81bf1449 0x1b8437186990d36 0x120c02c80b48d37 0x1ed439946e18912) (w 0x1cce13282f08dc7 0x19e41ee89350f79 0x24d61e288268e6f 0x238a512c3c51059)))) (q (q (q (w 0x168a518c84d0ab2 0x24f40df4a338b6a 0x240c37c8396927b 0x1be64288014872f) (w 0x52507ca0f0029 0x15ec423485d90ba 0x23aa51bc84b146b 0xd5c0904a398af6)) (q (w 0x20840bd88d49477 0x28fe4d3861e947b 0x29062a583cb0361 0x9b2521c4df0a09) (w 0x10bc2ed426d844e 0xcea522c61d0c36 0x25e40df4a4786b2 0x23b433e89169493))) (q (q (w 0x165432d4a2b9456 0x1a643ca4a4b8b22 0xfcc1fb84d0949b 0x294617c83de949f) (w 0x19dc17c89e307bd 0x294e3da87a093c7 0x7323cec7bf0f39 0x29560a087bf83fe)) (q (w 0x295e11b823d0751 0xc623d1c69d0f45 0x105401a4a598512 0x93c4f187dc806b) (w 0x154446189dd0146 0x236a52dc0770aa6 0x122a52ec89d049e 0x6540e64a5f882a))))) (q (q (q (q (w 0x298e3d8865494c3 0x29960a8814b0029 0xee2533c70907b5 0x2352534c3db1356) (w 0x1a1a535c8c50aae 0x1c3638a6d8f6e 0x1eec3cf4a6f845e 0x29ce14f82e294e3)) (q (w 0xf7253ac3891225 0xdda53bc2df0db6 0x1a53cc2450646 0x1dc2343c6890d0e) (w 0xafc15446898dfa 0x1b763dd86dc8ee3 0x29ee1c38389101d 0x225a53ec9ab0775))) (q (q (w 0xe244404a7f853e 0x15442a988c29503 0xffc2814a6b94d6 0x2a1625a83fc9507) (w 0xb8a543c3310779 0x1a743824a89849e 0x1c1605781d08d3b 0x1332545c6990de5)) (q (w 0x2a3630d861d085e 0x1cba547c38907bd 0x1a64387472f92d6 0x19dc1e28a688d33) (w 0x1a6634c87948e1f 0xcc4387479587be 0x25ae198862e8e1f 0x732548c6470c4d)))) (q (q (q (w 0x27ac1b64a9381fa 0x1b743cf4a9587b6 0x1e163cb87848dbb 0xbb2380c5eb0e02) (w 0xbb23cbc2c1058a 0x2a2c3ba479f8502 0x2a5e2d2836b1517 0x1a262d28689150d)) (q (w 0x17a2543c3310771 0x1eec3c04a99853e 0x86a54dc6ef0f03 0x12d42444a9d897a) (w 0x185630a85fc953f 0x1e0a550c57b0bd5 0x189c2f287a10f6a 0x2a8e34e83b68f43))) (q (q (w 0x277a552c5c90c31 0x11c405789e50aa2 0x154446d49df94d6 0x154446e4aa791d2) (w 0x1d02555c8eb1553 0x2ab638b87418f6e 0x15ba394c7b70e51 0x2cc37c4aaf8972)) (q (w 0xbcc1774ab1815e 0x250633b89409567 0x2ad644982f90fd1 0x2ad255bc2d305f6) (w 0xc8c1bd4ab5923a 0x2aee20485089573 0x16923dac7b50ee5 0x257c136492f925e))))))) (q (q (q (q (q (q (w 0x2af6209848a92bf 0x121a55fc57b0b49 0x1e8c3174ac18166 0x102424147a38dee) (w 0x2b1601985089587 0x1b743174ac7805e 0x2b2611e83208dbb 0x186430e828d0bb5)) (q (w 0x2b3616283cc9597 0x672567c2030ae5 0xc8c1bf4ad18202 0x2b5611b83aa95a7) (w 0x183a56bc4f107f9 0x8dc18e4ab39566 0xa241d3431d863e 0x2b663188658863f))) (q (q (w 0xe0456dc5b30cc1 0x197414885d895bb 0x1dbc2d14adf8cb2 0x1982570c6770c1e) (w 0xa941908289051a 0x17a2571c2ef05e2 0x12cc0cd4ae58f0a 0x2b9e059848a8337)) (q (w 0x9b2372c9f30dc9 0x257c1bf49f38506 0x1fd63fa801492bf 0x2ba6464855711b1) (w 0xfbc0038a6d0e2d 0xc941978a6e8e2f 0x234c2ab88e2864b 0x14142788570865f)))) (q (q (q (w 0x8c6118801494db 0x2bae430855710b9 0x73a576c4c507f9 0x155c44d4aef812a) (w 0x155c3ff4af1913a 0x119c2b84af38ffa 0x175c32c4af58aea 0x8ec01e83fc8baf)) (q (w 0x28365068566807b 0x1e6257bc4a90ad5 0xa4432e47998eca 0x27ac1ef4af98cb2) (w 0xce41bd49eb86da 0x2bf63dd86bc95f7 0x194e33c894d0ca5 0x1f024a6c94f0acd))) (q (q (w 0x19e42928aff943a 0x10e421f87169603 0x15c410784ce887f 0x2c0e1fb83f30ade) (w 0x2c162f583b30c5d 0x187a583c4ff09f9 0x2bf43a74b098b8e 0x2bf62d9861e8e9f)) (q (w 0xe541ef865505e6 0x2bb625f8aec9617 0x2c3621e817b0a51 0x97400a82a50485) (w 0x5e40dd4b0f84ce 0x1f2c0ec87ee9623 0x2c56209850a9627 0x121a3cfc79f05e1))))) (q (q (q (q (w 0xfa58bc05d00aa 0x1c1c3964b19851e 0x1cb600384450d26 0x1d8a58dc20503a1) (w 0x1a5c37847638f32 0x8140e4469786da 0x286423b41c9812a 0x25e40dd46f18ad6)) (q (w 0x286624b86088f33 0x7bc41a8197102d 0x124c2b54b1d83c6 0x2c860f187f6963f) (w 0xfba3e0c7c10cf1 0x5b43fb47218e42 0x19e44fa87749647 0x1dd644985b50b3e))) (q (q (w 0x15ba4fac1470fed 0x2a40e94b25891a 0x2ca63088658964f 0x1592595c1d50399) (w 0x167a3dec7bd1296 0x11da3b7c6090ede 0x1a743e4494b891a 0x2cbe33c83bd165b)) (q (w 0x141237bc7150ded 0x120a598c5010062 0x732599c487005a 0x1bdc1b84b35840e) (w 0x2cc420c8500966f 0x1f5405188349673 0x2cf61cf86609677 0x251a59fc4970c19)))) (q (q (q (w 0xbc136496392c6 0x167a5a0c37906f6 0x79c41a4b438f6a 0x11b4234856e968b) (w 0x2d26594856e968f 0x167a4b6c96d0cf1 0x3f41bd4b4b8b6a 0x16ac1418660969b)) (q (w 0x9842d54b4f8b9e 0x1c6e38d83ee96a3 0x259e2d489670b61 0x20d25a9c5c70cb1) (w 0x299409d8b219642 0xef25aac851002a 0xa1c2ec4b57831a 0x2d6e0c6852896b3))) (q (q (w 0x17ca38fc71f07dd 0x9e42e24b5d8576 0x2cea5afc59f0b4a 0x19e259dc1e903fa) (w 0x26c00a47bd8f7a 0x65c53281d1032a 0x26dc41a88170faa 0x7540f481f503fa)) (q (w 0x2ab41f7485190a2 0x1d563b2875494cb 0x167a556cb2d0cf1 0x258c4494b2d8b66) (w 0x1dd63ba888e96c3 0x13f25b0cb61111d 0x2ab41dc4b63822e 0x2a041ca89f4955b)))))) (q (q (q (q (q (w 0x1b8e371877293eb 0x149a3b9c94f0ad1 0x1402540c67915fe 0x171c30c4aff8826) (w 0x2d9e0408a4896cb 0x11dc4e1c9c30cf1 0x2dae04081bc96d3 0x11ea5b6c03306fd)) (q (w 0xe1c1ef4b6f87fe 0x20451481bc96e3 0x2dce04087d49453 0x262624684bb1311) (w 0x28ea012c2850049 0x8ac19d428581ea 0x9ae113826a8677 0x190a138c22704e1))) (q (q (w 0x8b42c146438b2a 0xa9e11482a68b07 0x9ba154c2290551 0x8ac19e426f844e) (w 0x267e2c8899e867b 0x17f2155c2290555 0x16442ec45fd8b26 0x17762c885dc8bb3)) (q (w 0x291a2edc5910bb5 0x277c4c64a3b8456 0x291e0548ab093bf 0xa8a3b8c2290ee1) (w 0x19ec4a342a38442 0x17062c485c0928f 0x251231cc58d0c71 0xf8420349458d0a)))) (q (q (q (w 0x111e1f18446880f 0x170a222c3e30889 0x16242e245c38b12 0x18ee2c6863a8b8b) (w 0x17d212ac21f04a9 0xf9426d45f58b16 0x13761f284dc89b7 0x95a12cc21f04b1)) (q (w 0xf842024257843e 0x15fe112857e880b 0x16022bec2250af9 0x4ec5214581844a) (w 0x29060388a409563 0x24e230ac5930c29 0x1d244c649398ab2 0x2bde3408af696eb))) (q (q (w 0xcda4c3c555130d 0x21f41cb43378446 0x2c0e2a08b02872f 0x1cb2587c229161d) (w 0x296c4c5472d87c6 0x10fe1f1843e9317 0x1bc2506c6851419 0x156c51446f18aa6)) (q (w 0x288e5258a229453 0x2b8a4cac67f1329 0x1a440034a5b814e 0x1a4e34980068d23) (w 0x1a345c68b000d 0x1b1c11740078d1e 0x1b1e364822e8d1f 0x8ba364c6cb045d))))) (q (q (q (q (w 0x1b3c11746cb8d9a 0xd463758350845f 0xfba366c71907dd 0x1f2433c43ef8e3a) (w 0x19e63e286788d9f 0xd4235ac7bb0d69 0x1d9435b43518f76 0x1a9e38a86a68d6f)) (q (w 0x1da235cc7150d71 0x1edc39146eb8f6e 0x1a863db86a08e2b 0x1ac2355c7b70d55) (w 0x1edc36946b18f6e 0x1a2e3dc868a8da7 0x1b32363c7b90d8d 0x1ebc3bd46cd8f72))) (q (q (w 0x1c763d787a68e33 0x1b22003c7af000d 0x1ebc38d46c98f5e 0x1b2e3c886ca8e37) (w 0x1caa1f7c79107dd 0x1d743a147238eba 0x1a463ae86908e57 0x1a4a38fc75d0e3d)) (q (w 0x89c00a46938e0e 0x8d611a8014844f 0x52116c22d0029 0x8a400a421d843a) (w 0x8ae11580148453 0x52119c2330029 0x21a400a470790b2 0x1d7641980148e87)))) (q (q (q (w 0x523b2c86f0029 0x21dc00a476990f6 0x1e4640a80148ef7 0x523d3c87f0029) (w 0x1f4c00a47af90e6 0x360068242802b 0x90a008c0110485 0xf9c2bf40138026)) (q (w 0x15f61f3857c8487 0x90a2bfc3e70b01 0x161c2be42438b0e 0x15fe2c3857e8afb) (w 0x267a2c0c58f0b05 0x11a430a4583850e 0x1ede231856e8c2b 0xdfa3dcc3ff0905))) (q (q (w 0x3411547bb8056 0xf141ed47c58022 0x1f4e50e87c08f93 0x15ba40ac43d1601) (w 0x11b430e483393b6 0x21a61ca83de90b3 0x2562437c2f307b9 0x257a439c5bb0b7a)) (q (w 0x1c2243bc00b01fa 0x1a64306487b8d3e 0x267e33f889690ff 0x6f2571c5f71595) (w 0x2dde23e8b01944e 0x11325bcc1bd1069 0x12242418b7b80b2 0x12ec48e860c96fb)))))))) (q (q (q (q (q (q (q (w 0x2dcc23c4b7f891a 0x11e25b9c48d0996 0x83c2b949c39386 0x21fe43f83dc9703) (w 0xcda5c1c87b07bd 0x24fc32a4b8584f6 0x3437c4b8787be 0x11e25c4c0110026)) (q (w 0x6340408b019602 0x2e360a985089717 0x2c06040849b1601 0x17924b2c32312c9) (w 0x2ad439b4b8f8f02 0x1f4201847a9723 0x2e4e26c843e80fb 0xf6a5cac3ff08ed))) (q (q (w 0x1cd423e4b9790f6 0x276644689d89733 0x14025cdc1bb1069 0x2e76269851d172a) (w 0xe044fa83951645 0x2e7e09185089647 0x89a5d0c17b102d 0x18c43134ba38056)) (q (w 0x2e9e38f877c974b 0x2ea636387790b81 0x7425d5c0590df1 0xfc0b74bad8136) (w 0x1f1c4e58b72975f 0x2ec61e28b9696e7 0x262448e83950f29 0x75410382090fee)))) (q (q (q (w 0x156441a85710ade 0x155c4428aaf1126 0x2ece10389b48f2b 0xffc448843d16d1) (w 0x26225b4c8850a02 0x224c57f888f12da 0x15bc2468b69155e 0x2c0c5d0852a9313)) (q (w 0x10f43e38b730eaa 0x2da644288351122 0x205c3fb83951761 0x7545b48203040e) (w 0x2624269856f0ae2 0x22341fe89d9112e 0x2dfc2f6867496d3 0x2e4434f83bf0f26))) (q (q (w 0x15bc25d857103aa 0x13cc5b48aaf1126 0x225c44683fd1312 0x259a4c4c88713b2) (w 0x2abc44784130b02 0x221c2ab88850f2a 0x262444b89d9111a 0x26260ba81ac8f2b)) (q (w 0x205a5b4c4d30a09 0x15c40ea8b031762 0x18f432e838113b2 0x2c0e3ca888d07fa) (w 0x2ca433a83bf172d 0x18f432e83811606 0xff42b881d50ade 0x2c0e3ca89d9111a))))) (q (q (q (q (w 0xf7c34cc6990c1d 0xe042d9891d16e7 0x224c31e865d0cb2 0x7545818aaf0976) (w 0x27642b7848d0ae2 0x2c0e3ca888d07fa 0x2dfe4428557110d 0xf142d9869907b9)) (q (w 0x205c48e863d0cb2 0x221c2ac88350406 0x12ec246857103aa 0x2dfc55788930ade) (w 0xff44ec87951606 0x1e5657a8699911a 0x138443bc10310ed 0x247443487f693b3))) (q (q (w 0x2e42434c1d5041a 0x1c4c4348817078a 0x130425f88930d9e 0x1e540ea85430ade) (w 0x1d423cac8970d32 0x3cc08f475194a6 0x1402434c1b3035e 0x2e461ff8b0389a6)) (q (w 0xad42fa4ba18a4a 0x2ed62f58bb18bca 0x28325c4c88d1711 0x299426e4bb783ea) (w 0x299600d840689bb 0x2ee624b8479123e 0x17023dec4970f79 0x188c329864f04fe)))) (q (q (q (w 0x2ed43e187b30af6 0x1b3438d87790f16 0x1e0421e881509aa 0x5043fb46238f82) (w 0x7a441a81fb0a0a 0x15ec2f247798ace 0x2eee2f68891087a 0x2ef600d86930e4d)) (q (w 0x11e45dc84d90096 0x20542f48529123e 0x1f043c08a1d087a 0x2efe24b87c71396) (w 0x2ee426c80451779 0x1494294891f08f2 0x5042824bbd892e 0x11ec00f81c09783))) (q (q (w 0x10fc5e08835011a 0x189c26984d90a46 0x10e438f876b0afa 0x191c2da8bbf177a) (w 0x213c441888b0c12 0x145c3fb850d0a26 0x1f0c52986cf0d8a 0x1f1c4e587c1143a)) (q (w 0x2efe24b869f0f26 0x2f0e2a4854b07f9 0x20d22bcc5790c5d 0x11e42b48bc1036e) (w 0x272c4df84d30a52 0x1f043e38815143a 0x16643044bc5887a 0x1e4c2f28bb9123e)))))) (q (q (q (q (q (w 0x1f1c34f87811396 0x1a543c745998f82 0x2c16582852a978f 0x2c1426a84d90e2d) (w 0x18242f585ef0542 0x223c2da857b0802 0x11e41ff801b12ce 0x22344498497123e)) (q (w 0x225c42788831116 0x13437c4bc9887a 0x44c59881cf035e 0x60c27e8835102e) (w 0x14a42698175031a 0x1f0450e843d102a 0x11dc3928a649797 0x144c2af86cd08f2))) (q (q (w 0x16ac140861e979b 0x2e2423b85cb091a 0x13f4280811b07fe 0x13d44c4852a979f) (w 0x205c5e7898989a6 0xff44478bcb0a66 0x19ac2fb85f91776 0x10f444686650cda)) (q (w 0x272c33c8a4d1792 0x1f0450e87810f8e 0x22442c087c314a6 0x145c3fb4bcb912a) (w 0x5d40c689b70ef2 0x10f440a852909a6 0x1f1c4df87c1143a 0x2e742bd8b048ef3)))) (q (q (q (w 0x14c421e855f179a 0x27d432a4b9d8a5e 0x11dc24686190b66 0x2f3e282850107fe) (w 0x2f461ed81fb0fed 0xefc0c68b23136e 0x14ac0ba84f51312 0x2a4c41a498989a6)) (q (w 0x5d44c4818d09c2 0x2e745e784d30a56 0x1c4c21e88831116 0x1f0c3d98a530d9e) (w 0x272c3e08781143a 0x14cc40b852d0f8e 0x2f2c44388950ef2 0x272c33c8a4d1792))) (q (q (w 0x160452987810f8e 0x225c3e187c1143a 0x1de644388951122 0x188a4c4c3950ca5) (w 0x188e2b28493091e 0x2222549c1fb07b5 0x1fda591c8850ef2 0x2f2e0fd8bc990a2)) (q (w 0x1fdc105891d1329 0x15ac2998517102e 0x189a5e7c1d50ad2 0x223c2be840f1606) (w 0xaec30785b50c8e 0x1c7c3c5876b1236 0x106c441888b0e36 0x2e865d0891e97a7))))) (q (q (q (q (w 0x143424b8bd30872 0x1d544e58bc5112e 0x2f3c3bc87c314a6 0x125c3e389bf0d3e) (w 0x1ef45df85170fee 0x10e644b8679149a 0x11c34984d91609 0x2f34201857b0bd6)) (q (w 0x224421e891f08f2 0x294c3aa89cb109e 0x1c843e087810f86 0x106c441888b0a62) (w 0x1f1c4df8bcf0ef2 0x14bc44b84970d3e 0x9d41174bbf8872 0x16843078635179b))) (q (q (w 0x17c42da857b128e 0x1ed424b85991772 0x19e452687c30f66 0x1c945df8891087a) (w 0x14c429786cd0e3e 0x2f3c3bc841b0872 0x1f1c34f89cb137e 0x213c441888b092e)) (q (w 0x3f42704439912e 0x103c2ccc5090a02 0x251e2e485a88ef3 0x2343494bb9881e) (w 0x20d41ff818b08fa 0x213c4418bc10a02 0x1d5421e85291396 0x205426c84d30f8e)))) (q (q (q (w 0x22445e2848f0e42 0x144c28685170fee 0x2efe44b88831116 0x26fc5df86231121) (w 0x225c441888b0f8e 0x51c13546238872 0x1e045ce8890977f 0x1f044e5875514a6)) (q (w 0x220c44587c70f86 0x1fda5cec623112e 0x12643ea820b1616 0x2c8c0ea856b091a) (w 0x2eec2c0888f1772 0x1f1c4df855d08e2 0x10ac2cc4bbb912e 0x2c8c1f98619178b))) (q (q (w 0x123424c87d50416 0x157423888510ad6 0x15ac2468b0a90a3 0x2eec42887f703f6) (w 0x1e0444b87c7137e 0x1f0c3e087130f66 0x188c29988170d9e 0x10e65ce84391126)) (q (w 0x1862311c40f0b51 0x2252428c42b0852 0x10bc30d44398872 0x299423b4b238c3a) (w 0x5040e54a6588f2 0x19541a68638973b 0x51c2844bbb8c9e 0x115c2298476979f))))))) (q (q (q (q (q (q (w 0x1c6c3ac853c97a7 0x189c07784da8eb3 0x51459040ef8c52 0x2e6a590cb5502a2) (w 0x2d725aac1230282 0x16d4304860f08ba 0x2f561ff850896bb 0x2f5e22e84530bc9)) (q (w 0x1e2a21cc439110d 0x1a543bf47198e32 0xf6c4e0856697b3 0xa5601c829497b7) (w 0x16aa142c28502dd 0x2eda5eec5b10856 0x105c2844bb7878a 0x2f8638483de97bf))) (q (q (w 0x1be60a2813b0df1 0x16625f1c0ff06f5 0x1de25f2c3f30852 0x48c5b4477987e6) (w 0x2fa6269862a97cf 0x1e5621c87951111 0x22243ca8be50add 0x60c29447958872)) (q (w 0x14b421e87c70eaa 0x1e544438547102e 0x183a21cc4391112 0x22423cac49b060e) (w 0x3c409044398872 0xa8a0b9c17102e6 0x2f7a36bc6c90dae 0x7e43ea4beb82a2)))) (q (q (q (w 0x73c59087f7012a 0x75441a81cd136e 0x2fb619a862a936f 0x73a5f7cba70b85) (w 0xcc1354bf180ee 0xcea5f9c5ab0b52 0x2fd61bf837d06a6 0x14225fbc14f04d2)) (q (w 0x1dc5b74bf9881e 0xff25b7c1d30a12 0x17342d44bfb8ba2 0x188e2e6862297fb) (w 0x2fba5ffc15517bd 0x169c1be4bef84fa 0xe840a386610a12 0xa0c1ba826a9803))) (q (q (w 0x300e28485ad005e 0x301631f839b0cb5 0x301e3e18a530c4d 0x2e22604c4d31781) (w 0x18f432c4c0b969e 0x303e2e78b3c981b 0x2f2e3af8bcb0ad1 0x30461f983f70d31)) (q (w 0x2e22609c4610f6d 0x166260ac3c90796 0x205c60a86750c7a 0x305e1ff852d0a66) (w 0x305c3de841f1779 0x125c48f86090bda 0x165c2e385cf1126 0x10f421c884f1106))))) (q (q (q (q (w 0x1a7c3c985b31112 0x22443e387551396 0x1a4a3dec895110e 0x1c8458282a109b2) (w 0x220c44585310a5e 0x20525dec5eb109e 0x100c2008bbd1606 0x223c2bd859f07fe)) (q (w 0x1ed452987810f7a 0x1f1c3e187c10eaa 0x221c448843d112a 0x302a3dec5b31112) (w 0x10845f74c0b8bf2 0x125c48f860d0c12 0x222c2f68c0b1126 0x2fbe2cb86451106))) (q (q (w 0x18642d4848d1729 0x305c14185ac972b 0x2e54449891f07fe 0x1964330863f17de) (w 0x2f422d6c52f0a62 0xeb419888810742 0x198431883810c52 0x223c2bd85eb0cb2)) (q (w 0x272c52987810b5a 0x1f0c3e087090f26 0x160444a869f0f8e 0x22244438891087a) (w 0x224a2d6c7bd0872 0x113c5f78ba1172a 0x1d5426a877907fa 0x1f1c40a87931396)))) (q (q (q (w 0x160444a888d0d3e 0x22244438891087a 0x196431f863d0b5a 0x18a25cac4390f7a) (w 0x17ac32c86310766 0x1d5452987810a52 0x15ec3e387c30f82 0x1ef42d68b95111e)) (q (w 0x224421e88950872 0xffc2cc45ad910e 0x285c3c989288f7b 0x123426083ff08ee) (w 0x1a644ed856f0b32 0x16cc2e385cd1126 0x221c448843d111a 0x1a6621c85ad1822))) (q (q (w 0x276c1ff894b0add 0x1f1c4e587791806 0x224421e8581111a 0x16b434c8661110e) (w 0x1c642fa46998872 0x116430082b516be 0x167c2f285eb084a 0x272c3da878108ee)) (q (w 0x1ef43e387c30f82 0x304434c888f0af6 0x222c448843d0b5a 0x225444384390c8a) (w 0x16b626a8b928873 0x1a6609181531735 0x19d238cc18d1069 0x294c3e14929982a)))))) (q (q (q (q (q (w 0x2e4e5a78bf29297 0x6ea5cac3150c41 0x1ac0694b9b8256 0x2f464b6860e9743) (w 0x73a3dcc4370f71 0x16a25f7c0a30402 0x2c840e84c038826 0x26dc3ea8b1d0146)) (q (w 0x7540f181f9106a 0x1dc5238b78936f 0x2de62bd859e963b 0x275c605c3ff111e) (w 0x302c2804c178906 0x1c62605c4d315fe 0x134c26f8527148e 0xc2436386e68e33))) (q (q (w 0x10544b485088613 0x25a631e8ade8dcf 0x305c21b8c0b0a49 0x2e241568694948f) (w 0x22042db839f0e42 0x186419583311126 0x213c441888b0cca 0x1354227863f0b66)) (q (w 0x189c31483fd04f2 0x15ec1ff84090b4a 0x18c431e888f0b32 0x16cc32c86611806) (w 0x22344488581148e 0x1f1c3aa8439110a 0x22543e18a530f6a 0x25a61f989689817)))) (q (q (q (w 0xf7a60bc2531101 0x13cc1fe4c198c0e 0x123434f8bca9837 0x11125e5c8891816) (w 0x9b2605ca070e52 0x18ea60ec5d30b8e 0x307e313862f068e 0x6a2610c63d07f9)) (q (w 0x221a611c20b00d6 0xccc3494bcb9796 0x1c9c31788810086 0x101426981471642) (w 0x107c01085010a12 0x220c2cf85a107fe 0x1145374333909e 0x1b9c5d584888e4f))) (q (q (w 0x1422440c41313ae 0x2bfc209888101fa 0xfcc20485989103 0x309602b84869757) (w 0x145c28486f90fed 0x10e444088848df3 0x27d64fa8b14984f 0x1c6621c88850e32)) (q (w 0x10dc29284d313e9 0x1ecc32a87190916 0x15943af87610e9a 0x221c2d988971112) (w 0x259c25783fd091a 0x309c2178bcb0826 0x10e444285811806 0x245df4719911a))))) (q (q (q (q (w 0x145c37c85090fee 0x16c414387190df3 0x225c44484131806 0x10e444285811796) (w 0x8439284048e33 0x127431985a10d9a 0x1dd45b085b50946 0x10e4441888b1126)) (q (w 0x1d863e187b5111e 0x149459084d30a15 0x120c244843700b2 0x10dc59d848693eb) (w 0x102456585ed0bca 0x1d844fac88d13ea 0x10e4442894d0aca 0x1d5434f875f0af6))) (q (q (w 0x223c3e087810f8e 0x16d45234761912e 0x1d5421c88851126 0x223c3e187b50f8e) (w 0x1412590c887112a 0x1794269852316aa 0x2b2c32385ed0c4e 0x1fdc59089f5148e)) (q (w 0x221c3b085171756 0x15ec21c8885111a 0x1ed43e387550d86 0x1f043c087c314a6) (w 0x1d8644a8897111e 0x134c3ea8bc11689 0x191c4498627097a 0x145c3fb83330b6a)))) (q (q (q (w 0x1d8424685650ad2 0x1d7c2bd8439110a 0x1f0c52987b50d3e 0xcce44a8897111e) (w 0x17c430582af0bcd 0x168438f8277045e 0x127431986350caa 0x224c5b085b50946)) (q (w 0x15ec42788831116 0x1ed434f87b10f26 0x223c3e087810f86 0xcce19988908acb) (w 0xcca3b0c6cd0e49 0xcce5e588890e32 0x1a522a6c3f30a99 0x168238cc301060a))) (q (q (w 0xcda4fac5bd0496 0x10dc2434a478682 0x275c23286189643 0x20d259dc4af0b8e) (w 0x12bc5424b45930a 0x2b0e25a8ac296c3 0x187a4dbc9b71791 0x2dec2444bbf8512)) (q (w 0x73a5bdc41313ae 0x2df25e4c48b00ba 0x118c56b4bcb8812 0x2b5e38f87aa88c7) (w 0x1be2613c5c71805 0x104c60185b10b96 0x17aa37ccc27112e 0x1dc5a24c298542))))))))) (q (q (q (q (q (q (q (q (w 0x12343ea84890146 0x1d7c361856b15ee 0x10e4442869f0f8e 0x222444384131126) (w 0x2bfa5a2c439110a 0x30ae209850901fa 0x30b633a84f315fd 0x2204257861107fa)) (q (w 0x16a45dc8287182a 0x22345a285810b62 0x221c29988170a5a 0x221420988890666) (w 0x3e458a48818872 0x11842264b458202 0x1684010859e9773 0x14742f28bbd0c02))) (q (q (w 0x223c2bd8565183e 0x29c43c087c70eaa 0x1eac3e187b50f82 0x222c44984a30e3e) (w 0x2224298852f1106 0x1d7c2b588910666 0x1a4a2b2c8890d3e 0x167c3c784d90042)) (q (w 0x17d458282a10b42 0x17ac30c82b50b66 0x2df421b85f70bca 0x14c442788830906) (w 0x22442bd85ff110e 0x2c1c0ca81048c03 0x44c3188323016a 0x189c317800f09be)))) (q (q (q (w 0x147405d8487163a 0xff425584370a42 0x17b42fb873d0bca 0x16cc21286190d9a) (w 0xffc20484150b3e 0x1ed42b5848d0c02 0x1b0c3aa878114e2 0x1f1c3e087c30ebe)) (q (w 0x17fc448857b0d3e 0x2234440888f0aca 0x14bc29888831116 0x221c2998817112a) (w 0x2214199852d1112 0xdd432e41058872 0xa1c017826b0227 0x166428484f312ce))) (q (q (w 0x1de42d885a90df2 0x1596446841315fe 0x14145de8699182d 0x189c269851d0a3e) (w 0x16cc21386590c62 0x1dd42cf85a5112e 0x1b0c2bd83331112 0x29c43c087c70eaa)) (q (w 0x223c3e187b50f82 0x16d45818c1e8a3f 0x1eac20280210b42 0x107c503871f0e2a) (w 0x222c449851f07fe 0xccc29785311106 0x29c42bd84391112 0x223c3e187b50f82))))) (q (q (q (q (w 0x2be459489288a3f 0x1ec5de46998c7a 0x2d5441a8521037e 0x1fdc28481230282) (w 0x1a6444b85130a2e 0x12bc25a87d507fa 0x14b44468601097a 0x15ec4438533102e)) (q (w 0x14745da46019122 0x1e345af86470c4e 0x167c213871f0efa 0x147c2ff860107fe) (w 0x1d543c08a710f6a 0x1f1c3e087c30d86 0x16042b2888f0af6 0x220c44581051122))) (q (q (w 0x14bc2988439110a 0x22241998887112a 0xcce1d28660820b 0x102c5fe451f8b9e) (w 0x1596140826a8817 0x1952300c46907f9 0x1ecc384856b1832 0x1f1c3e1869f137e)) (q (w 0x1be63b1860e8d33 0x41239ec1950395 0x10e44428889136e 0x1d8e09d816a820b) (w 0xde23bac1490399 0x2eac4ed48178646 0x30440cd856f109f 0x41421c8885111a)))) (q (q (q (w 0x10e631f865c820b 0x2222440c4f707f9 0x1a0c082488b8d0a 0x19c432c488f9126) (w 0x276c2e886191253 0x267c445888d0ade 0x10624dbc88f020a 0x137c284833b16da)) (q (w 0x81c1d38b3902a6 0xd6c21e8b8b106a 0x174c33a8a231122 0x1f5424688850c22) (w 0x15c40ea84c50996 0x2bb431e8b530a7e 0x2bb431e8659111a 0x223c4db899f111a))) (q (q (w 0x1f56082888b110e 0x224a445c69d0775 0x2a2c2cf488f8d06 0x224e34281049123) (w 0x4144db84b9111d 0x41644988890faa 0x15aa3eac6910f55 0x4fc0e8488f8df2)) (q (w 0x267e0c185269127 0x89a4dbca010ca1 0x1422545c02f01fa 0x38c0874b1d882a) (w 0xae40ae84ed0696 0x6940d1852704f6 0x1ae43a683db07ba 0xf143b3875f0e26)))))) (q (q (q (q (q (w 0x116c27686d081c7 0x6940d1827b0572 0x5760ca8854821f 0x1fe215cc3951159) (w 0x16c11444ed8282 0x22b428b84ec8da3 0x2d7e14b82ec96ab 0x5725b6c15103a1)) (q (w 0xe545ed415d832e 0x1b6c16f4b8b8a2e 0x6140c48692976b 0xbd417b868e977b) (w 0x15142a083fc97b7 0x2ede2998bb697fb 0x30561e0838d07b5 0x305e17a82f7045d))) (q (q (w 0x228c009801110a9 0xac17285649833 0x30660068c188acb 0xbb2617c09d05dd) (w 0xc341764c318626 0x30d6055848a9867 0x30de3cf826f05e1 0xbc2396c0490e59)) (q (w 0x16aa61cc2ef0ee2 0x80c0e74c3b84ba 0x30fe0598488987b 0x306256bcad71775) (w 0x2941774bbb9146 0xbec2da8b869833 0x6bc07981b2970f 0x310e143826e9883)))) (q (q (q (w 0x1872622c25d05d5 0xb2c03a4c47858a 0x6f2165c1ab035a 0x1682624c17b0ab2) (w 0x18c432f4c4b8f6a 0x14045458508989b 0x8dc1868a44989f 0x1b9637282e098a3)) (q (w 0x26962418ac31349 0x2b0e4c680b314d5 0x2a52629ca7d07b9 0x2a561e28677070e) (w 0xf7a4f5c38713d5 0x3ec1154c5593da 0x31660a8898c98af 0x30dc13782370551))) (q (q (w 0x316e61b805b1872 0x122262ec3a106f5 0x317e5738bb99772 0x89c630c1010a09) (w 0x74c5358c5f082a 0x86a631cac3131a 0x28ec32d4c658742 0x2b844988c6506f6)) (q (w 0x2b8617988ed0bb2 0x46608c839902dd 0x269c186821b0022 0x9bc553803f15c2) (w 0x1e7c1ff841301a2 0x12344d18ae705da 0x65c58b805d00b6 0x9146318009001e))))) (q (q (q (q (w 0x7440e98a6b11ce 0x30e2570cac3131a 0x2b84631c2f100b6 0x2b86561898d03a6) (w 0x1bb41b6833111dd 0x7541c383df0e12 0xbc4179805b039e 0x2004091867705de)) (q (w 0x21940a9889f0282 0x2b8462c898d0296 0x2afc4774c679586 0x2b9c1ff8413154e) (w 0xbcc176805f11d6 0x1bb44ad870907be 0x7541c3836f0de6 0x48c33b8197039e))) (q (q (w 0x54c44f81411002 0x31644c6814b10ca 0x9145618a6b15c2 0x27b41ed4abf98ce) (w 0x27b633b83c5070e 0x504400812303aa 0x26345708153113e 0x2afc4108c67048a)) (q (w 0x2b9c2098c36957f 0x319e0e7805d00b6 0x54c0a58865157e 0x2b0c5358ae118b2) (w 0xbcc1744abf931a 0x2b861588a6e9587 0xdf24f5c67713d5 0x89c1784c5984ca)))) (q (q (q (w 0x54458e4c698452 0x174630886098d7 0x154463580b303a6 0x31b64c68a6b157e) (w 0x31ac4308c6103a5 0x29ac0598abf0aa2 0x5bc10d4c6f931a 0x3c1b9833b06ae)) (q (w 0x104c61b82f1032e 0x2b0417680d1007e 0x31b4573840903a2 0x31bc02d879f18d6) (w 0x263453580b303a6 0x168c2da88de86e7 0x1c24008892b061a 0x86c47183df0732))) (q (q (w 0xdcc1bd838118ca 0xbb412282f301a2 0x16c178879f186e 0x265c2098c6f032e) (w 0x31b45738ac107fe 0x19dc0e881d303aa 0x154446c8c6b0166 0xdce4c68a6b157e)) (q (w 0x17c137841315cd 0x2cc17782ed0506 0x104c02f8c3698cb 0x2382636c489090e) (w 0x1ffc09189eb0662 0x26340a9889d0282 0x75455f855106e6 0xe1c62a49eb85e6))))))) (q (q (q (q (q (q (w 0x16942bd88e098ab 0xe1c1b786f312b6 0x22740a087ff0246 0x265c1ff88dd048a) (w 0xbbc176805f15ce 0x31ac43089eb0166 0xdcc0a9814b14d6 0x319c55f8551131a)) (q (w 0xdcc0a9814b10c2 0x154453580b318d6 0x2f221b9c98d157e 0x52c43049eb8152) (w 0x2d144ef4abf82a2 0x27ac55f81d1039a 0x2f265358413131a 0x16a42d8828704d5))) (q (q (w 0x4040cb886084d7 0x28c0a08bc10396 0x7d43ee87ff103e 0x277a633c1fd03f6) (w 0x7442828c6f8202 0xe1c3ff814116ea 0x27b440f4b75931a 0x50455f87ff032e)) (q (w 0x262c0e881cf0246 0x2afe20a8c671317 0x262c633c1fb0ffd 0x31bc285498b8282) (w 0x2afc4c581d1039a 0x29ac4c6824f16ea 0x2a9c1b9888711aa 0x3fc4af498b9792)))) (q (q (q (w 0x7344ef80af157f 0xdcc4c6815303a2 0x22725bacbc914d6 0x7324c5cb751316) (w 0x21925bac14b168a 0x27ac5ba89df16da 0x1544535898d0826 0x7b44f64b6d9316)) (q (w 0x227c0cb824f1042 0x5040a988651002 0x7440e7812302a2 0x1544444898d13be) (w 0x2db455383731316 0x93c1bf889e93db 0x1c244a182e1048a 0xbe40f883c507ba))) (q (q (w 0x65407f87df1042 0x7440e680770146 0x2db455389ed0296 0x2224535898d0cee) (w 0x262e1b9898b0aa2 0x27b61e281f107b9 0x1f7a5b6c1f71281 0xbec17c88ed097a)) (q (w 0x2f260a581cc96eb 0x16c2637c14b0fe9 0x103c1fe4c718826 0x31d6209826a98e7) (w 0x1a2614f857b0d11 0x1a2263bc4d30c5d 0x221c46e8689849e 0xdea63cc3730aa2))))) (q (q (q (q (w 0x9b411c82830676 0x31e444e8c7b97ea 0x122c1ff89970826 0x282c2a8805d02ea) (w 0x26341b9898b0386 0x31f617d82dc98f3 0x31e62a88c7911c1 0x23bc63d8689113d)) (q (w 0x26344c581c302ea 0x29ba63fc3731112 0x23aa640c2510492 0x2a9c24583ff18fe) (w 0x282c02e8c79157a 0x2a9c34488ee98f3 0x227c47583731112 0xffc1b9895f02ea))) (q (q (w 0x262c4c681c30a16 0x2aa434488e098ff 0x31fc2a88887113a 0x2a9c4af850b07fe) (w 0x31e45a280ff0202 0x26340e1817506e6 0x26340e18b1d1316 0x15ec31346899316)) (q (w 0x1a240e9898c9553 0xf843b0840498f3 0x31fe17d8c548ec3 0x154444e4c83849e) (w 0x1a243748c85913e 0x29c43154c87931a 0x322e4fd82dc9913 0x32363ef85510fb9)))) (q (q (q (w 0x75464381231905 0x1ffa641c98b0cee 0x221a643c8010aa2 0x320c444c8890aa2) (w 0x26340a08373190e 0x323e198836a9907 0x1a244c68c8303a5 0x164460188f49907)) (q (w 0xbec5b84c918b1e 0x324e2c0826a96e3 0x263434486e902a2 0x320c55383730826) (w 0x22261b98888992b 0x2a9c2098c950a11 0x104c2844c839906 0x23b42a888de992b))) (q (q (w 0x1b6e36d82dc992f 0x3266477855111c1 0x27fe4ff855111c5 0x268624489a11509) (w 0x269c1fe8449090d 0x26864d084130812 0x2a161f3858714dd 0x1ddc37b838706dd)) (q (w 0x104c553824f0b46 0x1a243748c8507fe 0x50464381231112 0x326e2d9898d18f2) (w 0xefc1db857b0e01 0x9ac33a8331154e 0x2aac2c08c99053e 0x10dc30884f309e2)))))) (q (q (q (q (q (w 0x326c24584890a02 0x1a243748c8506e6 0x52c50589a11112 0x325c4c68c7902a2) (w 0x27fa380c9e91906 0x26861c0838b0cc2 0x17aa4f4c57b1931 0xffc14f848b086e)) (q (w 0x300c553857b0b4a 0x2aac44485811932 0x2a9c20985ae93ff 0x16be4448245049e) (w 0x1bcc3c2895b13fd 0x268409185af06de 0x32140a08c870e02 0x263434486e918f2))) (q (q (w 0x1a2642885088b5f 0xe9a380c42b0a11 0x268632e8af906b6 0x2fd22d7c5af14d5) (w 0x16c24ffcc7b0056 0x1412505c02b005a 0x277c2d74c798206 0x93c4978a8893bf)) (q (w 0x320e63c895e925f 0xdcc1ff892f190a 0x22244ef80af00ee 0x16bc0e28a6b154e) (w 0x1b72497c98b131a 0x257c6428a890662 0x24bc28584d30206 0x71403b83731932)))) (q (q (q (w 0x16bc53580af1316 0xa7c55389df131a 0x2a9c4f48aab1112 0x16042d846dd9556) (w 0x1b744efc413125f 0xd8c64946dd94d6 0x29ac057841306e6 0x278a4f4c5af131a)) (q (w 0x27a4642837b0702 0x1dc0ea8b150206 0x2a436e8227048a 0x22244c581c5015e) (w 0x16bc53580a3191a 0x15ec55549e9931a 0x326455382450b4a 0x257c081850b07fe))) (q (q (w 0x89c1b989e904e2 0x71405780a90dba 0x16bc535898b131a 0xbf430f8c969513) (w 0x2a243bb89fb05c2 0xa04081850b08fe 0x9c4136895f050e 0xdcc4448c8d13d2)) (q (w 0x89c12280a300ee 0x29ac05780a90dba 0x262c4c685af038a 0xedc122881686e7) (w 0x142e4fd869d05ba 0xdf41bc814f18ad 0x1b7612788e88b5f 0x16aa206c40d153d))))) (q (q (q (q (w 0x91416e48178b8e 0x262e2468afc9113 0x26362ba85410335 0x2b4a4f4c3311529) (w 0xb440084a6b848a 0x5fc08481a29513 0x5fe2bd86288213 0x1f3a54ac5d10c31)) (q (w 0x1f6a54fc0830122 0x2a7e54f883b00fe 0xb8a553c49b0c1d 0x2445244aab93ee) (w 0x27e612789f895a7 0x207236ec6dd113d 0x20aa57ec83b02f2 0x321e4248c8582f2))) (q (q (w 0x1b3a50cc6811431 0x343b44aa39546 0x742646c9010022 0x325e09e8c93815a) (w 0x34114822705d5 0x1545d14c998022 0x32625d1c2ed05d6 0x13c42704c998026)) (q (w 0x34008875c9937 0x327642180131086 0x327e1bf80ff0ee9 0x3286144828305d5) (w 0x3142651c2051759 0x12a44674ca58bf2 0x18c433a4ca78932 0x20bc28b87ee9953)))) (q (q (q (w 0x238c28b87fe9957 0x32be3338658995b 0x10645f287010ade 0x1c042ed4cb18a12) (w 0x32d6576861e9967 0x11da65bc26317e9 0x10f423c4477887a 0x2f260ca8bc89973)) (q (w 0x2b405080a70029 0x32f657c83a69977 0x14941ff8b990ea5 0x32fe0a98a0e9733) (w 0x283a660c26306fd 0x330e0a980950136 0x74a662c02d03a5 0x5446624cc78172))) (q (q (w 0x33262bd88a4998b 0x332e2828b3102ad 0x282e505826705dd 0x333604e80970eb9) (w 0x333e26084c707f9 0x3346014802f05dd 0x15a2669c3f70999 0x15c1544cd5892e)) (q (w 0x8dc6508cd785de 0x182a650c2890506 0x336e17d8cd98b6a 0x337618a83171939) (w 0x186a66fc03b02d5 0x10f44e14ce18b8e 0x294c31749c38aae 0x19c4144862099c7)))))))) (q (q (q (q (q (q (q (w 0x276c50f85d70cc2 0x175e2e985ff1086 0x254250fcaed0add 0x252c3144ce5891a) (w 0x20dc4228331146e 0x1604141839f0b56 0x212c31885d30cc2 0x2be42ae83730d0a)) (q (w 0x339e31e8af89297 0x20fc2eb8843143e 0x18fc32c45d79296 0x276c5a486749297) (w 0xcc463b84fc9693 0x212c51b83fd14a6 0x210c33a85f70f86 0x43421184dc98ef))) (q (q (w 0x15a42b3833108b6 0x267c08481a50346 0x1d3435a89bf0772 0x1c2438587110df6) (w 0x20441e2818307b6 0x31dc2968bc3107a 0xdcc41f868503f6 0xe6c3f888371692)) (q (w 0xe041ad835d0746 0x211442088391086 0x19742e8863f16a6 0x175c64e863f1296) (w 0x19d41ad865a8213 0x10f4294410d8c7e 0x175e26483fc88b7 0x13842cc800b0831)))) (q (q (q (w 0x1c2e14f85e68d6b 0x67a5a4c5cf0b55 0x2942434c7780ba 0x19844264ce98976) (w 0x2f0c1e5867499d7 0x1a141c38b8299db 0x257433c4cef83f6 0x10bc2ee495d8af6)) (q (w 0x33ce28b87f099e3 0x220264fc149193d 0x15d457a8571085e 0x2bd6081833a9103) (w 0x185c1764cf586b2 0x133a67bc42f0bb2 0x141267cc3f307ee 0xd641bc4cf599ea))) (q (q (w 0x33f60a6875c99f7 0x33fe280842b1671 0xcea680c05705d5 0x3ee1be837901f6) (w 0x340e14b807705d1 0xfdc29f85fd0ce9 0x341e27a8bc09a0b 0xbba636c0ab18d9)) (q (w 0x132c54f4d019a02 0xa1c1774d098972 0x52c6344d0b851a 0xfc422689249a1b) (w 0x2e6e0eb8b9a9a1f 0x3446280842b0cc1 0x26443e781fd107d 0x22a424b889a9323))))) (q (q (q (q (w 0x3456048889a9a27 0x345e09b813d10a9 0x326a30ac2c90c29 0x16445ac4d198202) (w 0x345e09f8d1696b3 0x1f125adc55916b5 0x12d454a47c58026 0x328e09e8ca29a37)) (q (w 0x3302652c23f1949 0x155c5864cc182aa 0x2dae2ad8b6a961b 0x2a124c2c5591309) (w 0x1a0466a4a85844a 0x336e33d8cda99ab 0x1372549c6851525 0xfec4b444dd87ca))) (q (q (w 0x2fde0058bf692d3 0x3192605c3e31815 0x246364c658012 0x27a60f689e898db) (w 0x33b2440c5911101 0x19ec4b14ced847e 0x2c062ad8b0092c7 0x32025c5c67d1715)) (q (w 0x16244394c81843e 0x2c2e33f8b0a90e7 0x2eda66ac55319a9 0x8fc6284bb78aa2) (w 0x2dc63418b7098a3 0x2e2a40ac5571029 0x2cc62f4b8b83f6 0x31fe3418c7e98bf)))) (q (q (q (w 0x2d725c3c683170d 0x60c0714b5d8cf6 0x34761e2873681c7 0x24a68fc2c30bf9) (w 0x32d2690c0070d46 0xbc0e84d238626 0x349e15e89589a4b 0x2562694c57b0b41)) (q (w 0x17c3b84d2b8bde 0x1dc624382ef05e2 0x34b601985a71885 0x34be3e684991039) (w 0x17c698c2c30551 0xbac6808d309a67 0x34d60a48afa9a63 0x34de03b824505dd))) (q (q (w 0x34e619d800b04d9 0x34ee2c885930c35 0x291269ec4190a11 0xdf269fc26504b6) (w 0x6543ba4d418052 0x351602d8ba29a87 0x351e2d58bdd0bb9 0x4a6a4c14d0451)) (q (w 0x2f8c3ba4d359a6a 0x65c0e74d4b8292 0x15ba6a7c0a71a9b 0xfcc1fb84f1099e) (w 0x354e05284889aa3 0x9526aac13f0399 0x2f642e14d578daa 0x35662e3865a97b3)))))) (q (q (q (q (q (w 0x356e0a989ff0dd1 0x89a6aec0af0819 0x31a26afc5af04c6 0x23126b0c149029e) (w 0x266a6b1c7df0936 0x2ac3ae499b8142 0x315c1bc4d658162 0x35a608a81b29acf)) (q (w 0x35ae32d835906f5 0x24626b6c1470fe1 0x31a26b7c90b0b6a 0x4c3d34d718026) (w 0x35ce482800d0022 0x284c5f1c14917c5 0x35860598d5f1ac2 0x17aa6bac15318b1))) (q (q (w 0x29c3744d77887a 0x35ee27985049af3 0xbbc6808029016d 0x35fe21980409afb) (w 0x187a6c0c0a501ad 0x51c1bd4cb39966 0x36162698cfe9b07 0xb42288c5110ec1)) (q (w 0x4c1164d8780e6 0x36262c7800d0022 0x23426c5c013044d 0xd826c6c7eb0936) (w 0x2d2a6c7c4f509e6 0x16d43284d918af6 0x36560a6837a9b27 0x33f26cbc7190e41)))) (q (q (q (w 0xac6a04cfd9982 0x366617e87ce9a83 0xde26cdc6c71aad 0x5fc4234d9d84ca) (w 0x3686198836c9b3f 0x1fd2637c15118dd 0x3440280110026 0x343d74da3900a)) (q (w 0x369647c80130022 0x369e009800d0451 0x4c008800d10b9 0x5e440f4da99192) (w 0x36b60de89851b57 0x23526d7c57b11b5 0x36aa6d8c8c5087a 0x276c2b84dab831a))) (q (q (w 0x1c2c54d836a9b67 0x2a6e198857b049e 0x171422a84e7174d 0x18bc314842104fa) (w 0xb742d085a50bd6 0x27842bd829f1536 0x29c4379878512b6 0x93c198836b0dde)) (q (w 0x2a6e2e38bf28ddf 0x2e9e119826f1a01 0x2342155c2ab1b0d 0xa7c4534d878106) (w 0x36de33e87729b6b 0x203433e85171299 0x21826dcc37311de 0x36ee3c888650a66))))) (q (q (q (q (w 0x44009800d10c9 0x1e440f980149b7b 0x36fe0088013001a 0x6cc0d6804f00e9) (w 0x370633e895080eb 0x2401582a905d9 0x60c0c688109b87 0x155c2ac883a9b8b)) (q (w 0x229c65c889a9b8f 0x77c0f187de9973 0xb7c4bd89849b93 0x373600880149b97) (w 0x36f26e7c15303a1 0x343b24dbd91ce 0x374647a80110026 0x93c16e86df191d))) (q (q (w 0x227c47588e9053e 0x4c64646df91de 0xb7c4e68478991b 0x17b421b85e8939b) (w 0x372e03f8dca9ba7 0x2432645cc8b0d9d 0x18ba6eac8ad049e 0x156c5bb40ed81da)) (q (w 0xb740238ae096ef 0x5e45cd4dd785c2 0x376648d860a9737 0xf6a6edc2fb07b9) (w 0x28b26eec38703c2 0x2444624ddf8c7e 0x197444086609bc3 0xfa6f1c2071103)))) (q (q (q (w 0x3cc0b58431018e 0x31e09b81d1039a 0x3ce2ca85910cb1 0x2a2602b804d1511) (w 0x3796341867f122d 0x36406a828b0635 0xc6e1c48b828517 0x15d25c1c0a11861)) (q (w 0x8f456a4de7840e 0x37a629681ae95ab 0x37ae0c6807f0379 0x2a4a6e5c29f1b95) (w 0x1c643d64ded872a 0x2c7e2898b1e9bdf 0x9622dfc5bf0e41 0x37c616e82df0032))) (q (q (w 0x351a6f9c01d04ad 0x2822685c5ab1a16 0x1b4c6f84df5832a 0x2840e74df18d1e) (w 0x1a3c36982569bef 0x17ce22e85f29bf3 0x37ee1d686030bcd 0xbb26fec7850bcd)) (q (w 0x65c5774dff8156 0x380e0c486869c03 0x187212ec25d1691 0x222c3674b498996) (w 0x15540f48b969117 0x2e5e26d862e8aab 0x333a702c4bb0ae9 0x15062ba85710a82))))))) (q (q (q (q (q (q (w 0x1cf2703c4b91bcd 0x1dc5af473d826e 0x382612282e896bf 0x365a705c1310d0d) (w 0xac6214e0d893a 0x38460cd856e9c1f 0x18ea709c533133d 0x1b4c3474e1589ce)) (q (w 0x2fa63188be89c2f 0x2a1a70cc5d11969 0x364a70dc7090df6 0x25e45b54d938cf6) (w 0x387e29987729c3b 0x1712710c6fd150d 0x10862d085a50842 0x171617181b906e1))) (q (q (w 0x1a3c701c1851c05 0x382e0978e0a9c47 0x15d2551c29f1545 0x17dc1fe4e258996) (w 0x38a631e8b609c4f 0x38563148e150c5d 0x1a5437587ad0afa 0x18d43144e2b8d1e)) (q (w 0x38b63b5822f0afa 0x38be04580850d21 0x38c610484cb0ae5 0x187a5c0c4cb1701) (w 0x25ec16f4e338972 0x187c2fd8bfa9c6b 0x130c2eb4bfb8c3a 0xeda71bcbfb0baf)))) (q (q (q (w 0x3ac5234e39853e 0x315a075c3bb076e 0x31641bc8d0119a2 0x33945854a4784ca) (w 0x2d461488b5099cb 0x18e2552c4c91549 0x13ae328865509d6 0x17d231ccbc70be9)) (q (w 0x132430f4bc788aa 0x1e3c2fa4e3b8b92 0x1eb470a4e3d88aa 0xde2720c3351c7f) (w 0x2612721c35506b6 0x38bc60b4e458122 0x2a6621e8a989c8f 0x16aa724c25b01f5))) (q (q (w 0x15c2444c29f1112 0xe2440c4e4b8422 0x393e17c8a8e9c9b 0x305a728c30d1229) (w 0x174c4544e538d22 0xbbc0824e559776 0xbcc03b824505b2 0x396618183de9caf)) (q (w 0xe0c3474e5b870a 0xb341628ce09cbb 0x10ce219803e859b 0x329c3ed84970fd1) (w 0x397e24c88c2994f 0x12f42e983170c3d 0x345668a88369cc3 0xae653d82b90ff1))))) (q (q (q (q (w 0x398e187825b05dd 0x369a732c2fb0e6d 0xe8c32e4da78022 0x1a2c3564e678c7e) (w 0x24046464e69826a 0xbe40418a76991b 0x1fb41c487d694ef 0xf741ed82f91cd7)) (q (w 0x2cfe17d8b3e9cdb 0x1332737c22706f1 0x21ec5284e7188ce 0x39d634387889ce7) (w 0x14e629d85390e41 0x1e6229dc3810cc1 0x60c40e4e77831a 0x98407d4e799186))) (q (q (w 0x16342c4864e9cf7 0xe4c1e1822e8c9f 0x1cdc73ec71f071e 0xdf273fc4a514a2) (w 0xb841ef82450702 0x3a0e2e386609d03 0x14a2742c1870e2d 0x1f043b98a1d08a2)) (q (w 0x1ac0d744518a62 0x340098dcc9d0f 0x24005819e9b9b 0x3a2e03681aa9d13) (w 0x3a1a746c63d0cb9 0x310463b4e878796 0x45c0d54e8f88de 0x3a4e08a81689d23)))) (q (q (q (w 0x39ba74ac2f91b95 0x14c44ac4e6f8456 0x3a6653f89129d2f 0x3a6e1d285d30cc1) (w 0xbec47d88bd1ca5 0x3a7600484189ca7 0x1f32356c6ad0269 0x4540b64e9f878a)) (q (w 0xf841f18b769d43 0x19fc17d831a9d47 0x3a9e03180d49d4b 0x6ba732c6831cc9) (w 0xcc45564e8f9d1e 0x7d40fe87cc9d53 0x3ab609c875c9d57 0x16b629485ad0a4d))) (q (q (w 0x1a42757c4f902d5 0x39344174eb1808e 0x226c1c488d29c9b 0x2eec1c48d729d67) (w 0x2ad40e4877a9d6b 0x7260cb81c89d6f 0x4400680130ef5 0x1a140fa8d1c9d73)) (q (w 0x217c45889589d77 0x22f44ac4ebd91ae 0x1c8275fc87511f6 0x6443484ec18a5e) (w 0xa7c5ab4ec3831e 0x3b162fb8b6496af 0x34a2763c2bf1b4d 0x5ec5804ec9849e)))))) (q (q (q (q (q (w 0x37ac3f34b01887a 0xa7c4894deb908e 0x36666cc88489d97 0x360a766c29f121d) (w 0x36b2142c147050a 0x37ac46e497992f2 0x3b3e0fd880a9bd7 0x3b460f481fb0fe1)) (q (w 0x4c008800d10c1 0x3ae647e8eb89da7 0x3b563fe851711a5 0x3b4a76bc49712a1) (w 0xe6c21c4ed391b2 0x37363f18dcc9db3 0x24da76dc0911891 0x159c2b48ed5092e))) (q (q (w 0x1fc24a7c94f0aba 0x1f2a0fcc1e703f2 0x78e0fc87cf03c6 0x7e646180830fb9) (w 0x3b560de874f08b5 0x2bf65698afd0f31 0x16c256bc4ef15ad 0x1f7276ec37509fe)) (q (w 0x6fc0dd807f031a 0x234424c87ea9dbf 0x3b8e4c288de9dc3 0x104c648877912cd) (w 0x9a450749678b2e 0xcc63d4ee597ea 0x39ea773c87717ea 0x13cc2cc4e7b8472)))) (q (q (q (w 0x362a774c41315fe 0x298a6c5c011001a 0x6344614a638d3e 0x6fc0dd80911dd7) (w 0x230c299881c9ddb 0x3bc62da8a629ddf 0x2b5a6bdcd7b0c85 0x258c3d8849d0946)) (q (w 0x16d434f8dc1129a 0x2bee09c8afa95af 0x2a9a779cb170465 0x9b24b6c2fd12da) (w 0x16d45e8426d8066 0x2d0469c80fa97a3 0x34e66408c8a9683 0x3bd65888939103d))) (q (q (w 0xb7a550c29f1541 0x13d40b749a99352 0x280e0cb8a029def 0x9a673782690b5d) (w 0x373a2d7c14f1759 0x35045074dcf9986 0x2e45a28a0e9a83 0x10c40204b4580aa)) (q (w 0x331a069c0d301b2 0x2fdc7728c2b0202 0x742772c1530a0a 0x2d160a981cd168a) (w 0x1faa77ccd431b9d 0xa4c6bf4d879b0e 0x35960598d649aff 0x11da637c14118dd))))) (q (q (q (q (w 0x1a0c3ca44778aae 0x15462a88e128f2b 0x380239ec1ff0e79 0xe6c6b54e018402) (w 0x25d634189749ad7 0x33f22a9c553163d 0x19ec66c4b1f82a6 0x291669d8a4499b3)) (q (w 0x31a5ecc58917b1 0xfcc70c40c78016 0x17ce2c585f299fb 0x2c02709c20b0a81) (w 0x162c31c4b0183b2 0x28fe69d8a3e8c73 0xc922aac6850aa9 0x8fc5fd43258446))) (q (q (w 0x386611f8e3697f7 0x2e9a569c55b15a5 0x156c70e4ba7846e 0x154e33e85529c3b) (w 0x2cfa22dc55708b5 0x19fc7274b3f8d06 0xc6e33f831a9c6f 0x16b270cc3151c31)) (q (w 0x126423c45ad8aae 0x334e1f98cd29c9f 0x237a77dc02d0a11 0xb0c6d34efd99b2) (w 0x3c062fc861c9dff 0x14125f8cbf1131d 0x20a257ac37b15ea 0x352c6a04f038306)))) (q (q (q (w 0x54c0e681d100aa 0x3c162968b249a83 0x2192783cd4b04d1 0x77c3e64f099c02) (w 0x3c2e0ec8c4883bf 0x1fac470882d00fe 0x2c4c3f84f0d9096 0x3c3e0eb8b109627)) (q (w 0x77e58981d703bd 0x3c46413818311b5 0x1d82789c2651a8d 0x2e7a78ac5a10042) (w 0x16dc4ac4b9f87fe 0x32ac4104f178b72 0xbb414b83ba9e33 0x392611c8e489e37))) (q (q (w 0x333a78ec1790771 0x15c55e4a6d94da 0x236c77e88e29e3f 0x21344b188449dfb) (w 0xc8c5ab4f219092 0x1a6034846e9e47 0x2c4c40881eb0f9d 0x335c17541df83be)) (q (w 0xffc1228a329627 0x18bc53585a499af 0x141428484d307fe 0x37146d5883c94d7) (w 0x3c9e0918a6a9e4b 0x852794c25b1a01 0x3cae06d80d700c6 0x1fd265dc1fd1975)))))))))) (q (q (q (q (q (w 0x8043ba4f2d83f6 0x352c4f98c9e9e5f 0x4fc65d81d093e7 0x51c5074c9f83aa) (w 0x2c6e0508b1a9e63 0x2fd2799cd43193d 0x1d9279ac37f0206 0x1f9442289f31c02)) (q (w 0x38043bd4f37904e 0x7a45e88f369e73 0x7542b181f503fa 0x28410d4f3785f6) (w 0x128c0458e849e77 0x29243cc86330a62 0x20344b1894d1b82 0x1ffc3fd87f31006))) (q (q (w 0x3ab609f8eac9d0b 0x1fc236dc6db07b9 0x2e1e5c383951d0a 0x3a164228e7711b5) (w 0x145c6568e770fe1 0x4140a98e85170e 0x230a5c3c1230086 0x51c5c34f3d9cee)) (q (w 0x3cfe34f8994970f 0x159c34984a31d81 0x3b0628b81250ad6 0xe4c1c7858b1a4d) (w 0x336c24e89211246 0x1e4c4ca87b512ea 0x1a7c3e18e650e12 0x3a1a693c5b505f6)))) (q (q (q (w 0x354145803b1786 0x3c5c38c7a8517 0x2f0c74883fc970f 0x26414584b70962) (w 0x2bbc3e5428b80c6 0x2f4442244b19aaa 0x210c145883b092e 0x12c476889911022)) (q (w 0x7d40fe81e903f6 0x15745c381d505f6 0x3b0473444b1820a 0x1b0c4c2808b010a) (w 0x1a7c3e384510ebe 0x258a734c18d1cee 0x162c2868ad70c66 0x128c66d89211a4e))) (q (q (w 0x1f0c5e887930f6a 0x349e2da82fb0d3e 0x5a6088820b02d1 0x3cfa748cd270209) (w 0x3b0617d8f2f12a6 0xd8c7608e691089 0x37c47988b910da 0x24d47324e6991b6)) (q (w 0x12c474887651cd2 0x2fbc42e4e69820a 0x1e463ae8791002a 0x3a1c0d683c90025) (w 0x44401c803b1786 0x210c408813902d2 0x1e443ba8ed11322 0x2f4453184970702))))) (q (q (q (q (w 0x158c2da81d50aba 0x3ab40e6479197a2 0x21125f7c7f50eba 0x7ec5f787750f22) (w 0x7540fa81fd03d2 0x41425882fb1cd2 0x3fc07c895e8963 0x4142588d270eca)) (q (w 0x51c3fa4791970e 0x4fc3f74b8781f2 0x51c7684d27832e 0x7ec0fa8c7b1a4e) (w 0x39a6258800f0f22 0x1fd2748cf370209 0xee2756c0f91d5a 0x27ec34e82e114f2))) (q (q (w 0x3bc4367838107a2 0x209a53cc07705f6 0x74453c8765032a 0x3ab40fa81d502ea) (w 0x302a53cc1e903f6 0x20f4294852709ce 0x1d54445829d053e 0x158424b849d0946)) (q (w 0x3bc45e887c707a2 0x29e442288411e42 0xbec0ba8e911cd2 0x12c43c881e9020a) (w 0x1fa455b8e7e8963 0x115c4bb852f1c02 0x22f443a8dc1129a 0x237c34f870911f6)))) (q (w 0x7fc75d882a8ac3 0x24dc3a4813f1d6e 0x3c08285610aba 0xf0c7298d388f23) (w 0x2d5c1dd834301ce 0x22f443a890f1d9a 0x634367869d11f6 0x14f3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(18,109962371203209),(26,7637699726526800527495),(30,954875282531164297),(52,71334740861516989502693515),(58,544755279439118145865691332752),(62,100949106390483070995275783),(99,7711495715519592603795),(105,435805674616520401644369838214),(113,58654781710055101314142536607662866461),(117,6368958896100940936211556945182760),(118,13651108582381641228307),(119,111838108835827811588194388),(121,2040037),(125,101167352152230),(130,11677712430),(132,1121528809910419486),(134,1121526065158389941),(135,212523165492200682788326650029407069528578917757329434),(137,1121530459916132503),(140,7859137233648148988040),(174,6715331001493094449206),(180,55616380669045303061651592),(185,64079857652130375701569672),(191,13651113095330943262770),(204,10604478619),(205,1026944424327389391),(228,5866771764703841624203),(239,711654513233231905),(241,711652313672720417),(252,927820694115704847),(270,80273610948643),(275,91819019944070),(276,94018043199622),(277,98416089710726),(278,124804368777350),(279,14905419600110310195234),(280,92918531571846),(281,95117554827398),(282,99515601338502),(289,194621209362531),(298,10846928735012546469894),(299,10847144907794660253702),(300,10847144912192706764806),(302,1121523315976298665),(308,8523224525001234464906),(309,8523413684433464967302),(310,1035937327380496551),(311,1035927981128999046),(312,1035927981531652230),(322,7822248250200070234248),(325,39881464775496879208936795360258564235),(330,70124486732194071539032209),(337,10994736874783114616842),(339,11678351531),(340,11544125578),(341,4787153802823830214726680507973770),(348,136351656902713),(357,544755278406032920444406988938),(358,1121528813870096557),(388,2271877479334687806636249575604240),(397,544987235649716256),(398,131953275027600),(399,833265998702715032),(402,247607957162471252242194317318),(407,136353267253343),(409,136904768299161),(411,282280554095039643588122443794),(413,12081062034),(414,12215279762),(424,126034796609696959604080660),(441,1835103),(459,614054529363309102598229131288),(503,14794739153262386675778),(514,1468216364308684806),(515,1468229558448218118),(517,1121523315976560841),(518,1085481323139809415),(528,891425031574052344718489354278),(537,1049431081818857606),(540,16711614645),(543,2028466290842674116885172300431366),(546,12175328513094859710474),(547,12175328519691929477130),(552,38689205319406831163146266),(557,12765628834750780792858),(561,1026942225236975816),(571,12322906976431257542726),(600,337599989490851850719334828648006951903326),(621,1522266157712302098),(622,34458075586179676921987090),(629,931043344366741608341088698420),(630,819742553489719320),(645,130873009199294453656182826),(648,2454419176951186718166753921409030),(655,136904701190297),(668,123314123386407213708361757),(669,16712007737),(672,1026944420837302417),(678,1008927826257715356),(679,827018908498896205596313862214),(680,1558298803491717149),(681,12987052816778052313120),(682,53330340937759),(688,326697493470089034259591383494752941236256),(690,100067437764751),(700,1666456664415027250),(702,194620672491619),(703,194621209395299),(704,227),(705,136355079839911),(716,1736902),(726,57491443542417847953778846112267059206),(727,824246703410520199),(735,1010195646232350740450671951938),(736,13282160193960348811304),(737,13282196222757367775272),(738,6288294709540321106910483858055195),(747,1085492868750647441),(748,1080992019110232232),(749,1117020816129196200),(750,1117024664621220008),(761,32947139713123221101887532),(762,1639371844329504812),(766,131957301805228),(768,1067478470241165512),(778,15906513073),(785,136904701657289),(796,33853944681719847509622818),(797,1675405039931916340),(801,136355885252788),(807,1693423836756484184),(809,4722911482202540408888),(828,28455207006),(835,14351864145614343323654),(836,132506990485654),(837,14499438098204019736582),(838,297135835857880420980431011864),(839,14315123789751604543522),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,4722789852024635015190),(844,316949224232501754411876810784),(845,6146080188958679938119440619716622),(846,3547451),(847,27717009502),(848,3186959),(850,3514641),(851,3547409),(852,1026944424931369167),(853,3186967),(854,14462490561363849658374),(856,3186971),(858,1035944476689416392),(859,3514653),(860,3547421),(861,3383583),(865,3514655),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,14499591248083033849922),(871,28992077918),(872,94018647244934),(873,3186983),(875,2150183021712667094620374800023562),(877,38687840053155602192711712),(878,8486511180284925698087),(879,69521499588894111922782255),(880,62871780463815627174445190),(881,2941263),(882,316946806048744545341571121166),(883,13960339591),(884,100615985512590),(885,3187043),(886,3383607),(887,19940752691209069401735408180477222959),(888,316941969755170293510409076768),(891,3547447),(892,13023977838920633810992),(893,3383611),(894,3416379),(896,15638012054),(898,932333094467453063),(899,80273610948675),(901,1630362445917470767),(903,34760122447526411437842458),(905,3547457),(906,3187015),(907,2028448957264014187361744988487686),(908,15089945614031377539106),(909,14647165200672710262850),(910,3252597),(911,14942313105852063088706),(912,15052993570294320398402),(913,3318091),(915,16616688715104353167133541411229655046),(916,3187019),(917,3318099),(918,262466865186225991416331493382),(919,3023183),(921,1040432130981970062),(922,3481935),(923,576512433376854048),(926,716158662683549838),(928,3187027),(929,80273610948709),(932,87971601793177),(934,3383643),(935,2842911),(936,3039579),(938,3514715),(940,247616118703174372530829410332),(942,711649014735487006),(944,30226244894692669781499910),(945,720660062952120456),(946,1035908187906162790),(948,80273610948722),(951,316946806196426614562297086022),(952,936862533691949198),(953,4722803383716721328160),(954,824246703410593939),(956,1892553),(957,1080944184179867760),(960,3416427),(962,3481963),(968,185597556467043741100063382704562218035963820835061792),(970,1657386792259280913),(971,103915594293390),(972,4722789838828884672534),(974,3383667),(975,96218677321870),(976,35063092006408789468790858),(977,1400682712608161842),(979,1116972981198831736),(983,80273610948714),(985,3449209),(986,3449191),(987,123709018448075),(988,114363101438023),(989,824256598411174023),(990,1736775),(991,716158662750707862),(992,27918336094),(993,28186771550),(994,1026919683100868776),(995,28723642462),(996,1441222253261094941),(1001,23287824478),(1002,13761568335255637671942),(1018,684627416971264024),(1034,4722848418613416312911),(1035,1121528813870399654),(1049,125359426765000),(1063,125359426871503),(1064,132506990485703),(1066,819735405792378934),(1068,1085489020191482032),(1070,927821796849270862),(1072,80273610948698),(1074,1008886590141939808),(1076,544757697290793403921059741836),(1077,7822338331537795268742),(1079,1441249196128043040),(1081,2454431560583041301546289728946210),(1083,1035943925054292115),(1085,21542994014),(1087,38689795678261536197312544),(1088,136904298660000),(1092,91282459710610469839831087),(1093,576512433376804890),(1095,2596428235151942711924782415609888),(1096,1400676665629884486),(1097,824246703410585742),(1165,1639370194860736556),(1166,95667176218673),(1167,12322934001327489499206),(1168,196819561537603),(1169,196819561537571),(1170,113813011112078),(1171,1116971880479072305),(1172,136905104359645),(1173,3383655),(1174,2629919),(1175,15503769766),(1176,9150621011627119288416),(1177,9150621011629736509529),(1178,126454307012669),(1179,9150666047626010296409),(1180,1288079523354763286),(1181,10552654589738923859990),(1182,316941061880069820791631560718),(1183,3088705),(1184,11806425166162566578193),(1185,3383599),(1186,1585320401054597151),(1187,1085494518957547718),(1188,126450682552347),(1189,16712007861),(1190,4722803383716721393696),(1191,5030631855189759344536765025976352),(1192,4722803383716452892704),(1193,8855473062466563088465),(1194,8855148803293056737310),(1195,788217906391629963),(1196,2028448957264014187371642338213922),(1197,3481959),(1198,38689869460746878073749542),(1199,8486326530506415587462),(1200,8486150848330982481935),(1201,4464634545523806421080),(1202,100615380738099),(1203,1117024664487215311),(1204,136905305669845),(1205,1666395090623021111),(1206,38689795660254835544285201),(1207,1026937277300465809),(1208,11142297321521979711530),(1209,269902968788123804504984715298),(1210,1441214006924009504),(1211,1080949679992873053),(1212,5755960663428877770766),(1213,2482463),(1214,131951865233469),(1215,11806618839090767265824),(1216,108205613165563492789141574),(1217,13288808583),(1218,1288079523354763278),(1219,1288082825849069582),(1220,4722911482202540408857),(1221,132502963167313),(1222,8412728729037641613469),(1223,1360145914559586318),(1224,123155906691105),(1225,911162559004888571988586995760),(1226,1020099166546597750554042433568),(1227,113812808974426),(1228,1013423728900579470),(1229,1013406134097330321),(1230,1396182408629731366),(1231,12765570287955625000989),(1232,1121530460318908568),(1233,14027399318),(1234,8892357580805170086086),(1235,72846267160992591470190726),(1236,232747236229669978938445873166),(1237,2629947),(1238,1085497268139466959),(1239,1044962122311065775),(1240,132506252337312),(1241,136905574195401),(1242,87971601784974),(1243,7626800096939074717809861051875424),(1244,932341340871843994),(1245,123705729695897),(1246,55011991514685236757053486),(1247,3514721),(1248,2892097),(1249,4722848418062922276878),(1250,132506252288160),(1251,123155906568222),(1252,123155503915032),(1253,3514703),(1254,232756908816962640674497576974),(1255,3449143),(1256,2892123),(1257,15033442394),(1258,125359426756768),(1259,127007553347786),(1260,1035944476689227950),(1261,125359426871496),(1262,716150961873731630),(1263,15503843494),(1264,3481903),(1265,28714054462873773724016654),(1266,67705712620638843091812430),(1267,8264857495984155508782),(1268,4243179009156313194518),(1269,932353985255563403),(1270,1441222252724199441),(1271,1292563332980850710),(1272,2547999),(1273,69519986919886462005698694),(1274,13208413748962376736809),(1275,20335034462),(1276,38689426680315922522431502),(1277,3547439),(1278,1040432131183337622),(1279,8486326528305781686415),(1280,1117015865104793657),(1281,932333094467510411),(1282,932341891634380959),(1283,14315123807345938333762),(1284,720663361889706131),(1285,1040455770549117063),(1286,29319919527920163138961440),(1287,824241204979908742),(1288,788217356300238987),(1289,932341340804694166),(1290,38687840053155601924227086),(1291,3383631),(1292,13577312604388730871887),(1293,8302030243598126940214),(1294,3416411),(1295,1085492869623152852),(1296,136350046101534),(1297,136905372737720),(1298,10469916733),(1299,2744607),(1300,24181431293125797785845777),(1301,136355549806721),(1302,16644833409),(1303,828746454009012360),(1304,136350046027871),(1305,13208413754460270542886),(1306,711631969956159518),(1307,86868331618334),(1308,1008869545362612320),(1309,16443138194),(1310,1008892084880662555),(1311,72846340956976084891861126),(1312,923333041904107668),(1313,14295416979),(1314,9150670557827942449320),(1315,1040432681274704047),(1316,4722789838828884639758),(1317,16711983288),(1318,3481969),(1319,1080987070167130256),(1320,11806492698715896414225),(1321,3449203),(1322,87421711761561),(1323,136351858475181),(1324,833263249520951440),(1325,75264487496387251636666507),(1326,1035927975893524519),(1327,113813010628743),(1328,720663362091008147),(1329,4722911475605470642232),(1330,827042477460491789297842208840),(1331,1855553419247812640),(1332,4722636729636968726554),(1333,111838847007351177598525538),(1334,8412728722437417648273),(1335,2028404384168011861222355525255174),(1336,3416435),(1337,1360145914492403726),(1338,136346555850807),(1339,38688541083473598684069905),(1340,326692342163918403249000239917610536353798),(1341,136349642858551),(1342,176475643133978),(1343,1116988373153439787),(1344,4722789871818260496410),(1345,14094090311),(1346,29922832695026112912244742),(1347,1414193508939915290),(1348,584376614251204040031361687691),(1349,116009685147786),(1350,72846488503903778604712080),(1351,11806492734450561318944),(1352,111830102944390724457275474),(1353,1441205211099496473),(1354,1121528814205796553),(1355,31133455732197912253710374),(1356,13355929156955451023407),(1357,75264524642109965081100456),(1358,72846045714492562034884760),(1359,927828394320977935),(1360,13355960682153647882287),(1361,4722848419710847303727),(1362,1085497268072161425),(1363,111225898279992691517685777),(1364,13651113095330943262802),(1365,4722789847075960176654),(1366,576512433376870426),(1367,132506252443855),(1368,14295441555),(1369,911176765543606636347134902352),(1370,131953073455153),(1371,131951059410991),(1372,101167351906355),(1373,13893181590),(1374,127007486197902),(1375,69519986919883712622649478),(1376,936862535503962271),(1377,788223404419432497),(1378,11208409223),(1379,1368199),(1380,1080963428250878096),(1381,74962293209726508034818248),(1382,103915929870492),(1383,1013430876397363357),(1384,116008946983050),(1385,4722722293080878473238),(1386,136351858401432),(1387,174244678749431240544524034151255879729184),(1388,16712007797),(1389,16711614569),(1390,16710967353),(1391,9187577558973267345608),(1392,16616688737389691836617105506075492358),(1393,74962293182703809416765640),(1394,1914089222441615402),(1395,932356186829086879),(1396,15369617503),(1397,927821796849270879),(1398,1085492869623087313),(1399,720663361889640587),(1400,113261912252470),(1401,113259898986520),(1402,101167352152214),(1403,106389641527148872540094481),(1404,16712106153),(1405,828762948898070675),(1406,4178567614557488042317614990745622),(1407,15503868111),(1408,34156102417216046910119953),(1409,1622099),(1410,61484137894018148777336252482378678346),(1411,9003002016999626956948),(1412,1121528813870252208),(1413,931027632500442595834974175257),(1414,104576031414278396255133725),(1415,69823878608786598065922194),(1416,10551960966121103007766),(1417,96768768704678),(1418,127007687565462),(1419,114363102093451),(1420,900821639964467334),(1421,788217356233130129),(1422,13892763783),(1423,6752310067928769839134),(1424,114363101986891),(1425,132506990485680),(1426,15101296721),(1427,932332544376094859),(1428,1121530463809020113),(1429,87421510402081),(1430,1612416766616289350),(1431,576512432705716250),(1432,1720455),(1433,114363102478471),(1434,1013397337668788374),(1435,1950088878576943126),(1436,126457931743432),(1437,1121528813870244045),(1438,136904768413865),(1439,13577312604388260962351),(1440,8486331036855224877224),(1441,1896072624640639046),(1442,69822218374790119299350662),(1443,15906644173),(1444,1085497267669303441),(1445,13208413754460270772294),(1446,950360688727310483),(1447,136904701657257),(1448,1040455771153162409),(1449,136905574195431),(1450,74960116147105199498666038),(1451,11585037213480861949983),(1452,1080992019110232231),(1453,1558296054712582175),(1454,500915750973232424705161973518060919259202),(1455,96768767647759),(1456,1085492868750647503),(1457,9003002017000365203609),(1458,1121528814205984976),(1459,38689094571355955815170065),(1460,1228883),(1461,10551893412126692425745),(1462,11806425166162566520849),(1463,100951172696073788021407823),(1464,11806425144171730042905),(1465,38689795660247137419395104),(1466,8265082711149895884847),(1467,23879015370781403396653070),(1468,13208386729564038815814),(1469,127007553347788),(1470,114363102494918),(1471,113261375381550),(1472,1085491220019650705),(1473,1085463728873529489),(1474,2312442300053332916468614301057042),(1475,6752206471942328336408),(1476,810743601982406702),(1477,4464548966684787441689),(1478,13289054367),(1479,1878060425422848074),(1480,680007),(1481,9187523510829667762350),(1482,8892393620597372199057),(1483,916177787546131378790954582034),(1484,492728548786953075409384194062),(1485,10551960978765486727193),(1486,720663361889706126),(1487,581655),(1488,53199119357155448965939336),(1489,792729753094414482),(1490,1666466560019808338),(1491,69519950035413761118060678),(1492,2271889873848535090615370251567138),(1493,1695945),(1494,720663361621205127),(1495,495231632500649524884388577414),(1496,901329760518984575619112189995),(1497,123705729687694),(1498,1445681871819456526),(1499,436899197539975197),(1500,932356736584630410),(1501,819754099772031030),(1502,15089733908563597942790),(1503,1085495067505270953),(1504,14094164121),(1505,125359158263965),(1506,15638102217),(1507,1639371844329496620),(1508,87971601817747),(1509,114363102494921),(1510,122105197364106410166902818),(1511,13289054361),(1512,38690090848697360352673840),(1513,12322848430735546228806),(1514,1228871),(1515,1630361895557636173),(1516,297137347494716228791800496162),(1517,14315123789751940145186),(1518,127008761258150),(1519,15503376519),(1520,1855553418979311648),(1521,828762947421692051),(1522,1712329),(1523,679959),(1524,1666466566462398514),(1525,15503450247),(1526,1666395641519685651),(1527,453134417093488541903500853272),(1528,91279803055165100075122735),(1529,8560329705972183711912),(1530,100616455241874),(1531,127005875232903),(1532,15503794326),(1533,9187564032779745624237),(1534,1026944424931295389),(1535,15503646855),(1536,136904701304985),(1537,127558852821199),(1538,136904768413877),(1539,4722888963654916227154),(1540,10671562835),(1541,262473514573395310948597170186),(1542,16712007893),(1543,136904701305001),(1544,1013427025824710702),(1545,15101173963),(1546,1441222253059768345),(1547,14905419600110645796898),(1548,932341891634348177),(1549,1103507267192979656),(1550,9187564044322335940742),(1551,112443752355270242096283730),(1552,1121531012692148424),(1553,56825896802486888877424785),(1554,936862535503929483),(1555,1121528813870399695),(1556,1630361895557480459),(1557,15503843475),(1558,8707903655265405886652),(1559,792729752825897095),(1560,1085463728873414798),(1561,1085463729074946190),(1562,932356186829086859),(1563,8486322025257252274310),(1564,96218408665226),(1565,1044962122311000233),(1566,1013397337870123150),(1567,936862535235526815),(1568,8117414157133615882380),(1569,1049465169229701254),(1570,1040428282691272873),(1571,1085497266528559277),(1572,10551947455322220896270),(1573,1896072624640639014),(1574,136904768422005),(1575,13288923274),(1576,9150670557827942441133),(1577,4722636725238385344538),(1578,38687655585709916623675414),(1579,98416425255046),(1580,1040432681274695830),(1581,8486322025256245641350),(1582,1121496924475826326),(1583,932353986262196362),(1584,10403102867),(1585,96218408771726),(1586,62568737280116233275170955),(1587,83569394008097),(1588,788210208669253766),(1589,13892837511),(1590,936862534161784971),(1591,87421308977176),(1592,127008761307302),(1593,1040456872476901575),(1594,8523413689381267292294),(1595,111611034689682),(1596,12013715603),(1597,8486326528305781686406),(1598,1360149213027319846),(1599,34154183757651457591156758),(1600,2089335797133173826439968242941962),(1601,8486326528305781694598),(1602,1080949679992332315),(1603,1080950782457413659),(1604,1878064824006098994),(1605,4722789847626051567654),(1606,98967590600818),(1607,1396179110161997862),(1608,15369625702),(1609,788217906391597191),(1610,15503843478),(1611,788217906391621767),(1612,8412526042313250930856),(1613,14832787602),(1614,810742502202261534),(1615,55314813323951546275995681),(1616,12416573609),(1617,87421443252359),(1618,1117025214175502509),(1619,1080977169931051089),(1620,129757137567861),(1621,9150287705671201398812),(1622,1116976276981891161),(1623,16712007901),(1624,9187514500330535698566),(1625,74962293182692812152701078),(1626,8892375604000980631728),(1627,824254949143756935),(1628,827006212637382408263510179854),(1629,6457076578413041164321),(1630,9187577528733475963032),(1631,824246152782233734),(1632,100617260753031),(1633,824246152782291087),(1634,109412078534791),(1635,510083890325488161882828259462),(1636,8486321992267675230262),(1637,945855987910377618),(1638,6457072074813548388382),(1639,1026944424327389329),(1640,96768768532615),(1641,1008923428546789520),(1642,12987016787981905813536),(1643,13208765064919227703399),(1644,13577348635934797389872),(1645,13577348635934797389871),(1646,8892141388778314014750),(1647,7416311777694326096017),(1648,1121528814205984944),(1649,1896078671618916402),(1650,62480206769690003587344522273074970649),(1651,16711852201),(1652,1013423729169260689),(1653,1044936279223894046),(1654,1099008064873668765),(1655,436900844592824345),(1656,1117024664621293736),(1657,5829855740962542395422),(1658,16443138198),(1659,70428415436174596618125454),(1660,1080981022584717456),(1661,1103483076057931942),(1662,9187564041576979701936),(1663,128108541395150),(1664,96768768655499),(1665,792729752825061391),(1666,9003092095590183960748),(1667,117108659921045),(1668,8892344068353730928655),(1669,74962256293718159898493070),(1670,6457076581161753460870),(1671,113812943519882),(1672,136903292166328),(1673,8855364996965891448886),(1674,7600878300365559554063),(1675,716156463526002742),(1676,14832787611),(1677,1121528814205788361),(1678,576512432571416605),(1679,131957301805227),(1680,1582191371073917348503010435743750),(1681,72846340947976033335107729),(1682,752189109372567687),(1683,55314223010125689078906904),(1684,13208386729564038815782),(1685,153825742750172195952898288667683769876514),(1686,128106460790951),(1687,7600761199081552486428),(1688,130303940485286),(1689,15906463915),(1690,68915560944106289157628051),(1691,96768767614991),(1693,16175112368),(1694,1035941177415876742),(1695,614091105974070521880817033383),(1696,101167351988383),(1697,824246703410618515),(1698,792729752087707787),(1699,9150666051479267508390),(1700,824252750187544710),(1701,828762947488833683),(1702,720663362090942603),(1703,788217906391654539),(1704,8855450582408893153424),(1705,936862535235526801),(1706,824246703410593945),(1707,14462490573459618586630),(1708,1121530463808970936),(1709,8486326528306385731730),(1710,1085481323139948679),(1711,6789226074074862731402),(1712,7637780809464249835658),(1713,8265069165717538734161),(1714,932341339932188702),(1715,6789226069126523469958),(1716,66497856869815823421874316),(1717,1121523862846480534),(1718,824245603361079320),(1719,1117019159076413545),(1720,564555066033151200969620537478),(1721,1116991675178483832),(1722,1040432681274695839),(1723,13355924648408021327914),(1724,824254949747802251),(1725,136355884990614),(1726,62266173752288553118916752),(1727,128103306305670),(1728,62871780364736984255660168),(1729,101167352135833),(1730,128108541362259),(1731,927820695726317583),(1732,124806650757288),(1733,1026919682631073959),(1734,927820695726858321),(1735,7859263338288086687922),(1736,108203325485551235583762502),(1737,13872496542763753201720),(1738,101167352135827),(1739,2292159898610742275262896285294626),(1740,8855148803289835233310),(1741,2028374673607142817089751238328326),(1742,1040432681274720431),(1743,111831468007961276484829214),(1744,1396179110161997846),(1745,810742502202212376),(1746,98967590600810),(1747,1026919682631098536),(1748,927840490828922958),(1749,10469236763),(1750,10552240223382927564814),(1751,1035891143395270746),(1752,1008919573410086987),(1753,125359426699424),(1754,100059182391339),(1755,4464548966684787605536),(1756,8264825958693344084000),(1757,8264843986837359870045),(1758,1008905284121591904),(1759,564555065922452715531917860897),(1760,4464548966684519170080),(1761,792729753228730503),(1762,86871888322587),(1763,113260301639771),(1764,1008885483583037465),(1765,32342123198311368346558481),(1766,810742502202146832),(1767,824246703410528401),(1768,1035926881885814886),(1769,1630433370859986986),(1770,9150620988537844391975),(1771,3367548648892260790728930442054176270729756678),(1772,7464827993182210142120247191535660),(1773,11806492730052850343968),(1774,11806492700915456532505),(1775,134705208270977),(1776,8265069139324829949967),(1777,1121520014622711961),(1778,16644964481),(1779,123709018071193),(1780,6936696433977169379421),(1781,86444025922149904976044064),(1782,1441218407722090521),(1783,13761780040724289822754),(1784,411078048925814595148352666896638757109794),(1785,10847144907794660253719),(1786,720663362091032723),(1787,788217906391629969),(1788,2069053383298060412922936460328966),(1789,896302744545095595916033155121),(1790,1914089222441812010),(1791,932341891634380939),(1792,87421711687819),(1793,14351864145615215878150),(1794,123708950970513),(1795,1085491219147251865),(1796,792729753094307879),(1797,117570471175457090184601610),(1798,18777373921608059924081185396179214370),(1799,1049465169229701263),(1800,1026944424864284879),(1801,1026944420635943057),(1802,112443752355270242096021554),(1803,10884029392041627942946),(1804,1121528812594897041),(1805,1445718706331508762),(1806,4722722284834474115089),(1807,38689205319406831364472861),(1808,1878064270559076378),(1809,2028404384168011861222356397809670),(1810,132506251952273),(1811,1085497817626738888),(1812,9187582063122516156623),(1813,503637843795665278203456558679590902759458),(1814,549957784193497929607120731413282958934050),(1815,122406174417886809864421391),(1816,1085491220019667089),(1817,1085495068646301872),(1818,1292559484488859662),(1819,11806461172968749006865),(1820,1414189110893363247),(1821,1085494517279621265),(1822,1837530227933798444),(1823,123324084731801904668377138),(1824,123324084731801904668377107),(1825,103916131229862),(1826,10551947481161817915423),(1827,2028404384168196360188290884845583),(1828,101167352111273),(1829,123709823328401),(1830,1116992773615460380),(1831,100948885029553636389298190),(1832,797233352922775664),(1834,75264229273503114548084790),(1835,51680335159311),(1836,11806492698715493761041),(1837,11806492698165737947153),(1838,117269494108169190139822114),(1839,927794855592730641),(1840,1121528812259319953),(1841,824254950418817166),(1842,508958438966288416),(1843,16711590041),(1845,1116992772810154000),(1846,792356585258722914493660520480),(1847,828762946549137542),(1848,8265136755452319170704),(1849,4722789852024097996817),(1850,13466420430076284846086),(1851,4722789871264544841750),(1852,113260167282715),(1853,127005942538409),(1854,2454419175439955638654474899628066),(1856,6491118844266153752427700827717646),(1857,136905372786872),(1858,69519064375485303468851222),(1859,8117346603139205382289),(1860,10604470407),(1861,66498483964537087903039633),(1862,16711852216),(1863,4787193422950786419168146399404172),(1865,55617266144289887205113992),(1866,3948013085180605751313),(1867,136129065544313701107162930590431700123682),(1868,136351119769643),(1869,136905372278937),(1870,1035941177416278155),(1871,85771571142672),(1872,6789217058629136621718),(1873,2914887322415409610766),(1874,4464621024276342235168),(1875,62870046285209169762017416),(1876,4722884448507866308634),(1877,85771571437601),(1879,8154420235271450837128),(1880,122406174399872410482499590),(1881,1117005969499996217),(1882,9150404814659709632569),(1884,1080962878159519856),(1885,53332622573597),(1886,27203930336646697224339496),(1887,594245071879327059109264850984),(1889,14942272563556993163270),(1890,1121528813870252237),(1891,1026919682966642856),(1892,108203104088588605979025455),(1893,136347495292971),(1894,131948911910955),(1895,1080947480969617441),(1896,86871619936289),(1897,98967590600794),(1898,2170450588126765901213887908495374),(1899,38689795628729638756933664),(1900,16711606453),(1901,86441553765677612363145245),(1902,8523413691580491948183),(1903,86443509188103419986173974),(1904,927820695726727249),(1905,10552618535647231336462),(1906,8523220016453804753034),(1907,8486452642841458229398),(1908,16443564239),(1909,113254932406299),(1910,86445796584368559970574358),(1911,927827291655610446),(1912,38690090848697360352739384),(1913,7674777874904198037638),(1914,10552240223382927564822),(1915,7859263336086982803592),(1916,824246703410618513),(1917,10067501191),(1918,111230326070596805665177648),(1919,1067478468093370536),(1920,132505111232685),(1921,85769021251611),(1922,15100256337),(1923,8523224525001301680266),(1924,67705712670180088998838368),(1925,10551947454772330766350),(1926,10552249264674559639599),(1927,10551960965571212943382),(1928,126454307012635),(1929,74962256293718160435437736),(1930,59485062437019639940388342522091995207),(1931,18777475348516194467834805788690710562),(1932,9150593952648576835612),(1933,11585348008040813002778),(1934,1414163271698866205),(1935,1040445326933450891),(1937,11585361481452877111327),(1938,10604478491),(1939,111838847007331935339692055),(1940,824255500577480843),(1941,4543774787472882811956385713053832),(1942,5608467799828595482657),(1943,6752224489640446550161),(1944,824242854247350406),(1945,453138950786731582889212518433),(1946,116010759012502),(1948,72541415948638605697663088),(1949,67706302984011993777897615),(1950,62264402500017520216629270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29e2145c20b0515 0x237c73b89870116 0x1f1c3618043020a 0x12c448487911092) (w 0xf6c1a58c168f23 0xf1475d81a30e3e 0x20ac4bb850d0a26 0x22f443a81970ac2)) (q (w 0x1a7c359870911f6 0xd2e0ba88df08a2 0x21243cc812318f5 0x5d400781050696) (w 0x29421a5c4b10f22 0x7fc3f4880b072a 0x15422b0c7751e5e 0x15843c8c82b16d2))) (q (q (w 0x1d5434f87090292 0x29e22b0c8df0f8e 0x39dc4c3808b010a 0x1b0c46f85611092) (w 0x31822b0c77b0f8e 0x1dec2b08a7981f2 0x12c448481050696 0x21246a18f388697)) (q (w 0x7f40f4882b0fd2 0x12c41a581d503ea 0x2532258cd790697 0x281a2b0ced71dde) (w 0x24c251852f0d42 0x3b5c6e0894d15ee 0x209a69cc69f0ebe 0x9141798a331d76)))) (q (q (q (w 0x17c1ff82f105da 0x158405584870912 0x370424687c30f6a 0x1cdc15e8cd88ac3) (w 0x13bc39087190d2a 0x3bc44b18393071e 0x1e4c2da89211246 0x1ec432787c30f6a)) (q (w 0x5c74249638d3e 0x211446d89851a72 0x127425189631172 0x1ec46e0894d0c9e) (w 0x34e63e386c30d3e 0x51c3f889391959 0x37bc2754e538246 0x28cc1228bf49bdf))) (q (q (w 0x1c641e083b89cd3 0x157c343899501ce 0x11442938a070e42 0x3a144c2818d002e) (w 0x22e4479884511b6 0x134c1ff8e6910da 0x144c72985050a12 0x3c69c85170a1a)) (q (w 0x1d54361869f0086 0x1ed4367869d0f8e 0x12c41698e7f8f86 0x1ed473444b18696) (w 0x38c2b44e698f86 0x236c102853312a6 0x21b44798933104e 0x74428483ff1cd2))))) (q (q (q (q (w 0x15740cb856102a6 0x258a071c055001e 0x37044a6849d0946 0x48c3cc8d6c8ac3) (w 0xb4c0718e7e92c7 0x3cd2071c4b10696 0x12c6282850919ae 0x3cc43fa4cd7829a)) (q (w 0x158428b8cd71cd3 0x262266bc7c30f6a 0x1aac59781350c4a 0x14ac503804709ba) (w 0x40c8852f130e 0x22e469c88db1d0a 0x1d54361894d11e6 0x3704251849d0f8e))) (q (q (w 0x284c2438437108a 0x12344a988cb014a 0x37c1698dc11dae 0x1f9209ac363029a) (w 0x209c18383bf1846 0x15441ef83db1ba2 0x1c243aa83810732 0x1f1c12d8d9511b6)) (q (w 0x134c07b81030d3e 0x24cc0a385051e6a 0x157466b8765026a 0xeaa09ac0e30696) (w 0x39bc118823502b2 0x2e1c50744dd9cd2 0x29e43b285610a2e 0x2042071c13501c6)))) (q (q (q (w 0x20ea09ac1f503d2 0x2f542d1456183d2 0x2fd44c4c24512a7 0x2e1e3e187b50b6a) (w 0x262676881471311 0x255c7688147170d 0x7a44224b8783aa 0x7544ab8b871847)) (q (w 0x2fbe0fd8bee970f 0x2e1e0ea8b8703d2 0x262466bcf350a09 0x4e42da87c30f6a) (w 0x308c0ea87751da2 0x7541a58b870eea 0x7ec3f7498981c6 0x3c64f819703ea))) (q (q (w 0xc8c1e88aac970f 0x34e676883811b06 0xffc1798e090b45 0x3bc42b185090c1e) (w 0x1e4c3da81471a72 0x3b442da869f0f86 0x15402d8b871846 0x318426e4b8782ea)) (q (w 0x38c4c48b8702a6 0x7a43ae4d398696 0x2e1c69c8a791c13 0x38e071834b1312) (w 0x2dba4c4cc9f1e59 0x233c65387c71396 0x5240e98a130142 0x38c1a58d790ef6)))))) (q (q (q (q (q (w 0x1acc05f81a4970f 0xf1434f8ebb1c3e 0x202c09f8b1b0fd2 0x237c4bb83c51716) (w 0x2fe0ba81971056 0x1dea359c69d1e35 0x2e1c05f8b8b94f2 0x237a05fc0e30696)) (q (w 0x1b0c42481231272 0x1d543c84b878f8e 0x21ca3c8c8df0f8e 0x37b460a8a630786) (w 0x327e34f8709072a 0x129439b8e7d07bd 0x2f634f8709017a 0x36408a830f1d71))) (q (q (w 0x18c10581ab1d0e 0x327c40580bd0fd2 0x3704296852f091a 0x23ec45e8875129a) (w 0x178c2cf4d3980ee 0xf0c1e082a310e6 0x39c1ff8aad077a 0x1b6434985090a56)) (q (w 0x141438f872109a6 0x34e42f1c50d0a26 0x261c22880170f22 0xb4c46f8e77031a) (w 0x10c47d88bd10ea 0x1a743e387550d86 0x2e1c3e187b50d9e 0x5a23c8c8491212)))) (q (q (q (w 0x155475c83810072 0x3a1c0d683bf0792 0x202c3f481110416 0x14bc0918c9f017a) (w 0x237c4bb8e77130e 0x1b0c47d88bd10ea 0x370422b852d0f8e 0x1246054169929a)) (q (w 0x11442958017087e 0x237c73b818d130e 0x141453584d30af6 0x144c49b8147122a) (w 0x29c43da81690a1a 0x1f043e186c30eaa 0x23ec43a855d0f8e 0x21243c8877b01be))) (q (q (w 0xd2c0718909017e 0x441df8d6882d3 0xe4179830b0e6e 0x1fa410580d501b2) (w 0x123464f80bd1016 0x25346e0852d0a5e 0x23f447d88bd10ea 0x48c4c380170bc6)) (q (w 0x1b0c3aa869d0f6a 0x1b3c3e1879908a2 0x22f443a82d30f8e 0x237c0cc804311f6) (w 0x15402781751092 0x38c05f89090696 0x38c0b48b8b02d2 0x8bc00b8eb0817b))))) (q (q (q (q (w 0x20ac7998848817f 0x75476781f503d2 0x2f61a580e3017a 0x13a42dc85b71d2d) (w 0x12a457b860f0ee6 0x38e34f87930ebe 0x4941c88c811bad 0x22c469828b101e)) (q (w 0x213449d89850122 0x241448188c110fa 0x10c48b889705f6 0x5a647183c10786) (w 0x1fb40b4820115dd 0x230443e88e301c6 0x27ec3e386c31206 0x39941e083c30d9e))) (q (q (w 0x25d417d8ebb105e 0x225c48b869f0e12 0x37620b4c0bd121a 0x8bc16e85b914fe) (w 0x2147178c810f1a 0x21340c6898508a2 0x21f407187ed1e5e 0x1e4c06f89031182)) (q (w 0x27ec3e386c30d3e 0x39941e083c30d9e 0x225c17d8ebb105e 0x245c0b487a711c6) (w 0x365a071c0bd121a 0x2ab425184e50682 0x15441ed894d08a2 0x14cc75d81831c3e)))) (q (q (q (w 0x1d5434f8709078a 0x16e41cb41698f8e 0x12a457b860f02b6 0x14aa145c7930ebe) (w 0x184003843701d2 0x1fb404980630d46 0xc8c59782970516 0x2614091801706f6)) (q (w 0x1ba4426893b031a 0xb4c1b184710156 0x1d54361804301c6 0x238c0b4882f0f8e) (w 0xf0c43e88c11206 0xf7c1c087370782 0x245c486869f0e12 0x14bc78b4007817a))) (q (q (w 0x125c66a860f0a62 0xf0c1e0800711a6 0x240c460887d0e6e 0x243434f87930ebe) (w 0x1e05e88e3122e 0xa94364833f1ae5 0x24c73182ed0d46 0xb4c481887d08e2)) (q (w 0xa2e3f680970086 0x10644d1842d01ad 0x48c00b828b0a12 0x18c426893b130a) (w 0xc143f680971c02 0x1c17983070602 0x21f44718169105e 0x1b0c07189031182))))))) (q (q (q (q (q (q (w 0x1e05e89170f8e 0x149a145c1491425 0xd2e3e3875516d2 0x29ac295857b0e59) (w 0x5c282891909a6 0x1d5453887b5130a 0x1f0c73b84510d86 0x37c43e87c70f82)) (q (w 0x2134471818d029a 0x10fa1cbc4710516 0x11ec2a7841b011a 0x2dbc1ff8419109a) (w 0x137c27488e30b32 0x141424b8ed719aa 0x1d7c4e5839711a6 0x37c0a6869f0f8e))) (q (q (w 0x157407180070f4e 0x245c486890310fa 0x48c1a54007817a 0x54c42640e38f32) (w 0x5d4071c0e30696 0xd2e05e88e3000e 0x2464489857b14d5 0x1f0c3da87c114e2)) (q (w 0xe5e4868e770246 0x14cc4178197109a 0x2f400388e30696 0x2ab409189648697) (w 0x1e9a2a7c7990aaa 0x2f4003834b14f2 0x350c70087a6800f 0x7a441787ed109a)))) (q (q (q (w 0x1c0ea81f503fa 0x7fc6aa4007817a 0x13841f98d3c817b 0x88c112862e8697) (w 0x178e02f8c248447 0x28fa351c0971861 0x1cb643d83df05e6 0x2c2c4b1818d0fe1)) (q (w 0x1f0c3d98153028e 0x3704246869f0e12 0x54c742478d98f6 0x1e3400347918246) (w 0x54c729478d801e 0x1b0c3c6851718f6 0x14123c6c00f0f8e 0x327c3f8434b8696))) (q (q (w 0x1e4473b88311072 0x14c42978123028e 0x25744134791929a 0xd5c0d88829105a) (w 0xefc1c0837b0676 0xffc179873707be 0x121c24482ed00a6 0x2fd405585e3048a)) (q (w 0x14cc24687910696 0x3c4a68dc10a5a 0xd5e34f87091af2 0xcfc6db853110e5) (w 0xa942f18da7091a 0xf7c17982b705da 0xf9c51b864d0aaa 0x1ed42d285a3044a))))) (q (q (q (q (w 0x143434f87090f86 0xe4c72c464d8156 0x1a8434a809310f7 0x281c39083c30782) (w 0x2614228854f002e 0x23cc4228e85031a 0xfec326886d1172 0xffc238824504b6)) (q (w 0x14241a58bf509c2 0x14342898e530a0a 0x1b0c38483570a2e 0x10c00787c70d3e) (w 0x24e3c68d7905a6 0xc340b783990021 0xd5e35182ed007e 0xff22a7c2f9131d))) (q (q (w 0x1a8655d864d95c6 0x14123c6c3111e51 0x28fe0a6893790ee 0x153e404854f0f95) (w 0xfc41fc84651595 0x1932232cb7d0906 0x1cb2326c3f7095e 0x3cd46ca85830702)) (q (w 0x141428484df0206 0x1c04984dd029a 0xd641aa86748127 0x96c17543558676) (w 0x51c53543598622 0x1ffc6568ce48e5b 0x294c46e857b0e5a 0x1f0c38487b10f6a)))) (q (q (q (w 0x238446d80070d3e 0x2d32049c0930e5b 0xf421a4a6b8206 0x2c5c1a5403d8baa) (w 0x6744a8848d02a6 0x65c26e44358126 0xd2a21ac093086a 0x15463b84870f22)) (q (w 0x25442468093033e 0x86a21ac72d086a 0x7441fd84f506ae 0x138412d89250d46) (w 0x17402a805b032e 0x14145fa834b18f6 0xd5e2ae815309ba 0x185426ec3c90ce9))) (q (q (w 0x96c6528ba30022 0x13cc02d8bf518f6 0x34642708b1707f6 0x5d44b185050696) (w 0xd5c0cf81990a2e 0xd5e0038093086a 0xd5a21ace5f0fb9 0x1d2049c09314f2)) (q (w 0x7ec3e543578432 0x4fc57785d583fa 0x116c41d472d83aa 0x1cb45f74791908e) (w 0x7540da8775039a 0x2aec25e8aca8e5b 0x17b42f5843d1076 0x28dc423870b053e)))))) (q (q (q (q (q (w 0x1f043c0883d1086 0x2644611814703d2 0x1574082872d1da2 0x349a4b1c093000e) (w 0x1540e881f503f6 0x2afc5074a7f83aa 0x258c0498a7f02a6 0xd2c25e8b1695c7)) (q (w 0x51c2ae89911c12 0x3b440a38abf1da2 0x24c003896315c6 0x1a8625e86a092c7) (w 0x20ea55fc57b1aed 0x20f44238a371aee 0x12f43e0878103d2 0x18c04b829701b2))) (q (q (w 0x308c09a81d50d46 0x1a8e2ae89910626 0x141421e84d31609 0x1a844238a371076) (w 0x294c50e87811562 0x15744c887c30f82 0x20f47688e090272 0x1a8c0f4884b1086)) (q (w 0x24c4b1872d1846 0x28475546a1800e 0x262407c819503a2 0x3822351c1d514fe) (w 0x26441898a791a8a 0x24c2ae86a10d46 0x210a049c00712c6 0x35e46ad46a183d2)))) (q (q (q (w 0xb7a351c0930f4e 0x225e44b82f91d32 0x20bc299818301c5 0x27ec44b87ed0402) (w 0x1dd4471872d0d9e 0x1a8c0a481d300ee 0x107c21f40e38126 0x14bc727807d08f6)) (q (w 0x1f1c3b989511396 0x243406f890310fa 0x234c3f684990126 0x1dc071828b0142) (w 0x238c351814903a6 0x238a03ec72d0126 0x1f442681e9072e 0x25941dc407d8126))) (q (q (w 0x1c4438183db01c7 0x1a8e10181d0872f 0x241b9819d1d12 0xc8c71c472d8016) (w 0x914384837f0df6 0xa7c33b86db07ba 0x20f42ad88c28db7 0xf1436d455b9b8e)) (q (w 0x98c0588c388db7 0x225e1798b728163 0x1ecc2cf85110ca9 0x129c384870d1256) (w 0xc1c5b989410942 0x12861ca86770b6a 0x129e46d85591089 0x14460aa8b1d0ab5))))) (q (q (q (q (w 0x1c36421855911b1 0x1cb60aa872d0dd1 0x262646d85571195 0x14440aa8efb0e59) (w 0x237c2ab88ce8a23 0x29e62ab87dc8e5b 0x218253fc0b318d1 0x2122571c75d0ab2)) (q (w 0x20d2577c8df0ab2 0x1fc241ac8870ab2 0x2dca443c7ff0ab2 0x19dc2da8b05872a) (w 0x2e1e4198372969b 0x20ba5c5c11f0361 0x3a7a5f7c9130db6 0x211a4a0c3db1282))) (q (q (w 0x2aa2605c8dd0ab2 0x9146804aa989a6 0x31de27a816a984b 0x327e47085591095) (w 0xdcc4b4819b170d 0x349e14f83ba99cb 0x2dcc17982ed1569 0x19dc02c805f072a)) (q (w 0x75425d848d0b6a 0x156c2b784a70ae2 0x14440a68ae306e6 0x2bbc2848147110e) (w 0x30d448e8b049a73 0x51c57188871a72 0x16d433b8509029a 0x156c2b784bb091a)))) (q (q (q (w 0x2bbc2b881d50a22 0x42443c4a706e6 0x96c3cb837b06b6 0x3cd457183550cea) (w 0x137c27f84f31dce 0x1f721aac70d0a22 0x2c1617e8d991272 0x4432084dd0425)) (q (w 0x3404176825b054a 0x51c5718b051822 0xd542828123029a 0x1b143c9860f05e6) (w 0x1dbc3bb892b0bda 0x221c1ff847f1696 0x327c33b8c0b0af6 0x12ec24684a70b6a))) (q (q (w 0x14442ad856f0336 0x2bbc2b881d50e1a 0x2eac38689db06e6 0x28c21aac3730ab6) (w 0x1c345d5835519ca 0x4fc1d543558ab6 0x89c1158e6f06fe 0x24da113c2350462)) (q (w 0x31841aa81530516 0xd540a98511141e 0xb2427986748457 0x141419082c509c2) (w 0x2b043cf856d1746 0x17402d8c7b0412 0x3c05486e903a2 0x14441b981530456)))))))) (q (q (q (q (q (q (q (w 0x19dc4a0422b86aa 0x13762da89528463 0xcba3b7c7091256 0xdcc118876f1962) (w 0x9140ea82031312 0xdfc4cd83810eea 0x40c43b8a6b0202 0x1cb40a985050696)) (q (w 0x14441b983550456 0x8ae5d58b868207 0x1c3408183730972 0x16442c986188463) (w 0xdcc25c8b8706ab 0x8c40a98abb0edf 0x1dd62ad82318206 0xdca3bbc42b0831))) (q (q (w 0x19ac344479f8ade 0x2ba43cf837313b6 0x8c4081877502a6 0x10645c687748d13) (w 0x40c1188689098a 0x31c2081c51106e6 0x104c6158c4f045a 0x1a2624480590463)) (q (w 0x40c28889d70826 0x21de53c87da8eeb 0xdcc284840f13b5 0x156c3cf815315d2) (w 0x2baa3bac1030eea 0x7340e8810100aa 0x20742ab881e910f 0xdcc25c855a926f)))) (q (q (q (w 0x3b7432e47758eea 0x16044a0caff12ce 0x40c20985091dd2 0x221a3bac55b0eea) (w 0x2332288c7750a22 0xe544f180830db6 0x30445a982f917de 0x3c2708d5109e6)) (q (w 0x3cd412282651dca 0x80c49b81d50cee 0x82443b820715e6 0x54c08185050a22) (w 0x54c64a83730eea 0x39ea081c7750206 0x373c5a2451196a2 0x1dd609588108db7))) (q (q (w 0x40c41b85591139 0x55a443c3890ab3 0x142432e802f02ce 0x104c7748c2b18e2) (w 0x20d24a9c55b0206 0x91412787931566 0x11fc5a58a971256 0x12342ac867707fe)) (q (w 0xdcc25c8aef0b6a 0x1e8c1b648358ab6 0x1424280812309a6 0x221c2ac8331106a) (w 0x129c64f8c0b0af6 0x12e4518858112ce 0x129e2ad83730f3e 0x2754253895319c9))))) (q (q (q (q (w 0x16043cf84b90966 0x129e1b9870d0ab6 0x276a2acc70912e9 0x150c5e5479f8812) (w 0x156c253837313b6 0x129c1b986a90e1a 0x209a253c70d0ab6 0x80c0ea890b0e1e)) (q (w 0x1f2a2adc373094e 0x5445d646a983e2 0x1e8e2ab88dc8e1b 0x20d61b98ae913b5) (w 0xae23d1c7a31199 0x129c08183731bce 0x254e0ea8574910f 0x2e1a4f1c1411635))) (q (q (w 0x7dc3e64a3195d2 0x4b462a4a7983da 0x1f8c18384a104a6 0x7541038209100a) (w 0x161425383730cee 0x15ec2ba81031146 0x2dec3b788f511fa 0xfe448288f91202)) (q (w 0x28c42388373170e 0x1aa635487ee8943 0x3632382c13d0e09 0x1c245a6892b16f2) (w 0x1cb45b683070b6a 0x1e8c4c483ff10a2 0xfcc33587790b32 0x155c470476f90ee)))) (q (q (q (w 0x8243b7455791a2 0x15bc2ba8af303aa 0xcbc44384a71bce 0xeea3b7c3730942) (w 0xf1414f8a771cf2 0x12240e28aba910f 0x129c3b784090aea 0x2452250c4a106e6)) (q (w 0x1044281476f93d2 0x23d61838b4c8a07 0x292a518cc6b094d 0x29de120823b074e) (w 0x276c2cc842b195d 0xdcc5748a978a7e 0x1f5c3ca88a89567 0x2acc2504ae39136))) (q (q (w 0x29dc11583730ade 0x12841b984a7040e 0x8ae1b985750206 0x12861158be51069) (w 0x20d6115848d11e9 0x284466284df15d5 0x48c0ba85050a12 0x2bc425389e90e1e)) (q (w 0x2ba41158aed0206 0x1bec44348f586e6 0x23d45bf8e370e12 0x24dc5798a7b0aae) (w 0x21dc0ea8203040e 0xdcc33b84cb0ae2 0x40c578822b094e 0x91464746fb865e)))))) (q (q (q (q (q (w 0x26242d986ed0b56 0x2db441a8b730e12 0x7541048877060e 0x8ac24684a70cee) (w 0x2bc41c583730e5a 0x15c42ab832f0206 0x1e8c25086fb0b02 0x81c2b8432f86e6)) (q (w 0xdcc1978af30df7 0xdca197c4a1094e 0x2e5a443c4a70df6 0x1a4c38487450f3a) (w 0x6041ed88b110be 0xf14093812d0306 0x19dc19889e90e1e 0x6065948674825b))) (q (q (w 0x40c576863d1342 0x2d3a3a2c3730456 0x4341d388f58b02 0x16cc33084cf08d2) (w 0x82443b830716e6 0xe1c115848d03aa 0x1d143968af115e6 0x15c4443867715d2)) (q (w 0xdcc25384a1065e 0x2aa459c44cf8206 0x196431884cf1312 0x2dcc38485b30f3a) (w 0x1d14396830716da 0x82443b83870aae 0x221c2b88af303aa 0x129c1b98677065e)))) (q (q (q (w 0x2ba43d1822b091a 0x2f94250810315e2 0xbbc446432f8456 0x1e4c30782f305fa) (w 0xffc23f8b4b1256 0x9bc48085990af6 0x23f43f18c030b6a 0x16444828c9111f2)) (q (w 0x275429f858f0476 0x40c33b856d1462 0xdcc25d84b9091a 0x4b217ec32f0456) (w 0x2424415812d8af6 0x40c48a88a9121e 0x754115832f0972 0x12861b984a70406))) (q (q (w 0x236c41381830ab5 0x133e1b984a70406 0x16d4489812d105d 0x129c10181d51ade) (w 0x155e26784a106e6 0x1f9c3f5812d0f99 0x133c2ab8b73060e 0xcbc25d848d0cee)) (q (w 0x129c10181d50456 0x1f5a096c4a106e6 0x4b445688a5106a 0xcbc25d81030942) (w 0x4b60ea822b06e6 0x20343f781830e1d 0x138c09687ff0ff2 0xcbc25c858112ce))))) (q (q (q (q (w 0x40c17e88870572 0x8ac253820303aa 0x20d4402412d86e6 0x241464888fd0fc6) (w 0x12e40ea812d0336 0x221c197822b0976 0xdcc2b882fd06e6 0x2bfc56f412d85fa)) (q (w 0xbf607984f109ee 0x339464a81230edd 0x40c454880b1056 0xbf42b88203110e) (w 0x12e425980f30336 0x129c096832f0456 0xe0444b44a186e6 0x16a432e8c650b66))) (q (q (w 0x8c42c08ee918ea 0x129c08186770826 0x15c40ea8a31091a 0x12cc079819b05fa) (w 0xdcc197822b0972 0x66c4b484a1025a 0x8ac19784b901e6 0x122a081c373025a)) (q (w 0x10a4280412d889a 0x54405781d28457 0x5c41ae812085fb 0x29e4354432f82d6) (w 0x1286081869e86e7 0x1872253c7d308b5 0xa428444cf9a62 0x76c3e644f7805a)))) (q (q (q (w 0x2043ee455783ca 0x3cf40818e771492 0x634293455b8206 0x13dc20c45278206) (w 0x19de0a986e90a12 0x78c4008dc9107d 0x15862b088c483c7 0x1f6a34fc1e911d5)) (q (w 0x1f9a354c8c503fa 0x39c19b470f83fa 0x1d160f4883c8e5b 0x1f7a34fc69f108d) (w 0x76c40f476f8402 0x7843f7479d907a 0x50453087ae8f47 0x1c3e38788ea8fa7))) (q (q (w 0x175440081f70fbd 0x20d60a98b688bab 0x21de081824f1555 0x21623a2c74511a9) (w 0x129c475485988ce 0x2cf2253c103118a 0xc1c3f348878ba6 0x225e1d08d82911b)) (q (w 0x1dca495c0f315bd 0x76c3d147738206 0x230c24b88de8f47 0x2354722883e926f) (w 0x131c10885749313 0x28c633f88d293d3 0x260a530c67f11c5 0x3a7428444118822))))))) (q (q (q (q (q (q (w 0x19de33b8153033a 0x20fa533c3c514cd 0x4d609a882103b6 0x1d8a53bc31305dd) (w 0xffc51447638222 0x15361f8854c94f3 0xee2554c2fb07b1 0xae41ef4aab9b8a)) (q (w 0x1cde08187369567 0x1e8c3f881ed1021 0x2b7e1c387fe8f47 0x30ba4fbc10313ed) (w 0x40c76a4ae984ce 0x2a0e2698a8295d7 0x2e62203c715080d 0x40c282850909a6))) (q (q (w 0x105c13385b095df 0x2bc62788b3884cf 0x22a2579c1e516d5 0x1f0a582c909049e) (w 0x8242ba47c38206 0x40c18d44c7898e 0x209c76d88448637 0x20440f887ce967b)) (q (w 0x23c40f4884c968b 0x227c0f48836969b 0x253e081894e969f 0x74a540c1031501) (w 0x2d125a8c1cd1e76 0x15d426585578aae 0x2bc435a4b4583aa 0x2ff25bccb3916db)))) (q (q (q (w 0x33046a44b7b8ef2 0xc8c5344b7f86fe 0x99462c837f0702 0x6ee08181ba94d3) (w 0x15aa0dfc103037d 0x40c2b3456b8206 0x6f608181bc8acf 0x14a20e0c1030381)) (q (w 0x40c29245298206 0x15a608185688a4b 0x2652295c1030a55 0x40c23c49958206) (w 0x11ee081847a88f3 0x1a6a23ec10308f9 0x40c524469b8206 0x24f6081893c9493))) (q (q (w 0x28324a6c1031299 0x40c57b4a0d8206 0x2c460818b1095ef 0x194a34bc1030d2d) (w 0x40c36746538206 0x1f0608187c08d9f 0x19e23e3c1030f8d 0x40c53246798206)) (q (w 0x2cbe0818b2e94cb 0x2f4a3ccc1030f31 0x40c5b74b878206 0x416081810496df) (w 0x267a4a8c10312a1 0x40c4ae499f8206 0x2e5e0818c0692bb 0x34725ccc10319dd))))) (q (q (q (q (w 0x40c65c4ba38206 0x273608189cc975b 0x2ab25e5c1031b59 0x40c5cd4aad8206) (w 0x2f4e0818dc09737 0x2a8a5f7c1031b6d 0x40c70f4aa38206 0x302e0818c8a980f)) (q (w 0x395a4fcc10313f1 0x40c2284c118206 0x222e081888a88a3 0x3aea5b3c10316cd) (w 0x40c7524c2b8206 0x31560818e64985f 0x2b5a632c1031d51 0x40c6f54ad78206))) (q (q (w 0x26a608189a89917 0x25b264fc1031de1 0x40c4bc496d8206 0x32c60818ef492f3) (w 0x3c3a65cc1031dbd 0x40c5314cc18206 0x2bf60818afc94c7 0x223a672c1031dd9)) (q (w 0x40c4b1488f8206 0x24e081809292c7 0x1a677c1031ce5 0x40c76b40078206) (w 0x1a6608186989a3b 0x3cf25e8c10317a1 0x40c73b4d398206 0x5a608181689a7b)))) (q (q (q (w 0x338203ec10300f9 0x24044ed41038bf2 0x12e46aac56f1a93 0x17444948aae9ab7) (w 0x356e25c8d5b152a 0x198431f82891919 0x2a542e882c90cb2 0x22aa67ec90119fa)) (q (w 0x33f44194d6986f6 0xf246464cfd9202 0x2be45948ced0cea 0x2bb42628bfd0c7a) (w 0xbb40824d979202 0x14aa6ccc0770106 0x11e43988a1d1b0a 0x32340c182c11b32))) (q (q (w 0x19d4470835b087a 0x2be432e8b290c2e 0x18f45a989110cb2 0x12346ad88d113b6) (w 0x2bb426587eb098a 0x33f46cb882d1202 0xc7e18f862099fb 0x356e32c85d113b5)) (q (w 0xbb26c2c02b04dd 0x6fa6cbc2eb1c1e 0x13dc1184dad8102 0x2e7e5cf847a9b6f) (w 0x1c826e0c0630355 0xe9a6e3c50f0a2a 0xffc23d4dc986be 0x10f414f89cc9baf)))))) (q (q (q (q (q (w 0x37664e0856a939b 0x118c2788ac113b1 0x4124ecc1530a0a 0xe041798ac1948e) (w 0x37ae1ee8ddb07b6 0x33ee1cd8cfb0cb9 0x36526f6c0990911 0x5345214d958672)) (q (w 0x35c03582149487 0x15a422e860c842b 0x383e24e875f0f26 0x306a70fc1551639) (w 0x306e330865d0ba2 0x1a2727c09108f5 0x14c42b440698bf6 0x289c23d45fb891e))) (q (q (w 0x1c0638085d89ca7 0x6f272bc3070fd5 0x4943494e5982f2 0x398e1448e489cbf) (w 0xb7271ace35037d 0x9dc57042dd84ee 0xb7c072804b003a 0x27ec0df81bd05c2)) (q (w 0x311a570c3490d8a 0x85406d4e658bf2 0x172c1ce8294842b 0x18f45a9429584c2) (w 0x2d941648b089cd3 0x37666ec8a509ce7 0x2f6248dc29f1235 0xb746f84bd984fe)))) (q (q (q (w 0xf7c57083dc9cef 0x27ec7404ae18e26 0x2d641be4e798e26 0xe8428486610856) (w 0x7340ca87689cf7 0x7260e48ca31cfb 0x8bc1c183c107b1 0x93414c829d0d22)) (q (w 0x27ec17082df048e 0x2543b44e7f8e26 0x7243f54e818136 0x20340fa882d03fa) (w 0x7540f4884b03f6 0x7ec425880d0282 0x4dc3b441c983d2 0x120c468413d827a))) (q (q (w 0x3a1e36286ce9d0b 0x1faa744c0a71865 0x276c41681f113d2 0x72447789010a8e) (w 0x3a5e04c8ea69d23 0x23ba6a2c00f1a89 0x75474881c90ae2 0x3a762a38e309d23)) (q (w 0x20b42b884c717f9 0x7dc0f6884b0fd6 0x23bc748880d03c2 0x72648081d50392) (w 0x23ba748c29f165d 0x123424b8ea58ade 0x1eee3dd895e9d4f 0x14aa5dccbb90915))))) (q (q (q (q (w 0x16c23a8c62f0ea2 0x3442684ea984ca 0x2b0e1228ac29d5b 0x14aa758c1091099) (w 0x39d42fa474f8e9e 0x3ade17081049ceb 0x3ae639c86c50379 0x35c6008800d1ae1)) (q (w 0x394e0408e531b59 0x5040b780f70241 0x1412090c21b1782 0x4c0a58a4101ee) (w 0x35c418c4ebb832a 0x14140e281c31482 0x7fc75d811f09c2 0x1a146de41218242))) (q (q (w 0x8cc0888a2e8387 0x864038846f0892 0x1b9c3338121042e 0x3bca090cddf0386) (w 0x28be2a581af1882 0x1f7c4758dcb107d 0x1124333846e9b97 0x372e3428dca9d77)) (q (w 0x414179899113a6 0x11240304ec1861a 0xe1c36f4ecf962e 0x3b3a76acd4b113e) (w 0x200476a823313ca 0x28bc0b98ec10d0a 0x4140908e65058e 0xfc0e1830d057e)))) (q (q (q (w 0x184c6ef86e707fa 0x19745b085d10ba6 0x288c07986611d06 0x213a090c2f308e2) (w 0x5ce25c8aaf06aa 0x213c5574a2f945a 0x377c0e14ec181e6 0x346c2e885f90cb2)) (q (w 0xf5c1e288209a37 0x2f2c35d87090d0a 0x1dc05981351d62 0x31b433a8c390a96) (w 0x70c1cd835b04de 0xbcc373864514b2 0x186432b8b3b0702 0xa2468d83fd0bee))) (q (q (w 0x4840798b611d82 0x26446e543d7945e 0x276434286de8a97 0x19d408289d30a96) (w 0xbcc1eb8e65061a 0x186432b8b3b0702 0xa2468d83fd0bee 0x4840798b611d82)) (q (w 0x17447134121945e 0x2d84090861f0c3a 0x1dea090ca2f01e6 0x122424180590d06) (w 0x140428480fd0dce 0x1a1434188ec87af 0x3cc0cd83d693b3 0x15bc3cf89d91bca))))))))) (q (q (q (q (q (q (q (q (w 0x379407989d90336 0x8f468241218242 0x25041ebc3a71342 0x19740b38af90b02) (w 0xfec4ec89d50c7a 0x1e7e6f28969192a 0x13f40b280f10239 0x2dd436f411d8a0a)) (q (w 0x13fc77381658d0a 0x1b7e23f82ed020a 0x5145d381650209 0x5960e18381074e) (w 0x4142a5868516e9 0x5940a9837505d6 0x47426f86df0a12 0xb1416089d30cde))) (q (q (w 0x70c2fc8ced1cca 0x2be476083f306b6 0x39a431e865d0702 0x476090879f145e) (w 0x23ac47786ef113d 0x1a1447288b311d2 0x3404337c10502cb 0x1b9c1cd823504de)) (q (w 0x17e430986110386 0x17fc26f84f10cea 0x2be432c8ec10c8a 0x39a431e865d0702) (w 0x368236fc79f145e 0x23bc44f857b1122 0x16cc34288e911d6 0x48c32e83810cb2)))) (q (q (q (w 0x33045a186be9123 0x2084400883f0af6 0x1a1447488eb11de 0x54c0e185f919da) (w 0xffc44883a10736 0x1b7c28285010246 0x2be432e85b3023a 0x3b0431e8e690cb2)) (q (w 0x4841f9879f145e 0x8ec11f81c2823b 0x1a1447541218482 0x2246172892e8f3f) (w 0x369a497c67f1231 0x19741ad8af90582 0x23a24a0cd1f0cea 0xb0433a49a18d0a))) (q (q (w 0x1a0c48a4a2f8bf2 0xd5425c812094b3 0x2d0e2e98bbe9677 0x2dd6732835b0385) (w 0x19725d3c685113d 0x18f44ec8af907ae 0xe04650866e87af 0x377c1d186628cdf)) (q (w 0x2efe34288ee8cc7 0x35ca660c67f1225 0x2d0c5ba4d058cfe 0x19fc4174b43945a) (w 0x60c0c68a210406 0x237471c8f029ae7 0x389e341882a9b97 0x2122767c68311bd))))) (q (q (q (q (w 0x1a0c4054ed58d06 0x12f425d89d89daf 0x3242444edb823a 0x2df2064c61d10a2) (w 0x150c4ed86590856 0x27642b780f30cce 0x276a76ecedb1bca 0x592064ce050192)) (q (w 0x2d9432e839b0702 0x32451681c30c8a 0xa3418a8313020a 0x19ac333861d0c32) (w 0x2cec2ff8edb023a 0x2d0c33a40c99dba 0xc540e18ddf0cba 0x15bc5168e610c3a))) (q (q (w 0x3b7408e8edb0192 0xd7436f84fc9687 0x19940e183fd0cba 0x2d0c2fc85f70cda) (w 0x15bc5168e611a36 0x2cec76d811d0192 0x1a1446240c99dba 0xcd43a8411d8192)) (q (w 0xa6c73a46df89b2 0x63c36f47518542 0x2cee34287de8dbf 0x274a5a1c11d0106) (w 0x47468dc79f139a 0x43418681c29cc3 0x28b42e38ce104ba 0x4340e14e7593b2)))) (q (q (q (w 0x28b430b830d0622 0x1b8c2d04edb93b2 0xbac03b824508f2 0x3b7651787970dc7) (w 0x11e2371c6e305d9 0x1ed44e585a11a6e 0x15ec6bb87830f0e 0xa5c3714d37887a)) (q (w 0x1b8e21e857b1a6e 0x1fb269bccfd125d 0x341276fc7d70636 0x3416120823b047e) (w 0x233a772c67f1159 0x15c2776c0c90d06 0x3bc62a38eef841e 0x3bce10484c71b65))) (q (q (w 0x33e464287bd1451 0x392c1068ed50fd2 0x123434180c9040e 0x27642b881d50ade) (w 0x3bd623b890e990b 0x60c295843d121d 0x3bd47138731143a 0x15bc24685710406)) (q (w 0x134c3418ecf13b2 0x3b540c68a289c4f 0x75424685051c4e 0x1a0c3f48ecf0ae2) (w 0x2962514c9d90ade 0x22a437b83871b42 0x3b5477a81530e72 0x1fa451481231ca6)))))) (q (q (q (q (q (w 0x15c40ea856f091a 0x321476b8ecf13b2 0x1843bd4a298d06 0x112c4a08a4317fe) (w 0x18f44b4819907ae 0x33406584c1199e 0x379406482091de2 0x27642b8856f11fa)) (q (w 0x33e43de8a2880c3 0x1a0c0648c8500c2 0x3ea030c9d90ade 0x2a5c03040cd8cae) (w 0x37944ec868311fa 0xc7e338831e80c3 0x15c21ebc3811a21 0x1962225c5470406))) (q (q (w 0x25065a984c199fe 0x2ce42e38e751725 0x19943338851143e 0x32407989410c7a) (w 0x3c1422d49d98a02 0x1bd439a875508ee 0x330415c8da10de6 0x54c4ec8a2d1dca)) (q (w 0x2f0428283ff0246 0x134c03085810a02 0x1bd64e28db28de7 0x1845168d051ae6) (w 0x287c32b831e9453 0x18fc0798a2315da 0xc7e5118cbd0c7a 0x296606486671281)))) (q (q (q (w 0x14140a9858113b1 0x134c03086f31452 0x276667e8bbe8de7 0x1bce03086f3125e) (w 0x3cc50f863d1281 0x276c2e88cae925f 0x298406480f3125e 0x274c03084d30de6)) (q (w 0x32bc51646f38de6 0x27342eb8b42925f 0x41432c879f0c7a 0x186c24682f31db6) (w 0x28b4030892f0c32 0x19da497c9d30242 0xf2c082816509be 0x123430b81c30dc6))) (q (q (w 0x19d41c08b7506b6 0x1ad41fb863d1836 0x4842ff80c90f3e 0x17442d989d30c8a) (w 0x24bc2e389a10ba6 0x5965168bbf00c2 0x592514c63d0d69 0x24bc2e885c716da)) (q (w 0x59651680610192 0x248429584031d85 0x1d543d5859f1246 0x1e0c3c3863b0f6a) (w 0x2efc2bd85e50f42 0x70c4d084e3067e 0x17442e985c707fa 0x191409080610b66))))) (q (q (q (q (w 0xcfe3cf843d145a 0x10f42bd8ad90f41 0x16a23c1ca2d177e 0x1e0c4d08e6918e6) (w 0x17dc3cf833f0b02 0x1840b285ed0bf2 0x274c0908a2d0de6 0x1e0e3328b5282cb)) (q (w 0x2d0c179848d1a35 0xa240e1830d020a 0x2d4c31f85c70cc2 0x1e0c5b285d719c2) (w 0x4840308a2d1cd2 0x32467f86188f07 0x1e1e03081650f06 0x3982497c0c919fd))) (q (q (w 0x18f40828e191686 0x19641798edb0386 0x184497861b021a 0x1e0c3c3848d145a) (w 0x19bc330478782ca 0x174c4438a2d0c8a 0x28b43c185ff0f0e 0x28b40b28a5900c2)) (q (w 0x18c44a0466f80c2 0x1e7c21e857b0f42 0x1e0c4d0866f0bda 0x28b44e9816513b2) (w 0x59637980610192 0x164c2e886111065 0x19bc4948a1e8cdf 0x30340b280610b26)))) (q (q (q (w 0x19be03081650cde 0x303432c8595143d 0x1e1e57686188f07 0x1840b286670f05) (w 0x165457647838cb2 0x195c51147a196ca 0x19de52186769067 0x19d4103835b063e)) (q (w 0x19744ed86f5143e 0x17442c8844b0192 0x19bc3c188330b8e 0x1a5218fc06102ca) (w 0x21442cc42ff85fe 0x1e0e33589db0cdf 0x18418f8d050a7e 0xae46d0483382ca))) (q (q (w 0x142409181531dca 0x15bc246847707fe 0x1d4c37b87351066 0x35cc21e852b0eae) (w 0x81c6608a611a6e 0x59418f8d050dea 0x33020b2c0610de6 0x1b0439a8479087a)) (q (w 0x7545308c49063f 0x59451080810dea 0x1842b7848d1a0a 0x289c5b546f3945a) (w 0x1bcc417475388f2 0x84433f87ed041a 0x28b40308d050dea 0x5ec5758cc08de7))))))) (q (q (q (q (q (q (w 0x204379852d14c2 0x84433f87ed105e 0x7540b28a21041a 0x1845168d050dea) (w 0x19fc0bd882e8de7 0x348c082809115d6 0x84c2cc8cc10856 0x14fc2a389db14c2)) (q (w 0x7540b28a210a5a 0x1845168d050dea 0xc7c4c246f38de6 0x59424681d51442) (w 0x1bcc2b78d050dea 0x1fb218fc061145a 0xc7c53047578cfe 0x15bc26587570102))) (q (q (w 0x28b40b28a210de6 0x3ae423c431f80c2 0x30345178cf68de7 0xff411b863d1cd2) (w 0x12fc32288431d62 0x2043f344bf898a 0x132c6848105097e 0x2efa3abc0770ade)) (q (w 0x26843cf85b30dc6 0x175c31e8e690cb2 0xc4c18f8121091a 0x134c19f412180c2) (w 0x33fc2f685f90bee 0x324584861f0c3a 0xc4c090831f00c2 0x24404081051676)))) (q (q (q (w 0x59403089c713a6 0x196433887868243 0x14fc07989db0ba2 0x16cc30b86e2867f) (w 0x18f473486590fca 0x2043f187dd15da 0x132c6848105097e 0xcfc2b78757091a)) (q (w 0x594030812119fa 0x187a090c077063e 0x24a4310433f8ba2 0x1b8e6ef8658897f) (w 0x18aa3abc9291529 0x7844e4478797ce 0x289c23e4833938e 0x1e7c095843d037e))) (q (q (w 0x27241ff89d3174e 0x18f41d28599143e 0x8ec0908af90cc2 0x59411b8109110e) (w 0xe9618f80610ba6 0x19845f28289097d 0xe9447a85d316f2 0xe9618f80610192)) (q (w 0x20ca494c5471689 0xc7c0b280611d36 0xe940ea86f5074a 0x15c21d2c0610476) (w 0x7540b280611252 0x17e418a861a9253 0x184331892f8386 0x20cc4c883a5063e))))) (q (q (q (q (w 0x3862331c1651252 0x17e467689c98c7a 0x276473381c293b3 0x4d441986630ba2) (w 0x59403089291322 0x2e3a331c3a5063e 0x2efc2f686bd0af6 0x1e7c33a843d130a)) (q (w 0x20ce0e18ddf0792 0x17442e389d91342 0xe94090831f00c2 0x274c0b289c70cc6) (w 0x24a4371892e9253 0x24a61d2831f00c2 0xbcc76d854b0209 0x70c2fc86190c36))) (q (q (w 0xc7c0b280610dc6 0x70e49489d3074a 0x33b42a5ca2919fd 0x171c2e880c90bf2) (w 0x20cc18f80610386 0x1840e185c71342 0x198c1d28121063e 0x70e4e98165138e)) (q (w 0x17ac5eb89230ea1 0x1ed420186df0bca 0x2bac5bb857b0f02 0x2efc35e86bf1d46) (w 0x1e7c21e8bcb031a 0x271c33181210bfe 0x16cc0e189d302ca 0xc7c03085c71342)))) (q (q (q (w 0x1b8e3428a3c8dbf 0x70c37187bd16ed 0x5944e386630242 0x70c21e879e8387) (w 0x274c18f86590c7a 0x63457541c38dbe 0x70c29686630f3e 0x274c0b289c70242)) (q (w 0x19840b38aee8387 0x14b42a383150426 0x13144e28a1f097e 0x4840b283f30ba2) (w 0x18411f831f0386 0x18f450f44bf887a 0x4145508b3c8dbf 0x197410983a11b2e))) (q (q (w 0xb3416282c10cb2 0x198c0b286690796 0x132c2b8831f19fa 0x1e0439c86c500c2) (w 0x15bc24684790e62 0x19a6090843d0386 0x19a436fc6df0ce9 0x17e411f81c3063e)) (q (w 0x70c25f89db00c2 0x2bb454a44bf847e 0xc7c334c53f13b6 0x1840e1823f0bf2) (w 0x1af471088a68dc7 0x19740bd8c490742 0x84c4238829077e 0x18f42658ced0cea)))))) (q (q (q (q (q (w 0x1b8c50f856f07e6 0x8fc2fc84bf0dea 0x33f4331812102ca 0x12fe030831f0386) (w 0x3694371c35b1445 0x1e7e50f863d0cea 0x20ce308894b1b49 0x15bc41980f30f3d)) (q (w 0x20ce0798aec8f3f 0x20cc47c8a9507f9 0x20ce3cf85430a7e 0x164c33889b307f9) (w 0x1e7c29f85431066 0x6343a789848f3f 0x2d4c73487a09067 0x20cc5c88b768f43))) (q (q (w 0x4243cf843d031a 0xe9433184bf02ca 0xc7c09080610386 0x15bc24684788243) (w 0x2bac360852d0e6a 0x60225fc43d037a 0x1b8e31f856f0dc6 0x236418f863f1ab6)) (q (w 0x1e7e03081c30242 0x3b4c2fc88d90cd1 0xc7c0e183a50f3e 0x1422334c12100c2) (w 0x19740b38dab14f2 0x18f43ee8ced0426 0x287c24684cb098a 0x3b4c2fc86690ade)))) (q (q (q (w 0x236441e86f50f3e 0xe9433181c30242 0x1860308165063e 0x226c6cb86ef0209) (w 0x48646588af118e 0x2e44af80ff03a5 0x5960a4800f0016 0x4841d086770425)) (q (w 0x288c6768a2f0702 0x30342e986171b52 0x1b8c37a86830cfe 0x23342b784cb098a) (w 0x232450f8e690c7a 0x324518811d19fa 0x18f459480611dda 0x2324518856f143e))) (q (q (w 0x184776811d0192 0x17442b687568243 0x232437a812113b6 0x3bb40648a31023a) (w 0x2224466406180c2 0x294438489430b02 0x1aa4179830d110a 0x38643d08ce10fb6)) (q (w 0x39a40308da90bf2 0x2d4c31f88f50b8e 0x21aa064ce830702 0x4400685f70816) (w 0x39cc5b28d890026 0x165431f80c916c2 0x3265a98e6911ea 0x196208ec4a117c1))))) (q (q (q (q (w 0x70e30c81218cca 0x1e042cf87b90bc9 0x15ec3e187c10f6a 0x17e46d28dd1191a) (w 0x174c2d980610bda 0x27546de431f8386 0x368c0ea81fb074b 0x39bc1c083a107be)) (q (w 0x1ed42d0824f1caa 0x2e2425087c30e12 0x4400985b300c2 0x102e646857b001a) (w 0xf7c61f81e50211 0x167c314836507fe 0x1c243da8a530b42 0x39bc72a84a10f86))) (q (q (w 0x16cc030865d0c62 0x1ebc2058c8d0af6 0x174c0088013001a 0xe922b6c5ff06aa) (w 0x4741d2c1d503fa 0xc4c00a856d0702 0x346e887af0816 0x17fc03080130022)) (q (w 0xbcc0e185d306aa 0x2f02205c31f0c3a 0x197433a83a709e2 0x112437483fd0c7a) (w 0x15b60548b17090e 0x19d44ed89910239 0x174403083810cae 0x18f475d83fc8cc7)))) (q (q (q (w 0x19a4331865c8cd3 0x1874163831505e6 0x102c73282330ada 0x70c2e885d3063e) (w 0x75408e456d86aa 0x141407b816b0cc7 0x174c1c083a70276 0x19a6030861d05e6)) (q (w 0x18ac2bd83311149 0x77c7868c8b0c4e 0x3dc0e98a4102de 0x141424084d30202) (w 0x30ac41f41df8b32 0x26445208cb91022 0x48c0a580f901e2 0x199c1fe846f03be))) (q (q (w 0x197451186310c7a 0xfc16383550cd2 0x1f0c52985d10ba6 0x28fc08287c70d86) (w 0x70c18a830d0ada 0xc7c30e82f30816 0x15ec45540f180c2 0x77e2d1859f049e)) (q (w 0x322c0ef89611089 0x2e64403431f9322 0x229a205c8e9114a 0x77e2d1824f03be) (w 0x25e2078c6e701e1 0x1dc04c81e306ae 0xc7c4bc446f80c2 0x11bc79581e306ae)))))))) (q (q (q (q (q (q (w 0x1ed43618b270212 0x8d43e187c7162e 0x4141ff8b0709be 0x133c5be8aaf09fa) (w 0x8f42d980610cd6 0xff4309835b06ba 0x9bc1aa85d10bee 0x18fc32e839b0ba6)) (q (w 0x70c0788e671afe 0x8d6030811c83c7 0x2cc61c431f8f46 0x1ed40ef435798da) (w 0x12243e1840b07fe 0xd5c18c81050146 0x19d41798bc3063e 0x1b9c13781e30c3a))) (q (q (w 0x174c2d980611d82 0xe6c1c08e67047a 0x3c431f865d06b6 0x3241aa81c30ba2) (w 0x70e250870881e3 0x78e03081df87b6 0x12e418cc3bf1322 0x128218fc0f1097a)) (q (w 0x3a345b0435780c2 0x2644246877286bb 0x102e03084b9097a 0xe0420588e706b9) (w 0xc7e07884b9063e 0xd7603087c91041 0x70c1c0840b8ee6 0x8fc5b0863d0cba)))) (q (q (q (w 0x12e44c8848d00c2 0x1dcc6de446f897a 0x2644246806108de 0x602237c4bd0972) (w 0x12d45b08bc30c7a 0xc7c23780f30903 0x339c5b0431f81e2 0xc7e078831f0476)) (q (w 0x1972237ca3d0f31 0x32c227ec63f06b6 0x12342b487670d8a 0x18ae09185048adb) (w 0x13c4315856d08dd 0x2d8427e84810302 0x8f4120863f0212 0x12e44c88061063e))) (q (q (w 0x38a218fc0f1097a 0xefc0f1446f8b2a 0x12e41c0831889fb 0x11bc0c0865d097a) (w 0x1841ed43198a5a 0x3c418c831e8adb 0x2f0c6df87728633 0x33ba18fc0611b7a)) (q (w 0x4c0068015074a 0x7540f143a580c2 0x19a61df80c70c57 0xe9233bc0a91369) (w 0x75438286770466 0xd6c1d3866909fa 0x19dc1d343a58702 0x1752155c23d0556))))) (q (q (q (q (w 0x754155831f0746 0x1204296840b0a5a 0x185c1c083a50302 0x2ca432c865d15f2) (w 0xb4c250846f0e12 0x12e425e848d00c2 0xaae07984af096a 0x34b418fc0091771)) (q (w 0x196430b82ef1886 0xaac08280b308de 0x33b410d81d08557 0x2cc1778c9906ea) (w 0xcc004812c874b 0x53c5fa440b983a 0x290c65f44818016 0x3c0a98c7a89fb))) (q (q (w 0x1964205848109fa 0x27cc676821a8817 0x54c3dd89ff0f8a 0x2d841d2840b015e) (w 0x12bc25a84b9097a 0x185c594888701e6 0x19741d0839b0cb2 0x3c418c846f0556)) (q (w 0x7dc67740f18192 0xe960c18d268557 0x20740f684a114cd 0xe041d08ced0ffa) (w 0x17e432c865d0ba2 0x102e4438ed91b52 0x20d441d8f271a71 0x1f0c5cb87b514a6)))) (q (q (q (w 0x386446686a90af6 0x18f44688667143e 0x3b646d4840b0c62 0x232c4648061110e) (w 0x2502205c0c901e2 0x1206317863109a6 0x15ec3e18a530c52 0x232c46688d10662)) (q (w 0x324078840b1136 0x51c62c40c980c2 0x19a617d8b7289fb 0x264a33bca4d0cf1) (w 0x1aa633c811d149a 0x17aa371cc890f81 0x412377c221044a 0x18723abc12318b2))) (q (q (w 0x2b9433c479f897a 0x27145fe85708f73 0x1f162e5861e8f77 0x1b603684c301b9) (w 0x20d632c8dc90cc1 0x2ed2442c7850cf1 0x222617d89750122 0x248e1768d8505d5)) (q (w 0x15a2494c20713a9 0x27a44ed492f8952 0x125c2b549419c96 0x25862d987949297) (w 0x276c29f85c91969 0x264e13e8ba88b93 0x2cc62f858305dd 0x268610687ba8b07)))))) (q (q (q (q (w 0x1f1a1b2c3650841 0x159424449b39396 0x26d605184888acb 0x14aa3dcc43d0f71) (w 0x75439b49c7887a 0x25fe030897e93a7 0x3a427280490e2d 0x1d54228899f16b6)) (q (w 0x1f1c36181bd002e 0x253421181790f32 0xa6c53744e58ee6 0x6f41dd8047002e) (w 0x1bf43e386c30f32 0x2043a947178f82 0x1c243d88b0a8ea7 0x125424887209443))) (q (q (w 0x289e0308736892b 0x28b60f88a29878a 0xf5a517c15d0399 0x10f43a943d789a6) (w 0x1fa448788cf194e 0x28f60ed87c89463 0x1dea52cc2f30239 0x1f02530c14d02aa)) (q (w 0x29be5388a6780c2 0x1dc5244a798c52 0x221644285ea952f 0x237a4bfc79d12fd) (w 0x17c1764aa1831a 0x31b46018abd0c2e 0x1b3a56cc0a702a6 0x17e45224ae5966e)))) (q (q (w 0xf1453e4a45846e 0xcc45974a7d86ba 0xf9c2f288ba95d7 0xa7c6054aef87c6) (w 0x388c0de4af99222 0x4c41c183850786 0x292408e87370d8a 0x3252583c0610d9e)) (w 0xf043474b278246 0x2ca60dc8e0b0772 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,74962256289190918019350625),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(18,109962371203209),(26,7637699726526800527495),(30,596751179678757247349001887889),(48,129),(52,72845898136035275971076235),(54,72845344589573134576918664),(58,544755279439118145865691332752),(62,74961887142624318423302241),(73,74961887142613322904313953),(88,932345739924816007),(94,824246153520562329),(95,16616688715104353277841031299877453839),(99,7711495715519592603795),(100,16712081486),(102,9187582058721449509030),(105,435805674616520401644369838214),(113,11585379519488806297626),(117,6368958896100940936211556945182760),(118,13651108582381641228307),(119,111838108835827811588194388),(120,136905372590158),(121,2040037),(125,101167352152230),(129,1121528813869990061),(130,1425454),(132,1121528809910419486),(134,1121526065158389941),(135,212523165492200682788326650029407069528578917757329434),(137,1121530459916132503),(140,7859137233648148988040),(142,70372502667296),(144,16712048872),(150,932357286340444298),(154,123155906789409),(158,716156463526002802),(174,6715331001493094449206),(178,69520835510653945872801936),(180,2596428233943016878787256643747869),(185,16175079631),(191,13651113095330943262770),(192,9187577559522351915196),(204,10604478619),(205,1026944424327389391),(221,1288047087694594070),(222,1288047087694594062),(223,1288047087694561294),(224,1288046537603203086),(225,2629760),(228,933921),(239,70372771168288),(241,4026990624),(252,927820694115704847),(266,4543774787473436241304043255873672),(270,80273610948643),(273,203417369329699),(275,9150409306712719835270),(276,94018043199622),(277,14094573769),(278,124804368777350),(279,14905419600110310195234),(280,127007485673606),(281,95117554827398),(282,3758489632),(289,194621209362531),(298,10846928735012546469894),(299,10847144907794660253702),(300,10847144912192706764806),(302,1121523315976298665),(307,127008761045127),(308,8523224525001234464906),(309,8523413684433464967302),(310,1035937327380496551),(311,1035927981128999046),(312,1035927981531652230),(322,7822248250200070234248),(325,7637776301465502171283),(330,72846303851798961763590289),(337,10994736874783114616842),(339,11678351531),(340,11544125578),(341,576491541783322641),(348,136351656902713),(357,544755278406032920444406988938),(358,1121528813870096557),(366,11142090152090762821673),(382,113810125045895),(383,123616354638624696366809105),(388,2271877479334687806636249575604240),(396,1121528812259229774),(397,66524144861216),(398,131953275027600),(399,113812742193287),(402,247607957162471252242194317318),(407,64078972100324597892792456),(409,136904768299161),(411,282280554095039643588122443794),(413,12081062034),(414,12215279762),(415,1121528812326690992),(421,1035941174060400774),(424,126034796609696959604080660),(426,16175112400),(427,413),(428,1085468127255675049),(430,11806925099258993901600),(434,59822521210098784730594229708680224808),(441,85772108693537),(459,129361814882706616265998362),(466,11585037213481533038621),(491,136902687219769),(503,14794739153262386675778),(514,1468216364308684806),(515,1751956334972559366),(517,136905372393550),(518,1085481323139809415),(520,13490135175),(528,891425031574052344718489354278),(537,1049431081818857606),(538,927820694585819217),(540,16711614645),(543,2028466290842674116885172300431366),(546,12175328513094859710474),(547,12175328519691929477130),(549,15100797085),(552,4722803382066446860314),(557,12765628834750780792858),(561,1026942225236975816),(562,9150670554527931424966),(567,1121531013564604623),(571,12322906976431257542726),(572,1504246261309063182),(573,1504246261309030414),(574,1504245711217672206),(576,916150893595710863471868133426),(586,123314603015258981840576578),(592,3383424),(595,67707446533491137155129370),(600,13208692997979340939367),(607,557105359801759038414996586510),(608,1121530463070601422),(611,123708548309137),(615,1085481871218172070),(621,1522266157712302098),(622,13208544363248182157350),(626,21269676413707195406322895175452712989),(629,931043344366741608341088698420),(630,819742553489719320),(635,1171591),(638,1040432681274695833),(641,115462211027079),(645,130873009199294453656182826),(648,127008761110697),(655,136904701190297),(658,1558296054712647754),(659,1558296054712647711),(660,1558296054712582170),(661,1558295504352788506),(668,123314123386407213708361757),(669,16712007737),(672,1026944420837302417),(677,9187582058724603838664),(678,123160135016604),(679,11142518046831921004558),(680,1558298803491717149),(681,12987052816778052313120),(682,53330340937759),(683,86871888756769),(684,1855545172642095136),(685,7600707147085568532502),(688,1008919576832491553),(690,7674777888649905578151),(691,12987084341976316444704),(692,12987084341976316379168),(693,12987084341976047943712),(694,175925887434784),(700,1666456664415027250),(702,194620672491619),(703,194621209395299),(704,227),(705,74961997931187249117126794),(716,1736902),(726,57491443542417847953778846112267059206),(727,824246703410520199),(735,1010195646232350740450671951938),(736,13282160193960348811304),(737,13282196222757367775272),(738,6288294709540321106910483858055195),(740,8892371100401353334960),(746,123155504037921),(747,1085492868750647441),(748,1080992019110232232),(749,1117020816129196200),(750,1117024664621220008),(753,114363102224523),(761,32947139713123221101887532),(762,1639371844329504812),(765,106390194929469433955590176),(766,131957301805228),(768,1067478470241165512),(778,15906513073),(785,136904701657289),(789,10805018680),(796,33853944681719847509622818),(797,1675405039931916340),(801,136355885252788),(806,74962293182703809349656776),(807,1693423836756484184),(809,576527280542253112),(817,88519276429360),(820,38689795660247137419386912),(823,132506990575817),(827,3022976),(828,3473536),(835,14351864145614343323654),(836,8523332624589384106118),(837,14499438098204019736582),(838,297135835857880420980431011864),(839,14315123789751604543522),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,576491542320398358),(844,38690090848694061414940704),(845,750253929316182053738829234190),(846,3547451),(847,123155906379809),(848,125904685375521),(849,1013397337870090382),(850,3514641),(851,3547409),(852,38690090848689662831493152),(853,3186967),(854,14462490561363849658374),(856,3186971),(857,15975673097583686287386),(858,1035944476689416392),(859,3514653),(860,3547421),(861,3383583),(865,3514655),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,14499591248083033849922),(871,3539072),(872,94018647244934),(873,3186983),(875,2150183021712667094620374800023562),(877,69822218374790119299367046),(878,8486511180284925698087),(879,75264524664629065615638716),(880,62871780463815627174445190),(881,576524531696025650),(882,316946806048744545341571121166),(883,13960339591),(884,100615985512590),(885,3187043),(886,3383607),(887,199018785882147),(888,316941969755170293510409076768),(889,24181431311140196295327758),(890,132506453811360),(891,3547447),(892,13023977838920633810992),(893,123709823377561),(894,3416379),(896,1080992019109970070),(898,932333094467477639),(899,80273610948675),(901,1630362445917470767),(902,87971601719431),(903,123154966855713),(905,3547457),(906,3187015),(907,1427393350175690777634459941120333750793879570),(908,15089945614031377539106),(909,14647165200672710262850),(910,3252597),(911,14942313105852063088706),(912,15052993570294320398402),(913,3318091),(915,16616688715104353167133541411229655046),(916,3187019),(917,3318099),(918,282280554095039643588122443799),(919,3023183),(921,1040432130981970062),(922,3481935),(923,70372771102752),(926,716158662683549838),(928,3187027),(929,80273610948709),(930,123155906248737),(932,87971601793177),(934,3383643),(935,1292583126337929242),(936,2271899778879121177433771616649222),(937,24181431311140196295327761),(938,3514715),(939,1040432681273638935),(940,247616118703174372530829410332),(942,711649014735487006),(944,30226244894692669781499910),(945,720662262310920328),(946,1035908187906162790),(948,80273610948722),(951,8264866511983597060112),(952,936862533691949198),(953,576514084792041504),(954,5829873719072537124887),(955,1049465170840576134),(956,1892553),(957,1080944184179867760),(960,3416427),(961,1085492869623161044),(962,3481963),(963,1666395641519423511),(966,1085468127255666827),(968,104579684166843116713918490),(970,1657386792259280913),(971,103915594293390),(972,576478346570055702),(974,86871888314401),(975,1085497266461343889),(976,1121528814205984993),(977,86871888822305),(979,1116972981198831736),(983,80273610948714),(985,3449209),(986,3449191),(987,123709018448075),(988,4722852930459380867114),(989,1085492869622661277),(990,1736775),(991,716158662750707862),(992,3408000),(993,3440768),(994,1085494517749383337),(995,3506304),(996,1441222253261094941),(1001,48362899556349870024474730),(1002,13761568335255637671942),(1018,684627416971264024),(1034,4722848418613416312911),(1035,1121528813870399654),(1049,3357676757268660740110),(1050,1121523862779265176),(1063,125359426871503),(1064,132506990485703),(1066,819735405792378934),(1068,132505983885488),(1070,927821796849270862),(1072,80273610948698),(1074,1008886590141939808),(1076,544757697290793403921059741836),(1077,7822338331537795268742),(1079,1441249196128043040),(1081,2454431560583041301546289728946210),(1083,4722830383870988599310),(1085,11806492734449621663761),(1087,38689795678261536197312544),(1088,136904298660000),(1090,576519582752784426),(1091,136905372393641),(1092,34155069241904340769439775),(1093,70372771053594),(1094,79172421369905),(1095,316946806048821128527683649568),(1096,1040440377453437071),(1097,824246703410585742),(1099,136901480038553),(1146,16711999657),(1165,13429720619804533293099),(1166,95667176218673),(1167,12322934001327489499206),(1168,196819561537603),(1169,8486322025807343861928),(1170,113813011112078),(1171,1116971880479072305),(1172,1026944423991435417),(1173,1121530463741853896),(1174,2629919),(1175,106390195001530327400448017),(1176,9150621011627119288416),(1177,9150621011629736509529),(1178,126454307012669),(1179,1080977166776877137),(1180,1288079523354763286),(1181,10552654589738923859990),(1182,38687692479194765440761870),(1183,3088705),(1184,125359426314385),(1185,3383599),(1186,1585320401054597151),(1187,1085494518957547718),(1188,126450682552347),(1189,106390195001530327132397600),(1190,576514084792107040),(1191,614090802635468669987398058016),(1192,576514084523606048),(1193,15101198369),(1194,8855148803293056737310),(1195,788217906391629963),(1196,2028448957264014187371642338213922),(1197,3481959),(1198,4722884455657577693222),(1199,8486326530506415587462),(1200,1657452763560927249),(1201,614087779472468488516239564897),(1202,100615380738099),(1203,1117024664487215311),(1204,136905305669845),(1205,1666395090623021111),(1206,4722875446807444709393),(1207,1026937277300465809),(1208,11142297321521979711530),(1209,269902968788123804504984715298),(1210,1441214006924009504),(1211,1080949679992873053),(1212,702631912761712654),(1213,2482463),(1214,131951865233469),(1215,1441238752646873144),(1216,108205613165563492789141574),(1217,13288808583),(1218,1288079523354763278),(1219,1288082825849069582),(1220,86446460955412530855272480),(1221,132502963167313),(1222,8412728729037641613469),(1223,1360145914559586318),(1224,123155906691105),(1225,2271889873848535090615370587144226),(1226,124523824041332732282142752),(1227,113812808974426),(1228,1013423728900579470),(1229,1013406134097330321),(1230,1396182408629731366),(1231,1558296054712647709),(1232,1085492869622636697),(1233,14027399318),(1234,8892357580805170086086),(1235,72846267160992591470190726),(1236,14508844018487257410519054),(1237,2629947),(1238,1085497268139466959),(1239,1044962122311065775),(1240,132506252337312),(1241,2744448),(1242,936862535235395729),(1243,7626800096939074717809861051875424),(1244,932341340871843994),(1245,123705729695897),(1246,55011991514685236757053486),(1247,3514721),(1248,2892097),(1249,4722848418062922276878),(1250,132506252288160),(1251,12765628834200420999194),(1252,1121531013564309649),(1253,3514703),(1254,32342123342444149682331662),(1255,3449143),(1256,2892123),(1257,88519276462128),(1258,125359426756768),(1259,127007553347786),(1260,9187564026180326891665),(1261,125359426871496),(1262,716150961873731630),(1263,15503843494),(1264,3481903),(1265,96217938993297),(1266,67705712620638843091812430),(1267,8264857495984155508782),(1268,123708548259985),(1269,932353985255563403),(1270,1441222252724199441),(1271,1292563332980850710),(1272,2547999),(1273,69519986919886462005698694),(1274,13208413748962376736809),(1275,2482304),(1276,4722830383871055749134),(1277,3547439),(1278,1040432131183337622),(1279,8486326528305781686415),(1280,1117015865104793657),(1281,932333094467510411),(1282,932341891634380959),(1283,14315123807345938333762),(1284,720663361889706131),(1285,1040455770549117063),(1286,3579082729847909646368),(1287,824241204979908742),(1288,788217356300238987),(1289,932341340804694166),(1290,38687840053155601924227086),(1291,3383631),(1292,13577312604388730871887),(1293,8302030243598126940214),(1294,3416411),(1295,1085492869623152852),(1296,124528251687765581851000857),(1297,136905372737720),(1298,10469916733),(1299,4026925088),(1300,3221487645),(1301,136355549806721),(1302,3221463057),(1303,55012028466727876987764790),(1304,4868288379698048492118953758547994),(1305,13208413754460270542886),(1306,711631969956159518),(1307,86868331618334),(1308,1008869545362612320),(1309,16443138194),(1310,1441222253261086749),(1311,126456119541907),(1312,923333041904107668),(1313,14295687315),(1314,1117025214175510701),(1315,1040432681274704047),(1316,576478346570022926),(1317,16711983288),(1318,3481969),(1319,1080987070167130256),(1320,11806492698715896414225),(1321,3449203),(1322,87421711761561),(1323,136351858475181),(1324,97315369451552),(1325,75264487496387251636666507),(1326,1035927975893524519),(1327,113813010628743),(1328,1080964526017429616),(1329,576527279736946744),(1330,100957333674368742474727496),(1331,416),(1332,571983612963129092403357810714),(1333,116010826260627),(1334,8412728722437417648273),(1335,371),(1336,3416435),(1337,1360145914492403726),(1338,136346555850807),(1339,1085463728604979342),(1340,63779392733234),(1341,136349642858551),(1342,554644289248842420515879755802),(1343,7637740263871517638790),(1344,576511335945879578),(1345,10067009607),(1346,29922832695026112912244742),(1347,1414193508939915290),(1348,584376614251204040031361687691),(1349,116009685147786),(1350,72846488503903778604712080),(1351,11806492734450561318944),(1352,111830102944390724457275474),(1353,1441205211099496473),(1354,1121528814205796553),(1355,644085117605896214),(1356,13355929156955451023407),(1357,75264524642109965081100456),(1358,72846045714492562034884760),(1359,927828394320977935),(1360,131948911779867),(1361,576519580202450991),(1362,1085497268072161425),(1363,111225898279992691517685777),(1364,11806492730052850417711),(1365,11585266932798737317938),(1366,70372771119130),(1367,132506252443855),(1368,14295441555),(1369,96723215973969597569564704),(1370,131953073455153),(1371,131951059410991),(1372,101167351906355),(1373,13893181590),(1374,127007486197902),(1375,109412029908202684592807978),(1376,1040432681274703918),(1377,788223402808057895),(1378,11208409223),(1379,1368199),(1380,1080963428250878096),(1381,74962293209726508034818248),(1382,103915929870492),(1383,1013430876397363357),(1384,116008946983050),(1385,4722722293080878473238),(1386,136351858401432),(1387,21270102386405180730532719012201644064),(1388,596756922740496699993739157643),(1389,16711614569),(1390,16710967353),(1391,83568923975735),(1392,71947061667895795938931637699494535182),(1393,111230030769542853118722102),(1394,576490992228941846),(1395,932356186829086879),(1396,1040428282691068039),(1397,576523977913352218),(1398,1085492869623087313),(1399,24294293571),(1400,1035949424625959112),(1401,1288072926217846801),(1402,101167352152214),(1403,12987016787981636993041),(1404,576523427687817254),(1405,828762948898070675),(1406,510079054511412088701194592278),(1407,15503868111),(1408,34156102417216046910119953),(1409,1622099),(1410,8855473083357954695207),(1411,247607957162457735945217368078),(1412,1121528813870252208),(1413,931027632500442595834974175257),(1414,104576031414278396255133725),(1415,69823878608786598065922194),(1416,1288047087694618646),(1417,96768768704678),(1418,127007687565462),(1419,114363102093451),(1420,900821639964467334),(1421,788217356233130129),(1422,13892763783),(1423,6752310067928769839134),(1424,114363101986891),(1425,132506990485680),(1426,15101296721),(1427,15503843351),(1428,3501353120083322830167553500424944548759855114),(1429,87421510402081),(1430,1612416766616289350),(1431,70372099964954),(1432,1720455),(1433,114363102478471),(1434,1013397337668788374),(1436,126457931743432),(1439,13577312604388260962351),(1440,8486331036855224877224),(1443,15906644173),(1444,1085497267669303441),(1445,13208413754460270772294),(1446,1117015863494377505),(1447,1008906382692761633),(1448,67706302975003145121497238),(1449,136905574195431),(1450,74960116147105199498666038),(1451,11585037213480861949983),(1452,1080992019110232231),(1453,1558296054712582175),(1454,500915750973232424705161973518060919259202),(1455,96768767647759),(1456,1085492868750647503),(1457,9003002017000365203609),(1459,4722722284834474082321),(1460,1228883),(1461,10551893412126692425745),(1463,12323141198251194712143),(1464,11806425144171730042905),(1465,38689795660247137419395104),(1468,126458669940936),(1469,1040456873349456029),(1470,114363102494918),(1471,6752310067930112245898),(1472,1085491220019650705),(1473,1085463728873529489),(1474,2312442300053332916468614301057042),(1475,1504253408134668358),(1477,4462655056206179551408873255616652),(1478,13289054367),(1482,8892393620597372199057),(1483,576524531696156754),(1484,53330005327897),(1485,1288059732078338073),(1486,720663361889706126),(1487,1504246261308645390),(1488,53199119357155448965939336),(1489,70371965665309),(1490,1666466560019808338),(1493,1695945),(1494,100952906816085069752877070),(1495,495231632500649524884388577414),(1496,901329760518984575619112189995),(1497,123705729687694),(1499,436899197539975197),(1500,113812742193290),(1501,819754099772031030),(1502,15089733908563597942790),(1504,14094164121),(1505,125359158263965),(1506,15638102217),(1507,1639371844329496620),(1508,87971601817747),(1509,1288115257482665998),(1510,122105197364106410166902818),(1511,13289054361),(1512,4722911480553876881456),(1513,544988887132012576),(1514,1228871),(1515,1630361895557636173),(1516,297137347494716231541116469282),(1517,14315123789751940145186),(1518,127008761258150),(1519,15503376519),(1521,828762947421692051),(1522,1712329),(1523,679959),(1524,1666466566462398514),(1525,15503450247),(1526,1666395641519685651),(1527,544988887400448032),(1528,91279803055165100075122735),(1529,8560329705972183711912),(1530,100616455241874),(1531,127005875232903),(1532,15503794326),(1533,9187564032779745624237),(1534,1026944424931295389),(1535,15503646855),(1536,136904701304985),(1537,127558852821199),(1538,136904768413877),(1539,4722803382066648186909),(1540,10671562835),(1541,576487143736950822),(1542,16712007893),(1543,136904701305001),(1544,3288653839),(1545,15101173963),(1546,1441222253059768345),(1547,14905419600110645796898),(1548,932341891634348177),(1549,9187564041576040202424),(1550,9187564044322335940742),(1551,112443752355270242096283730),(1552,1121531012692148424),(1553,1035914782559707169),(1554,96768768434215),(1555,1121528813870399695),(1556,1630361895557480459),(1557,6509953053),(1558,8707903655265405886652),(1559,544997681010171936),(1560,1085463728873414798),(1561,1085463729074946190),(1562,932356186829086859),(1563,8486322025257252274310),(1564,96218408665226),(1565,1044962122311000233),(1566,1013397337870123150),(1567,936862535235526815),(1568,8117414157133615882380),(1569,1049465169229701254),(1570,1040428282691272873),(1571,1085497266528559277),(1572,10551947455322220896270),(1573,1896072624640639014),(1574,136904768422005),(1575,13288923274),(1576,9150670557827942441133),(1577,4722636725238385344538),(1578,62126433886240),(1579,98416425255046),(1580,1040432681274695830),(1581,8486322025256245641350),(1582,1121496924475826326),(1584,10403102867),(1585,96218408771726),(1586,576523978249003034),(1587,83569394008097),(1588,788210208669253766),(1589,13892837511),(1590,936862534161784971),(1591,87421308977176),(1592,127008761307302),(1594,8523413689381267292294),(1595,7859263322892843270280),(1596,12013715603),(1597,8486326528305781686406),(1598,1360149213027319846),(1599,34154183757651457591156758),(1600,2089335797133173826439968242941962),(1601,8486326528305781694598),(1603,1080950782457413659),(1605,10552249258074939187232),(1606,98967590600818),(1607,1396179110161997862),(1608,15369625702),(1609,788217906391597191),(1610,15503843478),(1611,788217906391621767),(1612,8412526042313250930856),(1613,14832787602),(1614,810742502202261534),(1615,4722911480553876947000),(1616,12416573609),(1617,87421443252359),(1618,1117025214175502509),(1619,1080977169931051089),(1620,129757137567861),(1621,9150287705671201398812),(1622,1116976276981891161),(1624,1288115257482666006),(1625,74962293182692812152701078),(1627,824254949143756935),(1628,10552186154348875866134),(1629,6457076578413041164321),(1631,824246152782233734),(1633,824246152782291087),(1634,109412078534791),(1635,510083890325488161882828259462),(1636,8486321992267675230262),(1637,945855987910377618),(1638,6457072074813548388382),(1639,1026944424327389329),(1640,96768768532615),(1641,1008923428546789520),(1642,12987016787981905813536),(1643,12282282134),(1644,13577348635934797389872),(1645,13577348635934797389871),(1646,8892141388778314014750),(1647,7416311777694326096017),(1648,1121528814205984944),(1649,1896078671618916402),(1650,10552465377525772836886),(1652,1013423729169260689),(1653,1044936279223894046),(1654,1099008064873668765),(1655,576491541783379985),(1656,1117024664621293736),(1657,5829855740962542395422),(1658,16443138198),(1660,1080981022584717456),(1661,136901480063142),(1663,128108541395150),(1664,96768768655499),(1665,792729752825061391),(1667,117108659921045),(1669,74962256293718159898493070),(1670,6457076581161753460870),(1671,113812943519882),(1673,8855364996965891448886),(1674,7600878300365559554063),(1675,716156463526002742),(1676,14832787611),(1678,4722875442959758254112),(1679,131957301805227),(1680,1582191371073917348503010435743750),(1682,752189109372567687),(1684,13208386729564038815782),(1685,153825742750172195952898288667683769876514),(1686,128106460790951),(1687,7600761199081552486428),(1688,130303940485286),(1689,15906463915),(1690,68915560944106289157628051),(1693,16175112368),(1694,576510782230224918),(1695,614091105974070521880817033383),(1696,101167351988383),(1697,824246703410618515),(1698,96768768565387),(1699,9150666051479267508390),(1700,123709890822258),(1701,828762947488833683),(1702,720663362090942603),(1703,788217906391654539),(1704,8855450582408893153424),(1705,936862535235526801),(1706,123709018407026),(1707,14462490573459618586630),(1708,1121530463808970936),(1710,1085481323139948679),(1711,6789226074074862731402),(1712,7637780809464249835658),(1713,8265069165717538734161),(1714,932341339932188702),(1715,6789226069126523469958),(1716,828760198038306870),(1717,1121523862846480534),(1718,824245603361079320),(1719,1117019159076413545),(1720,8412526041763293757582),(1722,1040432681274695839),(1723,13355924648408021327914),(1724,824254949747802251),(1725,136355884990614),(1726,62266173752288553118916752),(1727,128103306305670),(1728,62871780364736984255660168),(1729,101167352135833),(1731,927820695726317583),(1732,124806650757288),(1733,1026919682631073959),(1734,927820695726858321),(1735,7859263338288086687922),(1736,108203325485551235583762502),(1737,13872496542763753201720),(1738,101167352160403),(1739,8597218666330316988586),(1740,792726998207307791),(1741,2028374673607142817089751238328326),(1742,1040432681274720431),(1743,111831468007961276484829214),(1744,1396179110161997846),(1747,1026919682631098536),(1748,927840490828922958),(1749,10469236763),(1750,10551893412126692392977),(1751,1035891143395270746),(1752,1008919573410086987),(1753,125359426699424),(1754,100059182391339),(1755,127007485714570),(1756,8264825958693344084000),(1757,8264843986837359870045),(1758,1008905284121591904),(1760,66496823744058005491163275),(1761,792729753228730503),(1762,86871888322587),(1763,123314123386405014953541657),(1765,94906432701313936800473115),(1766,810742502202146832),(1767,824246703410528401),(1768,1035926881885814886),(1769,1630433370859986986),(1770,9150620988537844391975),(1771,1504311682318065678),(1772,316941969755170280864213106705),(1773,11806492730052850343968),(1774,11806492700915456532505),(1776,8265069139324829949967),(1777,1121520014622711961),(1779,123709018071193),(1780,6936696433977169379421),(1781,96722588789161495926112288),(1782,936862535235281035),(1783,511805949951477854229682835761996606349346),(1784,411078048925814595148352666896638757109794),(1785,10847144907794660253719),(1786,720663362091032723),(1787,788217906391629969),(1788,2069053383298060412922936460328966),(1789,896302744545095595916033155121),(1790,1914089222441812010),(1791,932341891634380939),(1792,87421711687819),(1793,14351864145615215878150),(1794,123708950970513),(1795,1085491219147251865),(1796,5829828728713110102049),(1797,117570471175457090184601610),(1798,18777373921608059924081185396179214370),(1799,124524082295749764014538784),(1800,1026944424864284879),(1801,1026944420635943057),(1802,112443752355270242096021554),(1803,10884029392041627942946),(1805,1445718706331508762),(1806,4722722284834474115089),(1807,13893034119),(1809,2028404384168011861222356397809670),(1810,132506251952273),(1813,503637843795665278203456558679590902759458),(1814,549957784193497929607120731413282958934050),(1815,122406174417886809864421391),(1816,1085491220019667089),(1817,1085495068646301872),(1818,14508844018487257410486286),(1819,11806461172968749006865),(1820,1414189110893363247),(1821,1085494517279621265),(1822,1837530227933798444),(1823,123324084731801904668377138),(1824,123324084731801904668377107),(1825,103916131229862),(1826,10551947481161817915423),(1827,2028404384168196360188290884845583),(1828,101167352111273),(1829,123709823328401),(1830,1116992773615460380),(1831,12322785372643577421855),(1832,797233352922775664),(1835,79172488536113),(1836,1288047087694618638),(1837,11806492698165737947153),(1838,117269494108169190139822114),(1839,1012654900665982928595003195398),(1841,100617193644201),(1843,16711590041),(1844,136905372786901),(1845,1116992772810154000),(1846,792356585258722914493660520480),(1847,828762946549137542),(1848,8265136755452319170704),(1849,1121528813870252205),(1851,411078048925822023393198867443441444667426),(1852,1072111387911986396603986739214),(1853,9187559539074044993686),(1854,48362899556348220757033074),(1855,71947061667895796197190565478015320078),(1856,716152614832693362),(1857,136905372786872),(1858,936859786455957582),(1859,2351232),(1860,8892118868581959327883),(1861,66498483964537087903039633),(1862,16711852216),(1863,4787193422950786419168146399404172),(1864,576519579531337754),(1865,55617266144289887205113992),(1866,3948013085180605751313),(1867,62871780292669494613074056),(1868,136351119769643),(1869,136905372278937),(1870,1085491215926010001),(1871,85771571142672),(1872,6789217058629136621718),(1874,120960238633056),(1875,990854597768257615),(1876,1040455772025577647),(1877,85771571437601),(1878,72543814259587258091184289),(1879,8154420235271450837128),(1880,1085462078800461854),(1881,1117005969499996217),(1882,9150404814659709632569),(1883,1360182748199043086),(1886,27203930336646697224339496),(1887,594245071879327059109264850984),(1889,14942272563556993163270),(1890,1121528813870252237),(1891,1026919682966642856),(1892,108203104088588605979025455),(1893,136347495292971),(1894,131948911910955),(1896,86871619936289),(1897,98967590600794),(1900,16711606453),(1902,22290587508572581914658436784565139894686962016330),(1903,9150404794860177719312),(1904,927820695726727249),(1905,10552618535647231336462),(1907,8486452642841458229398),(1908,16443564239),(1909,113254932406299),(1911,123709823361169),(1912,15100780689),(1913,125359426363537),(1915,7859263336086982803592),(1916,824246703410618513),(1918,111230326070596805665177648),(1919,1067478468093370536),(1920,132505111232685),(1923,8523224525001301680266),(1924,67705712670180088998838368),(1925,10551947454772330766350),(1928,126454307012635),(1929,74962256293718160435437736),(1930,59485062437019639940388342522091995207),(1932,9150593952648576835612),(1934,1414163271698866205),(1935,1040445326933450891),(1937,11585361481452877111327),(1938,10604478491),(1943,6752224489640446550161),(1946,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6434b8e031cb9 0x1b3c34e83251652 0x21c046832580c2 0xf7c58383c3070a) (w 0x184250870907ba 0xdac1d683da9653 0x2cde030827504f6 0x337a59dc12b1a79)) (q (w 0x8342b84b3d8416 0x151c10685729687 0x2d96048847c968b 0x2db61bd83231559) (w 0x1f3a5bacc4b0f85 0x20fa5bbc849154e 0x2e26768880103c2 0x3bba51cca3911d1))) (q (q (w 0x25a40cd4b8f97fa 0x29260308a489723 0x1f1a0bfc17f11b9 0x315444a4b9380c2) (w 0x13825d3c1c9122a 0x2ed632e8ba989e6 0x239a5dfc06115a5 0x358c47646a18d42)) (q (w 0x1e6441f4be1994e 0x211451b8a789897 0x1940694a379096 0xbec08e40658012) (w 0x23ac21e86f281a7 0x317e743898494f3 0x183a5b6c12316d9 0x373a639c06105f6)))) (q (q (q (w 0x126c23d4c858412 0x329e2128bd89913 0x1982657c20f1c09 0x3e40e84cb58742) (w 0x2c5a65ec0b31372 0x2c4a58bcd4501a2 0x122264ccc9904b6 0x6aa230c48b08c2)) (q (w 0x2db43cc4cc182ea 0x337e2d38b5896db 0xdda2e9c5d30c3d 0x97e0a1825f073a) (w 0x3bfa078c47101e1 0x37b437043778b26 0x1b8617d8ecc873b 0x3cba57dc39915f5))) (q (q (w 0x1a0c6ed4ce7832a 0xa5618b829499ef 0x3a22567c547159d 0x1a044974cfd854a) (w 0x252e340894a925f 0x383a049c67d0125 0x8447024d058d02 0x19fe33f887a9a13)) (q (w 0x2b2a032c23700c9 0x1a04447487b86aa 0x19f633e8962911f 0x2bc24b1c00b13e5) (w 0x88436b49f387e6 0x264e2c489928daf 0x2dca1cec0090739 0x19ec5e84acb8d06))))) (q (q (q (q (w 0xf61f9803c95e3 0x1a625b9c6831bd5 0x8843a846998d0a 0x246e15a891a8ea3) (w 0x5a2334c6830cd1 0x1841ee416983ea 0x24e322809297a3 0x19f233dc67b193d)) (q (w 0x1a0468e467d8c8a 0xf6264803c8d03 0x5a264fc1471cf5 0xe2441b41698d0a) (w 0x104c0048c4e8d0b 0x121a688cc7518e2 0x2082300c9250c02 0x14d438f49258306))) (q (q (w 0x5d46f445358a6e 0x337a68dc52b0a4a 0x20c3f44cdf8856 0x36c40c687529a3b) (w 0x1f7a3a9c47111aa 0x28e45ba4d2385f2 0x1f7a5bac8e911de 0x53411947538ea6)) (q (w 0x4ac44e4d2782aa 0x13c0d94d378ffe 0x141a0ccc19f0332 0x141e20b85b1005e) (w 0x311661d828d1889 0x271a69cceeb1075 0x2cec4004d5b831a 0x358e41f88d5113e)))) (q (q (q (w 0x23aa0cfc055033d 0x1d4e41f88c50ea6 0x35ce005800f016d 0x1dca6c2ce870379) (w 0x4d20f3c1e70932 0x26da6d1c1d5035e 0x28ac47688f11262 0x1a16342884c936f)) (q (w 0x28ae4548389122d 0x2312272c53309c9 0x29e641f88d514f2 0x234c4788681122d) (w 0x212418387ce9b4b 0x372610587629b7f 0x20fa6edc3070e6d 0x67c0d84ddf9bc2))) (q (q (w 0x6640d64de1809a 0x264e43989928333 0xf7a6f2c2f90fb9 0x1c8411787190722) (w 0x178a6f4c68d0e3e 0x7c43ef4deb8972 0x174a702ceab1042 0x2ad439b45d38622)) (q (w 0x12c15786d69c1f 0x2132025c3b9076e 0x54c70cc7f1072a 0x38861c0837b1b06) (w 0x2aaa6b6c1531ad9 0x43a555c811078a 0xf0c285410f8846 0x186214cc2f50532)))))) (q (q (q (q (q (w 0x28745334e278cd6 0x394e6df87369c53 0x176272ac84313b5 0x17f22ecc42f0c2e) (w 0x2e3c1e645fd968e 0x195c33a835b0642 0xc821e6c28d0b22 0x15bc1468591199e)) (q (w 0x16444ed83cd1d1a 0x230a1e6c5cd0b8e 0x235c41e889d1652 0x3a7a5a3c85f1162) (w 0x1846328c5f0102 0x1f5c58088a6971f 0x1faa580c8a91032 0x37145c78c5f0102))) (q (q (w 0x2042580cb0100c2 0x20725c7c0611746 0x2d1c5c78b011746 0x13f42ec4b0180c2) (w 0x84c5808cb50742 0xc740ea823705e6 0x1ad459c4b4781a2 0x99406689ae971f)) (q (w 0x12b41f88581171e 0xc7411e83f70c86 0x35cc5d48cca819b 0x34b42cc4ba385e2) (w 0x33441a8ba31cbb 0xafc11b8b47041a 0x12b411e83f70c86 0x1fa2066c0d1063a)))) (q (q (q (w 0x2934307882b145a 0x20d42d980610cf2 0x176432b8d74968f 0x26bc5c745d9846e) (w 0x112c37d8b470bb2 0x8dc179831d019a 0x15c4068848d0b02 0x19d41fb864307e2)) (q (w 0xb242b784ad047a 0x273441e40cd858a 0x308467845d9908e 0x2d1e11f8237085e) (w 0x15c40688c2d19f1 0x2e8e16282c90ade 0x1404598847f186d 0x33e433a84f3057e))) (q (q (w 0xb242b7857101a2 0x34418e8ba3058a 0x244a15fc56f0ae2 0x2c02547c8a7151e) (w 0x19841d3820d040e 0xbcc15f86430336 0x75411f8237047a 0x3345a3857101a2)) (q (w 0xb1416486750ade 0x8fc5f283fc857f 0x23046958912874f 0x16d42dc85b710fa) (w 0x16de307860d0b12 0xe54415820d1015 0x2e8e3f48917145a 0x243434a85ef0b7d))))) (q (q (q (q (w 0x9fc45c886d120e 0x183c30685b70b12 0x8d439b83491746 0x138c6068679149a) (w 0x18418e89af074e 0xbcc0668b47057e 0x12342c08675055a 0x15bc2b880d103aa)) (q (w 0xb82066c2c50592 0x48c0a98a9f0d36 0x2fcc1ff82451af6 0x41459c85a90b56) (w 0x131425c84f3181a 0x33450f8617061a 0x8fc11b823d05e6 0x75424685810cea))) (q (q (w 0xb242b7857101a2 0x2f144ed40cd858a 0xafe066853f047e 0x15d418ec1d50469) (w 0x19844ed84290702 0x8fc17982bf0b32 0x15d215fc0cd0a7e 0x14244ed84290cc6)) (q (w 0x18456a8a57028e 0x3341798381047e 0xa1458043a7857e 0x2aca109c1d50426) (w 0x84c18589411682 0xe9c2a3823705e6 0x10ac713842d1756 0x2f942ba81d50b32)))) (q (q (q (w 0x276c3bc86cf0e26 0x14fc15f8061047e 0x2bd2109c23d019a 0x84c6f38ab302a6) (w 0x15d40ea86cf0e26 0x276c1d382f317ca 0x33415f8061047e 0x10f423c4213847a)) (q (w 0x151c41289da850b 0x10b61e2881c874f 0x1f5a262c29f1115 0x63444e45b783ca) (w 0x24543ca87ea8b7f 0x1a6e0308e528cc7 0x295e42481db1055 0x2c1a559c2fb0c19))) (q (q (w 0xbac17882f300ee 0xdc414b8105048a 0x1bf44e783bd16ae 0x206c65886bd0d7e) (w 0x36ac40f88131046 0x20b419888291022 0x1b9c34489d68d7b 0x1afe78a859e8d13)) (q (w 0xacc07083451709 0x6940d183db07ba 0x222a070c6b90e26 0x10d20d1c183078a) (w 0x25344a88d2f0a66 0xace1ca87ee834b 0x16821a2c41f0e41 0x2c2213fc27f04ee))))))) (q (q (q (q (q (q (w 0xcfa21acce108d2 0x200219fc3fd16c2 0x20822d0c7ef03ea 0x1ae62d081fb03da) (w 0xc7a373ccc9114d 0x2cc1788c370066 0x2bd614f8970863f 0x2e0c64b81370da1)) (q (w 0xdba368cb1b1bee 0x12e455b4b018572 0xa4c2194b478976 0x1fa40f288488527) (w 0x16de2db88368867 0xbba5c2c19714a9 0x19dc3074ba39a7e 0x2f1603f8ae08cef))) (q (q (w 0x2fce45f884b0fd6 0x4725e2c2f91789 0x308c4984c0d956a 0x18417d867715e2) (w 0x7a44764c21969a 0x1b3a610cc211092 0x2c65b4c2d978a 0x33261078540996f)) (q (w 0x1e643618dab1972 0x28b2678c0611726 0xe647494cf9860e 0x34be5b084649a57) (w 0x1c4168846d035d 0x2c600480b088db 0x2692447c2fb111d 0x140460d84f30892)))) (q (q (q (w 0x9b428449a59496 0x39540ed882484db 0x27a42ba857114da 0x4d43d1855703aa) (w 0x306e3d1814703b7 0x2f4a564c2391591 0x351a729c2fb0d52 0x32da148c5ab0522)) (q (w 0x39e43674e618286 0x65c04a81ca9ccb 0x65c0ca87a69ceb 0x362c6c488169cf7) (w 0x31c430b85649b13 0x2ce22b2c4131806 0x34340e8422b8456 0x185e05082011c02))) (q (q (w 0x20a24e8c9d10a49 0x80c6a145518aa2 0x3a1e1048df69a1b 0x21c2397c72f154d) (w 0x89611082251aee 0x31c420982e71771 0x1be637c8568954f 0x3a2609181751655)) (q (w 0x3882749c0a105d9 0x1e9c0a481df18f2 0xbac1768263014e 0xa5c17983b100c2) (w 0x23c274fce99109a 0x7c23d8499166a 0xae41c1822f0d22 0x22b448188c110fa))))) (q (q (q (q (w 0xdc413d80e50246 0xbac6cc824506d6 0xbcc50288d302ea 0x1cd436786f7115a) (w 0xa5c7494b358cf2 0x274c6fb4e93909a 0x5d43f68e9305e6 0x18474c884d0762)) (q (w 0x7f461e88f093a7 0x3a4e5168737105e 0x2cac0fb8137101d 0x2b405387a70e6e) (w 0x21341798e939d26 0x1e9c0a48b2a9d47 0x2cd401580a71d3e 0x3a8c74982eb05da))) (q (q (w 0xa5c426806113a6 0x244c14d8e990542 0xae1d883b302ea 0x6fc0dd807b1c05) (w 0x794183811c93a7 0x27dc16f4b3580c2 0x151c2b849f79b0e 0x363404082849d27)) (q (w 0x80c107884b0fd6 0x1843e389cb1d26 0x3a7e48a847111c2 0x1c347008bc90ed1) (w 0x395e1078e569d47 0x1da2711cc151c45 0x17a2755c0ad014e 0x123c4c94b219642)))) (q (q (q (w 0xd3c15b84ef084a 0x4743298a6312a2 0x22fc43c81df1b72 0xe540fd855d00c2) (w 0x3aa4c9c80d0a2e 0x124c4a84eb9879e 0x305c34a871f1b8e 0x77c17a82f70782)) (q (w 0x3aee1c381fb1732 0x212c3c280a31641 0x244414f8b3b0cf2 0x245425e879f0bda) (w 0x18444a838701a6 0x2c841798b989643 0x14bc2988ebb11a2 0x225447f88bf10f2))) (q (q (w 0xdaa590c06103f6 0x242c34a824f0686 0xbd417b8b090e42 0x273c246848f05e6) (w 0x77c48c850f0a2a 0x25343e187731732 0x23fc45f88791326 0x22541c380d3122a)) (q (w 0x3aee030880d03f6 0x15746dc80c91231 0x22541c380d3122a 0x2c8475d806103f6) (w 0x2462590c80d11c2 0x1ecc3848b0b0816 0x18425e87c30942 0x1a52585c47103f6)))))) (q (q (q (q (q (w 0x14c425187210786 0x25441c8838d0a5e 0x24540698c55129a 0x23fc45f88791616) (w 0x23840fd8061112a 0x34141e18de89617 0x3154250838d0e12 0x22fc43c82fb01a6)) (q (w 0x7ec030889511fe 0x341628b85150a1e 0x2464682840b1229 0x20342388b0b0a2e) (w 0x602585cb211156 0x175c3b9863d0a5a 0xbcc1df8f01091a 0xe7c1ef8a93191a))) (q (q (w 0x7ec48083810736 0x60603084a10e12 0x60464681031681 0x23442ff89931232) (w 0x203459088ab1616 0x60644389188207 0x24640c08ed90205 0x2c2c46885ff1326)) (q (w 0x40e1798b211156 0x254429784930e41 0x26fc2fd8dc7129a 0xf0c39b41818f8e) (w 0x264e030889505ea 0x1a541c6810307bd 0x604250870910f2 0x1844c988bf11fe)))) (q (q (q (w 0x7ec58588d111c2 0xe4408e4103901a 0x34143404a9385ee 0x23445498103122a) (w 0x7ec03088951616 0x117c0614103901a 0x1dcc4a8815f1b8e 0x2382061c7c70d4a)) (q (w 0x371c38f894d0a5e 0x8bc061849f094a 0x33bc1c689930d2a 0x18447f88bf10f2) (w 0x22543f582f903f6 0xe5428b8dd888bf 0x117c40644a583f6 0x33bc3f5445f8206))) (q (q (w 0x40c22f839103f6 0x40e0308895101a 0x150222fc06119dd 0x3ae44fb8a250412) (w 0x240447f829f01d6 0x18454986cf0d3a 0x225448883871326 0x203408188ef0392)) (q (w 0x73c0a58e8081d7 0x14b422d8175039a 0x1fac48a82091c62 0x11c40758a5101a6) (w 0x1d5436787130392 0x18444a89110f8e 0x2752075c10311de 0x24044ea445b8412))))) (q (q (q (q (w 0x264e1018a248d4b 0x1fac17c87370d4a 0x238407588d108b6 0x40c47781c91202) (w 0x77a075c89500c2 0x1a1c5ed838d078e 0x4a4664882d02ee 0x2b4c57081bd024a)) (q (w 0x1fac36289010122 0x23fc075884b178a 0x1843678879117e 0x203408188ef0392) (w 0x48c6784177912a 0x387c30f8c1d06fa 0xe5445582f31232 0x37745d387370702))) (q (q (w 0x12ec389890107b6 0x2f143f5817711a2 0x22fc47f80eb1096 0x72403086cf10f2) (w 0x40c4778895101a 0x5dc6648a2482ef 0x3ac4258bc50fd6 0x40c47781c90d9e)) (q (w 0x240447f88bf10f2 0x1faa075c061112a 0x240452881039282 0x128438480eb112a) (w 0x40a0bbc1c900c2 0x2254081c90105f2 0x268451243c781d6 0x35ba22dc0eb1202)))) (q (q (q (w 0x234402a86631e0e 0x24a410387491126 0x23fc43c894117e6 0x3ac03088951202) (w 0x1cdc22d8915078e 0x24641c488ab078e 0x18433c8a4d0d9e 0xf1e0e481770702)) (q (w 0x116e07589011281 0x21e422d8de317e5 0x184367889511fe 0xf1c0e481770702) (w 0x3ac44a810301d6 0x9dc1b4872c8207 0x23fc4888af916ae 0x1840e48d3d112a))) (q (q (w 0xd243e086fd0786 0x72417d80d318aa 0x14aa0bbc89500c2 0x23821e3c79901d2) (w 0x61c1e3417782ee 0x23840c3c7c70eaa 0x12f42438437078f 0x1840e48177122a)) (q (w 0x281c29888e088b7 0x40c47788ff117e 0x144c18c89188d4b 0x13a422d86870d4a) (w 0x6d4477856912a2 0x245423887c7137e 0x2b84045808502ee 0x40c0e486cf117e)))))))) (q (q (q (q (q (q (q (w 0x225403088ff10f2 0xe2404988aa88b7 0x56428d8413082a 0xfb4075810311de) (w 0xfb623884230956 0x32042bf82bd0bd1 0x242c2d1859f05b6 0x115c25584250826)) (q (w 0x1cec3a383ed0ace 0x23bc71786870ed6 0x1ed43e389bf0176 0x11c433c87850f86) (w 0x12241ff8487086e 0xd240bb8915097a 0x22c042811d0e6e 0x72436788bf15c2))) (q (q (w 0x18447f88790206 0x7241e3845b112a 0x12f4243843700c2 0x113205dc177122a) (w 0x82c2fb80d900c6 0x23bc299882d0c3a 0x3ac08184bd090e 0x2ec17988e116b6)) (q (w 0x1f1c3aa8487086e 0x5dc48a84bd00c2 0xf1e1df81de8177 0x1f1c361898711dd) (w 0x18408180bb00ee 0xe041e340bb91c2 0x32320d6c16d035a 0xff4016806b007a)))) (q (q (q (w 0xdc03680db01ba 0x1a201ec20b1202 0xff4646846d034e 0x15c02c803b0072) (w 0x1da403180d901ba 0x45c08a85d7007a 0xf610589010222 0xf459e8bc30359)) (q (w 0x245407589010416 0xbcc569812302ee 0x21e436788bf15c2 0x2440de817511fe) (w 0x72444a80bb11a2 0xf603087c70d86 0xf4416817b11c1 0x2ec4688091037a))) (q (q (w 0x18444a87c70d86 0x21e4616403d8392 0x72403088ff117e 0xf644a803d0fd6) (w 0x3804034c13d1cf9 0x212c0758ca3040a 0xbe4516406d807a 0x1a741d2882c8177)) (q (w 0x1fac48886cf00da 0x2254470806105f2 0x36e0e480610e6e 0x4f639e8d4d0ed1) (w 0x1b606d806d1449 0x23447708d870509 0x1b4470810311de 0x18444a87c71396))))) (q (q (q (q (w 0x1dc382813c8207 0x3ac512898f03fe 0xbe406d803d1096 0x1b3c4fd806d0fd6) (w 0x2444081889500c2 0x1b628b8698807b 0x16d41c48def0635 0x12843d888ff10f2)) (q (w 0xf3c6f740db80c2 0x25ca075c8ff10f2 0x804751410388b2 0x30c10188ee827b) (w 0x35846af8d8d1a96 0x72401e88ff117e 0x199c0d840c38fd6 0x3c0cb8067023e))) (q (q (w 0x323432e863d0186 0x22ac34a8e491db2 0x21e440683870722 0xc1c1ef803d11fe) (w 0x72425087090fd6 0x325c6a7806880cf 0x1e62034c03d03fe 0x50c40640c380c2)) (q (w 0x47e1c483951156 0xf04347827d09d5 0xc6c0ef87b3056e 0x18447f88790f86) (w 0xe8c1b041778f4a 0x2cc0de884a82f7 0x19d20d3c03d00ee 0x12d45b08bc30c82)))) (q (q (q (w 0x19c40ff8074835b 0x4540dd83611096 0xe5419b880d01ce 0x22ac60289190cfe) (w 0xe043f5832311fe 0x18fc08a817a80eb 0xe241c38919101a 0x184c2fb807482f7)) (q (w 0xc34646817b0626 0x1d6191803d0622 0x18fc2e88bc30ce9 0x360c40683951232) (w 0x5ec45583811202 0x23445b58e2086c3 0xd8430c8c05035a 0x4740bd88ab00ea))) (q (q (w 0x1fac64683c3144a 0xbcc189830d0622 0x1f1c361803d1202 0xc8c1df86cf0e26) (w 0xd9c6b440758686 0x6b61c083230246 0x3240c0844b11dd 0xe541c889190d2a)) (q (w 0x6ec4258069101a 0x23fc45f8879035a 0x152a1d2c7c70d86 0x194448c85c708de) (w 0x19d431888e1074a 0x2c8c30e85b31786 0x1f0c3d989010c36 0x1a546e3880c874b)))))) (q (q (q (q (q (w 0x6c42b58303022e 0x351402888ef0fd6 0xaa424684b9097a 0x69c30082ed090e) (w 0x23843dc843b11a2 0x23fc45f88790cd6 0x17e42f6803d1202 0x26fc36184371222)) (q (w 0x17b448885e90f8e 0x1d41e18a25074a 0x2cbc44583bf0686 0x24621e3c6790f0a) (w 0x1a440680f1072a 0x6ec3dc884b11a2 0xf1c08e81ad11c2 0x28941d285ed1222))) (q (q (w 0xefc3e386c30786 0x222c59780750686 0x9bc2cb824280eb 0x17e469885e71b86) (w 0x90e488803d0bda 0xa1e11b82871625 0x1d21d2c2451625 0x6b43cc407580c2)) (q (w 0x6b60308b2f023a 0x24641ca8d831019 0xe040bd88ab1db2 0x2894597811d0646) (w 0xbcc6468c53077e 0x2b6c48c417b80c2 0x1e4c25489950c1e 0xf1e030811d0702)))) (q (q (q (w 0xf1c47785470199 0x24542508c53144a 0x1fac03082f300ea 0x3360bd803d0616) (w 0x212c1c380691019 0x47472481ad1156 0x3341448c53144a 0x336179803d00c2)) (q (w 0x212a0bdcd6f0c1d 0x15cc5678e57035a 0x6b62a38075122a 0x2e443f5830702f5) (w 0x6b40bdc48d0976 0x222c2508a250f26 0x6b603a89151202 0x23fc45f851715ad))) (q (q (w 0xaa40128214878f 0x4f424485e30812 0x2bdc4a887eb091a 0xbbc250875f11de) (w 0x1f1c36181a705da 0x114447043ed807a 0xfb428785151bd2 0x23bc47f88bf10f2)) (q (w 0x24542508709144a 0x242c47783c702b2 0xccc13743c7922a 0x48c62e8b1d1886) (w 0xe4c08e43338376 0x35bc06d80eb066e 0x6ec07383331232 0xf1c40680691096))))) (q (q (q (q (w 0xc8c36181a705de 0xf0c1e08a250f66 0x222c3e18b2f0f8e 0x245448580cd11fe) (w 0x1840d6803d00ea 0x6b6030888a81b7 0x1502199c061165d 0x1fac51289011cae)) (q (w 0xcde341811d060e 0x301a1a9c35313f9 0x61c34943c783ea 0x10f41428087011a) (w 0x11dc1a286790e6a 0x2ee21a2c6790e6a 0x2dba1f6c48b00be 0x3aac46881950296))) (q (q (w 0x1dc62f884b140a 0x1840e4803d05da 0xa5c59380da8813 0x1cd4204818d1a7a) (w 0x1dcc299882d0cf2 0xd1446880610392 0x13a447f88bf10f2 0x7243b9853112a2)) (q (w 0x16621a2c91100c2 0xffc2cb842592d2 0x115e21e847714ca 0x32840ba86e904dd) (w 0x337c209866101b6 0x31ac05983ed05de 0x102414b845711a2 0x145448c8a070e2a)))) (q (q (q (w 0x212c034880d0a2e 0x14cc4168911068a 0xf447f88bf0a62 0x1dcc27486790e6a) (w 0x17fc0e4806112a2 0xd1614b82e881b7 0x238222bce5f1b8d 0xeb44ce40db81b6)) (q (w 0x212c0c6807488b7 0x20b42048069052e 0x145c40688e10a66 0x254433c87351232) (w 0x245403081c90ee6 0x644349446d81b6 0x1c8414b8075031e 0x20b420f801b0812))) (q (q (w 0x14c4299828508ee 0x23fc45f887911c2 0x11b406484e90392 0x1dcc4a886790e6a) (w 0x36c48a80610392 0xffc62740db9222 0x1f0c3da82450b46 0xcc049418f80c2)) (q (w 0x51c2848c5906fa 0x47445583810323 0x36c179803d0636 0x1844a88517101a) (w 0x3232204c9190392 0x16cc146860f1ca2 0xbcc01e84390cc2 0xbcc204811d0702))))))) (q (q (q (q (q (q (w 0x12843c981c901b6 0x69c24340db80c2 0x17a446884370a42 0x19e43c281c90f72) (w 0x24520d3c7c70d86 0x3b8431e8af7067e 0xb3c03586750fd6 0x3d452081b1058e)) (q (w 0x240411e833b01fe 0x3b6464642cf8392 0xf4724837b059e 0xbb469a8eaa859f) (w 0x245414b884b0c26 0x238430581a71a7a 0x301433a85b30bda 0x7244808c8d0c7e))) (q (q (w 0x244429684a10f26 0x33f448a41a7807a 0x4f40a480671cde 0x8f407d826300d2) (w 0x34f44704067807a 0x69c033c0671096 0xf472482cf0246 0x36c24684a10ebe)) (q (w 0x4741c08349077e 0xf0c512894d0a5a 0x4f60e480610e6e 0x19846368d2d1871) (w 0x2ca403b88d10912 0x2034034884b160e 0x21e409e88ab1732 0x123401e88ff117e)))) (q (q (q (w 0x289408e838101b6 0x4f60e480610e6e 0xe5445581911019 0xf409e89190636) (w 0x724030811d0702 0x7240a38db8827b 0x64606d855f0aba 0x3b6472480671919)) (q (w 0xf409181911232 0x4741c08349077e 0x1cdc1e18a25027a 0x63a033c1c900c2) (w 0xdec2d98a3b001e 0x3b64330865d01f6 0x63e01e8c591216 0x24646dc8e610125))) (q (q (w 0xf40338c59031e 0x157c08e83810aba 0x72403080db027a 0x10dc5ad88e080cf) (w 0x2ca403b88d1090e 0x2034034884b160e 0x289403388ab1732 0x287447f88bf10f2)) (q (w 0x18439b848d0f82 0x36c09e855f0392 0xdf4131809280cf 0x99466b4069948e) (w 0x63e65b8093027b 0x16cc0d3c61f1229 0x63c0c886550d32 0x1f0c3d981c9007a))))) (q (q (q (q (w 0xbcc06d848d00c2 0x47c049418f80ce 0x63c1c08a4700d2 0x246403382f3007a) (w 0x3ae30380ea80d3 0xa1c122845b0485 0x245430e861f099e 0x5dc1e086eb01d6)) (q (w 0x1f0c4e787b3007a 0xbcc24686790f0a 0x724455838907b6 0x18403484a10e12) (w 0x1a648c806701b6 0x12341ff84731d09 0xd3c4ac40eb886e 0x194415b84230a1a))) (q (q (w 0x1f0c3d983db14c6 0x1faa08fc4a10e12 0x125c25488d11832 0x123401e84cf122a) (w 0x23446a987ea82ef 0x123401e84970952 0x17e476c8c98831f 0xffc0c789150c3a)) (q (w 0x914132890b0b46 0x1ed401e890102ee 0x36c24680610f86 0x168c12284ce82ef) (w 0x248c14b85e901d6 0x2c242f689111216 0x1ed401e85d30c3a 0x18433c87850f86)))) (q (q (q (w 0xbcc0bb80db091a 0x10dc2f4891081d7 0x2941768487052e 0x12a430288d10fd6) (w 0xf40758915092e 0x123403086790f0a 0x69a075c2f301b6 0x1a407585b30c0e)) (q (w 0x19c17980db091a 0x98c132809280cf 0x22ac27e880c80d3 0xe0401e8389072a) (w 0x36c741891881b7 0x724030811d0702 0x18541e640db85e6 0x259c4488489057e))) (q (q (w 0x3ae2c084131806 0x1de42fe83cd0bb9 0x34456441778426 0x84c2b8856f191a) (w 0x5dc2d4840f13b6 0x60c0668297188a 0x3ac4688e9f105a 0x36c2c0891111c2)) (q (w 0x19c47781c91202 0x18433c40cd807a 0x11dc0c7c73501b7 0x276c0d3cea70323) (w 0x16a446883ff081e 0x23842c089011806 0x19c4778911122a 0x59c77981568487)))))) (q (q (q (q (q (w 0x166407e8e8d1aa2 0xffc75485090a02 0x282c48888d1034e 0x177448a88e10b02) (w 0x24043bc89db0ae2 0x90c01e80cd050e 0x30d20d3c06711de 0x8c4121cdff00be)) (q (w 0x160450581a70826 0x20b20d3c0cd007a 0x2c3c03a83c90306 0x72401e8901052e) (w 0x3aac419884a80eb 0x19d403a82ed1b32 0x184426980fd1752 0x16a42d885090a02))) (q (q (w 0x234421e85810392 0xf44708911155e 0x17242b784cb0fd6 0x23bc0d38901019a) (w 0xffc0c8407580ce 0x15bc468848d00ea 0x17244708911155e 0x240403388ef019a)) (q (w 0x27145fe4075834e 0x77c1d78696819b 0x23ba0d3c0610f32 0x2892167c0671a92) (w 0x20341678571041a 0x18439b811d070e 0xc1c03388ef0392 0x24046d942cf8fd6)))) (q (q (q (w 0x24521e6c06711de 0x2e6c40642cf859e 0x83c108884b105a 0x1b1403388ef0412) (w 0x264c42543db8d9e 0x19c4778b670813 0x103e0e481df11a2 0x77c207812b0811)) (q (w 0x23bc0e4880d070e 0x3124470440980ce 0x81c416884b0102 0x12e446884091342) (w 0xf341ed87eb059e 0x240403086cf0d8a 0x355403388ef0392 0x77a167c06711de))) (q (q (w 0x20341c38337866e 0x19c47781c913d2 0x151c5a143cd859e 0xe1c4068a2507b7) (w 0x1fac1838737023a 0x19c47781c9079a 0x23446368d0e879b 0x23847858b0d00ee)) (q (w 0x287c3f5884b0a5a 0x24441b189e91bce 0x23bc1f98aed007a 0x77a204c90100ce) (w 0x10244068387144a 0x1b3c36281c9105a 0xf3448a87c70eaa 0x151c2b741df859e))))) (q (q (q (q (w 0x245457681df0813 0x23bc16783f3079a 0x77e030890100ce 0xd8433a83391475) (w 0x32341df8a250a8e 0xc44186886f023a 0x72430e861905e6 0x23bc25c84a10e12)) (q (w 0x22ac030803d00ce 0x19ac557403d83be 0x19c477803d059f 0xce60338ea4807b) (w 0x23bc19c8901109d 0x3841dc433980ce 0x23fc51281830346 0x184367869d0392))) (q (q (w 0xce2070c82d03be 0x2454250879302f6 0x19c4778901007a 0x289201ec06100ea) (w 0x24440e487371d3e 0x2344030806711de 0x333a0bdc5ff007a 0x5ec18387eb12d2)) (q (w 0x1d403388ef1202 0xe5419b417b8bfe 0x35bc3318941101a 0x24042ff817b1232) (w 0x23bc25087930392 0xf4468806100ce 0x2e34425407580ea 0x11dc14283ff0102)))) (q (q (q (w 0x245426587eb11c2 0x24443e389cb00ea 0x23bc0ef88ab00c2 0x123401e88d100ce) (w 0x14b42a380e0807b 0x19c477856f11c2 0x17dc43d403d807a 0x2045cf406787e2)) (q (w 0x4e456a40759b5a 0x3222070c2a90466 0x135c31741398e5e 0x1e2c343871b065a) (w 0x5ee2fa86390f12 0x39920e4c2eb0209 0xefc65441df80c2 0xcde66487ca865b))) (q (q (w 0x12e419cc4130d11 0xee64d9847686c3 0xf364028783143d 0x1ffc404818d097d) (w 0x20440286f503aa 0x15bc26587cb0fe2 0xf3429f8aaf0ffa 0x2abc1f98b38881f)) (q (w 0x5ea211c3cd0a7e 0x11c33f85e5056a 0x1e1420084030a6e 0x20544e1871314a6) (w 0x1b3c3e186790772 0x5ee21e857b110a 0x100429a87ab183d 0xee440a817b14a6))))))))) (q (q (q (q (q (q (q (q (w 0x15ec21184d30f86 0x1fbc03087ff1012 0x132c3e5840f0896 0x2abc2b787fd091a) (w 0x201c1e684e30a7e 0x17fc40187fb0fe6 0xf440286f503aa 0x91458087f882f7)) (q (w 0x14242d8812302a6 0x160436783ff0dee 0xee640480610772 0x1fc404089c31011) (w 0x276c50f8e690772 0xd843fe88050ef2 0x12343ff806102f6 0x276c2b784cb0f96))) (q (q (w 0x5ee0bd88050ef2 0x3bcc3f78a2d0f95 0x202c40282fb0896 0x33e43f743b982f6) (w 0x4147438c3d0f96 0xee60bd880b0772 0x1fbc1e28c650079 0x1fe41dc8175032e)) (q (w 0x178440443b980c2 0x14b42b7848d10fe 0x314c3a6852b133e 0xc1c4f683c50e12) (w 0x75426987ff0fde 0x14140ba81970f96 0x54c3748c8503a2 0x202c00780610772)))) (q (q (q (w 0x273440443b982f6 0x1fdc55a849b0ffe 0x2a405387cb0ffa 0x202c1dc8077012a) (w 0x37c3fa43b982f6 0x201c3678beb1cfe 0x200c3fd87f313f2 0x82405c43cd80c2)) (q (w 0x141477381cd1b6e 0xf343fc84f70a12 0xb4c03b83b918de 0x1c2450b8b6e879b) (w 0x80c24d87ef13da 0x284c0e687cb0ffa 0x202c1e681051d0e 0xee4637806102f6))) (q (q (w 0x202c18381d3079b 0x103e1dc8c6f02f6 0x1fdc0e582fb0799 0x103c3e5899b0412) (w 0xee4637817b1016 0x103e63087f4879b 0x8240e88c6f0136 0x26e1e683b918de)) (q (w 0x80c3f781c313d9 0xee4637806103a2 0x202c04d87cb060e 0x13dc207409b82f6) (w 0xee463783cd0136 0x33240bc87ee8137 0xc1c3e58b6d0387 0x5ec405880507ba))))) (q (q (q (q (w 0xee604d87f100c2 0x183c1e6c5471649 0x202c1e283cf0fde 0x3192207c06102f6) (w 0xc1c3fc87cb0386 0x16cc20783dd0772 0x202c40283810cc2 0x1c2404d87f102f6)) (q (w 0x70e03084a10f26 0x4743f78307066d 0x5ec4058805147a 0x47604d87f100c2) (w 0x1f2c4e98bc50ead 0x1fbc34788071992 0x103c1e283c30b6a 0xae41c783930772))) (q (q (w 0x4741c081c3101e 0x201440187fb0fe6 0x26c3f8817b1016 0x1b1425087930e12) (w 0x1e8a08ec0610d9e 0x4740bdc1d51d26 0x183a08ec03d0136 0x8a20e1c65107aa)) (q (w 0x281a19bc197032a 0x1fd21dcc52f0a62 0xf76700870d1792 0x17544008ed10b42) (w 0x474400440f83aa 0x1f5c040889a8847 0x1fb404088d28873 0x21345e9883e88b7)))) (q (q (q (w 0x11be39c847a88db 0x472239c6ed0d5d 0x12e4243449b8256 0xfcc2158d2e8943) (w 0x37143c8442b8bb6 0x1dd435e44b5907a 0x18454b44bf8fde 0x13ae0a383aa89af)) (q (w 0x8d227ec927122d 0x1486342851b9b7e 0x1844be8a570e6d 0x271472a8e4a8a6b) (w 0x1840488d848a6f 0x152e0308aa88a7f 0x1f2a2b9c0610ced 0x1fc22bfc7cf03c2))) (q (q (w 0x15fe2bf81f703ca 0x9ec19883830095 0xcc416d8ae48097 0x233a16dc06115d6) (w 0x33cc42645a19a3a 0xf7e03083de8b93 0x15aa1ecc06107b1 0x1842b3456b80c2)) (q (w 0x174e03086548acf 0x18322eec0610ca1 0x18430445e180c2 0x17f6030860a8bd3) (w 0x183a2b4c0610ad1 0x18449e460580c2 0x182e030894c8c13 0x1a5a306c0610de1)))))) (q (q (q (q (q (w 0x184329460f80c2 0x190603086ce8c23 0x3052328c0610f85 0x1844a8465380c2) (w 0x198e03089c28cab 0x2e5a333c06112b9 0x1843b9467780c2 0x1a0e0308aac8cf3)) (q (w 0x301a34bc0611545 0x18470e46a580c2 0x1af60308c0a8d5f 0x2942327c0610c9d) (w 0x1844fc46cf80c2 0x114603084508dd7 0x2852376c0611cb5 0x18463246f180c2))) (q (q (w 0x1cbe030896c8e5b 0x298a39bc06112f1 0x18457e473b80c2 0x1e03080068e7b) (w 0x34f21cbc061072d 0x18403e474780c2 0x1d360308a6880fb 0x2a023abc06110ed)) (q (w 0x1842ad476980c2 0x1b9603086e48ab7 0x2b822fdc0610bf5 0x18473c476b80c2) (w 0x1dd60308e7e8ee7 0x28f2155c0610555 0x184575478380c2 0x1c5e03087168f23)))) (q (q (q (w 0x1f223ccc0611675 0x18473647ab80c2 0x1aa603086a88f83 0x1ee23e1c0611109) (w 0x18427247b980c2 0x1f1e0308c4a89cb 0x2dda3e4c06116d9 0x1845ba47cb80c2)) (q (w 0x1b8e03086e28fd7 0x253a0d2c0610349 0x18470747f780c2 0x68e03081a2901b) (w 0x3a4240ac0611bb5 0x18462f482d80c2 0x213e0308d629067 0x2962437c061151d))) (q (q (w 0x184549487780c2 0x21fe0308c2c90f3 0x1292262c0610989 0x18425344a580c2) (w 0x34e03080d2894f 0x1be2442c0611819 0x1840f346f980c2 0x222e0308e5283cf)) (q (w 0x2aca0c0c0610301 0x184711489180c2 0x61e0308186912b 0xf1a455c06118a5) (w 0x18408f43c780c2 0x4e60308138823f 0x3ada030c0610385 0xad44b841c3923a))))) (q (q (q (q (w 0x1c7c3be822f0b86 0x2244302845d084e 0x230443e8a4d13c2 0x2f422e1c2fb1206) (w 0x1a3c1e183b5055e 0x1c4c1c2838306ce 0x5a441e43b58d3a 0x20c4408883f1092)) (q (w 0x2e4c36181351962 0x237414f8c7c8efb 0x51c67a489191be 0x225e1d0865d112e) (w 0x195c42c8edd0ce9 0x28e424684cd0b66 0x1874591861b11d2 0xf418685f919c2))) (q (q (w 0x1412266c8eb1b62 0x29c432814914d6 0xc740e84859815a 0x74c5f183810292) (w 0x29f441048bf8292 0x2f8c0ca82970702 0x74c17681d502ea 0x52445f82f303a2)) (q (w 0x23461e281e2917f 0x8d418384cd11d9 0x175400983810fbe 0x21641d0839f0736) (w 0x22fc05080b313ce 0x1942266c8e705a6 0x22fe1b88859939e 0x362a470c2970f21)))) (q (q (q (w 0x23be27083fb1b1e 0x4247fc38703c5 0x15a2187c30f0616 0x65c5084901891a) (w 0x244656885049217 0x2ecc10380a7039a 0x1acc3b3409b8136 0x1ace506856705e6)) (q (w 0x281248ac859191d 0x2cc55e8a7f00be 0x247642c836e9233 0x1342493c2451229) (w 0x27ac5f280d101d6 0x30fc230891915b2 0x3c0048413192a 0xc744ab40eb814e))) (q (q (w 0x340417882f300b6 0x8d218ec0a7124e 0x185c40c44138572 0x35e40048ae31452) (w 0x15ca230c95703aa 0x4744058801092e 0x8d43c98461070e 0x5044ab81d506ae)) (q (w 0xc741c387fd1422 0x118650881410b66 0x13460918331117d 0x185e3f78c2b1001) (w 0xf1436b8191103d 0x18142c48791085a 0xd5c513879312fa 0x278c5f08321055a))))))) (q (q (q (q (q (q (w 0xbcc0ea82d30c2e 0xefc47785048643 0xbcc1908cfd144e 0x26c0ba8d4503aa) (w 0x13440e981d11216 0xe0c1c283ff048a 0x16ac6018381070e 0x10c18e85a91876)) (q (w 0x3c1b1833d014e 0xbcc02d84608137 0x91468082f118e2 0xcc42e3885906e2) (w 0xae43fa80a70136 0x52c0918267070e 0x183a04dc1530282 0x48c04d82678662))) (q (q (w 0x36c2bd8dfc8137 0xc8646588cd063b 0x1e143dc8daf0bcd 0xc8414b85ed01b6) (w 0x306a190c5ed052e 0x1e440ea88a7035e 0xcf6423818d0e8e 0x229c40483871b41)) (q (w 0x48c19e8d790282 0x23741a5866d0cd6 0x16c02886410dee 0xaa41538009001e) (w 0xc8616182970642 0x28446bc809b114d 0x33ec789433d8b02 0x144417783770c26)))) (q (q (q (w 0x15c2c08265135e 0x229a230c2c3054e 0x211c0c6846111c2 0xa9c02d8321067a) (w 0x190219ec8dd0586 0xcf415444d193f6 0x184c2d5433d8586 0xe2464745a99a62)) (q (w 0x238c44e86f70c27 0x1ee63dc86178c82 0x245242cc11b0361 0x1ee63dc889b1d66) (w 0x91419e82970bda 0xa9c2c085a904ca 0xc845a983210586 0x397409048bf8cca))) (q (q (w 0x99445f8d1f07ee 0x48616182a70642 0x8d2477ce671995 0x255c0ea865d0702) (w 0x34c4179846111de 0x160412e83770242 0xb0c153805b0642 0x347c1fb84e10cca)) (q (w 0x1ee2090c00f117e 0x484685824504ca 0x160414b85ed117e 0xa9c02b833d0642) (w 0x48616182a90586 0x1c22190c4d31ab5 0x48401e433d86ae 0x4846998f1e8243))))) (q (q (q (q (w 0x2082230c2c30552 0x199c41346658346 0x19941e387b99052 0x58623981608ccb) (w 0x23ac404836f0a2e 0xdba239c913114e 0x2294403893302c2 0xae409184730cce)) (q (w 0x13d408b81d50a0a 0x6c40d78c99020e 0x199c4cb410790b2 0x3c4083866511ba) (w 0xffc680824508c2 0x122c300848d0c2a 0x14402b85e31bd6 0xaa41538d3300b6))) (q (q (w 0x164c01e866d0cd6 0x14609082c3052e 0x347c23485e30551 0x146161812100a2) (w 0xcac71c834f0dc5 0x70202bc6410d3a 0xe24307410793de 0x238c44e81218662)) (q (w 0x2c0c3174161807a 0xf42bd83790646 0x2352153c3ff11ba 0x8d40ea85630aea) (w 0x123415383810ba6 0x2d2c6948605048a 0x3c4c46d857b0b6a 0x23742c082f31cc6)))) (q (q (q (w 0x36c4ad8a4d11be 0x19443d98a6714e2 0xbaa153c03d11c6 0x33441ba8d0101c2) (w 0x9146808d6681c3 0x291c46d85b51a52 0x23741538cd101c2 0x238c06d895b11be)) (q (w 0xa9e0918161007a 0x1142bd80ed1901 0xc8c6a3882d11b6 0x3ec1bc83c10472) (w 0x22c42c082990a16 0x9145338a7111ae 0x58417d82df1122 0x41414f88df0246))) (q (q (w 0x19044fd88dd054e 0x18cc75e40ed807a 0x364c2f78b4b083a 0xf042bd8af10492) (w 0x152c46d8efd0786 0x91407683810522 0xa9c082889105f6 0x1c4c46f88dd0b02)) (q (w 0x256c526864113f6 0x238c32887b301b6 0x2f545a540ed807a 0xa4446d82998af6) (w 0x256c46f88dd0b02 0x3b401e88e301b6 0xa9e2da8d288523 0x22440828f1311b6)))))) (q (q (q (q (q (w 0x9141418c8f113a 0x23742c083810522 0x190437b89fb11be 0xf447180db12b6) (w 0x99444881048507 0x184c44e4291848a 0x91415388db0522 0x1bdc4fd88df11ba)) (q (w 0x238c06d895b0c82 0xdf430b42c3807a 0xf414180ed0586 0xa6614c803c88c3) (w 0xf0c17d87270ee9 0x18d44168e3901ca 0xa3414385dd020a 0x351c2d582730b66))) (q (q (w 0x741b4829911b6 0x22740b0833108c2 0x3b414182c306fa 0x194434e895b0f66) (w 0x1604471864101b6 0x235c42f88b1007a 0x20f2076c8df11ba 0x25d416f8b2b036e)) (q (w 0x5d44fd871305f6 0x6e40e9883c82c3 0x6de0ba812300ee 0x190414f81611059) (w 0xf0436341618246 0xab414b86d5076e 0x9d458982eb04ae 0xcc446b885f05e6)))) (q (q (q (w 0x165c01e86410d3a 0x1f72139c105048a 0x74c4ee80a10272 0x265c49b88d48273) (w 0x20f47928d37168a 0xd8c0ba81b70272 0x123408283ff0246 0x237c06d8a4d0c0a)) (q (w 0x3a43ea863a8273 0x18a431784e7069e 0x1e4439685df0542 0x58413985fd0272) (w 0x742d585b10b66 0x1604647836d048a 0x237c46e885f1162 0x1bdc19880ed0c8a))) (q (q (w 0x29c406d8a4d0c82 0x4e62cb803d14ce 0x5862f08ca70bf9 0x9ce3d2874109b5) (w 0x18bc70a84e701d2 0xd240b085df0c52 0xcc43c8872d0536 0x299c53880db149a)) (q (w 0x385427382728507 0x5842ef86290c5e 0x36c52683310536 0xa0c0728a6714e2) (w 0x2c1c3df883c84e7 0x2b7c1e283d1103e 0xedc46b885f1162 0xa0c0ba81b704e6))))) (q (q (q (q (w 0xcc432288dd10be 0x48c2cb86410d3a 0x20f2139c03d0706 0xedc58d82a11c16) (w 0xc1c1e7868f0fba 0x9cc13d8adf0602 0x235c42f88b10706 0x190434e833111ba)) (q (w 0x20b2139c123007a 0x9cc0828a73036e 0x27ec19888dd06d2 0x7e20dbc03d0c82) (w 0x207c0e78201132e 0x1a1c701817d107a 0x1142fe85f10d1e 0x217c45880771822))) (q (q (w 0x5d406d8a4d11ae 0x11417d898e808b 0x9344168e390692 0xdc413b869d13f6) (w 0xeda022c6410dee 0xbcc1758297079e 0x2c1c0c9879082fb 0xedc1e283d10032)) (q (w 0x385400180010bbe 0x1ac436987ad04ae 0x17f42f8868f0d2a 0x114082838302fa) (w 0x9dc2d585b10b66 0x4e40db8371048a 0x217c45885810b2e 0x191446f88dd11ae)))) (q (q (q (w 0x1a7437b833101da 0x29c406d8a4d0c82 0x3b2000c03d14ce 0x236c0bf86310cba) (w 0x299c53883310002 0x48c3804003807a 0x29740828ca10cb2 0xc1c08c8f06da)) (q (w 0x446d817f0c62 0x190453386f714e2 0x3b401e83630662 0x194c38c8e3e8003) (w 0x15043ee400387be 0x7b40fb88d5103e 0xc022c1d518ce 0x196c1c083a10ffe))) (q (q (w 0x217c46c817f0c62 0xf42bd864511ae 0x2364022400391ba 0x37ec0f140458ffe) (w 0x4e606d878507be 0x4e20beccb50089 0x16cc001817d0a76 0x444e80ed11be)) (q (w 0xd5c38488dd0af6 0xe01e8a6714e2 0xf7c06982751b35 0x1ffc02282ad0ca6) (w 0xe041cf83a11da6 0x9140108ed901f6 0x256c0018d290b3e 0xd5c2bd80db0e12)))))))) (q (q (q (q (q (q (w 0x237446b885f007a 0x444e80ed11be 0x21846938c788007 0x4e61758d0116fe) (w 0xc2c0bb8be11595 0x265c2d9813905e6 0xe8402285ab082e 0x1444076839b1da6)) (q (w 0x237c000889d0702 0xc46d85810b62 0x20f40a98cd68273 0x4e4082829f1112) (w 0x23742d889971186 0xc46d838111be 0x22741d080450b02 0x41209cc0ed0002))) (q (q (w 0xa4413289430ab2 0xe041d080450272 0x444e80ed11be 0x166209cc00311b6) (w 0x19d431e866119be 0x58440f85ed1786 0x194c1df83c3078a 0x1ffc022897519ee)) (q (w 0x1e4c17d8623112e 0x9944a181050e12 0x217c46c85810522 0x2274076864511be) (w 0x4e400188db0002 0xc67d80fa8007 0x3b4000889d0272 0xe2518e0c8003)))) (q (q (q (w 0x36f4022c1fb081d 0x58638688648273 0x20b20bbc70d1e11 0x345c517417d8662) (w 0x22720c9ce011946 0x1a0445441b78346 0x7e64a087d683ef 0xae212bc6530e31)) (q (w 0x13dc0e84273840e 0xa1e27d86428507 0x276c40c81ef113d 0x20da0f7c8a31786) (w 0x7ac0eb87d7098e 0x7ec44f85471032 0x227a0ebc7f903de 0x228c0fa81f103f2))) (q (q (w 0x227a0f8c1d703df 0x7c440c854703fa 0x39d4208885483f3 0x2f0c01d81411b92) (w 0x7e43eb8b4f1146 0x75c0f888190a8e 0x25045a741d783aa 0x64e0ea81931146)) (q (w 0x64e0c981ef1031 0x64c3fc81ed1031 0x7ec778889e83df 0x64e0f781930ff2) (w 0x112c44f41ef8b6e 0x64c3eb81ef03fa 0x20dc37d889e83df 0x7ac0ec81f30ff2))))) (q (q (q (q (w 0x64c3eb81ef1032 0xd6c1d4419383ae 0x7660cb874883af 0x22720f5c2b908bd) (w 0x15c20f7c8371066 0x2b6c30241f1931a 0x104c11a87930702 0x123418381f386ae)) (q (w 0x15c42b787d7041a 0x64c45485471de2 0x100421f889c83f3 0x4944e5847908f6) (w 0x138c5248b930252 0x287c246889b0872 0x22842a3856f155e 0x20dc0c988a310a6))) (q (q (w 0xa363fc8ef10896 0xa462b7848d00e9 0x7e4452820d0519 0x7e645181f90f76) (w 0x3bc43eb8b7b0521 0x7e441b81931146 0x2e4c4e586c31136 0x64c0f9428d8896)) (q (w 0x12342b8820d060e 0x12e445484bb0fae 0x228c14684b317fa 0x7ce0fc828d0672) (w 0x7e635d8a1700e9 0xa362d985c715c5 0x21da015c02b076d 0x17442fc86210a76)))) (q (q (q (w 0x41404186ea8523 0x2e5214cc2f3061a 0xc5430e42c38992 0xff46768e050986) (w 0x17e411f823d0c86 0x754683816c86b7 0x311c35c85d70282 0x17e411f8e05026a)) (q (w 0x8dc11e83a90796 0x75411f83630dea 0xe9e1d38674882f 0x11860ea823f0de9) (w 0x11a62a4866f1785 0x11a433a82870365 0x8f418a82c71c0a 0xa1e2fc81d5047e))) (q (q (w 0x52c1198a8900c9 0x8fc11b823d1782 0x1ac620819880cb 0x141c6698065026a) (w 0x13ec2798d7b1dd2 0x11a60ea823d0cea 0x4d428380650a09 0x11a42a484f11c0a)) (q (w 0x2c8c522858106b6 0x7542fc82871e02 0x372a032c41708c2 0xf4198872d0d2e) (w 0x2e0c08286410d3a 0xb041e583bf1c0a 0xd6e0ea86f4850f 0xf2c1ad82870269)))))) (q (q (q (w 0x15345bc4287847e 0x105c4e48674882f 0x381418a879f19c2 0x105e2fc8065050e) (w 0x17e44ec85d10585 0x118664b81048587 0x5d40cb882d0466 0x2a32234cc41035e)) (q (w 0x11a41638071067e 0x8fc33a863d0e1e 0xb0c4c881d50bf2 0x17445f28620858f) (w 0x18c460486e2867f 0xb1c5e185d10cb2 0x8fc0fd840f0662 0xa1c1618991007a))) (q (w 0x23a2234c065082e 0x32419f82990ef2 0x175419882c71786 0x105c16184690fbe) (w 0x17e4143803d047e 0x19611f835b00ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,2292159902540046377448017102250018),(3,9150666050926625734753),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(18,109962371203209),(21,94909826965273894141018139),(26,7637699726526800527495),(30,114),(34,123155503652897),(37,6368961373795883989432396157427758),(40,1941675),(43,517972786523054127),(48,931042135182645058132087799841),(50,132502761431073),(51,1117025214175772877),(52,824254950284402785),(54,4464621025925676662809),(58,100955857835763100998164497),(62,9150620989089882620001),(73,1035928528602734689),(77,69823804799283507655237687),(88,113811735830663),(93,3154354193),(94,824246153520562329),(95,16616688715104353277841031299877453839),(97,17594266632214),(99,7711495715519592603795),(100,16712081486),(102,8892357587952934846621),(105,62126165450784),(109,424),(112,9150418327108127678615),(113,11585379519488806297626),(117,8523413689380797407371),(118,16644964442),(119,111838108835827811588194388),(120,16712081615),(121,2040037),(125,101167352152230),(129,269902968788146322503121567778),(130,1425454),(131,16624574865262352122691598),(132,1121528809910419486),(134,1121526065158389941),(135,25942769225122153660669548427196984680334556897306),(137,1121530459916132503),(140,7859137233648148988040),(142,15100739608),(143,1349336658593059352075972732687357361057447968),(144,66528171450390),(150,932357286340444298),(154,123155906789409),(156,8264952087524081336353),(158,127005875363990),(174,6715331001493094449206),(176,67705749572675435672715360),(178,69520835510653945872801936),(180,34155844189827212159238173),(185,16175079631),(187,67705749572681483053834336),(189,123705662570529),(190,517972784711065626),(191,13651113095330674720818),(192,1010189298781438891347935494169),(195,409868250168680467),(199,335),(200,481935193277063238),(201,12214255649),(204,66497856775239131735425170),(205,1026944424327389391),(207,86871821664399),(209,6107250717),(210,7600761199081552543776),(211,252231817850249238),(214,4026875930),(219,100059182350365),(221,1288047087694594070),(222,1288047087694594062),(223,1288047087694561294),(224,1288046537603203086),(225,11142617126028152455182),(228,96768433111086),(235,1116996623853338792),(236,720663362091032715),(237,86871888805921),(239,6752183897313234911246),(241,4026990624),(243,436899746691670033),(245,9150404799258157121553),(247,819741997224165390),(248,1026944423991443613),(249,123707273224246),(251,72542264228618128427761696),(252,15237370936287136309265),(265,15100944557),(266,4543774787473436241304043255873672),(270,80273610948643),(273,203417369329699),(274,199017712181283),(275,9150409306712719835270),(276,94018043199622),(277,126457931768014),(278,124804368777350),(279,14905419600110310195234),(280,127007485673606),(281,95117554827398),(282,3758489632),(289,932353986329436299),(298,10846928735012546469894),(299,1012731670370424782762872668185),(300,10847144912192706764806),(302,1121523315976298665),(303,824256599686324359),(307,63225677144086),(308,8523224525001234464906),(309,8523413684433464967302),(310,1035923583082487958),(311,1035927981128999046),(312,1035927981531652230),(313,9150598470542459920441),(319,1612345298024603689),(321,87971601760391),(322,12322906976431257542670),(325,7637776301465502171283),(326,911199133143534076116367179830),(328,9187564030580252581920),(329,128102769434758),(330,8892371075658583056529),(337,10994736874783114616842),(339,108203325485551235583762470),(340,11544125578),(341,30789479899153),(345,702645112874147868),(348,136351656902713),(351,136904298602669),(357,544755278406032920444406988938),(358,1121528813870096557),(359,132507057791183),(365,4242998860772970512399),(366,11142090152090762821673),(382,113810125045895),(383,123616354638624696366809105),(388,2271877479334687806636249575604240),(391,8412526042863006523531),(396,1121528812259229774),(397,66524144861216),(398,517973337956999210),(399,8486434619096563007647),(400,12766097217358364532767),(402,136123914014982089956113005037780050460678),(406,129757136986173),(407,64078972100324597892792456),(409,3355787290),(411,770202957992124550),(412,15503851727),(413,12081062034),(414,321),(418,792729752825872427),(421,1035941174060400774),(424,126034796609696959604080660),(425,8523229028602338467990),(426,16175112400),(427,413),(428,1085468127255675049),(430,11806925099258993901600),(432,132506655137999),(434,59822521210098784730594229708680224808),(441,85772108693537),(443,130304208887976),(459,15791237168294583861274),(462,7674777888649368551563),(466,96768768704551),(467,9003074081190802063388),(474,8783244030076907415569287134527511),(476,117269494288334069109948482),(483,53332421509149),(486,15100780625),(491,136902687219769),(492,175925887434800),(493,15100780697),(494,5903674262249672941592),(495,175925618933792),(502,113812742430862),(503,14794739153262386675778),(514,1468216364308684806),(515,1751956334972559366),(516,15101198493),(517,136905372393550),(518,1085481323139809415),(519,123155503128600),(520,13490135175),(521,1116992773346951200),(528,891425031574052344718489354278),(529,10201333784),(530,136905305669830),(533,74962293196215709152698536),(534,113260167282749),(537,1080950781652107297),(538,1121528813870227632),(540,7600878292668978028559),(543,2028466290842674116885172300431366),(546,12175328513094859710474),(547,12175328519691929477130),(549,15100797085),(552,436899196801646618),(555,136129065463146919049809389030130734678022),(557,9150512881256066441231),(559,30789479956497),(560,720663361822449710),(561,1026942225236975816),(562,9150670554527931424966),(566,74961665669069155716038686),(567,1945599024791339022),(571,12322906976431257542726),(572,1504246261309063182),(573,1504246261309030414),(574,1504245711217672206),(576,916150893595710863471868133426),(586,123314603015258981840576578),(589,1013393482733314071),(592,1085491219147604110),(594,4464548958985185861649),(595,8265069139327850340378),(600,13208692997979340939367),(602,12766074727402136371230),(607,5829873772400663068700),(608,1121530463070601422),(610,58827899002906),(614,75263897236610637752328288),(615,1085481871218172070),(616,303),(619,78617229123606),(622,13208544363248182157350),(626,247617327665806387421701726237),(629,9150418327108396056727),(630,819742553489719320),(635,1171591),(638,1117024658647875633),(641,115462211027079),(645,130873009199294453656182826),(648,127008761110697),(653,8855148803290304872478),(655,136904701190297),(656,74962256073004392680521758),(658,1558296054712647754),(659,1558296054712647711),(660,1558296054712582170),(661,1558295504352788506),(666,1080950782457413680),(667,72846082387277389140992030),(668,123314123386407213708361757),(669,16712007737),(671,355810211233259546),(677,1441214007192518703),(678,123160135016604),(679,11142518046831921004558),(680,12765849518829506093138),(681,12987052816778052313120),(682,53330340937759),(683,86871888756769),(685,927820690223259670),(688,1008919576832491553),(690,8892371099300633428145),(691,1585320401323098144),(692,1585320401323032608),(693,1585320401054597152),(694,175925887434784),(697,62129386946608),(700,1666456664415027250),(702,194620672491619),(703,86871620321313),(704,227),(705,74961997931187249117126794),(716,1736902),(720,8855364976076176875535),(724,8892398123648451731622),(726,57491443542417847953778846112267059206),(727,824246703410520199),(735,100059182260251),(736,13282160193960348811304),(737,4739245934736455067874795538843840301515530280),(738,6288294709540321106910483858055195),(740,9150296712870456139806),(746,123155504037921),(747,1085492868750647441),(748,47755521709640407924850702),(749,1117020816129196200),(750,1693419988130267192),(753,114363102224523),(756,1657386792527921232),(761,32947139713123221101887532),(762,1639371844329504812),(765,12986944727088460570656),(766,1657386792527921200),(770,1657386792259289136),(772,2066251526631850164238),(773,53332488683552),(774,29319698112943136233275424),(775,30790016974870),(776,66528238829624),(785,136904701657289),(789,10805018680),(796,33853944681719847509622818),(797,1675405039931916340),(800,432),(801,136355885252788),(806,74962293182703809349656776),(807,206716307021912),(808,420),(809,175925417476121),(810,53332220182560),(817,481935193277063182),(819,517972787932479526),(820,4169432579003828789280),(823,132506990575817),(827,63779392733266),(828,53332488618016),(829,544997684231733304),(830,8486326528304707739745),(831,1441218403963764753),(832,508960090113040416),(833,4026941466),(834,1116992773749678110),(835,14351864145614343323654),(836,127007553347782),(837,14499438098204019736582),(838,297135835857880420980431011864),(839,14315123789751604543522),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,58827899027503),(844,4464621025927824343072),(845,8855148803290573307934),(846,3547451),(847,123155906379809),(848,125909115060257),(849,1013397337870090382),(850,436899197002973213),(851,3547409),(852,4464621021529240895520),(853,3186967),(854,14462490561363849658374),(855,355801964828901393),(857,433321934195562145398305062938),(858,1035944476689416392),(859,3514653),(860,123155772538913),(861,3383583),(862,26391433527334),(863,7261360160768999016160686343028808),(865,3514655),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,14499591248083033849922),(871,1441182670238515217),(872,8892118861434395500689),(873,3186983),(875,262473513392659557448776220682),(877,69822218374790119299367046),(878,8486511180284925698087),(879,75264524664629065615638716),(880,131944684052523),(881,63779392602162),(882,34155991687194967395319822),(883,1035927977571672118),(884,100615985512590),(886,1441182120080048145),(887,199018785882147),(888,2213825487468333629454),(889,24181431311140196295327758),(890,132506453811360),(891,3547447),(892,34155991763780352531103776),(893,123709823377561),(894,3416379),(896,1080992019109970070),(898,932333094467477639),(899,80273610948675),(901,1630362445917470767),(902,87971601719431),(905,3547457),(906,3187015),(907,145657469730896576173971670838614411132946),(908,15089945614031377539106),(909,14647165200672710262850),(910,3252597),(911,14942313105852063088706),(912,15052993570294320398402),(913,3318091),(916,3187019),(917,3318099),(918,63225945579546),(919,508963937799495697),(921,1040432130981970062),(922,3481935),(923,85764054704142),(925,66527433523256),(926,62265509583868077256466454),(929,80273610948709),(930,123155906248737),(931,50029926801430),(932,87971601793177),(934,69822218379288214723887130),(935,1292583126337929242),(936,277331515976455221854708318214),(937,67707446668625514523656224),(938,3514715),(939,463901001343385614),(940,247616118703174372530829410332),(942,711649014735487006),(944,30226244894692669781499910),(945,720662262310920328),(946,1035908187906162790),(948,50583642456090),(949,8782530966338077492384473463119886),(951,8264866511983597060112),(952,936862533691949198),(953,130872972157180921396854798),(955,1049465170840576134),(956,1892553),(957,1080944184179867760),(958,72543814029877282104426518),(960,3416427),(961,175925618794525),(962,3481963),(963,1666395641519423511),(966,1085468127255666827),(968,63225609928730),(970,1657386792259280913),(971,103915594293390),(972,409857804808216601),(974,86871888314401),(975,1085497266461343889),(976,1121528814205984993),(977,86871888822305),(979,1116972981198831736),(981,175925618802717),(983,80273610948714),(986,3449191),(987,123709018448075),(988,8486204898674880069660),(990,1736775),(992,96723215973965194959642656),(993,58830449360938),(994,1085494517749383337),(995,8264852966541709492246),(996,6789226010844420366362),(997,911196410293036462894704099358),(1001,48362899556349870024474730),(1013,1035951066577633318),(1018,684627416971264024),(1019,74962256181087482048905248),(1030,1080959577744703520),(1034,62126433763345),(1035,1121528813870399654),(1046,58827227914266),(1049,50029926801422),(1050,1121523862779265176),(1063,8264961087025680482336),(1064,132506990485703),(1066,819735405792378934),(1070,927821796849270862),(1072,80273610948698),(1074,1008886590141939808),(1076,544757697290793403921059741836),(1077,7822338331537795268742),(1079,11807033199944372977696),(1081,2454431560583041301546289728946210),(1084,25841274978329),(1085,9150670557827942711496),(1087,30225580672271335360290833),(1088,136904298660000),(1090,1080959577744670752),(1091,136905372393641),(1093,4464621025927287398432),(1094,79172421369905),(1095,34155991763778153507840032),(1097,824246703410585742),(1098,435578046347496529336510875421162837581830),(1099,16711606425),(1109,270242368740130842),(1128,3758358557),(1136,94015962144794),(1146,16711999657),(1151,32989040082969),(1152,1585381974309830688),(1157,788217356501565579),(1160,85772310069386),(1162,63225677144102),(1164,69823103827521102949793926),(1165,1639370192847233067),(1166,30790016876566),(1167,12322934001327489499206),(1168,196819561537603),(1169,8486322025807343861928),(1170,1008892084881154075),(1171,91816938897463),(1172,1026944423991435417),(1173,1121530463741853896),(1174,2629919),(1175,12987016787981905428497),(1176,9150621011627119288416),(1178,126454307012669),(1179,1080977166776877137),(1180,1288079523354763286),(1181,10552654589738923859990),(1183,3088705),(1184,125359426314385),(1186,1585320401054597151),(1187,1085494518957547718),(1188,126450682552347),(1189,12987016787981637378080),(1193,15101198369),(1194,8855148803293056737310),(1195,788217906391629963),(1197,3481959),(1199,8486326530506415587462),(1200,1657452763560927249),(1201,8486326528306452881555),(1202,100615380738099),(1203,1117024664487215311),(1204,136905305669845),(1205,1666395090623021111),(1207,1026937277300465809),(1210,1441214006924009504),(1211,1080949679992873053),(1213,2482463),(1214,131951865233469),(1215,1441238752646873144),(1216,108205613165563492789141574),(1217,13288808583),(1218,1288079523354763278),(1219,1288082825849069582),(1220,86446460955412530855272480),(1221,132502963167313),(1223,1360145914559586318),(1224,123155906691105),(1226,124523824041332732282142752),(1228,1013423728900579470),(1229,1013406134097330321),(1230,1396182408629731366),(1232,1085492869622636697),(1233,14027399318),(1234,75264672261088106744578187),(1235,72846267160992591470190726),(1236,14508844018487257410519054),(1237,2629947),(1238,1085497268139466959),(1239,1044962122311065775),(1240,132506252337312),(1242,936862535235395729),(1243,931005871798895180185370263648),(1244,932341340871843994),(1245,123705729695897),(1246,55011991514685236757053486),(1247,3514721),(1248,2892097),(1250,132506252288160),(1251,12765628834200420999194),(1253,3514703),(1254,32342123342444149682331662),(1255,3449143),(1256,1589821252104241226),(1257,963203791195251657568768147473),(1259,127007553347786),(1261,125359426871496),(1263,15503843494),(1264,3481903),(1265,96217938993297),(1266,67705712620638843091812430),(1268,123708548259985),(1269,932353985255563403),(1272,2547999),(1273,126458669998286),(1274,13208413748962376736809),(1277,3547439),(1278,1040432131183337622),(1279,8486326528305781686415),(1280,1117015865104793657),(1281,932333094467510411),(1283,14315123807345938333762),(1284,720663361889706131),(1285,1040455770549117063),(1287,824241204979908742),(1289,932341340804694166),(1292,13577312604388730871887),(1293,8302030243598126940214),(1294,3416411),(1295,1085492869623152852),(1296,124528251687765581851000857),(1297,136905372737720),(1299,4026925088),(1300,3221487645),(1301,1117024661197946937),(1302,3221463057),(1304,4868288379698048492118953758547994),(1305,13208413754460270542886),(1306,711631969956159518),(1307,1035914783498846238),(1308,1035951067315855456),(1311,126456119541907),(1313,14295687315),(1314,1117025214175510701),(1316,17594266599438),(1317,16711983288),(1318,3481969),(1319,1080987070167130256),(1321,3449203),(1322,87421711761561),(1323,1080950782457413665),(1325,75264487496387251636666507),(1326,1035927975893524519),(1327,113813010628743),(1328,1080964526017429616),(1331,416),(1333,116010826260627),(1334,8412728722437417648273),(1335,371),(1336,3416435),(1337,1360145914492403726),(1338,136346555850807),(1339,1085463728604979342),(1340,554659403109164033396363706382),(1341,136349642858551),(1343,7637740263871517638790),(1345,10067009607),(1346,29922832695026112912244742),(1347,1414193508939915290),(1348,584376614251204040031361687691),(1349,116009685147786),(1352,111830102944390724457275474),(1354,1121528814205796553),(1356,13355929156955451023407),(1357,75264524642109965081100456),(1358,72846045714492562034884760),(1359,927828394320977935),(1360,131948911779867),(1362,1085497268072161425),(1363,8523413689380797505674),(1365,11585266932798737235998),(1367,132506252443855),(1368,14295441555),(1370,131953073455153),(1371,131951059410991),(1372,101167351906355),(1373,13893181590),(1375,109412029908202684592807978),(1376,1040432681274703918),(1377,788223402808057895),(1378,11208409223),(1379,1368199),(1380,131953543487632),(1381,4169432579003828797472),(1382,103915929870492),(1383,123709018071197),(1384,116008946983050),(1390,16710967353),(1393,111230030769542853118722102),(1395,932356186829086879),(1396,1040428282691068039),(1398,1085492869623087313),(1399,24294293571),(1400,544997684231667760),(1401,1288072926217846801),(1402,11142315362309238030383),(1403,12987016787981636993041),(1405,100617461899411),(1407,15503868111),(1410,8855473083357954695207),(1412,1121528813870252208),(1415,69823878608786598065922194),(1416,1288047087694618646),(1417,96768768704678),(1418,127007687565462),(1419,7637740264971633303691),(1420,900821639964467334),(1421,788217356233130129),(1423,6752310067928769839134),(1428,247611886577231386005752512543),(1430,1612416766616289350),(1432,1720455),(1433,114363102478471),(1434,62126165319697),(1435,96725502798220954324770848),(1436,126457931743432),(1438,7416298266895443984529),(1439,13577312604388260962351),(1442,123709018054809),(1443,1013424829015400495),(1444,1085497267669303441),(1445,13208413754460270772294),(1446,1117015863494377505),(1448,67706302975003145121497238),(1449,136905574195431),(1450,74960116147105199498666038),(1451,11585037213480861949983),(1452,1080992019110232231),(1453,1558296054712582175),(1454,500915750973232424705161973518060919259202),(1455,96768767647759),(1456,1085492868750647503),(1457,9003002017000365203609),(1458,12322780866295170981919),(1460,1228883),(1461,10551893412126692425745),(1463,12323141198251194712143),(1464,11806425144171730042905),(1465,11806956639300933353504),(1468,126458669940936),(1470,114363102494918),(1471,6752310067930112245898),(1472,1085491220019650705),(1473,1085463728873529489),(1474,87421711753355),(1475,1504253408134668358),(1476,123155906756641),(1477,4462655056206179551408873255616652),(1479,126458065961160),(1480,75264487744119320432222415),(1481,428),(1484,53330005327897),(1486,720663361889706126),(1488,53199119357155448965939336),(1489,614091105974070521880817033358),(1490,1666466560019808338),(1492,16443400338),(1493,1695945),(1494,100952906816085069752877070),(1495,495231632500649524884388577414),(1496,901329760518984575619112189995),(1497,123705729687694),(1498,136903359135890),(1499,436899197539975197),(1500,113812742193290),(1501,819754099772031030),(1502,15089733908563597942790),(1503,355810211233259542),(1504,14094164121),(1505,125359158263965),(1507,1639371844329496620),(1508,87971601817747),(1509,1288115257482665998),(1510,122105197364106410166902818),(1511,13289054361),(1512,175925887369248),(1513,544988887132012576),(1514,1228871),(1515,1630361895557636173),(1516,297137347494716231541116469282),(1517,14315123789751940145186),(1518,127008761258150),(1519,15503376519),(1520,1080987069696835665),(1521,828762947421692051),(1522,1712329),(1523,679959),(1524,1666466566462398514),(1525,15503450247),(1526,1666395641519685651),(1527,544988887400448032),(1528,91279803055165100075122735),(1530,100616455241874),(1531,127005875232903),(1532,15503794326),(1533,9187564032779745624237),(1534,1026944424931295389),(1535,15503646855),(1536,136904701304985),(1537,127558852821199),(1538,136904768413877),(1543,136904701305001),(1544,3288653839),(1545,15101173963),(1547,14905419600110645796898),(1551,112443752355270242096283730),(1552,614090803521236661190160408609),(1553,1035914782559707169),(1554,96768768434215),(1555,1121528813870399695),(1556,1630361895557480459),(1557,6509953053),(1559,544997681010171936),(1560,1085463728873414798),(1561,1085463729074946190),(1562,932356186829086859),(1563,8486322025257252274310),(1564,96218408665226),(1567,936862535235526815),(1574,136904768422005),(1575,13288923274),(1576,9150670557827942441133),(1578,62126433886240),(1579,98416425255046),(1580,1040432681274695830),(1581,8486322025256245641350),(1585,96218408771726),(1588,788210208669253766),(1590,936862534161784971),(1591,87421308977176),(1592,127008761307302),(1593,1657386792259289135),(1594,8523413689381267292294),(1595,7859263322892843270280),(1597,8486326528305781686406),(1598,1360149213027319846),(1599,34154183757651457591156758),(1600,2089335797133173826439968242941962),(1601,8486326528305781694598),(1603,1080950782457413659),(1604,12322933991431280402446),(1605,10552249258074939187232),(1607,1396179110161997862),(1608,15369625702),(1609,788217906391597191),(1610,15503843478),(1611,788217906391621767),(1612,8412539555311223431340),(1613,14832787602),(1614,810742502202261534),(1615,1121528264047124633),(1616,12416573609),(1617,87421443252359),(1618,1117025214175502509),(1621,9150287705671201398812),(1622,1116976276981891161),(1623,123708950945937),(1624,1288115257482666006),(1625,74962293182692812152701078),(1626,136904768413849),(1627,100617059221639),(1628,10552186154348875866134),(1629,6457076578413041164321),(1630,932341340871843987),(1631,824246152782233734),(1632,8117288054694178029595),(1633,824246152782291087),(1634,109412078534791),(1635,510083890325488161882828259462),(1638,6457072074813548388382),(1639,1026944424327389329),(1641,1008923428546789520),(1642,12987016787981905813536),(1644,13577348635934797389872),(1645,13577348635934797389871),(1646,8892141388778314014750),(1647,131957033328807),(1648,1121528814205984944),(1649,1896078671618916402),(1650,10552465377525772836886),(1651,824246153520504977),(1652,1013423729169260689),(1653,1044936279223894046),(1654,1099008064873668765),(1659,1441214007192444960),(1661,136901480063142),(1663,128108541395150),(1664,96768768655499),(1665,792729752825061391),(1668,123708950913169),(1670,1013410532143898771),(1672,1040455772629549230),(1673,8855364996965891448886),(1674,7600878300365559554063),(1675,716156463526002742),(1676,14832787611),(1677,856711332602670283501880361034),(1680,1582191371073917348503010435743750),(1681,1008885487811043375),(1682,752189109372567687),(1683,100616925012106),(1684,13208386729564038815782),(1685,55315034689386229911437448),(1688,130303940485286),(1689,15906463915),(1691,819738701105192983),(1692,113260301500443),(1693,16175112368),(1695,614091105974070521880817033383),(1696,101167351988383),(1697,824246703410618515),(1698,96768768565387),(1701,828762947488833683),(1702,720663362090942603),(1703,788217906391654539),(1707,14462490573459618586630),(1708,1121530463808970936),(1709,12765628834200420999199),(1710,1085481323139948679),(1711,6789226074074862731402),(1712,7637780809464249835658),(1714,932341339932188702),(1717,1121523862846480534),(1718,100615447625752),(1720,8412526041763293757582),(1721,927828394523099279),(1722,1040432681274695839),(1723,13355924648408021327914),(1725,136355884990614),(1726,62266173752288553118916752),(1727,128103306305670),(1728,62871780364736984255660168),(1732,75264524642111064458494120),(1733,1026919682631073959),(1736,108203325485551235583762502),(1737,13872496542763753201720),(1738,101167352160403),(1739,8597218666330316988586),(1742,1040432681274720431),(1743,111831468007961276484829214),(1744,1396179110161997846),(1745,67707963312575267686416417),(1746,74962256262181963698995232),(1747,1026919682631098536),(1748,927840490828922958),(1749,10469236763),(1752,1008919573410086987),(1754,100059182391339),(1757,8264843986837359870045),(1758,1008905284121591904),(1759,1080950781651591198),(1760,66496823744058005491163275),(1761,792729753228730503),(1763,123314123386405014953541657),(1766,810742502202146832),(1767,824246703410528401),(1768,1035926881885814886),(1769,1630433370859986986),(1770,9150620988537844391975),(1771,1504311682318065678),(1775,8265069173412978876431),(1776,544750442628967482334200848523),(1777,1121520014622711961),(1778,79170877399087),(1782,936862535235281035),(1784,411078048925814595148352666896638757109794),(1785,10847144907794660253719),(1786,720663362091032723),(1787,788217906391629969),(1788,2069053383298060412922936460328966),(1791,932341891634380939),(1792,87421711687819),(1793,14351864145615215878150),(1794,123155772473377),(1795,1085491219147251865),(1796,5829828728713110102049),(1797,117570471175457090184601610),(1800,1026944424864284879),(1801,1026944420635943057),(1802,112443752355270242096021554),(1803,10884029392041627942946),(1804,1116979579207491614),(1805,1445718706331508762),(1807,13893034119),(1808,1116993324847669278),(1810,132506251952273),(1811,132506722214096),(1812,347),(1813,503637843795665278203456558679590902759458),(1814,549957784193497929607120731413282958934050),(1815,122406174417886809864421391),(1817,1085495068646301872),(1818,14508844018487257410486286),(1819,11806461172968749006865),(1820,1414189110893363247),(1821,1085494517279621265),(1822,1837530227933798444),(1824,123324084731801904668377107),(1825,103916131229862),(1826,10551947481161817915423),(1827,2028404384168196360188290884845583),(1828,101167352111273),(1829,123709823328401),(1830,1116992773615460380),(1831,12322785372643577421855),(1836,1288047087694618638),(1840,100617059246215),(1841,100617193644201),(1844,136905372786901),(1845,1116992772810154000),(1847,828762946549137542),(1848,8265136755452319170704),(1849,1121528813870252205),(1850,5903674262249538723979),(1851,411078048925822023393198867443441444667426),(1853,9150301219222755262584),(1857,136905372786872),(1859,1013406134097363089),(1860,87413389221911),(1861,66498483964537087903039633),(1862,16711852216),(1863,4787193422950786419168146399404172),(1866,3948013085180605751313),(1867,62871780292669494613074056),(1868,136351119769643),(1869,136905372278937),(1870,1085491215926010001),(1872,6789217058629136621718),(1876,1040455772025577647),(1878,72543814259587258091184289),(1879,8154420235271450837128),(1880,1085462078800461854),(1881,1117005969499996217),(1882,9150404814659709632569),(1887,594245071879327059109264850984),(1889,14942272563556993163270),(1890,1121528813870252237),(1891,1026919682966642856),(1892,108203104088588605979025455),(1893,136347495292971),(1894,131948911910955),(1897,98967590600794),(1900,16711606453),(1903,9150404794860177719312),(1905,10552618535647231336462),(1907,8486452642841458229398),(1912,15100780689),(1913,125359426363537),(1915,7859263336086982803592),(1916,824246703410618513),(1923,8523224525001301680266),(1928,126454307012635),(1929,74962256293718160435437736),(1932,9150593952648576835612),(1934,1414163271698866205),(1937,11585361481452877111327),(1938,10604478491),(1946,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e411f85470dbd 0x2f945c742878796 0xc3454d429988e2 0x2e3a161c23719c2) (w 0x11c41618299152a 0x19d431e85810192 0xa661e585f906c6 0x19411f82911785)) (q (w 0x1ef40c842918532 0x14b433c88d511d6 0xa4424680c90a92 0xa1e14c828700ca) (w 0x2f0a148c851128d 0x17e42c08291047e 0x141409181208523 0xa1c11e864309e6))) (q (q (w 0x17e41e582910cea 0x21345e08a7a8243 0x141409187470c1e 0x13cc09088e30662) (w 0x8f414886750c86 0xa1c1e585f900ca 0xa4657a890c8243 0x1c4c4fd886f0636)) (q (w 0x291408282f30c82 0x1941b18121194a 0x1412090c03d050e 0x99c01e42879dee) (w 0x48c14385d68533 0xc5430e80cf0532 0x4842fc823f042e 0x2f7c1498286819f)))) (q (q (q (w 0xa1c0918298850f 0x291430e861b15da 0x8fc06782131692 0xd8c11e83a90bf2) (w 0xa4c0b740cf846e 0x2fac14384e101ee 0x5be30d81411782 0xd8c1d485f9148a)) (q (w 0x2eba14cc23d046e 0x138407b8d19198a 0x15345e0850909e2 0x35ec14c82c50cea) (w 0x33c10382050282 0x8f41d481210bf2 0x5f2067c23706c6 0x19043628c8b1e4a))) (q (q (w 0x41401e812100ca 0x48c612810681ef 0x2ac414380810466 0x282c1b08aed1d66) (w 0x3dc522861d0c36 0x39ac3428f250426 0x17e411f8211040e 0x8f41d485810242)) (q (w 0xd8c0678331046e 0x2c3c17740f7807a 0x14fc55881051862 0x187475980cb0bae) (w 0x3c9418a879f148a 0x8fc11e82170d0a 0x5bc62841078bf2 0x8f41d485f9061a))))) (q (q (q (q (w 0x85e11b836302df 0xf410b817d0209 0x5be11b816e842f 0x34441798a890171) (w 0xefc4fd8f1105be 0xa7c34b86410eae 0x1dc27b816f020a 0x50410b817503a6)) (q (w 0x8dc11e8107040a 0x48403285f9047e 0x3dc01e83310b02 0x33e0678a7506c6) (w 0x104a07bc8d11039 0x104a083c36305e6 0x16c41ff847b1822 0x5be06d8735048a))) (q (q (w 0x323a10bcbd50321 0xd8c15c858102de 0x5be24686410dee 0x5bc07b84b91539) (w 0x17e40838a450c3a 0xae401e812100ca 0x386a067c363019e 0x20a40c187ab078a)) (q (w 0x48c307410791ba 0xbaa119c1cd02df 0x41414b830d124e 0x8cc0ba817d077a) (w 0x41c0f183c5097e 0xf419880650242 0x8cc37e8a668467 0x8ce1b182b9019e)))) (q (q (q (w 0x323c40f8c110cc5 0x8d407b86f7078a 0x23c211ec64103c6 0x393437a88e3078e) (w 0x8fc1b1823d0712 0x33c01e812100ca 0x3c944fd8bf0847b 0x4140be864102ea)) (q (w 0x9aa143c2f3061a 0x73c4dc870508fe 0xb4214cc1751e4a 0xb162c08073154e) (w 0x1a12152c2a51bfd 0x1b0c4e78c8f1796 0x1dc38186ff048a 0xb043cb8a8705d6))) (q (q (w 0xa942c182c5077e 0x12bc14c817d020a 0x186c246823d0f3e 0xd8c1438a450c3a) (w 0x160409080650bf2 0x33e11980cf007a 0x1940678a75020d 0x1cb2032c03d0242)) (q (w 0x23744148183078a 0x207a067c03d0242 0xedc2bd83c51aee 0x1e4434e87851e22) (w 0x324198864101b6 0x48411b8923052e 0xf42c080650586 0x8ce2fc80cf06c6)))))) (q (q (q (q (q (w 0x194478887b51d91 0x16cc119810502fa 0x19416181210c36 0xd8c2fc803d0b02) (w 0x93c35e4233819e 0x4140be829f1e22 0x48411982f3061a 0xf42c080650586)) (q (w 0x19606783630bf2 0x1ea43bf83651c29 0xe0c1c286cb0d2a 0x486500835c819f) (w 0x15b2119c92511a9 0x8f61c485dd127e 0x13e40b68b191d5d 0xdb46f9836a850f))) (q (q (w 0x5be0b78e748533 0xcc40b78bc902c1 0x5860fd81d5070e 0x17540b08ef90325) (w 0x7542a38b89081e 0x20140f6882482c3 0x1e8c35c83731de6 0x32ec432416182c2)) (q (w 0x227a0b7c0a7015a 0x7de0c9889b03ee 0xb1600a81fd10c9 0x3622163c3c31c55) (w 0xc347418b5306be 0x23d441a43118622 0xcfe06988ec862b 0xf621adc3890ad9)))) (q (q (q (w 0x35021afc6410e26 0x152c1b0c1d50702 0xe9a1b2c2fb144e 0x16541fa83bf078a) (w 0xcf41b243a78b26 0x350c4858d5e86cb 0x289c412838103aa 0x1f8c1838a2d06be)) (q (w 0xe9c1b281051336 0x132c6e6436582a6 0x90417982f90c42 0x164c2c8823f0476) (w 0xd7c1b08a268753 0xd9447e8d3b05e6 0xea447e435f874e 0x12342f4436185f6))) (q (q (w 0x164c2c889ac86cb 0x373426583548753 0x8ec1d488c915e6 0xdfa1aac23f0482) (w 0xa9c12280fb09d6 0x1ed41aa88fd11f2 0xc8c5c986c30ca2 0x3744482803d0d06)) (q (w 0x8fc120823b074e 0xd7c64e88d9031a 0x90411d823f01e6 0xb8412285aa86ab) (w 0xdfe2c8858f0122 0x27841bf8c031191 0x26bc082836101b6 0x163c1af8c9d06aa))))) (q (q (q (q (w 0x8fc120823b0b22 0xe045258eb486ab 0xd7e11f823b0482 0x228c1d3818d0e59) (w 0xd8601e88d906aa 0x1cb46d08e8903c5 0xd84421835f074e 0xd5445186410dee)) (q (w 0xe043e44355807a 0xd864e083de86bf 0x20121bfc0b10125 0x7ec35088a3017a) (w 0x289c412833102ea 0x239c6158697098a 0xbcc1d3c10506aa 0x289a1d4c8f91a76))) (q (q (w 0xbcc18987e303fa 0xd5447383a91a76 0x328c063886a8753 0x1a840b08dcd1c02) (w 0x123433c81d503fa 0x19d4412852d1c4e 0xfd41d483bf078a 0x16441fd83f90b2a)) (q (w 0x8fc120823b0b26 0x31e01e835511ce 0x1c0aac155196d 0x16442c789af02c3) (w 0xea6063835511ce 0x3732001c0030cf1 0x7f4350813913c6 0x239c11f82410476)))) (q (q (q (w 0x387c003413986aa 0x24141ff8d9087b3 0x232407985991922 0x239c1fd813919aa) (w 0x23f432887b506aa 0xd5c3af852d018e 0x292c1d48eb481e7 0xefc09c856d0702)) (q (w 0xd5c38480f30cea 0x90411d85930b2a 0x3ce47c803d047e 0x1a1c76184d90ed1) (w 0x1f0c347822f0886 0x646e8857b0492 0x19d44c785ab0a5a 0xf041e189fb048a))) (q (q (w 0xe9c32086bd077e 0x3cc08282fb053e 0x163c01e800111f2 0x164c2c885850b2a) (w 0x90411d88b710ce 0x31e06388fd047e 0x382443240f39282 0x8ee4c880990273)) (q (w 0x1f3c15583811769 0x19f442681051ada 0x8fe01480fd1aca 0x91442485b30dc9) (w 0x16046388c271806 0x12346b684a5109a 0xa43ae805913ae 0x4143e782f9047e))))))) (q (q (q (q (q (q (w 0x8fe03b80fd1aca 0x14b43b485471e49 0x66c269856f107a 0x197470c4241818e) (w 0x15fc6df82350702 0x13c4557856f0976 0x9060a3824109e6 0x44e495811313bd)) (q (w 0x44c4268e1900d9 0x2e2441f8d6d1092 0x9041f984f3028e 0x14cc4e8856880db) (w 0x17424681ab1022 0x122c244843700a6 0x13fc269823f0432 0x20fc07e8e1f0eba))) (q (q (w 0x13d40a382411712 0x37b211fc83d09e2 0x1d7427f823f097a 0x138403680fd1c3e) (w 0x784524406d81fa 0x122c03b80990fea 0x51c70f80fd0246 0x26440cd8574847f)) (q (w 0x48c52480c703aa 0x90603b806d047e 0x1dc03681231491 0x7540d585568557) (w 0x15402682ab06ab 0x13c427a806d047e 0xbcc30442418482 0xaae73782eb0702)))) (q (q (q (w 0x2a2c11480b50afe 0x3f409180770482 0x1b411f81471c3e 0x90603f8a48847f) (w 0x1d3a11fc23f0915 0x1f7465c82eb831a 0x15fc2698241086e 0x48c0368147047e)) (q (w 0xbae17589388483 0x13d40cd43a78fba 0x14b468d81b10432 0x134c29585251b56) (w 0x22521d4ce29018e 0x6fc0dd839100f6 0x190438986c507be 0x217c46b87ff0786))) (q (q (w 0x15fc1df83a91162 0x1ec2bf8a2680f7 0xbcc1d3848900a6 0x31a402f805d05da) (w 0x90408280fd1c3e 0x8fc21b81470afe 0x1ee09184d300da 0x2a2c11482ab0169)) (q (w 0x15fc03d807700b2 0x387c03680fd0246 0x298203dc23f028e 0x31a425e810501a6) (w 0x3f470f83810912 0x48c3fa81e109ae 0x51c70f806d01fa 0x1f419f424180f6))))) (q (q (q (q (w 0x4145c484f31256 0x25bc25e84b713be 0x387c24482f10976 0x2641ba8381028e) (w 0x8fc120805d00f6 0x8fc120805f018e 0x2a842d98c728483 0x18bc51c80070cbe)) (q (w 0x1944061879314a6 0xde4082832306ae 0x134c09182f113be 0x13cc01e848d1c3e) (w 0x23a42da87ea8557 0x197c03e88f111da 0x259a19fc24516b2 0x387c155833f0226))) (q (q (w 0x12dc5c4858109e6 0x122425d896f097a 0x264120814700da 0x8fc02e805f00f6) (w 0x36ac061406d818e 0x9040368e6e80f7 0xd52036c0fd1c3e 0x6aa089c055009a)) (q (w 0x83411fc05300ba 0xaae1058dc08483 0x1b219fcab517a1 0x1fc76f406d89fe) (w 0xbc203fc4bb168e 0x28d44b5435587da 0x194452984d3007a 0xdd60368837108a)))) (q (q (q (w 0x210452782ab0ef9 0x15946ff43799072 0x30d41f6805d06f2 0xbc0ab8c751aca) (w 0x13d42788c71189e 0xdd434485990b02 0x13fc03680fd0246 0xde6175889c86eb)) (q (w 0x160463a85650485 0x238c1c481a68487 0x30da175c37905d6 0x90c13880ab07da) (w 0x4d403d4243989e 0x264245805d0556 0x55c5be8243149e 0x1b40918c4f005e))) (q (q (w 0x13d41fb80fd06ea 0xbe27f859909e2 0x32c203dc0ab06a9 0x122a04cccb90556) (w 0x8fe0d5823f009a 0x8fc6d582db0381 0x26604c81d50326 0x26402a805d0915)) (q (w 0x1ec0828b930d86 0xdd4091800902ae 0x166427884f501fa 0x1ee036802f09fe) (w 0x15ec328833119c5 0x122a04cc7af0eca 0x26442a41c18052 0x134c03d844d0382)))))) (q (q (q (q (q (w 0x13fc2cc83f701fa 0x1b42c0802f18e2 0x794524402f807a 0xa40528d65002a) (w 0x2ee407e812300ee 0x1edc226407b89fe 0x12b40964099890a 0x342405a40998132)) (q (w 0x1ec04c802902ae 0xbc27f806d01fa 0x148403f8a488053 0x1ee25c84bb020a) (w 0x1fe424868501a5 0x13c42b881d500f5 0x48c1ce80c70336 0xbc036802909fe))) (q (q (w 0x3f464d856e80f7 0x59c2b84099805e 0x2640cd84f1176a 0x240ab802f00f6) (w 0x31c07e806d0052 0x155c120848a80f7 0xbac29040998226 0x2642b881670cba)) (q (w 0x12e423184f509e6 0x10dc25984bb0336 0x1ec0558c350912 0xbc014800902ae) (w 0x134c091806d09fe 0x30da014c0c701fa 0x2b9c02f858101d6 0x3f40a884ff18d2)))) (q (q (q (w 0x104a017c0290166 0x5442c08c751256 0x12e425981d5040e 0xa40cd8b4709e6) (w 0xbe063802f020a 0x15c2036c4ff13d5 0x31c0cd84f1005e 0x15d40e28488805f)) (q (w 0x54c017802909fe 0x54c014402f8052 0x78c1d6860e80f7 0x20041c38a390f86) (w 0x9aa04cc89f11d6 0xf42c080990136 0x48c44f815109fe 0x10dc03d802f0052))) (q (q (w 0x14cc0d88caa8133 0x15ac2b483bf195a 0xd5c384875f0ada 0x13c4226805d00a6) (w 0x12345b084af09ea 0x117c00a4053818e 0x12244da810500b2 0x54407e8053187e)) (q (w 0x264078802909fe 0x21541c387f4802b 0x54427f865d134a 0x3f400a83810572) (w 0x31fa00ac07b0052 0x21543b28105049e 0x1dec1188c6f14fe 0x54403d80fd0246))))) (q (q (q (q (w 0x3f45da40538052 0xdbc02cc3810572 0x2dc440340998246 0x26604c824f160a) (w 0x264454805901a5 0xd5c3848651139e 0x26661b810480b3 0x2a40a8807b00b2)) (q (w 0x255a02cc02900a6 0x31d421789191d5a 0x16419c85811806 0x54403d802f01fa) (w 0x112402f802900a6 0x50400a805300ba 0xa7c3ab40158052 0xb2c6dd867880a7))) (q (q (w 0x2a40e289e5091a 0x122c24180a3038e 0x5441fb84f509e2 0x11c400a84ff09c2) (w 0x56017802901fa 0x122c21b852b10c1 0x3f42698175038e 0x29cc3d7402f8052)) (q (w 0x13fc01781cf00ee 0x2e4c320875513f6 0x540c9824f03aa 0x3f453f810500f6) (w 0x31d43b2402f8052 0xa453f807b005e 0xa40a880fd045a 0x540ea806c805f)))) (q (q (q (w 0x138200ac029005e 0x31c1fe402987ee 0x16606389a6805f 0x2bb202fc0c713b5) (w 0x31c009406d818e 0x4606380108027 0x2f0a006c0c70019 0x31c667407b818e)) (q (w 0x3ae0638a1e816b 0x34fa07ec0c716c1 0x31c7094113818e 0x55e0638da6825b) (w 0x19320b3c0c714d9 0x31c5fe419b818e 0x70606385d68363 0x3bca0e2c0c71ae1))) (q (q (w 0x31c37a41c7818e 0x79606389a0839f 0x3b1a118c0c71251 0x31c4b7423f818e) (w 0x90e0638c988483 0x2e42138c0c71b15 0x31c6c442ab818e 0xb6e0638e108597)) (q (w 0x10aa175c0c71745 0x31c0664339818e 0xc3e063830e819b 0xc420f8c0c703e1) (w 0xda411a40c7818e 0x41414f87c28623 0x32521b4c3e707c6 0x25aa1bacaff002a)))))))) (q (q (q (q (q (q (q (w 0xde653783e507ce 0x22ea1cec85110f5 0x29bc317436986d2 0xde61bc803c874f) (w 0xc1c060815f07bd 0x11f439c86a70e26 0x18b2060c3e307c2 0x194c1d9871d0c76)) (q (w 0x17ac15a85f50f16 0xf8c458852b15de 0xfac1f283e907ce 0x1c4c06088bb007a) (w 0x29c43c08a1d0e72 0xf8c1f0847d0e62 0x8043ec84990c1a 0x73403b87fb03aa))) (q (q (w 0xf8c1f086e914aa 0x3061bc889902a6 0x6545fa8ac50e0d 0xde444c8153032e) (w 0x126428b860c82bf 0x1fec1f183e10182 0x8043ec81d514aa 0x22640a9815f039a)) (q (w 0xbe40ef40c186f2 0x30445780b31106 0x1f640ea86e900ee 0x54c0af81cd0402) (w 0x30645983791132 0xf41f283e7074d 0x23420efc32302bf 0x54c0ef837b0702)))) (q (q (q (w 0x2264060881b03ea 0x3c72060c8b306f2 0x1ed44c041df878a 0x7d60af86510646) (w 0x20e40f483af144d 0xad6060815f1166 0xbcc16c82ef1105 0x1dc2d28245056a)) (q (w 0x194452480c30f6a 0x20e40f483e707c2 0x48c45c88b30182 0xf9c1f088b903ea) (w 0xda20fac3791132 0x48c26b42b585a6 0xc8c14b89fd0e66 0xf9c1f1815f0f86))) (q (q (w 0x2264060883903d2 0x220c0fa88b306f2 0x73a060c8bb056a 0x1b5436383c30c56) (w 0x9e412a8649117a 0x1ed42d289211696 0x57c33b8651068e 0x215c45a83e707c2)) (q (w 0x3041bc83e5000a 0x22e401e836905a6 0x79456640059182 0x367472180e10756) (w 0x18c4191867513fa 0x16a453786270c5e 0x2f74288805f1e26 0xf9c00282650b02))))) (q (q (q (q (w 0xda4060803d07ca 0x1f62002c3791132 0xbcc18382ef0196 0x75407d83811596) (w 0x15bc2b88cfb091a 0x205c2d9805f117a 0x3042c089af17ba 0xda41bc889904ca)) (q (w 0x16cc32c40c1800a 0x194431887b51242 0xf9c06088b90cee 0x16002803d07ca) (w 0x6f2060c6710add 0x18ba065c0870316 0xf7a070c59f1506 0x2e220afc1bd125a))) (q (q (w 0x80477c418b82f6 0x7f41b0892e839f 0x141e9800283eb 0xbec17b86388007) (w 0x339c66341fd8576 0x5240ca800f0016 0xbd41a1869484f3 0x60430781e310f2)) (q (w 0x140fd83871732 0x7b60f687aa856b 0x1c2467b8a2b03c5 0x3acc069432386ae) (w 0x22843b54361919e 0x244170821f0622 0x36c4f08641177e 0x150c0174311800a)))) (q (q (q (w 0x138c36e89e91c96 0x16d424a849715c6 0x2284452869515e2 0x9dc6ea82b10636) (w 0x293417082df043e 0xc8c1a480db13c2 0x34c15c836105f6 0x3cc44f4369800a)) (q (w 0x22b44528af1092e 0xae21bcc2b905f6 0x13a42e143a781e6 0x28046d2849719aa) (w 0xde46178385074e 0xd241b480831cd6 0x2e4c4df80db01a6 0x1a1a1b4c3610646))) (q (q (w 0x226002808f0112 0x2f6c04483ad05c5 0xdac18d80e70686 0x2c1448b8a2b06de) (w 0xda447d88751152 0x278432889cf06c2 0x78a044c32301b6 0x382c1dc434386be)) (q (w 0x182c36184930196 0xd7e0028b930caa 0x157c1dc841f0321 0x27c40dd4369800a) (w 0x4b4476436b86da 0xde6424843303d2 0x5b20c7c18f1c9d 0x4441068763051e)))))) (q (q (q (q (q (w 0xe9e4be81e2851f 0x1b0c1d4c2d71cb1 0x21245c98535035a 0xf8652b897d1056) (w 0x39621f1c2d312bd 0xcac157827b017e 0x6b41d385350d86 0x21d45c980c30d06)) (q (w 0x25f4415884911f6 0x202a05fc00514ae 0x321c05f43e583c2 0xf9e268898e817f) (w 0xfae08283e9921e 0x27845398e470d79 0xf921fac00501b6 0x15ec487437986f2))) (q (q (w 0x233c142890e87cb 0x81405181ca87f3 0x7fc4be833e87f7 0x1a9219fc1d5040a) (w 0x81c41588ed17c2 0x2c6c0e68a5503aa 0xff609b88df1426 0xd5c384833f0399)) (q (w 0x2f0209bc3fd026e 0x4de09b833f8202 0x15e21fec2011bed 0x104e58a8c7509a6) (w 0x104c5828387191d 0x4dc405800b020a 0x29c432086f70662 0x30da209c8a914ce)))) (q (q (q (w 0x2cc64a817511c2 0x2c45484131426 0x7541c083a68827 0xa2c65e8d61032a) (w 0x1dca145c413001e 0x1ba403b80a3156a 0x258c07f864103aa 0x3254082800b12be)) (q (w 0xa2e01e84130516 0x1a0a1d3c1d51791 0x60c0f6841392ca 0xd5c384882b12fa) (w 0x10ae1c381ec882f 0x602145c14b0515 0x2e64376865305fe 0x80410187e911da))) (q (q (w 0xd5c3848bc903aa 0x4dc40588fb10ea 0x1414588cf11be 0x80c5f08b6e85ff) (w 0x2e4c4e58bc9039e 0x65417f88a90292 0x105a145c28b119e 0xa2c09b880b0292)) (q (w 0x1c24215414991be 0x20ac09b880b06ae 0x4de0a488a90516 0x15d20a4c20d03e1) (w 0x1d8c147803f0862 0x2a84198836a8517 0x8440b38574851f 0x35da0b3c49b0246))))) (q (q (q (q (w 0x12aa17fc43d1762 0x382c39f80cb00f2 0x1429783b90e36 0x10ae0028690882f) (w 0x2d72217c0050d25 0x143ac4431800a 0xfbe00283ee8867 0x281a224c0050e3d)) (q (w 0x143904463800a 0x11ce00286cc88d3 0x1a2a23fc0050d0d 0x145de4483800a) (w 0x12560028c80890b 0x38ba252c00510e5 0x1470544ab800a 0x12ce0028e02895b))) (q (q (w 0x14e225fc0050be5 0x1476144c3800a 0x5a60028168898f 0x371a264c0050ed5) (w 0x143a844d1800a 0x1366002871689af 0x2ca2192c0050649 0x1434644db800a)) (q (w 0x139600284e489d7 0x43a279c0051a41 0x1443f410f800a 0x606002818089f3) (w 0x274a27dc0051129 0x1408f4507800a 0xee600283b8823f 0x2122002c00508ad)))) (q (q (q (w 0x1c242b6445783d2 0x14d60d08daa8a4b 0x15c2022c55d0089 0x370c58940cd819a) (w 0xaae25c82aa8a73 0x37820eec1dd09c9 0x6d439e44e5801e 0x150e19a882c8a83)) (q (w 0xec65e883b105bd 0x1b0c38989fb037a 0x20ba2a4cb930c82 0x5e40d6454d8566) (w 0x8de11b826e8ab3 0x289c2b683071cd5 0xb7a137c6410e26 0x36a2aec2f90106))) (q (q (w 0x78a2afcd2912b6 0xc4c26745638702 0x27453b44cf84ca 0xf8664383e0813b) (w 0xd42220c4411851 0xe3c31b810b0652 0x120c23986c70782 0x1dea085c2550daa)) (q (w 0x29540ff8197192e 0x212406f81271016 0xf0434784ad08fe 0x49e43a88fb12fa) (w 0xca6424837914ad 0xd4634183670185 0xf0c4ad8a53019d 0x36c32882350af6))))))) (q (q (q (q (q (q (w 0x23ec487831b144e 0x11c36b436790ea 0x1e4441983c306f3 0xe0c1c283310d06) (w 0xa8459b832488e7 0x1e4441987090dee 0xd9c2b2c3570c82 0x243c43a88fb1212)) (q (w 0x233c2b284da8ad7 0x21d447d856b06ea 0xf0c0f14565921e 0xa3c09888df0aca) (w 0x11fc34745659542 0x160e6928a7e8af3 0x280c3828cbd14fd 0x163e4f181048b0b))) (q (q (w 0x164603583cb0365 0x8de15482371871 0x33aa2c9c42709d5 0x15cc4ca83810b66) (w 0x2f622cac357046a 0xf7c4a58349084e 0x109e384875f17a2 0x6ea095c12b06d5)) (q (w 0xe2c09541bb8d76 0xd4e1a98c588257 0x57a1c5c04709e5 0x8fc1c0873300ee) (w 0x99473182f301f6 0x4ae198812a8b4b 0x16de54389ab06b5 0x19e22e1c4ad0771)))) (q (q (q (w 0x272c247847908a6 0xc5c3e244539726 0x6f404685ac88f3 0xe341a7856c8ba3) (w 0x145425f434f8c76 0x252c2b48b3f0a1e 0xbec26487670f36 0x17422b4c4970122)) (q (w 0x105e06181bd082e 0x2342b6c4830d59 0x174606589851272 0x12b41af850d08c5) (w 0x174e5c986c30196 0x123c2498497082d 0x105e5c987550d86 0xf041e182750611))) (q (q (w 0x124e1ad831b133a 0x4122ebc0811065 0x132432045e18a7e 0x5de5e481768be7) (w 0x4a2facbe50361 0x14122c8c1110b22 0xdba197c32f18ee 0x137612784dd0246)) (q (w 0x5c428480270525 0xf9e1f388ea8527 0x5460a881d50505 0x23a2141cc390209) (w 0x8c28446019846 0x5440bd4023804e 0xbc4144823e804f 0x1384281417b85de))))) (q (q (q (q (w 0x2c08b85710362 0x754013814502d6 0x9c0a2832f0046 0x9e011800b03aa) (w 0x10445988029005d 0x5140b581170016 0x4d45c4802303aa 0x672011c151004e)) (q (w 0x7540e686b9067e 0x742013c6b90282 0x38140a08027012a 0x5da013c1d50d72) (w 0xf2014c02703aa 0x5bc3d7810502fa 0x7340e88bc902ea 0x73c0c9802303aa))) (q (q (w 0x5040224145804e 0x9c7008029028a 0x8c1d382c48053 0xa42ea81d503b2) (w 0x17d42b84027804e 0x268c278802e8053 0xa41b981411782 0x2b42022c1d50ae2)) (q (w 0x2f045d981cd00aa 0x1120a2c3730282 0x254c0ea85710a8a 0x11601381d5028a) (w 0x9a0a2cb830209 0x1e8a013c045038e 0x54601380459de2 0x5b40b5803903ad)))) (q (q (q (w 0x5be792872c82d7 0x99a0a8c0f302a1 0xa20cec72d07a2 0x9c0a8855703aa) (w 0xf2c1e480108053 0xffc0c8869e82a3 0xa43a28561091a 0x33040ce41d7804e)) (q (w 0x1424280812309e2 0x67608b803d03aa 0x18c0ce81d70b31 0x264409a80230272) (w 0x2e240eb8bcf0326 0x14220cec0270052 0x2e240eb819d0276 0x5aa014c0270052))) (q (q (w 0x1ec33a8b63002a 0x17a46c985ed0c62 0x16d41ab87930f62 0x7545a680070d0a) (w 0x4d45c481171322 0x25a4300845703d2 0x25a200ac3750046 0x107c519416b86ea)) (q (w 0xba43a582450a32 0x1cec1a382970e32 0xf4c1ea8683035a 0x181403080a505e6) (w 0x2d346108931020a 0x1e4c3d887b502d6 0x23b40c683570ca2 0x5443188e5107e)))))) (q (q (q (q (q (w 0x90427183750c02 0x1d140ac84bd096e 0x12340138b891322 0x5242ab40158052) (w 0xa400a84bb0afe 0x2eac0d84015804e 0x7544c885570aee 0x9c00a80f30053)) (q (w 0x566052810480c3 0x29443d8d331861 0xa4052877082d7 0x28cc1228015004e) (w 0x12241ff816b0652 0x19443da80a5090e 0x18045a680150052 0x64a052c02700c2))) (q (q (w 0x187c1948c8309ba 0xe406283810bb6 0x4ec088876302da 0x4d401181d50476) (w 0x19443da86410dee 0x4143008b4d0052 0x93c647803c818b 0x320c0b681930702)) (q (w 0x8c0ea813b0222 0x3c8c41f416b820a 0x64c0a3809312be 0x36434f82f315ea) (w 0x3140b5813900c6 0x27ec37b80a5020a 0x75453386410dfa 0x4d400a80290046)))) (q (q (q (w 0x1843008b4d0e8a 0x1d8c09c40a5804e 0x4d4052803b1d2e 0xa401181d500c2) (w 0x2e22030c027002a 0x9c0148061008a 0x9c0c54029802a 0x18600a8952808b)) (q (w 0x29643d83f30cdd 0x142404b813b0271 0x2d2c12283ff05e2 0x4140528329054e) (w 0x179414b829f0bda 0x1a7c2bd843d157e 0x2d343a289910046 0x19443da8a670f02))) (q (q (w 0x11a2052c5610c02 0x18405240c58d2a 0x1140148015004e 0xe40a84029807a) (w 0x6ac0d9819f01aa 0x4d45d5807a808b 0x64a052c1d50aea 0x48c0a3838104ce)) (q (w 0x1d8c3bb834b0cc2 0x2de44f9803b0b32 0x4d4011803d014a 0x7542ba8b891322) (w 0x2ed467f8660814b 0x51c0c982670702 0x5ae011834b0246 0x2ac42828b3d0d69))))) (q (q (q (q (w 0x4d40b5813b0222 0x3a2a0b5cb891322 0x2ac4282802f0202 0x19620b6c13b0222) (w 0x14245d483ff165a 0x5440cc419d8a0a 0x19443da819d02c6 0x3a5c34f80390af6)) (q (w 0x5ac5d5816d0272 0x18044c881350046 0x7542ba80a51712 0xf401380150052) (w 0x2cf403d816c8053 0x296088813b03aa 0x754052828b1321 0x76c09d80270046))) (q (q (w 0x1ea052c0270276 0x18409a80290ef2 0xc4c0824111804e 0x540ea80448277) (w 0x8c052813900c6 0x9c0308991026a 0x125c4e640458222 0xc5c34f83eb07ce)) (q (w 0xc3c03b8151020a 0x58c06e80d505e6 0x15843a2801503aa 0x4e4031802906ea) (w 0x4544c88023014a 0x9c0308135008a 0x37414481708053 0x75401481510072)))) (q (q (q (w 0x29409c8063002a 0x18409a89910046 0xb247474029804e 0xe401d8011005e) (w 0x368c0cf80d501b2 0x11408a81170052 0x264409c80630222 0x8c0ea8061026a)) (q (w 0x62c0528015004e 0xad44304011804e 0x93c1c3891c802b 0x7443b2812318de) (w 0x29fc0518c75020a 0x8e386822d10aa 0x744091801518dd 0x565e4821d0e86))) (q (q (w 0x1d943ab829f0f5d 0x9c03b8014804f 0x2172013cbc910ba 0x73c42a8023002a) (w 0x8043868e011792 0x218421e87ae802b 0x9ac1ff847d1792 0x5403b8b931396)) (q (w 0x8b442a8105004e 0x2f24700802310ba 0x560e782010e1a 0x48c37b8ac306dd) (w 0x74432083871732 0x544f180a107ba 0x5dc70088550452 0x73c100870d1792))))))))) (q (q (q (q (q (q (q (q (w 0x8e6ef8a78802b 0x1132013c2fb0be5 0x2f9c3b4402980ba 0x17ec2e940398186) (w 0xee1ab875f0e8e 0x2456384f71871 0x1760468484808b 0x18632a898b0e75)) (q (w 0x14c464784491799 0x23dc438863511ba 0x143428986410dee 0x323c2cd857c80c7) (w 0x11243b6853101de 0x29611786950e56 0x294193878706d9 0x21c403185dd04fa))) (q (q (w 0x29c41ab87b111ee 0x144c32086f714ce 0x243a031c2b70a1a 0x17742d986070c3e) (w 0x241a052c48d05e6 0xc24466824f06ea 0x9d408f849f091e 0x191c31a8003122a)) (q (w 0xadc0318679014a 0x21c4286886f03c6 0x1ec4384836311ee 0x199a001c64506ae) (w 0xb7200cc0190036 0xc34082406384f6 0x3561e18e76814b 0x2c4a06cc3c317a1)))) (q (q (q (w 0x63446a40dd85e6 0x12e1e7804a81df 0x3c4a088c3a31d41 0x1a04484411f8a22) (w 0x128c32a41399196 0x21242eb87e882c7 0x87c171416b91be 0x48c0dd41718442)) (q (w 0xf145b9874d0e12 0x31620bbc82111da 0x385c14c418b82f6 0xb8c37082e0833b) (w 0x9941a9818a833f 0x20640ee889c8317 0x14a20d5c8a110a6 0x20ba0d6c67908ea))) (q (q (w 0xcc440988230926 0x1bdc38981ad0a66 0xf142db41b18c82 0x6ac0d888e3103e) (w 0x2dac03b818b0242 0x28743618713037a 0x2e4c32081050246 0x17fc29f80c314ce)) (q (w 0x4866d581b5026a 0xf209ac39503d9 0x1dc0c541218242 0x1b0c06181bd0246) (w 0x6c60c681ab9726 0x123424c84cf0fb9 0x14345c384328367 0xffc0d98bd317de))))) (q (q (q (q (w 0x235c4e585811d52 0x238c5c989bf0aa6 0x6ce0d580ef0362 0x244c1af84ad06d1) (w 0x1b0c0658903115a 0xc8428241bb9726 0x23da0ecc8a703af 0x174c3c4858705fe)) (q (w 0x6ec2a981d9095a 0x32c4df85fb035a 0x48c5c986c3037a 0x124a0ddc2250186) (w 0x2394478889f0662 0x6345b582250376 0x299c3c08a1d0bfe 0x1bdc3898b930d86))) (q (q (w 0x6840d982d30c82 0x126403a41db8242 0x238c44e83310926 0x76c42f88d711aa) (w 0x4840d085ff0366 0x1c4c5c989cb0d86 0x4416986410dee 0x486286846880eb)) (q (w 0x4140d9c0911065 0x9620edc01100ea 0x170431983c1047a 0x1dfc2348bdb0daa) (w 0x74217847f0906 0x7c5b241dd85ee 0x38b4391842b088e 0x77453982e30766)))) (q (q (q (w 0x6240c282f705ea 0x114c29f8ce50762 0x23543a288e30aa6 0x2440b881db11ae) (w 0x1c4c4fd8075020a 0x29c436189cb137e 0x6d45338b930c82 0xf423885ff0b2e)) (q (w 0x22b40b3845a803f 0x124c0f2882280eb 0x764198849b03be 0x62c04085ff044a) (w 0x1d4082812300ee 0x1e0437b81050316 0x48c03b86fd143a 0x299c320853f0e12))) (q (q (w 0x11c41ab87471066 0x15b203ac18d003e 0x1d20b3c335072a 0xae43c140758022) (w 0x76e21c881901e6 0x177203ac0750079 0x16cc1ca81e3065a 0x151c4d785a90ffe)) (q (w 0x9946d5858103ca 0x7761ab87b10356 0x183c4bf81e51a6d 0x6d444e83310712) (w 0x15d20f4c6410e26 0x1f7410ec4cb041e 0x41404884f90e6e 0x77646b885f03ba)))))) (q (q (q (q (q (w 0x1e740f081e50ffd 0x7740f441e1836a 0x1d4471803d03c2 0x35cc5fa401f803e) (w 0x305c1c9823480eb 0xcac1e184ab045e 0x1a745ab84c5066a 0x6ac3208833020a)) (q (w 0x216c69c88d3119a 0xdd400f81b5118e 0x9d4150832483bb 0x1e4464781310786) (w 0x1d1c41985b70636 0x234c466889b1d66 0x6d4463885b1a72 0xdd40f0c6410dee))) (q (q (w 0x77601e801f03ba 0x77400f83751185 0x6c42f0401f8022 0x160408f41b1831a) (w 0x7a60c685e103bb 0x1ca414f8445030d 0x27ec3478e770ada 0xe541c783930786)) (q (w 0x190422880850116 0x9c0698c550e8e 0x234c0ee810505f6 0x7a446788c710b6) (w 0x7760c683630b2e 0x7a629f81ab0209 0x7760c681dd118a 0x32b408281470279)))) (q (q (q (w 0x235424b86811116 0x4f646188e311be 0x1a3a0eec01f03ba 0xf040238305095a) (w 0x136c41987470786 0x245c19886830666 0x634481887d115a 0xec289835e8453)) (q (w 0x138427a81988077 0x82c282877902da 0x28ac01d828e82db 0x8a4454887511f6) (w 0x2fb421f403b803e 0x12fc50c85890c8e 0x134c0c8891f0446 0xc04284850507fe))) (q (q (w 0x1e4c538808d0246 0x144c28686a91396 0x299c41987470cf2 0x125c3408b9306ae) (w 0xee00f82290076 0x57c0fa80790b85 0x1ec0b687db060e 0x10b428981230ef2)) (q (w 0x1a641b587fd077e 0x3acc198812b0b6e 0x231c42d88d31136 0x6340da803b119e) (w 0xc9201dc01f03ba 0xc6c04381f5860a 0xdac1e181311066 0x23c447683310b6e))))) (q (q (q (q (w 0x227c500886311ca 0x7c0c6803b118a 0xefc0b6403b83ba 0x1f742968123045b) (w 0x32b430781e312fe 0xe2438983070cf2 0xc6c24b86810662 0x237c46a889d0c82)) (q (w 0x77401d88c311c6 0x2a7a01dc01f036a 0x6ac08281dd9de2 0x20cc3898b73085a) (w 0x233c0c681b50c82 0x6ae01d801f0362 0x6c64548a2b0ac9 0x7d211dc01f0356))) (q (q (w 0x1f443f0831b0786 0x76a0fac43904de 0x7d4079849b03e6 0x1d1c3898087011a) (w 0x8ec35786411066 0xec0d5818d0452 0xf6c3fe41db803e 0x226c2db812b085a)) (q (w 0x6ac0c681db11a6 0x7e00f80ed0076 0xee18384a91329 0x7e0088375003d) (w 0x3b624b84270c09 0xf2095c18b0209 0x162c2fe401f803e 0xa7c73b41ab8b12)))) (q (q (q (w 0x7d6468881883b7 0x1d613280750315 0x62e151842b0db1 0x2fb211dc79301d9) (w 0x11a406180e90c66 0x1a3c34a84b308fe 0x22c04283c314e2 0xe3c1c9849d0946)) (q (w 0x222c0138c5514ce 0x125c445423d81a6 0x47e08f8104847f 0xf0c1e083050339) (w 0x21c046832484b3 0x136c5248301060a 0x1c2406c823a84cf 0x8ee27f8f3481b3))) (q (q (w 0x231c42d823d119d 0x16242c58a18847b 0x96612c835a84d7 0x396458880870959) (w 0xeda144c43308c6 0xd443c1428b8536 0xd5c3848179078a 0xa6609881be851f)) (q (w 0xad610f8c7d10e9 0x176524805d0185 0x174098812f085d 0xb761758104858b) (w 0x245c171c091004d 0xbae481887d11a6 0x6d40df81dd0a81 0x2f6a0dfcb930d86))))))) (q (q (q (q (q (q (w 0x6f41d881710966 0xd0407384d882e3 0xbfe25388d483bb 0xc3e46e855111d5) (w 0x6d44bf8d5b01ed 0x2e4c3aa83570e12 0x14fc21684c481ef 0x32dc535834a862f)) (q (w 0x3dc1c08317020a 0x36ac28284d3061e 0x1d543618cb10246 0x32dc08240f79726) (w 0x24c7228123061f 0x23ac46689130e8e 0xc5e5c986c311ba 0x414190c1550125))) (q (q (w 0x339447188d5064f 0x4041a543299272 0x32dc773432d80fa 0xcbe2848505065a) (w 0xcbc46a8d5b1189 0x2e4c3aa850509a6 0xcb61968504865f 0xc5c1948123065d)) (q (w 0xc5e00f8b930d86 0x227c44d85bf0375 0x1d543c08317113a 0xc5e2ff8b9314ce) (w 0x6ea194c3c50ab1 0x6ee5c98755031a 0x2040f384530511 0x5fc24985530c66)))) (q (q (q (w 0x217c46b88e311b6 0x1d7c38483630376 0x273c5c986c306ae 0x79e198865114a6) (w 0x14a0f0c1e11185 0x79c46d88dd0122 0x124a029c3630376 0x2394478898916d6)) (q (w 0x78402980ef10c6 0xd5c38483630662 0x19444e78b930d86 0x7c0da8a670f02) (w 0x6ee2ff831700a7 0x1f0c2f2818709ad 0x79e3a38833002e 0x138c2cf80050b25))) (q (q (w 0x123407e83ff0caa 0x10dc22184870916 0x5c3da878103ce 0x1944533845100ee) (w 0x63441987470af6 0x21f4471890d1226 0xa262ff801f1206 0x10340cd844d14bd)) (q (w 0x37942a443178012 0xc5c03b809f130a 0x2c40828b930d86 0x6ec00f82890126) (w 0x2d6c22e81e6813f 0x1b4c231432f8bca 0x3a5433f85bb04aa 0x1f7c27186670b3e))))) (q (q (q (q (w 0x122c25e80fd07fe 0xcbc21b843b090e 0x1dc00b87b50f02 0x194453387550e26) (w 0x2e4c32088330e8e 0x23ac47288f111d2 0x3f62ff8a3911aa 0x2f4c2cf851d1521)) (q (w 0x122c24683ff17de 0x1e040f38437090e 0x299c22887b514a6 0x1b9c0f780770ca2) (w 0x229444e85bf114e 0x6d407e8289013e 0x27e0dd85ff003e 0x1e4403b83450209))) (q (q (w 0xcc40c6883316ae 0x38207ec6410d3a 0x236c0bf857b0c8e 0x184122800301fa) (w 0x294c1798123133a 0xc6c0d389cf0f6a 0xa241c483310ca2 0x3f604f81bb003e)) (q (w 0x1c24192867f09e5 0x64097829b0542 0x1d1c3c8817d06ae 0x239447888e91066) (w 0x235407788eb10c6 0x11c400f809f01fa 0x387c049409f8376 0x48c65b800681fb)))) (q (q (q (w 0xbac49d88ad020a 0x6ee5c986c3036a 0x6d469c823f1541 0x79c29f823c83cf) (w 0x143424b843083cf 0x7dc4548cd50aa6 0xc84452889b1142 0x27c0dd81e7020a)) (q (w 0x7c1ab87930ebe 0x238c11488d2847b 0x12cc135868e8453 0x8fe0da8d391542) (w 0x8fc0de8d030f21 0x91410f801d04ea 0xbcc0d383c10786 0xc6c1c4835b133a))) (q (q (w 0xcc404481050452 0x1c2404f823d06c6 0x2e4c36183570f26 0x8f600f8651139e) (w 0x18d41578b370dad 0x227c4db87910636 0x1d1c06581230962 0x23a4462898911da)) (q (w 0x235407788e511e2 0x1c2404f81b5047a 0x2e4c36183570f62 0x7c32887b5139e) (w 0x12cc46b868e847b 0x14c4234423f831a 0x4c41e08df88513 0xd6c4ce8301060a)))))) (q (q (q (q (q (w 0x2294198831b04ce 0x1c2446588f310da 0xbae32889cf06ae 0x33542a9850d0861) (w 0xcbe13584970d02 0x6ec19081e70209 0x6ee04f801f06c6 0x14e04f80531151)) (q (w 0x11a408584ad00b9 0x167c5eb840308c6 0x87c18083050882 0x1aa428685b50af6) (w 0x1a0466a82eb054e 0x8f4029826b092e 0x2240f082290aa6 0xd5c3c9875f0376))) (q (q (w 0x299c3c086510f6a 0xf62029c01f013e 0x176029801f013e 0xa8427986ed0649) (w 0x4bc0be87910536 0x22b40c688330262 0x21f447189131276 0xd5c38481b51206)) (q (w 0x13ca044cb930d86 0x122c0218437030e 0x1dc23882d31772 0x2d5c04281668087) (w 0xffc021810501a6 0x7bc3a38b4b0032 0x2294429889d0dce 0x19443da81b5114e)))) (q (q (q (w 0x6c401d86410d3a 0x14c238805d0112 0x6604f801f06ae 0x1e440de82a109e5) (w 0x4c40978003047e 0xc1434c83c1043e 0xd6c4ce836d0602 0xcc418d8389185e)) (q (w 0x2240d8803b0032 0x1c24029847100ba 0x273c5c986c306ae 0x118a00cc09f0ca2) (w 0x2f5c0c3847f09aa 0x36c42208d5b0802 0x2e4c3aa88c505fe 0x239443188eb11aa))) (q (q (w 0xf0419a84948087 0x31545ab80850be2 0xd54082405399b6 0x914021805300bb) (w 0xa9c1ff802100ee 0x23a44768b4b1066 0x3bc47588e511e2 0x1e4c00c8a3911aa)) (q (w 0x1a7432887b506ae 0x27c53387810c82 0x5840824019803e 0x23cc43681da8087) (w 0x30bc12c4053920e 0x2294198831b0712 0x1c2448488f310da 0x22632889cf06ae))))) (q (q (q (q (w 0x138c2898bd70ec1 0x1234120865517de 0x12541fa409f88e2 0x1a5c0c481850656) (w 0x240c0828e99098a 0x412085c91310fa 0x2f1c3e1416186fe 0x1eb470a83ad0bce)) (q (w 0xf041e186950f1e 0x238a0b3c65114a6 0xcd419584d9031a 0x294c43e89030c52) (w 0xaec2f341878ca2 0xe9421041b18536 0x1a54085877f194a 0xbcc0c3834d0362))) (q (q (w 0x240c13f8167144e 0x244c2bd85ff10fa 0x42e32887b5121a 0x9f40ddc2750abd) (w 0x15ec0f1823502ce 0x299c3c0810b03b7 0x21f448185ff1226 0x10aa085c01f121a)) (q (w 0x6f43e180170092 0xcd41d783ad0186 0x1a5411787ad1c2a 0x2e4c36183c10786) (w 0x238a024c65114a6 0xd3c31284ef0a4e 0x3cc3d6880f1c2a 0xc1c1a687ed0e32)))) (q (q (q (w 0x9fc0248a27030e 0xd5c384887d1206 0x294c3da8b930eaa 0x1220c3c57b0ca2) (w 0x61c0f18235060a 0x42c48b89130af6 0x7c481887d121a 0x1e40de410b8032)) (q (w 0x4a409284fb0856 0x8bc34783090a0e 0x61e24d8da08253 0x7860f280811795) (w 0x1f340f081731039 0x7860f2817381e6 0x79e5c986c3023a 0x79a0f7c0f30f99))) (q (q (w 0xf1400c81e7872a 0x4a42de81ba8453 0x209c40988230fde 0x139405b41bb9052) (w 0x187c71982ed0996 0xfcc08d85db00a2 0x2de11c854701d6 0x90c29c8b130226)) (q (w 0x6d40c381bb03e6 0x1b0c1ab87090bfe 0xbcc32889cf1726 0x78465282d3046a) (w 0x1f0a075cb930d86 0xa7c34a870b1c7a 0x204c411811b8af6 0x46a0ddc829104e)))))))) (q (q (q (q (q (w 0x1f9c3f287d10fc2 0xbdc0dd85471702 0x8d4075810505f2 0xf141e083c30452) (w 0x17fc0858019077e 0x3ae00f8a670f02 0x5e40ef833509b1 0xacc40488030fe6)) (q (w 0xe541c786410d3a 0x5ca08dc1e30726 0x39620b9cb930d86 0x1b0c0b9832916be) (w 0xca20b9c2f31726 0x41417a81bb0752 0x1b0c2ff811b02e6 0xe4c1c78a271726))) (q (q (w 0x6840f3411b83c6 0x3ac0f1811b0032 0x6400f8a670f02 0xaf408140eb8216) (w 0xe4c1e78cd90c0a 0x7ba081c5b5071e 0x396208dc97d166a 0x2e4c361832906f2)) (q (w 0x6ee2f6836482e7 0x786415830703dd 0x11c00b83350315 0x77c11082d7055e) (w 0x1b0c1948b111cb2 0x79e320869d1726 0x1f3436a84f904a9 0x3cc3638b4b0042)))) (q (q (q (w 0x204c411857b054e 0x1ed44be89351052 0xe4c08e83890ca2 0xe5408e83db072a) (w 0x7be1e183c1078a 0x167c114c0211aad 0xc14153857b0d8e 0x204c41185b512ea)) (q (w 0x8f64be89351052 0x2adc3f483030251 0x21d447d880b1de2 0x95677887e4847f) (w 0x18c42b781bb0ce9 0x2cd412a85b51b26 0x61c11e8547047e 0xd5c3d887930e12))) (q (q (w 0x1ed44e78b930d86 0xf041e283bf0ca2 0x61e0f782350786 0x7bc0c383db0235) (w 0x8a45a5411b878a 0xa9c0d882fb0d8e 0x200c3f988070af6 0x23ca0c3c8091016)) (q (w 0x2fc26c8245054e 0x1dc19a810505d2 0x79c2628221052e 0x5e41948e5903be) (w 0x2e4c36181b503c2 0x190434e86510f6a 0xbcc0f18393071e 0xe4c0c383db144e))))) (q (q (q (q (w 0x289c1ad838f072a 0x42c00c811b03c6 0x1ed41ab870901d6 0x7c53387810ca2) (w 0x2fe20f84688033 0x3ae13d838d0251 0x1a0c073832b09b1 0x40c06940e78186)) (q (w 0x6401e410398aa 0x12a41838aca8033 0xc1418083248217 0xed208dc4db010e) (w 0x190459a8079095a 0x271c44d40798186 0x412094c89d114e 0x4400c40b18162))) (q (q (w 0x61e734802e8033 0x21a4170897b1795 0x32d40828219153e 0x9c416182cd061a) (w 0x11ac1798281021a 0x10d476285f708ce 0x6d4311818707ee 0x6440b82450b8e)) (q (w 0x301454d410d8b02 0x2c2423c82cb0626 0x7020c3c5c71ce6 0x4340c3c1871cd2) (w 0x1e4a086c0190b02 0xa343eb889b03f2 0x2a8451888de8377 0x1f740c887da8383)))) (q (q (q (w 0x1e4c3028307111a 0x16641ff81df86ae 0x6432e863d0b66 0x3b64132817a83c3) (w 0x79c19281ba83cf 0x1bcc03b8087011a 0x1f843e8843d031a 0xc0444687dd0fb6)) (q (w 0x2b2c0858ab5060a 0x642d981e10702 0x11dc3ed410b8382 0x2cd44e5888d0fba) (w 0x16641ff8b93046a 0x198432c863d0702 0x6d43a981c10216 0x42e00c810d17c2))) (q (w 0x36a20ddc581135d 0x14145308d27092e 0x3aa40f3823b012e 0x3b64132858101f6) (w 0x383 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966170),(1,299616250035522588836666728480),(2,16617317561419300461217300369379508230),(3,9150666050926625734753),(6,98967590600839),(8,33),(9,98967590600851),(10,123155973906577),(12,2031647),(15,16644890655),(17,554659403109164033397370388506),(18,109962371203209),(19,34155843964615892427595790),(20,13691871387),(21,94909826965273894141018139),(23,14228750536),(26,7637699726526800527495),(28,414381195644887066),(29,15200662114420499152913),(30,114),(33,9150666050926625431598),(34,1433735),(36,19940752678827553204054184412739534879),(37,777461105199692868154357588014),(40,1941675),(41,6125857183550587315178940731351084),(43,517972786523054127),(44,8892366588004559020166),(46,932353985658077230),(47,15101305032),(48,72844274430684240670031904),(49,1360118426701742121),(50,16174653495),(51,1117025214175772877),(52,824254950284402785),(54,132506252378321),(58,69823066965558152855208080),(60,2292159889844480376391414872940559),(61,14832697501),(62,9150620989089882620001),(63,74962256073004386170961950),(68,72544035498873317229379616),(73,1035928528602734689),(76,8486322022506594091054),(77,69823804799283507655237687),(78,1085463728604979335),(79,4036719391389504333114480054645585119480643590),(82,132503030833198),(88,113811735502894),(90,123709286916241),(91,2765620476202553940696024248359848790862307462),(93,3154354193),(94,824246153520562329),(95,15052993573043636371527),(96,134706081046736),(97,17594266632214),(98,247613398103517349159771635746),(99,1121528813869998255),(100,16712081486),(101,10551947481160811274251),(102,132506251952285),(103,4126125166018348756271647798104106132606124066),(105,62126165450784),(106,411078048925831927820281320187855823519778),(108,8356649896469834682729152039370784),(109,424),(110,96218811514929),(112,916183833466578105988018880562),(113,11585379519488806297626),(115,2332742053813708449950015764553754),(117,3568508533403877579337079928992595757462970393),(118,560846487607681651636061299322229667151904),(119,123151745015835),(120,16712081615),(121,15100747921),(123,69521499697028338446237727),(125,101167352152230),(126,1035941726030602337),(129,7464226349789387355821755026653216),(130,1425454),(131,5755902123232402530336),(132,1121528809910419486),(133,8523404681629705437215),(134,8892371098201053462559),(135,3166841946426044148029137236295895989476368410),(136,9187293788211378331798),(137,74962293209700666021634215),(140,7859137233648148988040),(141,2292159897098810066338035068428294),(142,15100739608),(143,9150666051479267631150),(144,123314898163171308555829320),(147,39880389572545122177452735733134606342),(148,12766074740591309537306),(149,1040432129304018990),(150,123705595469969),(154,175929980854297),(155,131952066846832),(156,72544035606949261717733408),(157,132503030603822),(158,614090803558130175732771143712),(162,1085460979356147758),(164,123708950945945),(168,103915124400267),(170,12282355847),(171,98967590625448),(172,113809185431598),(174,6715331001493094449206),(175,2066251526631850197006),(176,8486434619642694344750),(177,508960090112991264),(178,69520835510653945872801936),(179,60150000983179944355988461608275083298),(180,4169414573953516847133),(181,8855148803294063353888),(182,571994796006611918385851842705),(183,711654510749515831),(184,53175245827228865256021267895315185670),(185,2150183021712667094618724995686429),(187,39881525664818372136142916181926600730),(189,833264898855452814),(190,517972784711065626),(191,13651113095330674720818),(192,123314123386406114666217497),(195,1121528813870399633),(197,262457192598933338477446643718),(199,360331405596942367),(200,481935193277063238),(201,12214255649),(204,66497856775239131735425170),(205,9150670554527864299720),(206,421967084667289578646179748031015021772834),(207,1360219032015650830),(209,6107250717),(210,7600761199081552543776),(211,252231817850249238),(213,202317723639856),(214,856683827031219585549185794063),(216,1630361895557275693),(217,409870999954391071),(219,100059182350365),(221,127558852468911),(222,1288047087694594062),(223,8301962600533207539734),(224,41377089719100947526885135778621169745),(225,11142617126028152455182),(226,810744151738220686),(227,15100797073),(228,96768433111086),(231,100615985537169),(235,12765822497781094932511),(236,104578798687098231075553311),(237,60150000983179944356001973506333229088),(238,145657469609194690609594481109624214994967),(239,7600707138844063563846),(241,4026990624),(242,132506251927705),(244,8523219964218478682138),(245,9150404799258157121553),(246,175925618778137),(248,123708950970525),(249,123707273224246),(250,819740897846935584),(251,8855446074959027961910),(254,4021732510230953451554),(265,15100944557),(266,4543774787473436241304043255873672),(267,675598774085222479),(270,132506251927697),(273,203417369329699),(274,199017712181283),(275,9150409306712719835270),(277,126457931768014),(278,571994794899802768164426752061),(279,14905419600110310195234),(280,123708950962329),(281,123155772080155),(282,3758489632),(283,69519950030907960386994310),(285,116011832893606),(288,116562259992721),(289,824257699667894444),(299,1012731670370424782762872668185),(302,1121523315976298665),(303,824256599686324359),(307,279804674938819588176029671446),(308,8523224525001234464906),(309,1657386792058101839),(310,1035923583082487958),(311,9150404794864540024864),(312,98967590600871),(313,9150598470542459920441),(316,7600882812768327278739),(319,1612345298024603689),(321,91268995694638),(322,12322906976431257542670),(323,547233880043450850055872970886),(324,123314123386407214983577672),(325,1414189110893363245),(327,30238717501469),(328,747790745615228557737144483887),(329,8597011488651286331536),(330,8892371075658583056529),(332,10551785325735635435527),(337,10994736874783114616842),(338,932341891634405515),(339,108203325485551235583762470),(340,11544125578),(341,1121522766153654479),(346,1360219032015683619),(348,136351656902713),(351,136904298602669),(354,123615579888876152573648906),(355,503637843795665278203456599213087463374882),(357,9187564043223227007144),(358,1121528813870096557),(359,132507057791183),(365,123709823811791),(366,74962293209700666021363758),(369,34155844108738227463258143),(382,113810125045895),(388,2271877479334687806636249575604240),(391,100615381377070),(392,6714970653592272502815),(394,1121523866067714200),(395,9150670554527863783559),(396,1121528812259229774),(397,66524144861216),(398,517973337956999210),(399,8486434619096563007647),(401,9150666024530091565088),(402,16616465588790463223003245078957342726),(403,1035928527730122798),(404,2818826269),(406,74961887246223053845217377),(407,7464798280505647108667500210544672),(409,3355787290),(411,770202957992124550),(412,9150670556178675261608),(413,12081062034),(414,321),(417,824191719305371674),(421,1035941174060400774),(425,1040432131384664214),(427,413),(428,1085468127255675049),(429,1441218405239021600),(430,11806925099258993901600),(431,16617317566374689056132723329823137815),(432,74962256181103973447884832),(435,72539792432474490484949024),(436,960673812940915499691307376719),(442,1892559),(443,130304208887976),(453,193132550362018013742803050502),(459,15791237168294583861274),(462,9150670557827942711495),(476,14315123814493904920648),(483,53332421509149),(486,15100780625),(491,136902687219769),(493,15100780697),(495,175925618933792),(496,1080950782457413679),(497,8486326530504804843567),(498,1080927140004552803),(499,1008859096310734862),(500,1080925486441685006),(502,113812742430862),(503,1805998431794724936),(508,100954161302780018669781006),(509,7637668203529170501777),(510,788217356501598353),(514,1468216364308684806),(515,1751956334972559366),(516,15101198493),(517,136905372393550),(519,123155503128600),(521,824241199207882778),(523,156546506101198065766588267816342144671770),(529,10201333784),(530,136905305669830),(533,1823976541990764550),(534,113260167282749),(535,1841990940500246534),(537,30226576990133590396829724),(544,1630361895557521419),(549,15100797085),(553,436892599731879950),(559,30789479956497),(560,720663361822449710),(562,9150670554527931424966),(564,1837523629186318408),(566,74961665669069155716038686),(567,1945599024791339022),(569,19109802622441665772706000367025119258),(573,1504246261309030414),(575,1751918947952836614),(576,916150893595710863471868133426),(577,1769933346462318598),(586,255045873156951779398740230154),(589,1013393482733314071),(592,1085491219147604110),(594,299613227610234533879222730786),(597,14942074387581001416719),(598,14351814606019314769930),(600,13208692997979340939367),(601,1751918948825391110),(602,12766074727402136371230),(608,1121530463070601422),(609,15052993577442286829597),(610,58827899002906),(611,1824007879146037254),(612,1072086298937728802744458010638),(614,75263897236610637752328288),(616,15052993577442018426905),(621,30226060323653745543217183),(629,36271464338120168576712728),(630,819742553489719320),(638,1117024658647875633),(645,130873009199294453656182826),(653,8855148803290304872478),(655,136904701190297),(656,74962256073004392680521758),(658,226503422312480),(661,1558295504352788506),(666,2080612379),(667,72846082387277389140992030),(668,96768768704647),(669,16712007737),(671,355810211233259546),(673,517972784174022675),(676,216198622784774158),(677,1441214007192518703),(678,1116978479695863836),(679,11142518046831921004558),(681,12987052816778052313120),(682,53330340937759),(685,927820690223259670),(686,1360130521329647633),(689,12415631392),(690,72539792432448651961565215),(691,1585320401323098144),(692,153825244147689480231568833679695852855321),(693,326709289881734171750019367779891490799622),(694,16321753051493542756696070),(697,62129386946608),(700,247603725516224686323537100806),(702,194620672491619),(704,227),(705,512560072930688757814973808778),(706,7637740264422146023577),(711,87421443252270),(712,544748025146276650297196699793),(714,47756739275831658301095966),(716,1736902),(720,8855364976076176875535),(722,571983613147718156167036526618),(726,57491443542417847953778846112267059206),(727,824246703410520199),(735,100059182260251),(738,6288294709540321106910483858055195),(740,9150296712870456139806),(744,5800994475609805019347813937643538),(746,123155504037921),(748,47755521709640407924850702),(753,114363102224523),(765,12986944727088460570656),(766,1657386792527921200),(772,2066251526631850164238),(773,53332488683552),(775,30790016974870),(776,66528238829624),(785,136904701657289),(796,33853944681719847509622818),(800,432),(801,136355885252788),(807,206716307021912),(808,420),(809,175925417476121),(810,53332220182560),(819,517972787932479526),(820,4169432579003828789280),(827,63779392733266),(828,53332488618016),(829,544997684231733304),(832,508960090113040416),(833,4026941466),(834,1116992773749678110),(839,14315123789751604543522),(842,15089887040847405711394),(843,58827899027503),(845,8855148803290573307934),(846,3547451),(849,1013397337870090382),(853,3186967),(855,355801964828901393),(857,433321934195562145398305062938),(858,1035944476689416392),(859,3514653),(860,123155772538913),(861,3383583),(862,26391433527334),(863,7261360160768999016160686343028808),(865,3514655),(866,3547423),(868,14647165183078376472610),(869,14794739135668052885538),(871,1441182670238515217),(872,8892118861434395500689),(877,69822218374790119299367046),(881,63779392602162),(883,1035927977571672118),(884,100615985512590),(887,199018785882147),(888,2213825487468333629454),(891,3547447),(892,34155991763780352531103776),(893,123709823377561),(894,3416379),(896,1080992019109970070),(901,1630362445917470767),(905,3547457),(906,3187015),(908,15089945614031377539106),(918,63225945579546),(919,508963937799495697),(922,3481935),(925,66527433523256),(931,50029926801430),(932,87971601793177),(938,3514715),(942,711649014735487006),(946,1035908187906162790),(951,8264866511983597060112),(953,130872972157180921396854798),(956,1892553),(957,1080944184179867760),(960,3416427),(961,175925618794525),(962,3481963),(966,1085468127255666827),(968,63225609928730),(970,1657386792259280913),(971,103915594293390),(972,409857804808216601),(976,1121528814205984993),(979,1116972981198831736),(981,175925618802717),(986,3449191),(988,8486204898674880069660),(992,96723215973965194959642656),(993,58830449360938),(995,8264852966541709492246),(997,911196410293036462894704099358),(1001,48362899556349870024474730),(1019,74962256181087482048905248),(1030,1080959577744703520),(1034,62126433763345),(1046,58827227914266),(1049,50029926801422),(1050,1121523862779265176),(1063,8264961087025680482336),(1066,819735405792378934),(1074,1008886590141939808),(1076,544757697290793403921059741836),(1079,11807033199944372977696),(1084,25841274978329),(1085,9150670557827942711496),(1088,136904298660000),(1090,1080959577744670752),(1091,136905372393641),(1093,4464621025927287398432),(1094,79172421369905),(1095,34155991763778153507840032),(1097,824246703410585742),(1099,16711606425),(1109,270242368740130842),(1128,3758358557),(1146,16711999657),(1151,32989040082969),(1152,1585381974309830688),(1157,788217356501565579),(1160,85772310069386),(1165,1639370192847233067),(1173,1121530463741853896),(1176,9150621011627119288416),(1178,126454307012669),(1179,1080977166776877137),(1180,1288079523354763286),(1186,1585320401054597151),(1188,126450682552347),(1189,12987016787981637378080),(1194,8855148803293056737310),(1197,3481959),(1200,1657452763560927249),(1201,8486326528306452881555),(1203,1117024664487215311),(1204,136905305669845),(1210,1441214006924009504),(1211,1080949679992873053),(1214,131951865233469),(1217,13288808583),(1219,1288082825849069582),(1223,1360145914559586318),(1228,1013423728900579470),(1229,1013406134097330321),(1230,1396182408629731366),(1236,14508844018487257410519054),(1240,132506252337312),(1244,932341340871843994),(1245,123705729695897),(1246,55011991514685236757053486),(1247,3514721),(1250,132506252288160),(1253,3514703),(1263,15503843494),(1264,3481903),(1265,96217938993297),(1274,13208413748962376736809),(1277,3547439),(1279,8486326528305781686415),(1280,1117015865104793657),(1284,720663361889706131),(1287,824241204979908742),(1289,932341340804694166),(1292,13577312604388730871887),(1293,8302030243598126940214),(1296,124528251687765581851000857),(1297,136905372737720),(1299,4026925088),(1300,3221487645),(1306,711631969956159518),(1307,1035914783498846238),(1308,1035951067315855456),(1311,126456119541907),(1313,14295687315),(1314,1117025214175510701),(1318,3481969),(1321,3449203),(1325,75264487496387251636666507),(1326,1035927975893524519),(1331,416),(1333,116010826260627),(1336,3416435),(1337,1360145914492403726),(1338,136346555850807),(1339,1085463728604979342),(1341,136349642858551),(1343,7637740263871517638790),(1346,29922832695026112912244742),(1347,1414193508939915290),(1356,13355929156955451023407),(1357,75264524642109965081100456),(1359,927828394320977935),(1360,131948911779867),(1362,1085497268072161425),(1365,11585266932798737235998),(1371,131951059410991),(1372,101167351906355),(1373,13893181590),(1375,109412029908202684592807978),(1376,1040432681274703918),(1378,11208409223),(1380,131953543487632),(1383,123709018071197),(1390,16710967353),(1393,111230030769542853118722102),(1396,1040428282691068039),(1400,544997684231667760),(1402,11142315362309238030383),(1403,12987016787981636993041),(1405,100617461899411),(1417,96768768704678),(1419,7637740264971633303691),(1423,6752310067928769839134),(1433,114363102478471),(1436,126457931743432),(1442,123709018054809),(1444,1085497267669303441),(1445,13208413754460270772294),(1448,67706302975003145121497238),(1450,74960116147105199498666038),(1451,11585037213480861949983),(1460,1228883),(1461,10551893412126692425745),(1463,12323141198251194712143),(1464,11806425144171730042905),(1465,11806956639300933353504),(1471,6752310067930112245898),(1472,1085491220019650705),(1474,87421711753355),(1475,1504253408134668358),(1477,4462655056206179551408873255616652),(1481,428),(1486,720663361889706126),(1488,53199119357155448965939336),(1490,1666466560019808338),(1492,16443400338),(1493,1695945),(1494,100952906816085069752877070),(1497,123705729687694),(1498,136903359135890),(1499,436899197539975197),(1501,819754099772031030),(1504,14094164121),(1509,1288115257482665998),(1511,13289054361),(1512,175925887369248),(1513,544988887132012576),(1514,1228871),(1515,1630361895557636173),(1520,1080987069696835665),(1521,828762947421692051),(1524,1666466566462398514),(1527,544988887400448032),(1530,100616455241874),(1531,127005875232903),(1532,15503794326),(1533,9187564032779745624237),(1535,15503646855),(1536,136904701304985),(1538,136904768413877),(1543,136904701305001),(1545,15101173963),(1551,112443752355270242096283730),(1557,6509953053),(1559,544997681010171936),(1560,1085463728873414798),(1561,1085463729074946190),(1567,936862535235526815),(1574,136904768422005),(1578,62126433886240),(1579,98416425255046),(1581,8486322025256245641350),(1585,96218408771726),(1588,788210208669253766),(1590,936862534161784971),(1592,127008761307302),(1597,8486326528305781686406),(1598,1360149213027319846),(1604,12322933991431280402446),(1607,1396179110161997862),(1609,788217906391597191),(1614,810742502202261534),(1615,1121528264047124633),(1616,12416573609),(1618,1117025214175502509),(1622,1116976276981891161),(1623,123708950945937),(1624,1288115257482666006),(1625,74962293182692812152701078),(1626,136904768413849),(1630,932341340871843987),(1631,824246152782233734),(1633,824246152782291087),(1638,6457072074813548388382),(1641,1008923428546789520),(1642,12987016787981905813536),(1646,8892141388778314014750),(1647,131957033328807),(1648,1121528814205984944),(1650,10552465377525772836886),(1651,824246153520504977),(1652,1013423729169260689),(1654,1099008064873668765),(1661,136901480063142),(1663,128108541395150),(1664,96768768655499),(1668,123708950913169),(1670,1013410532143898771),(1673,8855364996965891448886),(1674,7600878300365559554063),(1675,716156463526002742),(1681,1008885487811043375),(1683,100616925012106),(1684,13208386729564038815782),(1685,55315034689386229911437448),(1688,130303940485286),(1691,819738701105192983),(1692,113260301500443),(1696,101167351988383),(1697,824246703410618515),(1698,96768768565387),(1701,828762947488833683),(1702,720663362090942603),(1703,788217906391654539),(1708,1121530463808970936),(1709,12765628834200420999199),(1710,1085481323139948679),(1711,6789226074074862731402),(1712,7637780809464249835658),(1717,1121523862846480534),(1718,100615447625752),(1722,1040432681274695839),(1723,13355924648408021327914),(1726,62266173752288553118916752),(1727,128103306305670),(1728,62871780364736984255660168),(1738,101167352160403),(1739,8597218666330316988586),(1743,111831468007961276484829214),(1744,1396179110161997846),(1748,927840490828922958),(1749,10469236763),(1754,100059182391339),(1758,1008905284121591904),(1767,824246703410528401),(1769,1630433370859986986),(1771,1504311682318065678),(1775,8265069173412978876431),(1777,1121520014622711961),(1784,411078048925814595148352666896638757109794),(1786,720663362091032723),(1792,87421711687819),(1794,123155772473377),(1795,1085491219147251865),(1802,112443752355270242096021554),(1804,1116979579207491614),(1807,13893034119),(1808,1116993324847669278),(1810,132506251952273),(1813,503637843795665278203456558679590902759458),(1817,1085495068646301872),(1818,14508844018487257410486286),(1819,11806461172968749006865),(1820,1414189110893363247),(1821,1085494517279621265),(1824,123324084731801904668377107),(1826,10551947481161817915423),(1828,101167352111273),(1831,12322785372643577421855),(1836,1288047087694618638),(1840,100617059246215),(1847,828762946549137542),(1848,8265136755452319170704),(1849,1121528813870252205),(1853,9150301219222755262584),(1857,136905372786872),(1859,1013406134097363089),(1862,16711852216),(1869,136905372278937),(1870,1085491215926010001),(1880,1085462078800461854),(1881,1117005969499996217),(1887,594245071879327059109264850984),(1893,136347495292971),(1894,131948911910955),(1897,98967590600794),(1900,16711606453),(1905,10552618535647231336462),(1912,15100780689),(1923,8523224525001301680266),(1928,126454307012635),(1932,9150593952648576835612),(1938,10604478491),(1946,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394490 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233c43a88fb082d 0x8b20f0c9371542 0x48c40e87fd0a5a 0x1e6401c872d03cf) (w 0x125c69c8747051e 0xe649b81b503c2 0x195c2cc85a701f5 0x8541648ced0c7a)) (q (w 0x26a44558077085a 0x34e46d488cd053e 0x12340da849705f6 0x2ffc6bf81050b9a) (w 0x3b6460085cf0382 0x43408580391a26 0x7a446741e18032 0x344c0f081e99542))) (q (q (w 0x786085810d0072 0x3ec698865719d9 0x173413281770b4a 0x246a0bbc5cf1b7a) (w 0xe342fe86c90f16 0x13240af879b0722 0x4146ef82fb1352 0x36f421182ad02ee)) (q (w 0x16cc0da8ed91802 0x3bc47288630b9e 0x5c08d417791da 0x7be44f82671066) (w 0x2354476849102ee 0x78443188e5118a 0x159a0bbc10d0032 0x494002847f0772)))) (q (q (q (w 0x22c35d89bf1272 0x57c3848711010a 0x231c42d8d390ffa 0x125c25182fb12ea) (w 0x70408281e9036a 0x646078c01126e 0x377c17d815e8383 0x3bc47681bb020a)) (q (w 0x42c08681b50382 0xbc22786610702 0x5dc32c863d0ef2 0xe468941778032) (w 0x23540f788ec8073 0xe443188e5118a 0xe6085810d02ee 0x48c69380dd0c11))) (q (q (w 0xe0403b80970a0a 0x3ec0bd85b10476 0xfe206ec2650b02 0x18f432e83810cd2) (w 0x1cd423d83ff0b32 0x5de0488e450d82 0x15a40ad829f1c69 0xab4447866905f6)) (q (w 0x235c76987ff11be 0x303c048817710be 0xa220adcc011db2 0xe441c686f90d2a) (w 0xbec15685150a1e 0x1ff46d4888f0cd2 0x230c46388cf10b6 0x300476c8c0f02b6))))) (q (q (q (q (w 0x1b144ba8ee282b7 0x24472787390e26 0x3394002894482ef 0x21404586bb137e) (w 0x25d40af87090e22 0x216c69c87fd05f6 0xffc2278177119e 0xe0431e8599005e)) (q (w 0x16242d986610cb2 0x30043bc81b502b6 0x56c077802282b7 0x6d476c80dd020a) (w 0x136c1e785648047 0x21d447d88a90e5a 0x14f20adcaa1119e 0x13a40dc875b08a6))) (q (q (w 0x195433c8267058a 0x6240c6885f11ae 0xbba0afc5350b7e 0x48c17985090b4e) (w 0x20cc3a3857300ee 0xd5c3c941778b66 0x5b469b41b984d6 0x207c1df852d0246)) (q (w 0xa3c396867904ce 0x6e40bb885f113a 0x5b601181b502be 0x15b428280df1751) (w 0x88c08d80050246 0x1414043808d09a6 0x1b0c5298123037a 0x2e4c32886550186)))) (q (q (q (w 0xbc227815f0372 0x1de40b686590c7a 0x42c01c802302b6 0x30a002c10d0032) (w 0x1e64396867903ce 0x230c69c889b051e 0xe401181b5000a 0x1600c810d0216)) (q (w 0x239446281ef11a9 0x5f4466416d90c6 0xbec1888d391136 0x56c0b68005020a) (w 0x42c01c8023036a 0xf7a002c019021a 0xa62011c385060a 0x1401e4039811a))) (q (q (w 0x11d45b4852a811b 0x1d1c41987550246 0x39a085c18d1726 0x1e040ed827f02ce) (w 0x1944533857b0f6a 0x232c463885b119a 0xcca086c0190c8a 0x186c14b86571572)) (q (w 0xc342fc8c330cea 0x221c1a181c5077e 0x1dc082852d1db2 0x20cc29f86790246) (w 0x634086810b0e8e 0x3652085c0190bfe 0x42c01e415b8736 0x225c3ff410b811a)))))) (q (q (q (q (q (w 0x217c2ff82d301d6 0x114c31c40eb91ae 0x24471c870b0656 0x4120b6c6410d3a) (w 0x289c0d8816d01d6 0x15ec0ed827f02ce 0x217c2ff864511ba 0xd5c38488c311ae)) (q (w 0x19443da8b930d86 0x64533878111b6 0x3ae01e810b011a 0x42e20d84190849) (w 0x10bc6ad88f70301 0x141406f84d30ba2 0x5c04382250696 0x1b0c3aa87810246))) (q (q (w 0x2e4c53387471066 0x9fc11a408786c6 0x15ec3da8049060a 0x216c46686510686) (w 0x21c46588c7119e 0x640c6864502aa 0x5b62bd8048810f 0x216c466887918aa)) (q (w 0x1ff446588c7119e 0x21c0828c9f0366 0x3ac00c808d0c8a 0x235c0858432810f) (w 0x640aa80f70342 0x41446e857b17ae 0x299c274878105c6 0x230c46f86550cf2)))) (q (q (q (w 0x236c42f88d7126e 0xf4075808d010e 0x1d5409181d6810f 0x23140da8b930f8e) (w 0x21c47580ef11aa 0x46c0af81bc810f 0x230c44e88df0072 0x1b0c42f88d7126e)) (q (w 0xda41af40399726 0x1b6470a82a30b0e 0x10ac1e083c30f5a 0x2a1c09782c5095a) (w 0x8940d683310f22 0x4340ec8e450196 0x1d1c4198123002e 0x1d543618645031a))) (q (q (w 0x1a743288a531726 0x6453387810c82 0x12040bf40cb8bfe 0x227446e83310af6) (w 0x194452980cb11b6 0x6e408d40cb8032 0x89454383c30ad6 0x1a745c9875503b2)) (q (w 0x5c091818d0c82 0x2a1a075c8330e8e 0x226c466802302da 0x232c46388cf10b6) (w 0x1c24322818d01d6 0xe4320869d06ae 0x6453387810196 0xe601e8087011a))))) (q (q (q (q (w 0x3a6c08880651b79 0x46c3ef88ed0416 0x48c09880811042 0x213c3a38833051e) (w 0x239446288d5113e 0x6d4043803910c6 0x8ec2d840398032 0x21e1cf8e488103)) (q (w 0x2362cf85b90091 0x2eea065c581030d 0x20d41d18ce10bf2 0x171c47a8e83018e) (w 0x76c0d880ce818f 0xf0c19240eb8af6 0x9c62a81890116 0xd5c384802302fa))) (q (q (w 0x24ac2698ba4804f 0xd9a07bcb3901df 0xa7c41440eb81d6 0x4362c089668217) (w 0x88402382b10315 0x5c3968791025e 0x11e34a84d0802f 0x6f2088c51302c5)) (q (w 0x5e429f4017802e 0x318a08dc89b1032 0x26e40598cbd0b06 0x26e418f805b02bf) (w 0x15c29183bc80b7 0x15e320869d0656 0x8bc24a84c70a85 0x17ac2f8844300ae)))) (q (q (q (w 0x214c45086e7063a 0x9441248a670f02 0x278c5f04163914a 0x1afa0b6c7f70cf2) (w 0x16d4298852f0222 0x230c46788d30af6 0x19443da88cb118e 0x18c426984c08223)) (q (w 0x28d40bbc6290c5e 0x194452988450662 0x21143188d9e82ff 0x294c5d583751256) (w 0x48c07041878ca2 0x1bdc51a83311b42 0x194452987b50c82 0x62e12d810481c3))) (q (q (w 0x4120d6c2630209 0xb4c05c40ad815a 0x6ce17781048173 0x4120dcc2f10209) (w 0x29c08241bd84ca 0x2860508104814f 0x4120e0c2e70209 0x2ac08241d785ca)) (q (w 0x2ce05981048157 0x41204bc0970209 0x1e5c08241d98616 0x79e52d810483c3) (w 0x4120f4c2d318f5 0x31a408241ef98da 0x85662d810483f3 0x412114c2d313fd))))))) (q (q (q (q (q (q (w 0x33a4082422d994a 0x8fe6808104847b 0x412128ca130209 0x358408242559abe) (w 0x44e089810484b3 0x41212dcc310209 0x36040824263987e 0x9ae4cd810484cb)) (q (w 0x41213ecd750209 0xb4c54d42818a72 0xa3658f81048513 0x258a14ccca10209) (w 0xd64082429b85a6 0xa8e16986da8543 0x412158c78d0209 0x97408242b396a2))) (q (q (w 0xaee574810484bb 0x41215ecb7f0209 0xb4c51f42c39b2e 0x7160e28104858b) (w 0x592164cd450209 0x2c5c082416585a6 0x90e121810485af 0x412171c2d31019)) (q (w 0xb4c44242e5999a 0xba618f810485cf 0x412175c6d10209 0x29dc08242ed9cc2) (w 0x9b6169826c85df 0x412178cd4f0209 0xb4c0e142ff9d0e 0x1a603481048387)))) (q (q (q (w 0x412181c6b30209 0xa94082409b8136 0xc2e2668104854b 0x412186ca7f0209) (w 0x318c08243119216 0xc7e58981048627 0x41213cc2d304f1 0x5ec08242d387fa)) (q (w 0x49e093810482f7 0x41211bc2370209 0x324c082409d813a 0xc961a981048643) (w 0x412022c0450209 0x6ec08243338b0a 0x37606e81048377 0x41205bc0b70209))) (q (q (w 0x1d4082416d82da 0x21e043810480eb 0x41219fcd7d0209 0x16c082415f82be) (w 0x5560aa810480b7 0xcca063c0c70209 0x543f6410583fe 0xd1677888108667)) (q (w 0xd1e0f1851b078a 0x33fa066c2030199 0xd36330865d17d2 0xd3e5d58969005d) (w 0xd462c685870c51 0x38aa1a9c24f191d 0xf0c64783c1048e 0x152c1a9886d0662))))) (q (q (q (q (w 0xd4e1c0834c848f 0x168c37185b31899 0x142428283ff09a6 0x190437b83710246) (w 0x5a1aac6510f6a 0xf04098868f0966 0x155411a81a7056e 0x294c1a886410d8a)) (q (w 0xfea00bc3310ca2 0x80c0f841a782ea 0xade10282ea83e3 0x323c1e1824b0d29) (w 0x6041c388ff0ca6 0x190437b83570e12 0xcc43288a5306a2 0x11846fa87648497))) (q (q (w 0xc1c11a42eb83fe 0x87c0ce43598fbe 0x323c1e183c104ea 0x190437b81e3046a) (w 0xcc43288a5306a2 0x39ec50487a6833b 0x9d60ff8b8508c2 0x17f21afc0150fd1)) (q (w 0x17c2b7436585f6 0x8c1c182c686d7 0xb2a163c0d318aa 0xdb6741851f0746) (w 0x1a1442485b501c1 0xd8c00c884d108a 0x11ca0bfc17f01c3 0x21c400b88dd031a)))) (q (q (q (w 0x1944529833106a2 0x18a4318892a802f 0x194452983310af6 0x4bc098838a86df) (w 0x24e44c3879100f2 0x1b141b788db1292 0x294c19883510c82 0x1c2401180170ca2)) (q (w 0x148c3c8407986ae 0x88411186ef10be 0x1c24011801700f2 0x1e043288a5306ae) (w 0xf3c396401794ce 0x243c1b38aa103b6 0x299c3c088751212 0x1944529833106a2))) (q (q (w 0x23a41b788ea80f3 0x1e42388bab002e 0xcc407081870c8a 0x5c01c817e802f) (w 0x3440f340178022 0x5040f7823f0572 0x36841b88237048a 0x5d412881230062)) (q (w 0xba414b83ed0f22 0x1bdc1b180b300b6 0x241a018c3310c82 0x243c48988cd065e) (w 0xd5c3c9875f11d6 0x226044890c80f3 0x3a418083c10af1 0x8d40f1821f04a6)))))) (q (q (q (q (q (w 0x190437b8c8f1b42 0x1944529833106a2 0x3461ab87090046 0x238c27584010321) (w 0x1104068864b070e 0x1d7c088894b092e 0x18bc273835106ae 0xcc43288a530c52)) (q (w 0x15ec533878117ae 0x3afa070c3630112 0x27d431a85530362 0x38448b8367119e) (w 0xd5c3af816d17ae 0x139c53387810f6a 0x2242bd86290c5e 0xcc43288a5306c6))) (q (q (w 0x231422080d081c3 0x18bc0708a0111da 0xd8c03c80890af6 0x299c3c0865114a6) (w 0x11843e940798662 0x20244148b8503fe 0x241c46e824b02d2 0x23ac438890f119a)) (q (w 0x1944529833106a2 0xcc42bd817681c3 0x2fa074c65114a6 0x1c642fd81910a5e) (w 0x236c1c1849719aa 0x67409c88cb01b2 0xd5c3af80e910da 0x1944529833106a2)))) (q (q (q (w 0x242205fc0e10c8a 0x1e043da887501d6 0x294c198835114ce 0x28e40bb40eb8ca2) (w 0x191407080eb017e 0x1944529803100f2 0x5e0088331002e 0x211c00c896905b5)) (q (w 0x126a03cc031002e 0x99c414888d025a 0x211c466828f09b6 0x3861f28908817f) (w 0xa3c4038149104d 0x4460ce8845070e 0x15ec0ce83530111 0x1944529833106c6))) (q (q (w 0x18c45d5892a825b 0x151c414412f8c52 0xc44238079051e 0x32bc5554079802e) (w 0xd8c00c8521107a 0x44403c857b025e 0x294c320869d0062 0xc619880170ca2)) (q (w 0x1e643880bf121d 0xd8c00c8685068d 0x18a426986310982 0xd4403c812d0c5e) (w 0xc43288a530662 0x3bc44464079802e 0xd8c53a886f020e 0x41a05fc3570e12))))) (q (q (q (q (w 0x2fc1a6844b0702 0x2fe3288a530662 0x94c20f84410809 0xa9c5a5867b01a2) (w 0x1c543d48e150712 0x1e043da868f0d96 0x1c24011835114ce 0x294c2bd862f06ae)) (q (w 0xf0c1e083310ca2 0x217c55f885a81a3 0xac39641078442 0x1a741ab870906b6) (w 0x344015c3310c82 0x1e041b18089020e 0xd4c0ce408994ce 0x294c05f808901d2))) (q (q (w 0x5c01883310ca2 0x49a00bc079036a 0x26742208da104a6 0x6c44fa838906b6) (w 0xd9c46780eb01c2 0x1c2400b8909121e 0x1ed432086f706ae 0xcc453387810ca2)) (q (w 0xd5200bc0110062 0x241c123824f0702 0x1bdc1ab8709121e 0x5c529833106a2) (w 0x244c32286410ca2 0xc600b890f185e 0x93c57a83cf191d 0x297203cc3310d2e)))) (q (q (q (w 0x31f4117824d098e 0xf0c03c89090046 0x5f434b82b50782 0xcc41a88031053e) (w 0x27ec1ab870906c6 0x194452986410dee 0x20ba00bc011002e 0x29ec34283c504ea)) (q (w 0xe241b1801f0056 0xeda018c597033a 0x286406c83cf0bbe 0x18c431488490f26) (w 0x20ec423883f0cba 0x14ec2d980051062 0x190434e835706ea 0xe04198865114a6))) (q (q (w 0xc42cb819d0712 0x7fc1494005802e 0x1ff40b4858f103a 0x12a03cc85b118a) (w 0xe2424b80d9042e 0x20042c787de8113 0x1e411287950112 0x190434e83570f26)) (q (w 0xcc41a88a670f02 0xe1c1c0865114a6 0x2f0203cc5b3033a 0x1e409b880b176a) (w 0xe042c0809b0a76 0xdd42cb819d070e 0x5c01880050002 0xffc0ef897c800b)))))))) (q (q (q (q (q (q (q (w 0x1b8c269850102de 0x83424686310b66 0x1974330857101e6 0x188c08e805f0ade) (w 0xe1c1ba83310b02 0x6741c08031000a 0x47202fc0170b2e 0xc4002805f1bc6)) (q (w 0x165c0ce8381070e 0x1fa002c011002e 0xdd400b401f803e 0x20fc06c883a80bf) (w 0xbec02f80391062 0x7c32283570b2e 0x17e1b18017000a 0x243c4248b570001))) (q (q (w 0x190434e833100be 0x88415a405f800a 0x1fc41ed881080f3 0xf141e18e2b004e) (w 0x25d462a8b710706 0x19141ab87090046 0x1944529833106a2 0x2124550817c804f)) (q (w 0x7c2cb8027121e 0x1e402f8363002e 0x7e002864113f6 0x9e48782fb10dd) (w 0x3b41228c7106c1 0x25d46178c7d1402 0x1e4c384859705f6 0x19044fd807906ae)))) (q (q (q (w 0xa7c1b183230786 0xc6c00a8ab680bf 0x9c02f882b122e 0x16041b18323078a) (w 0x243a02fc3570e12 0xd441ab8709058e 0x1e43288a530662 0x203fc64113f6)) (q (w 0x31f4117824d098e 0xd441ab87090046 0x27ec03c865114a6 0xf040be829f0c82) (w 0x8e19886970786 0xdd4467855d06bd 0x1a5c1e280231056 0x17c322807f053e))) (q (q (w 0xcc432089fb0b2e 0x3bc455b831a80bf 0xf14011882b122e 0x1c241b18323004e) (w 0x16841fc402786ae 0x7c477888df091a 0x8c1e2882b159e 0x9c322807f0d2e)) (q (w 0x272c00b859700be 0xcc400f80051726 0x1292002c03d0022 0xbc40af401789de) (w 0xc4c128401f8406 0x1aac09940238166 0x6401583c30d1e 0x190437b899d003a))))) (q (q (q (q (w 0xc7a00ec3310c1e 0xc6c013c24505e6 0x33c0ed405f933a 0x244c43e890d0af6) (w 0x17fc01583c300be 0x190437b801900ca 0xd4453387810f6a 0x14198865114a6)) (q (w 0xc601e80110062 0x39403085170039 0x20c4426817d1b42 0xf0432086f71082) (w 0x8d417b82f303c6 0x1442383630d0a 0x4401e80310032 0x204202fc019107e))) (q (q (w 0x1eac03fc7cf043a 0x157403f40899c6e 0x26c441e883b0346 0x27ec02f808903aa) (w 0xa7c1ab86410e12 0xd8c342884d108e 0x17e01880050032 0x1e4426380150fb9)) (q (w 0x87c12682d5045e 0xf041988c8f06a2 0x190437b845f00be 0xbdc17a865114a6) (w 0xe240f180310636 0x204c072801c80ff 0xf046d0817d1046 0x1840018517078a)))) (q (q (q (w 0xe240f1807f06ba 0x190437b83570e12 0xc6c17b82f3000a 0xcca001c03d0062) (w 0x68c471401d85f2 0x17c148801d105e 0x27ec0188ecb1226 0x3aca00ec0030c82)) (q (w 0x1fb422f855d06ea 0xd8c32089fb002a 0xc0188ecb00be 0xac01e401d803a) (w 0xc00e882f078a 0x1f72001c0110032 0x1e44263881f1d3a 0x87c12682d5045e))) (q (q (w 0x1bdc1988c8f06a2 0xf43288a530c82 0xbd417b87ab0782 0xc6c22f81e30e12) (w 0xc02f803106ae 0x20ba00ec389000a 0x6401583c50896 0xf400e800300be)) (q (w 0x11c418c40038022 0x160447a8288803b 0xc614580ce8057 0x194758801d0071) (w 0x7600280030c8a 0x19464780270469 0x9e00286410dee 0x30ac41481050699)))))) (q (q (q (q (q (w 0x1a74475804b1012 0x294c19883510c82 0xe1c1c080030ca2 0x15ec0b380308097) (w 0x1e043da86410d3a 0x294c198835114ce 0xbaa018c3850ca2 0x3c44543405f970a)) (q (w 0xc4403805f126a 0x190434e86450bfe 0x9c1c380050006 0x87c1aa886c8063) (w 0x9c1c0804b0062 0xf40018331003a 0x323c1c08d58803b 0x16ac16582450c7e))) (q (q (w 0x171c032858104ba 0x190437b801d007a 0x42200ec003000a 0xf0416c8171002a) (w 0x93c12687e5104e 0x117c3d581e3046a 0xd5c3848065191e 0x190437b86c513f6)) (q (w 0x1944529833106a2 0xc60018005003a 0x12e198824f06a9 0x9344368a8502cd) (w 0x6140c485c50786 0x241c14f882d0d2e 0x1bdc4fd86450096 0xd4453387810c82)))) (q (q (q (w 0x17e3288a530662 0x2e72025c3810095 0x24d44c781ff00ee 0x20b434b8175079e) (w 0x4240258907100e 0xe0c1c3838500be 0x17fc19880310702 0x1432089fb00ca)) (q (w 0xac01e801d0006 0xc0028363003a 0x1f9410e8934803b 0x9c367824f03c6) (w 0x1c2400e8005191e 0x9e32086f706ae 0xe0400e8a230009 0x7601e8003004e))) (q (q (w 0x742e3836d0629 0xc002806506c6 0x2945fd40038022 0xc340d68282800b) (w 0x7612880b3032a 0x20dc4268161107d 0x98a013c0190006 0x1f5c01083ff013e)) (q (w 0xec15385b50b3e 0x22b445288a70dce 0xc45088a9113e 0x1e0432887b506ae) (w 0x172010c02714ce 0xa9c2cf824507fe 0x23c451c88eb1262 0x2c400388ed11d2))))) (q (q (q (q (w 0x1ed401380b30042 0xc4400e40218ca2 0x434010803c803b 0xc611b80988043) (w 0x48c5d580ef0a09 0x294c373889d0e8e 0xc41b80210ca2 0x17e13f80e68097)) (q (w 0x194c57b85b9008d 0x1f5c2f785f10b3e 0x80418e83ff0ff2 0x206414b83ed020a) (w 0x214c000816905d2 0x1b9c45388a91142 0xd5c3848b93137e 0x2cc32887b5114a))) (q (q (w 0xc44f804b00b6 0x9040ec8264808f 0x1ec03888690432 0x204c046404b87ee) (w 0x24d42bd897d1046 0x1041ff804b1052 0x2eac1a788970a12 0x19443da8e1f0c8a)) (q (w 0x7140f087470246 0x21c76c883300ee 0x40c68343078a 0x12a032c021008e) (w 0x2eac1a788970082 0xf2c76c80871c3e 0x20fc64e81691022 0x19442488311082)))) (q (q (q (w 0x840008ed9010e 0x1bc132404b808e 0x10410d81d90482 0x2eac0e8801d07ee) (w 0x387c0a9834f112e 0x21c0598ed9038a 0xf401080470096 0x861528242803b)) (q (w 0x277a00ec3750039 0x4400e4041837a 0xc141a08172803b 0x289c34181e3055e) (w 0x11e0bc83c50652 0xffc2f286030b3d 0x8f40ac8999086e 0x1ed43c083070fae))) (q (q (w 0x15ec3288a671452 0xf40f98819114a 0xc00e88a9114e 0x38640a488108097) (w 0x56434d851b078a 0x167c12283ff00ba 0x16d42bd87b51a52 0x211c42288490ca2)) (q (w 0x17600e8019109a 0x304c22682bf0041 0x3b6415581c5090e 0xdaa010c087003a) (w 0x17400e8bab0556 0x4d427e8a2680bb 0x9141ff87b9078a 0x71c08e80230a12))))))) (q (q (q (q (q (q (w 0x1904389801f02a6 0x8c402580b30042 0x4401e801d00ba 0x160408f401d86ea) (w 0x11c40648018803f 0x2d545e94021803a 0x8542f18251091a 0x7418b82e90062)) (q (w 0x22b401088370166 0x1eac40c40318006 0x227c0f9804b84e6 0x8441b805b0062) (w 0x32400183570e12 0x861ba801d08e2 0x10dc2f285ed0739 0xc625c84a10912))) (q (q (w 0xc741d68649146d 0xbcc2f68bd107be 0xffc71986190b3e 0xaa415084650672) (w 0x1c2425c884d045a 0x2ac32887b506ae 0x15ec53387810062 0x840138847108a)) (q (w 0x72013c019003a 0x9e23880270632 0x65c01f81190435 0x54c0e886e905ae) (w 0x86a017c02f0166 0xaa41cc819504b6 0x9c40178259061a 0x2aec0e880230316)))) (q (q (q (w 0x2cc00e81530dd2 0x54c55d819b0162 0x1862011c01d045a 0x11341588339059e) (w 0x8c25c84a100ce 0x9c0598021003a 0xf400e84710192 0x7600880210082)) (q (w 0x1ba41f180ff03d1 0x8e00e802182a6 0x227c01d80150fad 0xf1415c88190462) (w 0x20dc19180d306ae 0xc0c988a9115a 0xd2013c01d0032 0x1c4aa80370286))) (q (q (w 0x263c5a28077107e 0x27ec2468811048a 0x2bc45148e190d7a 0xbec069829f0c82) (w 0x21244268847108a 0xbe013801d0032 0x23dc4878103120d 0x27ec03c83570f26)) (q (w 0x8c01740318c82 0x263c0184023804e 0x28c55b82df1d96 0x27ec017802300ee) (w 0x9a011c01d0c82 0x8e00880231c3e 0x17544328e011041 0x117c77887ce804f))))) (q (q (q (q (w 0xbe00c81e51c32 0x1fc417c8d090f9d 0x20441e2813517a2 0x1c24426801d005e) (w 0x2132017c01906ae 0x20fc001883701fa 0xbe00c8023005e 0x8040ff81eb0fad)) (q (w 0xc6001815d0396 0x60c1e3810f0acd 0xf1461587ab0a66 0x1c245c989bf0d6e) (w 0x69c3fc403586ae 0xf1409a84c50f82 0xc45680311032 0xc600e83570e12))) (q (q (w 0x2f4c2468a2109d9 0xfe1ab88ad16aa 0x227c0f9804b1361 0x8c4538031007e) (w 0xc1ab8709005e 0xb8414e84948063 0xf041e180df05be 0x1f5c3e0885505f2)) (q (w 0xc403b80a30152 0xd5c320870913f6 0xc45288a1005e 0x374c43d4031803a) (w 0xa4245403f9666 0x12bc05782fd082a 0x35746da88a7007e 0xc53380310f02)))) (q (q (q (w 0xa60178023003a 0x39ec018c035105d 0x1f4481887d11c6 0x84014403f8126) (w 0xf9a020c01d005e 0x117c3e6404b9a46 0xd5c3848395026a 0x1fb417c82de80b7)) (q (w 0x381c2a7405d9d96 0x12c02e80cd00b6 0xfc02080770146 0xbc011864113f6) (w 0xa470f801d0052 0x116448d40238022 0x18a432483650ae6 0xeb43b6878f0afa))) (q (q (w 0x27ec5298df10d2a 0xf041e183930f26 0x34c1ab86410ca2 0x352014c2fb18aa) (w 0x315406989fb0782 0x8a017c2fb0c82 0x27ec031402386ea 0x190462a80d30092)) (q (w 0x64c45088530dce 0x8c322803d114e 0xc00e8db51152 0x106001883706ea) (w 0x7cc40c83c518a9 0x176078802280b7 0x107420240418082 0x8bc2dc85a30ae6)))))) (q (q (q (q (q (w 0x1c9432887b5092a 0x21404584ab0906 0x1961ab87930356 0x30c0928c9f1011) (w 0x8c19a8185105a 0x1940294067803a 0x34c2a483490786 0x11c400182fb18aa)) (q (w 0x14e32089fb003a 0x76c03180490775 0x3b3448780e11542 0x19c02988fb1212) (w 0x1bf43c089fb00f2 0x8c3228a670c82 0x1252020c01d0082 0x29c422186951c82))) (q (q (w 0x1f0c1a483c30492 0x8d451386bd14ce 0x20f442382fb053e 0x21044248845146a) (w 0x8c32280411062 0x441ba803d003a 0x10623880230632 0xbec35e81631139)) (q (w 0xc4548db5114e 0x1dc0104049803a 0xe0407d8245033e 0x3b6470f804101a6) (w 0x7432089fb0092 0x7f428540218046 0x115402b838102ce 0xc743e181db04fe)))) (q (q (q (w 0x237c766890f01c2 0x1e401088fb1212 0x299c4fd87b50f02 0x7432286410ca2) (w 0xdd401e80230092 0x16c454401d80ba 0x42c01740218006 0x4400e4023878a)) (q (w 0xc01c8836803b 0xbec2ca4041803a 0x213408f83268093 0x13ac12b846880a7) (w 0x28d45eb80f70836 0x21244208831108a 0xd5c3848645108e 0x315c146405789d2))) (q (q (w 0x20411f805b8a0a 0x29c41798057037a 0x1a0433c85950f02 0x7441d849714ce) (w 0x5542c080531092 0x10400e8039107e 0x554040805a8083 0x1240204053837a)) (q (w 0x20ec424883f092e 0xe2020c01d0072 0x10401e4039803a 0x1f5c2c787f88083) (w 0xd5c0fb803b0a2e 0x7400188a9115a 0x7c021403b8082 0xf5c11a403b8076))))) (q (q (q (q (w 0x194c3d48719183e 0x106c275846907de 0x19143738bd701ee 0x229c45488a110a6) (w 0x294c1ab870909d2 0xc53387810ca2 0x107c2034043803a 0xa140c883690036)) (q (w 0x272c02185970002 0xec0fb8b930cf2 0x344c453889b1142 0x1f6a000c003003a) (w 0x1ee423481cf170e 0xcac1e283070e32 0x78c11a841b0b0e 0xffc20c86770dc6))) (q (q (w 0x198428486310702 0x294c27482230cb2 0x194432a86791396 0x7428284d31726) (w 0x1ba40508be102a6 0x3cd4122834b0202 0xec04385050e02 0x1040a98155003a)) (q (w 0x204282401b8002 0x1040a9801b037a 0xd2a00dc5810002 0x5540a98bf5037a) (w 0x10e09b803b803a 0x602080010036 0xc44f84b111d1 0xe0405083588037)))) (q (q (q (w 0x1ed400d827d0256 0xec18588f10ca2 0x23b4001889f02a6 0x15ca000c0410002) (w 0x22b417d80d315ba 0x740008d131116 0xdf200dc0031152 0x34c1c0804984da)) (q (w 0x125c216405782a6 0x9a40cb8ecb1116 0x2f8c19d823900ae 0x1dc12286e918fa) (w 0x38844fd877306fa 0x34c62a86410702 0x6c0a9801d036a 0x15e00082fb0082))) (q (q (w 0x1ba407f8ed90675 0x1dcc1c0807706f6 0x432082fb01a6 0x15c020801b02a6) (w 0x16e3b9846e80af 0x4dc5fa8ac5000d 0x10400d815300ae 0x330c55b8772800f)) (q (w 0x20aa02ec15300ee 0x1ba40cb813d006a 0x1c5fb877b00ba 0x4dc47d88750036) (w 0x402b86410082 0x2b140f44007803a 0x4dc0a98bf50002 0x18e020801b00ae))))))))) (q (q (q (q (q (q (q (w 0xe5c06b89bf1201 0x25f44bb8175009e 0x2adc66181cf0dd2 0x13e0a9813705e6) (w 0x233c5f085a100b5 0x1d5428a85ac80cb 0x1bc41cb8bb7011e 0x25f4415897702ea)) (q (w 0x19466181cf0dd2 0x32d44058025009e 0x237c28483ff19be 0x18c5fb8bf90ef6) (w 0x40a98bf5048a 0x10409b88fb10ea 0x1c02b801d119e 0x1dbc41040078036))) (q (q (w 0xe041e280831a82 0x19040698c550ee6 0x74462815305f6 0x23b40208003113e) (w 0x601e8001000e 0x4ac05680a7141d 0x71c571400782a6 0x22b41ab85b50f26)) (q (w 0xc41b88a9114a 0x6e00c801d0002 0x6c06d895b0961 0x644248845109a) (w 0x35b409a8344804b 0x1e4c3ca87cf004a 0x21241ab85b50e12 0x4422884d1076)))) (q (q (q (w 0x9600d8019003a 0x8d40f683070f99 0x34341c089bb023a 0x9ac1a58a6b0202) (w 0x40aa81530a0a 0x190438980250036 0x6c0128043003a 0x256c2bd805e8037)) (q (w 0x11c0bc8783078a 0xd5c40c80db0e12 0x228441b81f3114a 0x20a2012c00310a6) (w 0x151c47b8847008e 0x10a4122856f0cce 0x3cd426f86b507fe 0x554282834b0a12))) (q (q (w 0x106000801d004a 0x14b42a38cb10969 0x25a4270822b0ade 0x1d540208123029a) (w 0x943208b930d8a 0x106000801b003a 0xd0c3f28ef11269 0x252400e88cb0d5e)) (q (w 0x40128041108a 0xd0c778897c804b 0x21244678aa102d6 0x400180251152) (w 0x71c3eb4025803a 0x20641e28a27060e 0x9aa020c00303e6 0x13e012800102a6))))) (q (q (q (q (w 0x704039867305a1 0x1ba41f8856f0182 0x1ad432c84290426 0x1c042848f350202) (w 0x56c0098a430a0a 0xec0a9800f1a1a 0xc3a02bc087003a 0x10b440a405f829e)) (q (w 0x1eaa031c01d0fb6 0x1f341e281830826 0x13c02b40658fba 0x94000801b0082) (w 0x6c02188a88037 0x6e01e8003004a 0xbc465f814f0641 0x6a012c2031a1a))) (q (q (w 0x2020c0010042 0x2a7c2a440218042 0x10e00d801d156e 0xf8429f842d18a9) (w 0x40218ef11e4a 0x3222021c01b003a 0x1f3c3e581c30b3a 0xf144088ef1153e)) (q (w 0x20ec42482fb18aa 0x278439a8043108a 0x7400080db149a 0xa6c6e740438036) (w 0xf142a6404f8412 0x10a02bcc5501a6 0x400d8041009e 0xd2c0198bf4809f)))) (q (q (q (w 0x740a982c50a12 0x2ecc35180568067 0x40a9864100ba 0x6c021801d02ca) (w 0x16841f440418082 0x13c55b804100bb 0x2d2020c01b003a 0x34c1c085751d1a)) (q (w 0x1be2ce872e80cf 0x24d2038c2031101 0x20c64482e100de 0xf1403887cd00c6) (w 0xe0455b80430002 0x278439a82e305ce 0x6c020804f01b6 0x740278ab700ba))) (q (q (w 0x7c41b401b8036 0x10600d80190006 0x9ac17f82c91a2d 0x78c13782f30572) (w 0x7cc40c83c5144e 0x10e00080031152 0x104021801f0035 0x78c18281dc803f)) (q (w 0xf1451480c30d06 0x20dc40c804702f2 0x214c45088a903e6 0x5ea020c0010006) (w 0x3ec06e8053012e 0x6c0de858119f6 0x8d41c080fa8087 0x1d419f82f31592)))))) (q (q (q (q (q (w 0x6c02081bd003a 0x10600f80410086 0xaec07c82c903f1 0x1f5c13582ff0142) (w 0xf1451382f3060e 0xc45481f31032 0x11e020801b0002 0x18c3e689610375)) (q (w 0xf1406d8a4d004a 0x10c1ab870916e6 0x11c0208001003e 0x4dc003401f8036) (w 0x6c0208047003e 0x212a00fc021000f 0x165c017829f0052 0xc42688411062))) (q (q (w 0x15478340218032 0x9610389bb1126 0x1540268547035d 0x9e410182691a9a) (w 0xefc1c0802500ae 0x840008c5501a6 0x1c00f801b003a 0x224c09a880a8043)) (q (w 0x82470080951056 0x7455b805c804b 0x16bc012877a8053 0xd5c38480290412) (w 0x212448b81370002 0x7c00380190042 0x19c10887ee803f 0x9dc1708a9f1de2)))) (q (q (q (w 0x36c4f0801d10f2 0xf2010c0d305f6 0xa7c1d680211c56 0xbc1e083c50786) (w 0xbec03c8c550356 0x6c2cb80010006 0x36c4f08a4d0c8a 0x1c00f865114a6)) (q (w 0x6ac0118c548043 0x1c406d8a4d05f6 0x8403c80d30702 0x400d85970006) (w 0x1c00f80db13c2 0x237c76681a28037 0x6c0148ef11056 0x89a000c001000e))) (q (q (w 0x39ba003cce71c02 0x1d244498d4b00aa 0x7ec013401b8742 0x103c35c81a119ce) (w 0x7e0ea85af0036 0x224c12a8f070451 0x2f40cb83a1027e 0x7c70285d51a86)) (q (w 0x7e001819303aa 0x272000c0110001 0x8a45d0402180d2 0x466e825f001a) (w 0x50c695800b0676 0x840018837006e 0x20fc00188370126 0x64426800103ca))))) (q (q (q (q (w 0x3601689828017 0x1ac07f80f50351 0x55c16082bd05ca 0x7240d9823f0732) (w 0x2134034813b1582 0xc00c8837052a 0x45c32140238002 0x5440cc8675022a)) (q (w 0x1642012c0190eba 0x2a9403d802515f6 0x211c41e8a990bda 0x20dc14a801d1076) (w 0x79441f80230006 0x299c3c080010032 0x345d040238016 0xdc6958cdd193a))) (q (q (w 0x2c14a80230286 0x6400188370002 0xf0424780168017 0x182c308873b05ea) (w 0x213411a81e308da 0x24c010883f1062 0x3bc441f85c9001b 0x20dc4268001108a)) (q (w 0x386400e883b0006 0x18200bc0190016 0x1ec5c0883f0b92 0x213411a82f31c76) (w 0x400b80219c32 0x2112005c00b0032 0x20dc4268001001a 0x386400e883b0006)))) (q (q (q (w 0x64107883f0b92 0x2006c00b0416 0x2c105800d0042 0xbb4049400b8032) (w 0x21340018837107e 0x3600081e50032 0x24c08980b7107d 0x2914140831f0486)) (q (w 0x8d40f182f3077e 0x2134000800d1c32 0x3600c8003106e 0xf0c289850d0189) (w 0x11b400bc38f0726 0x213422f8453144e 0x126417c88411062 0x1f3c54f883b107e))) (q (q (w 0x117a010c019003a 0x840f280239c32 0x2c3e78001001a 0x51c03a400d8032) (w 0x860018837003a 0x9600680190016 0xf7c179833f00e9 0xc41b81bd003a)) (q (w 0x2c0128e19067a 0x289a006c019001a 0x11b411a8453002e 0x20fc4208831109a) (w 0x40f2883f0932 0xbe400e8a9f1076 0x6400587cf001a 0x2c3e7800d0046))))))) (q (q (q (q (q (q (w 0x84429b400b8032 0x199c0a38bd4801b 0x8b4423831f048a 0x20dc51382f3108a) (w 0x78c70c80010006 0x5e01e83c50032 0x409d85631581 0xf1400188370042)) (q (w 0x640058811002e 0x5c70c88d0802f 0x5e00c800b1022 0x2fbc305848f0241) (w 0x3441f85530986 0xbe417a87cf0d2a 0x289c4df838f0726 0x21340008b9303c6))) (q (q (w 0x20ec1e288411062 0x78c70c801d0032 0x5c0058811078a 0xc22005c0110032) (w 0xabc13d834116d6 0x78c51386830d8a 0x5e41e286410652 0x214c450889b1032)) (q (w 0x42ff801d0006 0x40f28897001b 0x12200bc00b0072 0x661d08887028e) (w 0x79400e80030235 0x5c01c80190002 0x3200bc0010016 0x3601c800303e6)))) (q (q (q (w 0xd2a00cc40b0001 0x290c0aa855b0246 0x74778840900da 0xddc5a440218002) (w 0x1f3412d8ed90276 0xd0c5b58077078a 0x19043628dab1796 0x640108001110e)) (q (w 0x360058039001a 0xc44d8e451a6d 0xf345e54021803a 0x8400c8091031e) (w 0xffc5c986c3002e 0x740df81230a12 0x360058039001a 0xab40ed827f0d29))) (q (q (w 0x6040848847146a 0x20c432285ff107a 0x194c06d895b1082 0x1e0401e83570e12) (w 0x211400e883b14ce 0x20dc00088970fe2 0x5e006800b0006 0x288c423838103b5)) (q (w 0x210441886450bfe 0x5c41f88450002 0x2c0068a670f02 0x6ec063400d807a) (w 0x5e00085c70006 0x3a0c35d83810a49 0x345440c83c51cb2 0x400e800303e6))))) (q (q (q (q (w 0x17e41654019802e 0x171c60288870f42 0x3401c80190043 0x176200cc0010016) (w 0x1f3c54f848d05f2 0x408480cb1ce6 0x3400b801d1076 0x2e00880190016)) (q (w 0xae43fc851700c1 0x4001889f115a 0x402882dc801b 0x8e19b82d28033) (w 0xadc09d80190019 0x400581450142 0x5d42698128801b 0x2f4c5aa8b6f0a0a))) (q (q (w 0x2e4c24c87350eaa 0x226c45687d701b6 0x6600e8003113e 0x350c73d809310c9) (w 0xc440ff80bd08c2 0x5541964025827e 0xf140714027803a 0x9c410835d0466)) (q (w 0x1c2400c813f004a 0x96320869d06ae 0x6b405682a90371 0x17b408940098012) (w 0xa5c2f282f30392 0xe5455f843d046a 0x28e440088d511d6 0xfc46288f111d2)))) (q (q (q (w 0x411680250012 0x1e14005800d0032 0x2272004c01d01b6 0x1e144538db5157e) (w 0xc44d88a501b6 0x2ec414400d803a 0x2ec40e40258fce 0xcc00640278fb6)) (q (w 0xc0a004c00b0012 0x145c1e285330306 0x22b444e87f91032 0x8c17781bd113e) (w 0x28415b813b0576 0x2c0008003028a 0x54c11d8504801b 0x640de85810b62))) (q (q (w 0x36004800b001a 0x1dcc53982f90fcd 0x1ba45fa8077048a 0x2eb200cc9fb02a6) (w 0x543eb80830932 0x36c01a87351032 0x228444f889b113a 0x2c00e800310a6)) (q (w 0x2544884023801a 0x4fc10281d1039a 0x200c01a40298016 0x145c6568f190fe6) (w 0x1ffc01a87ee805b 0x193c2468a210fe6 0x4014802d0caa 0x2fdc00383570f62)))))) (q (q (q (q (q (w 0xa600580230012 0x240c43e803111c5 0x2fdc0038029005f 0xa600480230016) (w 0x20840d1829f11d5 0x34003802911aa 0x2c004802317ee 0x89c0cb8018800f)) (q (w 0x2fdc006801d04f2 0x1c00580090046 0x126402d40098c82 0x1941ff808305f2) (w 0x1c24016813f179e 0x740d2802706ae 0x340058009005e 0x12a004c0070046))) (q (q (w 0x2446287df0106 0x1e00e800d000e 0x2600381c70015 0xc0f982b903e9) (w 0x81c50d8574801b 0x17fc001800d0df6 0x112c005400d8002 0xa1c37d4019800e)) (q (w 0x81c4e2857500da 0x2c1038461027e 0x75c65940238002 0x404374829900da) (w 0x141453584df1e6a 0x400581530076 0xa60058007001a 0x54c13e83250755)))) (q (q (q (w 0xa401181bb0b96 0x1c00680090002 0x68c3e640078016 0x19044fd855d0fba) (w 0x3414f8024801b 0x2400e8019004e 0x732003c011000e 0x260ff8b851a2e)) (q (w 0xa5c5eb8d770865 0x26f404c86e7114e 0x1fe428a8b6f0296 0x195433c84e90012) (w 0x57416987d70932 0x7444d88a10342 0x36c3c287350006 0x5c001889f008a))) (q (q (w 0x360ff801a8013 0x4c00280590a11 0xec282815b09be 0x17c043801702a6) (w 0x4066801f0012 0x375a004c00b000e 0x1f5c28480830932 0x226c44f80150282)) (q (w 0x40668003003a 0x2406d87350016 0x11540fe8a268023 0x36d438581670bd6) (w 0x21e432986e7114e 0x1c243c280110ff2 0x19142ff835701b6 0x3344508853003e))))) (q (q (q (q (w 0xc00080070016 0x1c004802b0012 0x39c45c540118002 0xb2c73982cd19a6) (w 0x9840e98d6b009a 0x2fd40cb85c717f2 0x540a98cbf03d2 0x3400e82790002)) (q (w 0x440038001019a 0xca006c0090016 0x24008800d17ee 0xa5c0db40098016) (w 0xbcc1c086610586 0x5c1e28a2703c6 0x3600181931032 0x460038009112e))) (q (q (w 0xec28281010565 0x1c004800d02a6 0x12008c0110016 0x56c521801300da) (w 0x3404380010076 0x44003800b0012 0x214c01a889c800b 0x64c00488191142)) (q (w 0x824712400d8006 0xbe43eb800d113e 0x64c40c83c5144e 0x24000800b0006) (w 0xcc0024003800a 0x2001c00b0006 0x3c05c400d8056 0x7410d82a303a2)))) (q (q (w 0x32c000400f82a6 0x3a008c0070006 0x2fdc44b80110042 0x4003800b001a) (w 0xf400180050012 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h61 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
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
  have u93 := (R u29 Z1447 29)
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
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3931,(R u1 Z8 1),(R u1 Z8 1)⟩,Z805,Z1752,Z2871⟩,⟨⟨Z309,Z4017,Z309,Z309⟩,(R u82 Z997 82),Z1997,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z450 65),(R Z4148 u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1197 32),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3594⟩,⟨(R u29 Z626 29),Z1394,Z2513,Z3803⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R Z2911 u128 128)⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,(R u29 Z1043 29),Z2027,Z3382⟩,⟨(R Z510 u66 66),(R Z1234 u96 96),Z2285,Z3641⟩,⟨Z671,Z1430,(R (R Z2616 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3973,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z914 82),Z1868,(R u126 Z3010 126)⟩,⟨⟨Z378,Z4099,Z378,Z378⟩,(R u82 Z1107 82),Z2052,Z3464⟩,⟨(R u107 Z545 107),(R u18 Z1290 18),Z2368,Z3697⟩,⟨(R Z750 u31 31),(R u32 (R u29 Z1501 29) 32),Z2670,Z3882⟩⟩,⟨⟨⟨Z244,(R Z3998 u109 109),Z244,Z244⟩,Z952,(R u98 Z1932 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z4130 u109 109) u121 121),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3540⟩,⟨Z588,Z1337,Z2450,Z3760⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1663 1) 34),Z2710,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3935 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,(R u107 Z1777 107),(R Z2880 u55 55)⟩,⟨⟨Z316,Z4025,Z316,Z316⟩,(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3318⟩,⟨⟨Z460,Z4154,Z460,Z460⟩,Z1205,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3614⟩,⟨(R u29 Z632 29),(R u32 Z1401 32),(R u34 (R u18 Z2557 18) 34),Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3956 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z341,Z4046,Z341,Z341⟩,(R (R Z1074 u93 93) u117 117),Z2031,Z3417⟩,⟨Z517,(R u29 Z1241 29),(R Z2300 u61 61),Z3661⟩,⟨Z718,(R Z1442 u96 96),(R (R Z2641 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3977,(R u1 Z207 1),(R u1 Z207 1)⟩,Z924,Z1882,Z3086⟩,⟨⟨Z387,Z4107,Z387,Z387⟩,(R u82 Z1115 82),Z2056,Z3489⟩,⟨Z550,(R u18 Z1299 18),(R u126 Z2374 126),Z3726⟩,⟨(R Z771 u95 95),(R u126 Z1545 126),Z2679,Z3886⟩⟩,⟨⟨⟨Z283,Z4003,Z283,Z283⟩,Z963,(R u98 Z1943 98),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1176 u95 95),(R u34 Z2128 34),Z3553⟩,⟨Z612,Z1349,Z2459,Z3765⟩,⟨(R u32 Z787 32),(R u34 Z1715 34),(R (R Z2724 u55 55) u61 61),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3940,(R u65 Z29 65),(R u65 Z29 65)⟩,Z821,(R u107 Z1781 107),Z2897⟩,⟨⟨Z320,(R Z4029 u117 117),Z320,Z320⟩,(R u82 Z1011 82),Z2014,Z3325⟩,⟨⟨Z486,(R (R Z4159 u117 117) u121 121),Z486,Z486⟩,Z1215,Z2239,Z3618⟩,⟨(R u29 Z638 29),(R u32 Z1411 32),(R u98 (R u82 Z2583 82) 98),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3961,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z901 82),(R u98 Z1838 98),Z2965⟩,⟨⟨Z345,(R Z4083 u109 109),Z345,Z345⟩,(R u18 Z1081 18),Z2041,Z3441⟩,⟨Z529,(R u29 Z1248 29),Z2331,Z3682⟩,⟨Z722,(R u29 Z1455 29),(R (R Z2646 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3982,(R u65 Z226 65),(R u65 Z226 65)⟩,Z936,(R u34 Z1906 34),(R Z3093 u59 59)⟩,⟨⟨Z399,(R Z4111 u121 121),Z399,Z399⟩,Z1126,Z2063,Z3496⟩,⟨(R u107 Z556 107),Z1311,(R u63 Z2385 63),Z3737⟩,⟨(R (R Z775 u95 95) u111 111),(R u32 Z1618 32),Z2690,Z3898⟩⟩,⟨⟨⟨Z293,(R Z4007 u117 117),Z293,Z293⟩,Z969,Z1958,(R u126 Z3220 126)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3575⟩,⟨(R Z616 u108 108),(R (R Z1367 u31 31) u59 59),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3786⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),Z2757,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3944,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z828 u96 96),(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z330,Z4036,Z330,Z330⟩,(R u29 Z1025 29),Z2020,Z3335⟩,⟨⟨Z501,(R Z4165 u121 121),Z501,Z501⟩,(R Z1229 u96 96),(R Z2245 u43 43),Z3633⟩,⟨(R (R Z667 u93 93) u109 109),Z1423,Z2597,Z3831⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,(R u82 Z907 82),Z1854,(R Z2990 u62 62)⟩,⟨⟨Z349,Z4091,Z349,Z349⟩,(R u18 Z1088 18),Z2045,Z3458⟩,⟨Z541,Z1264,Z2342,Z3688⟩,⟨Z735,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2654,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3991,(R u65 Z233 65),(R u65 Z233 65)⟩,Z941,(R u34 Z1917 34),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z403,(R Z4126 u109 109),Z403,Z403⟩,Z1135,Z2083,Z3524⟩,⟨Z565,(R u82 Z1323 82),(R u63 Z2398 63),Z3745⟩,⟨Z779,(R u32 (R Z1628 u31 31) 32),Z2696,Z3904⟩⟩,⟨⟨⟨Z302,(R Z4011 u121 121),Z302,Z302⟩,(R u18 Z974 18),(R Z1982 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z443 65),(R Z4144 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1190 32),(R u98 Z2161 98),Z3582⟩,⟨(R u29 Z621 29),(R (R Z1389 u95 95) u123 123),Z2488,Z3794⟩,⟨Z795,(R u98 Z1740 98),(R u126 Z2794 126),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,Z807,Z1765,Z2872⟩,⟨⟨Z310,Z4020,Z310,Z310⟩,(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1199 32),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3595⟩,⟨(R u29 Z628 29),(R u32 Z1395 32),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2920⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,Z1046,Z2028,Z3385⟩,⟨Z512,Z1235,Z2294,Z3642⟩,⟨Z694,Z1436,(R (R Z2619 u55 55) u59 59),Z3841⟩⟩,⟨⟨⟨Z194,Z3974,Z194,Z194⟩,(R u82 (R Z916 u66 66) 82),Z1872,(R Z3015 u121 121)⟩,⟨⟨Z379,(R Z4104 u109 109),Z379,Z379⟩,(R u82 Z1109 82),Z2053,Z3465⟩,⟨Z546,(R u18 Z1293 18),(R u126 Z2369 126),Z3704⟩,⟨Z751,(R u32 (R u29 Z1502 29) 32),Z2671,Z3883⟩⟩,⟨⟨⟨Z275,Z3999,Z275,Z275⟩,Z960,(R u98 Z1936 98),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z415 1),(R Z4131 u109 109),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1155 u31 31) u55 55),Z2117,Z3542⟩,⟨Z593,Z1341,Z2453,Z3762⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),Z2719,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,Z1778,(R Z2881 u55 55)⟩,⟨⟨Z317,Z4026,Z317,Z317⟩,(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z3319⟩,⟨⟨Z469,(R Z4155 u121 121),Z469,Z469⟩,Z1211,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3615⟩,⟨Z633,Z1404,(R u34 (R u18 Z2560 18) 34),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3957,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z342,(R Z4047 u121 121),Z342,Z342⟩,(R (R Z1075 u93 93) u117 117),Z2034,Z3422⟩,⟨Z518,(R u29 Z1242 29),(R Z2302 u61 61),Z3668⟩,⟨Z719,(R Z1446 u96 96),(R (R Z2642 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3978 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,Z926,(R (R (R Z1899 u97 97) u109 109) u117 117),Z3087⟩,⟨⟨Z388,Z4108,Z388,Z388⟩,(R u82 Z1119 82),Z2057,Z3491⟩,⟨(R u107 Z551 107),(R u18 Z1302 18),(R u126 Z2375 126),Z3732⟩,⟨(R Z772 u111 111),(R u126 Z1546 126),Z2680,Z3895⟩⟩,⟨⟨⟨Z287,Z4004,Z287,Z287⟩,Z964,(R u98 Z1944 98),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R u1 Z423 1),(R Z4136 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3564⟩,⟨(R Z613 u108 108),(R (R Z1363 u31 31) u59 59),Z2460,Z3773⟩,⟨Z788,(R u34 Z1716 34),(R (R Z2726 u55 55) u61 61),(R Z3915 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z824 u96 96),(R u107 Z1789 107),Z2898⟩,⟨⟨Z323,Z4030,Z323,Z323⟩,(R u82 Z1012 82),Z2016,Z3327⟩,⟨⟨Z492,(R Z4160 u117 117),Z492,Z492⟩,Z1218,Z2240,Z3619⟩,⟨Z640,(R u32 Z1412 32),(R u98 (R u82 Z2586 82) 98),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z902 82),(R u98 Z1841 98),Z2968⟩,⟨⟨Z346,Z4085,Z346,Z346⟩,(R u18 Z1082 18),Z2042,Z3451⟩,⟨(R Z534 u43 43),Z1251,Z2333,Z3683⟩,⟨Z723,(R u29 Z1464 29),Z2647,Z3860⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3983,(R u65 Z227 65),(R u65 Z227 65)⟩,Z937,(R u34 Z1910 34),(R Z3094 u59 59)⟩,⟨⟨Z400,Z4112,Z400,Z400⟩,Z1129,Z2064,Z3498⟩,⟨(R u107 Z557 107),(R u82 Z1316 82),(R u63 Z2390 63),Z3738⟩,⟨(R (R Z776 u95 95) u111 111),(R u32 Z1620 32),Z2691,Z3899⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4008 u117 117),(R Z295 u66 66),(R Z295 u66 66)⟩,Z970,Z1959,(R u126 Z3222 126)⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,(R u98 Z2151 98),Z3577⟩,⟨(R Z617 u108 108),Z1369,(R (R Z2485 u111 111) u128 128),Z3787⟩,⟨Z792,(R u98 Z1736 98),(R Z2778 u62 62),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z829 u96 96),Z1799,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z331,Z4038,Z331,Z331⟩,(R u29 Z1032 29),Z2021,Z3337⟩,⟨Z504,(R Z1230 u96 96),(R Z2247 u43 43),Z3635⟩,⟨(R (R Z668 u93 93) u109 109),Z1424,Z2598,Z3832⟩⟩,⟨⟨⟨Z185,Z3969,Z185,Z185⟩,(R u82 Z909 82),Z1860,(R Z2991 u62 62)⟩,⟨⟨Z353,(R Z4093 u117 117),Z353,Z353⟩,(R u18 Z1089 18),Z2046,Z3460⟩,⟨(R u107 Z542 107),(R (R Z1286 u93 93) u121 121),Z2344,Z3689⟩,⟨(R Z747 u31 31),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2655,Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3993,(R u65 Z237 65),(R u65 Z237 65)⟩,Z948,(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z404,(R Z4127 u109 109),Z404,Z404⟩,Z1141,(R Z2086 u43 43),Z3536⟩,⟨Z575,(R u82 Z1325 82),(R u63 Z2402 63),Z3749⟩,⟨(R u32 Z780 32),(R u32 (R Z1629 u31 31) 32),Z2697,Z3906⟩⟩,⟨⟨⟨Z305,(R Z4012 u121 121),Z305,Z305⟩,(R u18 Z981 18),(R Z1983 u55 55),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z446 65),Z4145,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1191 32),(R u98 Z2163 98),Z3589⟩,⟨Z622,(R (R Z1390 u95 95) u123 123),Z2499,Z3795⟩,⟨(R u32 Z796 32),(R u98 Z1742 98),Z2795,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3933,(R u1 Z11 1),(R u1 Z11 1)⟩,Z808,(R Z1768 u43 43),Z2875⟩,⟨⟨Z314,Z4022,Z314,Z314⟩,(R u82 Z999 82),(R Z2006 u111 111),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,(R u32 Z1200 32),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3596⟩,⟨(R u29 Z630 29),(R u32 Z1399 32),Z2541,Z3806⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2922⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,Z1052,Z2029,Z3397⟩,⟨Z513,(R u29 Z1236 29),(R Z2297 u61 61),Z3644⟩,⟨Z695,Z1440,(R (R Z2620 u55 55) u59 59),Z3842⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3975,(R u1 Z205 1),(R u1 Z205 1)⟩,Z917,Z1875,Z3071⟩,⟨⟨Z385,Z4105,Z385,Z385⟩,(R u82 Z1113 82),Z2054,Z3467⟩,⟨(R u107 Z547 107),(R u18 Z1296 18),Z2370,Z3706⟩,⟨Z755,(R u32 (R u29 Z1503 29) 32),Z2673,Z3884⟩⟩,⟨⟨⟨Z276,Z4000,Z276,Z276⟩,Z961,(R u98 Z1937 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u1 Z417 1),Z4133,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1161,(R u34 Z2119 34),Z3543⟩,⟨Z594,Z1343,Z2456,Z3763⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3937 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z816,Z1779,(R Z2883 u55 55)⟩,⟨⟨Z318,Z4027,Z318,Z318⟩,(R u82 Z1009 82),Z2011,Z3320⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,Z1212,Z2235,Z3616⟩,⟨(R u29 Z634 29),(R u32 Z1406 32),(R u34 (R u18 Z2561 18) 34),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3958 u121 121),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R Z2937 u61 61)⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,Z1076,Z2039,Z3424⟩,⟨Z520,Z1245,Z2329,Z3670⟩,⟨Z720,(R u29 Z1452 29),(R Z2644 u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3979,(R u65 Z221 65),(R u65 Z221 65)⟩,Z934,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3091⟩,⟨⟨Z394,(R Z4109 u117 117),Z394,Z394⟩,(R u82 Z1120 82),Z2059,Z3493⟩,⟨(R u107 Z554 107),(R u18 Z1303 18),(R Z2377 u109 109),Z3733⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1547 u93 93) u96 96),Z2681,Z3896⟩⟩,⟨⟨⟨Z288,Z4005,Z288,Z288⟩,Z966,(R u98 Z1948 98),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),Z3572⟩,⟨(R Z614 u108 108),(R (R Z1364 u31 31) u59 59),Z2476,Z3774⟩,⟨(R u32 Z789 32),(R u34 Z1723 34),Z2753,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z826 u96 96),(R u107 Z1790 107),Z2901⟩,⟨⟨Z328,(R Z4031 u121 121),Z328,Z328⟩,Z1021,Z2017,Z3328⟩,⟨⟨Z497,(R Z4162 u121 121),Z497,Z497⟩,Z1224,Z2241,Z3620⟩,⟨Z645,(R u32 Z1413 32),(R u98 (R u82 Z2587 82) 98),Z3829⟩⟩,⟨⟨⟨Z139,Z3963,Z139,Z139⟩,(R u82 Z903 82),(R Z1850 u108 108),Z2969⟩,⟨⟨Z347,Z4087,Z347,Z347⟩,(R u18 Z1083 18),Z2043,Z3452⟩,⟨(R Z536 u43 43),(R u29 Z1254 29),Z2336,Z3684⟩,⟨Z724,(R (R u29 Z1468 29) u31 31),Z2652,Z3861⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3984,(R u65 Z231 65),(R u65 Z231 65)⟩,Z938,(R u34 Z1911 34),(R Z3096 u59 59)⟩,⟨⟨Z401,(R Z4124 u109 109),Z401,Z401⟩,Z1130,Z2070,Z3500⟩,⟨(R u107 Z558 107),(R u82 Z1319 82),(R u63 Z2392 63),Z3739⟩,⟨Z777,(R u32 Z1623 32),Z2692,Z3900⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4009,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z971 18),Z1962,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1184 32),(R u98 Z2152 98),Z3578⟩,⟨Z618,Z1375,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3789⟩,⟨(R u32 Z793 32),(R u98 Z1737 98),(R Z2779 u62 62),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,Z830,(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z332,(R Z4040 u109 109),Z332,Z332⟩,(R u29 Z1037 29),Z2025,Z3339⟩,⟨(R Z506 u66 66),(R Z1232 u96 96),Z2281,Z3637⟩,⟨(R (R Z669 u93 93) u109 109),Z1428,Z2604,Z3833⟩⟩,⟨⟨⟨Z186,(R Z3971 u109 109),Z186,Z186⟩,(R u82 Z910 82),Z1866,(R u126 Z3003 126)⟩,⟨⟨Z363,Z4095,Z363,Z363⟩,(R u18 Z1094 18),Z2047,Z3462⟩,⟨Z543,(R (R Z1287 u93 93) u121 121),(R Z2354 u62 62),Z3690⟩,⟨(R Z748 u31 31),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2656,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3994,(R u65 Z238 65),(R u65 Z238 65)⟩,Z950,(R u34 Z1922 34),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z405,(R (R Z4128 u109 109) u117 117),Z405,Z405⟩,(R (R Z1151 u31 31) u55 55),(R Z2088 u43 43),Z3538⟩,⟨Z581,(R u82 Z1328 82),Z2435,Z3756⟩,⟨Z781,(R u32 (R Z1630 u31 31) 32),Z2699,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z307,Z4013,Z307,Z307⟩,(R u18 Z983 18),(R Z1984 u55 55),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,(R Z2166 u108 108),Z3591⟩,⟨(R u29 Z624 29),(R (R Z1392 u95 95) u123 123),Z2511,Z3799⟩,⟨(R u32 Z797 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2802 u117 117),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z810,(R Z1770 u43 43),Z2878⟩,⟨⟨Z315,(R Z4024 u109 109),Z315,Z315⟩,(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3317⟩,⟨⟨Z459,(R Z4153 u117 117),Z459,Z459⟩,(R u32 Z1202 32),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3613⟩,⟨Z631,(R u32 Z1400 32),(R u34 (R u18 Z2551 18) 34),Z3808⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z340,(R Z4045 u117 117),Z340,Z340⟩,(R (R Z1071 u93 93) u117 117),Z2030,Z3399⟩,⟨Z515,Z1239,(R Z2299 u61 61),Z3651⟩,⟨Z716,(R Z1441 u96 96),Z2630,Z3845⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3976 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z922,Z1877,Z3085⟩,⟨⟨Z386,Z4106,Z386,Z386⟩,(R u82 Z1114 82),Z2055,Z3488⟩,⟨(R u107 Z548 107),(R u18 Z1297 18),(R u126 Z2371 126),Z3725⟩,⟨Z761,(R u32 Z1512 32),Z2678,Z3885⟩⟩,⟨⟨⟨Z281,Z4002,Z281,Z281⟩,Z962,(R u98 Z1942 98),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1167,(R u34 Z2125 34),Z3546⟩,⟨Z597,Z1344,Z2458,Z3764⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,Z818,(R u107 Z1780 107),(R Z2884 u55 55)⟩,⟨⟨Z319,Z4028,Z319,Z319⟩,(R u82 Z1010 82),Z2013,Z3321⟩,⟨⟨(R Z483 u2 2),(R Z4158 u117 117),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1214,Z2236,Z3617⟩,⟨(R u29 Z637 29),(R u32 Z1407 32),(R u98 (R u82 Z2577 82) 98),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z344,Z4079,Z344,Z344⟩,(R u18 Z1077 18),Z2040,Z3432⟩,⟨Z524,(R u29 Z1247 29),Z2330,Z3680⟩,⟨Z721,(R u29 Z1453 29),(R (R Z2645 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3981,(R u65 Z225 65),(R u65 Z225 65)⟩,Z935,Z1905,(R Z3092 u59 59)⟩,⟨⟨Z397,Z4110,Z397,Z397⟩,(R u82 Z1121 82),Z2060,Z3495⟩,⟨Z555,(R u18 Z1306 18),Z2384,Z3735⟩,⟨(R (R Z774 u95 95) u111 111),(R u32 Z1617 32),Z2682,Z3897⟩⟩,⟨⟨⟨Z289,Z4006,Z289,Z289⟩,Z967,Z1955,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨(R u1 Z426 1),(R Z4138 u121 121),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3574⟩,⟨(R Z615 u108 108),(R (R Z1366 u31 31) u59 59),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3784⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2756,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3943,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z827 u96 96),(R u107 Z1792 107),Z2904⟩,⟨⟨Z329,Z4032,Z329,Z329⟩,Z1023,Z2019,Z3333⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,Z1227,Z2242,Z3632⟩,⟨Z646,Z1418,Z2594,Z3830⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,(R u82 Z906 82),Z1852,Z2981⟩,⟨⟨Z348,Z4088,Z348,Z348⟩,(R u18 Z1087 18),Z2044,Z3456⟩,⟨Z539,Z1259,Z2338,Z3686⟩,⟨Z726,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2653,Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3989,(R u65 Z232 65),(R u65 Z232 65)⟩,Z940,(R u34 Z1916 34),Z3112⟩,⟨⟨Z402,(R Z4125 u109 109),Z402,Z402⟩,Z1132,Z2074,Z3521⟩,⟨Z559,(R u82 Z1322 82),(R u63 Z2396 63),Z3741⟩,⟨Z778,(R u32 (R Z1627 u31 31) 32),Z2693,Z3901⟩⟩,⟨⟨⟨Z300,Z4010,Z300,Z300⟩,(R u18 Z972 18),(R Z1979 u55 55),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z441 65),(R Z4143 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1187 32),(R u98 Z2160 98),Z3579⟩,⟨Z620,(R Z1388 u95 95),(R (R Z2487 u108 108) u128 128),Z3792⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),(R u126 Z2793 126),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3951 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R u29 Z1038 29),Z2026,Z3341⟩,⟨(R Z509 u66 66),(R Z1233 u96 96),Z2283,Z3639⟩,⟨(R (R Z670 u93 93) u109 109),Z1429,(R (R Z2615 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3972,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z912 82),Z1867,(R u126 Z3004 126)⟩,⟨⟨Z369,(R Z4097 u121 121),Z369,Z369⟩,(R u82 Z1103 82),Z2051,Z3463⟩,⟨Z544,Z1288,(R u126 Z2367 126),Z3691⟩,⟨(R Z749 u31 31),Z1500,Z2664,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3997 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z951,(R u34 Z1923 34),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z406,(R Z4129 u109 109),Z406,Z406⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2094 107),Z3539⟩,⟨Z585,(R u82 Z1329 82),Z2446,Z3758⟩,⟨Z782,(R u32 (R Z1631 u31 31) 32),Z2707,Z3909⟩⟩,⟨⟨⟨Z308,Z4014,Z308,Z308⟩,(R u18 Z985 18),Z1991,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4147 u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1196 32),(R u107 Z2211 107),Z3593⟩,⟨Z625,(R (R Z1393 u95 95) u123 123),Z2512,Z3800⟩,⟨Z804,Z1746,Z2859,(R Z3930 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
