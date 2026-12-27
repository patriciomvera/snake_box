import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 155655) (lf 96768768688270) (lf 48384350765126) (lf 3252619)) (node (lf 1771031555610981269512) (lf 136901614297241) (lf 123160135106764) (lf 16241279006)) (node (lf 2080612379) (lf 1679561) (lf 130307900137643) (lf 13825065027)) (node (lf 319523) (lf 1695823) (lf 8389615723) (lf 319523))) (node (node (lf 11208351879) (lf 12953460881) (lf 66526963769431) (lf 9664503824)) (node (lf 10134659219) (lf 103366643826842) (lf 15101206689) (lf 105564793733166)) (node (lf 121506572230805) (lf 127008023044231) (lf 15906709713) (lf 123159127523406)) (node (lf 127005875364007) (lf 936862535504150670) (lf 999534) (lf 127005875364007))) (node (node (lf 11476770955) (lf 3825639475) (lf 119311441666201) (lf 123155503644696)) (node (lf 30238650343447) (lf 68723570810909) (lf 61029808365639) (lf 113261912113206)) (node (lf 18144022470673) (lf 15638077641) (lf 134706483716307) (lf 128657893703776)) (node (lf 58827831894059) (lf 14027432081) (lf 3326245) (lf 58827831894059))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 67075712827418) (lf 126454307012636)) (node (lf 963870386017198214) (lf 106115489988768) (lf 16712016103) (lf 126456320278586)) (node (lf 53328528744465) (lf 6241787981) (lf 16443654356) (lf 136355683172466)) (node (lf 7315234829) (lf 1744981) (lf 3244369) (lf 7315234829)))) (node (node (node (lf 1597575) (lf 35737416622125) (lf 14564384979) (lf 85771570872336)) (node (lf 114909770817679) (lf 16711622809) (lf 1843407) (lf 12214255651)) (node (lf 3959676955) (lf 1630279) (lf 129207784521898) (lf 15033172035)) (node (lf 827437) (lf 495439944778072078) (lf 8255332411) (lf 827437))) (node (node (lf 13356032135) (lf 63225878437907) (lf 66526426882073) (lf 136349106503696)) (node (lf 12013723795) (lf 35738222026805) (lf 106994141370980030466244642) (lf 117659421818926)) (node (lf 121508719763613) (lf 8486466154191170060422) (lf 15839592656) (lf 133054732320846)) (node (lf 1515687) (lf 53331750412305) (lf 3285391) (lf 1515687))) (node (node (lf 13624270987) (lf 7852204085) (lf 136903762026649) (lf 136349643374616)) (node (lf 47830836371475) (lf 12886450362) (lf 495452590436827174) (lf 126456051843126)) (node (lf 35736342749209) (lf 5302231115) (lf 134156727894194) (lf 15435874405)) (node (lf 129205167022219) (lf 15101206673) (lf 3211577) (lf 129205167022219))) (node (node (lf 113809185431691) (lf 35737953558553) (lf 8389402717) (lf 10469998620)) (node (lf 3246879176145877778452) (lf 614467) (lf 16712016103) (lf 12483264570)) (node (lf 106113677893785) (lf 7315496973) (lf 66528238960728) (lf 106113677893785)) (node (lf 61026049810471) (lf 7852433429) (lf 3162467) (lf 61026049810471)))) (node (node (node (lf 106662426919046) (lf 11879702673) (lf 14430134423) (lf 100065222246416)) (node (lf 7674566190327676371080) (lf 549472143847866394) (lf 53332488683600) (lf 15033172003)) (node (lf 102265051635858) (lf 56630687883271) (lf 15906717900) (lf 15704342595)) (node (lf 56628540203047) (lf 14027448523) (lf 68727732084797) (lf 56628540203047))) (node (node (lf 9731907719) (lf 102816619585683) (lf 53332287234073) (lf 95667712540696)) (node (lf 14161436819) (lf 68723570860085) (lf 133056612294850) (lf 128654538260526)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 15570960560) (lf 14362124374)) (node (lf 1450121) (lf 14027448525) (lf 3178773) (lf 1450121))) (node (node (lf 7453250302387237781643) (lf 30790016974886) (lf 136903761928345) (lf 100066027552796)) (node (lf 100615582834835) (lf 35738222010417) (lf 127008828350631) (lf 12214829110)) (node (lf 53330676293663) (lf 7181262859) (lf 68727597867123) (lf 1015909)) (node (lf 1053944579064422538) (lf 7718215763) (lf 3195205) (lf 1053944579064422538))) (node (node (lf 113811198697611) (lf 66524816023605) (lf 8389369885) (lf 12885426206)) (node (lf 119307280490633) (lf 1663171) (lf 16712016073) (lf 117660629778496)) (node (lf 123708011454621) (lf 13758980237) (lf 136905641238745) (lf 123708011454621)) (node (lf 495422350444281870) (lf 14832836821) (lf 3211625) (lf 495422350444281870)))) (node (node (node (lf 4765048839) (lf 11879702673) (lf 53332287348821) (lf 13087408144)) (node (lf 1204243) (lf 103916399648923) (lf 15101305049) (lf 16643981347)) (node (lf 3394471143134332141588) (lf 118210990497927) (lf 7449927759) (lf 16644595832)) (node (lf 12282290311) (lf 14027448463) (lf 563017031415988284) (lf 12282290311))) (node (node (lf 13490069641) (lf 102266796662930) (lf 136903762043093) (lf 10201096216)) (node (lf 117108525703317) (lf 68723839311925) (lf 958565) (lf 102266795671606)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 549502933931933778) (lf 136353804124246)) (node (lf 1908873) (lf 15101206735) (lf 3195173) (lf 1908873))) (node (node (lf 1171471) (lf 101717107957911) (lf 8255070283) (lf 13087506460)) (node (lf 118209782145159) (lf 35737886392352) (lf 127558852591782) (lf 113262180548666)) (node (lf 35736342732817) (lf 927853687049044106) (lf 112434676543674628493180980) (lf 15436054630)) (node (lf 3288702989) (lf 133605092925651) (lf 3342661) (lf 3288702989))) (node (node (lf 927837190414786698) (lf 106115288719513) (lf 53332555702301) (lf 14362001438)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 4501501009324950503466) (lf 128655746220096)) (node (lf 123708011454609) (lf 15906611405) (lf 136905574121656) (lf 123708011454609)) (node (lf 97318524510351) (lf 14832803989) (lf 3285391) (lf 97318524510351))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 48384350765078) (lf 3187075)) (node (lf 2951695242168969052172) (lf 12953526425) (lf 123160135106716) (lf 16643981342)) (node (lf 3959660571) (lf 1745097) (lf 129758144512202) (lf 13826023502)) (node (lf 352291) (lf 61028331806795) (lf 1024123) (lf 352291))) (node (node (lf 13355835527) (lf 1466419) (lf 53332287348761) (lf 126453501706256)) (node (lf 10403094675) (lf 103366643761306) (lf 1013430876934635680) (lf 11677491246)) (node (lf 103914386186381) (lf 8486466157489772093634) (lf 15906709681) (lf 13825253454)) (node (lf 127005338427527) (lf 1712209) (lf 3162371) (lf 127005338427527))) (node (node (lf 13624254603) (lf 4094074931) (lf 136903762043033) (lf 126454038577176)) (node (lf 47830836387863) (lf 68723570745373) (lf 61029808136231) (lf 117659958689846)) (node (lf 35736342749213) (lf 15638143177) (lf 134706483716275) (lf 133055940280416)) (node (lf 102816082649227) (lf 15101206729) (lf 3162419) (lf 102816082649227))) (node (node (lf 43432789794823) (lf 1515577) (lf 1810525) (lf 128653330300956)) (node (lf 963870385950048390) (lf 106115221553312) (lf 15638257865) (lf 128655343566906)) (node (lf 53330676293657) (lf 7315529805) (lf 16645005524) (lf 16241361010)) (node (lf 1433647) (lf 5973385299) (lf 3162451) (lf 1433647)))) (node (node (node (lf 1204363) (lf 35737416622097) (lf 119311441748167) (lf 9663922192)) (node (lf 114909770817673) (lf 1531963) (lf 1761487) (lf 12885426211)) (node (lf 102814874558611) (lf 47834058006599) (lf 1941613) (lf 15033983072)) (node (lf 1315106070263595042) (lf 495439944778039310) (lf 1007723) (lf 1315106070263595042))) (node (node (lf 7305658333200028598407) (lf 92484965266054652776169490) (lf 66526963769429) (lf 9664692240)) (node (lf 14161207443) (lf 35738222026797) (lf 133606435250403) (lf 123156980039726)) (node (lf 121506572181645) (lf 8486466157489704943750) (lf 15839592624) (lf 136353267253326)) (node (lf 1368201) (lf 53331750395921) (lf 3293443) (lf 1368201))) (node (node (lf 11476885643) (lf 7852236853) (lf 136904298930377) (lf 10201563160)) (node (lf 30238650327047) (lf 12685099164) (lf 128108608643271) (lf 128655075131446)) (node (lf 53328528793625) (lf 5167996939) (lf 134156727763122) (lf 15704342629)) (node (lf 102266259726474) (lf 8265082710607389065360) (lf 3277117) (lf 102266259726474))) (node (node (lf 96216999387271) (lf 66524816023607) (lf 6510321693) (lf 11677319198)) (node (lf 3246879176145877778440) (lf 680003) (lf 16712016073) (lf 12885450816)) (node (lf 123705863938201) (lf 14027432139) (lf 66528238960696) (lf 123705863938201)) (node (lf 61026049810447) (lf 14564368595) (lf 3260771) (lf 61026049810447)))) (node (node (node (lf 1105927) (lf 1450159) (lf 14430036119) (lf 102264245534736)) (node (lf 7674638256168252850316) (lf 549472143847800858) (lf 53332488683552) (lf 15435874339)) (node (lf 102265051635850) (lf 98531217785703672605851654) (lf 7449960551) (lf 15705071722)) (node (lf 12282355879) (lf 114912858300559) (lf 68727329235005) (lf 12282355879))) (node (node (lf 13490004103) (lf 133603213631667) (lf 66526963769369) (lf 100065759117336)) (node (lf 7748434236364146507923) (lf 68723570860077) (lf 827491) (lf 133052584837166)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 1990771) (lf 126458199326806)) (node (lf 1908913) (lf 114912858316945) (lf 3277077) (lf 1908913))) (node (node (lf 86321394720907) (lf 30790016974870) (lf 8265118743802991411352) (lf 102265050841116)) (node (lf 100615582834823) (lf 35738154893360) (lf 127558852821190) (lf 105565599039546)) (node (lf 18143888220177) (lf 99740291179273090748661770) (lf 68727329415221) (lf 128658296356966)) (node (lf 3288703019) (lf 7718232147) (lf 3227973) (lf 3288703019))) (node (node (lf 113811198697607) (lf 66524816023577) (lf 68725987057749) (lf 548894)) (node (lf 6789122479188201341064) (lf 1728707) (lf 1925227) (lf 123158187999296)) (node (lf 106113677861009) (lf 14832771277) (lf 136905641238713) (lf 106113677861009)) (node (lf 495422350444249102) (lf 16443449557) (lf 3309929) (lf 495422350444249102)))) (node (node (node (lf 9597689991) (lf 12953460881) (lf 66526426882133) (lf 113259361976336)) (node (lf 3422724115) (lf 103916399583387) (lf 15101305041) (lf 1015843)) (node (lf 3394471143134332141580) (lf 127007083520135) (lf 7449927727) (lf 1015875)) (node (lf 15503646887) (lf 13893198023) (lf 563017030879117372) (lf 15503646887))) (node (node (lf 1138699) (lf 133053390700723) (lf 119311441764505) (lf 13087473688)) (node (lf 116558434312338) (lf 35738221912093) (lf 1892455) (lf 105565330604086)) (node (lf 17044242358287) (lf 14564270279) (lf 549502933931933746) (lf 14362312790)) (node (lf 1400875) (lf 14027448465) (lf 3227941) (lf 1400875))) (node (node (lf 25840603766799) (lf 101167352135846) (lf 67076383981642) (lf 113260167282716)) (node (lf 819738705199775878) (lf 869298094524989600) (lf 127008761233574) (lf 117660227125306)) (node (lf 53328528777233) (lf 1679437) (lf 112434676557187076642734132) (lf 133056611369066)) (node (lf 7315267629) (lf 133605092909203) (lf 3162439) (lf 7315267629))) (node (node (lf 927837190414786694) (lf 136902151184567) (lf 68725987057693) (lf 15033171998)) (node (lf 7969822190145161560200) (lf 1646787) (lf 4501501008774590709802) (lf 133053792796736)) (node (lf 1008894837687255184) (lf 14832738445) (lf 136905573990584) (lf 1008894837687255184)) (node (lf 97318524477583) (lf 16443416725) (lf 3309935) (lf 97318524477583))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 48384350666774) (lf 3219847)) (node (lf 2951695242168969052168) (lf 16711688377) (lf 123160135041180) (lf 1015838)) (node (lf 2080595987) (lf 1745101) (lf 129758144512170) (lf 14362001475)) (node (lf 417827) (lf 61028197556295) (lf 8389615675) (lf 417827))) (node (node (lf 11208417415) (lf 32439284424723) (lf 66526426882121) (lf 128652524994576)) (node (lf 12013707411) (lf 102816283967642) (lf 1859683) (lf 13087653934)) (node (lf 121506572230797) (lf 7896134315035445444742) (lf 15906513073) (lf 126457662455886)) (node (lf 127005875298439) (lf 53331750412365) (lf 3187075) (lf 127005875298439))) (node (node (lf 10403045515) (lf 7852171315) (lf 136904298930389) (lf 128653061865496)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 495453140528414790) (lf 123157516910646)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 133605898215603) (lf 136354475212896)) (node (lf 129205167055019) (lf 123709085524113) (lf 3277107) (lf 129205167055019))) (node (node (lf 43433863667727) (lf 35737953558581) (lf 6510321749) (lf 133051376877596)) (node (lf 1253401) (lf 1597507) (lf 1908967) (lf 133053390143546)) (node (lf 53330676293649) (lf 7315628109) (lf 2039929) (lf 16644014200)) (node (lf 61026184060971) (lf 7852433491) (lf 3277145) (lf 61026184060971)))) (node (node (node (lf 1597579) (lf 35737416605713) (lf 14564384967) (lf 9663963152)) (node (lf 114910844559497) (lf 33539064487979) (lf 15034138830) (lf 13825064995)) (node (lf 102814874558603) (lf 56630687899719) (lf 13429720636300764741676) (lf 15435874371)) (node (lf 1368103) (lf 495439394686681102) (lf 8255266875) (lf 1368103))) (node (node (lf 1188989885655097350) (lf 92487031301390908245950482) (lf 53332287332377) (lf 85772107743256)) (node (lf 12013756563) (lf 35738222026781) (lf 128658297348290) (lf 11677769774)) (node (lf 121508719730829) (lf 1646665) (lf 129757943038128) (lf 13825441870)) (node (lf 1908903) (lf 53331750363153) (lf 3350935) (lf 1908903))) (node (node (lf 13624369291) (lf 1499191) (lf 123709622395033) (lf 10469228572)) (node (lf 47830836371463) (lf 12886450332) (lf 128108608643239) (lf 133053121708086)) (node (lf 35736342749201) (lf 7181295691) (lf 133605831098546) (lf 16241279077)) (node (lf 128654538793098) (lf 1728595) (lf 3309885) (lf 128654538793098))) (node (node (lf 113809185431687) (lf 66524279136281) (lf 8389369941) (lf 12214255646)) (node (lf 119307817394327) (lf 811075) (lf 2040041) (lf 13087801408)) (node (lf 106113677893777) (lf 14832738507) (lf 66528238829624) (lf 106113677893777)) (node (lf 61026049777679) (lf 14832804051) (lf 3309923) (lf 61026049777679)))) (node (node (node (lf 2617319431) (lf 106114751783057) (lf 972895731106496662) (lf 105562780467216)) (node (lf 7674638256168252850312) (lf 549471593488007194) (lf 53332488618016) (lf 15704342563)) (node (lf 102264984453258) (lf 127007486189767) (lf 7449960527) (lf 16241279043)) (node (lf 11745419399) (lf 14027448519) (lf 563017031416119388) (lf 11745419399))) (node (node (lf 10268844169) (lf 133602945163411) (lf 103972048137830297449857048) (lf 102264782405656)) (node (lf 10182981059645553156114) (lf 68723570860061) (lf 860261) (lf 136351119769646)) (node (lf 8117414157133615939724) (lf 5973286921) (lf 67627817787443) (lf 128657222615126)) (node (lf 1515657) (lf 14027448521) (lf 3293461) (lf 1515657))) (node (node (lf 112710479126669) (lf 30790016876566) (lf 8255152211) (lf 105563585773596)) (node (lf 118209782161559) (lf 35738154893344) (lf 127558852821158) (lf 12482797626)) (node (lf 35736342732825) (lf 129206509478091) (lf 68727597867061) (lf 133056342933606)) (node (lf 4094009387) (lf 5839151123) (lf 3260741) (lf 4094009387))) (node (node (lf 783705509597364358) (lf 11511308765289750364184) (lf 53332555767837) (lf 1597470)) (node (lf 7969714099905612644488) (lf 1859779) (lf 61030211084387) (lf 12885729344)) (node (lf 123705863905425) (lf 15906513101) (lf 136905641107641) (lf 123705863905425)) (node (lf 495421800352890894) (lf 14564368533) (lf 3244397) (lf 495421800352890894)))) (node (node (node (lf 13355786375) (lf 1581233) (lf 48934106603545) (lf 117657408552976)) (node (lf 3422740499) (lf 102816351084699) (lf 15101272273) (lf 100067235512366)) (node (lf 103914654638235) (lf 127008023109831) (lf 7449731119) (lf 1597564)) (node (lf 15503515783) (lf 13893197967) (lf 563013732344234044) (lf 15503515783))) (node (node (lf 5033385995) (lf 133053122240658) (lf 123709622509769) (lf 113259898847256)) (node (lf 116558702747794) (lf 68723839311917) (lf 61029942616135) (lf 12214362166)) (node (lf 1318945) (lf 15638012103) (lf 549502933931802674) (lf 15033213024)) (node (lf 32438747504683) (lf 15101206733) (lf 3260709) (lf 32438747504683))) (node (node (lf 43432789811215) (lf 101167352135830) (lf 67076383981594) (lf 117658213859356)) (node (lf 963853893275631750) (lf 106115490054320) (lf 1908841) (lf 123157785346106)) (node (lf 53330676293661) (lf 5436448843) (lf 136905641320661) (lf 136355146301546)) (node (lf 4094009357) (lf 963886882651390098) (lf 3211591) (lf 4094009357))) (node (node (lf 927837190347636870) (lf 12416639129) (lf 123709890928797) (lf 15435874334)) (node (lf 1269787) (lf 1679555) (lf 130307900334283) (lf 136352327729216)) (node (lf 1008911880453062800) (lf 15906480269) (lf 136904768684216) (lf 1008911880453062800)) (node (lf 96218744414351) (lf 9003002018649834406036) (lf 3309941) (lf 96218744414351))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 47834259308566) (lf 83572547584016)) (node (lf 114908697059469) (lf 136902151184537) (lf 1843415) (lf 11677319203)) (node (lf 2080595979) (lf 116561924391106) (lf 129758144315562) (lf 14362894422)) (node (lf 811043) (lf 495439944778072134) (lf 1007731) (lf 811043))) (node (node (lf 13355901063) (lf 63225878470707) (lf 48934106505241) (lf 133050571571216)) (node (lf 10403111059) (lf 1548349) (lf 106993846205060452603936802) (lf 113261375242286)) (node (lf 121506840682645) (lf 8486430125394151096454) (lf 15638077617) (lf 128656685744206)) (node (lf 1450151) (lf 53331750412361) (lf 3260675) (lf 1450151))) (node (node (lf 11476787339) (lf 4094107701) (lf 123709622493337) (lf 133051108442136)) (node (lf 30238650327059) (lf 106115557187741) (lf 495453140528414758) (lf 12214640694)) (node (lf 18144022437905) (lf 1663051) (lf 134156727894226) (lf 15033401440)) (node (lf 129204361715851) (lf 14027399313) (lf 3309875) (lf 129204361715851))) (node (node (lf 96216999387275) (lf 66524279136309) (lf 6510321741) (lf 136349911810076)) (node (lf 31338296188951) (lf 581699) (lf 136904835915977) (lf 136351925076026)) (node (lf 88521223381137) (lf 6241755149) (lf 66528305946681) (lf 88521223381137)) (node (lf 61026184060967) (lf 7852466261) (lf 3318163) (lf 61026184060967)))) (node (node (node (lf 1597587) (lf 12953460911) (lf 14430134471) (lf 95667175669776)) (node (lf 6493974569610265067656) (lf 549472143847866410) (lf 1843297) (lf 14362001443)) (node (lf 85772310036618) (lf 56630687948871) (lf 15906726093) (lf 15436636262)) (node (lf 30239724199943) (lf 114912858300615) (lf 1007675) (lf 30239724199943))) (node (node (lf 84122371432583) (lf 92487031319405306755432466) (lf 66526963769417) (lf 10200793112)) (node (lf 14161240211) (lf 68723839311931) (lf 133056343859394) (lf 126455514972206)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 15839396016) (lf 123159664394326)) (node (lf 1515697) (lf 12396576851988690042896) (lf 3178761) (lf 1515697))) (node (node (lf 13624500363) (lf 31339772796951) (lf 136904298930329) (lf 95667980976156)) (node (lf 47832447049751) (lf 1581121) (lf 128108608413863) (lf 136351656640566)) (node (lf 53328528793617) (lf 5302214667) (lf 2007157) (lf 16643981413)) (node (lf 128655344099466) (lf 5839167571) (lf 3178821) (lf 128655344099466))) (node (node (lf 113811198713999) (lf 35737953542169) (lf 8389369933) (lf 12482723870)) (node (lf 119307817394325) (lf 1630403) (lf 1908937) (lf 113262583201856)) (node (lf 123705863938193) (lf 15906480331) (lf 66527433523256) (lf 123705863938193)) (node (lf 216198623455920142) (lf 16443416787) (lf 3342691) (lf 216198623455920142)))) (node (node (node (lf 4764917767) (lf 12953460911) (lf 1777753) (lf 9664225296)) (node (lf 7674638256168252833928) (lf 103916399648939) (lf 53332220182560) (lf 16241279011)) (node (lf 1286173) (lf 127008023060679) (lf 7449960495) (lf 16643981379)) (node (lf 15503581351) (lf 114912858267791) (lf 563017031416119356) (lf 15503581351))) (node (node (lf 110511187435657) (lf 133603213598867) (lf 123709622509781) (lf 105563317338136)) (node (lf 86321931657363) (lf 35738221977629) (lf 893029) (lf 11677958190)) (node (lf 8117414155484147122316) (lf 7047028745) (lf 64329148424243) (lf 133055269191766)) (node (lf 1908921) (lf 114912858284177) (lf 3178789) (lf 1908921))) (node (node (lf 112159850864778) (lf 30239925518358) (lf 8255152203) (lf 10469531676)) (node (lf 118209782145171) (lf 35738154827808) (lf 1044962122311188646) (lf 13087752250)) (node (lf 53328528777241) (lf 129206509461643) (lf 112434528969722038816768052) (lf 136354877866086)) (node (lf 4094042157) (lf 102158438002440724053245970) (lf 3293509) (lf 4094042157))) (node (node (lf 927820697673220230) (lf 12953526455) (lf 68725987057741) (lf 13825064990)) (node (lf 7969822186296669536392) (lf 630857) (lf 61030211084363) (lf 126456722931776)) (node (lf 123708011454617) (lf 14027432077) (lf 136905574121688) (lf 123708011454617)) (node (lf 97318524510375) (lf 16443482325) (lf 3309933) (lf 97318524510375)))) (node (node (node (lf 10134610055) (lf 1450129) (lf 53332287348809) (lf 123154966773776)) (node (lf 5570453523) (lf 103366643826858) (lf 15101272225) (lf 102266258800686)) (node (lf 121506840682651) (lf 127007486173319) (lf 13503516619794991923246) (lf 117661569302606)) (node (lf 100617059360903) (lf 13893165199) (lf 1007727) (lf 100617059360903))) (node (node (lf 10403029131) (lf 133053390676114) (lf 136903762043081) (lf 117657945423896)) (node (lf 1237015) (lf 68723839311901) (lf 57731273252903) (lf 13087719478)) (node (lf 18144022470681) (lf 14564335817) (lf 549502383035138098) (lf 126458870415456)) (node (lf 32438747488267) (lf 123709085556881) (lf 3309861) (lf 32438747488267))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 67076383916058) (lf 123155772080156)) (node (lf 963870386017198226) (lf 106115490054304) (lf 1621353597059760200) (lf 12483076154)) (node (lf 35736342700049) (lf 6241755211) (lf 16645005554) (lf 15704490090)) (node (lf 7315365933) (lf 1089988771729391762) (lf 3162443) (lf 7315365933))) (node (node (lf 1187857) (lf 16711622839) (lf 123709890863261) (lf 15704342558)) (node (lf 32437673631771) (lf 1745091) (lf 130307900334251) (lf 12885917760)) (node (lf 1008911880453030032) (lf 8707854109071898132620) (lf 8389615731) (lf 1008911880453030032)) (node (lf 96768768688294) (lf 1761367) (lf 3342709) (lf 96768768688294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c23b3c33f060d 0x82c16c476980b6 0x1db60c884c88ed7 0x1d5c39f84330c85) (w 0x1dc607e82a08edf 0xc1a3b9c4ab09a5 0x54424b44418882 0x1dde2c785a08eeb)) (q (w 0x9843bcc1a904b9 0x1df613582508ef7 0x1dfe17882f50a05 0x125a3c0c36b0ecd) (w 0xedc183478382ca 0x71410243b38766 0x34c0cf825e876f 0x1e1e1d184968f0b))) (q (q (w 0x19ba3c4c233053d 0x9723c5c66b038a 0x13742b4478d81a2 0x1e460e081f08f1f) (w 0x1e4e0a8814d0c3d 0x170a3cac2370021 0xec418345c38c06 0x1dc23cbc339064e)) (q (w 0xabc16a4771854e 0x14aa3cdc1510f33 0x68426a479d89c2 0x1aec37b84e10f3f) (w 0x110c2be47a18d42 0x1e9610b82e28f47 0xb8a3d3c7070021 0x43400847a9843a)))) (q (q (q (w 0x160c37447ab8216 0x1ebe38e80108f5b 0x423d8c6ed0021 0x1b5c00847b38e16) (w 0xbe42d685d88f6b 0x10ec22047b78b82 0x44c00581108883 0x44e11182908223)) (q (w 0x1ce23dcc6bf0021 0x1eee37886c304d6 0x1b3a3dec1a104c1 0x1efe36286c30842) (w 0x1b14379826b0e89 0x172430285b88f83 0x15fc2cc45b98316 0x8bc2d485c48f87))) (q (q (w 0x83c35b45a98b7a 0x1f1e2e782f88f8b 0x17023e4c51b09bd 0x8122d6c18b0b5a) (w 0x6b42be45c1808a 0xa84025829e8f97 0x1aac0e187b28f9b 0x1f460e281fe8f9f)) (q (w 0xb723e9c1c50a0d 0x12ac28247d5842e 0x1f66255854c8faf 0x11723edc4e10eb1) (w 0x138439947dd87a6 0x1f8627284d88fbf 0x138435747e3832e 0x1f9e0d9857c8fcb))))) (q (q (q (q (w 0x19da3f4c1a109b1 0x19fa3f5c67d0a32 0x19a23f6c6770a2a 0x16823f7c2af055a) (w 0xafc3af47f18afe 0x147437747f38cc6 0xbd426d47f58d42 0x16e413a47f785de)) (q (w 0x70c2e082a28b73 0x1fe620286f08b83 0x1fee38f85190e65 0x197a3fec7030021) (w 0x70c10047ff8202 0x1e5c298480180e2 0x200e0d685308f2f 0x20160c9820f0405))) (q (q (w 0x201e068823104b9 0x202619f83430a61 0x202e35484210d69 0x203635585170e81) (w 0x203e32f84710e8d 0xb52408c5510ad9 0x7041494813857e 0x10a42b64815856a)) (q (w 0x20661138290902f 0x14c429583750a21 0x15b240ec1b71037 0x89c29d481f8866) (w 0x208e15a859a9043 0xa92412c1bb03e9 0x180c2d14827839a 0x62c00185b71053)))) (q (q (q (w 0x20b626e856a9057 0xa82417c5510d05 0x30412a4831854e 0x20d60c684c89067) (w 0xa417c82f0d09 0x95a2d1c5a50b46 0x9b440f45a58446 0x20de2a78596903f)) (q (w 0xa4a41cc227051d 0x20f6100883b8376 0x94a41fc20705ad 0xa9c16a48418446) (w 0x952422c2a11087 0x81c16c4847831a 0x9a413586489093 0x87416582dc9097))) (q (q (w 0x213e136856c909b 0x7d2428c3b5060d 0x142c2cd48538322 0x12c026850890ab) (w 0x216642a850690af 0x216e02380490a11 0x94242ec26b05b1 0x9ac338485f844e)) (q (w 0x218e113853e90c3 0x94a432c19103e5 0x21a613688678182 0x802435c22704a5) (w 0x9dc16e486d834e 0x21c6111825090df 0x178a439c2a705ad 0x177a2f1c5cf0c06)))))) (q (q (q (q (q (w 0x154439645df8c06 0x21de26e856e90eb 0x95a43cc26d0df9 0x6cc297487b817e) (w 0x10f4183487d8a52 0x112c183443d886e 0x220619d830690ff 0x1652441c22304c1)) (q (w 0x15842bb48858a16 0x2226113853c910f 0x1f9a445c26304a5 0x18ec00847e7835e) (w 0xc41485ce911b 0x6bc16f45cf85f2 0xf0c183482985c2 0x22461198260911f))) (q (q (w 0x62a449c2330549 0x153c2cc47b78f6e 0xe601c8306912b 0x121244bc33b0649) (w 0x151a241c483060a 0x6dc2bd448587ee 0x16c30848998aee 0x16a40c5489b8d3a)) (q (w 0xda40f087b68b53 0x16642cd827107d2 0x46616a81190236 0xa420f0c2330a99) (w 0xd3c2e7489d855e 0x40408c43498692 0x136208cc143057e 0x151a1a7c3410672)))) (q (q (q (w 0x3fc149489f8956 0x228e1bc85109143 0x14c2452c21d0a55 0x5a416f48a789c2) (w 0x22ae084845e9153 0x173e1ea83cf0b9d 0x22b62268447060d 0x15bc10384dd0a61)) (q (w 0x22c613988af85b2 0x223a43fc44510fd 0x40422f488f877a 0x22d62c5834d1167) (w 0x125a45bc8a30a51 0x108c20248b98752 0x50431648bb8186 0x11a422f48bd8c0e))) (q (q (w 0x21b410248bf8b06 0x2306210840090db 0x1522461c51d0b41 0x69c29848c58466) (w 0xcf419c84d5118f 0x136a464c4ab064a 0x233626988cb835a 0x160c2ca48cf8956)) (q (w 0x1adc469c46911a3 0x121c2a386ab0a9e 0x142c46788c9081e 0x1a94284850506ae) (w 0x72411c48c98956 0x2c25588c90a9a 0x235e11082e291ab 0x14c246cc0c50809))))) (q (q (q (q (w 0x160c35b48db8746 0x146446fc5a111bb 0x1abc471c6a711c3 0x1012473c8d511cb) (w 0x101435448e9819e 0x1e1c1d048eb8916 0x1aac0a5878780d2 0x1ada476c66b0912)) (q (w 0x23c624988ef88d2 0x112431888f38296 0x1aac2ae8899082e 0xe8247ac66b0912) (w 0x100a47bc0690776 0x33c47cc3ab0b9e 0xc4447b860f092e 0x1a8c0a588eb061a))) (q (q (w 0x1aac01d86ad0d0e 0x1aa433580cf0912 0x1e1c35548f78916 0x23e424b47878912) (w 0xc3418887870c1e 0x1ab434386a311d6 0x122435586af0076 0x122c354866b019e)) (q (w 0xe8404680f28f0f 0x1a414182e30172 0x51430786a10c9e 0x1e1c09e814f02a2) (w 0x23d440588f70c62 0x1aac335848b0d5e 0x122c19480e30912 0x1a7400586a511ce)))) (q (q (q (w 0x52c24b408d91aa 0x226420b84490c62 0xeec30747878aba 0x202c46ac497029e) (w 0x10e444c47878f0e 0x11ac24948e78aba 0x23d60e4889291d7 0x23de357848b11c5)) (q (w 0x66c47dc4e509a9 0x125a47fc4ab11fb 0x23fc47b4901874e 0xc4447c4903811a) (w 0x22ec24b860f061a 0x18c406188ed0296 0x157444c84170892 0xec35686870d46))) (q (q (w 0x1224355866b0d5e 0xc462348492861b 0x23b624488f10d55 0x183c350827911ad) (w 0x52c0a781510c62 0xc3440588ed027a 0x1aa4244866b0d56 0x23b626e84c4861b)) (q (w 0x1a9c28c87770d3d 0x1a9419488f5061a 0x23447f86af1206 0x1aac1d18786861b) (w 0x11424483a10cd6 0x1e1c47f88e48f0f 0x1a944818329061a 0x1682046c08d11fe))))))) (q (q (q (q (q (q (w 0x2384357430d8b06 0xd5c02786a71192 0x130c12b408d811a 0x88c33588bb0b42) (w 0xc1443f86ab0d5e 0x112431880c50d4a 0x151c255854b1132 0x163c47386a90aba)) (q (w 0x15742a587950d3e 0xa923c3c6a5011a 0x23263ca854d09fe 0x1a84470c28311ad) (w 0x53c0a886310c1e 0x23c447cc13d0296 0x122433586ab1016 0x240e28c877691e3))) (q (q (w 0x232434f88f10d4e 0x1652464c6af0d4a 0x234c355490588d2 0x124a483c50b0912) (w 0x241c471490988f6 0x2b42a5854f0d6e 0x4435788f71192 0x1e1e3c386a5011a)) (q (w 0x153428487950395 0x241e24488e29193 0x153c35b88d30d56 0x1e1c34e82350a96) (w 0x142c46484ab0d5e 0x1e1e352808d0022 0x161424489050d55 0x234e28c85a09193)))) (q (q (q (w 0x23241ac490b8d5e 0x153c3ca86b70d3e 0x1e1c27e85470a9a 0xc1428586a5011a) (w 0x18c4479866a811b 0x105c43f84490d56 0xc14352855d1132 0x232613182d48f0f)) (q (w 0x664479c27d04bd 0x243e16388a8921b 0x2242478c48b11e1 0x176417c49118332) (w 0x244e2c285a08bb3 0x1abc3c388f111c5 0x6760ce88fa8f0f 0x672471c02909a9))) (q (q (w 0x2343c388f18956 0x1e1e1d18494811b 0x1e5248ac4ed0af1 0xa0c17149178392) (w 0x246e18783869233 0xa4248ec26d04a5 0x124a48fc2b50206 0x42444e492182c6)) (q (w 0x213e214884e9247 0xb72492c1b705c5 0x9c12f4927843a 0xca41d049298052) (w 0x105c24943298916 0x24b606184049257 0x234497c50f060d 0x42422e408d8d4a))))) (q (q (q (q (w 0x24ce18784009263 0x15642eb85e70bf9 0x6bc12f493585f2 0xfbc1f58898926f) (w 0x234352850f060e 0x24ee47c84929273 0x124a49ec27704b5 0x11a449c893f9016)) (q (w 0x122433586ab11f2 0x1adc46f85190d4e 0x1a94287830707b2 0x15f246fc6af011a) (w 0x24e627484d50352 0x13a44a0c19b09a9 0x174e2e982f89287 0x134c26a80290649))) (q (q (w 0x136a4a3c4dd128b 0x4241494949863e 0x253627085769297 0x253e25584e51289) (w 0x1aac234880b1275 0x25344a784890cd6 0xc1c1ec83eb07de 0x234352850f0d6e)) (q (w 0x11a422d408d91be 0x24ee234849491bf 0x151a2ebc5d705f1 0xf04297494f8ac6) (w 0x254e0a5849292a3 0x14a24aac1510cd5 0x115c1c4495789da 0x256624a84578b42)))) (q (q (q (w 0x1464335814f00ba 0xf0435386ab0c1e 0x21f41d183b1111e 0x1a9418386af011a) (w 0x178e2f182f892b7 0x94a4aec2d90d41 0x163c455495f819e 0x258e473895a92c3)) (q (w 0x105c22489530c61 0x1574234866b1132 0xc3c262495392b6 0x15dc35384dd0a32) (w 0x254c355887f0912 0x151c25283050d4a 0x258c354895b0aba 0x40c22f49538d5e))) (q (q (w 0x254c35b495b8b1e 0x140c027835892a7 0xe8c46a49638a0a 0x19ac355880b10fa) (w 0x2344a988e50912 0x2396231849491ab 0x14aa46ac8f711a9 0xa5c0e548f789ba)) (q (w 0x13c352835892a7 0x259e274894492cb 0x23324b2c30512c9 0x140c3eb89650736) (w 0x259646a808d0956 0x134c4a2840d1271 0xc1c1aa894f09d2 0x12ac28186a512ca)))))) (q (q (q (q (q (w 0x14a246ac8d5011a 0x9cc16a496589c2 0x25ae080845c92d3 0x1adc2c1896d8c9e) (w 0x25c613482d892df 0x25ce12e802504b5 0x1aba4bac5190619 0xbd42574907920e)) (q (w 0x29605280bc895f 0xcaa1eec2f307b9 0xbbc191432b85de 0xc9617783248647) (w 0xf7a1acc2f106b1 0xbbc19343df85e6 0x1e061788780864f 0x158a44bc2ef112d))) (q (q (w 0x12d426f497787ee 0x156625c855889bf 0x156a1a9c2e906a5 0x12e42ab455b8972) (w 0x8be0c2822e8aaf 0x8aa116c1850459 0x12dc2864185830a 0xf5e17583d68457)) (q (w 0x129a189c2e70625 0x61c25444a7830e 0x12a625a87c8830f 0x2052286c0d31219) (w 0xba41a447c98b0a 0x20562c2889c8693 0x1e5a2e7c2eb0b9d 0x108c46c479785de)))) (q (q (q (w 0x16ae2d58002913b 0x62a001c5a70005 0x16ec0c545a78b6e 0x16ee2de818a8b6f) (w 0xbe20c5c5bf0315 0x175417c45bd8ba2 0x147e2fd851e85f3 0x176a2dfc6030bd1)) (q (w 0x18142de45d18c06 0x16de30085b68b7b 0x17aa2e9c6010ba5 0x17e400145d58bf2) (w 0x16ee2fc85ba8007 0x16d217cc5f905f1 0x179c2d545b58bce 0x175e2f385d68b57))) (q (q (w 0x61a253c2ed094d 0x12cc253418785da 0x61e2598186894f 0x42256c2f50959) (w 0x19d400844b385ea 0x179e38780108bb7 0x422f4c7190021 0x186400845eb8e26)) (q (w 0x4662c181188bf3 0x106e212841b0bad 0x1184203813b0719 0x140c1b5887c8277) (w 0x180606784068bf7 0x2c4008832107b9 0x1c19288ca8c07 0x25141ac830507ba))))) (q (q (q (q (w 0x140c02784870912 0x235448384ab0fae 0x246a302c6a5011a 0x152230cc513069a) (w 0x232e2a383dd0162 0x1682483c5130b41 0xde4297490d8b16 0x2c05788269237)) (q (w 0x16643b8845c904f 0x25e615782d68ee3 0x100a4bdc1090521 0x106c0c5497d818a) (w 0x12161f684848837 0x25fe2a483ef0a99 0x24324c0c9070d5d 0x14542d049838a2a))) (q (q (w 0x261e2888528930b 0x16824c4c0410261 0xaf42d6498b8b02 0x263e4c286b0931b) (w 0x1a9a4c8c55d1299 0x1ac42c58489130a 0x12944a346058c0a 0x264e0d7857c928f)) (q (w 0x97a4cac4e1114e 0xa0c16f4997834a 0x26661e6854a85bf 0x14c24cdc2730ad9) (w 0x26424cec4e1107e 0x13942944991888a 0x26862c387dc933f 0x19ac4b5c3d312d5)))) (q (q (q (w 0x14e24d1c4870d52 0x161c22e49a5894a 0x193c23189a2934f 0x1a94183858708fa) (w 0x11724d1c6050d66 0x121c35445378a6e 0x166c285852e9353 0x166429b891e9357)) (q (w 0x247e08182b50b0e 0x161c3b882230a79 0x26b606184028ee3 0x18c433589af8852) (w 0x4044d049b182d6 0x26ce4d786309343 0x11c44dac2bf0b31 0x140a4dbc5510b0e))) (q (q (w 0x26b433549b98a16 0x26f601080109377 0x25124dfc5870b41 0x26944e0c9630a42) (w 0x146428a86af0d62 0x14e24d2c5510b42 0x271625289c38a9e 0x1aa41e989a50d6d)) (q (w 0x122425186a7090e 0x161c35a89a30d4a 0x26ea4d2c6050d66 0x1acc35483d3082e) (w 0x251c2b449c78c0a 0x271c31849478a72 0xc1c4d28437088e 0x11c44d044378d4a)))))))) (q (q (q (q (q (q (q (w 0x3340648348888f 0x16842308385080e 0x5ac335864f0202 0x1ab421484250c62) (w 0xe1420040c98d0e 0x193c08085a108c2 0x1096064816b0cd6 0x32421289bb0c61)) (q (w 0x1224353858707a6 0x8ac2eb85f68193 0x26a22fbc1df084b 0x1a9418383e10192) (w 0x24ca064c6050d66 0x32421b493387a6 0x98c16c40c98d6a 0x15f40d982e2886f))) (q (q (w 0x25344e289c09343 0x128c2d085190d5e 0xf4c2c384890d4e 0x181435984870d52) (w 0xc1c06484451346 0x260c35849a38d4a 0x268e24486a71346 0x168428c89950d5d)) (q (w 0xc1c06484450942 0x1acc2c389a30d4a 0x32624486a70c0a 0x247a4d1c54f0af5) (w 0x11fc4b6491f88e2 0xf4c2c380c908c6 0x11724b6c6050d66 0x128a4d2c10108e2)))) (q (q (q (w 0x1aa4335896d077a 0x26ca4b6c0c9090e 0x11c44b749a982d6 0x26a435b864f8c9e) (w 0x121c354866b07a6 0x25b430286b30d6a 0x25be2c3845a92db 0x4e409a80a30175)) (q (w 0x143c3c785289353 0x251c357478f8aa2 0x14541a6813b061e 0x19ac1e9878f0d62) (w 0x1a94243849d0d52 0x105c2c386a70192 0x1ad430286b30aa2 0x124a4a3c96d0d6e))) (q (q (w 0x178c1eb496d82ba 0x116c1c1849087af 0x26ce1e985e38b42 0x26fa479c19b11e5) (w 0x15442ca49bb8a2a 0x255416f86a09383 0x1f0c0ef822a85bf 0x17d411549558b2a)) (q (w 0xc5c27184d28457 0x271e09e8494938b 0x15443e182a705bd 0x27261e6845c85bf) (w 0x255216fc2df0929 0xe944e5c5d30bea 0x273628a86a30d5a 0x15444e689c705bd))))) (q (q (q (q (w 0x26fc215842f0d6e 0xb7e35a84330c62 0x116a4e3c22105c1 0x25542fa85d307a2) (w 0x14541c183a7074a 0x1ab435b84910aa2 0xb7c4df86b50d46 0xf46253853a85bf)) (q (w 0x258a16fc8ef05bd 0x12ac4e245d38602 0x1acc046890b0beb 0x14aa4aac9850d62) (w 0x267a4e2c52f0682 0x12ac281896306d6 0x25542d085190d5e 0xe0435289850d62))) (q (q (w 0x255616f86b31016 0x253a4e6c2210a61 0xc0c48589cf8956 0xf3416f86b3011a) (w 0x27464c789550bc6 0x258c46984ab0d5d 0xe0435288d50602 0x263c2f183cd0d66)) (q (w 0xb7e4aa82df13a2 0x15622f1c4ab0a05 0x25562b4856f0492 0x125a16fc8ef05bd) (w 0x137c2b449d1827a 0x93e127818493a7 0x274e2de85f113a5 0xaf42cb81db05ad)))) (q (q (q (w 0x275e0a882d493ab 0x276626d833d09a9 0x12ac2f1836d12c5 0x276e1c0848c92c7) (w 0xa8a4eec23d0549 0x27860e489df821a 0x18c216fc8dd05bd 0x237620b844d135a)) (q (w 0xd2418780cd080d 0x14f423084a70452 0x11b42eb85ed0a72 0xcb408489a708de) (w 0x1a8c35689470cd6 0x154427983810d0e 0x1aac35483d30d6e 0x263c35986b505be))) (q (q (w 0x231c4ec40cd8d3e 0x242c114c4ab09c6 0x181418186a5111e 0x263c16f86ab019a) (w 0xd6400583dc819b 0x11b623187708693 0x1aac35a89b10c9d 0x17b635483d305be)) (q (w 0x23742f6846d0945 0x19ac1e989470786 0x1ad41c086b30aa2 0x1aac06686a90d6e) (w 0x159c2cc40cd85be 0x466238811888db 0x242c2718229130d 0x33430283010786)))))) (q (q (q (q (q (w 0x209a066c2df0d56 0x160c06642298162 0xb7c35584870d6e 0xc042718986819b) (w 0x159e119825a85bf 0x3e407d80a10179 0x17b63c3899c817b 0x15ea302c23f04c1)) (q (w 0x6bc295464f882e 0x1ad628785028d3f 0xc1a3b8c4eb060d 0x1dd221cc43f0872) (w 0x139c269443f882e 0x134c19d894489cf 0x11442248306904f 0x25341fb888688a3))) (q (q (w 0xdcc3b348dd89c2 0x13ac443476787e2 0x143c29449478606 0x269e143857c933b) (w 0xa7c15180ad0479 0xc0c1a088869363 0x153c442869e93c7 0x1adc270894d0afa)) (q (w 0x279611882608d3f 0xc3428c869f0d5d 0x11a43598587019a 0x15f234fc6ab0d6e) (w 0x138448549e784fe 0x324182888713d3 0x33434f8587128e 0xc14064469f8d66)))) (q (q (q (w 0x132c28140c98606 0x183c1e089cc8997 0xc440b181610d42 0x138421c84430c62) (w 0x33435289b30d52 0x1a7c20b86b30b0e 0x225a221c6b708d2 0x1034269460f804e)) (q (w 0x242c22186aa9367 0x27a2221c6b30b0e 0x273635980cd0b0e 0x3244cec88f1339) (w 0x33422186a510fe 0x161c4c789cd0d3e 0x102c46a40c98d66 0x1dcc255833b104e))) (q (q (w 0x12ac49c44438d4a 0x273608488be8d3f 0xa824cbc0d3132d 0x27a406649eb8466) (w 0x110c48549e98b06 0x27a44c780c90702 0x1ac2221c6b70b06 0x146428a86af0d3e)) (q (w 0x110c06680c9061a 0x6bc29840c98d6e 0x144c3f240cd8afa 0xf4c20044438d62) (w 0x1f1c2ef83528fcb 0x98c143895c86a7 0x1a844c682d48bbf 0x154c2bd8263050e))))) (q (q (q (q (w 0x1ab44e585d90a9e 0x22622a9c6870d46 0x154c1b185950a9e 0x25f22a9c4f3092a) (w 0x5c18946878846 0x270200bc4030802 0xd5435a46ad8afe 0x242e2a887c28d6b)) (q (w 0x13122eec5bd0bb9 0x17f42ab44c58612 0xa1c454495d8bae 0x92c1f3895c92fb) (w 0xf642ae8546931f 0x166c4c785949383 0x272e24986aa931f 0x261a428c3b110a1))) (q (q (w 0xed618383b509d6 0x154a4c3c4e51149 0x106421186310b06 0x1aa42498417083e) (w 0x1a9c35b86b30916 0x26022a9c6ab0192 0x12c424984171272 0x1aac35285530d62)) (q (w 0xc422a9c6b70b06 0x1adc35585531016 0x23e406486a70916 0xc1a2a9c66b0d56) (w 0x15ec2ae85410d6a 0x23429782070bbe 0xe8c06684eb11aa 0x105c2118631092a)))) (q (q (q (w 0x32435386a50926 0x26541d883b4811b 0x144c2bb86af0aba 0x168435886a50886) (w 0x1aa404689cb082e 0x1a9c35b85830916 0x24fc35585530192 0x324353848b0d56)) (q (w 0x23633586ab11f2 0x6941dac31f09b1 0x23447786aa8887 0x15062a7853c811b) (w 0x139a2a9c1a709a9 0x17f44aa44e7862a 0xf4c20145df8bae 0x1a963ca82a08c63))) (q (q (w 0x96a357c0c30c61 0x122435346b18446 0x14c2046c08d0192 0x1a9e27680c9843a) (w 0x116a405c3f30af1 0xf4c4b748d587a6 0xc1c1bc852891df 0x24fe142857c91f3)) (q (w 0x15824aac20705b9 0x26062bc896f87e6 0x15a4cac9d105c5 0x2ac008437186e2) (w 0x23ac32849cb804a 0x27a62c586ca93a3 0x27b636585150d81 0x7c24f7c3110da1))))))) (q (q (q (q (q (q (w 0x242432849f18376 0x27d613986ce93e7 0xa924fbc46b0929 0x10cc18849f9838a) (w 0x27f6255850893f7 0x1eda4ffc423092d 0x20fc1004a018856 0x9c415c82d49407)) (q (w 0xb541248598940b 0x8242d342498572 0x41408385aa940f 0x11fc23e83068b57) (w 0x25b6235896c9413 0x9be154826f05a9 0x1b02505c2090315 0x15444424a0d9172))) (q (q (w 0x1afc43f86cf0a52 0x1dcc36683010b3e 0x1b4419d85190d92 0xd0c19f85150d96) (w 0x12441d48610941f 0x1a7420b88090432 0x283e50786c50a3a 0x1aec30881631171)) (q (w 0x1b1440482170432 0x1afc228844b0c66 0x147434e8301082e 0x11dc23989d29173) (w 0x266c31949d38a32 0x1aec4e986c5089a 0x105c36386bd042e 0x283c28e869d065a)))) (q (q (q (w 0x1b4445c86cf0aa2 0x145436587730d9a 0xd0c19d85190d92 0xcb619f83430a62) (w 0x1362226c4690da1 0x14a245cc6c9118e 0x22e2463c3a109fa 0x274e19d8343067e)) (q (w 0x85c35d81510925 0x146c34e85310cda 0xd0c20b844d13a6 0x9cc16c49d3867e) (w 0x274c24486c4941f 0x22e2196c32d0d82 0x1b2427286cb0a26 0x1aea45cc6cb0a26))) (q (q (w 0x544319861111c2 0x274e09e814b029e 0x18ca508c3110cda 0xf4c3c788ad135a) (w 0x1b1424386c30cda 0x105c35f86cf1422 0x1384364478f9172 0x21fc360899d0a32)) (q (w 0x26b635f8489088a 0x1e3c4d68a110d89 0x1b4436688b9082e 0xfcc1f585468f1f) (w 0x274c20b89ee87d7 0x26b633684890d8a 0x274e36485190d82 0x1b040fb851d0d39))))) (q (q (q (q (w 0x143c35a852f0fae 0x12ac26d83eb060e 0xcb435f878f13a6 0x1ac10141f79172) (w 0xe8c23484908f1f 0x105c24e86c50da2 0x86410041f783ee 0x22e63c186ba8923)) (q (w 0x8024e9c20b12f1 0x14960e287d30a4a 0x80a4f7c4ab07d5 0x812293c4cd0a4e) (w 0x13942984a11839e 0x285610985309427 0x267443f4a1789c2 0x22e43084a19888a))) (q (q (w 0x14ac1d183c1042e 0x1a7420b850f12ca 0x138450c86c50a3a 0x145436585190d92) (w 0x22e635f89ad0d82 0xf2c50dc2190405 0x259427f8204943b 0x25140118029143a)) (q (w 0x286445c8439064a 0x7dc19686bf09c2 0x146436485150d96 0x26b4360851d0d3a) (w 0x18441d487829173 0x1e0e10b82190d76 0x147434e84170a62 0x10fa50ec9ad0d82)))) (q (q (q (w 0x4f4170443f8746 0x15b41318994943f 0x1b342a8843f0d76 0x1464364841713de) (w 0xc1c36888b90d9e 0xe8c28a86cb0d7e 0xcb450e83cb0432 0x1b0428e869d091e)) (q (w 0x65c26a443f935a 0x10fe21f866c932b 0x80c011840d112d 0x105c21f8783099e) (w 0x1a7428c86c903ee 0x10fe4d686c10a3a 0x1454365850f0a5d 0x133e28e869d0f06))) (q (q (w 0xdac3c184cb0a55 0x10fc28781f7099e 0x1464364851d0d3a 0x26b436085150d96) (w 0x12744cf443f882e 0x10fc36285190d92 0x1aea265c9ad0d82 0x154410182171336)) (q (w 0x18cc36680230052 0x22b436889ef064a 0x132c2878307087a 0x22e4367843f0d8a) (w 0x147436586c90d3a 0x26b436085150a32 0x105c35f832d03ee 0x14141b7835883ef)))))) (q (q (q (q (q (w 0x6e404b432d8a12 0x10fe0cb81fe887b 0x132e15180ad053d 0x4c2267c37910f9) (w 0x138426c478380ae 0x1f2608187c89173 0x15624cdc34d08bd 0x171c2fe822f0b0a)) (q (w 0x8cc3a14559848a 0x17f62c2857f0dba 0x136a2bbc9c30aed 0x9a416a4847908e) (w 0x26b60548010933f 0x27724e1c2390a99 0x68412f49dd8386 0x28860c68256943b))) (q (q (w 0x136a511c1cb0a11 0x1eec16c4a25863a 0x8401184da944f 0x28ae0db85309453) (w 0x1cfa358c18d0d61 0x138426a4a2d8322 0x28c6111828e945f 0x135449c81a91015)) (q (w 0x28d615e87b69467 0x24ba51bc20b05ad 0x6344414a399012 0x28ee27585289107) (w 0x28f6282836f0a11 0x182a51fc4091195 0x186a02fc05f00ca 0x17e02f867700b6)))) (q (q (q (w 0x100a516ca2d0d89 0xfac4654a41819e 0x19c40a786149487 0x6bc2bc4a458de6) (w 0x151c1f58a3e948f 0x1943384a3f9132 0x85437d4a498dde 0x1144de4a4b8c4e)) (q (w 0x132c4dec20103fe 0xf4c29e4a4d8546 0x15244bf8562949f 0x294e1d4849494a3) (w 0x136a52ac9d90649 0xc3c3784a578956 0x12ac26a4a598dee 0x6bc0d481fe94b7))) (q (q (w 0x297e18484da94bb 0x2986234846b0cd1 0x982531c88f0a61 0x21d43944a65833e) (w 0x18ac2a8862694cf 0x4cc1bd805694d3 0x714196437b825e 0x29b60e2850894d7)) (q (w 0x203a4ccc54f1331 0x71452e480f94c2 0x29c614282e294df 0x2974539c1c51035) (w 0x29cc0ff4a75836e 0x29de0ca878e94e7 0xefe1df83c5060d 0xf1600f80250405))))) (q (q (q (q (w 0x97c12d8a79935a 0x29f618283ca94f7 0x1a1253fc1b70a55 0x11c0e74a818b06) (w 0x6a452e8a838406 0x2741274a85835e 0x223c16f424f8482 0xc1a17dc30305f6)) (q (w 0xf4c29f4a8792fe 0x2a2e14285789513 0x1dca546c3c7060d 0x288a1a1c3430676) (w 0x66c0cb82390016 0x19d42a68917151f 0xf342004a918956 0x12ac51e84171522))) (q (q (w 0x27bc18383550cf2 0x290c2b884d50cea 0xc7c18e83090956 0x1ad2521c69f062a) (w 0x230433d4a938956 0xa9c09b4a958912 0xf3454a4a978c9a 0x2a3c26a4a958cf2)) (q (w 0x19d4284891709ca 0x13942964a8f8956 0x14b628081cb0426 0x11a429688850a09) (w 0xd5c2c184890cf6 0x2a3c1c783570f2a 0x2a542a3854f0d0a 0x1a0c549830712fe)))) (q (q (q (w 0xc7418f83151486 0xc5618484ab0cea 0x97a18ec19711f5 0x180c4a7452d836e) (w 0x12ac33a8359060a 0xf72301c04f062a 0x176a521c325000e 0x290a549c32107b6)) (q (w 0x15344bf8a930ba6 0x19d4280804f0c06 0x253a2e9c3150956 0xc5418183170692) (w 0x180e25585d3147a 0x16542cb8471152d 0x1a142a783fb0b06 0x13419283d90a8e))) (q (q (w 0x12141ac80050086 0x28f42858603060e 0x12ac33a85d30a0a 0x2a3c4bf45d3862a) (w 0x1449786038956 0x24be2e985e30cea 0xc845498603129d 0xc92190c5d30956)) (q (w 0xc54497832111e2 0xc5c2b188ca8643 0xc8625583210606 0x12ac19dc33b1271) (w 0xc545498a430642 0x2a422e9c3210aba 0x12ac27484d50052 0xdbc4b246038642))))))))) (q (q (q (q (q (q (q (q (w 0xc1c51e860306d6 0x12ac190855d0cea 0xc8425585d30676 0x176c18d89668ba7) (w 0x151c2a48a930162 0xc5425586750ba6 0x250c190431b8642 0xcec18345d38956)) (q (w 0x157411c8917147a 0x2c00284ab0cea 0x28fc2e983210636 0xd2219dc3210956) (w 0x142451e8307062e 0x25fc2a683150cea 0x24e218ac4ab0676 0x69c28783071012))) (q (q (w 0x13c2f184e909aa 0xc6c19d897f062a 0xc5625586750642 0xc5e28784e3060d) (w 0x45218ac315119d 0x15f4341431b809a 0x96a190c4170842 0x9ec2be433b84f6)) (q (w 0x108421486408693 0x192421187448ba7 0x10cc31f45e38ba6 0x178c39c86038e5e) (w 0x18f4211871e8bc7 0x191c211874291e3 0x11e02381fe925f 0x97c12d80a9047d)))) (q (q (q (w 0x97a547c193147b 0x11c1014a918326 0x2a4e1be8056808f 0x206c2bc83f31471) (w 0x6b41014a398afa 0x13b440d4a958366 0x105c2be85e2952f 0x2a6e0cb84ac9533)) (q (w 0xa8415181c31359 0x182c0b2867a953b 0x51447547938f26 0x2a860dd8506953f) (w 0x2a8e15a80ff0521 0x114a3c8c5170f21 0x12c2552c301060a 0xbcc4e544b185ea))) (q (q (w 0xdc602183709397 0x2382522c7931489 0x174c30148e182e6 0x14d629a85588ba7) (w 0xf5a2acc0d914c9 0x12e44ae43d785d6 0xd4e17483528c07 0x1ea4aec15d1211)) (q (w 0x38203cc079000a 0xd6203dc0df000e 0x37e2818505009e 0x2772070c5831349) (w 0x58c4b449a58016 0x29960cf860493bb 0xc92553c4711215 0x238e3b984ab11c6))))) (q (q (q (q (w 0x2aa639683a90c55 0x80a541ca8303fd 0xdac1ac4aab831a 0x1cb41878758955b) (w 0x2ac600f825e955f 0x1532559c4ed0a61 0xc243f44ab5815e 0x12144654ab789ba)) (q (w 0x2aee27085789573 0x136a55ec3d308c1 0x154439d4a5594aa 0x14c2560c737157f) (w 0x29c0874ac38942 0x2b1e0c98046958b 0x2b0a564c48902f5 0x26041a44ac3835a))) (q (q (w 0x2b2e05382a09303 0x972437c21d10dd 0x13fc2954acd81aa 0x2b4643b8530959f) (w 0x12b2569c23314a1 0x8cc2b38a510336 0x2b5e0d3856695ab 0x158256cc007021d)) (q (w 0x16ec2e543ef87de 0x172e14287d48b77 0x132c151804d021d 0x2b760e28a4c95b7) (w 0x4f40ad88d70c15 0xb820adc15d0ce2 0x9412e4adf82da 0x18c2570c2330ace)))) (q (q (q (w 0x13842be4ae38852 0x2ac60108ab095cb 0xd061a0833f0af9 0x7fa573c2330ac1) (w 0x29c1524ae98426 0x2bb6118825d15d7 0xeda577c90b0d01 0x64c5744af190b6)) (q (w 0x2bd6214881095e7 0x166257bc1a104b5 0x19da4ccc45d1332 0xc343424af98912) (w 0x2bf605f863095f7 0x10fa57fc90b0d05 0xa0c3174b01841e 0xb1c326815702b6))) (q (q (w 0x2c0e0e28ae882b7 0x146c289866b0cfe 0x2c160d684e50cfa 0x87458287870a61) (w 0x1a1433d847b02b6 0x124a0adc2c70c9a 0x56c57d4b058842 0x2c1e2c1859882b7)) (q (w 0x1a04584c3150cfd 0x2c36495857c9617 0x15e4587c96f0af9 0xa14589c4e91623) (w 0x2c5e0bb82e2962b 0x15fc29d4b198506 0x24e451988809637 0x8a42a5488189c2)))))) (q (q (q (q (q (w 0xcd420c87b68453 0x1dd424a836703ba 0x20e041808505ae 0x7fa042c27d1521) (w 0x1d4a19ac21d032a 0x13e21b3c51b0a2e 0x13e62c681c10a2e 0x258240cc5891031)) (q (w 0x6ec0ff4a33869a 0x219c3614a91831a 0x30431f4b1d8c7e 0xfc02b4b1f819e) (w 0x1932590c1390266 0x1b0a081c1030212 0x2c7e58f86330186 0x2c8e0a3814b0c3d))) (q (q (w 0x452592c3bb0a61 0x28da593c00d001e 0x2ca6379861f148a 0x952595c0650719) (w 0x69c1024b2d819e 0x2cc6184802a965f 0x2cce134814905a9 0x197a59ac19904bd)) (q (w 0x95259bc8a901c2 0x2ce62d0829303d2 0x1cfc59dc51b0b41 0x22261e98888967b) (w 0x2cfe28d87d50d55 0x193a5a0c7d51019 0x2d0e2cc84930a9e 0x2d1628e85170e4d)))) (q (q (q (w 0x2d1e4a9800b0471 0x2d2632181490cf9 0xbd417982ff129d 0x2d36119854a9697) (w 0x2d3e18785190715 0x21aa1cac3950a61 0x80a5a8c6c3163e 0x122438f4b53832a)) (q (w 0x2d5e02d867896ab 0x2d660b388130cb9 0x16825adc4730bad 0xae44c64b5d8ff6) (w 0x11dc23985d8931b 0x2406217890088e7 0xb5223bc47716b5 0x99c2d64b5b8f76))) (q (q (w 0x2d7e08587a684cf 0x161439b8ac11041 0x71c10048218e76 0x29525b1c85b16c3) (w 0x1cc5084a299452 0xb54236849296cb 0x1ccc25588fa88db 0x165a47dc18d0322)) (q (w 0x16144a54b679582 0x81c4bc4b69855e 0x2db641c873696d7 0x1bc40a882af16b5) (w 0x2dc60cb8a2e96df 0x16dc1154b738956 0x19e45b486f08457 0x12245ae4b758376))))) (q (q (q (q (w 0x223c18b852e96ef 0x2dee1e4852e96f3 0x17625bacb750db5 0xd1c4e64b7d86ba) (w 0x142c41b8548939b 0xabc2c287d70956 0x275c5bb872e96ff 0x1614157867916fe)) (q (w 0x1cba5bbc6f10f76 0x1fec5bfc79b0912 0x143c1aa85069703 0x15f42ae87709707) (w 0x18fc5c184510af6 0x1fec5c0826304d2 0x1cd433c89130e0e 0x142c41b8a3e8ee3))) (q (q (w 0x2ddc3b887d70956 0x1bc415785850d86 0x16144bd47718e6a 0x1cdc11382af106f) (w 0x2dde33c86c30de2 0x2dfc38f47718ee2 0x28525bfc6f10a2a 0x2aec3ef855d10a2)) (q (w 0x1c7c5bf82630f76 0x1c1c28985150e66 0x2dfe276857c942b 0x1dc433c8a151225) (w 0x1dc636d8b7516ee 0xf724bdc97b0cf1 0x1e6250ac54d12fe 0xe644d54b7584d6)))) (q (q (q (w 0x85c234883d0b0a 0x16143fd84890e5e 0xcc41eb483d8212 0x11742cc83e707af) (w 0x11a424984950756 0x1224037872f0c3a 0xc5c53143e78e62 0x12ac3eb821712fe)) (q (w 0x1c7c24685150e6a 0xa4c11281bb07ce 0x14cc2c287070522 0x89633c883d0212) (w 0x14c21f3c9c90a99 0x80c1d187d7899a 0x11a41f38217092a 0x298a4e4c1090b0a))) (q (q (w 0x12ac10b897f16f2 0x122438f85150e6a 0x20f411289c90e5e 0x1b0c36d86790e0e) (w 0x10944c742258ee2 0x174c218842d0756 0x187431f8311092a 0x11a4170816d02d2)) (q (w 0x144c244872f042e 0x1cc438287330ff6 0xf8c1eb44318b0a 0x1174249849506ba) (w 0x1cc3d38099117e 0x4242c2873100e2 0x16141f343d788d2 0x133440d43e38212))))))) (q (q (q (q (q (q (w 0xf8c25582170406 0x1224397846907ae 0x85c17043d78a66 0xf5c246817107c7) (w 0x197433c85330862 0x89415382b50566 0x2462112c7710db6 0x6340ff43d782d2)) (q (w 0x1b6c112891287cf 0x20f62c2897a844b 0x1f524bdc20f07ad 0x19744bd8b5104c6) (w 0x19e441e82a7056a 0x1b6c39b86c3044e 0x272616582e0907b 0x8963b882251079))) (q (q (w 0x52c32e897b0c7d 0x145439a4b51828a 0x42441d81fe96ef 0xb8c36d81a90b0a) (w 0x19e410782e1054e 0x896112813d0ee2 0xabc1128223106d 0x1df23b8c6db0de2)) (q (w 0x1dc433c483b831a 0x2de62c28aa28ee3 0x263c2eb84f70a3d 0xcc421685d30976) (w 0x10c41c0849506ba 0x123423489610622 0x16140f187310e0a 0x25ec31f8b51091e)))) (q (q (q (w 0x85456f442d8cf2 0xa9c159842c8863 0x19e45bc865d106e 0x88c2c285a10a66) (w 0x20f43b886db044a 0xa9c41b442d8ee2 0x88c36d817107c6 0x1cbc33c8771044a)) (q (w 0x2a8c32e43e3885a 0x88c36d858507c6 0x136a112c679044a 0x124a1f1c203073e) (w 0x2a6c541442d8c9e 0xf961f2855a8a3f 0x15f22adc5130e65 0x1dc6276864f88a2))) (q (q (w 0x1bc241bc3c90945 0x89439d483d96b6 0x25865b5873a844b 0x2a8e378867902a2) (w 0x2b7e2a784171299 0x19e40a882af1191 0x28e43ce4b518de2 0x2dae39987070fbe)) (q (w 0x2dbc5518b511676 0x1cec2c286a90e5e 0x14745aa4aa38cf2 0x1aa25aac91316a3) (w 0xd3427c4b5196a2 0x2d465a8891289f3 0x2a8c3548b550e75 0x166a551c2250db6))))) (q (q (q (q (w 0x1ad44404b5588d2 0xc1a440c4ab0ee6 0x2dbe297880906f2 0x2942450c5851141) (w 0x178c1884b818956 0x2e025c3c169170b 0x1cec36d85851462 0x146c39985170e6a)) (q (w 0x1b0c5b682250d52 0x28c639d86db0b0a 0x2db639d89cd13f9 0x7a45b6885f0e6d) (w 0x1b6c3618a310376 0x1ccc28b87350e5e 0x2e2611286a90a36 0x22860b488a10cb9))) (q (q (w 0x17bc2538b6d1041 0x28c40dd81bd04ce 0x1b0c34787311712 0x1cd439786790db6) (w 0x1aa428d87330a2e 0x2e1a0dec739044a 0x28c6397873b027a 0x1cd436188fb03dd)) (q (w 0x1040e548fb8a2e 0x2db411083bb0126 0x23ec02c805b0c3a 0x1ccc28b87350e5e) (w 0x28c428e871f0a36 0x1cec0de82b50cba 0x8943548aa30cf2 0x129c41048fb8db6)))) (q (q (q (w 0x1a3c39885ad0bde 0xac4159851b0a2e 0x1b0c36d88fb0e76 0x6f439c82250d52) (w 0x31c065882a9043 0x7a40df828d04ae 0x6f415982b11042 0x1b6c34787310e0a)) (q (w 0x1aa433c873b0d86 0xad432e40c7844a 0x1b0c4388b80837b 0x146c39985170e6a) (w 0x22820dfc2250d52 0x6f639d8a31037a 0x2e0416d8b4716d9 0x98c136863f037a))) (q (q (w 0x2a8c36186db037e 0x1ccc28b87350e5e 0x1ce411286a90a36 0x1cdc0f3885e837f) (w 0x17bc0ed8266851b 0xa9c29d84a70b2e 0x9b431f81bd05b6 0x2b04113828d04c6)) (q (w 0x7940f381bf0e6e 0x1cc439c80c7040e 0x1b6c2c286c30d1e 0x146c39d86791546) (w 0x31e11286a90a2e 0x20e20dec2211649 0x220439b873b0b0a 0x1c1c28b87350e66)))))) (q (q (q (q (q (w 0x1c7c28d87df0d86 0xf420dfc6a90a3a 0x16b455d85ef0a9e 0xac44be8b1d04c6) (w 0x19742c282a70566 0x220439b822716f2 0x1b0c38387350e66 0x99e398868f0e76)) (q (w 0x129458d854f1515 0x99c0df81bb0a12 0x220439b8227139a 0x1ccc38f80c70fbe) (w 0x145c28d851d0e6a 0x1aa436186db0e0e 0x1cbc33c8aa3044a 0x244c39d40c78e76))) (q (q (w 0x2062063c0c70db6 0x2d420dfc2b501fe 0x31c36d873b044a 0x89603281f4818f) (w 0x14fa133c1510cf1 0x17fc253853b07ca 0x9942d385ad0b7e 0xac60588238851b)) (q (w 0x19e2159cb3b0d51 0xfc45b742db963e 0xf961dc853087a3 0x161423481091331) (w 0x544234846c8bdf 0xabc2c2872f0cf2 0x208639c86db0e76 0x17ba00dc01b01ed)))) (q (q (q (w 0x44e2c281090226 0x1b6a2f7c3c11519 0x273442c482b92c2 0x1cbc2348b690376) (w 0x1b6c39d82af0b0a 0x98c4838b6a9073 0x20e439a882b05aa 0x1b6c39d82af0b0a)) (q (w 0x29e2410c6791042 0x68450e825b008e 0x208641086f09057 0x208241cc18d09a9) (w 0x208639786f104ce 0x64c42cc04714f5 0x1e9a438c21310bf 0x6dc4a048a181a2))) (q (q (w 0x168428e871e91f7 0x138c1e385309283 0x25f6244882092c3 0x1b6c39d858516ba) (w 0x81c131882a939b 0x2734157897905aa 0x1bc436d873b0e0e 0x1cca4bcc6a9018e)) (q (w 0x12244a049cd9676 0x25e436d85851042 0x13bc18349798e76 0x29e64df87369463) (w 0x86453dc43d0a61 0x2a36287887c9517 0x19454687910e69 0x22b402a8a8b0d52))))) (q (q (q (q (w 0x25f438f813d0e0e 0x18fc0a1865d0db6 0x53430e83c90292 0x20844bc86f10cf2) (w 0x271642a89c492fb 0x11f423f8307043e 0xf244be84a308c6 0x50c0a6865d0c3a)) (q (w 0x4f441087070cf2 0x1cec157858512f2 0x1aa24bec6f10db6 0x143c545873509f2) (w 0x1b6c38388ad00aa 0x14bc2858979027a 0xc1a27cc8210792 0x118c23e847f138a))) (q (q (w 0x18fc1e484f90946 0x5340a4865d0c3a 0x122433c871f0286 0x1614157897d040e) (w 0x4f436d87070e76 0x13e6378882112f2 0x14aa410c1430cf1 0x9dc27c49799472)) (q (w 0x25f627c88d7018e 0x1b444e2c26b05a9 0x14543944a398dfe 0xc4437f4a8b8eb6) (w 0x2c6e28e830c9547 0x1b44342826b1659 0x1d9258ec4690dfe 0x124c58e8b4788d2)))) (q (q (q (w 0x2c7609e8203031a 0x80c0cb89070ead 0x8040e2875d0b02 0x6342d249078eca) (w 0x2c7421089068b4b 0x257c1118844920f 0x1b44342826b16a3 0x1d925aec3110dfe)) (q (w 0xc443d74b6d8622 0x434085848d00e6 0x2d761ff8b6d16ba 0x166c1538a93026d) (w 0x17a405b852f0a16 0xe6403984690b06 0x62a549c48d1002 0xb5416b8265041a))) (q (q (w 0x11cc23b898d16df 0x42c2f44477892a 0x1cac40080731526 0x1bf43b284770752) (w 0x1efc38b874f0d32 0x241c5ae8421083e 0x2a4e0be813d07fe 0x1b445aec20b10b9)) (q (w 0x2e1e5b683110dfe 0xb5c1d582651469 0x82c51ac47705b2 0x1d3c34c86fd0eca) (w 0x107c20c87bf0e2e 0x2a4c0468b870842 0x1b42549c13d07fe 0x2e2e37f8b8990ba)))))))) (q (q (q (q (q (q (q (w 0x2e365b682070622 0x1a6437e8a350ec9 0x10643df87170e9e 0x81c5c68421083e) (w 0x2a4e09e83ff1526 0x21625c7c18d03dd 0x14fa5c8c009033e 0x5c2d084c18982)) (q (w 0x18c42c387e5049e 0x177c2e885c307a6 0x13742b784650f8e 0xea41d683610a62) (w 0x1d9424984970746 0xa2c188871b0ea2 0x93e0e189de802f 0x159c12f8afd0ec5))) (q (q (w 0x5e00b8311034e 0xd4a2e8c71910bd 0x116c22e8517007a 0x142c4c783d30b42) (w 0x12541d183ab0a5e 0x12341c084690b06 0x1c5c20c841f07fe 0x23401ec4210e9e)) (q (w 0x9d21a9c4210ba2 0x16f42e482d90492 0x11a42c184950756 0x1d3c38b824d01ca) (w 0xd4c13ac6fd040e 0x107c20c876506a7 0x4f454980170842 0x17462c984928b93)))) (q (q (q (w 0x124a3f2c56d05aa 0x9ac3f249df901e 0x18ac09e861115fb 0xc425c9c4210c2a) (w 0x2e5e2108b95827a 0x17262e4862b0c52 0x8342eb82490315 0x11a423b8a350756)) (q (w 0x11de3a787170b06 0x2e4c3144a358d32 0x172413e8a931727 0x2a4e2728b248b93) (w 0x27ce2108afd13e5 0x22ba57ec2cd0541 0x9ac457c4970746 0x27ce21089f30da2))) (q (q (w 0x26aa5ccc06f0919 0x8040e2875d0b02 0xffc24a83a31732 0x59c333847b027a) (w 0x199c3b282bf0eca 0x4f42e4816713e6 0x199c3b282bf107e 0x4f42e4816713e6)) (q (w 0x19542108908907f 0x155a484c6ff0dfa 0xd8c2cd859d0afe 0x282c2d685d70bfe) (w 0x204c2cec20904ca 0x107c20c82d7092a 0x1b3c23d82bf12ba 0x1d3c34c87650cce))))) (q (q (q (q (w 0x20fc04689f30e2e 0x17240b3813d1212 0x277e21089de907f 0xafc0e180671405) (w 0x277c3b286670bd2 0x20924f9c8070f0a 0x96c1528a03831a 0x72416682a29737)) (q (w 0x2e7e28b898a973b 0x2b8400888f50eba 0x2e863b28719011a 0x2e8e3ae85170fe1) (w 0x6943ab851b0fe1 0x2e8a5d2c0d304be 0x1d845d285e9173a 0x27cc04688071742))) (q (q (w 0x4f40b389df0eca 0x2e861198afc93e7 0x8cc5d1c5831331 0x111c3b04ba581fa) (w 0xafc4f98ba5174f 0x1d94333868308f6 0x24240b3813d13be 0x17240b3813d107e)) (q (w 0x108413187e4907f 0x22bc37f49099212 0x242613184211212 0x1bf43b288130ccd) (w 0x59c41f82631212 0x21122e4c13d0b92 0x2d4433d483f9082 0x81c03982029083)))) (q (q (q (w 0x2d7416c818d011a 0x42c3d9848d165a 0x1b143e08841021a 0x1bcc33d874507fe) (w 0x16c1b381f29083 0x6340cd81c90416 0x201c12d87b30f9e 0x2116152827d0a1a)) (q (w 0xb5c1b281db0835 0x29520edca050b2e 0x154452743658342 0x8cc2fe87430837) (w 0x187c3a288450446 0x1eca422c6f30cf6 0x2114086810b0a1a 0x187c3a3813d1082))) (q (q (w 0x1f0440948458b92 0x2116422817c9213 0x1d1c37989090cbd 0x76c47b85689213) (w 0x16642cb82070a16 0x17f43a1855105ae 0x1cf457e81db8466 0x197c15f87090d22)) (q (w 0x1d0a47bc7470de6 0x203c48585831332 0x76c4f9c0fd0e8e 0xafc38486910e7a) (w 0x242447b87470cbe 0x1bcc3a2884502ce 0x101a0edc13d0b92 0x2dfa2e4c2e705d6)))))) (q (q (q (q (q (w 0x23de2498845882e 0x29560ed813d08d2 0x2325a8c4170621 0x63410381e703fe) (w 0x2ea61b18594974b 0x106423985d9092a 0x13dc2124473883e 0x107c20c84b71757)) (q (w 0x124c24a859506ba 0x27564ea8469117e 0xf3c5d54bad8a9e 0xeb445f845d0b2a) (w 0x11a424a85a10756 0xaf45a14baf8b06 0x2ebe2c18469175e 0x232190c3210621))) (q (q (w 0x180c4ea4bb18a2e 0x11742e4824907a6 0x107c06784950756 0x29524eac4690832) (w 0xb1252ac1db0512 0x177418945bb8b76 0xd6c1d684650986 0x114424b8493080a)) (q (w 0x245bf8313882e 0x115420145dd8026 0x2dfc20b8bb38926 0x88c12b85dd0b42) (w 0x1b4406787510e36 0x175c2e3822e8bbb 0xeb423283d504ca 0x29041ad8b2d04ae)))) (q (q (q (w 0xc4c31884970926 0xa2c5bf841708a2 0x2406787510e36 0x82c3b445c78026) (w 0x2ed60e2808d0ed3 0x6ec2d0858b0ebe 0x1b442ee829f0b8e 0x83412185ba8b8f)) (q (w 0x98c4af82d905aa 0x1ebc24683810b8e 0xffc086810b023a 0x1d4408b813d0516) (w 0x1a140b3862b0d36 0x2e9416b45c78da2 0xa9c2d085dd84ae 0x2e9611180cf0546))) (q (q (w 0x95c20280190625 0x15c17e8417019e 0x2dfc07781370082 0x18ac3a8871b027a) (w 0x88c1c0868502ce 0x4f45d285a1052e 0xf9c12b40198d0a 0xb5c103820b0d6e)) (q (w 0x88c06782a3054e 0x3bc0dd8bb481df 0x642cf858b0ebe 0x1a140b3862b027a) (w 0xcbc1d585d68033 0x10145b78497079e 0xa9c42280cf1482 0xffc24680190542))))) (q (q (q (q (w 0x1a6c3a8871b027a 0x1b4434281670c56 0xa240ed8a550b8e 0x180c5d7401983b6) (w 0xf4c20f83ab0e9a 0x124c24a82e9079e 0x2d0c15c88bf08ba 0x3be2c184690aca)) (q (w 0x81c10588010119 0xf9e038886c8627 0x3b42e3c1ad04bd 0x180e140857b0af2) (w 0x2dfa35bc469160d 0xa04119860312de 0x96c07687ca908b 0xa044228b0784ba))) (q (q (w 0x6600c884583b6 0x161c5b7cb3b0eb1 0x97c3b1808d034a 0x1ebc0698ae10f0a) (w 0x2e961408807021a 0x15ec07b855d0149 0x2ed6056810e975f 0x22c183888506fd)) (q (w 0x2ebc2a7855d006e 0x4f4495800d0af6 0x38c407823d0b06 0x2ed4002804d007e) (w 0x640be83ff015a 0xb3414f404d83b6 0xd449580f68117 0x22163ee866486ff)))) (q (q (q (w 0x43c05380a306fd 0x196a1bfc04b101e 0x13b44bc4baf857e 0x1341bf808a976b) (w 0x13600c817d027a 0x101c183835b0b9d 0x234184833d031e 0x1142ae85c10742)) (q (w 0x8f40c6800d0076 0xa6412b8adb021e 0xee111829d015a 0x29c051803501ed) (w 0xb3414f804b021e 0x107c2bd857d0076 0x125424983a3082e 0x1d441ff880f091a))) (q (q (w 0xee36880cf0d36 0xea1bfc7db0af9 0x5f40ed813d009a 0xee0ed82890032) (w 0x19fc037878b0921 0x19f428d8513011a 0x160c15f85a10bda 0x13623883ff091a)) (q (w 0x17063f683150fd5 0x1a14326828b0099 0x76c09e817d0076 0x16b4239403b8032) (w 0x2d0c2ca82bd096e 0x124c20b857b0a9e 0x11ce1538b42809b 0x2d4a2e7c80f11ed))))))) (q (q (q (q (q (q (w 0x4f42e74adb8422 0x146c2f6867c976f 0x2eee52986109773 0x1a125dec13d11ed) (w 0x98c57e822312be 0x84453b4afd976e 0x295457e86d094ef 0xee0ed80190076)) (q (w 0x15ea52ac80f0929 0x1e244424afd8a82 0x12c5a182a7057e 0x201c07e880f021e) (w 0x2bf2442c13d0502 0x19941e98311082e 0xafc15082230466 0x203c5a18281054e))) (q (q (w 0x22164428281027a 0x2bf603381c30921 0x1f72442c5831109 0x1f76119876301fa) (w 0xa7c069804b0f5d 0x1f725dbc80704ba 0xa6c04547dd901e 0x22e4428281176e)) (q (w 0x1f7414dc5870ec5 0x22e442808b0466 0x1a14407896b0cd1 0x22140458ba10ec6) (w 0x161c0ed80190076 0x22140458ba10ec6 0x660ed80190076 0xf4c4c7850b10f9)))) (q (q (q (w 0x124c1ae83a3075a 0x160c22f849508ba 0x1bd42b280fd08d2 0x84c5a9403b8dd6) (w 0x98c4af408b80e6 0x88c47b86bb0fbb 0x221637f84690ce2 0xa9c23482891685)) (q (w 0x185401d88850542 0x4f40b385830dfe 0x107c3db403b8dfe 0xb0c16083cf06ba) (w 0x2d0c070845f0926 0x40424a895f04c6 0x1fd42d042c188f6 0x4f411182c08587))) (q (q (w 0x1954375868b0dea 0x77c5d542c18dfe 0x1bec345c98f1332 0xf3c1e9835d083e) (w 0x1254070845f0926 0x1bac37a81010b42 0x159409e82c108f6 0x160c33886ff0caa)) (q (w 0x1bfc0ed86bb0076 0x1504301403b8032 0x88c11986fb07a6 0x15061408b068583) (w 0x8cc37d857f0582 0xec37f81db0a82 0x8ac2ca40198032 0x168c2ab834b06a2))))) (q (q (q (q (w 0x117c1ea83cf07a6 0x295a01dc5a708ba 0x203428d873f063e 0x1cc10242c18d56) (w 0xb045278742840b 0x63401d8593040a 0x263415e82570bfe 0x123413285dd0026)) (q (w 0xa744af85a10f66 0xffc07e810d0216 0x33c38486910e7a 0xb02009c2230cf6) (w 0xee06785a11442 0x168415389e11019 0x70c1f3420585ae 0x81618982050583))) (q (q (w 0x105c0768b3111d1 0x6540d88a950afa 0xec039828916a6 0x4f411b82050f66) (w 0x153c55d42058446 0xc4e28d873f0a7a 0x33c12985a104c6 0x132c15385dc8697)) (q (w 0x259439f4351819e 0x15c1bb851306fa 0xa5c0e281370e82 0x1b1411e80b706a2) (w 0x2342d089a50446 0x8143a183d30696 0x187c09e83ff091a 0x4c11186c50cf6)))) (q (q (q (w 0x4e3628565027a 0x1cfc0c6831f1171 0x82c02d851b03de 0x13840d183b4840b) (w 0x7143a085130e7e 0xa7c0dd8205011a 0x42c08e85a10f66 0x84c40d4205821a)) (q (w 0x1d04289873f09c2 0x2340e2834b8b42 0xa9415082a7146e 0x19ec09e848d040a) (w 0x76c1ff817d0026 0x6430f87470de6 0x4e00c87470b06 0x1cfc102c8951575))) (q (q (w 0x16844af851b04c6 0x1d0a1a8c747101e 0xed64cc80e107a6 0x203c3ff83510446) (w 0x1d021a8c65f0e8e 0x71422f859b09ee 0x203c3ff85a10bba 0x33c3a3865f057e)) (q (w 0x197c15f8351011a 0xed22c9c13d0e8e 0x197c3a3880f0ffe 0xafc2c98223076b) (w 0x19ec2c187470cbe 0x76c362801302ce 0x4e00c87470de6 0x1d0c1e983130b41)))))) (q (q (q (q (q (w 0x1eca00cc2230466 0x64046878515fa 0x16620edc281100e 0x3b42bd854f101e) (w 0xafc14081db04ba 0x1d1c37981670cbe 0x4e422801283b7 0xc4e407828711ed)) (q (w 0x153c2cc82a70b95 0x164e24984170af6 0x12541d187c51565 0x4f40b483128b97) (w 0x2aec2a184d48627 0x180e14b81fe8bbb 0x56c49346f58faa 0x124c10e803c8f0b))) (q (q (w 0x124c21086290eca 0x1efc24947c5901e 0x1f163e2808c908b 0x95c16e818d0c05) (w 0x180e0678223041e 0x180a442cb050ec9 0x211411180cf1116 0x4f41ff880f0f8a)) (q (w 0x180e189817302d2 0x1f1624984210c51 0x222e3418a611609 0x5a409e83130c06) (w 0x3c03a83288c07 0x13842758347000e 0x3f402588bf021e 0x2d0c15382a1053e)))) (q (q (q (w 0x269c24a83a3050e 0x269c3ed8493082e 0x1684249851b082e 0xffc407848d011a) (w 0x4f4143859280eb 0x203c0f1813d0b96 0x5a40b9860300ea 0x8745da4075827a)) (q (w 0xf4c3458760850f 0x40407083ab117e 0x10643a786670c52 0x12542498421083e) (w 0x33c275c5a10b92 0x4f41ff8845027a 0x4f44078885101e 0x4f430180751116))) (q (q (w 0x1a9a03ac17302d2 0x160c44245938746 0x1d4189813d101e 0x6b44d3407582d2) (w 0xa6e2c1829a8b97 0x199a189c3130025 0x180e2498421174e 0x16402d88050119)) (q (w 0x1a9e42a88a48d17 0x180e119880f0c05 0x1474445c51b0e49 0x203c14d896a917f) (w 0x8cc30187630cd2 0x4447a8ad48c07 0x2fc27549279696 0x180c407858304ba))))) (w 0x4f4189880f110a 0x1d413c817302d2 0x1d413c87850026 0x758026))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(9,67707963330605609584369751),(11,5030500626897646644863198529060881),(12,41376765091601916551054997077470404655),(13,65288783350142316842180743),(28,954875284208885897),(29,330791683229923796026156365055228914319391),(30,41210611564876286373579015477579218961),(35,96768768655499),(38,2776693245810778520129438111815149610370088992),(47,113259361722383),(58,67707963308073317259026519),(60,113261375783055),(61,117659959230615),(65,9135466937891829281239810894720436752733215793166),(66,100617059246230),(69,13892968583),(70,1425454),(82,116560246309013),(94,65289816507427531120648328),(99,117660227911766),(100,15570960577),(102,136904768684240),(111,1062978719843991756),(112,68724979916829),(119,41377130167529307216316687514134069265),(129,10469466139),(136,12483526811),(137,8965680623106604359711),(140,2535600812171767983805587358212125),(157,302090618255774996808273018911),(173,1008912432088178718),(194,11289668611578937106450),(195,194621209395299),(197,1819509228529090594),(206,15503999111),(222,127557241938065),(223,4612203964823819771933),(237,338958459731822376044072657311898494828631),(240,1094498968359362743),(251,119309226336310),(258,75264155495503779039248444),(274,4058639506428005761055),(276,73753441168057331587858579),(277,32947139744644019104612386),(278,11289920813158069854226),(279,11289920815357093109778),(292,4612235508163824492576),(295,846779546028187787),(307,963823652343128097),(311,292766414929133593),(314,2765553771885273319217601256691323911427850257),(323,136902218358968),(326,11327998198126253908768049741093735091343966175266),(333,1982587),(344,116010960470195),(345,963865985957027926),(352,113812004266123),(353,927847088032530496),(365,963870386016665623),(367,128658364301513),(380,14794739153262386675778),(381,128658364440777),(390,1024110),(392,68725987016736),(394,133606435250206),(395,8744815164959368052930),(397,111612913737874),(398,15503999151),(400,70124486502470902821945374),(401,1035945575865450695),(402,963883583378350214),(403,1035941177416278150),(404,569515289851756770775348134022),(405,1035945575865442438),(406,1058470171071824010),(410,106114617524359),(413,1121502422369714342),(416,136903225057464),(417,1094503917571219657),(420,1121523865061171383),(421,9187532514177208762464),(423,127007620407462),(424,41376765014830892555009559202724438047),(425,1520403210778815519726579638057117710775057562621444358161),(428,113263389532298),(434,69823804974949733793915014),(435,128658296397871),(440,13624279181),(445,56825417187140972093505674),(447,1121515066820100198),(458,127557241987248),(473,954878033860771985),(474,554650940554756857087398477855),(475,1058448728514674830),(479,1013426478418247825),(482,96768768532615),(488,995414828620726448),(491,106114684526745),(494,117661972979858),(495,133055269986450),(497,8523413689380864647334),(498,127558450012336),(499,113811198918795),(501,133605831155925),(503,16443654355),(525,4612235524110098817074),(530,269902968788159846498022473772),(534,9187577528178015174688),(536,869298093920854161),(539,101709188038688),(540,1121515618656944322),(542,8597119583838905966732),(543,127005405601962),(544,977399330331181209),(545,1044962121035997319),(547,563013181178634269),(550,100062068449334),(552,1121515617918664857),(555,495447091670802446),(566,309521886523392280498073468960),(569,616551268098061004283524644896),(571,337580879607134433262102383022673005641745),(577,15034196124),(578,133605831188693),(584,96218677125262),(595,194620672491619),(596,1621356895795740719),(598,15705358563),(599,16242229475),(600,16242262243),(601,124804368777350),(608,36876480749339332015874098),(610,896276805966422114),(613,103366643761299),(615,14832763085),(623,197919140266056),(627,1121523315976560841),(636,117660630597718),(646,12282175623),(655,1053967119858139311),(658,8670911078028834889870),(659,8597223194671170576526),(662,128105386918038),(666,14905523218638552064018),(667,4501532538369625972762),(672,1121496924475891865),(681,127558852821169),(683,13724918087124272185396),(684,968374537145409671),(685,1035945569489346646),(691,1094477526137757862),(699,75264192533105464797053010),(713,16711688273),(718,766337574228953221800078774798382720026802545102183325730),(721,14351864145614343323654),(722,98417498316822),(723,1747451634491162658),(724,282280554242613596177798807570),(725,14942159955973921529862),(726,1842027226665943074),(730,3318037),(731,1787984031137497122),(732,297135834677153679078179749912),(733,307039355139028688265558638620),(734,14499591248083033849922),(735,3187043),(736,133604488110110),(737,3186995),(739,128105454166166),(740,5839020054),(741,1121515067424432281),(743,9187487456189427228704),(744,4612212992916010278944),(745,1008923974476701785),(746,3285347),(747,14942313105852063088706),(748,15052993570294320398402),(749,80273610948638),(750,75264598433592608460005542),(751,20605488388510002600252167781001789506),(753,1117015867252736089),(755,1035908187906162790),(756,1116972981198831736),(757,1053922586415644778),(758,75264155103672465690689568),(759,116562259886225),(762,1094503917571203273),(763,269902968788159846498022473789),(764,657604719695413264),(765,129758144512205),(766,8264965602168368226400),(768,391858252256043039),(770,8929061901822569136274),(775,977398780709626007),(780,481941790816600143),(792,63227824889878),(807,9187523495984113320089),(835,436896998114123801),(837,869295335476961295),(847,1121529913650503896),(850,73449401725068866288173190),(851,8560158513656979226684),(854,563016481593196636),(855,517962341497954329),(856,101167351095335),(858,129207784562893),(859,68727262158908),(890,58337570707450174591328422),(947,121510599205058),(948,4058576456033222516753),(949,292764765259038737),(950,4058747620858488348719),(951,9150621011629736509529),(952,1121508470421913753),(953,1094503917638443206),(954,436897547735801887),(955,901179),(956,100617260687510),(957,12282380438),(958,544971292731129894),(959,15839617219),(960,119311240405195),(961,544755278406032920444406988938),(963,114905475416096),(964,1094478076094898346),(965,1058439924568932382),(966,828762948696744083),(967,792729752825897095),(968,481917598943272974),(969,123154966519841),(970,8965991420966902775942),(971,8560325194677115814022),(972,562985691509096480),(973,4612122903329330626591),(974,136905037242544),(975,1044962122311065775),(976,75263971064079190686351406),(977,1121523864993988761),(978,106115221545120),(979,963850593868234838),(980,12953518240),(981,873801142584434822),(982,12483256378),(983,80273610948732),(984,864771402066083904),(985,1008886590141939808),(986,837749804301860922),(987,247613398103517356856889933858),(988,819735405792378934),(989,9150548936445525671993),(990,1040432131183337622),(991,9150593984536427307062),(992,9150593972441799458873),(993,563013732813996092),(994,74958713915299984411197456),(995,14315123807345938333762),(996,563008781253206045),(997,136903694680231),(998,103366643826827),(999,67706745750898610778406958),(1000,1058448728581857446),(1001,1062978718233223343),(1002,106115490054319),(1003,1040456322452422823),(1004,1094503917571162290),(1005,136904835039334),(1006,833213763510747167),(1007,1121524414682021974),(1008,15503769766),(1009,15503769775),(1010,37783396411920546150154272),(1011,16711876785),(1012,1044962120432017583),(1013,126457662529566),(1014,128656685785118),(1015,85766269542459),(1016,8389550190),(1017,1053928081825734717),(1018,927847088032440384),(1019,15503745190),(1020,7896071203059352993814),(1021,1035945575864721494),(1022,927821796849270862),(1023,1008892084880662555),(1024,932347939015483531),(1025,13960085671),(1026,106115154436238),(1027,842274297670213779),(1028,14564270256),(1029,1121523865128444088),(1030,1053965469784858720),(1031,15033663581),(1032,563016481593032760),(1033,562985691307573277),(1034,562985691509047322),(1035,544999332425170969),(1036,517946946456313882),(1037,15705374896),(1038,15704989872),(1039,544999333096251417),(1040,963817603619627037),(1041,4612235516961729503261),(1042,770176012574310414),(1043,70126220951343373106135234),(1044,12953551008),(1045,8523269561548874842287),(1046,128101225758776),(1047,136347294523422),(1048,102816283836477),(1049,252231818252902425),(1050,752161617823416390),(1051,1013430876934242449),(1052,127558852821031),(1053,752167662586880050),(1054,74961296887361746304991264),(1055,56522963956923382255321110),(1056,41210611604509109117167953282330787857),(1057,103908211359776),(1058,614085967227473207596107087904),(1059,8523413684425008275478),(1060,97311141593120),(1061,1116976274834137143),(1062,106115355836572),(1063,544999332425162777),(1064,116562259992770),(1065,4058747597217444741134),(1066,1067421839351578684),(1067,129207784136843),(1068,7158165463547868733606),(1069,129207784038539),(1070,544971292731113504),(1071,873799495061995695),(1072,864757652734271518),(1073,4501523521823851372599),(1074,4058747597217511890958),(1075,252231819058208793),(1076,544965794837291033),(1077,517946396499173398),(1078,11745443982),(1079,12953551031),(1080,106664977424559),(1081,103908211294240),(1082,927808051544481870),(1083,128101225529400),(1084,9150449786876590481433),(1085,83016819294246),(1086,1933520),(1087,1121520016837673154),(1088,75264598447103960252276930),(1089,100615380688935),(1091,1121529363693240532),(1092,4501528034769663123511),(1093,1035941171442597935),(1094,684627416971264024),(1095,123709286916290),(1096,1094477526070509718),(1097,1094477526070542490),(1098,1103450636370542652),(1099,977398780709625990),(1100,16712106200),(1101,6715398548333900587023),(1102,436896997308817433),(1103,1099011915513651410),(1104,64684283546847403920375894),(1105,15906717917),(1106,15839592641),(1107,136904701509808),(1108,869298094524833945),(1109,549489737040617503),(1110,1013429226861772953),(1111,4464548963384440586272),(1112,7674390518600959262745),(1113,549489737040388125),(1114,481935742965375005),(1115,128658431516880),(1116,136904701427878),(1117,436896997308620825),(1118,5756068777307792465944),(1119,126457662529583),(1120,544988887064920134),(1121,8187928623),(1122,1099011914909311159),(1123,71032952214041143761485966),(1124,101709188136992),(1125,1099011914909532372),(1126,15503999174),(1127,133606435250374),(1128,68727262249052),(1129,8188125263),(1130,549502382632525898),(1131,106115221422225),(1132,396364600662482969),(1133,15570698321),(1134,1121529363626172632),(1135,563017030140837962),(1136,12953264273),(1137,73450914556265487358607560),(1138,121502545084448),(1139,136905506873557),(1140,396364600662482975),(1141,53332219789341),(1142,1049399193229869126),(1143,63228093325386),(1144,7896134288640320413774),(1145,127005875183766),(1146,8966176068551893532811),(1147,1121497468795322400),(1148,8560284662281073656002),(1149,127008761127095),(1150,15503999159),(1151,133606435250359),(1152,544988886527975456),(1153,6912860219),(1154,563017031416119393),(1155,41209962555020880492306237581427482711),(1156,74961665822243225193938976),(1157,563016481593065532),(1158,901227),(1159,869297544769020057),(1160,1094477526070378631),(1161,8389509179),(1162,16712106168),(1163,73450914385104509913620614),(1164,106114684551321),(1165,121509995192496),(1166,544965794837241878),(1167,68727194738717),(1168,436899747295928345),(1169,4612235493320014839839),(1170,128106058088608),(1171,614091708629001251586787393670),(1172,109413756493959),(1173,119303521927200),(1174,396364600662286361),(1175,8929233021562488823895),(1176,549489737577488415),(1177,517970587902730319),(1178,2515308503280075497729613917339700),(1179,100617193570454),(1180,136904701657304),(1181,68725986951200),(1182,106115154460838),(1183,136904768684225),(1184,963883578142933039),(1185,136904701657271),(1186,70126220951341723301773506),(1187,136905439772873),(1188,1040455772629418119),(1189,549472143847800863),(1190,136905574113496),(1191,1117026313418997970),(1192,129756130836625),(1193,851278747542053002),(1194,106115490054193),(1195,16712040656),(1196,4058720589365723267086),(1197,50582501416989),(1198,563003285641371677),(1199,391843957598208031),(1200,127007083331729),(1201,73450951463264434129584322),(1202,136905037242576),(1203,75264155684703897294274754),(1204,544971293066526745),(1206,53332220059677),(1207,16443654361),(1208,292764215570333721),(1209,101167352135815),(1210,8389451855),(1211,16645005533),(1212,1121523863584702640),(1213,106114617417881),(1214,963872585577275478),(1215,133605831123122),(1216,9187568547373482705079),(1217,876623),(1218,8188158031),(1219,15839584449),(1220,66497229585940075653529739),(1221,8389509227),(1222,15089999657227778498594),(1224,1121529913382019285),(1225,136904768684209),(1226,127558852821167),(1227,1040432681274515591),(1229,549497984585949210),(1230,8671014673466326098114),(1231,292766964819165209),(1232,1121515067424571552),(1233,136903694680181),(1234,8929066404873044705419),(1236,66498742345056558871937164),(1237,7674638236925255450684),(1238,873796744135131270),(1239,544983389170819097),(1240,1089974476467519658),(1241,1044962122311344343),(1242,4612235521359776063517),(1243,563016481592844317),(1244,129207784521837),(1245,7718395983),(1246,7158129430352400441490),(1247,942190),(1248,1121529913046393045),(1249,8966135548799832473746),(1250,544971293066715168),(1251,106115489857681),(1252,869296994476359836),(1253,116009685147786),(1254,1035945570227372079),(1255,9150679564477508780242),(1256,6715317457704366555168),(1257,4611978784841914384401),(1258,11419342050458770544584010782306674406479951511569),(1259,436884902009831455),(1260,127008761258150),(1261,15034138703),(1262,544988885588344857),(1263,8264843973090712674336),(1264,1058449279075721355),(1265,1121529362619441353),(1266,842273746773524627),(1267,136904768684215),(1268,128655075270710),(1269,1094478076094898330),(1270,1053955574717079606),(1271,1094503917571219669),(1272,770176012641493006),(1273,67706413641956236525830204),(1274,9150404751430072582169),(1275,53331682918429),(1276,1058448728716075162),(1277,563016480384614425),(1278,1094503917571096746),(1279,436896997979717657),(1280,20106601917394486769792070005832384546),(1281,770207352883634190),(1282,563016478237302816),(1283,117269494144196338226946082),(1284,1013431425616593053),(1285,122105197422654854925770786),(1286,62266394761893778764857361),(1287,544971292261220377),(1288,8633913992245169733770),(1289,15503851696),(1290,1094498968627724434),(1291,136904701509807),(1292,9187537022178238865602),(1293,96218408689806),(1294,1040432681274695830),(1295,106115489988641),(1297,8670987639222433071242),(1298,1040455773166624934),(1299,614082944101267425730824110112),(1300,8523413693231168536719),(1301,13960159408),(1302,8486511180284925698087),(1303,136904701657254),(1304,128107333386434),(1305,481935742965604383),(1306,41208603467667777497815232302572371985),(1307,292766964282294289),(1308,7084369447614490837024),(1309,136905037054153),(1310,1089973376754573478),(1311,136905574211810),(1312,396364601467789343),(1313,7896161342680993431751),(1314,123158188392481),(1315,136905574121649),(1316,927847080649941007),(1317,8929021365024385925136),(1318,7158183480145401471146),(1320,136355751149746),(1321,436899746691678225),(1322,1008892084948172832),(1323,1094503917571063974),(1324,8486466149785069477952),(1325,1094503917638443174),(1326,12416573610),(1327,127008760971335),(1328,10469777501),(1329,1044958822836748464),(1330,73146875099735434166681735),(1331,1089984367642452046),(1332,1089950282781990928),(1333,8670987641421523443850),(1334,1058470170803527855),(1335,129205167136943),(1336,136902151110816),(1337,1044937929699745958),(1338,102816753778863),(1339,11745239175),(1340,133055269158998),(1341,936845490254913676),(1342,8265100726655300206736),(1343,15839207600),(1344,1007646),(1345,1053944579198673062),(1346,128655344214191),(1347,8966135545502237212850),(1348,549502383035179058),(1349,1089999766509469807),(1350,15772287181),(1351,1089973376754573487),(1352,96768767647783),(1353,127007485984913),(1354,15637799054),(1355,16712024240),(1356,8560298174177856389209),(1357,128658095595687),(1358,58639839069350577686372486),(1359,53332219781149),(1360,129758144315435),(1361,864744460675186720),(1362,1008925627905581208),(1363,563016481592803357),(1364,927820696397815889),(1365,96768768458791),(1366,114912791191690),(1367,1035941172315086919),(1368,101167351849095),(1369,16711811248),(1370,1094498966211616915),(1371,1040432130981437511),(1372,1099011914909589718),(1373,136905574113464),(1374,549502382296875034),(1375,963836848563445846),(1376,1089988765688963158),(1377,123706870653089),(1378,85772310077578),(1379,100617126535307),(1380,932333644021956752),(1381,846779546229465235),(1382,968375087236792473),(1383,1058473471016042667),(1384,936845487637200952),(1385,1117026313418793143),(1386,9150679563924799946935),(1387,1094477526137757873),(1388,85772309971079),(1389,96216999379079),(1390,8670843516337842946223),(1391,136904700764249),(1392,1094477526137757831),(1393,544998782669103126),(1394,136904701575352),(1395,1103498469489172659),(1396,11745444006),(1397,842270998262898835),(1398,842274297670353043),(1399,8928787148155472281630),(1400,8670987630975357599883),(1401,12282355882),(1402,4612231017210057261081),(1403,1040432681274720431),(1404,15100133406),(1405,901150),(1407,9150148073741452017694),(1408,127006546452650),(1409,129205167055014),(1410,544988887400505376),(1412,133606165790750),(1413,127001244287006),(1414,9187523484982486728736),(1415,1121531013631901880),(1416,136905439903928),(1417,136905439895736),(1418,136905439895745),(1419,1013416031379914905),(1420,123708011577497),(1421,8389255215),(1422,41209962542639666673766463898091454551),(1423,963870386016215063),(1424,66498447197151379519078544),(1425,1008885483583037465),(1426,127557241798801),(1427,13087752347),(1428,8265006115321614401583),(1429,4058639521273291857951),(1430,391843957598109727),(1431,97318524502158),(1433,292766964819157017),(1434,101167351906439),(1435,4543737652899440944576460583747615),(1436,302075505649895039029590835222),(1437,8188125231),(1438,1035951067785592879),(1439,67706967188409578135806048),(1440,70730425458098923123892320),(1441,616549754764057160756215906336),(1442,128656685785135),(1443,136347495702621),(1444,1035911484024561697),(1445,16644989123),(1446,1099011913835569335),(1447,463918595744325646),(1448,119305401016352),(1449,96768768458887),(1450,563017030879158332),(1451,963817602411536399),(1452,4340834318120870082211407779528736),(1453,614082944101267425730824208416),(1454,4464404830053214715921),(1455,64684431138816591129526358),(1456,1058442681200525451),(1457,1058470169058599051),(1458,70729798237268071574225031),(1459,599227661157708959821651951676),(1460,562985691508981791),(1461,9187442420194495742038),(1462,1116958684795830304),(1463,126452159692847),(1464,136904701657263),(1465,1121529913650503855),(1466,4612230989720387510304),(1467,1053959967998656591),(1468,562982392370028573),(1469,129757473013905),(1470,123314123327853821684154434),(1471,16711876792),(1472,1117026314023133362),(1473,129206509478058),(1474,74961665921305922241306656),(1475,614076294639941858926149238801),(1476,6715173355708886679584),(1477,7084369447614490738720),(1478,74960485185583758770372640),(1479,752127529204400142),(1480,828762948562706567),(1481,614076294640230120091982422032),(1482,88519075438680),(1483,725148267604353111),(1484,1008923976020402319),(1485,463045192032744552135454482446),(1486,8670834508586751836299),(1487,8389484591),(1488,8965982413767916617882),(1489,8965919329282165276698),(1490,75262532177539287372472444),(1492,4612235521359776194637),(1494,40710142974204425922669377417961013274),(1495,7600761188634916823101),(1496,11677851755),(1497,4538335939680754991126),(1498,136902218285232),(1500,5050594843317832909315177502212126),(1501,55011437891658602491854880),(1502,1121497473090330716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa189c20f0de9 0x6443d981c913fa 0xee355803b101a 0xea275c4e10bb9) (w 0x6343a182370626 0x117c12b83d3068e 0x1ffc2c185a101c2 0x1d1c1ff880f091a)) (q (w 0x19ec36280cf0cbe 0x19ec11187dd0446 0x1f643a1403b8d8a 0x2cfc1e683d30e7e) (w 0xed41538b41166e 0xc4e3a385830b42 0x19ea1dac4ab145d 0x5a403a803b0626))) (q (q (w 0xee00982830026 0x1d12189c70b050d 0x88c13c83130836 0x8cc3a187470bfa) (w 0x1f3c4068b9a8627 0x27cc34582a50392 0x1ecc3e68193054e 0x96c403825d01a6)) (q (w 0x3b42e5874504f2 0x9e4189825d04b6 0x1d430f867b0076 0x4e009816902e6) (w 0xee00984631779 0x84c48383c50035 0x23449581c30f2a 0x47c151812708c6)))) (q (q (q (w 0x4f40be80130252 0x20e200dc03b1696 0x1d7412b84ab09ca 0x9ac28d85170eae) (w 0x88c00d895f0b42 0x1bf200dc0cf0076 0x118c09e801b160a 0x283200dc03b0026)) (q (w 0x70c58e879500e6 0x1efc5c68b87011a 0x4f41ff8b4b0036 0x5f4094811f0546) (w 0x28d200dc03b0026 0x9ac5b6841f0832 0x18c203ac13d12be 0x1d437e86fb0842))) (q (q (w 0xffc00d8845019e 0x4c1118463027a 0x9ac129401b8076 0x1bfc3688765019e) (w 0x1d42c1801a80eb 0xec5c982230076 0xee0b384828037 0x1e7200dc0130036)) (q (w 0x228c289867d0426 0x1d6046878b0cfe 0x146c33e84e10641 0xc34342828b00ea) (w 0x5f4094811f0546 0x4c01d8685027a 0x2c14341403b8036 0x4f400d803b00eb))))) (q (q (q (q (w 0xa8200dc01308c6 0xee2418129023e 0xa2400dc0130036 0xffc4af8844824f) (w 0x98c0098463027a 0x49e00d81270446 0x118c09e828900e9 0x4c00d803b024e)) (q (w 0x1d61fb8ae68037 0x118c09e82810859 0x49e009801b00ea 0x18a2189c421002d) (w 0x108420f841906a6 0x6c0b38b950643 0xc4c3b24353827a 0x4f41a983138c56))) (q (q (w 0x49c13e81670036 0xec00984830036 0x5a4241401b8026 0x6e009801b024f) (w 0x237455d83f10ac1 0x644406873f076a 0x82c12b81f1031a 0x33c11186ab00b6)) (q (w 0x1d042c0834a86a7 0x187c0dd8353038a 0x4a40b3811f0546 0x6c33d86f30e8e) (w 0x120c009434b8026 0xd4c144834a86a7 0x2340cf87ce8697 0x47c00c825f0546)))) (q (q (q (w 0x15ec0be80ed0252 0x17f403a828103b6 0x1d1c1a586c50462 0x187a00cc0130036) (w 0x4f4484884102ce 0x27843a040758036 0x14ec28684f50f66 0x1d142a885950b42)) (q (w 0x1d0c24184630252 0x1d411982310bfa 0x6c3a382230032 0x49c009803b0026) (w 0x230c44540138026 0x87c29840198b42 0xc1a00dc3bb09da 0x27d4319403b80aa))) (q (q (w 0x21e431b40759096 0x31431741279096 0x16820bec3ff163e 0xfcc57341db968a) (w 0xd2e2708abb0afa 0xd4e0c989370405 0x23da1dac4e11101 0xa245bf441b8512)) (q (w 0xf4c2c3853c885b 0x161c2c5875a8a7b 0x177606786308b97 0x1a021b3c3670b41) (w 0x17f62bd854f0a7a 0x13aa301c51b10c9 0x2aec2be896f034e 0x13ae3998b6b0fbe)))))) (q (q (q (q (q (w 0x13ac345c2630ed5 0x82c09e86c30c06 0x2732355c08d00b6 0x160c35582810696) (w 0x59c30e808d0e76 0x1cbc2358b428d57 0x232432e82bf0b06 0x1cec37ac65d057e)) (q (w 0x1aac245813d0de2 0x122c00986f10cf2 0xc7c5c784d88d57 0x1f3408581bb0022) (w 0x17b415382a1053e 0x16c30187df0e66 0x4f40b3861d0416 0x122c23486790e0e))) (q (q (w 0x1bc4397813d0dea 0x11cc3e646f58916 0xa0440389730f4e 0x160c23486f50d86) (w 0x1cbc046813d0e76 0x11ce355848b0026 0x19b43418b5d0c15 0x9c415d818a8d57)) (q (w 0x1efc4e846f585ae 0x1e2e21088ea8f0b 0x423e7c27d04b9 0x1d023ecc0d301a2) (w 0x20e62d087dd8b16 0x18723ecc7d90f9d 0x1b0c3dd8b5d16b2 0x1cec39c86f1027a)))) (q (q (q (w 0xaf427a84249083 0xb5c2ca853b0b42 0x88c11987371582 0x13d639d87310e0a) (w 0x153c56084ab1189 0x165415e8424908b 0x1ccc39a88450b32 0x1cc4382851b0a2e)) (q (w 0x27c414f42bd8e76 0x13d415e846d054e 0x1254215842f0756 0x160c105805b0926) (w 0x11b215ec73b08d2 0x59c32e84f5857e 0x11a442082bd0c3a 0x1bc409e873b0b06))) (q (q (w 0x2d7430e48418e72 0x1cbc4208678908b 0x122c04684730026 0x13b410f852a88e7) (w 0x212e239848c9083 0x186a432c58b0e4d 0x14c243cc72b16ba 0x137446d488189de)) (q (w 0x1dd61d18774910b 0x222e14080d31669 0x18aa47bc46914a5 0x11a4342490788d2) (w 0x263e022810e92d7 0xe8c297850b11a1 0xa9c51b48d1892a 0x269e19384149333))))) (q (q (q (q (w 0x273614484ed0f45 0x15fc39b49d1891a 0x274623989d093e7 0x21e636088790ddd) (w 0x10ac15c85d71415 0x9ac18889d710ba 0x185c30686210c52 0x12541d483a7074a)) (q (w 0x2d7431543a79776 0x1aac1d387650da2 0x188618686fe874f 0x82c2348b890ec9) (w 0x147431083a7120e 0x2c6c39043a790f2 0x4f41d386ab8e8e 0x196c1358812874f))) (q (q (w 0x1cb436086ef0e56 0x13d62c184f490f3 0x82415b83a51401 0x28e448084950926) (w 0x1b44334826b05b2 0x1c6c3a8869b0eca 0x13d432643a59636 0x1882480c6850d06)) (q (w 0x203c43c851d074a 0xe9c0b38909074b 0x234239813d13a2 0x21e65ae8738874f) (w 0x11d623c84750bb1 0x60e0c1818103e9 0xa043d180d50b8d 0x2e022e3c48d08f3)))) (q (q (q (w 0x27c0c249098466 0xb5c29d85390572 0x129c48487290aa2 0x2d1428d85170e4a) (w 0x1cb4395824d0516 0x1f1c2df85c30b42 0x1254215842f0756 0x82c2c184690622)) (q (w 0x1c04391861b0e5a 0x23dc314409f8e56 0xa6c2d048f78eca 0x98c566823313eb) (w 0x280c44849fd85b2 0x29a44684a018f12 0x160c23682a71402 0x27f4103820b0c56))) (q (q (w 0x23428e805f01aa 0x241c10589fc91a3 0x23dc046851d11a2 0x4204fc08d013e) (w 0x27c35548d18216 0x354500409f811a 0xe9c09e809e91ef 0x27e239884b13a2)) (q (w 0x1f3c11989bf0df5 0x11cc04f89fd8fea 0x27e1d3884b01aa 0x1cac32d84f50e59) (w 0x1d9227ac80f0e42 0xa9c4644a01861a 0x23de11988f7159a 0x11b415f87f10cc9))))))) (q (q (q (q (q (q (w 0x26fc3b1446d8a3a 0x11b614d851d08da 0x197c501c2bf1215 0x23dc23687430e8e) (w 0x147440780651402 0x11b4480867a88db 0x1f3a236c80f09ea 0x200c12f47cf8466)) (q (w 0x11b2401c27d043e 0x27440468473027a 0x27c0b383a71096 0xe9c42580d513fa) (w 0x2da4315409f88e6 0x16c0f58613074f 0xed4177877283d7 0x11a43ed87590ebe))) (q (q (w 0x23428b851b0836 0x4244ea831088db 0x1b9431386cd0ec6 0x98c2be44738b3e) (w 0x1b8430984e10ed6 0x146c2cf892b1262 0x28dc155828c9097 0x1a6c36882270ed6)) (q (w 0x241c23487510dd2 0x11b423983d31096 0x145c28d859f0aca 0x274c36e428d811a) (w 0x1ba2236c7470c3e 0x212e3bb8473861a 0x23409e846d051a 0x7a414a48f7813e)))) (q (q (q (w 0x167c067822704ae 0x24060fb842c83d3 0x23de04f88f709f1 0x25ac2d082af1771) (w 0x19bc4e8c58f0d0a 0x23409e88f70cf6 0xafc2f648f7813e 0x27f637486530dc2)) (q (w 0x167c14981e505ad 0x1fbc510c109141b 0x23428d89fd145f 0xafc1a84a359096) (w 0x1b1432f86dd0b0a 0x2344078a350e8e 0x2ee42d0435189f2 0x19bc2c782ad08d6))) (q (q (w 0x59c1a8867b0c9a 0x27c046813d11ee 0x186c4e9872c86a3 0xd4424648f78db2) (w 0x274e2708b0c86a3 0x1ba451ac4210621 0x2d743b24a398dce 0x168450682af0c56)) (q (w 0x1a12527c1090b1e 0xc42534c683146a 0x29a452786d10f7e 0x293e23684f91472) (w 0x2bf616c81e71659 0xd44046813d149d 0x25b43284a4f813e 0x1b9c3c5865292db))))) (q (q (q (q (w 0x16843f78a0c960f 0x23458381090b1e 0x163c1568b38960f 0x1f0436e865f0ffe) (w 0x1ffe04680cf160e 0x1ffc36287bf12d9 0xab44e247ff89f2 0x1934341866d0cde)) (q (w 0xd4452781670ffe 0x1bea1a8c09f027a 0x7a437b86f9076a 0x163c2d0851b0a2e) (w 0x1aec37686710212 0x1ffe3fa877683d3 0x108455141e983d2 0x4f40f4896d8dfa))) (q (q (w 0x1bcc27c86d3011a 0x1b820f4c09f06a2 0xa0409e851b13a6 0x1ba42c184690b42) (w 0xd4604f808d03d2 0x160c2d0851b13f9 0xaec2dc49d38dd2 0xade16b82d9056e)) (q (w 0x1f6c4fec2af1441 0xbbc2284a218a36 0x1d643af87730d6a 0x88c2a18109102a) (w 0x3b4224825d0ac2 0x4f4510857d0af2 0x23428b851b0502 0x3b61a881e90eee)))) (q (q (q (w 0x1232510ca2f0119 0x4f44e840ed81da 0x2c1e585867c949f 0x2341a880ed149d) (w 0xb5412085b881db 0x59c32f80ff0522 0xb5c104820b0c3e 0x4f40728585055e)) (q (w 0x1d1c348873d049a 0x1b740f48565011a 0x3b433d809f01da 0x1b9c5cb86e881db) (w 0x3fe076809f09f2 0xeac24984650f6d 0x18ac2108083075a 0x1c6c3a8869b0eca))) (q (q (w 0x90615782a90556 0xaa610581e5074d 0x7ac154824105ad 0x7ac0b38a2e83d7) (w 0x28f2120c777027a 0x90407f42a98336 0x27c04684f901da 0x163c4fe85a081ff)) (q (w 0x1b741a8c7470483 0x27c046813d01fe 0xab61568a0c81ff 0xe9e25c84b50ad1) (w 0x27c27c813d14d1 0x1dda076c0ff01da 0x3b433d44b58a3a 0x6ec5c140ed81fe)))))) (q (q (q (q (q (w 0x88c2be829508a2 0x146c37b854109c2 0x16842c782810dda 0x163c08487910df2) (w 0x7942d040ff80b6 0x3fc2a08223052a 0x3fe2c781090c2a 0x15041118b790dfd)) (q (w 0x123407f81670caa 0x3b436981e9011a 0x4f455140ff813e 0x3fc37e84210de6) (w 0x3b4379809f09f2 0x294a076c0ed0ce2 0x184c1d4851d08ae 0x122c02f813d0db2))) (q (q (w 0x14744fe872c81ff 0xabc08941e58916 0x3fc0f2877683d3 0x3b404f808d027a) (w 0x27c046813d08da 0x1b6428e847281ff 0x196c156877683cb 0x88c56642ad8916)) (q (w 0xab222bc29104c6 0x4f40f28109096a 0x3b4245809f011a 0x19da07fc0ff02ce) (w 0x19bc046848b096a 0x3fe076809f01fe 0x122c07f87ff0da5 0x18aa04fc09f01da)))) (q (q (q (w 0x2cb41318abb175a 0x188c30b859f02a2 0xb5c111883081db 0x241da40ff84ae) (w 0xdec05b823d0bf2 0x17b211ec9e10542 0xab611e82a7120e 0x188c31280ed01fa)) (q (w 0x226c02d81ed0c3a 0x23428b851b02a2 0x136234804c81db 0x124c49589d506fd) (w 0x7b60a8859f0aca 0x18c418487730ec5 0x1d7c2be841711d2 0x7b423487590fb6))) (q (q (w 0x2d442be41ed819e 0x7b43ef873b06f7 0x105c21641ed82a2 0x145c28d81ec86ff) (w 0x544046876b04c6 0x1b240fb8ae483db 0x146c3b5826303da 0x15da0f6c151011a)) (q (w 0x12941e98631082e 0xc7c1da84d30c4e 0x8f408585f90012 0x184406784e113c2) (w 0x7b430e86230c4a 0x145c28d859f054e 0x13431541ed811a 0x185c306861104ca))))) (q (q (q (q (w 0xb5410582630c3a 0x167c0a881ed05ae 0xeb401641ed811a 0x6240ee80830102) (w 0x1342e685af058a 0x63c2e485ab0b46 0xa2c06780ff0302 0x82c082810701fa)) (q (w 0x5443b5824704c6 0x5443b5826309d6 0xa84046851b0b3e 0xb5c07280fd054e) (w 0xb6046820b02a2 0xb431182ad0c49 0x3b40f680fd1202 0x145c28d811702a2))) (q (q (w 0xdec315402d811a 0x12ca026c62309c2 0x8cc5708a150f9a 0x1d641a582a08103) (w 0xa9c140851b174a 0x234105815105ae 0x3b6140815101de 0x20407687df1621)) (q (w 0x146c0a882d7054e 0x2341058281100e 0x1d4c4f085e681db 0x146c150834b0a1a) (w 0xa04403808d0a2e 0x3bc0a8887281df 0x13410580ed01fa 0x27c28d802d0502)))) (q (q (q (w 0x16ea016c151011a 0x91c2d085830ea2 0x1dac16b818103aa 0x45c0a881f303e2) (w 0x3b6145805b0416 0x18aa077c30d0c55 0x3b407740ff8b06 0x54416b40ed811a)) (q (w 0xb407641058416 0x10844ea87be805b 0x167c0a884690926 0x6265c5876481db) (w 0x1efc20f841908ed 0x7bc24981810842 0x11a402d820b02a2 0x3b407e82a30376))) (q (q (w 0x3b60a8820b0312 0x54407688790d85 0x124a076c1511332 0x18743148421120e) (w 0x3b60a880ed031f 0x107c20c82750079 0x23423484930842 0x9f4189403d82a2)) (q (w 0x1ce201ec151007a 0x54401e81d5857a 0x63c046802d01da 0x62201ec02d02a2) (w 0x63c186820b02a2 0xc8418940ed82a2 0x5443458151002e 0x5440ea808d01da)))))))) (q (q (q (q (q (q (q (w 0xf40c7808d01da 0x5e2468151005a 0x54434581510b9d 0xf60a8876a805b) (w 0x124a016c02d0119 0xeb423a85d70832 0x20c2d6818b0756 0x5c01640838576)) (q (w 0xf4c34f8626805b 0x145c22e86230c4a 0x105c077859f0a36 0x1824080846b11d6) (w 0x5c0a8808d005a 0xb5c15f873a805b 0xb430e865d0416 0xb600b8151011a))) (q (q (w 0x1d3c34c80830ccd 0x9ac1328a370e2e 0x16c1058151007a 0x182201ec15110f2) (w 0xf430e86290f16 0x544046802d0f0a 0x195c212402d802e 0x166425b81df057e)) (q (w 0x15ec3ed854f0b2a 0x107c20c83ab0afa 0x29842498495082e 0x2342cf851b0a2e) (w 0xada01ec28102a2 0x26fc34b86650e9a 0xf408282a70102 0x234105824d01ca)))) (q (q (q (w 0xa04403856502a2 0x1974235841a807b 0x19a201ec151007a 0x2060a88667146a) (w 0x10843a78699056d 0x394040846b0926 0x544046820b049a 0x175c37a876a8103)) (q (w 0x1254217842b0756 0x1ce432e846b0926 0x20438287310d1e 0x544046820b007a) (w 0x3bc28d804c807b 0x182423587c50502 0x544046803d0c3a 0x17da00bc017005a))) (q (q (w 0xb62ca859906c6 0xf617a82ef09a5 0x2902026c15115f9 0x5a040c49308aa) (w 0x54416c40838036 0x4162c1876481db 0x9ac0a8859d05ad 0x155c1ae88d48313)) (q (w 0x6244c685ff0bb2 0x5442348495005a 0x106420f826504d6 0x1a643b284690926) (w 0x145c026826b0e9e 0x202016c1510b3e 0x16842c187650842 0x23406785c9005a))))) (q (q (q (q (w 0x544188402d82a2 0x20c01687bf0da2 0xb640f38254805b 0x2a4a0c4c1510103) (w 0x3b428d8733040e 0x16842c1873a81db 0xb43dd80ed0317 0x12340418017011a)) (q (w 0x2b842598a14805b 0x434085827d0466 0x1434403892681db 0x756076818f84fa) (w 0x17a20eecb050ead 0x7760ee8997160a 0x11a43ac89970f5d 0xd404841dd83ba))) (q (q (w 0x14c03481df8776 0x146c13e880703ba 0x7b60868b5e83bb 0x1ccc0f7c21f1525) (w 0x27d20eec51b03ba 0x63c4fa40ed81da 0x54404681dd01da 0x1a401f81de81db)) (q (w 0x2b6201fc807021e 0x9f401f418f800a 0xb404180ed013e 0x1e9a01fc09f002e) (w 0x77640385e913be 0x20c07681510a1a 0x77e016809f002e 0x2e7439a89df0eb9)))) (q (q (q (w 0x20c076815103be 0xfc04f8017005a 0xb413e808d0a2e 0x3cc1fa80a483bf) (w 0xbc069897301f2 0x13443c383a0814b 0x23d415284ad009e 0x29841198567142a)) (q (w 0x2940ee8069100e 0x77c13e89f502a2 0x5c016808301da 0x5e246803f013e) (w 0x544046828d11ed 0x140038114805b 0xb400d848c807f 0x1eba016c01709f2))) (q (q (w 0x2262027c7b50482 0x544027408387ee 0xb400b884a809f 0x29602a8130805b) (w 0xb2076c2c90269 0xa043b8402d93b6 0x96c2a18a3c81e7 0x2aec45381a71286)) (q (w 0x77e056878c83bb 0xc041d881dd0651 0xc6c01f8b2701e6 0xa040ef8115008a) (w 0x13a08ac02d002e 0x13e004800d001e 0x21f41bc837d01d9 0x23402780f30762)))))) (q (q (q (q (q (w 0xb400b809f022a 0x6ac12f402d891a 0x29840a889d2809f 0x27c5108776813f) (w 0x5c0168151011a 0x27e0a88a38805b 0x9ac076c2410ec9 0x54412086d081e7)) (q (w 0x454079804c822b 0x1360a8808d013e 0x134079c777013d 0x544076404d89f2) (w 0xcbc23383ae81db 0x16dc20284930bc2 0x22bc50682710556 0x90424b869b0ea2))) (q (q (w 0x1fc1c081510212 0x2fc401407f8842 0x7ac07683bb00fe 0x13e40a8808d013e) (w 0x3cc00b802d009a 0x123400b802d09f2 0x138414487a2802f 0x23428e851b0e4a)) (q (w 0x2df424a402d8916 0x1f94217842b08be 0xae44c68a0b0b56 0x1cb4026c15108d2) (w 0xb5416c81890196 0x167c0a886c104d6 0x1cac391868d0e02 0x1ff203fc51d0916)))) (q (q (q (w 0xb641318807132e 0x1c945a284f513c2 0x23428e848b0a36 0x14ea04fc15110e6) (w 0xb440268001030a 0x1f0c50385c30aa2 0x281c2a885bf094e 0x24242348a050e52)) (q (w 0x1fc126809f0e5a 0x1c8c392802d0e56 0x145c5a287010d1a 0x2342cf851d0a36) (w 0xa2c00b848b02a2 0xb64e680168003 0x414026c0010b41 0x160c396407f805a))) (q (q (w 0x122c065c5a1013f 0x3ce2c186d081db 0xb6413581058b42 0x22142b5411582a2) (w 0x45c2dd824b12b2 0x122c0a883a50ea2 0x160c03285650516 0x81c10482d10b42)) (q (w 0x23400b80ed022a 0x1940c1800100fe 0x23400b800101da 0x45617788cc8003) (w 0x1320c1c1511389 0x1fc000818301e6 0x3543e787628003 0x402685830b0e))))) (q (q (q (q (w 0x27343954001802e 0x136245808d0a3a 0x1fe24587770db1 0x1fc01684b50dcd) (w 0x23400b8001009a 0x1b64157872c805b 0x1b02026c8c30916 0x122c02688c30306)) (q (w 0x1342c781e4809b 0x232026c48b011a 0x122c36c807f9186 0xabc245872c8307) (w 0x5c00081831186 0x115c4eb4185811a 0x1340c281830212 0xb600b8001005a))) (q (q (w 0xb42c7848b03c9 0x604680170002 0x1dac1318b0f1575 0x1384046801b0c3e) (w 0x146c406873f076a 0x1d142d0870b011a 0x1e4a00bc001091a 0x1d1424680170036)) (q (w 0x7bc39f40178002 0x187c016c5a10a36 0x404687c10ed6 0x129447e404d8aca) (w 0x1d0c1e985510a72 0x1cfc2b2874703aa 0x23439785a10a36 0x2ca415f87468307)))) (q (q (q (w 0x13404681830cbe 0x5e0008017091a 0x1363e689730021 0x1234016c02d0119) (w 0x5e00080170307 0x400b81830f25 0x60e2c18746802f 0x23200bc0170002)) (q (w 0x400b86dd06a2 0x6140168792830b 0x1ac40fa402d8002 0xb42464185851e) (w 0x400b86dd0b1e 0x122c4618720802f 0x5e000808d002e 0xb60db81a909a9))) (q (q (w 0x60008183002d 0x1a14522837f0621 0x87c59240178002 0x19f427080170313) (w 0x1684000866b0a36 0xc544088680802f 0x146c28b867d0cfe 0x1a0c13585a10842)) (q (w 0x19b4342848d002e 0x2a04000866b0cf2 0x145c48640178002 0x1a145cf867e83ab) (w 0x222c4f085da83bb 0x17f420b895d0c9a 0x13411982230cf2 0x1a1414088070cea))))))) (q (q (q (q (q (q (w 0x7bc33e404d83ba 0xc4457d87930a36 0x1a0c2108685091a 0x13602681dd8cf2) (w 0x77e06980d10bb5 0x19bc000804d0cd5 0x19da026c001002e 0x1a142c1848b1186)) (q (w 0x13e02780f883cb 0x1320f5c51d137d 0x136000866b03ca 0x1d7a0f8c50f12a1) (w 0x4c20f9c5830b16 0x9ac39542098ece 0x2e407d420b8d82 0x40f2866a847b))) (q (q (w 0x2b9c12d4017802e 0x25e42bc8449034e 0x19d414084ed085a 0x19ac0ee8001002e) (w 0x776000866f0002 0x1a0c48587cf0d01 0xa9c23c868512d6 0x40ee866f01aa)) (q (w 0x1e4a00bc017009a 0x19f44e884e10312 0x13628e851b0cee 0x13602689130d09) (w 0x2a220c4c50f12c9 0x13433541dd844e 0x2bba026c0170002 0x19f433f8469062a)))) (q (q (q (w 0xabc2d0851b0a2e 0x13434186850b0a 0x5e00b80010cd6 0x1362a382b10a91) (w 0x13a0f2c5fb01bd 0x5c33d404f84fa 0x2cec37b40018002 0x91e2c186fe802f)) (q (w 0x5e00086a1002e 0x435081d50df1 0x136c2d2854c83ab 0x9960c68a5e8497) (w 0x9c600082470585 0xc1c2ca83551371 0x139c2a7855d08d2 0x1bec2558a3f0dfe))) (q (q (w 0x24e435a845084eb 0x2b7c201428d8dda 0xf4c14684a50a72 0x1aec24586f1019e) (w 0x7541388671048e 0x1bb413a8001002e 0x5c0ea8271048e 0x1aea13ac0010de6)) (q (w 0x1bf421086710bba 0x9c424586f104ea 0x92a146c0010de6 0x100c20283cd0612) (w 0x108414686fb0956 0x1bc406782750dfa 0x1bcc0ea82710916 0x5c00086710d76))))) (q (q (q (q (w 0x9d60a286548497 0x622146c5c70495 0x15f4224845110a2 0xa340ea828109c2) (w 0x5c12580010dda 0x124c0f78a448313 0x1bc421086ff08d2 0x1bf400b82710916)) (q (w 0x600086f30312 0x5e16382831151 0x1ea20c4c4210809 0x162c3ae41d58506) (w 0x9c63d480008497 0x20a2146c1691099 0x7cc2d0428f858e 0xab60468b450543))) (q (q (w 0x6120b9c17311ad 0x25543c841858382 0x6162c68185054e 0x9c20e0c58f0f59) (w 0x41418001051a 0xb1c0b482e084e3 0xac64c38018851b 0x168428e859b0e59)) (q (w 0x27da158c2b10a16 0xac215bc4e511b6 0x160c55442b1901e 0x4f4470880f092a) (w 0xa9c15882e3051a 0xa0c355828d05ba 0x9c4000808d043a 0xb2c009818a84e3)))) (q (q (q (w 0x87417182dd02d2 0x4138848b0506 0x197415b8732851b 0x4f40b482cb0026) (w 0xa0c10e82e305ba 0x9c4245828d0a36 0xb2a146c001011a 0xb8c16e81690026)) (q (w 0xa0c146872f043a 0x6138848b0002 0x4e2458a690cf1 0x1ea2138c14f0621) (w 0x18da146c27902d2 0x18ba158c1510296 0x24e215bc15102c6 0x108c5d942bb9366))) (q (q (w 0x1dea15ec0c30b42 0x51431642c38466 0x55c32642c58296 0x1caa0abc2c50c5e) (w 0x266a162c63d0866 0x10cc30342d18b16 0x125416283a90c52 0x122c36c43138926)) (q (w 0x10cc3b2431b8db6 0x122c55443218c96 0x125c24984690e76 0x177c2f884a88653) (w 0xeb406185bd15c6 0x192c38d87510eca 0xd842328469120e 0x4c2d084970926)))))) (q (q (q (q (q (w 0x419483ff091a 0x4e0e0848f03c6 0xc8424584690625 0x78c00080130bc6) (w 0x11a45544013891e 0xc82194c4970926 0x1cea189c31308d2 0xca21a5c64b0846)) (q (w 0x203c48543138626 0x86c0b68a708653 0xd562c9849686a3 0xd5420b84ed0691) (w 0x86c0b682e28693 0xb1c1a4801286ab 0x4e13b835510de 0x69c0d985671301))) (q (q (w 0x160c4d5435d84ee 0x124c24a83210746 0xa9c0f18001043a 0x123c407834910de) (w 0x58431740138026 0x52c3034349829e 0xd541a4c3490c16 0x413b801302ae)) (q (w 0x1ea2009c48f03c6 0x108c321436384ee 0x4d41fc80ba86f7 0x13b44f3412f825e) (w 0x105c21986fd026b 0x18dc33882b11546 0x123c0f180010026 0xe9600f889086ff)))) (q (q (q (w 0x12021d5c16d12f9 0x72428443ad86e6 0xec6272881a875f 0x6cc26a43b5843a) (w 0x11ec48543f58336 0x5f6126817c87f3 0x13e220cc48b013d 0x13a415d43ab8756)) (q (w 0x106e0548aca8577 0x222220fc5851045 0x8dc11444258b0e 0x8ae25b822a8453) (w 0x1daa22ac14d146d 0x161c0ee4457829a 0x61628b818483bb 0x2672236c3a70bbd))) (q (q (w 0xcfc4f1447385fa 0x11de0a289f688eb 0x151a23cc30314f9 0xad455344a785e6) (w 0x12d60a386088953 0x1d143a183290e8d 0x12de45e862e8653 0x12d625b813f0969)) (q (w 0x191225cc5c90e09 0x1f42275c7350852 0x108436e44f58326 0x1fdc415453b8db6) (w 0x144c3aa45418342 0x156c39a45498eb6 0x1cfc28c87208aaf 0x15a628c872c8ab7))))) (q (q (q (q (w 0x15de3a384210e75 0x163633085130cc5 0xaa22c9c13f0cbd 0x9e417142a984ee) (w 0x167613b884c8b2b 0x1d622d2c5150e49 0x54c30545698ad2 0x54e25a84b70c9a)) (q (w 0x132225ac53b0dcd 0x142c20f44b79106 0x11a41e989308a77 0x16be0338b608b57) (w 0x16de15882b70ce1 0x27920b0c1610c29 0x22822dcc2310ef2 0x58431b45bd81aa))) (q (q (w 0x16fe2c787b482c3 0x193213ac2750ce1 0x57613a815d02a2 0x19da13ac1510bb5) (w 0x19f22e3c6ef02a2 0x1ec22e4c6f702a2 0x144c37c427584ea 0x144c2f545cd8dee)) (q (w 0x84c56345cf8bce 0x1b8428c86d88bbf 0x17ae52c86ee8bc3 0x1cea2d2c5a50ea5) (w 0xe41a245ed93e6 0x146439345f189de 0x19fa2d2c5a50a26 0x2c822fbc67d0a26)))) (q (q (q (w 0x2b455a45fb82fe 0xd661c983588bfb 0x58e0b281630c0d 0x12020b2c2670de1) (w 0x6944a44267890a 0x18360cf8b648bff 0x80a309c1490c79 0xf6c2a64657835e)) (q (w 0x98c435466b846a 0x5f60be82da8d17 0xb6e29881b10689 0x267a34bc07505b1) (w 0x9a43b5469f857e 0x1ac6111891c8d57 0xbd4179800f1385 0x49e09386ba8db7))) (q (q (w 0x1a143af8a330e59 0x5340a186088deb 0xeb623c83ac8e4b 0xd243208b230cf5) (w 0x171e2e387208693 0x19fc3a081510df1 0x18dc09f86708cff 0x524316474d8caa)) (q (w 0x1d6e0a486ec8ea7 0x1202168c2d10df1 0x187a3b8c3010606 0x58e0b1864102be) (w 0x1be23bcc21d14e1 0x1c823c2c6ef0a2a 0x7a43a0478b83d2 0x17043c2878b0a2a))))))))) (q (q (q (q (q (q (q (q (w 0x2a0a3c5c4870eee 0x1e4610c878d8342 0x258c255837904cd 0x1e4e1b9891a84cf) (w 0x1e8e37785190ded 0x1ddc3f5855b03d2 0x1e2e243878b04ce 0x15ea1b9c373099d)) (q (w 0x1e4c24083f7050a 0x9dc3ea457b843a 0x2341b181290f53 0x1de2094c4830026) (w 0xed42d24779827a 0x1c05489a68f5b 0x2a409482388153 0x12041f683f70a96))) (q (q (w 0x156c04682170f26 0x1dc43d68267117e 0x1dc61b984808253 0xa2c3c581290eed) (w 0x118c37a4129890e 0x99c48187588deb 0x4a439684870dea 0x1bd614289a08253)) (q (w 0x29c23a9c1430ea5 0xa0c3d2478b841e 0xfc424c87708f5b 0x53430d41298252) (w 0x19ea3dbc6ef0cee 0x574379865f0286 0x1c8428a874082bb 0x406a80848cbf)))) (q (q (q (w 0x1f0e10c89608f7f 0x1efa3e2c5a50b41 0x156c2d047bf890e 0x1f3e2c789308f9b) (w 0x5860b181610de5 0x58e2c781030521 0xbf417f84870901 0x1932094c12905fb)) (q (w 0x1d343a9862f02aa 0x1d365d7872c82ab 0x1bfa3a9c0e10cdd 0x194a3edc6690286) (w 0x19da3a9c6e90ea6 0x120a3efc65b01c2 0x214c35d4483890e 0x22da3f2ca490dee))) (q (q (w 0x1a923ffc3ad09ca 0x7cc4c246a5849e 0x200e09486d90dc6 0x1ffa408ca530c15) (w 0x68c3c747ff890e 0x441ed854a8347 0x65c21f8047052e 0x1e743d586a512ee)) (q (w 0x1ffc10c81a31146 0x68e15684831006 0x1e244f5804b11a1 0x1e3e0a8866e855b) (w 0x12b424284870ee1 0x42c25941a38346 0x200e0cb88b88fff 0x93e12788d10d49))))) (q (q (q (q (w 0x1682352c10d0ffd 0x121c13387ff8bc2 0x208e09481c10346 0xb5410382a71499) (w 0xde41b687d29057 0x19c1d6853086db 0x8040ca8011035a 0x152c11b821303fe)) (q (w 0xdb424083ed07ee 0x208c0d181c5090e 0x192c03a886686f3 0x160c37f86d10d0a) (w 0xfdc2a582230b42 0x41b9848107da 0x99c1bc808d117e 0x21f21bcc1a3090e))) (q (q (w 0x5b415183ad09fe 0x12042428829023e 0x120c1bc82c706e6 0x47e0d184871046) (w 0x5b61f683f71699 0x208c243811f0ee2 0xdce0e087fe823f 0xdb424084390105)) (q (w 0x10e43b384ce86db 0x81c15b897086f3 0x1bfc3a386d10c96 0x6424085830f26) (w 0x404683790106 0x121c133837306da 0x20e09481a3023e 0x15ec3b3821d07a1)))) (q (q (q (w 0x20e243811f0106 0x20c08f83790269 0x47e0a78a528107 0x2172094c8b50df1) (w 0x56430541a3840e 0xb620acc7250c9a 0x54433642679056 0x260c365436d8d8a)) (q (w 0xde62c5864486e7 0x12e4f5804b0f11 0x20a06cc0d91221 0x299c395408385fa) (w 0x1cac28a875c85fb 0x1cb428a875e875b 0x117c1c1849487a3 0x156406b80108707))) (q (q (w 0x297412f40d784c2 0x13b449f43ed8326 0x129e17a84a68907 0x5f658f817d0cd9) (w 0x223a267c2170119 0x11c44ad455985ea 0xef429080de8af7 0x1dc60d681fe8e4b)) (q (w 0x1c7c39683d30fbd 0x1f7e5ab861c8f27 0x2a23ffc0650715 0x6bc54740a98916) (w 0x13b413f89789047 0x1400580dc9053 0x20c620b81349057 0x26d2435c48b0e6d)))))) (q (q (q (q (q (w 0x17bc04b447b88f6 0x220e461872890f3 0x15409880f1012d 0x5d445684a281e3) (w 0x5d61b583588263 0x139c0d4880b060d 0x1d0a1acc4e909aa 0x263416a436b8912)) (q (w 0x202e1d1838689cf 0x2d32442c19f076d 0x8c45754889879a 0x222e2388ba28463) (w 0x222244dc6550dfe 0xdfc37948898a9e 0x95c13284069143 0x15f41a0845284cb))) (q (q (w 0x14ac10981af0002 0x291c298434189da 0x114421648a389da 0x22be227842c9153) (w 0x264a45ac49d1131 0x13b4294852b093a 0x22f6109808c916f 0x23462708a191299)) (q (w 0x49a46ac4e10079 0x17ac3fc412780ea 0x1fe601e89448bd7 0x118230cc6190e1d) (w 0x13b406644618212 0x235e2898740819b 0x26c246dc14912e1 0x160c3ac48eb89fe)))) (q (q (q (w 0x217e13f885e91ef 0x134a47ec1c504cd 0xeda269c9450672 0x134419c83250046) (w 0x23ce06888f289a3 0x2bc2105c20b0ddd 0x1224255832d032e 0x50c32d4901838a)) (q (w 0x241e57186e69207 0x20140c9804700ed 0x10c61638430900b 0x183e12f860f0af9) (w 0x232484c3bb0a5d 0x24363b5890b91fa 0x714488c213087d 0x1ac01780949237))) (q (q (w 0xdf40e28510923b 0xd40d6809703fe 0x864298852f027a 0x13e42ca80c6924f) (w 0x59410c89188b2b 0x165449383c90e5e 0x19e20b2c219027a 0x29d417145958292)) (q (w 0x4f42ca86f1124f 0x5960b2863f0432 0x59427c8363018d 0x4fc33c4165827a) (w 0xb8c13c892b8c7e 0x31c1d582210cba 0x24aa13cc13d09f2 0xb8c163865d0506))))) (q (q (q (q (w 0x9e409e8221138e 0x9e42ca86f084f3 0x41e48a2a8757 0x16561d5863f02ca) (w 0x9e613c88210de1 0x20860298035012d 0xdf401b8a090261 0x1f201bc093012a)) (q (w 0x401b84891042 0xdf445648218e0e 0xbc00f809701f2 0xf2429780371042) (w 0x165413c865d0002 0x4f438383ab0c7e 0x29201bc21f02ca 0x7c04840a588fe))) (q (q (w 0xb1c151416581ea 0xdf60d7890e84f3 0xf5c1be828d018d 0x5040a3865d0c7e) (w 0xa3601b861d0cf2 0xa34378814d0cf1 0x289a01bc0370c3a 0x2e42f7428d88a2)) (q (w 0x2521d5c70706fb 0x2dc071801f077e 0x3ec07c81b30172 0xd40b382890afa) (w 0x165605f883e87af 0xefc251812b012d 0x3d407c80b9035e 0xdc1eb87bb0b2a)))) (q (q (q (w 0x1c1c0b380c70d86 0xefe47086f1006a 0x1274456821f01e1 0x59c38383bf0932) (w 0xf5e51386f0877f 0x5922cac167106d 0x165409281210936 0xbe0b381ed005e)) (q (w 0x1eec02a8849012d 0xbc24e844f115a 0x238401a83bf0de2 0x31c0b380370e0e) (w 0x40378ada805f 0xbc06381ed091a 0x21e04382088243 0x15fc2a88ba90bb1))) (q (q (w 0x1254117842f0856 0x16b423185c30926 0x75c09985bb0b4e 0x26416a82a70486) (w 0x1ce412982d901c6 0x98c14480bf003e 0x1a3c39880fb01ea 0xa2c36180370e0a)) (q (w 0x31c00b86f1022e 0x14c0d788788133 0x1c1c071801101f2 0x48404c80b70172) (w 0x59c017872f006a 0x25c1a2803a822f 0x3e40d781b70bde 0x2e408b801f0046))))))) (q (q (q (q (q (q (w 0x1cbc0b387070132 0x7e0908035005e 0x118c10f80f10519 0x1c1c24b84930746) (w 0xbc3978167006e 0x48406380170de2 0xf0404b403b882e 0xdf4043409980aa)) (q (w 0x1ce43dd8ad102ce 0x59c383809908a2 0x4840638017006a 0xea043c01f082e) (w 0x7e00f8087040e 0x59c10f87750129 0x1bc401a802f0e5e 0x7c33c80c7002e))) (q (q (w 0xa9c47281328077 0x6bc04a83a305aa 0x59c01b80fb04c6 0x1bc401a802f0e5e) (w 0x7c09080c7002e 0xeac017c03b082e 0xc1c0138344810f 0x14c02a80f90022)) (q (w 0x25404881af0366 0xbc05c80b7010e 0x1c1c00f803b082e 0xc9200fc03502ce) (w 0x5dc000402f8046 0x21e01b8a268077 0x80c298839709ad 0x2de10984e5032e)))) (q (q (q (w 0xe5208bc03710b9 0xce40174121835a 0x65c509820309ae 0x2dc413412589ca) (w 0x1ce42708707129a 0x251c05b896682cb 0x75e39c87070aea 0x5940eb896f15c9)) (q (w 0x85c1eb41658e72 0x75e2b28037040e 0x7b606381c5087e 0x8262b287bb0ad5) (w 0x5940f681d70761 0x714416881a82cb 0xe4c03b41d7842e 0xb8c044850910b6))) (q (q (w 0xcd452e85311036 0x7b610b87710402 0x2c6432e83f90e5d 0xb7431f82a7058e) (w 0x7b40eb826304da 0x1cec06386c3042e 0x206c26e820883af 0x206a0f6c0c7038a)) (q (w 0x1c1c0f6877111fa 0x1eec37880c7006e 0x81c08b41ed8aca 0x1b0c0eb86f103da) (w 0x155c2d041178e6e 0x1c7c3fd838883af 0x14241d18393068e 0x80454b853100b2))))) (q (q (q (q (w 0x7140eb41ed8ee2 0x31c10981ed83da 0x45c39c81650bda 0x1ce40f680c6822f) (w 0x45c109873b0aa2 0x45e39b85ed02ca 0x45c258891b095d 0x13fc4c34117818e)) (q (w 0x31c25884af1362 0x142c5b3873882cb 0x5941538987162a 0x5962f6873b095e) (w 0x7b62f68b670e75 0x153c46884690e5d 0x7b439c859b0b2e 0x12bc25887070a16))) (q (q (w 0x7b615385ed0e76 0x1ce43ce81af1625 0xdc15381ed138a 0x21120f6c6f1095e) (w 0xdc2b685d3003e 0x1b0c13581170d52 0x197456081650de2 0xf243b5861c803f)) (q (w 0x11ec00f4209806e 0x45c35482090e5e 0x1b0c13585ed0e76 0x7e56081650de2) (w 0xdc00f81a31425 0x1b0c0b286f1095e 0x1c1c486861c803f 0x59437884b1006e)))) (q (q (q (w 0x23ac3ce41a3818e 0x12c425781a3043e 0x31c361816503da 0x2c4c131801f0e72) (w 0x7e257801f0e72 0x59608b89410d51 0x1cbc1d180371275 0x161c0b2873b0772)) (q (w 0x147453c41658e6e 0x68e08b86a90e3e 0x24e2043c0870de1 0x1ad4064808706b2) (w 0x146c28b87330e6a 0x1c1c298820714f2 0x59400f81170d52 0x29e200fc4e50346))) (q (q (w 0x1aa400f87330a36 0x17bc298401f822e 0xdc2768b5a810f 0x17542e240c98de2) (w 0x131c04e822f030e 0x2760c8825104aa 0x18fa064c2a70191 0x1ce40f1826d0076)) (q (w 0x8740db82e309da 0x155404e403b8d86 0xec08bc51b0ad6 0x7c299828b0d86) (w 0x13b439c84dd0e76 0x262c2728733018e 0x32427287330a36 0x13940eb403b8e76)))))) (q (q (q (q (q (w 0x32639d858109e6 0x5962cd84f708bd 0x1cd40e282130ee1 0x31c01d808d0192) (w 0x61e01b883c8077 0x29340e280c90e69 0xacc01d80c70e0e 0x272064c4e50e66)) (q (w 0x2b7435481870572 0x3242cf85810e6a 0x1ccc16e86f10f76 0x1b0c38384e5036e) (w 0x1cec00f85330516 0x13b401d84dd018e 0x2e7c354403b8366 0x27639a873b0426))) (q (q (w 0x7c39984ab0aa5 0x180a04ec09d0076 0x1aa404e821f0fbe 0x27636182070426) (w 0x2a1a064c51b0315 0x61e3b984ab0672 0x1c1c0c38b9f0e69 0x14c429583750e76)) (q (w 0xe3c48b8508830f 0x1dcc25584d3033a 0x31c38381871036 0x27406487330a62) (w 0x62a064c01f0076 0x11dc32e41878ff6 0x19e439782a50216 0x20041f287950f4e)))) (q (q (q (w 0x80401085310746 0xec40d81c503fe 0x1aa404e8707003e 0x134a063c0c70192) (w 0x206c06381870956 0x7c01d809d0a62 0xd3c017401f8e0e 0xee54d87e30406)) (q (w 0x107c149850b1541 0xabc149409d856a 0x3260a682d6818f 0x6844e584ad03c1) (w 0x61e0e181c50ace 0x62e3af84710cc5 0x676373826b0da5 0x19ea0d1c2b10de5))) (q (q (w 0xd7417141ed92be 0x10a446c420984f6 0xd5c0e385088487 0x8040d383b6851b) (w 0x34c2de42b1838a 0xae61098adc8567 0x19c21f84af14d5 0xac40e2821100de)) (q (w 0x2b6056898e8673 0x5d21abc3fb01e9 0x122400040498092 0xd6628083a082eb) (w 0x2c421aec29b1185 0x52c321437d89da 0x68a1c7c67d0e7e 0x68e320867b0292))))) (q (q (q (q (w 0x108c30343938b6e 0x964119837c872b 0xe5e4b5867a84b3 0xeae000848b01b9) (w 0x1bdc33e84550c45 0x8cc13f837c877f 0x8cc009832886fb 0x2bcc04682c7054e)) (q (w 0x1412194c86f052e 0xdf419443c1838a 0xdf640484528653 0x1d1c39f851b0619) (w 0x64c0cd808d0026 0xca613b832904b6 0x2162041c48b0105 0xf5e107819304ee))) (q (q (w 0x9dc5478b4b10b1 0x15ea1f2c20f0326 0x20121fcc503068e 0x83c1658b9106a2) (w 0xf94245827b0f52 0xca41f243518652 0x3c0b480dc87cb 0xf5c1658b9104be)) (q (w 0x9ec3d4820f0326 0xca41b1835107ca 0x58e0b186dc86a3 0xaa21f2c0130cf5) (w 0xd5442642a991fe 0x2cf21aac32904ee 0x9dc0c287410552 0x187c02d86dd0b1e)))) (q (q (q (w 0xd4404683e506aa 0xd4404680130652 0x16e46485668027 0x6160bc821505c5) (w 0x21bc1b181710595 0x96412f42a98026 0xb2e13d833b04b3 0x9ec3e5849f0651)) (q (w 0x82615482cb0412 0x87458c89af0c79 0x1ca4395867707a6 0xca424384890e3e) (w 0x24f213dc2090552 0xca410e83631586 0x9ee154827b0466 0x2242154c4550119))) (q (q (w 0xe92014c029004e 0x184c33b40218042 0xca616a889a8597 0x4425982f303c1) (w 0x298a1a8c41b0677 0x96412d43559462 0xe960cc827f04b3 0x15b2025c04b06a1)) (q (w 0x50430a43518842 0xf960ac86550ce2 0x2ae220dc30508e5 0x5bc052441f8106) (w 0x10ae28e8b2a814b 0xeaa217c58f08c1 0xa1414343ab8912 0x114628d8852850f)))))))) (q (q (q (q (q (q (q (w 0x2a2239c03d09a5 0x52c15e40a98162 0xaf618185f08163 0x3c21a0c8b70681) (w 0x84c09240f182ce 0x59e3d187e4824b 0x8020c0c18109cd 0xf1c15e4477838a)) (q (w 0xee61dc8724857b 0x25e21e3c9af0c95 0x1cc5a9447b89c2 0x134e2c58712898f) (w 0x1fa26bc8610cd9 0x139e2c1827b042e 0x6b42b386ad0d01 0x14c428582770b3a))) (q (q (w 0x1a1423884e70a5e 0x1a0c25081710c9a 0x209404644e78026 0x3740c681930462) (w 0x9dc4b9825d04b6 0x70407f823300ba 0x5dc13d85a10536 0x4c24384e702f2)) (q (w 0x2345a583d682f3 0x8c613d81790a3a 0x1d6433084470ea9 0x1fdc1eb42778ff6) (w 0x5c411882770342 0x1464243838109ce 0x9ec0bc851d011a 0xeb42d040138026)))) (q (q (q (w 0x4c1b141798496 0x1d645bc867c8027 0x235423d42318cc2 0x4e10480128497) (w 0x125c24a84690695 0x164c320420987fe 0x27ec341427782ae 0x121c188867a84f7)) (q (w 0x55c342827b1062 0xd8e31784870cf6 0x19c21ebc69f0cd9 0x9ec1b183d70906) (w 0x19ec32681570d0a 0xc4420b862f090e 0x121c33d81570d0a 0x167c080838286c7))) (q (q (w 0x29ac42d82b087af 0x17844fc854308f7 0x122c28e808d16e6 0x71452e891489cf) (w 0x140628e808d0bc2 0x28fa26dc1a109b5 0x122c27385010956 0x17243d6838e89cf)) (q (w 0x1e8a280c73f027a 0x7fc11186c91076 0x7144fc823304f2 0x3f408486610bc2) (w 0x84c280838307ae 0x147404685c10b3e 0x1d6423485190e7e 0x122c24387570e7e))))) (q (q (q (q (w 0x12ac18e42798a32 0x1474046827907af 0x3f408484e684f3 0x1d6428084690706) (w 0x121c13c8b730e7e 0x146424585c10b3e 0xec213cc51d011a 0x14062d284e78426)) (q (w 0x122c28e808d04f2 0x140e162831084f3 0x122c5a285010119 0xa9c50f84948a03) (w 0x1bbc10b84690226 0x1c841d1872d03d2 0xa9c0db82dc8a0b 0x1bbc10b85310226))) (q (q (w 0x1414396872103d2 0x121c2e082790db2 0x2d5439645058916 0x1dc4153852b0a16) (w 0x14140e2821315ba 0x9e439087030b3e 0x141628084870916 0x140445f840f119d)) (q (w 0x145e2458505011a 0x140a0f2c50f03c9 0x794183872d0aba 0x12ac2fa85170a8e) (w 0x23431e88bf0296 0x1c8428085050002 0x122c2e082790e06 0x24143964279890e)))) (q (q (q (w 0x121c24587210832 0x284c1d187ff0833 0x296c3b981a70612 0x9e418e808d09ca) (w 0x142c1ec85470a9e 0xc54182848b01be 0x9e4119884a863b 0x4cc0aa450192fe)) (q (w 0x94c0794133827a 0x9ec34240f39186 0x1b4213dc62f0cf6 0xc34282c64b0182) (w 0xa74099827b01e6 0xa8a099c1270446 0x15b228bc32d10ae 0xc343a387650642))) (q (q (w 0x4cc10e82dd04c6 0x11ec04680010a2e 0xc9c06d84148267 0x4cc14b832d000a) (w 0x10644e1847b0002 0x142c18e80a90a02 0x20c243848b01be 0xfac182830304f2)) (q (w 0xfec2a789c112fe 0x1682099c3d90a8e 0x10660f9831d84f2 0x248c37941338266) (w 0x140633d87470dba 0x145e31a82730dcd 0x4f42db828f02ad 0x253c20788cc8a87)))))) (q (q (q (q (q (w 0x10fa15dc2bb0266 0x1d4a2a9c9950366 0x29c42db45559156 0x29c40d1457b827a) (w 0x11420d1c13d0af6 0x1c8439f86c500ca 0x1ddc36e44518cf6 0xcec1d285628af7)) (q (w 0x29522c0c66b118a 0x10442a689531642 0x1e40bf83a30056 0xaf41a281a90b6e) (w 0xcc18c857d08a2 0x2ec14383070872 0xaec04180070012 0x6ec04684870002))) (q (q (w 0x4cc19681cb0b02 0xce24581e509da 0x1ff42ed81910449 0x1532112c7b90bce) (w 0xc4a208c3db046e 0x102422882bd0a86 0xcc183894f0632 0x160420882250012)) (q (w 0x9e419681cb0376 0x122c0f282bb0266 0xce04684870002 0xd8c112c7ef1295) (w 0xb242fd81670ea6 0x10242078287057a 0x1344e18563079a 0xc1c04682bb0106)))) (q (q (q (w 0x2ec24581e5001a 0x121c00081330016 0xcc0e481c10376 0xf34112875282cf) (w 0x10e44f342258382 0xd8c112894f0633 0x4c45082c9026e 0x6ec0e4804102ce)) (q (w 0x2ec42b808d0106 0x13bc24380010016 0x4cc019800d060e 0x1552020c48b03ca) (w 0xd8c18c894f079a 0xb240e08137101e 0x215c041801311ea 0x121c000800b0176))) (q (q (w 0x4cc006830709de 0x10c1a3848b03ca 0x10e01980410a12 0x17c13c838901d9) (w 0xaf416d83a30916 0x13bc0468409081e 0x794099800d060e 0x10428483470916)) (q (w 0x6bc3cb40418066 0x253c21c857d082a 0x13bc02180db0082 0x14006800b060e) (w 0x4cc24380010066 0xce24581e50576 0x1c01f812f14a9 0x80c03b805702fe))))) (q (q (q (q (w 0xe8c2f7857b038e 0x68c1648a5d0352 0x22a4143857d1566 0xc1c2b184ef1012) (w 0x9e424386db009a 0xcc23d82130266 0x140201fc48b03ca 0x1ac11183490626)) (q (w 0x216400880d704fa 0x19ac24381c11052 0x80c23d80130bbe 0xcc109803f0326) (w 0x7a437640418916 0x1b5c33a870b0e3a 0x11ec01f80130082 0xce243848b0066))) (q (q (w 0x15ea01fc1a7126d 0x2c03b4041892e 0xcc20c4043800e 0x1dc404380428067) (w 0x2202026c2130402 0x1a0a041c3070bde 0x67435c408789ae 0x11459789bc81b7)) (q (w 0x1682087c2a5021e 0x5fc09c412f86f2 0xc3419041338176 0xfcc2b14137892e) (w 0x121c13b83628273 0x1bcc46d864082cf 0xabc599417f8d8a 0x1b64377863d033b)))) (q (q (q (w 0x13fc3b841a38d82 0xc720e3c52f0a62 0x27e442542258382 0x9e40548415014e) (w 0xc0c193801107b6 0x7c4041848b14ee 0x16bc01984ab05ea 0x8dc02040a98422)) (q (w 0x10ec1f983930a96 0x71c1d180a9082e 0x9e424381f10106 0xbd453b801107b6) (w 0x10610885af0066 0x64c27a81af0acd 0x216427f8a7e8107 0x84c17a819315e6))) (q (q (w 0x7fc0e282248153 0x151443d84148577 0x27e411242bd8446 0x26f419f8105057a) (w 0x13fc287804d0796 0x6b40ca852b0f2e 0xbd413c82bb031a 0x84c05481c708f2)) (q (w 0x10424580330956 0xe4c09b4041890e 0x13624382790002 0x1b143208a2d1065) (w 0x9e457d804d032b 0x409384ab011a 0x1360208033090e 0x6b40db85670591))))))) (q (q (q (w 0x224c06c86a48577 0x14ac16682c909fe 0x15ea06cc0330576 0x13fc3c482bb826e) (w 0xaea16dc3930a56 0xb6c0d681b70ace 0xcc13c804d01b2 0x121c02080010726)) (q (w 0xe4c56b82ba809b 0x188215dc1af0002 0xaec093839305b2 0x413c804d040e) (w 0x141a026c041090e 0x143c294878113e2 0x87c2be805f0872 0x9e42458207035e))) (q (w 0x239c276803305ea 0x17bc22b80ee80bf 0x17c4bc853104c6 0xbd413c8afb0c42) (w 0x13b4020808d0066 0x26c04d11ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(1,14794586003383372562438),(9,1581239),(11,106115422724249),(12,126457662619695),(13,16711803025),(15,14362787926),(16,1094477526070321287),(20,1094484123408851079),(22,15503999161),(23,963883583378350223),(25,16309305559),(27,14362001441),(28,954875284208885897),(29,579425762227426408184814108847),(30,15571148995),(31,12282372246),(32,1094503916497273007),(33,113259563843727),(35,96768768655499),(36,14027415695),(37,8965964399369407094918),(38,1094503916497272912),(39,972878135564640406),(45,73449143448122285372178464),(58,1116992773347090489),(60,113261375783055),(61,117659959230615),(63,11677941839),(64,33550089823267360696696854),(65,1094503914618151087),(66,100617059246230),(67,1116998272918429726),(69,13892968583),(70,1425454),(76,7563957791726800871560),(78,581892873830254776139332689946),(79,13825433678),(82,8301958157414907936913),(84,129207851475119),(86,98416760938639),(88,495449291163426841),(91,127008761307311),(94,65289816507427531120648328),(99,4612235493320014774298),(100,292766964349394961),(101,13825327182),(102,16711876816),(107,64986920965243517535568010),(108,73450914479682851538657456),(109,9150449853955188408377),(111,1062978719843991756),(112,68724979916829),(118,14429306958),(119,9664577552),(120,4462667441652123926058495919726737),(121,6714970657990520463382),(127,9664684048),(129,10469466139),(130,12214714422),(135,58639802135330034694717586),(136,12483526811),(137,8965680623106604359711),(138,15503999171),(139,20771641887983721694916443267217678383),(140,2535600812171767983805587358212125),(143,436899746691670033),(144,113812809580711),(146,1040455773099507887),(147,1116998272919207993),(148,70729244411554711910735901),(151,128653061898264),(152,68010194857576208979402897),(153,37222846537035059841825525269718499468),(154,16711876791),(155,9150269668182947659808),(156,16645005529),(157,302090618255774996808273018911),(169,85772108693537),(170,105563586494497),(171,85772108308513),(172,85771571175457),(173,1008912432088178718),(174,123158188490785),(176,1008911879848984609),(177,8264979100320919945266),(178,37783433368469535524880410),(179,118207970213921),(182,1094496219781619895),(185,106115221364881),(186,13892960409),(188,136355147006072),(190,117659959230487),(191,67706930267882239759351839),(192,123617277192009961124978720),(193,15033393248),(194,1013416031379906705),(195,73449143452635238231269527),(196,544988887064821782),(197,128653330301021),(199,10470252679),(202,569520124632472788441334407199),(206,4611978784842451247129),(209,510089331487926709582232666143),(222,127557241938065),(223,4612203964823819771933),(224,1523835),(227,1058470720961904815),(234,12953321625),(235,1053968771004186710),(237,128656685875247),(238,517967839056322615),(239,824242854582894622),(240,1094498968359362743),(242,129207784554701),(244,8965680623106939904031),(245,7718166575),(246,8264573738418621046834),(247,15503843473),(248,129206375022737),(249,1917051),(251,119309226336310),(258,75264155495503779039248444),(260,684600475513389088),(261,9150512907648506642489),(274,16309215418),(276,9003105611335123452051),(277,4021867631414115401762),(278,11289920813158069854226),(279,11289920815357093109778),(280,1035913683047768114),(286,65289853400915678606860424),(288,4611978784841914384415),(289,544983388365709337),(291,12885909568),(292,4612235508163824492576),(293,136904701313200),(295,73449401725068867697614982),(300,1121499123901980838),(306,69823804402924402805981206),(307,58639802121816479986286624),(311,292766414929133593),(312,563003285641093137),(314,7084207325725359611937),(315,1008892088638775327),(316,16309215343),(317,1117015863091003422),(323,16711696577),(326,1058470171138973835),(327,106115422748829),(333,1982587),(336,1917038),(340,783662073317154833),(342,73449401725068868234485894),(344,129205167054990),(345,824242854582894678),(347,83569393803297),(348,1058452577677959343),(350,601707473602919766432713990182),(352,113812004266123),(353,133603213631638),(354,9150512885652569923662),(357,927825091357057057),(360,8633940968207362293786),(367,128658364301513),(380,14794739153262386675778),(381,128658364440777),(382,1117025762320228430),(390,1024110),(392,68725987016736),(393,9150512885655724105760),(394,133606435250206),(395,8744815164959368052930),(396,9187523502032098443447),(397,102260353384506),(400,1116976278793887833),(401,1035945575865450695),(402,963883583378350214),(404,601696894099779800572937633818),(405,1035945575865442438),(410,106114617524359),(412,1090000314990715025),(413,8965959893568273334406),(416,1121526063950364881),(417,1094503917571219657),(420,123155504037921),(421,963853891463290969),(423,127007620407462),(424,544999333096513592),(425,100617059221646),(426,1013426478082703536),(427,74054676404190571306074248),(428,71637525718743957326094478),(430,16240992303),(434,69823804974949733793915014),(435,128658296487983),(437,133054799429728),(438,1008906376451637281),(440,13624279181),(441,128655074910262),(444,128653062004760),(445,8486186877131357364311),(446,8265118743802991214744),(447,100611824025647),(449,36876333112330300040675354),(455,1035951069798907937),(457,123158188458017),(458,5608458770086332391440),(459,15033147422),(466,136901748514951),(467,8121000024),(469,932340790511943814),(470,1117021364273741935),(471,1058470170803527819),(472,15705366704),(473,954878033860771985),(474,15705366721),(475,1058448728514674830),(476,1058474020705149137),(479,8486367044206531674159),(480,1062978719843836079),(482,96768768532615),(483,5608368711287790256159),(488,128656685891695),(491,133606435250351),(494,117661972979858),(495,133055269986450),(497,8523413689380864647334),(498,105563586428961),(499,113811198918795),(501,133605831155925),(502,100617059385494),(503,16443654355),(506,127008761110705),(508,8707921672956543459357),(524,16309371095),(525,129208187363533),(527,134156727894237),(530,522480784532529207),(533,355825057190502431),(534,16711876761),(535,45084943278111),(536,869297544165040273),(539,101709188038688),(540,1121515618656944322),(542,8597119583838905966732),(543,127005405601962),(544,977399330331181209),(545,1044962121035997319),(547,563013181178634269),(550,100062068449334),(554,292766964282286097),(555,292764765259030545),(560,549484239482478623),(566,2515318406800537372743199611224130),(569,8560329705974331482318),(570,136905439715529),(571,1058448728581857422),(572,1008923428546789520),(573,1058470171071963311),(577,16711876801),(578,133605831188693),(584,96218677125262),(595,16376553667),(596,563016481592795165),(598,15705358563),(599,16242229475),(600,16242262243),(601,124804368777350),(602,9150593984536695742522),(603,55313890766043988045119539),(604,14361845782),(608,36876480749339332015874098),(610,896276805966422114),(611,113811266068615),(613,103366643761299),(615,12953460782),(616,4766938253770728806273945974562991),(617,15705071739),(621,1040455772025577647),(623,197919140266056),(627,15705366703),(629,8634040080387332194393),(636,117660630597718),(641,74961001559281246514298912),(642,819738703386894359),(646,12282175623),(651,9150422813657874776121),(655,1053967119858139311),(658,8670911078028834889870),(659,8597223194671170576526),(662,128105386918038),(666,14905523218638552064018),(667,4501532538369625972762),(669,1067421837338042397),(670,63779392643122),(672,1040432681274704047),(676,1089999768120082543),(681,127008761045162),(683,1053968771004096598),(684,124809670983889),(685,1035951073422860384),(691,1094477526137757862),(692,126457662636143),(699,1008923972597653593),(701,123157785460832),(710,1053968767111782428),(721,14351864145614343323654),(722,128658297176175),(724,282280554242613596177798807570),(725,37783433386478436140671007),(726,1842027226665943074),(730,3318037),(731,105563317608481),(732,102816619348115),(735,837749804301860987),(736,133604488110110),(737,3186995),(739,1008919579114192929),(740,1035933474257379361),(741,16242262139),(742,1053968769527701568),(743,8634112134683976319087),(744,4612212992916010278944),(747,14942313105852063088706),(748,15052993570294320398402),(749,80273610948638),(750,517962341498150943),(751,12282355851),(752,1035941176476033082),(753,1117015867252736089),(755,1035908187906162790),(756,1116972981198831736),(757,69521130762151807494389782),(759,116562259886225),(763,128658296397854),(764,657604719695413264),(765,4543804506497560939118584090755216),(766,133605830647955),(767,1040455772629557383),(768,391858252256043039),(769,463901001410535438),(770,8929061901822569136274),(774,70729798237272470224715911),(775,616564265157791339876579729574),(780,8486380534663442202703),(784,12885803072),(792,63227824889878),(807,9187523495984113320089),(811,101716570980494),(815,1053965471932342368),(831,1053965470992777249),(835,436896998114123801),(837,833229156942012438),(843,9150404799259365212192),(850,1022419930287661190),(851,8560158513656979226684),(853,2398324453402418028561),(855,517962341497954329),(856,806210857443991574),(858,129207784562893),(859,68727262158908),(877,133603750527158),(890,136903694753952),(934,927827290380312637),(941,878307482668359705),(947,121510599205058),(948,4058576456033222516753),(950,4058747620858488348719),(951,9150621011629736509529),(952,128104917229738),(953,1094503917638443206),(955,901179),(956,16711688225),(957,12282380438),(958,544971292731129894),(959,15839617219),(961,544755278406032920444406988938),(962,1053955575388168256),(963,114905475416096),(964,1094478076094898346),(965,136902151102624),(966,8634116660276856488111),(967,837722861367410721),(968,8634116660276856479889),(969,963883580424872014),(970,8965991420966902775942),(971,8560325194677115814022),(972,562985691509096480),(973,4612122903329330626591),(975,1044962122311065775),(976,75263971064079190686351406),(977,1035941176878686272),(978,106115221545120),(979,963850593868234838),(981,873801142584434822),(982,106114617442457),(983,80273610948732),(984,864771402066083904),(985,1008886590141939808),(986,837749804301860922),(987,927847086018904097),(988,819735405792378934),(990,1040432131183337622),(991,14429905049),(992,9150593972441799458873),(993,127007083323537),(994,128658297176186),(995,14315123807345938333762),(996,563008781253206045),(997,136903694680231),(998,1035951073422950496),(999,50583038287903),(1000,1058448728581857446),(1001,1062978718233223343),(1002,106115490054319),(1003,1040456322452422823),(1004,873798944970449034),(1005,864776898683871263),(1006,128657893843040),(1008,15503769766),(1009,15503769775),(1011,16711876785),(1012,1044962120432017583),(1013,126457662529566),(1014,128656685785118),(1015,85766269542459),(1016,8389550190),(1017,1053928081825734717),(1018,927847088032440384),(1020,8560329705974331457736),(1021,1035945575864721494),(1025,136904701427887),(1027,842274297670213779),(1028,14564270256),(1029,941312800562167878),(1030,1053965469784858720),(1031,15033663581),(1032,5313099192975042543646),(1033,562985691307573277),(1034,562985691509047322),(1035,544999332425170969),(1036,517946946456313882),(1037,15705374896),(1038,15704989872),(1039,544999333096251417),(1041,1089973376687415471),(1045,117657945956491),(1046,128101225758776),(1047,136347294523422),(1050,752161617823416390),(1052,128657893736544),(1056,16712040593),(1057,103908211359776),(1059,8523413684425008275478),(1061,1523822),(1062,106115355836572),(1063,544999332425162777),(1064,116562259992770),(1066,1067421839351578684),(1067,129207784136843),(1071,1121502972125511855),(1073,4501523521823851372599),(1074,128656685883470),(1075,252231819058208793),(1076,544965794837291033),(1077,133054799429718),(1078,11745443982),(1080,106664977424559),(1081,103908211294240),(1082,927808051544481870),(1083,128101225529400),(1086,1933520),(1087,1121520016837673154),(1089,1089984367709536303),(1090,8670811988390866698375),(1091,1121529363693240532),(1092,1094477526070108243),(1093,8965919329280017539098),(1094,684627416971264024),(1095,123709286916290),(1096,1094477526070509718),(1097,1094477526070542490),(1098,1103450636370542652),(1099,977398780709625990),(1100,16712106200),(1102,436896997308817433),(1103,1099011915513651410),(1104,1008911881928704047),(1105,16712106192),(1106,15839592641),(1107,136904701509808),(1108,136902889455769),(1110,1013429226861772953),(1111,16711950489),(1112,7674390518600959262745),(1113,549489737040388125),(1114,136905574064337),(1116,136904701427878),(1117,436896997308620825),(1118,1450030),(1119,126457662529583),(1120,544988887064920134),(1121,8187928623),(1123,71032952214041143761485966),(1125,1099011914909532372),(1129,8188125263),(1130,16711999683),(1131,1053965465556934752),(1134,1121529363626172632),(1135,563017030140837962),(1136,12953264273),(1137,73450914556265487358607560),(1139,136905506873557),(1140,396364600662482975),(1142,1049399193229869126),(1143,63228093325386),(1144,7896134288640320413774),(1145,127005875183763),(1147,15436046438),(1148,8560284662281073656002),(1149,127008761127095),(1150,71031550081329405268262944),(1152,8966176092743968186543),(1153,7600761162795520892959),(1155,74960263522864218580918294),(1156,129756265054353),(1157,71031550081268931524673568),(1158,71031550081268931524558865),(1160,15503581354),(1161,8389509179),(1164,106114684551321),(1165,129208119943343),(1166,62870636662092568835793031),(1167,68727194738717),(1168,436899747295928345),(1170,128106058088608),(1171,869297544232296608),(1172,109413756493959),(1174,396364600662286361),(1175,8929233021562488823895),(1177,517970587902730319),(1178,2515308503280075497729613917339700),(1180,136904701657304),(1181,68725986951200),(1184,963883578142933039),(1189,549472143847800863),(1195,16712040656),(1198,563003285641371677),(1199,391843957598208031),(1204,544971293066526745),(1206,9150449805020545679392),(1209,101167352135815),(1210,8389451855),(1212,1121523863584702640),(1213,106114617417881),(1215,133605831123122),(1217,876623),(1218,8188158031),(1219,15839584449),(1220,66497229585940075653529739),(1224,1121529913382019285),(1226,127558852821167),(1227,1040432681274515591),(1233,136903694680181),(1234,8929066404873044705419),(1236,66498742345056558871937164),(1237,7674638236925255450684),(1238,873796744135131270),(1239,544983389170819097),(1243,563016481592844317),(1245,7718395983),(1246,7158129430352400441490),(1247,942190),(1251,106115489857681),(1252,869296994476359836),(1255,9150679564477508780242),(1260,127008761258150),(1262,544988885588344857),(1267,136904768684215),(1268,128655075270710),(1269,1094478076094898330),(1270,1053955574717079606),(1271,1094503917571219669),(1274,1982574),(1276,1058448728716075162),(1277,563016480384614425),(1279,436896997979717657),(1280,16643981422),(1281,4612231017210392879133),(1282,563016478237302816),(1284,1013431425616593053),(1287,544971292261220377),(1288,8633913992245169733770),(1289,15503851696),(1290,1094498968627724434),(1291,136904701509807),(1292,9187537022178238865602),(1293,96218408689806),(1294,1040432681274695830),(1297,8670987639222433071242),(1298,1040455773166624934),(1300,8523413693231168536719),(1301,13960159408),(1309,136905037054153),(1313,7896161342680993431751),(1314,123158188392481),(1317,8929021365024385925136),(1318,7158183480145401471146),(1320,136355751149746),(1323,1094503917571063974),(1324,8486466149785069477952),(1325,1094503917638443174),(1326,12416573610),(1329,1044958822836748464),(1330,73146875099735434166681735),(1332,1116946039740563486),(1333,8670987641421523443850),(1334,1058470170803527855),(1335,129205167136943),(1337,1044937929699745958),(1339,11745239175),(1341,936845490254913676),(1344,1007646),(1345,1053944579198673062),(1346,128655344214191),(1349,1089999766509469807),(1350,15772287181),(1351,1089973376754573487),(1352,96768767647783),(1354,15637799054),(1355,16712024240),(1356,8560298174177856389209),(1358,58639839069350577686372486),(1359,53332219781149),(1361,864744460675186720),(1362,1008925627905581208),(1364,927820696397815889),(1365,96768768458791),(1366,114912791191690),(1367,1035941172315086919),(1368,101167351849095),(1369,16711811248),(1371,1040432130981437511),(1374,549502382296875034),(1375,963836848563445846),(1378,85772310077578),(1380,932333644021956752),(1382,968375087236792473),(1383,1058473471016042667),(1384,936845487637200952),(1385,1117026313418793143),(1386,9150679563924799946935),(1387,1094477526137757873),(1390,8670843516337842946223),(1392,1094477526137757831),(1393,544998782669103126),(1394,136904701575352),(1396,11745444006),(1398,842274297670353043),(1401,12282355882),(1402,4612231017210057261081),(1403,1040432681274720431),(1404,15100133406),(1405,901150),(1407,9150148073741452017694),(1408,127006546452650),(1409,129205167055014),(1410,544988887400505376),(1411,62679277158430),(1412,133606165790750),(1413,127001244287006),(1416,136905439903928),(1419,1013416031379914905),(1420,123708011577497),(1423,963870386016215063),(1424,66498447197151379519078544),(1426,127557241798801),(1430,391843957598109727),(1433,292766964819157017),(1437,8188125231),(1438,1035951067785592879),(1442,128656685785135),(1443,136347495702621),(1444,1035911484024561697),(1445,16644989123),(1446,1099011913835569335),(1447,463918595744325646),(1448,119305401016352),(1454,4464404830053214715921),(1457,1058470169058599051),(1463,126452159692847),(1464,136904701657263),(1465,1121529913650503855),(1466,4612230989720387510304),(1467,1053959967998656591),(1469,129757473013905),(1471,16711876792),(1474,74961665921305922241306656),(1484,1008923976020402319),(1488,8965982413767916617882),(1496,11677851755),(1498,136902218285232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b44ab850f0631 0x2aa4157851680bf 0x2b5c2bd82d905ae 0x410381af043e) (w 0x3643c4884a8577 0x9e424584ff0576 0x121c45080010726 0xe8c02f8041011a)) (q (w 0x17e01982f5009a 0x3cc1118843053d 0x366243839301da 0x1bfa076c5030e59) (w 0x23dc35d86fd022e 0x3b414588c301b2 0x9ec2458127032a 0x105206cc4870726))) (q (q (w 0xc4420b876f098a 0x212c06c80bf0a0a 0x9ec183819507b2 0x137427684ef024e) (w 0x129417a82790a66 0xe4c04684ab09e6 0x13fc24380410002 0x21f402f850f0066)) (q (w 0x65206cc04d0746 0xe4c093827b0626 0x3b421c857c81db 0x36429881af043e) (w 0xe8c43e850f00be 0x12ac17a848b009a 0x104000808d0066 0xfc1d84041890e)))) (q (q (q (w 0x1360198041095a 0x66c02684130fc1 0x1360198041095a 0x1cb202fc4970e41) (w 0x87c40840d988d2 0x19ec1d8839701db 0x12b427380010726 0x3ce24380410066)) (q (w 0x1034572831302fd 0x6bc0d3821f09b2 0x139424583b1040e 0x13407984870726) (w 0xcc25684e70002 0x17a079c4870082 0xe8c2f788e7058a 0x115c30d821f0a62))) (q (q (w 0x1b04377863d04d2 0xe4c07986770e42 0x13942738001011a 0x122c02084ad009a) (w 0x10601982f5090e 0xb8c15381b70d4d 0xe5c09e858305c2 0x874243827b0d0a)) (q (w 0x10401982f5050e 0x1041638224809b 0x3ce42a887c80bf 0x203c24985830641) (w 0xa1c02f81670b42 0x9e4020803305ea 0x9e42d08183090e 0x4dc0ca405f890e))))) (q (q (q (q (w 0x13fc1d181ff011a 0x6a40db88a50a62 0xb8416e813d04c6 0x87413c848700be) (w 0xbd414384190956 0x13402080130066 0x110415e8104809b 0x43c0c687970a1e)) (q (w 0x1dc40ff83350fa6 0xac40e280490086 0x25ec0e38479109a 0x13400088e10506) (w 0x122c10e84190956 0xcc17a8279090e 0x1bca019c0410026 0xafc3744041833a))) (q (q (w 0x1d5a024c7ef0ca6 0xa6a026c72b0a32 0x7ec3eb405f8066 0x1b24067867c821f) (w 0xfc43b388f8822f 0x13e4009801e826f 0x5fe02482d482cf 0x65609e87ad1489)) (q (w 0x1a0a0cec2131565 0x2b340fdc62f04e6 0x6541a4422584c6 0x9e63f685a0832b) (w 0xaee340846315fd 0x4c415ec47d06a9 0x26601a83c90132 0x19d4270813713cd)))) (q (q (q (w 0x138409b88dc85b7 0x4c5018670826f 0xc4e34186850c9a 0xf7218cc2130a81) (w 0x2d340b68233044a 0x1f242a7866f0452 0x98c18c808d0b32 0x1a143268671057e)) (q (w 0xc4c3408b09062a 0x19d45048a8105b6 0x5620b6c01308c6 0xb54285820716f6) (w 0xafc0acc59b05a6 0x2a04342864d0ce2 0x4c23186751412 0x814043416d82da))) (q (q (w 0xb3c15f815904c6 0x19343428a8108c6 0x21e0b686751412 0x21c33883150769) (w 0x21c09b82ba810f 0x2be20acc6750d0a 0x85c04687f10a3a 0x20b4298420585c2)) (q (w 0x213c243801e844b 0x19c410281770c5e 0x20bc0ac82a7057e 0x21c34081370d06) (w 0x1934342816d0cda 0x1682043c6751412 0x12240438a810fd6 0x19f44598660810f)))))) (q (q (q (q (q (w 0x2b414f41378b3e 0x40c32940ad8546 0x50c37641038202 0xec29841598cb2) (w 0x23427289950426 0x4c201dcb450b4a 0x87450941318792 0x81610d861082db)) (q (w 0x168210dc385080d 0x16fc2d042298b82 0xbe01784d88547 0xaee35d814d0c21) (w 0x3d41fe80ab07bd 0x134c2d040f58172 0x159c0db84d8859f 0x116420342d38336))) (q (q (w 0x116430042db8856 0xb2c3774313871a 0xc5614089968597 0x71417a82f10a11) (w 0x229a190c8fd063b 0x60412a4327899e 0xcb646a8b4a8303 0x1db20f6c1ed0d89)) (q (w 0x1e142d043358a36 0xd8e52c838c86ab 0x1cc1c4c7a30c41 0xf2e3ca89f88763) (w 0x1e8c37c834d06c5 0xaec336434d8702 0x27bc1a183068577 0xd8e00580ba8687)))) (q (q (q (w 0x286a1ecc4e10885 0x8fc12d43db833e 0x4c1c9423f84b2 0x4c24488a087bb) (w 0xfce109820287e3 0x1ec4204c19f00e6 0xfc4046440f8026 0x1cc442440f881e)) (q (w 0x1cc32b8ae08823 0xafc3304413833e 0x11a43ac44158eb2 0x1d5c39f84210926) (w 0x10e60098a448833 0x106628d84190e65 0xc7c2ff82d30961 0xb4e0f9808d06ce))) (q (q (w 0x16842a486310aad 0x2fc2f181f315c2 0x80c1a98207086e 0x12c21b3c50d033e) (w 0x1cc1b385ff0826 0x1c20783a505a6 0xb4e2448439000a 0x16a1b3c4e50885)) (q (w 0x6645678789054e 0x6bc0038233142a 0x122421c82d315c2 0x16e0028007081e) (w 0x1d5433e86af0c85 0x178c14d8b3b0e66 0x2b840db805a8827 0x41b383a50826))))) (q (q (q (q (w 0x12241698411011a 0xa403688c680b7 0x285425681b70776 0x16c0038ae10466) (w 0xb4e05886828053 0x1d8432486af0d05 0x52434143678e72 0x172420c44118c92)) (q (w 0x4c4fa851b0e7e 0x7bc2448029011a 0x16c03683db00b6 0x124c0b14029874a) (w 0xfca024c80f0092 0x1024000405b833e 0x58e0038a6480db 0x12211fc007047d))) (q (q (w 0xdbc16484810266 0x21f41b884170aba 0x8fc00d81351146 0x2ac411183a10332) (w 0xa400989731252 0xf740028007081e 0x122c13f848900da 0x108c59d86428093)) (q (w 0x4ce0e08b3d02ce 0x4cc24b81c11679 0x1024036808d07ba 0x1241d1848b0052) (w 0x1832024c48907b2 0x2a40e5406d800a 0xcc01481c08153 0x2ac16141338536)))) (q (q (q (w 0x72e11981e1142a 0x19220f0c0a70b71 0x167c39c874505a6 0xdbe2c1864a847f) (w 0xdbc4b48841047d 0xfc4540876901fe 0x6ec27f808d0726 0x224c4fc80d1054e)) (q (w 0x4c0f082c313d6 0x8cc0f984890b3e 0xeaa0f0c0330396 0x7cc0f082c30106) (w 0x20e0e0829b0266 0x2872099c48702b9 0x34c0b140d581aa 0x78623785d882c7))) (q (q (w 0x11da11fc37b0e7d 0x241c31a4371842e 0x13dc24a874086f7 0x404297845f0746) (w 0x16842cd858d0a16 0xa9c0ad880f0b06 0x5a41da81b70faa 0x56e40d8919027a)) (q (w 0x206c16381b70fa9 0x26aa0adc15b02f6 0x1f541538a950112 0x56c218880f103a) (w 0x2262c1881b124a 0x1ca20adc1bf0ccd 0x2c5c000416986ba 0x1d520dfc283043a))))))) (q (q (q (q (q (q (w 0x2b244fa851b03de 0x21aa0f7c6b3037e 0x1d8c188835d925e 0x4f40f781710e86) (w 0x2a7a0f7c28f037e 0x1994340874306ba 0x220c24481bf03de 0x1ca20dfc6b30536)) (q (w 0x1ddc0f7c51d0912 0x6fe35981bf0dca 0x146c0de84e50ea9 0x122c32387370162) (w 0x6fc3a186b30002 0x1d8a0dec6810e52 0x122c39b892f04e2 0x6f431387290002))) (q (q (w 0x230c34081bf0e86 0x1bea0dec29b0d66 0x1d8a0dec1bd1242 0xd740de81bf88d2) (w 0x1acc4418647091e 0x24ec3b141bd8536 0x5a40de836a84e3 0x7bc35941698d66)) (q (w 0x4ac07d41bd93ea 0x5a40de800083df 0x22610b808882d3 0x71425880b71515) (w 0x10cc2e841bd82d2 0x191c0b88743103e 0xa1414182e10ec2 0x199400987d50d9a)))) (q (q (q (w 0xa9c15782b50df6 0xa3e2c281690526 0xa3a063c0c70df5 0x31e2c280c7043a) (w 0x1d8a147c21302d1 0x292c48c40c7818e 0x5440a786470df6 0x53e0b4813d0296)) (q (w 0x5a40e281bd0a91 0x12bc5368548837b 0x6f4100843f073a 0x42437289f502d2) (w 0x71421f8754837b 0x6f43948a8b0a32 0x27d40b481090dca 0x24442728ace837b))) (q (q (w 0xa3c0de4293824a 0x8041ce8508837b 0x71406386e486bb 0xa3c1ae80c78376) (w 0x1ca42448743029e 0x1d5425785490a32 0xdae0de89f502d2 0x53c0de80c702d1)) (q (w 0x43a063c4890e86 0x8040ff835d0732 0x31e1b58169018e 0x1194233832f08d9) (w 0x2c1420284970622 0x14c43b084dd0842 0x43e0a78715114e 0x33c08783a304e1))))) (q (q (q (q (w 0x12c41f181a10d9a 0x1d0c39b814f018e 0xdac0b484890916 0x53c0df8382818f) (w 0x31c39481bd0b3e 0xa4c545410f93ea 0x43c3a1848702d2 0xa3c4fa80c706d6)) (q (w 0x43e1098292818f 0x1362063c0c70d01 0x1dc20a7c1b3034e 0x297457b41698a46) (w 0x6cc0db8540837b 0x246c41181a114b6 0x11c05488fa837f 0x246c0df854103fe))) (q (q (w 0x2a600986a10342 0x2a40d081f91505 0x1e820dfc0130d42 0x2a425884bb049a) (w 0x62437941f98026 0xd5451286f10912 0x2fc0fc81898dfa 0x6fc508800b0c0a)) (q (w 0x136c18485cb0342 0x4c35080a90962 0x2a741fa83c4837f 0x6fc14b829d0a5a) (w 0x12c43cf81a10dda 0x6fe00986a10152 0x1ef405f85cb0311 0x12c426d8309037e)))) (q (q (q (w 0x4c35081a10152 0x12c42a9418983f2 0x4c35081890152 0x15bc55b84048313) (w 0x18dc13f86fd0852 0x1bc405f80d104c6 0x8d401987bd15ee 0x1a8403980710f62)) (q (w 0x1da038c1890026 0x6dc3f480230bbe 0xc6400980710d42 0x6841f980130d42) (w 0x1a82038c0130d42 0x62603880130432 0x80c03787850541 0x68405480710312))) (q (q (w 0x31a038c0130d42 0x85c40d40a98fe2 0x14a427e84d48313 0x7e652b80c6837f) (w 0x80623284670f8d 0x31a138c2b70c81 0x2c433641138226 0xa5e52880c6851f)) (q (w 0x1c0a14ec54d018d 0xf438742b78912 0xd764d1842486ab 0x31a1b5c21d1631) (w 0x5f431843a18066 0xf6610b89268757 0x1bf41edc8730995 0xf760ff8207042e)))))) (q (q (q (q (q (w 0x199c0a284890e89 0x105c07b85e2828b 0xf7454f8a5d0356 0x29c24584890e8a) (w 0x199c34181450146 0x81c1ed40a78216 0x7fc10786fd029a 0x1a0c1f380730bd2)) (q (w 0x516436806f0c52 0x95c067848b0e71 0x63434182a50446 0x21b403985e9014e) (w 0x5140c986cf07ce 0x33c0198738814f 0x1a0c152822304ae 0x2ba4449818d0d9e))) (q (q (w 0x29c02689f4828b 0xb3456e4145828a 0x2e1212bc7190432 0x1d943a2813d0066) (w 0x614171833902e6 0x71412b821514ba 0x714488814482e7 0x51414c82b8828b)) (q (w 0x32437e41858e32 0x1ac3d581728193 0x322035c1450e32 0x10c4de8207042e) (w 0x29c38c806b0c52 0x7140c2829f054e 0x5e4035c1450d06 0x1f8c3ab40c9873e)))) (q (q (q (w 0x7cc06485a10a26 0x1bfa035c06b0eba 0x121409840c99226 0x1fe429781f1062e) (w 0x1fd425587c30432 0xf2424487850f46 0x5541f281330192 0x31a064c6ed02ba)) (q (w 0x32432a86ff123e 0x4ce48186ee8193 0x11c454083c901e5 0x5743268685057e) (w 0x12ac0f240f387ca 0x50c1868668828b 0x1214183417381e6 0x1f0c25581450262))) (q (q (w 0x146404686630cc2 0x4cc0b9851d0a2a 0x3cc0ac81430912 0x3ce1f2815502ba) (w 0x1e143d189010fe9 0x160c2d081338912 0x19c406486d30fb6 0x37a064c15d01e6)) (q (w 0x4cc25586d30a76 0x11c4244830d0f46 0x40423882d10dfe 0x19c424486ef0dfe) (w 0x1bf4216863681bf 0x2a7c20b84210846 0x1bcc37886550ce2 0x195406f80f38066))))) (q (q (q (q (w 0x238c18b83f881bf 0x4cc3d186d30956 0x12243768033061a 0x1bfc23881290dfe) (w 0xc1407984890dde 0x19c432a80df0602 0x3ce5bb871e81bf 0x166c16b81d90455)) (q (w 0x62c080811b0492 0x145434a86630fe6 0x11c408081648253 0x5163a6865b0e4e) (w 0xd6c15083d10252 0x7cc24480df0192 0x5160a283d082ab 0x1c4433182f70231))) (q (q (w 0x1454094874b0d2a 0xc1c4c883ad028a 0x16941e8832d05f6 0x12240aa82a103e6) (w 0x7cc11480c901be 0x170457d41198912 0x21c434441298912 0x9ac0ec83690456)) (q (w 0x281408d859b04c6 0x23415f881305ae 0x13cc18688bf009a 0x46e23881010b06) (w 0x46a0a2c8350acd 0x46424480df0192 0x198208dcb4b0252 0x46c0aac65b12ea)))) (q (q (q (w 0x8cc2f0411b8912 0x4dc1a3888b013a 0x27623885830a32 0x234381821310bd) (w 0xafc18688bf013a 0x46424480df02aa 0x22bc321409d8236 0x146420a86c91666)) (q (w 0x4a406f811b061a 0x9ac1348434826f 0xc19888fd0bca 0x1840318387011a) (w 0x11641ea83cf00ca 0x16840e084070626 0x1b4455780cf11d2 0x1a6c38e871b0ad2))) (q (q (w 0x123c06f80c9026e 0x7c09481190912 0x22bc31e40038066 0x1cb4360811b1666) (w 0x122406f80030e9a 0x2e8408140038252 0x186001812901fa 0xb0c02582a70651)) (q (w 0x63c252814504c6 0x3245d082330396 0x122455787590ad2 0xc030809d0e76) (w 0x2742b4884b0066 0xe03080030912 0x230c39682410db1 0x69c50940618382)))))))) (q (q (q (q (q (q (q (w 0xcc2728a5b08e6 0x46400184ab0912 0xf3444a889e8007 0xce080858308ba) (w 0x18da031c19d0119 0x2e64000409d84e2 0x188c0a686f68207 0x46e24e842c8233)) (q (w 0x1c0c3bf86190e25 0x122444784e10a42 0x4a624e88870746 0xa6c06383d30a71) (w 0x2c841b18056826f 0x298a02bc9a906ee 0x28520a2c1af001e 0x121c3c182990ab2))) (q (q (w 0x298a0aac4a10936 0x2ec0aa4159801a 0x15c1648159028a 0x1bd4001849b0236) (w 0x15cc1e481af0942 0xef424e88b50aba 0x6dc0d7881a80af 0x121c09481668177)) (q (w 0x64046412980ae 0xc9402384d9028b 0x55624384890022 0x288c015817f0761) (w 0x121c24484af0646 0x129409b402b800a 0x14556802b005a 0x54c08880b302aa)))) (q (q (q (w 0xfec03d823b1642 0x279c54b854f07de 0x6a40d781b51132 0xbfc18282c9036e) (w 0x121c24481670252 0x46c24e84a10936 0x15c23a829b04c6 0x19dc22b861a8057)) (q (w 0x2342d087f50a3a 0x6dc0d481af14e6 0x15c14d82630912 0x128424e86f50056) (w 0xae24e8b7f0792 0xb630581490c0d 0xb40af814d0c5d 0xee428c8354805b))) (q (q (w 0x1b5c4c187130eee 0x156444784890e06 0x2ce087808c80af 0x212c28e87eb0fda) (w 0x44624484870cee 0x1e8c36482271029 0x84c01d82e30526 0x23428c84870912)) (q (w 0x190a08dc0c70a3a 0x3d408b804d15c6 0x84c0da8a850526 0x127424d855f0236) (w 0x122402b802b0942 0x23428c81110212 0x121c0b380c70a3a 0x33c10d8abc81eb))))) (q (q (q (q (w 0xf4c08484a90ca2 0x46c0ad86ce8237 0x59c01580c701ea 0x3d608881c1090e) (w 0x128400182171391 0x4a60a68b748237 0x4de24384890075 0xb8c36481290f45)) (q (w 0x121c2448213021e 0x128428e808d0a32 0x25fa094c111026e 0x80c27f80430472) (w 0x6dc0d48a5d0a56 0x10e24480570426 0x54e25583b911c5 0x54c02681290c45))) (q (q (w 0x23407a81370086 0xac243851d0a32 0x3d624480570606 0x68c05c82c91641) (w 0x23402187a5060a 0x126c2438153117e 0x122402b83030942 0x121c244803b0222)) (q (w 0x2d1401988be8087 0x196c0468471056a 0x44407a80430236 0x2e459040338912) (w 0x31c17e84248087 0xac07a86c10066 0xce244848702ce 0x89c0ee84a504c9)))) (q (q (q (w 0x54c06780c707a6 0xcc2b486d107a2 0x15c181848702ce 0x1b8a019c1110912) (w 0x147428a808d021e 0x122424386d90bc2 0x1224243810e81eb 0x4a628e808d0237)) (q (w 0x5563cc826310e1 0x4a431187a3029a 0x444244805705fe 0x146407a80330026) (w 0x122401d851d011a 0x5540464129890e 0x4a43db86ef0482 0x444244805705fe))) (q (q (w 0xce07a80330026 0xf4402bc51d0165 0x121c01985690e5a 0x1892019c84b0912) (w 0x14540468623021e 0x186c077851d0a32 0x8f2059c4870912 0x7fc32182cd0356)) (q (w 0x84c0878a5d149a 0x128424e888f07b2 0x71418e84870912 0x7c4d7803301df) (w 0x6040f040f5890e 0x18041c2830b08b6 0xf8437c814d04d6 0x1c4c44783d9019e)))))) (q (q (q (q (q (w 0xf44365874b0e22 0x7c01984a101ea 0x121c244859f0166 0x147404685150a32) (w 0x83450285a881eb 0x53413582d912be 0x1a543a583d90df2 0x7c14583d10d96)) (q (w 0x2432088c4870912 0x3bc099814704d2 0x44448086c907b2 0xf4c1ea80c71696) (w 0xcc01584a101ea 0x146424380b3003e 0x3d628e808d0a2a 0x3d43ab810f0eb9))) (q (q (w 0x147428c8515011a 0x3d601584870912 0xf0c14d815311ed 0x17407a8b4f0b42) (w 0xe8c243801f0166 0x3d607a82a10912 0x147428c80ef0119 0x20bc42785a10223)) (q (w 0x1a0c2448229018e 0x7c0198a810056 0x9e407a866d090e 0x3d624480f51502) (w 0xac24483b50415 0x18f41ab854a8253 0x740138429079a 0xc2419288e9080e)))) (q (q (q (w 0x2cb4111818d09b2 0x128424e848712be 0x223c1e1802b0e56 0x122433b80cf0e06) (w 0x12243608487003e 0x139407a81290962 0x742728472803b 0x32a00ec489090e)) (q (w 0x3d400e85a50912 0x99c377401d8912 0x7141ec87b70416 0x1c0c019802b0942) (w 0x32e00e848901ea 0x18f4021c2c70085 0x2d7457187930dde 0x168445f8153018e))) (q (q (w 0x2cc01984a10936 0x1cb42c1802b0e56 0x1c0c44783bd0786 0x121c00f86c1019e) (w 0x23400e84890cee 0x196a00ec0f50196 0x51c0a0863d0086 0xef4447801d0f6e)) (q (w 0x2cc07a87030cee 0xcc250849b0912 0x9f443882a8803b 0x126c05c8b21054e) (w 0x1bbc30d86770942 0x223c1de801d0026 0x205a021c4890e06 0x2ce06389af1112))))) (q (q (q (q (w 0x32e061827315c6 0xc32d8447018d 0x121c38f872d0cee 0x32c31e80430912) (w 0x19dc38f872b0dde 0xcc01584870912 0x3ba021c01d0026 0xe8c461808d169e)) (q (w 0x10c02e829b0066 0x384304866301eb 0x10c063898307a6 0x13c06883de81c3) (w 0x121c05c855f07fa 0xac250849d0936 0xf40a24129803a 0x3438983b914d6))) (q (q (w 0x384094888f0ab2 0xa6c07280330912 0x1d7a01ec0431306 0xf431589bb01ea) (w 0xf60728043018e 0x12cc35289891125 0x2e402780d301a2 0x128424e849b111e)) (q (w 0x4c001802b1696 0x7424380330396 0xca01ec03d009f 0x1cd44df80430222) (w 0x394021803d1376 0xf6243804f018e 0x30c2f588c300e1 0x1bfc31b85830852)))) (q (q (q (w 0x2e600986f10dfa 0xcc4c280ef0c89 0x12c2070c043007a 0x14b43cf84d909a2) (w 0xcc24384891122 0x1492077c01d0342 0x2ab4065875d00d6 0x3bc415898501c2)) (q (w 0x7405c80330976 0xf424484870056 0x32c32140e18086 0x3842d08519009a) (w 0xac00e80b90066 0x10c01e8489090e 0x2614190873481c3 0x38439c863f04e6))) (q (q (w 0xb401988c3011a 0xac00e80430172 0x38601e8489090e 0x187431480cb0c0d) (w 0x2abc1c540ef890e 0x160c0e5873b0956 0x3842cf829b03e6 0x2e401980ef00ba)) (q (w 0xe8c015801d0086 0xf601e8489090e 0x2bd402ec229018d 0x1a0c244862f03f6) (w 0x121c33c8a810d0a 0x1fb205cc0130ce2 0x2e407284890222 0xcc00e8043007a))))))) (q (q (q (q (q (q (w 0x2a434240338056 0xac05c804f0066 0xae1e4801d007a 0x1c0a019c27d10e1) (w 0x15b201ec67500ca 0x151c063404385fa 0x2a62a580c6809f 0x158205cc4ab018d)) (q (w 0x1e5406340e18a66 0x3d629984b081df 0x31a088c53307bd 0x157406341298466) (w 0x54e11b80c68267 0x12ba0aac235018d 0x224406341598a66 0x5764e780c682b7))) (q (q (w 0x31a0afc773018d 0xfac06341659196 0x5e6299860482e7 0x31a0bfc5331349) (w 0x238c063418195a6 0x62e57080c6830b 0x31a0c7c789018d 0x2b5406341a38ace)) (q (w 0x7765a580c683b3 0x31a0f0cb4d018d 0x2dcc06341e5942a 0x8362e080c683e3) (w 0x31a10dc533151d 0x93c06342298bfa 0x8ce15680c68457 0xbf211ac6db018d)))) (q (q (q (w 0x224c06342378a66 0x8ee29988228473 0x31a11ec4a7018d 0x296c0634187830e) (w 0x93e20f80c68493 0x2c4212bc5330535 0xcec06342658a66 0xa4e16180c684f3)) (q (w 0x172a025c04b018d 0xca406342998a66 0x8601080c68537 0x31a0f4c1e9018d) (w 0x14cc1b342a58686 0x58e29981628553 0x31a156c3cb018d 0x32406341cb8396))) (q (q (w 0x37e06f80c68193 0x31a15ac3d7018d 0x14cc02140038006 0x7600e84a28087) (w 0x1692063c2170495 0xc4432542b989c2 0x1b6428a86e2857f 0xb460a5866c8587)) (q (w 0x50431988e10c21 0x4fe328866d027e 0x4fc35d81430cd9 0x7bc251413f8ca2) (w 0xdb435d4141915a 0x7be09e87ac8287 0x2620a1c0010286 0x4fc0a18099843e))))) (q (q (q (q (w 0xaea17bc6bf027a 0x50e0a182f706d6 0x1aea15dc1f70209 0x18cc0a48147040a) (w 0xaf2102c66d0286 0x18441e484a308fe 0x4fc09e86bf028e 0x81433681430c66)) (q (w 0xb44362413f8576 0x4fe0a18633027e 0x1b2404687c31411 0x7dc28c851d0946) (w 0x1b04015816f0d7e 0x1b02082c1050912 0x95c364848911a6 0x1474087869c8287))) (q (q (w 0x26fc36085150d96 0x50e24484870286 0x1a720b7c1a714c5 0x147436486cb056a) (w 0x50c2d085190a2a 0x1ae42c284890d82 0x69c12441f78da2 0x234c36484e30a62)) (q (w 0x223c368858306e6 0x282423e86c10d7e 0x1afc24482bb003a 0x1b2a00ec1050286) (w 0x115c4c2869d11fa 0x50e336813f0d7e 0x115c34e832113d1 0x122409386c10286)))) (q (q (q (w 0x18440fb866d027e 0x5ac0b886bb020a 0xac0664105803a 0x41400e849f024f) (w 0x16842b783ac803b 0x50e2e4873e820b 0x2400682750e15 0x40818a1a82e3)) (q (w 0x55e0ab867a83ef 0x247404980530021 0x31431842058432 0x8261d182088493) (w 0x49608780f50249 0x1c215ac8f10e41 0xe5430f42bb9142 0x71407a8a28857b))) (q (q (w 0x187a168c1ff0406 0x1bcc32086c50d56 0x2d1c3a2416182c2 0xbf618e8adc85ef) (w 0xc065a283270759 0x2062185c0830b41 0xe840b243138212 0xb8616382e082cb)) (q (w 0xc5e004800f01b9 0x291403482750f65 0x9d646b873e80d3 0x12240b385e30805) (w 0x2fc06e80490052 0xc8e24580ab079a 0x34c25989ad03c9 0x2ac17981110646)))))) (q (q (q (q (q (w 0x177c00041118916 0x444244848b1056 0x79617980108223 0xf12179c5770ec9) (w 0x1ec24480010426 0x122c055811101c6 0x1cfc289883880f7 0x2c1a055c3b50e82)) (q (w 0x38e0468bb10a36 0x44638280cf0971 0xbac17484610ce5 0xc964c187008647) (w 0xba4173842b0ce5 0xca60888672864f 0xc96192832d8916 0x2652198c48b0221))) (q (q (w 0xce6272843f159e 0xcee17582e9085d 0x86430b8469023d 0x1c6c19d86d505fa) (w 0xcc438083250e22 0x246c18986d4823f 0xc94388848d0742 0x1c2408f82a70662)) (q (w 0xc4e21586a2823f 0xb9c1988701023e 0x121c088411f85d2 0x11a43e74111823e) (w 0x31e14280c6823f 0xbac176858910c5 0xba4173842a864b 0x44608886728663)))) (q (q (q (w 0xcee17582e911bd 0xd0e17582e71181 0x99a194c3a10651 0x1bac30b8673029a) (w 0x5a429882170432 0x56417281c50782 0x5a419286d482d3 0x11ea0b4c3290222)) (q (w 0xc9436a8a6d0722 0x5a4088832902b2 0x5a419a86a282d3 0x44438682ed05ce) (w 0x1c5c327863882d3 0x143c375826b04d2 0xb942988529042e 0x23b20b4c16904c6))) (q (q (w 0x1c3428c82ed05ce 0x202c0b442678222 0x146417482e704ce 0x1a8a0b4c1110e1a) (w 0x14640b482678eda 0xbb4173832d0e02 0x19ca0b4c1110e1a 0x1b5417582e9085e)) (q (w 0xc960b481f285cb 0x6ec264818d15d1 0xba4173832509f6 0x5a4388851305da) (w 0x144c13381110e1a 0x44438681690e22 0x1c02088c2ed05ce 0x4ec3394169864e))))) (q (q (q (q (w 0xbac17482e70b06 0xbac17384008277 0x44418586bc84cf 0xc9e19d8708864b) (w 0xca608881350d79 0x1af405c83a10395 0x4ec38d432d8222 0x1c4428a83a10e0a)) (q (w 0x1c22196c701065a 0xcb417243358686 0x1c14244833485cb 0xca438b82e50916) (w 0x5cc2b1816485cb 0xe84133870482cb 0x4ea0b9c2e5082e 0x1c3424487010a32))) (q (q (w 0x1c6c2c1832702e6 0x14fa09dc3a10e0a 0x5ce09d82eb05da 0x1c1447784690e35) (w 0xba428c87010916 0x99e09d870d0e12 0x17c25c42e58b42 0x7141f642e585ca)) (q (w 0x1af42c482990daa 0x5ca175c13b0222 0xb9405f82eb096e 0x44435e82ed05ce) (w 0x1c020b9c2670e1a 0x5cc3518331064a 0x1b520b9c2670ce6 0xc9c38d42678646)))) (q (q (q (w 0xbae5d885a085cb 0xea402c8a1b0c2d 0xba41738387071a 0x1c042cf87090342) (w 0x1af417281730106 0x20c38083130222 0xba4173867305ca 0x5a20b9c1110d7a)) (q (w 0x5a635181730912 0x2c0a0b9c48902e5 0x145438687110342 0x44435e81690a32) (w 0x5cc38082670b42 0x57a088c13b04ae 0x290a09dc1f9035a 0x15c40c241698816))) (q (q (w 0x5a4027815d090e 0x24e2027c13b0172 0x612027c04f0172 0x122418183a109ca) (w 0x5741d08a4282d3 0x13e0b4813b009e 0x2e44ec833d02dd 0x4ee0b4813b05de)) (q (w 0x13e09d8489009d 0x122c37884231545 0xfca09dc7770f46 0x9fc132415d832e) (w 0x160c3d7416989d2 0x12320b7c10d0216 0x95c04181738742 0x13fc015887c830b))))))))) (q (q (q (q (q (q (q (q (w 0x95c0c2805f0396 0x115c123418583e6 0x23c131808d01fe 0x62c15881af036a) (w 0x48c540816f0042 0x7cc0c2818f023a 0xefa0b7c01304ae 0x23405c808f1676)) (q (w 0x29740c081af036a 0x4c010818b074a 0xa72047c18f054e 0x43408586a503ca) (w 0x110c0ed410b8252 0x6040db808d095a 0x62c1d2808f14ba 0x63c08e81230216))) (q (q (w 0x664008408f82de 0x1c3c143410b8392 0xa1a063c0c70a32 0x332063c0c7056e) (w 0x436276802b1432 0x15f425184f11411 0x4761448003089e 0x4015844f0dea)) (q (w 0x18540a386708247 0x1bda016c02d0c6e 0x1544698091005e 0x1bb437f887f0b06) (w 0x112c244802b027a 0xbc0a48afa805f 0x69c01684890596 0xbe3f381b30362)))) (q (q (q (w 0x180c18484d91691 0xb2412c813f11d2 0x21fc03280551352 0xbc31d862f0c6e) (w 0x6cc20b8499088a 0x81c0d381af0fce 0xb2c28e8037027a 0x29ea017c02d0912)) (q (w 0x18ec015887f00aa 0x8c029807c8123 0x13c41a28095012e 0x4cc23f8a090072) (w 0x244011c8990946 0xc244802b0c76 0x1224015802280a7 0xc444b84d88047))) (q (q (w 0x1bdc04b843d0356 0x8c43f88d300aa 0x52437686ff0b06 0xe84001802b027a) (w 0x24601684890596 0x1f402283630149 0x15404b80930062 0x19d4011844510fe)) (q (w 0xb401780530122 0xac2448003011a 0xe4c3bc813d0742 0x1d6c31d40238ef2) (w 0x234c5a4402f8cea 0x1f440f9834d0063 0x26a40d580590592 0x21fc02a80970126))))) (q (q (q (q (w 0x29dc44b8803005e 0x111401682cb0422 0xac24480030932 0x1de41d0813d0726) (w 0x8ac28f40458046 0xcac09681f116e2 0xe42788345012e 0xbc23f8a0914ee)) (q (w 0xc25187e7005a 0x4f41d0802b0912 0x1141c988990266 0x1da011c7790046) (w 0x80c1e2810300d2 0x17e2017c001008e 0x343768097029a 0x474043812b0012))) (q (q (w 0x284017802b0946 0x6cc07d80bd01f2 0x15f409984f10372 0xe8444c86f50f96) (w 0x360118289027a 0xecc017c00f02e1 0x84401a806f012a 0x409e8173032a)) (q (w 0x112422780010f16 0x3609e8023001a 0x8e0008213152d 0xac40c9823512f1) (w 0x8c1448a950406 0xe640ce40238002 0x84c00081730046 0xa82011c8af0002)))) (q (q (q (w 0xe61d084890076 0x9fc0cd860f09b1 0x22fc45e404589d2 0x160c38e810c808f) (w 0x18a029c5a10072 0x13c0298059917e 0xe601584890072 0x202414382ff08a5)) (q (w 0x1d1a029c21d0906 0x18e2c1836f0162 0xe401183a100a5 0x125c1d188a280d3) (w 0x2cec04640778e8e 0x1cfc3cc86dd14de 0x1dc2c183110de6 0x98c0348039001a))) (q (q (w 0x15d411e80bb054a 0x8c01c8aa5082e 0x345a840778742 0x13b4109897880fb) (w 0x1c2c043c51b011a 0x28ea048c73f0b42 0x14440998453067e 0x25e27482a50af2)) (q (w 0x160c03e870b0122 0x8c01c8077154a 0x2a9404b407d8742 0x1dc03e871d0742) (w 0x1a12048c0230072 0x1c7404340978162 0x192c0488759012e 0x7c03b807d0e8e)))))) (q (q (q (q (q (w 0x1de01c80230742 0x6b42bc813306f9 0x55406e803f04be 0x1241d0802304fe) (w 0xfe03b803902e6 0x6b40d3831712f1 0x9fc01f825b0ef6 0xfe1d0802300ee)) (q (w 0xdd41a04077826a 0xc443e6407d819a 0xad4469823e810f 0x125a043c01f010e) (w 0xd3c04387470696 0xe8c42883070352 0x13b4066807d0afa 0x4cc1d081c1046a))) (q (q (w 0x82406640879132 0xfc03b83a1003e 0x232048c00d0046 0x17bc2888a6f02c2) (w 0x33403e857d0682 0x21c048870b09da 0xfc44c813300ee 0x34011803900d2)) (q (w 0x119449a400d8742 0xa5a011c11108ce 0x1ac414b403f8172 0x18c34240698eca) (w 0x1cec072848f0b3e 0x95c006806880c7 0x1d92034c73b018a 0x2abc12b8243001a)))) (q (q (q (w 0x1cec03187470912 0x95c1d081f30172 0xac41ce847a80c7 0x18c034407d94da) (w 0x7ca031c2570742 0x2042d04069809e 0x342f14081819e 0x5fa048c3a1010f)) (q (w 0x96204bca6b10ae 0x28613f89e7035a 0x14742d280970119 0x1722052c1590702) (w 0x4241c1838f12f6 0x15a423482310cfa 0x29404686e1044e 0x95c36483810a3a))) (q (q (w 0x81c55540a5891e 0xc4412280228177 0x257c197856d0926 0x8a05ec8e9092e) (w 0x124c18882450666 0x125c129856d0ade 0x37608882f88047 0x176207cc1110bad)) (q (w 0x4442d140fb8222 0x4ae088846c823b 0x8e2088c1110401 0x210c025408f811e) (w 0x4ce1458166825b 0xaea09ac0131141 0x9dc0ab41478026 0x55e0e384ac82ab))))) (q (q (q (q (w 0x2b420b0c1a502f1 0x18c4027416f8746 0x42c09181d882e3 0x68c12e8807030e) (w 0x9f404781290e3a 0x4f40a480c90c96 0x56a085c0130dfe 0x4b2091c6e90352)) (q (w 0x35c2d083d10052 0x6f40e181a10f7a 0x7cc00986ff0e3a 0x7cc17584ad0252) (w 0x1ba40c082630ebe 0x60405c8b6e81af 0x2abc05f82da825b 0x1cb41d0873b0246))) (q (q (w 0x35c05c812d0106 0xa6a041c6e90302 0x27e404782a701fa 0x20c04681c5053e) (w 0x98c37481290026 0x68a041c68501ae 0x9fc04140d78336 0x194592872c8107)) (q (w 0x18ac04781bb03ea 0x6b422a851b059a 0x35c0c681a70eb2 0x1bfc15380830346) (w 0x196145808d0026 0x4a40c5804b04b9 0x12e14580650106 0x68a032c28b0105)))) (q (q (q (w 0x1a1402580650326 0x12c08586848097 0x1962b487768097 0x19402783d10eed) (w 0x1224368804b0dd2 0x6bc515404b849a 0xf1a032c02b1562 0x12c0b083d301a6)) (q (w 0x59c00386850eca 0x574046404b890e 0x58406982ca8107 0x2d143fa804f00c2) (w 0x4c04181e30a3a 0x20e0328489000e 0x286c0fd802d05a9 0x14740b0808d03be))) (q (q (w 0x19c433b820d055e 0x4c425804b0106 0x1942448007000a 0x2fc1bd404b834a) (w 0x13c046816102c6 0x59c00382c30a3a 0x12c24486d9090e 0x70400c81c10b42)) (q (w 0x16c04640198912 0x51200cc0650032 0x76a025c1c10912 0x12c0b0805b809e) (w 0x12240038353011a 0x22e2003c0650382 0x640038025004e 0xf1411d8038804f))))))) (q (q (q (q (q (q (w 0x1c013804b0032 0x1c428e8620800f 0x6600984890dde 0x230c39588750a79) (w 0x98411182570912 0x9e0d2831501a6 0x18f406583a50e55 0x122401381eb0cee)) (q (w 0x12244a08019000e 0xb4200cc257090e 0x122400c808d0426 0x660d28007090e) (w 0x6940d180210cad 0x23c0e68019000e 0x4c00c8003009e 0xa8200cc007000a))) (q (q (w 0x22fc4df4027917e 0x13fc0d7852e8097 0x68c0e58003011e 0x4c01280270096) (w 0x6400384870056 0xa4c00340258912 0x122445f89bf004a 0x12243e240258032)) (q (w 0x82013c1f30032 0x9c53583b702b2 0x64012808d033e 0x160028489000e) (w 0x8bc08384670a6d 0x170c08e80dd0a6a 0x2d42d885b30b6a 0xcdc00a809b07d2)))) (q (q (q (w 0x9140a580eb01d2 0x219c40f856f04aa 0x18f2003c4330182 0x265200ac72b04da) (w 0x6dc580898709fe 0x1914321821705c6 0x147428a8519011a 0x85c51582e28033)) (q (w 0x1fac19c87ec8043 0x9610a820300de 0x82013c1970fd5 0x94013804b8776) (w 0x123c09e83930692 0x892012c14b01ca 0x229c417868304da 0x4c1dd8221027e))) (q (q (w 0x38c1a48677071e 0x146c28e80e50726 0x123c0a58025011a 0xd2409e81d4804b) (w 0x9e2478a45091e 0x1bfa032c78f0da5 0xce2038c68502a2 0xc3403840838426)) (q (w 0x291403785c70a32 0x26e04185c9091e 0xeec2e385191225 0x1c423b809500ca) (w 0x16dc2478a45006a 0x5742e48213027a 0x288c0e840358136 0xf601e81f480cb))))) (q (q (q (q (w 0x1c600884b30229 0x179c046851b137d 0x146c01e409580e2 0xe0404687b90322) (w 0xbc403282790376 0x179c04a84b30022 0x2c42ed403d80e2 0xe840ba87a7111a)) (q (w 0xf438184890f66 0x44046851b012a 0xb3a01ec0710bce 0xf400882a3063a) (w 0x8d40f4840e80cb 0x7143d787b50bb6 0x12243d9803d0b9e 0x44381807100ca))) (q (q (w 0x122c2d587a680cb 0x1ed424487b30b3e 0x1c42e787af038a 0xf400887030bb6) (w 0x26fc032409580ca 0x1c42f388d3012a 0x16fc18e84d280cb 0xf6008803d00ca)) (q (w 0x19ec24580ed0ced 0x1962438397090e 0x232038c05f0b41 0x1fac3f6851d0672) (w 0x122c33b806515f6 0xe0c3818bb480cb 0x2d8c53585e10212 0x16940ac88bf011a)))) (q (q (q (w 0x121c24581730496 0x178204ac06500be 0xa1453587a30f36 0x22fc046856916c6) (w 0x26e13185a502b2 0x25404d8787114d 0x122c243817300ca 0xce40ac847a812b)) (q (w 0x3d44ca85a48137 0x32e2348568816b 0x5cc27680b50672 0x34e04a84870916) (w 0x23206bc51d01b1 0x122c04a80d701a6 0x2b9420684d8812b 0x6bc0d381b3008e))) (q (q (w 0x23204ac0950916 0x1c842ad851d0106 0x121c24580950cbe 0x23419c855a812b) (w 0x122c390865f0a3a 0x35432040d3890e 0xb6413182730f82 0x34c10382170de6)) (q (w 0x1c842ad851d011a 0x254243848b0e8a 0x356113886881a7 0x1cac50781470d82) (w 0x428e88bf0c7a 0x5cc1038213011a 0x25403284870916 0x1b04030837e81af)))))) (q (q (q (q (q (w 0x147431e872b01aa 0xa2c0b9808d0002 0x3761d188b081b3 0x18f416280e5892e) (w 0x1efc00986ef0e56 0x122c074c09501a6 0x3b63c685a481d7 0x3b419c80cb0705)) (q (w 0x35c06c828b01d6 0x17c032809501a6 0x194084848b090e 0x198c4bd86448197) (w 0xa52075c3390f0a 0x3ac076c77d1522 0x29428a822701aa 0x4241c1846b0a32))) (q (q (w 0x35c02f80d90196 0x121c0b98065012a 0x1b2a06ac0d30916 0xce41d640eb8672) (w 0x146405280eb01aa 0x35c06c80cb0a2a 0x5cc032809501a6 0x1bba052c48b090e)) (q (w 0x1b04113872b01da 0x98c0c6825081ab 0xa9c0dd82dd03fe 0x3541138819052a) (w 0x32c08480a50d82 0x122c0b980d701b2 0x254032805f090e 0x139405a40a581a6)))) (q (q (q (w 0x169205ac43f038a 0x5cc04dc0b50136 0x29418d84870916 0xb7437740b587fe) (w 0x1adc1318273054e 0xb1439682370086 0x1cac05a80010c7a 0x254243848b02e6)) (q (w 0x26c046404381a6 0x121c0b980430a3a 0xce416140b58916 0x147404680b50bc2) (w 0x10e052848b0086 0x2d6021851d1179 0x3a2021c2130085 0x1a065c48b016a))) (q (q (w 0x18f41628015153e 0x32c36080430002 0x2d4391868d0e56 0x25403284870916) (w 0x17c2d080a501a6 0x1c8410a807e802b 0xb8c34586dc8087 0x4fc060804305c2)) (q (w 0x55432083490026 0x10e33d813d0726 0x1d1a032c13d1231 0x19ec0848819055e) (w 0x17c02180650de6 0x121c2458173002a 0x1b7404d85a080cb 0x54021800100ca))))) (q (q (q (q (w 0x121c245817300be 0x543df804280cb 0x122c243817300be 0x19624380650d8a) (w 0x19400082110329 0x5cc02f80150086 0x2021c4870916 0xd433f406583de)) (q (w 0x1944df85c70a2a 0x54021800102e6 0x1c201ac48b090e 0x122c0a5863d0032) (w 0xd41c98043027a 0x168200cc487002a 0xd400c862f004a 0x5602f80150086))) (q (q (w 0x189200cc2c705f9 0x1bf201acb0b029a 0xa403640438822 0x196247867e80bf) (w 0x90a036cb450119 0x57c43240718612 0x24b42d083090afe 0x5438f84290e5a)) (q (w 0x2b8c02740958e56 0x30c04a8b45091a 0x25639580150e3e 0x50435280510965) (w 0x1b64479850d02d6 0x90431e865b0d82 0x2544db860109fe 0x6fc37787b70e56)))) (q (q (q (w 0x23403c830909aa 0x6c40d7810d0836 0x87c0a781a702da 0xadc01d80470426) (w 0x1c7c1e986770e5a 0x14a429880150912 0xbec3fc40478056 0x122400a80f50b4a)) (q (w 0x190400a834a80a3 0x178c20b889880f3 0xa9c2cc4095802a 0x542f1801b0bf6) (w 0xfec182854f091a 0x18b404a80e107ee 0x11a41b7845d0202 0x18bc31f83d300f2))) (q (q (w 0x178c14380150c82 0x1e604880150c76 0x108c00f80a102cd 0x105c00a85e300f2) (w 0x544df80868123 0x3ec13785ac810f 0x25623087cf06be 0xaac4a581d305ad)) (q (w 0x1a443798393012a 0xd7204ac67b0e7a 0x5439781ed04c6 0x25400986c5044e) (w 0x109c2cf85e3082e 0x1e404383d3083a 0x21e00a80910e5e 0x542f184170141)))))))) (q (q (q (q (q (q (w 0x25604880870dba 0x207422b82b10119 0x2a6415e8399035e 0x9a4276801b019a) (w 0x19ec24685e3082e 0x1b1400a872f00f2 0x24404386dd012a 0x6c14386f28037)) (q (w 0x24438580150bc6 0x6e00a85e3001a 0x1e628e81250119 0x122400a871f0ff6) (w 0x1cac02b804c810f 0x2462448015075a 0x234321810f09d5 0x18f428e85190a2a))) (q (q (w 0x122400a80910852 0x2464df801b010e 0x49a04ac2b900a1 0x24404dc01b082e) (w 0x8cc13988428123 0x4c00280030de2 0x5400f873902ce 0x28600d809103ba)) (q (w 0x284052c4291401 0x18c368409b8136 0xdbc2d040a18b06 0x13204dc09b016b) (w 0x1fea060c3ad009e 0x302065c0f3009e 0x122406584290072 0x13c32240cd802a)))) (q (q (q (w 0x18f428c85150c86 0x24400d8489019a 0x26c0528036819b 0xe204dc015019a) (w 0x2d400d809b0122 0x2afc2b6401b819a 0x5400986f104e6 0xaa201cc0150e72)) (q (w 0x1b4a048c01b002a 0x6c318409b8276 0x2d600d8039014b 0x19c4139882f0ad9) (w 0xe400980b50186 0x7a01cc0910036 0x2960be8091814a 0x2d634d8751000d))) (q (q (w 0x292066c01b0755 0x5ca01cc0150072 0x16b2052c0390616 0x3ec11682910556) (w 0xf3c1ea83610b86 0x100c13784930222 0x42445d8497065e 0x1a643a7824d0dce)) (q (w 0x1a0c06180130dfa 0x1ec2a781e081a7 0x2d1c14982a70b32 0x34c01482330eca) (w 0x5cc3418a9f0cce 0x167c38c80150e72 0x4c0a3809a80f7 0x34e06e89fe8137))))) (q (q (q (q (w 0x34a06aca850631 0x26c00a81670036 0x6c01c80a500f6 0x153c1e681e08137) (w 0x11ac080856d08ba 0x8cc15389dc81af 0x19e413980d70cba 0x72c17a80130de2)) (q (w 0x2ce13980b281af 0x257415382330c99 0xbd4059868513ba 0x5cc01480d70396) (w 0x1732014c0150b3e 0x51c046808f038a 0x26c014813501be 0xe4052807b0026))) (q (q (w 0x16441a840298036 0x1ee2d0827313ba 0x15ec04dc0b30cf5 0x1d1400a872f0072) (w 0x29601480130de6 0x1014184887702bd 0x1cbc33d80b38186 0x1bcc3a28273002a)) (q (w 0x12f42b740d78026 0x19ec061840501b3 0x37600a872f0e7e 0x37406b80d51019) (w 0x1d1413980390036 0xa405280130de6 0x5439780390136 0x4c01486f30e8a)))) (q (q (q (w 0x211a014c0130726 0x7e43ab409b8172 0x954184818d0986 0x2a0a052c68311d2) (w 0x95434b818d040e 0x314052875d1762 0x7c01c801b0d9e 0xa403a884b002a)) (q (w 0x6c00a801f01a6 0xbdc24940a58052 0x17cc25e84de81a7 0xf3c23380f90256) (w 0xcbc20184930622 0x1b1c33688bb092e 0x36436440d584da 0x35433680b31176))) (q (q (w 0x8e1d380228167 0x5f400f80b301aa 0x6c06980150036 0x212c059c0290072) (w 0x23a418487e281a7 0x1a0c2898bb10eae 0x5400f86cf0eba 0x125c10b816e81af)) (q (w 0x8c35d86cb1762 0x35c00a801f01aa 0xa401c801b02fa 0x34c052884b002a) (w 0x1684031828e8047 0x5400f82d300f6 0x79c04640638052 0x1b3c34b88fd04aa)))))) (q (q (q (q (w 0x1b4203dc0750e32 0x1a4c00340a593f6 0x38c28d8a9f0e92 0xc2404d8321011a) (w 0xa2c00a801f113a 0x6c0be807b014a 0x1d401180150072 0x232003c0630052)) (q (w 0x147405c806380fa 0x29600382a080f7 0x1ac34b80bb04a9 0x1d4367875d1762) (w 0x1a12035c01502fa 0x3940354075816a 0x1c01480230036 0xebc0774007814a))) (q (q (w 0x26c18f839b007e 0x2c413d403f8172 0x1ae00a8029003e 0x2245d840a58166) (w 0x2c635d86cb0da2 0x1d745d880890ec9 0x11ac03a40898dfa 0x224136849308d2)) (q (w 0xa400d80a50162 0x1ac00380230516 0x1bc00c817a800f 0x12fc2b74019842e) (w 0xc2404d873f04aa 0x9b43ee80238486 0x1c404d406b818a 0x7c062802280e3)))) (w 0x8e362826d002a 0x2ac33d80410e8d 0x8e36286dd0046 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(1,123707944304754),(2,15100993671),(3,9150593950445862125593),(6,2039922),(9,1581239),(10,215),(11,106115422724249),(12,4766920916564774850529618929320079),(13,1245273),(14,123707273224246),(15,14362787926),(16,114362162733216),(17,554653359365622284475226062873),(18,61029405171737),(19,9664471073),(20,1117015865172361241),(21,1843409),(22,105563317993505),(23,123158390112289),(24,8486186888125265485857),(25,106664910250137),(26,70730683491798886151364641),(27,14362001441),(28,136349643333657),(29,128657223434351),(30,94018043199622),(31,41210834807580117421757326941474971670),(33,1116998270905679905),(34,1121523315171246263),(35,1044958816326508622),(36,136903090692231),(37,932351237483135121),(38,1117019165250486383),(39,129208120254578),(40,1053969871253954671),(41,1121519466880442520),(43,8671010163818981351503),(44,1121522765012779119),(45,8523409185227857084463),(46,113257885876254),(47,8634040110628063273095),(48,7600896263636308459551),(49,129207784398894),(50,1053947873035296801),(52,127008693510258),(53,4543564321041850711897096363368473),(54,128656686301295),(56,4766938221730504688149903358238742),(59,16711606386),(60,8523359645631486222415),(61,8671010148969400361039),(62,129207784399023),(63,11677941839),(64,302083666120538366661034770463),(65,15772475567),(66,100617059246230),(67,123702776553558),(69,13892968583),(70,1425454),(71,842273747042017394),(72,963870386016903190),(74,9187532514729044893807),(75,71032730758525120522084467),(76,8301908619468475670673),(78,1008911879848075288),(79,13825433678),(80,12214820889),(83,9150517408498885935224),(84,134154512908402),(85,128657894416480),(86,846779545692635279),(91,127008761307311),(92,129208120270962),(94,20106885878558996423318922441177432095),(96,9150598483733847621743),(99,1121520015226822767),(100,105563586183201),(101,8301998716746904494166),(102,963870386016903255),(109,9150449853955188408377),(119,7158178972145177116786),(120,4462667441652123926058495919726737),(122,15705333875),(127,9664684048),(129,1008923974544007311),(130,74962034820142105329598520),(137,4612199482115249102879),(139,1035927976699158551),(140,8486367044206531452959),(141,129208120254639),(143,563003285238669343),(144,113812809580711),(148,102816619585650),(151,128653061898264),(152,8302025737250526142609),(153,14362001467),(155,15705317487),(156,16645005529),(159,12214255649),(161,1035951072483262497),(169,102816350888050),(171,1035952722825052335),(172,15436898419),(174,15503581326),(178,136354610225266),(179,14362820694),(180,136904701304947),(184,8671010169858376261654),(185,15034073202),(190,117659959230487),(193,15033393248),(196,128658431287471),(224,1523835),(229,1017931176080760946),(235,1053968771004186710),(236,9150639005689429024882),(238,16644595826),(244,4612199482115584647199),(247,106114617384993),(249,1917051),(251,1008923975416488081),(253,1116976274834137118),(258,4219221571191198449120566513377422),(261,9150512907648506642489),(262,113257348980766),(269,837770698043023475),(276,124255217016946),(282,107214867447922),(292,517962341498150937),(295,134155587002482),(299,1007731),(300,1121499123901980838),(312,1008889883777048600),(314,1053968771675185248),(326,1058470171138973835),(331,136354609905778),(332,15704481907),(336,1917038),(340,9150548914451132604504),(342,581890458266250536891381235826),(344,129205167054990),(345,824242854582894678),(351,684600475580104728),(352,113812004266123),(353,1053955574985515066),(357,927847086555775009),(359,15705071726),(365,37177679042441529207808022),(367,128658364301513),(377,1117015867252506713),(384,70730683780079845676875887),(392,68725987016736),(420,123155504037921),(428,71637525718743957326094478),(434,69823804974949733793915014),(437,15101075609),(439,10201554968),(440,1058452027854938254),(444,128653062004760),(452,126457663193152),(457,123158188458017),(470,1117021364273741935),(488,128656685891695),(492,106115422871712),(534,16711876761),(547,563013181178634269),(550,100062068449334),(573,1058470171071963311),(584,96218677125262),(596,563016481592795165),(598,15705358563),(602,9150593984536695742522),(608,36876480749339332015874098),(611,113811266068615),(646,12282175623),(659,8597223194671170576526),(683,1053968771004096598),(685,1035951073422860384),(692,126457662636143),(722,128658297176175),(739,1008919579114192929),(740,1035933474257379361),(743,8634112134683976319087),(750,517962341498150943),(751,12282355851),(752,1035941176476033082),(756,1116972981198831736),(763,128658296397854),(768,391858252256043039),(792,63227824889878),(815,1053965471932342368),(835,436896998114123801),(850,1022419930287661190),(855,517962341497954329),(858,129207784562893),(955,901179),(962,1053955575388168256),(968,8634116660276856479889),(972,562985691509096480),(977,1035941176878686272),(979,963850593868234838),(982,106114617442457),(987,927847086018904097),(992,9150593972441799458873),(994,128658297176186),(1000,1058448728581857446),(1004,873798944970449034),(1009,15503769775),(1013,126457662529566),(1014,128656685785118),(1016,8389550190),(1018,927847088032440384),(1030,1053965469784858720),(1036,517946946456313882),(1059,8523413684425008275478),(1061,1523822),(1062,106115355836572),(1107,136904701509808),(1108,136902889455769),(1110,1013429226861772953),(1112,7674390518600959262745),(1119,126457662529583),(1129,8188125263),(1140,396364600662482975),(1147,15436046438),(1156,129756265054353),(1157,71031550081268931524673568),(1177,517970587902730319),(1206,9150449805020545679392),(1210,8389451855),(1213,106114617417881),(1218,8188158031),(1246,7158129430352400441490),(1247,942190),(1251,106115489857681),(1270,1053955574717079606),(1276,1058448728716075162),(1284,1013431425616593053),(1291,136904701509807),(1294,1040432681274695830),(1314,123158188392481),(1332,1116946039740563486),(1334,1058470170803527855),(1339,11745239175),(1344,1007646),(1345,1053944579198673062),(1350,15772287181),(1359,53332219781149),(1378,85772310077578),(1384,936845487637200952),(1393,544998782669103126),(1398,842274297670353043),(1401,12282355882),(1402,4612231017210057261081),(1405,901150),(1423,963870386016215063),(1442,128656685785135),(1466,4612230989720387510304),(1496,11677851755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088249 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7c05c808100c5 0x146c4854041802a 0x1c2c33d80410e7e 0x1ec39040418d8a) (w 0x641ec40638ab6 0x1cfc28d808d06e2 0x18c02086f3007e 0x6636285a10e16)) (q (w 0xe64423852709b1 0x9544588309031a 0x19ec062826d11d2 0x9d432f80ab0de6) (w 0x16840118019101a 0x1b1413680c500d6 0xe400d80070e8a 0x1e00a8029003e))) (q (q (w 0x1c0a5802515f5 0x146c025808c8033 0x8c038873e8047 0x4f40b983930692) (w 0x9b406281830b42 0x1c09f80190e8a 0xe400a8029003e 0x8c05583928047)) (q (w 0x1fc2003c0070032 0x6600a873b010e 0x160c00c80cb0b41 0x6624480150e76) (w 0x19b436884470ca1 0x18c400c4023803a 0x2bd2012c01b000e 0x30c342867103f6)))) (q (q (q (w 0xaa40118013004a 0x6c0038019002a 0x1cac4ba87568047 0x28446940258eca) (w 0xa624486c10d92 0xa400988b10711 0x13c244802b0036 0x1224011804f004a)) (q (w 0x641248023800e 0x22c200cc01b000e 0x282014c02b0036 0x85c568403f849a) (w 0xfc2d088bf011a 0x9413680290712 0x6c0118019009e 0x6600384890056))) (q (q (w 0x1b3a011c0210119 0x6c02180130492 0x1a12012c015006e 0x2bd2014c6ff0292) (w 0x4c0148ae301ce 0xfe0128015006e 0x5f40128ae3006d 0xe22012c015007e)) (q (w 0x160c018c2cb0062 0x13c00980298052 0x1c2448019004a 0x12240508030807f) (w 0x168445f80228063 0x13c01f80310142 0xac00c813d004a 0xa8200cc0070912))))) (q (q (q (q (w 0x6401c84890182 0x22c43c24023800e 0x7cc244802b0b42 0x64003801b0046) (w 0x8340a48784804b 0x7cc24480250b42 0x9600380190072 0x412018c9ed0b41)) (q (w 0x2d14046818909ba 0x1224018826d0b42 0x6c00c802303e6 0x1e00380250026) (w 0xafa00cc6310c7d 0x9c4011c0070036 0x9600386370c82 0xc646981710c85))) (q (q (w 0x15b201cca1d00fd 0x1544321803904c6 0x18fc324801b1266 0xe6003864b002a) (w 0xe402788d30c85 0x18f401880bf02fa 0x6c012848906de 0x9600380150c7e)) (q (w 0x123201cc0150919 0x18fc00d817d0062 0xe040128013002a 0x18fa018c00706de) (w 0x940098015019a 0x44c31a403f800e 0xd244e382a7058e 0x18b401f8311027a)))) (q (q (q (w 0x1224320862f153e 0x9432580310c7a 0x4bc012c0070036 0x261431e4031800e) (w 0x191401186410912 0x8e012800706f2 0x27424489850595 0x9432283790046)) (q (w 0xafc320403f800e 0x12241dd83488083 0x14545d8863d0042 0x1c01286450062) (w 0x1e011813d007e 0x34003402182d2 0x9600e80028047 0x47a018c9bf0045))) (q (q (w 0x1843fa403f87a6 0x1abc0064043811a 0x1c00d801502ce 0xa3457687a68097) (w 0x1ccc28d808d038a 0x12400a855704fe 0x1860c982588093 0x1c00d86af0091)) (q (w 0x840ac8015091a 0x112024c04b0062 0x1640038489002a 0x124244802b000e) (w 0x2c7c04840458062 0xac2022c015008a 0x252024ca6d073a 0x114006404b8912)))))) (q (q (q (q (q (w 0x1e44df4045800e 0x19b2031c0150cee 0x19ec1e980210d0e 0x5433c80630912) (w 0x1fac4df4021808a 0x1a12031c021008a 0x122433d806b8622 0x34022801b00c6)) (q (w 0x18e1c98045800e 0x14740468219114d 0xac244802d0596 0x114003803100c6) (w 0x18c2448028805b 0x1a014c02d008a 0xb6014801500a6 0x11645f80c70119))) (q (q (w 0xc401480070042 0xc02010c02d0912 0x12240108045009e 0x1594018802d0056) (w 0x1682010c029000e 0x6c020402980d2 0x62016c021013a 0x6c016801302fa)) (q (w 0x1c0068021002a 0x147450b808c8027 0x24cc321802b000e 0x122431e80150c7e) (w 0x168401080130036 0x1e011802106de 0x4e00382b30109 0x7c25a85dd0d71)))) (q (q (q (w 0x3d405b4019802a 0x862ee81328037 0x6c00380830001 0x6e01c80070002) (w 0x2424248812106b1 0x5410c83bb03ee 0x8e003800100de 0x4e00a8013003d)) (q (w 0x86a016c033000d 0x4018c00704fa 0x643374033800e 0xbcc01f86828033) (w 0x113422e403f8842 0x1ac12b81090042 0x5400c83d3007e 0x56401c828d0026))) (q (q (w 0xcc00380010036 0xbc401e85088033 0xca004c009001e 0x6c0ac80390092) (w 0x62007c0070002 0x1ad414680091152 0x400d81590072 0x13043bb4009800e)) (q (w 0x1b141e98601044e 0x2433d873f0dba 0xe4146801304ae 0x1c000801b02b2) (w 0x401c8049001e 0x2600d8159000e 0x3e00482990b41 0x75a009c2990f89))))) (q (q (q (q (w 0x70c0534019802a 0xa0403040218bd2 0x21406884210042 0x21405f8631000e) (w 0xa64009801900be 0x4e0038001002a 0xcc00982750b41 0x4e00482990036)) (q (w 0x663ab85130eb9 0x45c06785130d95 0x10b400c40218bee 0x9d400384170842) (w 0x7c00d800f0012 0x8431880150026 0x6c009801f001e 0x73a004c009002a))) (q (q (w 0x12441dd82050016 0x8c2e3400b800e 0x26fc01385c90a32 0x50a007c0090036) (w 0x3c03289bf0a26 0x156a007c0090036 0x29144df82750046 0x3e00d8009001e)) (q (w 0x3a009c48908f5 0x139402340198236 0x26fc00c808d0a3a 0x141b24019801e) (w 0x15aa002c489002a 0x137400289ed04d6 0xeb404680510aa2 0x12c5a283d10f0a)))) (q (q (q (w 0x3c244801901ea 0x4c0184005937e 0x169445f808d02b2 0x3c24489bf000a) (w 0x206400e86508027 0x13200cc2af0952 0x1784084801900b2 0x1e8c0468013012e)) (q (w 0x56445f85a50ad2 0x3c244802b000a 0x15c33b4005937e 0x26fc00287eb0fda) (w 0x1600a800f0912 0x3e00381770f59 0x14009c36b000d 0x40f780048033))) (q (q (w 0x1600c8009000e 0x177c57980d10079 0x2600380850a1a 0x2f200cc0070002) (w 0x1b7c37380db096a 0x59c00286dd0d72 0x7a4179401b802a 0x140f48764803b)) (q (w 0x5741cf87e28043 0x1400a801c804f 0x1d4413580bc803b 0x7401083110da2) (w 0x25b400a8167000a 0x200ec01502ce 0x140b98007004e 0x6400e801a8043))))))) (q (q (q (q (q (q (w 0x1f043cc8746803b 0x6400d801d0de6 0x6e002800c8033 0x66002800d0031) (w 0x1c00080230015 0x32409e81730017 0x2914081802f000a 0x6600c8007002a)) (q (w 0x19ec00a8a6902cd 0x40c005401d8032 0x7409e80c9148a 0x140b98015000e) (w 0x1400680190cea 0x25ec141884c8017 0x2e00580070002 0x71415882cd0159))) (q (q (w 0xb3c0084019895a 0x54c14b401d8b9e 0x84c263801d0047 0x64002807d0582) (w 0x1c000800502e6 0x1400680210016 0x9e35282ac8033 0xbd425682b100e6)) (q (w 0x1f4045801c805f 0x640b982c1005e 0x4002800b0042 0xb040178023000e) (w 0x640028173001a 0x1c000800b0042 0x5e00b80068033 0x6ac054813901ed)))) (q (q (q (w 0x1f4456280af0146 0x3bc14b84ad13f2 0x83c0ee84c70022 0x84160800d0506) (w 0x6400b800502e6 0x600380010016 0x4da005c00500b9 0x460028001009e)) (q (w 0x1e141d68b7507a1 0x24012884b0586 0x14000804f0912 0x704002805a802f) (w 0x5c04680010912 0x168200bc005001a 0x70424480090086 0x122400540098002))) (q (q (w 0x260e080090002 0x17840268b750ad1 0x24012884b0f46 0x5c0008489000a) (w 0x22fa004c005001a 0x3c0468b45009e 0x212c0008489000a 0x9f40ec40098012)) (q (w 0x4027800700ee 0xa4000400f800a 0x7243ec4017800a 0x4a404782f5095a) (w 0x1400380150396 0xac10981568033 0x8603e801d8002 0x5c00485a103e6))))) (q (q (q (q (w 0x33c18782da8047 0x12242d088f7013e 0xc00c8025003e 0x5400480050002) (w 0x7e011808d002e 0x7c009c0130001 0x3e0078018803f 0x122400f804f0075)) (q (w 0x6600a80050002 0x22fc2d280210119 0x4244801f0032 0x2a0400540098012) (w 0x4004800b8912 0x22b40158a8c8013 0x1c000800503ba 0x11f42b1824e8033))) (q (q (w 0x128a00fc001000a 0x23200fc01f02ca 0x212c28e8021805a 0x1b2011c00503ba) (w 0x1224002804f0f22 0x22fc01040298002 0x77401187b70052 0x1224002884b0012)) (q (w 0x86002800d0002 0x13340fe82291379 0x14c454180f10126 0x128c098821900aa) (w 0x1e1450480350047 0xac003804f05be 0x140018009027a 0x23428a80010912)))) (q (q (q (w 0x153c2b540298a3a 0x14c40ab84dd049e 0x188c016c4a30432 0x16940a6826b0032) (w 0x146404680290f46 0x2409e802b0a3a 0x3040108235004a 0x44258489000a)) (q (w 0x2824011808c8053 0x1c02782df168a 0x14004813d0056 0xb2011c0010912) (w 0x22fc2d2808d0032 0xa410587b70046 0x2409e802b0182 0x4244884b0006))) (q (q (w 0x340028021046a 0x53437f4019800a 0x242d080ff0b06 0x29dc03380268043) (w 0x77403e80210562 0x6400280010006 0x84256801e8043 0xc004813d0056)) (q (w 0x8600b80050002 0x46418782db0b41 0x640078025019e 0xdc00080050006) (w 0x1a007c0150012 0x2409e80010132 0xc003c00503ba 0x2340078001000a)))))) (q (q (w 0x7a007c0170042 0x4f4000802b000a 0x1c3db40158012 0xc0048489001e) (w 0x3e00d80050002 0x23400a80110039 0x46002800d0a3a 0x443db800d000d)) (w 0xc0048489001e 0x400580050002 0x26 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h45 h59 h64 h79 h84 h90 h95 h109 h119 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1179 u95 95) u119 119),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3854⟩,⟨(R Z374 u136 136),Z1430,(R (R Z2376 u109 109) u126 126),(R Z3978 u79 79)⟩,⟨(R u45 Z622 45),(R u98 Z1735 98),Z2736,Z4079⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,(R u63 Z3126 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1228 120),Z2229,Z3910⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),(R u111 Z2470 111),Z4019⟩,⟨Z704,Z1792,(R u120 Z2897 120),Z4105⟩,⟨Z961,(R Z2007 u119 119),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u64 64) u191 191),Z961⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1290 18),Z2258,Z3931⟩,⟨Z518,Z1519,Z2606,Z4038⟩,⟨Z779,(R u98 Z1837 98),Z2946,Z4136⟩,⟨Z1038,(R u120 Z2053 120),Z3496,Z1038⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),(R (R (R u45 Z2302 45) u47 47) u173 173),Z3955⟩,⟨(R Z563 u79 79),(R (R Z1656 u95 95) u128 128),(R u120 Z2678 120),Z4059⟩,⟨Z795,(R u34 Z1916 34),(R (R (R Z3016 u90 90) u114 114) u126 126),Z4165⟩,⟨(R u18 Z1095 18),Z2117,Z3691,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1184,(R u111 Z2197 111),Z3896⟩,⟨Z388,(R u84 Z1440 84),(R u127 (R u111 Z2416 111) 127),Z3983⟩,⟨(R u45 Z634 45),Z1746,(R (R Z2752 u119 119) u125 125),Z4085⟩,⟨(R u18 Z896 18),(R (R Z1982 u47 47) u167 167),(R u63 Z3137 63),(R u18 Z896 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1254,Z2233,Z3916⟩,⟨(R u65 Z446 65),Z1501,Z2513,Z4023⟩,⟨Z713,Z1796,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4111⟩,⟨(R u84 (R u82 Z998 82) 84),Z2020,Z3324,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),Z2265,Z3938⟩,⟨Z525,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R Z2620 u59 59) u179 179),Z4044⟩,⟨Z783,(R u45 Z1854 45),(R (R Z2960 u123 123) u125 125),Z4141⟩,⟨Z1069,(R u120 Z2057 120),Z3582,Z1069⟩⟩,⟨⟨Z330,Z1400,(R u45 Z2332 45),(R Z3960 u126 126)⟩,⟨(R Z588 u140 140),(R u34 (R u1 Z1666 1) 34),(R u84 Z2682 84),(R Z4064 u126 126)⟩,⟨Z815,(R u34 Z1924 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z815⟩,⟨Z1142,(R u34 Z2137 34),Z3765,Z1142⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u84 Z1214 84),(R u111 Z2209 111),Z3901⟩,⟨Z401,(R (R Z1470 u31 31) u157 157),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3999⟩,⟨(R (R Z667 u79 79) u109 109),Z1766,(R (R (R Z2804 u86 86) u114 114) u126 126),Z4093⟩,⟨Z935,(R u111 Z1986 111),Z3184,Z935⟩⟩,⟨⟨(R u84 Z173 84),Z1273,Z2241,Z3922⟩,⟨(R u65 Z452 65),Z1507,(R (R Z2539 u81 81) u114 114),Z4029⟩,⟨Z719,(R u34 Z1810 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4116⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u120 Z2040 120),Z3412,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z244,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2269,Z3944⟩,⟨Z541,Z1617,Z2636,(R Z4049 u126 126)⟩,⟨Z787,(R u45 Z1872 45),Z2966,(R Z4151 u126 126)⟩,⟨(R Z1075 u81 81),(R u45 Z2070 45),Z3633,(R Z1075 u81 81)⟩⟩,⟨⟨Z342,Z1407,(R u45 Z2339 45),(R Z3966 u79 79)⟩,⟨Z606,(R u98 (R u65 Z1692 65) 98),(R u84 Z2693 84),Z4068⟩,⟨Z819,(R u98 Z1938 98),Z3111,Z819⟩,⟨(R (R Z1153 u31 31) u151 151),(R u98 Z2154 98),Z3794,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u120 Z1218 120),Z2224,Z3905⟩,⟨Z406,Z1479,(R u111 Z2462 111),Z4013⟩,⟨(R Z694 u142 142),Z1781,(R u63 Z2823 63),Z4100⟩,⟨(R u84 Z951 84),(R u111 Z1993 111),(R (R Z3200 u64 64) u190 190),(R u84 Z951 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1282 u81 81) u90 90),Z2252,Z3926⟩,⟨Z498,Z1513,(R u34 (R u18 Z2561 18) 34),Z4034⟩,⟨Z723,(R u98 Z1826 98),(R (R Z2933 u59 59) u185 185),Z4122⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u120 Z2045 120),Z3489,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z300,Z1370,(R u45 Z2293 45),Z3948⟩,⟨Z558,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R Z2645 u119 119) u123 123),Z4053⟩,⟨Z791,(R Z1900 u109 109),Z2990,(R Z4157 u126 126)⟩,⟨(R u18 Z1088 18),Z2093,Z3641,(R u18 Z1088 18)⟩⟩,⟨⟨(R Z350 u79 79),Z1426,Z2344,(R Z3970 u79 79)⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),(R Z2724 u181 181),Z4074⟩,⟨Z823,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z823⟩,⟨Z1158,(R u98 Z2161 98),Z3823,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3866⟩,⟨(R Z377 u136 136),(R u84 Z1437 84),(R (R Z2378 u109 109) u126 126),(R Z3979 u79 79)⟩,⟨(R u45 Z628 45),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z4080⟩,⟨(R u18 (R u1 Z836 1) 18),Z1961,(R u63 (R u45 Z3127 45) 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2230,Z3912⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R Z2487 u128 128),Z4020⟩,⟨Z705,Z1793,(R u120 Z2898 120),Z4106⟩,⟨Z962,Z2011,Z3317,Z962⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),Z2259,Z3934⟩,⟨Z519,Z1520,Z2613,Z4039⟩,⟨Z780,(R u98 Z1839 98),Z2947,Z4138⟩,⟨Z1063,(R u120 Z2054 120),Z3553,Z1063⟩⟩,⟨⟨Z318,Z1394,Z2329,Z3956⟩,⟨(R Z564 u79 79),(R (R Z1657 u95 95) u128 128),(R u120 Z2679 120),Z4060⟩,⟨Z796,(R u34 Z1917 34),(R (R (R Z3017 u90 90) u114 114) u126 126),(R Z4166 u126 126)⟩,⟨Z1129,(R u34 Z2119 34),Z3697,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1190,Z2198,(R Z3897 u79 79)⟩,⟨Z397,Z1447,(R u127 (R u111 Z2425 111) 127),Z3987⟩,⟨Z650,Z1751,Z2753,Z4086⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R Z1983 u47 47) u167 167),(R u63 (R u45 Z3138 45) 63),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩,⟨⟨Z139,Z1256,Z2235,(R Z3917 u126 126)⟩,⟨(R u65 Z447 65),Z1502,Z2525,Z4025⟩,⟨Z715,Z1798,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4112⟩,⟨(R u84 (R u82 Z999 82) 84),Z2026,Z3325,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),Z2266,(R Z3939 u126 126)⟩,⟨Z529,(R (R (R Z1551 u86 86) u90 90) u126 126),Z2623,Z4045⟩,⟨Z784,(R u45 Z1861 45),(R (R Z2961 u123 123) u125 125),Z4143⟩,⟨(R (R Z1070 u81 81) u86 86),Z2059,Z3602,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z332,Z1401,(R u45 Z2333 45),(R Z3963 u79 79)⟩,⟨(R Z590 u140 140),(R u34 (R u1 Z1668 1) 34),(R u120 Z2690 120),Z4065⟩,⟨Z816,(R u98 Z1932 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z816⟩,⟨Z1145,(R u98 Z2145 98),Z3771,Z1145⟩⟩⟩,⟨⟨⟨Z88,(R u120 (R u84 Z1215 84) 120),(R u111 Z2214 111),Z3902⟩,⟨Z403,(R (R Z1471 u31 31) u157 157),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4005⟩,⟨(R (R Z668 u79 79) u109 109),Z1769,(R u63 Z2817 63),Z4094⟩,⟨(R u84 Z948 84),Z1988,Z3196,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z177 84),Z1274,Z2242,Z3923⟩,⟨Z455,Z1509,(R u34 (R u18 Z2551 18) 34),Z4031⟩,⟨Z720,(R u34 Z1811 34),Z2912,Z4118⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2041,Z3417,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z275,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2271,Z3945⟩,⟨Z546,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2641 u119 119) u123 123),Z4050⟩,⟨Z788,Z1875,Z2972,Z4153⟩,⟨(R u18 Z1077 18),(R u45 Z2076 45),Z3635,(R u18 Z1077 18)⟩⟩,⟨⟨Z345,Z1413,Z2341,(R Z3967 u79 79)⟩,⟨Z612,(R u98 (R u65 Z1694 65) 98),Z2700,Z4070⟩,⟨Z820,(R u98 Z1942 98),Z3112,Z820⟩,⟨(R (R Z1154 u31 31) u151 151),(R u98 Z2157 98),Z3799,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u84 Z1225 84),Z2226,Z3906⟩,⟨(R u1 Z414 1),Z1481,(R u111 Z2463 111),(R Z4015 u126 126)⟩,⟨(R Z695 u142 142),Z1782,(R u63 Z2824 63),(R Z4101 u126 126)⟩,⟨(R u84 Z952 84),(R u111 Z1995 111),(R (R Z3201 u64 64) u190 190),(R u84 Z952 84)⟩⟩,⟨⟨Z194,(R (R Z1283 u81 81) u90 90),Z2253,Z3927⟩,⟨(R (R Z509 u66 66) u90 90),Z1514,Z2594,Z4035⟩,⟨Z735,(R u98 Z1827 98),(R (R Z2934 u59 59) u185 185),(R Z4123 u126 126)⟩,⟨Z1023,(R u120 Z2047 120),Z3491,Z1023⟩⟩,⟨⟨Z308,(R (R Z1389 u95 95) u123 123),(R (R (R u45 Z2297 45) u47 47) u173 173),Z3949⟩,⟨(R Z559 u79 79),(R Z1653 u95 95),(R (R Z2646 u119 119) u123 123),Z4054⟩,⟨Z792,Z1905,Z2991,Z4159⟩,⟨(R u18 Z1089 18),Z2106,Z3642,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z351 u79 79),Z1427,Z2345,(R Z3972 u79 79)⟩,⟨Z617,(R u98 Z1730 98),(R Z2726 u181 181),Z4076⟩,⟨(R Z825 u79 79),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),(R Z825 u79 79)⟩,⟨Z1161,(R u98 Z2163 98),Z3824,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3868⟩,⟨(R Z378 u136 136),(R u84 Z1438 84),(R (R Z2379 u109 109) u126 126),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u45 Z631 45),(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z4081⟩,⟨(R u18 (R u1 Z838 1) 18),Z1970,(R u63 Z3128 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1247,Z2231,Z3913⟩,⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),Z2488,Z4021⟩,⟨Z706,Z1794,(R u120 Z2901 120),Z4108⟩,⟨Z963,Z2013,Z3318,Z963⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),Z2261,Z3935⟩,⟨Z522,Z1525,(R (R Z2615 u59 59) u179 179),Z4041⟩,⟨Z781,Z1850,Z2958,Z4139⟩,⟨Z1064,Z2055,Z3559,Z1064⟩⟩,⟨⟨Z320,Z1395,(R u45 Z2330 45),Z3958⟩,⟨Z565,Z1659,(R u120 (R u84 Z2680 84) 120),Z4062⟩,⟨Z797,(R u34 Z1922 34),Z3071,(R Z4167 u126 126)⟩,⟨Z1133,(R u34 Z2125 34),Z3729,Z1133⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1196,(R u111 Z2201 111),Z3898⟩,⟨Z398,Z1452,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3993⟩,⟨Z652,Z1754,(R Z2776 u56 56),Z4091⟩,⟨Z917,(R (R Z1984 u47 47) u167 167),(R u63 Z3139 63),Z917⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1259,Z2236,Z3918⟩,⟨(R u65 Z449 65),Z1503,(R (R Z2537 u81 81) u114 114),Z4026⟩,⟨Z717,Z1799,(R u120 (R Z2908 u119 119) 120),(R Z4113 u126 126)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2029,Z3328,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2267,(R Z3940 u79 79)⟩,⟨Z530,(R (R (R Z1552 u86 86) u90 90) u126 126),Z2624,Z4047⟩,⟨Z785,(R u45 Z1866 45),(R (R Z2964 u123 123) u125 125),Z4147⟩,⟨(R (R Z1072 u81 81) u86 86),Z2064,Z3603,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z333,Z1404,(R u45 Z2335 45),(R Z3964 u79 79)⟩,⟨Z598,(R u34 (R u1 Z1669 1) 34),(R u120 (R u84 Z2691 84) 120),Z4066⟩,⟨Z817,(R u98 Z1936 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z817⟩,⟨Z1148,(R u98 Z2148 98),Z3773,Z1148⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1216,(R Z2220 u123 123),Z3903⟩,⟨Z404,(R (R Z1473 u31 31) u157 157),(R (R (R Z2459 u47 47) u64 64) u176 176),Z4007⟩,⟨(R (R Z670 u79 79) u109 109),Z1778,(R u63 Z2820 63),Z4097⟩,⟨(R u84 Z949 84),(R u111 Z1989 111),(R (R Z3198 u64 64) u190 190),(R u84 Z949 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1277,Z2249,Z3924⟩,⟨(R Z484 u2 2),Z1510,(R u34 (R u18 Z2557 18) 34),Z4032⟩,⟨Z721,(R u34 Z1814 34),Z2919,Z4119⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u120 Z2043 120),Z3418,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z288,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2282 45),Z3946⟩,⟨Z548,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z2642 u119 119) u123 123),Z4051⟩,⟨Z789,Z1881,Z2978,Z4155⟩,⟨(R u18 Z1081 18),(R u45 Z2077 45),Z3637,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z347 u79 79),(R Z1418 u20 20),Z2342,(R Z3968 u79 79)⟩,⟨Z613,(R u98 (R u65 Z1695 65) 98),Z2701,Z4071⟩,⟨Z821,(R u98 Z1943 98),Z3113,Z821⟩,⟨(R (R Z1155 u31 31) u151 151),(R u98 Z2158 98),Z3813,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u120 (R u84 Z1226 84) 120),Z2227,Z3907⟩,⟨(R u1 Z420 1),Z1490,(R u111 Z2466 111),Z4017⟩,⟨Z700,Z1789,(R u63 Z2826 63),(R Z4102 u126 126)⟩,⟨(R u84 Z953 84),(R u111 Z1999 111),(R (R Z3203 u64 64) u190 190),(R u84 Z953 84)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1285 u81 81) u90 90),Z2254,Z3928⟩,⟨(R (R Z510 u66 66) u90 90),Z1515,Z2600,Z4036⟩,⟨Z777,(R u98 Z1828 98),(R (R Z2935 u59 59) u185 185),Z4133⟩,⟨Z1025,(R u120 Z2051 120),Z3493,Z1025⟩⟩,⟨⟨Z309,(R (R Z1390 u95 95) u123 123),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3950⟩,⟨(R Z560 u79 79),(R (R Z1654 u95 95) u128 128),Z2647,Z4056⟩,⟨Z793,(R u34 Z1906 34),Z2994,Z4160⟩,⟨(R u18 Z1093 18),(R Z2112 u109 109),Z3644,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z352 u79 79),(R u84 Z1428 84),Z2368,(R Z3975 u79 79)⟩,⟨Z618,(R u98 Z1731 98),Z2732,Z4077⟩,⟨(R Z827 u79 79),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),(R Z827 u79 79)⟩,⟨Z1167,Z2166,Z3848,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3895⟩,⟨Z383,Z1439,(R u127 (R u111 Z2414 111) 127),Z3981⟩,⟨(R u45 Z633 45),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2750 u119 119) u125 125),Z4082⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u167 167),(R u63 (R u45 Z3136 45) 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2232,Z3915⟩,⟨(R u65 Z443 65),Z1500,Z2511,Z4022⟩,⟨Z710,Z1795,(R u120 Z2904 120),Z4109⟩,⟨(R u84 (R u82 Z997 82) 84),Z2016,Z3323,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),Z2262,Z3937⟩,⟨Z524,Z1529,(R (R Z2616 u59 59) u179 179),Z4042⟩,⟨Z782,Z1852,(R (R Z2959 u123 123) u125 125),(R Z4140 u126 126)⟩,⟨Z1065,(R u120 Z2056 120),Z3560,Z1065⟩⟩,⟨⟨Z329,Z1398,(R u45 Z2331 45),Z3959⟩,⟨Z571,(R u34 (R u1 Z1663 1) 34),Z2681,Z4063⟩,⟨Z814,(R u34 Z1923 34),Z3087,Z814⟩,⟨Z1136,(R u34 Z2131 34),Z3756,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1213 84),(R u111 Z2207 111),Z3900⟩,⟨Z400,(R (R Z1469 u31 31) u157 157),Z2435,Z3995⟩,⟨(R (R Z666 u79 79) u109 109),Z1763,(R u120 Z2782 120),Z4092⟩,⟨Z934,Z1985,(R u63 (R u45 Z3140 45) 63),Z934⟩⟩,⟨⟨Z172,Z1260,Z2240,(R Z3919 u79 79)⟩,⟨(R u65 Z450 65),Z1504,(R (R Z2538 u81 81) u114 114),Z4028⟩,⟨Z718,(R u34 Z1800 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4115⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2034 u56 56),Z3351,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z239 65),Z1344,Z2268,Z3943⟩,⟨Z531,Z1606,Z2630,Z4048⟩,⟨Z786,(R u45 Z1867 45),Z2965,Z4149⟩,⟨(R (R Z1074 u81 81) u86 86),(R u45 Z2065 45),Z3632,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z336,Z1406,(R u45 Z2337 45),(R Z3965 u79 79)⟩,⟨Z604,(R u98 (R u65 Z1689 65) 98),(R u120 (R u84 Z2692 84) 120),Z4067⟩,⟨Z818,(R u98 Z1937 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z818⟩,⟨(R (R Z1150 u31 31) u151 151),(R u98 Z2151 98),Z3774,(R (R Z1150 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u120 Z1217 120),Z2223,Z3904⟩,⟨Z405,Z1478,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4011⟩,⟨Z671,Z1780,(R u63 Z2821 63),Z4099⟩,⟨(R u84 Z950 84),Z1991,(R (R Z3199 u64 64) u190 190),(R u84 Z950 84)⟩⟩,⟨⟨Z185,Z1280,Z2250,Z3925⟩,⟨Z486,Z1512,(R u34 (R u18 Z2560 18) 34),(R Z4033 u126 126)⟩,⟨Z722,(R u34 Z1815 34),Z2922,Z4121⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2044,Z3488,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u45 Z2284 45),Z3947⟩,⟨Z554,(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z2643 u119 119),Z4052⟩,⟨Z790,Z1894,Z2989,Z4156⟩,⟨(R u18 Z1087 18),Z2088,Z3639,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z348 u79 79),(R u84 Z1425 84),Z2343,(R Z3969 u79 79)⟩,⟨Z615,(R u34 Z1719 34),Z2703,Z4073⟩,⟨Z822,(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),Z822⟩,⟨Z1156,(R u98 Z2160 98),Z3816,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 (R u84 Z1227 84) 120),Z2228,Z3909⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),(R u111 Z2468 111),Z4018⟩,⟨Z701,Z1791,(R Z2829 u56 56),Z4103⟩,⟨Z960,(R u111 Z2002 111),(R u63 Z3238 63),Z960⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1286 u81 81) u90 90),Z2257,Z3929⟩,⟨Z512,Z1516,Z2604,Z4037⟩,⟨Z778,(R u98 Z1836 98),(R (R Z2938 u59 59) u185 185),Z4135⟩,⟨Z1037,Z2052,Z3495,Z1037⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),(R (R (R u45 Z2300 45) u47 47) u173 173),Z3952⟩,⟨(R Z561 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z2670 u20 20) u56 56),Z4057⟩,⟨Z794,(R u34 Z1910 34),(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z4161 u126 126)⟩,⟨(R u18 Z1094 18),(R Z2116 u109 109),Z3661,(R u18 Z1094 18)⟩⟩,⟨⟨Z353,(R u84 Z1429 84),Z2370,(R Z3976 u79 79)⟩,⟨Z621,(R u98 Z1732 98),Z2733,(R Z4078 u126 126)⟩,⟨(R Z828 u79 79),Z1955,(R u63 Z3125 63),(R Z828 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,Z3849,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
