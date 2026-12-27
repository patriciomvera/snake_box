import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023593) (lf 134156727894226) (lf 141838208024582)) (node (lf 7674638256168252850312) (lf 5436416071) (lf 3227973) (lf 7674638256168252850312)) (node (lf 121506572230797) (lf 14295916693) (lf 131954281152576) (lf 121506572230797)) (node (lf 495422350444281870) (lf 1859683) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 110511187435657) (lf 549472143847866394) (lf 7986896999) (lf 110511187435657)) (node (lf 10268876947) (lf 6241755149) (lf 131951059927056) (lf 10268876947)) (node (lf 4362346525) (lf 972895731106496662) (lf 136353804124246) (lf 4362346525)) (node (lf 106114751783057) (lf 127008761233574) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 112710479126669) (lf 1548475) (lf 8255332411) (lf 112710479126669)) (node (lf 118209782161559) (lf 62128917192783) (lf 128653330300956) (lf 118209782161559)) (node (lf 123708011454621) (lf 123709622493337) (lf 133056611369066) (lf 123708011454621)) (node (lf 16308986035) (lf 129758144512170) (lf 16308986035) (lf 16308986035))) (node (node (lf 113811198697607) (lf 106115221553312) (lf 8658034753) (lf 113811198697607)) (node (lf 1269787) (lf 132505178546321) (lf 133053121708086) (lf 1269787)) (node (lf 126456052375686) (lf 14832738461) (lf 126456052375686) (lf 126456052375686)) (node (lf 1098981675520901268) (lf 7449927727) (lf 1098981675520901268) (lf 1098981675520901268)))) (node (node (node (lf 9799024774) (lf 16711622839) (lf 2007157) (lf 9799024774)) (node (lf 5570256915) (lf 14564335817) (lf 3252619) (lf 5570256915)) (node (lf 6936696433977169445004) (lf 16443482325) (lf 1687630) (lf 6936696433977169445004)) (node (lf 97318524477583) (lf 16242262243) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 1812062219) (lf 103366643826858) (lf 7986798647) (lf 1812062219)) (node (lf 1237015) (lf 15906513101) (lf 105563317338136) (lf 1237015)) (node (lf 6509830169) (lf 66526426882073) (lf 1966192) (lf 6509830169)) (node (lf 105564995960976) (lf 132506789404873) (lf 105564995960976) (lf 105564995960976))) (node (node (lf 1171471) (lf 12953559197) (lf 16376496348) (lf 1171471)) (node (lf 963870386017198226) (lf 132505178595533) (lf 128654538260526) (lf 963870386017198226)) (node (lf 123708011454609) (lf 136904298930329) (lf 136355683172466) (lf 123708011454609)) (node (lf 133602945163411) (lf 132507057873101) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 927837190347636870) (lf 1745101) (lf 3162371) (lf 927837190347636870)) (node (lf 10404224881745549475850) (lf 63227757764691) (lf 1523770) (lf 10404224881745549475850)) (node (lf 102816082649227) (lf 1761487) (lf 102816082649227) (lf 102816082649227)) (node (lf 531455546046693398) (lf 132507057856721) (lf 531455546046693398) (lf 531455546046693398)))) (node (node (node (lf 9597689991) (lf 12953526425) (lf 2007283) (lf 9597689991)) (node (lf 10403111059) (lf 15638012041) (lf 95667175669776) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 531473140380483606) (lf 131955220676686) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 4353927054535982366758) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 10403045515) (lf 102816283967642) (lf 4722911483303528431672) (lf 10403045515)) (node (lf 3691175955) (lf 495439394686681102) (lf 123155503644696) (lf 3691175955)) (node (lf 53328528777241) (lf 136903762043093) (lf 128657893703776) (lf 53328528777241)) (node (lf 1466419) (lf 131957033582792) (lf 1466419) (lf 1466419))) (node (node (lf 3154239495) (lf 576496490458316832) (lf 1056891) (lf 3154239495)) (node (lf 101715631349911) (lf 132506252353743) (lf 105565330604086) (lf 101715631349911)) (node (lf 19596148776) (lf 1810525) (lf 19596148776) (lf 19596148776)) (node (lf 1466517) (lf 7584211051) (lf 1466517) (lf 1466517))) (node (node (lf 114908697059469) (lf 127007486189767) (lf 3244303) (lf 114908697059469)) (node (lf 102265051635858) (lf 133605092909203) (lf 133053390143546) (lf 102265051635858)) (node (lf 102266259726474) (lf 576514084792107040) (lf 102266259726474) (lf 102266259726474)) (node (lf 101167352135846) (lf 132506990739664) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 13355901063) (lf 1531963) (lf 8121147507) (lf 13355901063)) (node (lf 14161240211) (lf 128656686547147) (lf 113259361976336) (lf 14161240211)) (node (lf 2147663886) (lf 14564384967) (lf 123159664394326) (lf 2147663886)) (node (lf 35737416622097) (lf 127008828350631) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624369291) (lf 1423171021246398492) (lf 136905573990584) (lf 13624369291)) (node (lf 100615582834835) (lf 13893165199) (lf 105563585773596) (lf 100615582834835)) (node (lf 106113677893785) (lf 136903762043081) (lf 131956831289446) (lf 106113677893785)) (node (lf 12550856883) (lf 130307900334251) (lf 12550856883) (lf 12550856883))) (node (node (lf 96216999387271) (lf 106115288670369) (lf 974959) (lf 96216999387271)) (node (lf 7969822190145161576596) (lf 123709085556881) (lf 123157516910646) (lf 7969822190145161576596)) (node (lf 127005875364007) (lf 15101305037) (lf 127005875364007) (lf 127005875364007)) (node (lf 2007225) (lf 7449960551) (lf 2007225) (lf 2007225))) (node (node (lf 114910844690577) (lf 127008023044231) (lf 3309861) (lf 114910844690577)) (node (lf 51131384569883) (lf 6241820755) (lf 1572928) (lf 51131384569883)) (node (lf 4094009387) (lf 15101305041) (lf 4094009387) (lf 4094009387)) (node (lf 1515577) (lf 1990771) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1138823) (lf 66524816023577) (lf 134156727894194) (lf 1138823)) (node (lf 7674638256168252833928) (lf 14027399367) (lf 3244381) (lf 7674638256168252833928)) (node (lf 121506840682645) (lf 14832836821) (lf 133053792796736) (lf 121506840682645)) (node (lf 495422350444249102) (lf 133606435250403) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 109960827576454) (lf 549472143847800858) (lf 7986896983) (lf 109960827576454)) (node (lf 10537345173) (lf 14027432139) (lf 136349106503696) (lf 10537345173)) (node (lf 6509830173) (lf 1777753) (lf 1835104) (lf 6509830173)) (node (lf 132504104607919) (lf 1908841) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 112159850864778) (lf 12685107357) (lf 8255266875) (lf 112159850864778)) (node (lf 118209782145171) (lf 53331750412305) (lf 136349911810076) (lf 118209782145171)) (node (lf 106113677861009) (lf 136903762026649) (lf 136355146301546) (lf 106113677861009)) (node (lf 16308920467) (lf 129758144315562) (lf 16308920467) (lf 16308920467))) (node (node (lf 783705509597364358) (lf 178126521466952) (lf 8657969249) (lf 783705509597364358)) (node (lf 3959660571) (lf 132506252353681) (lf 136351656640566) (lf 3959660571)) (node (lf 3825541159) (lf 1008927826794610844) (lf 3825541159) (lf 3825541159)) (node (lf 1499191) (lf 7449731119) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 106115288719513) (lf 16712114419) (lf 2617368583)) (node (lf 10134659219) (lf 15638077641) (lf 3187075) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 14832803989) (lf 123159127523406) (lf 8117414157133615939732)) (node (lf 96768768688294) (lf 1892455) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 2885902347) (lf 103366643826842) (lf 7986667575) (lf 2885902347)) (node (lf 3691192343) (lf 15906611405) (lf 113259898847256) (lf 3691192343)) (node (lf 4362346513) (lf 66526963769429) (lf 1982578) (lf 4362346513)) (node (lf 131954281685166) (lf 136904835915977) (lf 131954281685166) (lf 131954281685166))) (node (node (lf 3154255887) (lf 1548445) (lf 16376496316) (lf 3154255887)) (node (lf 963870386017198214) (lf 114912858316945) (lf 131953073193006) (lf 963870386017198214)) (node (lf 1008894837687255184) (lf 136903761928345) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 133603213598867) (lf 15906726093) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1187857) (lf 14228750536) (lf 3187075) (lf 1187857)) (node (lf 102814874558611) (lf 63227757748243) (lf 123157785346106) (lf 102814874558611)) (node (lf 129205167055019) (lf 15034138830) (lf 129205167055019) (lf 129205167055019)) (node (lf 531455546046595094) (lf 132507057856689) (lf 531455546046595094) (lf 531455546046595094)))) (node (node (node (lf 10134610055) (lf 16711688377) (lf 16712114389) (lf 10134610055)) (node (lf 12013723795) (lf 1663051) (lf 100065222246416) (lf 12013723795)) (node (lf 1812127759) (lf 531473140380385302) (lf 133054732320846) (lf 1812127759)) (node (lf 1450033) (lf 128108608643271) (lf 1450033) (lf 1450033))) (node (node (lf 11476787339) (lf 1548349) (lf 4722911483302723125304) (lf 11476787339)) (node (lf 5838659603) (lf 14027448523) (lf 131951596797976) (lf 5838659603)) (node (lf 53330676293661) (lf 119311441764505) (lf 131956428636256) (lf 53330676293661)) (node (lf 32439284424723) (lf 136355080093896) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 5301985295) (lf 576496490458251296) (lf 1056879) (lf 5301985295)) (node (lf 119307817394327) (lf 123709085573265) (lf 113261912113206) (lf 119307817394327)) (node (lf 1368103) (lf 1567303803253391388) (lf 1368103) (lf 1368103)) (node (lf 2007219) (lf 7584211047) (lf 2007219) (lf 2007219))) (node (node (lf 88520417992841) (lf 113812943986823) (lf 3244315) (lf 88520417992841)) (node (lf 102265051635850) (lf 133055269994707) (lf 136351925076026) (lf 102265051635850)) (node (lf 128655344124075) (lf 576514084792041504) (lf 128655344124075) (lf 128655344124075)) (node (lf 101167352135830) (lf 132506990739632) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 13356032135) (lf 33539064487963) (lf 8121147495) (lf 13356032135)) (node (lf 14161436819) (lf 113263389532298) (lf 1179664) (lf 14161436819)) (node (lf 1318945) (lf 14564384919) (lf 126458199326806) (lf 1318945)) (node (lf 62126769446959) (lf 127558852821190) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13624500363) (lf 12953559227) (lf 136904768684216) (lf 13624500363)) (node (lf 118207768879251) (lf 936862535504150670) (lf 113260167282716) (lf 118207768879251)) (node (lf 123705863938201) (lf 119311441666201) (lf 133056342933606) (lf 123705863938201)) (node (lf 12282388627) (lf 130307900137643) (lf 12282388627) (lf 12282388627))) (node (node (lf 113809185431687) (lf 106115490054320) (lf 70376932425838) (lf 113809185431687)) (node (lf 7969822186296669536392) (lf 132505178579089) (lf 126456051843126) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 123709890863261) (lf 127005338427527) (lf 127005338427527)) (node (lf 1548437) (lf 7449960527) (lf 1548437) (lf 1548437))) (node (node (lf 6493974569610265067656) (lf 1035945575865450695) (lf 3309875) (lf 6493974569610265067656)) (node (lf 103914654638235) (lf 14564368595) (lf 123158187999296) (lf 103914654638235)) (node (lf 1433647) (lf 15101304993) (lf 1433647) (lf 1433647)) (node (lf 35737953558553) (lf 67627817787443) (lf 35737953558553) (lf 35737953558553))))) (node (node (node (node (lf 1204359) (lf 12953526455) (lf 134156727763122) (lf 1204359)) (node (lf 1812127763) (lf 14564270279) (lf 3318163) (lf 1812127763)) (node (lf 103914654638221) (lf 16443449557) (lf 136352327729216) (lf 103914654638221)) (node (lf 495421800352890894) (lf 15705358563) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 109961364447366) (lf 103916399648939) (lf 7986896951) (lf 109961364447366)) (node (lf 117108525703317) (lf 14832738507) (lf 85772107743256) (lf 117108525703317)) (node (lf 2214797329) (lf 66526963769431) (lf 1884262) (lf 2214797329)) (node (lf 132503030849681) (lf 66528037642343) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 112160656171146) (lf 12953559197) (lf 16443613405) (lf 112160656171146)) (node (lf 118209782145159) (lf 62128917192777) (lf 105564793733166) (lf 118209782145159)) (node (lf 123705863905425) (lf 136904298930377) (lf 133057014022256) (lf 123705863905425)) (node (lf 102816619585683) (lf 129207784521898) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 927837190414786698) (lf 1679561) (lf 8657969217) (lf 927837190414786698)) (node (lf 3959644179) (lf 8855446076609772716176) (lf 113262180548666) (lf 3959644179)) (node (lf 1400875) (lf 1843415) (lf 1400875) (lf 1400875)) (node (lf 31339772698647) (lf 1974385) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 4764852231) (lf 136902151184567) (lf 16712114419) (lf 4764852231)) (node (lf 10403094675) (lf 15638143177) (lf 83572547584016) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 9003002018649834406036) (lf 126457662455886) (lf 8117414157133615939724)) (node (lf 96768768688270) (lf 4353927054535982596166) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 10403029131) (lf 103366643761306) (lf 2039929) (lf 10403029131)) (node (lf 5838675991) (lf 15906480269) (lf 117657945423896) (lf 5838675991)) (node (lf 6509830161) (lf 66526963769417) (lf 2031736) (lf 6509830161)) (node (lf 131953275027600) (lf 136905372803273) (lf 131953275027600) (lf 131953275027600))) (node (node (lf 5301739535) (lf 1581121) (lf 16376365244) (lf 5301739535)) (node (lf 963870385950048390) (lf 132505178595529) (lf 136351119769646) (lf 963870385950048390)) (node (lf 1008911880453062808) (lf 8265118743802991411352) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1515699) (lf 16175177933) (lf 1515699) (lf 1515699))) (node (node (lf 2951695242168969052172) (lf 1630279) (lf 3227907) (lf 2951695242168969052172)) (node (lf 102814874558603) (lf 133605092925651) (lf 128655343566906) (lf 102814874558603)) (node (lf 129204361715851) (lf 1843297) (lf 129204361715851) (lf 129204361715851)) (node (lf 531454995955236886) (lf 132507057660081) (lf 531454995955236886) (lf 531454995955236886)))) (node (node (node (lf 11208351879) (lf 16711622809) (lf 2040053) (lf 11208351879)) (node (lf 14161207443) (lf 129206509478091) (lf 102264245534736) (lf 14161207443)) (node (lf 2147696662) (lf 531472590289027094) (lf 136353267253326) (lf 2147696662)) (node (lf 35737416622125) (lf 128108608643239) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 13624270987) (lf 35738222026797) (lf 136905574121688) (lf 13624270987)) (node (lf 3691175943) (lf 14027448519) (lf 133051108442136) (lf 3691175943)) (node (lf 53330676293657) (lf 123709622509769) (lf 136354475212896) (lf 53330676293657)) (node (lf 63225878470707) (lf 136355549880520) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 81605370723237347941498886) (lf 576496490189815840) (lf 1007735) (lf 81605370723237347941498886)) (node (lf 6789122479188201341064) (lf 132505178595473) (lf 117659958689846) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 15101305045) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548473) (lf 7584211023) (lf 1548473) (lf 1548473))) (node (node (lf 97317584773257) (lf 127008023109831) (lf 3178789) (lf 97317584773257)) (node (lf 102264984453258) (lf 117661972979858) (lf 113262583201856) (lf 102264984453258)) (node (lf 128654538793098) (lf 576514084523606048) (lf 128654538793098) (lf 128654538793098)) (node (lf 101167352037526) (lf 132506990543024) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 7305658333200028598407) (lf 33539064422427) (lf 8121147479) (lf 7305658333200028598407)) (node (lf 7748434236364146507923) (lf 128656552321162) (lf 123154966773776) (lf 7748434236364146507923)) (node (lf 2214830105) (lf 14430134423) (lf 131955757547606) (lf 2214830105)) (node (lf 62125695688721) (lf 127558852821158) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 7453250302387237781643) (lf 12953559227) (lf 1121530463204868280) (lf 7453250302387237781643)) (node (lf 100615582834823) (lf 1712209) (lf 1277980) (lf 100615582834823)) (node (lf 106113677893777) (lf 136903762043033) (lf 136354877866086) (lf 106113677893777)) (node (lf 16308953267) (lf 129207851638955) (lf 16308953267) (lf 16308953267))) (node (node (lf 113811198713999) (lf 106115490054304) (lf 8658034801) (lf 113811198713999)) (node (lf 7969822190145161576584) (lf 132506252353737) (lf 128655075131446) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 15101304989) (lf 127005875298439) (lf 127005875298439)) (node (lf 2007229) (lf 7449960495) (lf 2007229) (lf 2007229))) (node (node (lf 7674638247921714299016) (lf 963883583378350214) (lf 3277117) (lf 7674638247921714299016)) (node (lf 121506840682651) (lf 14832804051) (lf 126456722931776) (lf 121506840682651)) (node (lf 26941189349391) (lf 15101272225) (lf 26941189349391) (lf 26941189349391)) (node (lf 66524816023607) (lf 64329148424243) (lf 66524816023607) (lf 66524816023607))))) (node (node (node (node (lf 1204363) (lf 12416639129) (lf 133605831098546) (lf 1204363)) (node (lf 3422773267) (lf 15638012103) (lf 3285391) (lf 3422773267)) (node (lf 121508719763613) (lf 14564368533) (lf 117661569302606) (lf 121508719763613)) (node (lf 97318524510375) (lf 16242229475) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 1138699) (lf 102816351084699) (lf 7986798679) (lf 1138699)) (node (lf 954848893111279762) (lf 14832771277) (lf 100065759117336) (lf 954848893111279762)) (node (lf 4362346521) (lf 53332287348761) (lf 1917034) (lf 4362346521)) (node (lf 132504104607889) (lf 136905372803303) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 112160656195725) (lf 1581245) (lf 15906611389) (lf 112160656195725)) (node (lf 963853893275631750) (lf 62128917192721) (lf 1425454) (lf 963853893275631750)) (node (lf 123708011454617) (lf 123709622395033) (lf 136355548954736) (lf 123708011454617)) (node (lf 133603213631667) (lf 16175177963) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 927837190414786694) (lf 1745097) (lf 8657838145) (lf 927837190414786694)) (node (lf 3959644171) (lf 1728595) (lf 117660227125306) (lf 3959644171)) (node (lf 58827831894059) (lf 1843407) (lf 58827831894059) (lf 58827831894059)) (node (lf 531455546046693414) (lf 62129856716849) (lf 531455546046693414) (lf 531455546046693414)))) (node (node (node (lf 2617434119) (lf 136901614297241) (lf 16443662549) (lf 2617434119)) (node (lf 12013707411) (lf 14564270217) (lf 85771570872336) (lf 12013707411)) (node (lf 8117414155484147122316) (lf 1761367) (lf 128656685744206) (lf 8117414155484147122316)) (node (lf 96768768655502) (lf 4353927054535982596134) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 13624254603) (lf 846779546229620890) (lf 4722911483303528562744) (lf 13624254603)) (node (lf 47832447000599) (lf 1695823) (lf 1245208) (lf 47832447000599)) (node (lf 6510092321) (lf 66526963769369) (lf 126458870415456) (lf 6510092321)) (node (lf 131954281685136) (lf 136355549880550) (lf 131954281685136) (lf 131954281685136))) (node (node (lf 3154239499) (lf 576496490458316848) (lf 15839494332) (lf 3154239499)) (node (lf 88520954929301) (lf 114912858284177) (lf 102266795671606) (lf 88520954929301)) (node (lf 1008911880453062800) (lf 9150593986187708924056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1548467) (lf 131957302051020) (lf 1548467) (lf 1548467))) (node (node (lf 79724190736521) (lf 56630687948871) (lf 3293443) (lf 79724190736521)) (node (lf 85772310036618) (lf 133604958691475) (lf 131953878499386) (lf 85772310036618)) (node (lf 129205167022219) (lf 576514084792107088) (lf 129205167022219) (lf 129205167022219)) (node (lf 100617327796375) (lf 132506789224625) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 11208417415) (lf 136902151184537) (lf 2007253) (lf 11208417415)) (node (lf 12013756563) (lf 129206509461643) (lf 105562780467216) (lf 12013756563)) (node (lf 2147696654) (lf 14564384979) (lf 1753174) (lf 2147696654)) (node (lf 35737416622121) (lf 128108608413863) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11476885643) (lf 35738222026781) (lf 136905574121656) (lf 11476885643)) (node (lf 5838921751) (lf 14027448463) (lf 136349643374616) (lf 5838921751)) (node (lf 88521223381137) (lf 136904298930391) (lf 128658296356966) (lf 88521223381137)) (node (lf 1378164162030886930) (lf 130307900334283) (lf 1378164162030886930) (lf 1378164162030886930))) (node (node (lf 96216999387275) (lf 106115557105825) (lf 1007727) (lf 96216999387275)) (node (lf 7969714099905612644488) (lf 132506252353741) (lf 1490998) (lf 7969714099905612644488)) (node (lf 100617059360903) (lf 123709890928797) (lf 100617059360903) (lf 100617059360903)) (node (lf 1515669) (lf 7584210991) (lf 1515669) (lf 1515669))) (node (node (lf 114910844559497) (lf 127007486173319) (lf 3260709) (lf 114910844559497)) (node (lf 1286173) (lf 133055269986450) (lf 117660629778496) (lf 1286173)) (node (lf 128655344099466) (lf 15101305049) (lf 128655344099466) (lf 128655344099466)) (node (lf 100617260679318) (lf 132506722107568) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 84122371432583) (lf 67624059232283) (lf 8121147447) (lf 84122371432583)) (node (lf 86321931657363) (lf 6241787981) (lf 128652524994576) (lf 86321931657363)) (node (lf 2214830097) (lf 118211661586583) (lf 133055269191766) (lf 2214830097)) (node (lf 62126769446929) (lf 127558852591782) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 86321394720907) (lf 12685107357) (lf 8255332459) (lf 86321394720907)) (node (lf 118207768879239) (lf 53331750412361) (lf 123155772080156) (lf 118207768879239)) (node (lf 123705863938193) (lf 136904298930389) (lf 131957099724906) (lf 123705863938193)) (node (lf 12550824083) (lf 129758144512202) (lf 12550824083) (lf 12550824083))) (node (node (lf 113811198697611) (lf 106115489988768) (lf 8658034785) (lf 113811198697611)) (node (lf 7969822190145161560200) (lf 123709085524113) (lf 131953610063926) (lf 7969822190145161560200)) (node (lf 126455515504774) (lf 14832803997) (lf 126455515504774) (lf 126455515504774)) (node (lf 2007189) (lf 7449927759) (lf 2007189) (lf 2007189))) (node (node (lf 7674638256168252850316) (lf 1035941177416278150) (lf 3178821) (lf 7674638256168252850316)) (node (lf 103914386186381) (lf 16443416787) (lf 128655746220096) (lf 103914386186381)) (node (lf 26941189316623) (lf 1013430876934635680) (lf 26941189316623) (lf 26941189316623)) (node (lf 66524279136281) (lf 67627683438643) (lf 66524279136281) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6760ce819f0989 0x674248819b092d 0xf4c1ea850c833b 0x1246144826a833f) (w 0x952262c04b0301 0xcbc259454b8332 0x8aa2a6c5470a66 0xcec135454f81c2)) (q (w 0x154609783748677 0xe3a2a9c1fd03cd 0x155e0f8855582a6 0x9aa2acc55503ed) (w 0x642165c2cb059e 0x55c0fa42cf82d6 0x66c12a455b817a 0x157e22184e88abb))) (q (q (w 0x158620d841d0a35 0x158e1e883d90a71 0x158429e84270a41 0x107421584e28ac3) (w 0x148420f84d48acb 0x107c26d45678aca 0x10a429e44db8836 0x60226dc4db09c6)) (q (w 0x4ac24e456982ce 0x72c004456b825e 0x145c13a85248adb 0xa1c1cb83b28adf) (w 0xe461d28390872f 0xfc22b8c0ab0231 0x5641ce4573878e 0x15de19e843a8aeb)))) (q (q (q (w 0xefa2bcc40b0809 0x119c27c457b878e 0x3b4004457d8a46 0xd54135457f81d6) (w 0xccc19d435986b2 0xcee0ac818a8667 0x3c22c0c3670a11 0x882078c0f3000e)) (q (w 0x10ac26840f38362 0x102c21c458389ee 0x8ac01b82288b0b 0x16260b583c28b0f) (w 0x100a2c5c1a304b5 0x102c21a458d8816 0x117423185348b1f 0x13ec22f85048b23))) (q (q (w 0x119c23085348b27 0x117c27145938b26 0x157c293459589b2 0x165e0ac81908abf) (w 0x14f6297845f0a79 0xfd41f9828b0765 0xf641e9853e8b33 0x109c210851e8b37)) (q (w 0x14cc22f8546884f 0x7140f945918b22 0xa341fb459d8172 0xf74265459f8512) (w 0xf4426445a18a7e 0xb92264c5a107ae 0x88a2d0c26704d2 0x6d411045a382ce))))) (q (q (q (q (w 0x97c0c981808443 0x7340ea822a8b4b 0x122e24584688b4f 0x16a60a8800108ea) (w 0x11a623584690001 0x7aa235c1fb03d5 0x64c12a45ab82a6 0x7ec0fe84b68b5b)) (q (w 0x13cc0b384cc8b5f 0x16c60ff8430899b 0xf122d9c2cd04d5 0x9522dac0370072) (w 0xc241b145b783fa 0x16ee1e384488b73 0x7fc2dec0ab03d1 0x113c0ee84488b7f))) (q (q (w 0x170e123844c8b83 0x11322e2c3a907e1 0x66425045c7847a 0x14120cec19d0996) (w 0x9c41cd44cb83fe 0x1726181826a8a0b 0x10d21a2c34504d5 0x5b40c845cb8762)) (q (w 0x9840ea825e8b9b 0x4245847e8b9f 0x6cc2d4447f84c6 0xb7616e826a8367) (w 0x7da245c3810805 0x71c11845d1838e 0x1756119844e8ba7 0x9f22ebc3050891)))) (q (q (q (w 0xb1c1ba4285850a 0x8ac0ea81f28bb3 0xc2420045db838e 0x177e11b82528bbb) (w 0x1786228832706e1 0x4522f1c0e10229 0x71c20345e5815a 0x17a60dd81f28bcf)) (q (w 0x17922f5c3830801 0x75421c45ed81c6 0x17c623082508bdf 0x9722f9c3a707ed) (w 0xd0413545f58272 0xcfc1a24341868e 0xb5e16b82dc867f 0xb760e981dd0451))) (q (q (w 0x4521a2c04d022d 0x44012434781c6 0xefa008c08300fe 0x100a2fbc2950796) (w 0x91c12e45f9838e 0x17f605483128bf7 0x10e22ffc04d0231 0x92412e4601839a)) (q (w 0x181610885fa8c07 0xdd2303c0b70229 0xcbc1b842bf857e 0xe361d1838c8c13) (w 0x17d2305c1bd0809 0x46c08a460d8492 0x18461f484348c1f 0x16c2309c20f0871)))))) (q (q (q (q (q (w 0x51c12e45b18652 0x7cc00b815e8c2b 0xb041b7415f83e2 0x185e04a81f286df) (w 0x98a2f7c5ef0899 0x6c13e42638902 0xe82240c39b073a 0xed41cd461984ee)) (q (w 0x18761d384348c37 0xc8230fc40b0891 0x2ac08a46218036 0x182e206860a8c47) (w 0x7a2312c1cf0895 0x2941864627816e 0xefc01d829a861b 0xd54224429b8782))) (q (q (w 0x11261ac844886ab 0x17c2314c3a707e1 0x7ec12a462b8406 0x7cc00b81f08c5b) (w 0x676126819c8c5f 0x17622a8c4670aa1 0x119c1b845d988c6 0x11be23780008c63)) (q (w 0x542000c46d0001 0x11dc0a8446d88ea 0x54623c815088eb 0x98a000c4890001) (w 0x121c23a42638912 0x11be242846e88eb 0x17b223bc41f0aa5 0x4b41a24479823a)))) (q (q (q (w 0x121e1ec845a890b 0x5d2244c2ab07e9 0xdc0774553806e 0x11bc23d45ed8456) (w 0x2be057831088f7 0x101a2eec2fd0bb9 0x942319c40305fe 0xf3c1aa46358406)) (q (w 0x18de04a82f486ab 0x7d231cc09b05e9 0x16b41fa463b82ba 0x18f6108825c8b5b) (w 0x154e11585530451 0x1792245c1b10915 0x2dc08c463f824e 0x9740ec844c8c83))) (q (q (w 0x191605481148c87 0x22323c3d508b5 0x8ec31e4649802a 0x193617383108c97) (w 0x1132327c1f904a9 0x384303465183aa 0x195610585f48ca7 0x18c232bc2a5077d)) (q (w 0xf1c2e041338266 0xf1c1a885c08cb3 0xd7c1b0826a8cb7 0x175a32fc44f0cbb) (w 0x8442fa45d78606 0x97a330c2490beb 0xa2c1f94663834e 0x81c0f9466587ea))))) (q (q (q (q (w 0x19a61c183be8ccf 0x19ae20782ed0801 0x6f4336c4110805 0xd4a338c3830cdf) (w 0x942131c2630906 0xa1c1ce4353825e 0x8f411644838742 0x19a4152829a8ce7)) (q (w 0x73c11646698706 0xa342b946758462 0x70420142898512 0x19e61c186778822) (w 0x5bc076c0ed0459 0x19f605685fe8cf7 0x94233fc1c703e1 0x69c130468183f2))) (q (q (w 0x1a0e160837284c3 0x45a342c32306e9 0xf241df468781c2 0x1a2e1d6826a8d13) (w 0xcc619c833104d5 0x9aa346c3ab0735 0x1242347c34b0686 0x10da248c303054e)) (q (w 0x1132348c4150412 0x1a5620a86938482 0x8aa34bc2090871 0x187211fc23f0372) (w 0x92c2264699882a 0x10d234ec4150d37 0x6e40f9469f882a 0x1a5e20686968d43)))) (q (q (q (w 0x18ea318c1350c61 0x71c115463b817a 0x10340e084048d47 0x112c12183628d4b) (w 0x112a353c40b0c3e 0x18e420146a983aa 0xa5413546398802 0x99c20985ca8d57)) (q (w 0x1abe209826a8d5b 0x121a057c327015d 0xa543444487887e 0x1ac6145861a8d13) (w 0x7a2359c26706c5 0x4f412e43fd87fa 0xb2616485b28d6b 0xf1c14485d704d5))) (q (q (w 0x14161d485048513 0x18622d9c2150871 0x9dc1cf45d782ba 0xf342e046b782ba) (w 0x9c6138868c8d73 0x8aa346c56108b5 0x105421c456d8ada 0x1af620a84368d77)) (q (w 0x113235fc1b50b79 0x104422546c18822 0x1b160c9825a8d87 0xdca363c1dd086d) (w 0x25400446c9858e 0x5b41e146cb802e 0x1b3e0b281808d9b 0x8c2368c20309c5))))))) (q (q (q (q (q (q (w 0xc9c1ba46d382d6 0x1b5e02981808dab 0x94a304c609094d 0x65c23646d98336) (w 0xd5c135446d832a 0x73c226435786b6 0x100236dc40506b7 0xf2182c30505f6)) (q (w 0x6940c6440182da 0x1b7e0b5822c8dbb 0x5ac2c483ed0319 0x1b8617d82f487db) (w 0x642371c1610321 0x47c08b46e582ee 0x1ba60d2818e8dcf 0x8aa375c1c10451))) (q (q (w 0x23408846ed8396 0xa4400846ef821a 0x25c11440118106 0x54c0c146f1845a) (w 0x1bd62d583a08de7 0x16a237bc0930011 0x5a433a46f982f2 0x1bf60ac81f48df7)) (q (w 0x66429482d50935 0xaac1b146ff8336 0x1c0e226844b0e03 0x602382c19b0c59) (w 0xeb41f847078336 0x1c2e1e586248e13 0x100c38583310c71 0x100c30083050816)))) (q (q (q (w 0x12c24c46018816 0x14c08c470b80a6 0x2dc21583108e1b 0x13ec09684968e1f) (w 0x2be21580ae8e23 0x1c4e27280e30975 0x19222b5c56b0e21 0x19260c6818b0062)) (q (w 0xdca388c22d0de2 0x120c13e47158586 0x1c660ea82288e2f 0x101438dc2fd05e9) (w 0x1c660e687188e3b 0xb1e16182c70a21 0x1c7e296832f095d 0x7da390c3c707e5))) (q (q (w 0x102c225472382ae 0x1c9e1e381748e4b 0x5ac394c2ab079d 0x1c64395c44d0896) (w 0x1c6412e472d83b2 0x5ac1e2472f8476 0x1bb404c84048e63 0x112c394844c8ddb)) (q (w 0x8ec396825c8e67 0x63a396c1a30477 0xb7c135473582b6 0x5c0c742d985b2) (w 0x1cde37b82df8026 0x1974153835906c5 0xa341d847398612 0x1cf621b873b8872))))) (q (q (q (q (w 0x77416e80370455 0x8406b473f83a6 0x1d0e11e825a8e83 0x113a3a2c46704a9) (w 0xfca39cc44b0e72 0x9042254747874e 0x119c22d4749882a 0x1d361e3844a8e97)) (q (w 0x9aa3a7c2470b15 0xcc4370475185c2 0x1d561c186008ea7 0xed23abc669089d) (w 0x8142fd47598516 0xc9419484b08eb7 0x12dc19385348653 0xcbc25643298652))) (q (q (w 0xca619485210a32 0x62a25bc1d303e1 0x10a3aec18f0066 0x113c016875f855a) (w 0x188a3b0c10b0222 0x38c08b4763823a 0x1d9e15483c28ecb 0x15a23b4c0a301bd)) (q (w 0x8543b4456987ba 0x9a41a6476b8d1e 0x314391476d84ca 0x1dbe23186828e47) (w 0x191a2d8c42b0b61 0x117c31a464788c6 0x16b623085ac8c6b 0x19a37ac41f0de9)))) (q (q (q (w 0x32a032c0650006 0x1bb2033c0c9000a 0x119438240c98396 0x72e1eb87068197) (w 0x121a09ac1350c69 0x11942ae44878842 0x423880548c6b 0x11c6123825a80ab)) (q (w 0x1d740bb46ed840a 0x81412d47058316 0x1dce10481f28ee3 0x1cf23bac01303e9) (w 0x264203473d82b2 0x1de639e81f48eef 0xed2324c0370c91 0x18e21cec39d0906))) (q (q (w 0xec0b845dd8bba 0x9723bdc3c1077e 0xe9c21b477d840a 0x1e060dd81f08eff) (w 0x1e0e21b81d303e5 0x3ba38bc7170741 0xa4401247858122 0x1d3e102874e8523)) (q (w 0x1400180ef0b4d 0xb54168814a8f0f 0x1e26156804485a3 0x8aa3c5c05d00f9) (w 0x3040f9478d8122 0x1e4600280ee8f1f 0x3ba23ac47508f9 0xe6378822d0072)))))) (q (q (q (q (q (w 0x64223ec16b0e21 0x71c114479380b2 0x19fc00b81f28f2b 0x5c3504797838e) (w 0x1e6e19483708f33 0x1e760dc820903e1 0xe7a3cfc1d90e65 0x10e23d0c38504f2)) (q (w 0x1dd23d1c4130606 0x9cc15d4775802a 0xa1618d828484e7 0xe323d2c09103e5) (w 0x6e40f8438d84de 0x1ea60ac81f08f4f 0x18723d5c32506e1 0xe9c18d843b03b2))) (q (q (w 0x1eb6120822a8c3b 0x10da3d7c3690a11 0x14da3d8c44b07d6 0x12f23d9c3e107ba) (w 0x1ede08b87b581c6 0x91c20a87b104b5 0x1ee620584368f63 0x8a2110c4410441)) (q (w 0x8f422547bb847a 0x1ec610987b08f7b 0x1efe220843f09d9 0x12b605b80ab0959) (w 0x1f060da842503d1 0x6323e1c45f06e5 0x1f16001801502ee 0x12b425380ad09a9)))) (q (q (q (w 0x494094849c895b 0xf740b384c489ab 0x1f2616a83f68f8f 0xf8413780530561) (w 0xac605b81ea84df 0x11dc1c784090915 0x49c1284477885e 0x1e34004448b83f6)) (q (w 0x7cc00b81dd0e7e 0x1cfe0e981d903e2 0x15ca3e5c04b0231 0xf7428747cd8592) (w 0x6ac03f47cf87c6 0x1f4e0d0825e8fa3 0xafa3eac1c70809 0x2f40fa42bf865a))) (q (q (w 0x18660ad8618865b 0x632075c0eb0011 0x18437247d782da 0x11a607384688dcb) (w 0xf0a3ecc3490871 0x1f761e487db852a 0x101e203863305e9 0x10e23efc049031d)) (q (w 0x116a3f0c40d0426 0x73412e47e38ace 0x73c0e6858a8fcb 0x63c15c83a08fcf) (w 0x1fa623085b68573 0x1b023f5c01502c1 0x1a3c21d47ed8496 0x104c16c837e8877))))) (q (q (q (q (w 0x10242dd47ef8692 0x1fc6205844c8813 0x96a30ac2110c29 0xf8422d47f38422) (w 0x167c155826a8feb 0x79408c459f87ea 0x61408981ec83cb 0x11a607284688227)) (q (w 0x6123fbc21304b9 0x13c23747f980a6 0xe4c15d446f80a2 0x1132019c1710066) (w 0xf1c1fa4171881e 0x167e181859e8ff7 0x1cda3a8c2db0ea1 0x56437e81f10eba))) (q (q (w 0x1aa60ec86a88e6f 0x10140f982fd0c6d 0x147a31bc1bd0822 0xa3432e451f8832) (w 0x1ff62c287b90fe2 0x1a4634884150e75 0xfda2e2c2e10b89 0x1cca170c3a905c2)) (q (w 0x171432f473b882a 0x73c0ea81f08b8b 0x1bf40e681f68cbf 0x104c34547ff82b2) (w 0x158c2cd85368d17 0x166e0fe82508ac7 0x144e2a083db0a25 0x200620e84230a91)))) (q (q (q (w 0x43a0dbc47b036d 0x6642db447b8ebe 0x3b60b480ec8ebf 0x6000847301d1) (w 0x54c0bf818f098d 0x6da074c1930092 0x12c24d4087810e 0x11ce0308734836f)) (q (w 0x137a11cc4750471 0x108c27044758ede 0xc8c18947358856 0x1e4e0b587929007) (w 0x642313c42b0c4d 0xf44294480580c2 0x20260e98438900f 0x14b2405c1b70c81))) (q (q (w 0xf4428847ab8f56 0xb04250480d87b6 0x1902163c2c70932 0x7f40f4480f81d2) (w 0x14b2409c0b71023 0x3f41154815864a 0xa341a64107820e 0x10e421b8303102f)) (q (w 0x206e1eb85289033 0x129e2d786d1094d 0x132e2d784cb0951 0x135a2d7c30f0959) (w 0x10542d946d19016 0x1a5240ec3230b67 0x207e2d9834b0cba 0xd0c34a87010e91)))))))) (q (q (q (q (q (q (q (w 0x1b6429447018b66 0x1f6e1e587da8db3 0xefa380c81f0e01 0x204c27c46ab8d56) (w 0x204e2b2852d09ae 0x207e1e381d30895 0x204e0d887011025 0xf7440d83c70a4d)) (q (w 0x204e0dc88129043 0x7f4411c2d50b59 0x135c27c88210a52 0x462412c3d70a5a) (w 0x952074c5b701d2 0x13e40fe82b1101e 0x203e2b2852d09ae 0x203a413c1fd0ab9))) (q (q (w 0x1c0638085930236 0x24414c2410b0d 0x204c103859d0c5e 0x1cfc22547018e02) (w 0x1c0428b48138482 0x1442416c3691057 0xf8c3e783d7078e 0x20c61638372905f)) (q (w 0x20ce28a875f0931 0x20d61f183d70a21 0x60a074c0e903d5 0x7960cc854b03ca) (w 0x9fc190483787c6 0x134c41984f484ff 0x20e60d487469067 0x16ca0bcc1790471)))) (q (q (q (w 0x20ee4158239867a 0x5e241ec8370935 0x152c12981810402 0x20f424984e30332) (w 0x3dc41984f907c6 0x86408d814f0e16 0x5e6416883b098e 0x164c233823909ed)) (q (w 0x14620bcc70102f2 0x13de38081790472 0x13dc2c9875f0a69 0x5e427d84d9093a) (w 0x45a0bcc4c70236 0x14c129868301f2 0x8542c240f98336 0x1a0e11c836a89ef))) (q (q (w 0x130a380c3c70d85 0x135c2ae81fd01f2 0x112c16d85b881f3 0x16e61e387fb089e) (w 0x5d411686f101dd 0x1d7c01385a88ebf 0x6c40f480b1016a 0x6540cb85b90aa6)) (q (w 0x7f420f82550326 0x14a426b84c70a5a 0x164c27c84c701f2 0x14b42cd84d681f3) (w 0x164c07c823309f2 0xdac3d7852301f3 0x46c0bc81370d06 0x1bcc0fa4179905a))))) (q (q (q (q (w 0x16a641788128b37 0x3042dcc1b90ccd 0x5e60bc882b0d07 0x46c28b86d1098d) (w 0x1d7e05b83468de7 0x145c27484d7097a 0x46c37981371057 0x1f2c24d46f382f2)) (q (w 0x20ce34785b2905b 0x166e08c80a90b35 0x149241dc17909d1 0x206c1f088211072) (w 0x6dc2634839898e 0x20fe107859a907b 0x20fc420c1990935 0x131c08d8839107a))) (q (q (w 0x157c07948398de6 0x14a42f987fb02be 0x131c0c9819b0dfe 0x12f411b80e304a6) (w 0x46c41c813701e7 0x20ec379820f02f2 0x20f6385859a9073 0x161241cc83906d5)) (q (w 0xe5439046858d0a 0x74c3bd81a903e2 0x149c103824b0896 0xf8440d88210a4a) (w 0x1bcc0a7883f87ba 0x4ca421c179098e 0x206c29383250cb6 0x131c1ee852d097a)))) (q (q (q (w 0x20e44218137108b 0x157c22d48438a2e 0xd4422783c7108f 0x14b420e82330f56) (w 0xc942ec852904a6 0x1eae420852d0936 0x149a2efc5df0979 0xfd41e3855f0b46)) (q (w 0x1bfc294823701c6 0x177c0cd8193097a 0x20ec42187ab026e 0x5e428b84c70236) (w 0x11b22d1c5231072 0x602234c11708d2 0x143a10ec117043a 0xdaa236c5110ff6))) (q (q (w 0xf3431245a38b46 0x16cc3bf868f02be 0x14cc2c9820f082a 0x1bcc2d1846708ca) (w 0x119c41b45a389f2 0x18961f187ae8bbf 0x1c2c26981e50931 0x135a0f2c46706d2)) (q (w 0x18940f2849b0bbe 0x1e3a0f2c3690e16 0xcf40f2820f1012 0xcac13141e5898e) (w 0x54c0fc81f484c7 0x154415082628657 0x119c03682bf06e6 0x1b60cc852d0586)))))) (q (q (q (q (q (w 0x98e0c1832b04a9 0x7943d7806d0935 0x131c1b4870b0236 0x148c2d1814f01ee) (w 0x1edc02987ae80db 0x5e4263811b09d2 0x13e403681370b46 0x145c05b84d680db)) (q (w 0x119c40e837082f3 0xd4434a41e5825e 0x7042a941e583ca 0xafe09787448543) (w 0x3a6097846701d1 0xcae0978467101d 0x145a2a8c3c71045 0x220f2c1e50656))) (q (q (w 0x108c295432b8f2e 0x149c21f852a8b47 0x15fc05e85b8887f 0xc3c8423f847e) (w 0x3bc0dc88288bbf 0x71405c86668c4b 0x79411f86250de7 0x8fc0dc87ac847f)) (q (w 0x1abc21c41e583ca 0x8fe3b5868f0042 0x92c11f83610899 0x1d8211fc215082a) (w 0x20cc1b080a30496 0x20aa036c06d047e 0x8fe0f2806d025e 0x4bc23380f309d1)))) (q (q (q (w 0x1b411f836b041e 0x6cc089406d83ca 0x144027817f02fa 0x2dc0978119022a) (w 0x3a2079c197032a 0x13cc05b80e983fa 0x20943684113899e 0x5f609784c70a2e)) (q (w 0x4bc23385b70a59 0x44c0be84d701e6 0x3ce2b38517098e 0x4bc38680e90a29) (w 0x3ce079836a81d3 0x1712089c83f098d 0x208440d85250496 0x2114263811307c2))) (q (q (w 0x79428b806d01e6 0x44e266854281e7 0x4520bec41d0e95 0x45a0bfc21f025e) (w 0x5440bf80b308de 0x8d410f87450402 0x119c0be8253025e 0x211a059c4c7025e)) (q (w 0x66c37f85290ff6 0x131c23380b30326 0x3cc274852d083a 0x1b60f2806d0a2e) (w 0xdaa059c12f0439 0x8542bb406d80da 0xf842868835074e 0x3ce1b484c707c6))))) (q (q (q (q (w 0xb84417873908d9 0x152c11981930932 0x134c0fe825104aa 0xf741eb812f08ce) (w 0x14541f0850d106a 0x3cc2d483e306d2 0x3ce0368369098e 0x546296823900d9)) (q (w 0x17120bec1fd057d 0x429280270e4e 0x3e40c280f702aa 0x45c070822d02ca) (w 0x3a411980b1016a 0xda4097846706a6 0x135c26380530432 0x66c29481990936))) (q (q (w 0x135c0fe841f02fa 0x54421684c70f5e 0x1b4341806d01e6 0x2cc05a84688003) (w 0x9e029812f0e1a 0x2c610381bd0f1d 0xf8c0fe802706a5 0x119c27487af09ae)) (q (w 0xf8c3a54027898e 0x2d6058852a8167 0x131c3d780b30832 0x1b40008151004e) (w 0x13a422080b48167 0x40a880270166 0x209a000c52300da 0x194c115402788c2)))) (q (q (q (w 0x2ce13c832080db 0x1fec33282410e71 0x1d5c28640b5878e 0x3a61f183e1105e) (w 0x3ce400851f0a41 0x10ca07bc7cf08b5 0x7f428a40f9864a 0x108c29d415189a6)) (q (w 0x18a20bec4270a36 0x64c127417f8792 0x6560e68402830b 0x65e13583cb0d55) (w 0x1d62000c00109f1 0xba423f41b385aa 0x8062fb883283cb 0x131a10ec1230971))) (q (q (w 0x110c2a0423581ee 0x14a211fc7bf09e2 0x14b2127c7b108c6 0x1c2c0c142bf88be) (w 0x93e12782be85d3 0x138a11ac23f0469 0x106421285170472 0x1b1211ac2350e6a)) (q (w 0x19cc0b281810422 0x50c3858687047a 0x1f3c000864b0236 0x14ac11a8239898e) (w 0xd4e3d88528846b 0x148c000824f0469 0x1ee41a583b0846b 0x93e10b87b10b0a))))))) (q (q (q (q (q (q (w 0x136c26387cf108d 0xf5e0008235049e 0x12f402981230f6d 0x10b627484278a12) (w 0x150c28a84cd0ff1 0x14f422f859502aa 0x1f3c000824f07ae 0x2127c235098e)) (q (w 0x2fc05943d7848e 0xbb420281c30012 0xd8c14c8333007a 0x113422582ab008e) (w 0x50c09c81730822 0x159c07883d70c0a 0x4e40a1806501ee 0x131c00087b10c0a))) (q (q (w 0x18f2059c24f046a 0x135a0e1c00107ae 0x3dc127c52d083e 0x3dc10b868481ef) (w 0x70c08d8143058e 0x8d426380010166 0x48c096848e8167 0x2ce2af80b281ef)) (q (w 0x70e27987650985 0x70a163c2470e65 0x50c1a984c70e16 0x117c302811b0272) (w 0x2ce00080b308c6 0x2cc0e1c23d0541 0x100a059c001046a 0x211a1a9c1cf03ba)))) (q (q (q (w 0xc5c06c44038ace 0x38c1a24443863a 0x13bc0b3853e88d3 0x12fc385876482cf) (w 0x181408d81390286 0x2cc263800109d6 0x2cc0e182348167 0x38c24240b38002)) (q (w 0x13b4287849f0982 0x2cc10584708387 0x18dc22642358002 0x11be079846d8822) (w 0xc0c17e86210011 0x11c14c8363007a 0x74c226844b0556 0x1e3c07881f50376))) (q (q (w 0x15a4279403d8182 0x11b411f404788be 0x11c01e846f08b6 0x8d40c9825702e6) (w 0x18343e787b10386 0x50c032870b0416 0x426380b30c0a 0x11e0d6825a807b)) (q (w 0x18140a1803d07ae 0xf605980010416 0xf2059c14304c1 0x11a425f403d8472) (w 0x30624e811b0272 0x148a0b9c1430c95 0x17ec000403d807a 0x38e07186e68387))))) (q (q (q (q (w 0xd1a11ac1230edd 0x10b426342398246 0x4e600081c30272 0x4e428580c109d5) (w 0x84400081c30286 0x1a1c11540c18002 0x9740e981398236 0x1c2c11e83c70896)) (q (w 0xf426380c102e6 0x1b3c114403d8002 0x4108803c8387 0x9860a181ac807b) (w 0x8f414cc25d04b6 0x84401e80c10002 0x47c25f403d8002 0x11a61ee85268183))) (q (q (w 0x128a201c3690805 0x117c27985430f8e 0x11b4234840288db 0x131c3f98193034e) (w 0xf400087b107ae 0x85c3f144038a46 0x972236c25b08d3 0xf41b4846d04c2)) (q (w 0xf41b484690002 0x1282130c4c90002 0x96c0a18193098a 0x16440b3821704ba) (w 0x4263826108c6 0x100c26483d70abe 0xcc3ee41678a46 0x10441b18387052a)))) (q (q (q (w 0xb242b9877b0cc2 0x91c227844b0612 0x40b38033878e 0x4b44054167807a) (w 0xa6210bc4d70936 0x40b383d70422 0x131c0b9821682cf 0xda428b800102ce)) (q (w 0x1cca0b3c523007a 0x6dc2cd41738822 0x2cc07b84c70326 0x82c306824704b6) (w 0x3ba059c00102ce 0x16740dbc22b0b0e 0x18341238033103e 0x2cc1ee85270416))) (q (q (w 0x40b3803d098e 0x91c12e8143008e 0x600081670416 0xce29485d90935) (w 0x1132000c0010a45 0x4a4254403d9032 0x110429540b3825e 0x4f43be416789d2)) (q (w 0x82c056882c8417 0x425782490a2e 0x82e1b4836d02f6 0x82c10bc11b0ef9) (w 0x107428b420b8492 0x8e427442618a5a 0x2b42574239897a 0x8e628b8239052b)))))) (q (q (q (q (q (w 0x8ac2c3878503e5 0x8f410282998372 0xda40bd80010472 0x1292105c36d0416) (w 0x52a11cc1290246 0xf5e12e825b034e 0x1452105c20b09f1 0x10b2201c4ab065e)) (q (w 0x10b214cc2050532 0x123214cc299047a 0x100c16184a3065e 0x20f2197c37106e6) (w 0x97412d813d0326 0x10b614c8249040a 0x1ec42e28351065d 0x20d4417850d0cb2))) (q (q (w 0x10b41f083e30f9e 0x9241b6817b0002 0xa6412482170532 0x1aea105c20b09f2) (w 0xda427242178412 0x12c24a429989ce 0x1ebc283432f8232 0x12ac38985e4885b)) (q (w 0x11a614e82728883 0x1532236c76f0a51 0xdc41b984030582 0x4a4246440386da) (w 0x92435a446f825a 0x1236126820a88e3 0x174224fc3c70ef5 0x106c29d44a18026)))) (q (q (q (w 0x1314251441b8832 0xa1600c82848947 0x12f2261c0b90bd1 0x78c2d744c9868e) (w 0x1336104878283c7 0xac2267c0930f19 0x4ac3e542b18856 0x3a607487ce89b7)) (q (w 0xd52273c45f0861 0x6b43b84355881e 0x11e425f44f1848e 0x126c09284ae88f3) (w 0xd1e08e8346824b 0x67c29c83df0a21 0x13ce04980c6833f 0x145629783df0a15))) (q (q (w 0x30607b80c10939 0x149a28dc1a30b9d 0x12fa28fc52507b2 0x8143014521823a) (w 0x14361ed850c8a73 0x151c28e83250a65 0x88e3da82228a3b 0x1f5a29dc3810aa9)) (q (w 0x80c31a453d80ae 0x1f401f814c8a83 0x9043ca407d8102 0x15fc25c454d82d2) (w 0x5940e545558246 0xbb617684048ad3 0x8c60b581c50461 0x116c1ba83e704a9))))) (q (q (q (q (w 0x876097821c87cf 0x13f227ac12f09e9 0x4bc2aa44fd825e 0x15ce09784f88aab) (w 0x222bbc1d1021d 0x26c30b42318462 0xd6e0e9835a8137 0x143a286c50d0a6d)) (q (w 0x143628683d907be 0x79204bc0970eed 0x5d438c41e585d6 0x9941e5844885d7) (w 0x6760ce864e8893 0x952176c40f05d9 0x75c06e440f894e 0xf1c14d40dd81ae))) (q (q (w 0x15fe26584d08a6f 0x14fe40683d50a7d 0x123e0958121091d 0x13e4257871f0c61) (w 0x135425845958a46 0x13d4285446f88de 0x13d609784fe89ab 0x1fda27fc1270961)) (q (w 0x48425e459b848a 0x12e408e84a88b53 0x129609384a48953 0x16be29383db0a11) (w 0x12222dbc5730a45 0x198c24d4489854e 0x143a096c11b025a 0x1dba287c80d0a7e)))) (q (q (q (w 0x129229fc4af0252 0x1c7c1b844a58242 0x12fa2f4c5230b8b 0x17de10e84fb0242) (w 0x1bf22fdc46d0a45 0x2ec06b46038d02 0x2c4127409f813e 0x8dc09a84af0e96)) (q (w 0x14b410c855f097a 0x149c1ed83650a46 0x35e01f80088163 0x27c38280830f8a) (w 0x401081a5026e 0xb0c38f85290936 0x1f0c1b882bd0582 0xd94291852d0432))) (q (q (w 0x15cc058865d0107 0x164c28484f90a46 0x199204fc35106ca 0x19ac1b140b1878e) (w 0x183633483830556 0x1aca30bc3650a45 0x11b4284462184ca 0xf1c0d285988c4b)) (q (w 0x12bc24d800108da 0x8dc3da8135068a 0x142429684f9097a 0x4d61b6860d06a2) (w 0x126c29481a50161 0xdcc00082c30582 0x14241b685930b2a 0x4d41b0835f04d6))))))))) (q (q (q (q (q (q (q (q (w 0x27e04f83510c2e 0x185a09ac0570011 0x27e04f82c38ae6 0xc741b9c1cd0af1) (w 0xbf40ea87028b2b 0xd940ca83930642 0x16142ca840b086a 0x6561c281948643)) (q (w 0xc8620585850642 0xc8432e83ab0329 0x27c20584350b0a 0x172c1e386a8832b) (w 0x102c2c286210c1a 0x1894291432186ca 0x165605985228727 0x19741d685b30726))) (q (q (w 0x10d41b281950642 0x27e1a8809f0816 0x191a0cac2bf0a45 0x93e2918529049e) (w 0x12241b187e705d9 0x148a15fc3650346 0xd9415f84c7084e 0x8d429442bf813e)) (q (w 0x8d62848523097a 0xafe15f836506a2 0x197422f812d0105 0xd44284852d0a46) (w 0x27c15f824906ca 0x46c3e9846e8107 0x1422096c5910806 0x8642af8083049e)))) (q (q (q (w 0x4b4291408386ca 0x14fa096c2490cc2 0x148c294812d0002 0x92404187010a12) (w 0xd9404f8351057e 0x148c0ca848c8107 0xd94096c74f098e 0xd9404f8351046a)) (q (w 0x4b404f42358106 0xdba096c08306ca 0x142429185290e3e 0x92432a812d0b22) (w 0xd441b28083046a 0x20e04f87e1013e 0x16b204fc33506b1 0x48c1b8412d83fa))) (q (q (w 0x148c22f832306a2 0x20c04f84bd0a5a 0x117c09485e88247 0xccc257852d0a46) (w 0x27c1a8812306c2 0x15f41b8409f8106 0xd4419184bd0262 0xcf425783370a46)) (q (w 0x11b2091c083013e 0x12f409881230f62 0xd442848523095e 0x20c04f833d066e) (w 0x20c04f83390cba 0x27e25284a88107 0x103a091c0ed0ad9 0x3142e841318326))))) (q (q (q (q (w 0xdc075423582ba 0xe82127c7950d46 0x48a13cc27902b6 0x1622075c0ed01d6) (w 0x11da091c2ab054a 0xc243ea42a583fa 0xbf435242bf85fa 0x5541d282a48643)) (q (w 0x20e04184e8866b 0x7f415382ab0b59 0xd8c0e082ec8673 0x14b427c833906df) (w 0xce61b280830bee 0xce428485f70bf5 0xce626b836506a2 0x14421c9c3650c19))) (q (q (w 0x14d20a8c1510c6a 0x11d426c440f8ede 0x14d40138532884f 0x103e207854688db) (w 0x107c29783350a65 0x1e841d48172866b 0x90c075815b04f2 0x664170849a81d7)) (q (w 0x9e625382550326 0x9e613c840308d9 0x9e4271860909b1 0x164c07584c70002) (w 0xb861c2867684f3 0xce41ae865d04f2 0xb8213cc3510106 0x4bc27f40eb81d6)))) (q (q (q (w 0x9e4075800105c3 0xce4041865d06ba 0x90c0b586ea84f3 0x2c40c9862c88db) (w 0x54626981510956 0xcd2098c1310161 0x4c4213840f0806 0x19e417080e902a2)) (q (w 0x9e423684c70002 0x19741ae859306a2 0x13e419c80830486 0x8f42f687ba81d3) (w 0x5461a284928263 0xf5c12c848906dd 0x68c1504259847a 0xd9411e825904be))) (q (q (w 0x20c074823d02e6 0x8f4108858a84b3 0x964000817304f3 0xd9404180e9047a) (w 0x964075865c84b3 0x3a411e82a10106 0x7043dd40eb8106 0x9fa150c16b04b3)) (q (w 0xd3c2ef82f1099e 0x8f4176822b0262 0x41b286210382 0x20c07483930542) (w 0x1aa213fc0eb06ca 0x974150c6770772 0x70411e87bb020e 0x20c07480eb04fe)))))) (q (q (q (q (q (w 0xc84120870281d3 0x3a404183650816 0x10d41d683ce81d7 0x1c62083c40b0662) (w 0x1ff408386010772 0x1a9c121865d06c2 0x3ac1b0835f06ba 0x1e52074c08301d2)) (q (w 0x204a075c6a3006e 0xd94083c3630556 0x9fe0748083057e 0x1e54075872302e9) (w 0x71c13f8243049e 0x41a13fc0e90106 0x41e1b280e9057e 0x93c3ca82a10f2d))) (q (q (w 0x9fc04181070486 0x10942a4408381d2 0x106427140e9883e 0x22074c0e909c2) (w 0x30e0fb87230186 0x41e0dc871903e5 0x93e21a83ad06b1 0x63213fc7b709d1)) (q (w 0x4620c5c18b0fd6 0xee422542a18092 0xb863c7814a857f 0xc8610484b70efd) (w 0xcd60018007018d 0x22617c808908fd 0xac00781630df1 0x45c0c18181010a)))) (q (q (q (w 0x3e12a82530232 0x3a015c1b903ed 0x1c324408580a6 0x5141a0837e822f) (w 0x60e0ab82ce82c7 0x7de402805f0011 0x13ea17cc1590741 0x10542f7420b8416)) (q (w 0x105435484388673 0xd3e230852c868b 0x111c1b7c33f0671 0x15f427c834f079a) (w 0x17041bb83448727 0xe4c2be84f9069e 0xde438483588727 0x111412743d7889e))) (q (q (w 0xf5c1e6833f06de 0x13e42be834f0726 0x93e27c84650a52 0xd3e24e87c70a61) (w 0x15fa1b7c1d9096d 0x7ec3e04393894e 0x12b404f82a087af 0x5841b48553031e)) (q (w 0x19741e383eb0f0e 0x1a7c1d686950e92 0x8240ea81cd0b66 0x1252150c4150872) (w 0x12c3da800900fa 0x46408a809d0092 0xbf4263809f01e2 0x1c1425680670cba))))) (q (q (q (q (w 0xa441b483670672 0x75c0e685b302c2 0xfac20a84390412 0x1a7c1d683cd04d6) (w 0xcba03ec2a1078e 0x11408a80110f6a 0x1974263814d013e 0xd9c19c818b095a)) (q (w 0x8242d9869f075a 0xa840bb84150872 0x116127845a8023 0xfac03e80030021) (w 0xda41a283cd078e 0x1aa2008c6990d3e 0xb2420984390c22 0x53626484e880fb))) (q (q (w 0x14c2008c07d0021 0xf1c39c407d87b2 0x46008850882c3 0xe6a0ebc1270c59) (w 0x1d6a141c4810506 0xcfa148c21706fa 0xcaa150c4390892 0x101a195c1c70f4a)) (q (w 0x73c2024097812e 0x50429c41dd83ba 0xcfe0a38604865f 0xfd21a2c16b05b9) (w 0x7c040437d85aa 0xd5c0b143ad80b2 0x1fc04082ad0042 0x1da408085a6855b)))) (q (q (q (w 0x406020834102c6 0x1b1a1abc05d06d5 0x41a643d983aa 0x103e0a380008807) (w 0x8aa209c09905e9 0x25e0e08353012e 0x201220fc19b03ad 0xb74225415b82b6)) (q (w 0xad41fb44278482 0x1a3c21e42b5872e 0x5ac1e38426872f 0x10d60fe85f0884f) (w 0x171c20280c90e35 0x3240e0871c887b 0x104a224c44d088f 0x7ec0f342fd85fa))) (q (q (w 0x104e2b1845a83cf 0x56436583850bcd 0x11960b4816b0cfe 0xc4a236c5a909f1) (w 0xa24008447582f2 0xa5c0b683c488ef 0x60622b818088ff 0x1ef2240c1370e81)) (q (w 0x32c257448983a6 0x21622880848197 0x11f2249c2dd0899 0x109c21f449d8482) (w 0x9342b9442782ce 0x90c1ae8492894b 0x5ac25285230b52 0x13e2252c167087e))))))) (q (q (q (q (q (q (w 0x5ac08d84a50e5e 0x148a252c167087e 0xd6c30a83510d92 0x11f429481a10936) (w 0x114411e87bb04f2 0x109c25281af02d6 0x1ac0b3843f08fa 0xd0401080de80d7)) (q (w 0x3520d7c14506b2 0x188401081370c8a 0x191406d413781c2 0x4dc135830301c2) (w 0x1b7c38c81d1035e 0x126c1ad8123094a 0x10fc0b5822900d6 0x191406c427982ce))) (q (q (w 0x9ac181827900ea 0x74409181af026e 0x1ac24d835b0e32 0x11f436f822901c2) (w 0x59c21f84a502d6 0x59a035c1670482 0x6e426b41238482 0x1e4c09281378ae2)) (q (w 0x1240c480310012 0x1b7c23e806b095e 0x5ac09186f10452 0x135a092c167087e) (w 0xb3c0a981b903ce 0x48c11481b1024a 0x59c21f816b08aa 0x52a092c06b095e)))) (q (q (q (w 0xd6c07e81a106f6 0x1eec0d1823b0ce6 0x13e40b5823d08fa 0x10fc0b3806b024a) (w 0x49608e813680d7 0x4de24483c70359 0x8443a1825d0286 0x1240358125095e)) (q (w 0x12f421f8167047a 0x2ac24684d6824b 0x46c0a081190a46 0x17d425787e508a2) (w 0x59c11e806b098e 0x4e2092c049024a 0x115c2d28167047a 0x594024806b098e))) (q (q (w 0x4940b387bb047a 0x15cc2c08522824b 0x131c03482af0c6a 0x4e609284f900d6) (w 0x220d7c6350a51 0xc601881e78eea 0xd41e183c70db1 0x90c2d487750012)) (q (w 0x1144018822d0466 0x13e403584c7087e 0x7340b381c5024a 0x7140b781e68063) (w 0x59c21f81cd0062 0xd60fd85bc8063 0x35406c828f0b91 0x71408d800e838b))))) (q (q (q (q (w 0x12bc0e6845708a2 0x6c422a84d7006a 0x14a40cd81d10092 0x131c09284f90e9a) (w 0x112c1e5835b00d6 0x10fc01881cf03a6 0x10e4408852c838b 0x2a400980cd0666)) (q (w 0x10fc22583cb038a 0x135c01a84af039a 0x49427c81b108aa 0x71601881d3039e) (w 0x1ce06d807301b1 0x14a429681fd0271 0x1f6c03982890d1e 0x24c047806300d2))) (q (q (w 0x12bc0e28005000e 0x1ac21f8455006a 0x7340d8812509f2 0x14a2018c03109ae) (w 0x8940e9874d0e0e 0x59c22b803102ca 0x12403584c7087e 0x131a018c12509f2)) (q (w 0xd6024806b0302 0xd40b28687045d 0x13e40cd80310092 0x90403584c7024a) (w 0x1bc080403582ce 0x28c1ae811100e2 0x15cc257849b0a46 0x46c23681270256)))) (q (q (q (w 0x13e40b38241006a 0x115c0e14035824a 0x1d44164806480c7 0x1fec0c9806280cb) (w 0x113c3a6830900ca 0x1ac26381670246 0x14a41e380310092 0x148a018c43f006a)) (q (w 0x157201ac57306ce 0xfec2d8406388a2 0x1a60f4806588a2 0x1be22881290b89) (w 0xd9428b80650c4d 0x14b41a8806f0a46 0x8f40ec8213089a 0x844257852b03f2))) (q (q (w 0x19610284d702ce 0x14c3d780690a2d 0x115405581ff0232 0x46c03584c70a56) (w 0x59c11e806504ba 0x50c262849a80d3 0x131c22b8069095e 0x1d0c0c9816500d6)) (q (w 0x59c11e806504ba 0x1e8c381406989ae 0x105434a84710292 0x1a429687b1035a) (w 0x19412e874300d6 0x1a82034c167047a 0x52424d87cb0152 0x46c034848d0a46)))))) (q (q (q (q (q (w 0x131c228806504ba 0x1a60b3823d00d6 0x8a40358137087d 0x1be0b3823d00d2) (w 0x12f4257876309ad 0x1bc23881430372 0x384032874304ba 0x8f40348229045a)) (q (w 0x1d340d5406582ce 0x1be114806983a6 0x10fc035806500d1 0x15cc1ae852280d3) (w 0x181c28b407188da 0x1422047c03506d2 0x131c22b808f0dae 0x64c26b806500d6))) (q (q (w 0x594034822b01c2 0x59c035806500de 0x9c2964069887e 0x1be22b8084804f) (w 0x8cc12185a904a5 0x59c228819300d2 0x1af2034c06509f2 0xf2c1cb4085842a)) (q (w 0x23e10a8749082a 0x14a420f8085095d 0x1ac26380690e42 0x135c03284f908a2) (w 0x2ac2354085887e 0xffc1c7409388aa 0x55422a845703da 0x5e41b280008157)))) (q (q (q (w 0xe8c04984af0156 0x55403284f9010a 0x14ac26b806b098e 0x55422a81ea810b) (w 0x13e40fe806b098e 0x152a049c4d700ca 0xdf414d40ab88a2 0x6bc1e387fb05b6)) (q (w 0xb0c0fe80ab0936 0x214296809302f2 0x131c21f838b070e 0x135c03284f900d6) (w 0x4065408580d2 0x135c27c806b098e 0x24e032857306da 0xd942c081790e19))) (q (q (w 0x24c291806b098e 0x1fbc35882828157 0xb0c01a82ad0772 0x126c2278493089a) (w 0x4ac0388243095e 0x59c08d846d024e 0x1a403284f90062 0x21429283e5087e)) (q (w 0xc605580930a46 0x1fec05881230e71 0xc42948085878e 0x10fa018c069087e) (w 0x1ab2034c069010a 0xd401381970686 0x3a013c3870a52 0x142413d80530586))))) (q (q (q (q (w 0xc421f8457004e 0x131c20f84af0336 0x1144034852900d6 0x3e26b806509f2) (w 0xc413684570721 0x115403584c702aa 0x9e26b80690a52 0x10fc0b38287011d)) (q (w 0x114420f84af0062 0x135c29280270a5a 0x19427c80690a52 0x3e007806b098e) (w 0x13e403480630a51 0x9e03584c700ca 0x160424980530ad1 0x15cc03882430a46))) (q (q (w 0x1ac263816708da 0x1a4294806509f2 0x18e0cd806e806b 0x1ac26380690a52) (w 0x1a603284f9006a 0x15bc0bc88030b65 0x14b4034850904ea 0x9c0fd81fd095e)) (q (w 0x9b4007838b006a 0x13e422a84d70062 0xd2c201400f80ca 0x1ac1a18349067a) (w 0x59a013c00f042e 0xc61e3800f1026 0xa4c1374035887e 0x145c0e58165078a)))) (q (q (q (w 0x14a42c0836500a6 0xd9c31d827c80d3 0x1a4292861b06ca 0x19427c806b098e) (w 0x9c01a800f040e 0x48c2c34027887e 0x18ec241800903de 0x3c103859d0b72)) (q (w 0x1a4292406f82ce 0x19427c803500de 0x9c21f806b098e 0x19ea013c06b0002) (w 0x14c08c846d0486 0x42c080a90012 0xe1c2dc86f30c76 0x131c21f8207004e))) (q (q (w 0x59c007806500d6 0x13e40938062804f 0x12bc03584c700ca 0x6e43b94035804e) (w 0x18c2a0852c80c7 0x12bc0b3800f024e 0x131c03284f9004e 0xeec15d400f80d6)) (q (w 0xb140f2831080c7 0x11442f08375053e 0x148c19380a908aa 0x144027812706ce) (w 0x1ebc05485170232 0x14ac01a8509001e 0x12bc093806b098e 0x3e03284f9004e)))))))) (q (q (q (q (q (q (q (w 0x10fc00780310a51 0x9e248859e801f 0x93c018c00f08b5 0x13e1518766806b) (w 0x15aa018c5a30061 0x31a028c11b00f6 0x22032c00106d2 0x18bc0f98587099e)) (q (w 0x1a6102823d0372 0xe1c1e0823f0825 0x1ea42c581870836 0x1aa437681d303e2) (w 0x1ae225845f0822 0x1aa037c3690105 0x1e6a035c24700d2 0x46c22f80bd018a))) (q (q (w 0xd6c1a8875b03ea 0x20c2038c20503e2 0x1c400485cd00be 0x1bb40d0811b08be) (w 0x74c163875b0f02 0xd6c1a882470b16 0x11ea038c20503e2 0x24404581e1088a)) (q (w 0x6ec26181f30296 0x8fc22d407b8012 0xf2c2b181730836 0x162c038815908be) (w 0x1ac0348247040a 0xbc08782e0810b 0xf142da847f06d6 0x113420881df070e)))) (q (q (q (w 0x40c067814a805f 0x7cc017844503c2 0xd4423f8830805f 0xbc0de835b070e) (w 0x46c22f8085079e 0x162c0c3807b02b2 0x1bb40d0807102ae 0x1ac123875b040a)) (q (w 0x6f4333402f8a5a 0x74c3bc802e80d7 0x81429181f30fce 0xbe017852280e3) (w 0x105418d80d30079 0x81412b802f042e 0xbe3ad86ed00e2 0x117c22981130945))) (q (q (w 0x13aa038c4c7091a 0x64c0d38071069e 0x1a426386ed0f62 0x1f341744071805e) (w 0x7c42298153072a 0x74c20b848d070e 0x64c0d385230822 0x91c376849f0e9a)) (q (w 0x1a40178205098e 0x1e8c1b1407180e2 0x112c22684710796 0x91c20a873b09e2) (w 0x1c4102802f0b22 0xd6c07e803880f7 0xe611e87bb0ce6 0x173c08d81470881))))) (q (q (q (q (w 0xd9c1b28507065e 0x38c25d408580e2 0x131c24c870b065e 0x139404281a3034e) (w 0x11a042c07106ce 0x8141228539027a 0xda428c8479008f 0x1234275850b0962)) (q (w 0xbc03d84c70002 0x21603480850b02 0x6e00d80190ba1 0x112200ac0150941) (w 0x3241c28009046a 0x10fc07581d90bf2 0x22c23281f28117 0x90421f87950aa6))) (q (q (w 0x2b422a83108117 0x22e045855e811f 0x123c25c811f092d 0x90c1ae86c08127) (w 0x10fc2b9852308da 0x1cb40ba40ab8abe 0x1eec12f822b006e 0x157c08d80ab047a)) (q (w 0x1ee03d824e8157 0x1772008c7b10021 0x9a41aa40c580de 0x32e10384c28193) (w 0x192067c07b0415 0x118c1ba406586ce 0x38e211831281a7 0x10ca075c7b108ed)))) (q (q (q (w 0xc3c23a410188ba 0x43e23383e68207 0x1a42089c4610549 0x108c081411f8412) (w 0x44e21481128207 0x10f2091c25109f1 0x4ae2088125847a 0x4de2af843f061e)) (q (w 0x90422687290e49 0x102c2c78385074e 0x14b42af843f0b1a 0x1c3c27141398646) (w 0x4e609c82e70116 0x9ac22682ab0e49 0x4f620583ab0482 0xc3c22682fd0455))) (q (q (w 0x90421f855f0816 0x14b209cc55f0272 0x4e621f81390af2 0x189c014800b010d) (w 0x7f432086070562 0x864055843f07f2 0x13e404584d70abe 0x1b02005c139026e)) (q (w 0x10fc00585170106 0x1144128823306d2 0x20e00585170156 0x135a043c1930fbd) (w 0x20e041808b03fa 0xbc409bc4110809 0x10fc00585170012 0x1eec11e822b006e)))))) (q (q (q (q (q (w 0xde04184f90abe 0x4c209cc623095d 0xdc00281390cc2 0x13e404584d70156) (w 0x48a01bc55f0106 0x157c2288233047a 0xd84381408383f2 0xcc419b80830fe2)) (q (w 0xe1409e858f0f72 0x157c296858d0816 0x145c17680ab006e 0x157c2a7843f0016) (w 0x1d92005c55f0482 0x2143ad811b00a6 0x12342758047097e 0x1a4017c02f098e))) (q (q (w 0x126a01bc0710b22 0x21428b84af0cfa 0xd940a481470236 0x71c2af4037806e) (w 0x91c36040478116 0xde01b875a80a7 0x148a038c14900f5 0x6f41d083890542)) (q (w 0x1de439e87a9050a 0x1aec08f807109e2 0x83404282af082a 0x14a43ad8463006e) (w 0x1ee148803680e3 0x1a403d8071005d 0x148a017c0370f62 0x1484258403786ea)))) (q (q (q (w 0xb408840698472 0x1eda016c0f501e2 0x17da038c4e90e16 0x14ca03dc11b021a) (w 0xee40c540838c6a 0x554089408587ea 0x104403785c28117 0x7540ed84428157)) (q (w 0x1bc1ad844d080a 0x36a089c41101e3 0x1b6a06dc317063a 0x76c226411f80de) (w 0x1944037811f01b6 0x44c03a841100de 0x1d40a780f080eb 0x1d620880ab06ca))) (q (q (w 0x2ac1b2814f0225 0x2c11184e881e3 0x634004816502da 0xbc406d8073003e) (w 0x7540ed8317063a 0x113420282330482 0xd94000806f06b6 0x1ce20880f100ea)) (q (w 0x135c257848b09f1 0x10442268233049e 0x1ce03980ab00de 0x1ca016c02d0215) (w 0x1942039c06f0fda 0xc740f9807583b2 0x4dc03981bd00de 0x642037c073037a))))) (q (q (q (q (w 0x1984060407383ee 0x5b403940ab88de 0x1ea40ac80b90dee 0x156c00440c18dfa) (w 0xbd206dc2070196 0x1d541d840f18b42 0xd2c2d9411387b2 0xdcc17380ae823f)) (q (w 0x12bc40c820909ae 0x1bc28b865d023e 0x2be007840b0a46 0xd44123813309f1) (w 0x2bc38184bd0646 0x148c007840b0606 0x2bc0ea8584815f 0xc9c0474123801e))) (q (q (w 0xdcc08f82e7095e 0x1614091874d0b96 0x1bc28b8523015e 0x102c062855f0706) (w 0xe342c7408f801e 0x23c1b383770a12 0x115c2af83830a4a 0xe04037851708aa)) (q (w 0x23e007840b018a 0x2c14683c70225 0x187c19c835b07b2 0x14b4007808f0fe2) (w 0x57c04584d6811f 0xe941c5845702f6 0x7f40c2408b811e 0xe2c22884d70316)))) (q (q (q (w 0x22c2638557011e 0x19b411983810772 0x115c208835b089a 0x13e404783a508aa) (w 0x22e208844d048e 0x14941c1835b0cd9 0x22e1e385290116 0x5e2057c75f09ad)) (q (w 0x9fc08c80a90b72 0x47e1b2835d0227 0x37c0e880a1036d 0x1424026811e8143) (w 0x1361ae846d06ce 0x8cc11b80a109d1 0x93c12a825303f2 0x28623684f9097a))) (q (q (w 0xd7423683650225 0x2040c980a08227 0x126c01081130092 0xde41ae8359009a) (w 0x13a2024c37706f6 0xcfc024404d8f6a 0x2bc03684e88093 0x12f426b84af023a)) (q (w 0x145c123825d039a 0xd741bd8049005e 0x27c0a6406d86ca 0x2061ae804900da) (w 0x6c41c981e909ad 0x2be2d386ba8143 0x45407087ad0142 0x27c28b84ad0b46))))))) (q (q (q (q (q (q (w 0x145c14a81148143 0x2840dc87ad01c2 0x1b404f837706ca 0x111a036c35d0092) (w 0xd94120806d0822 0x145c02482950102 0x179428b404986ca 0x12bc04f804d06ca)) (q (w 0x149c1e3852880db 0x113c2c083db07aa 0x168c01a40818092 0x2061b285170102) (w 0x93c1b280310a2d 0x27e32c850c8063 0x56430180bd0e2d 0x1304110812109ba))) (q (q (w 0x27c32c83890a26 0x197a050c233049e 0x88426f411382b2 0x2840cf85450226) (w 0xf8c1ed83d5098e 0xd9402483670b02 0x204119806d009a 0x196427740818062)) (q (w 0x13941ed83d509da 0x1241b380310102 0x754045403189f2 0xe0c34640818b82) (w 0x10440ea83530fb2 0x93c024808106ca 0xd4a040c03100da 0xd9c040819f0706)))) (q (q (q (w 0x32c3f140818062 0x7740ea82f50fb2 0x1b412783650822 0x143c01880c90abe) (w 0x58a040c3670102 0x204360408b85b2 0x58a040c0310092 0x24c03840a185c6)) (q (w 0x2dc0a884d280e3 0x1c426387a9022a 0xe140ea80a10126 0xd6c208866d089a) (w 0x1241b383c7079a 0x1b402683650a2e 0x1242e080810062 0x12ba036c33f0063))) (q (q (w 0x1b425684bd068e 0x13a41b28031005e 0x11340ef810a8063 0x17fc24d813f0496) (w 0x135c01784f9024e 0x1241b380e10a12 0x1e94268406d8062 0x77c12e802d0216)) (q (w 0xd6c125844d03b2 0x1b431f81150236 0xc41b285170092 0xd9428b8295095e) (w 0x116017804480db 0x1c601880490fd9 0x1afa040c7c10969 0x175424540938856))))) (q (q (q (q (w 0x140c2898545078e 0x1241b383d50126 0xd40408509049e 0x10ac0f180710996) (w 0xd9c03683650a2e 0x9240a0864280db 0x1054018804900da 0x13a401880490d36)) (q (w 0x1d84020808a80db 0x1b409d80490222 0x28c22684170062 0xc403680490496) (w 0xc402486948063 0xea40c383f680db 0x105c16b826b0906 0x196422682290712))) (q (q (w 0x1ae404f835b0482 0x131c018804906ce 0xf54294858107c6 0x1b407980350b02) (w 0x384307403586ca 0x7643d684ad04ba 0x171c11e835b067e 0xc40248035005e)) (q (w 0x904018403586ca 0xc602480350d82 0x18ea01ac5a30a2d 0xff41884049841e) (w 0x1d1c15485f280db 0x2061af817080e3 0x22e05d80bf0011 0x14da049c3250621)))) (q (q (q (w 0x3a04fc3c70cae 0x83c19640a180de 0x32601784f88177 0x7c4065c81906b5) (w 0x44e01785948223 0x33e0178367019d 0x11a208ec0610305 0x47e00182650516)) (q (w 0x3a090c02f0ad5 0x158c0228047808e 0xe241758796808b 0x98a091c0030bae) (w 0x66402584db0152 0x131c09187b30936 0x484064802f049e 0x6e4317404b86ce))) (q (q (w 0x64c017824f0c9e 0x12c0308157031e 0x12e1b381210192 0xda030c4db0935) (w 0x93c1de82bb057a 0xca42eb8121005e 0x9dc1b3811d0002 0xfa417241278096)) (q (w 0xacc145804f0786 0x6a41fa413186ce 0x41948033005e 0x49c09882bb076e) (w 0x484291802b0026 0x9dc35b8367023a 0xae2eb804b02ba 0xac3d383a70339)))))) (q (q (q (q (q (w 0xbc127815d0d6e 0x12c08e81210192 0x152c24d402b86ce 0xbc12781f9098e) (w 0xaea019c79d0f32 0xef43ea83f301e2 0x6a438c873f0772 0x1e5c0e3801b080e)) (q (w 0x12c08e802f002a 0x1492078c00506ce 0xbc127800f0fea 0xedc13941278ac2) (w 0xecc1d78599059a 0x71c07881a9080e 0xac0198127002a 0x484025811d098e))) (q (q (w 0x14064802f06ce 0xb341de8272802b 0xe141d983af0e32 0x3ec07f87d08057) (w 0x174c3ca83f101de 0xbc15d83bd076e 0x6c02d80050006 0xb541ba80828037)) (q (w 0xe14015801b057a 0x7e420381130652 0x1e5c0e383670002 0x14064802f049e) (w 0x6e263801500b6 0x6e00d8127098d 0x5400d81b30d6d 0x6e438c81f08057)))) (q (q (q (w 0xac15d8123077a 0x6c0ae82770bae 0xed200dc01500b6 0x1584022402b823e) (w 0x1e4c374802b0d6e 0x5402d801b02ae 0x7c40e98110802b 0x55c05d81570412)) (q (w 0x6f4317401b8002 0x6c0e980ca8057 0xda4104862f06ce 0x12bc2ad80008037) (w 0xce04781f90406 0x3c1e386a90055 0x1adc292402b808e 0xac29483a3074a))) (q (q (w 0x3e428b402b811e 0xd9c03780330a46 0x3c04784f90056 0xae22a802f049e) (w 0x6c01583690029 0x26404a85da802b 0x1c0ec832a8057 0x17c410184ae8067)) (q (w 0x33c2ca840b0a5a 0x1b4c05c8233098e 0x1f5401985db0d46 0x71c0058367005e) (w 0x1534032402b8056 0xac004816f020e 0x3c00a81c70016 0x10440ea82be8057))))) (q (q (w 0x72400581f30cde 0xce00a8009001e 0x149422a84570ab1 0xf0c1e38529074a) (w 0xe0c2928381011e 0xcc00481c90016 0x7ca019c02b002a 0x72400583b70d52)) (q (w 0x19bc00a80090066 0x15042574033801e 0x23c1b380010b2a 0x131c017802b09f2) (w 0x11fc1df83c70a52 0x1160198047052e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(5,15704932475),(7,1982587),(8,136905372663886),(10,113811735502971),(13,136903090692231),(19,132505983983792),(21,113812004331643),(22,66497856892333821558685842),(23,1581239),(24,225),(25,932345738247094395),(26,16242098295),(27,1008876691181404192),(28,914336839779041441),(30,75264635291042613279785112),(34,1017927327521357947),(35,15704973435),(36,1121523313090437255),(38,12483526683),(39,129206643695786),(40,67706930240855147390500897),(41,16309256385),(42,23575750664013640577925126),(48,79169199661078),(49,71637525718743957326094478),(50,932340790511943814),(51,117659959230615),(52,123155772538913),(53,133602944950422),(54,292189214594720974332473303062),(55,1990871),(56,1121528813870227632),(57,932341341542989970),(58,1802425),(61,67707963330606158870315041),(62,1053965465556934752),(64,133604958503069),(66,596758131813980357348623253679),(67,96218407903247),(68,28110587807869520008265734),(69,118207768879242),(71,12483256440),(73,4464643543925894299670),(75,133605831131323),(77,116010826260627),(79,1085496717980967118),(80,1761403),(85,123158255501345),(87,136903694704794),(88,132506923376816),(89,105563317608481),(90,132506923262128),(96,581901641567992283501677453446),(97,7932924208295196278922),(98,134156727894237),(100,1499200),(105,508960090113048608),(107,707145415577936006),(109,100617059246218),(110,972865490711134344),(113,517962341498273814),(116,136355683680375),(117,1121528814138654798),(118,846779546028187787),(121,136355683942519),(123,85771571437601),(128,4464643552723128221752),(129,819718360006320198),(135,302093037066712476841127903264),(139,96768768565387),(146,9003105600340409934002),(149,1094492370148745394),(150,72846488431799445993480224),(154,788210208870621318),(155,16309174450),(166,102265050628118),(173,1040445325121503367),(176,1085496716839944380),(185,133606770819260),(188,14362787863),(190,133056343752823),(191,9187564045425673109709),(202,16644833409),(235,576496490122706969),(241,83568722632727),(256,1121525514999816345),(267,16711876791),(270,105563586043937),(272,517946946456313882),(280,71031291808897980798419078),(284,85772108308513),(285,1080970025991790752),(295,1572993),(300,133603616317610),(304,16644751479),(312,1121523315976560841),(313,7674777890850203615367),(332,102260353384506),(346,9150670541882943471783),(348,8523413689380864647334),(356,132505379938511),(357,116562259992721),(359,1058448728514674830),(360,8892272009660383592600),(366,16443203754),(367,96768768532615),(380,1040455772025577647),(386,133605831155925),(390,73752592536779443454320793),(400,1121528813870047398),(404,1117015867252736089),(408,136903762043084),(409,119311441690777),(410,117657945956491),(413,1040432131049119914),(418,134705946517679),(427,1008923976020402319),(439,16443170982),(446,1085497266461343889),(462,1117024664487215270),(470,62870636662092568835793031),(491,4243043903368260165654),(502,72846451542859436610936974),(510,35667628734704399327617046),(512,71031845175179849388621963),(515,1094498968627724434),(516,132506923532405),(519,106114550341785),(521,8855491124145817600118),(534,13825130574),(538,544971293066715168),(541,1121523864255791257),(543,16242262139),(547,9003105604190109925563),(566,12886179873),(567,123155504037921),(569,1040445325188653191),(575,1058470171138973835),(576,65289410557456870878118033),(578,53331615760401),(579,70376462573671),(581,576496490458308633),(590,129205167063215),(595,1116992773347090489),(598,117659959230487),(614,136904768413846),(618,1008919579114192929),(627,4464643554371925901368),(633,963868736749756550),(634,1053947873035296801),(635,136905506881689),(638,1035933474257379361),(642,1085494518957596873),(650,1035951073422860384),(653,132504104591520),(654,9150666047630171045977),(655,15705358447),(669,8375573975480476172391),(670,1058442681200550027),(672,4464621008332886638617),(680,596758130965060786951930970144),(682,7084391982655930638369),(690,136351656632407),(691,136353804632183),(693,123158188392481),(697,12885696545),(698,1044962122311065775),(699,8117414167578976403596),(701,132506923581642),(705,963875885588340800),(712,136355549806721),(714,123158188458017),(715,1040432130981970062),(717,136902150979741),(720,1080987070167130256),(721,16241320023),(723,12550873242),(725,752166012715458582),(726,72846488431799445993488416),(727,15705161839),(729,16711876761),(731,15033958433),(733,134156593750236),(735,545000429789265945),(739,134155184119995),(743,12953452704),(748,508960090112655377),(751,10470252679),(753,10402136086),(754,47830903504921),(757,1099011915513651410),(763,123158188490785),(766,680108420825276486),(771,47832447057946),(773,136905506832567),(777,1121530462130856089),(779,1761376),(780,1040455772629491847),(782,1121528813870309527),(784,123160135016604),(787,47832514355250),(788,1121528814205984976),(789,544971293066526745),(793,133605831123122),(796,1099011914909532372),(799,47833118097433),(800,47832447057934),(802,10133700634),(803,549504033309335631),(805,106115422748825),(806,950324398467506198),(812,16175161564),(813,16175161437),(814,14832697501),(815,12685074598),(816,12953297049),(824,133606435250359),(826,12550750362),(836,1085496717980852429),(837,1121531013564801228),(839,136903761952921),(841,16376365243),(842,16711909563),(843,136905506881719),(844,136905372786904),(846,16711909533),(848,102816686727318),(850,136905506832571),(852,1933497),(865,16309387452),(870,1062978718233125003),(874,4722803379867624931353),(878,1085463728873414798),(879,1058449279075868826),(880,119311374639250),(881,8486322025257252274310),(882,70729798237268071574225031),(884,1085463728604979342),(887,8117414157133615882380),(888,103366643761299),(890,69823804902845401987997718),(891,98416425255046),(893,102816082509963),(904,846779546095444138),(906,4722803382616336891921),(908,12550873258),(909,121510397894802),(917,9003092075247473909931),(920,1058470170803527855),(921,134156526633148),(923,1040432681274704047),(929,106115422945456),(934,134156593750204),(937,1121515618388508818),(942,96768768655499),(950,1008925627905581208),(964,130302598029450),(965,62871780364736984255660168),(975,131957100347577),(980,1040432681274720431),(982,12550815898),(983,1761358),(984,16712081601),(986,10469466139),(990,134156257861819),(992,517946396499173398),(996,1085495067438088337),(1001,869298093920878737),(1012,544971292731113504),(1014,16309256349),(1019,136902151209120),(1021,132506923434160),(1023,127005875363990),(1026,932341341542989959),(1027,16107036779),(1034,136345952133207),(1035,8597191663976556691608),(1036,75264635291046463315312792),(1037,16107036719),(1045,963872587053760544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1504294855100c1 0x425780ad0406 0x1bc28b8367098e 0x402025c08f001e) (w 0x6f41d281f303f2 0x5b41e183c70a52 0x145c2b983250096 0x14941b3806f0a46)) (q (w 0x13e414b80450706 0xcc0078047011e 0xce0158455005e 0x5b423f853b0321) (w 0xe9422a845700be 0x13a410f85e4808b 0x2405c84af0c56 0x23c0198015008a))) (q (q (w 0x12c007806f0a2e 0x13e41b385230ae6 0x116017802b008e 0x4da02dc2970d99) (w 0x16c00486f7012a 0x12c0228529078e 0x13e401980150a4a 0x148c2b98047001e)) (q (w 0x19c4017802b06ce 0x14aa00ac047001e 0x73c2bb402b80de 0x1160de84068067) (w 0x5ac39880390475 0x5c00982ce8073 0x18a40c3804e808f 0x10ea025c3c900e2)))) (q (q (q (w 0x2c40b0404f842a 0xda4066405b8ff6 0x11cc003875d02b2 0x934127848a80c3) (w 0x20e0de87a880e3 0x1e2a047c3d50965 0x89c0954025804a 0x96c388806f0b4e)) (q (w 0x1044395406f847a 0x8f403781a304b2 0xd9c31082e480df 0x1cc0c483990576) (w 0xdaa039c38702d6 0xedc03980b98062 0x5ac07e86f10072 0x171c39983cb0dbe))) (q (q (w 0x684037823d0f7a 0x104a01cc1a30476 0x61c018839d0b22 0xb7420a800b0712) (w 0x68c01c81d3068a 0x2e28b806f0b46 0x52c2ef82d10049 0x1d407e86210f12)) (q (w 0x96c108825f0b4e 0x1e7c0b486a9047a 0x2c12d871902d6 0x2e05c8367047a) (w 0x9740d681491031 0x105400581cd0e86 0x29a012c7b1047a 0x78201cc30b011a))))) (q (q (q (q (w 0x1fdc07e80390426 0x8f420a80250456 0x14a42318522804b 0x9601286948073) (w 0x1be20881c10249 0x139a039c02f09ad 0x12bc29681ff00da 0xbc2b385170a46)) (q (w 0x14ac012832900e6 0x1cc28b81e300de 0x103c12e40258062 0x94005823d0422) (w 0x93c3d881948017 0x9601880390062 0x3242c1403988b6 0x46c2cd823880db))) (q (q (w 0x1ce1ab800080df 0x14aa03ac1bd0a55 0x1044295408d881a 0x2e6202852a814f) (w 0xe2205dc3830a55 0x9412a40cb87f2 0x3be0128370819f 0x10ba078c0250861)) (q (w 0xbbc29540f9804a 0x3fe1fc82f281fb 0xe1a080c3f905ed 0x182c295410787f2) (w 0x44e319852a8223 0x14aa08ec6390a55 0xc14295411f8d2e 0x48e01284868243)))) (q (q (q (w 0x14aa092c6a50a55 0x101c29541278ce2 0x3ce1fc80f28257 0x14aa098c3f902f9) (w 0x17ac295413382e6 0x3a61fc80e8826f 0x75a09cc0250e29 0x25c295413b804a)) (q (w 0x4f601286d4812f 0x14aa09fc4470a55 0xfe400740c5818a 0x5061fc843e801f) (w 0x14aa01ac3f90069 0x1fb4295405380a6 0x206040852a8287 0xda022c0450a55))) (q (q (w 0x20c2954025804a 0x20e361852a806f 0x14aa0a3c4f70a55 0xf6c276406b80d6) (w 0x3c01c414989ca 0x54640a85228297 0x149a0a9c3dd098d 0x3d40864155900e)) (q (w 0x2ec062410d8dde 0x3e60fe80f882af 0x1ba2055c0ab0ad5 0x1f4a0aec00100e6) (w 0x35c03f415f848e 0x35e0d2807f875a 0x13ba07fc2fb01fd 0x5ac065416187aa)))))) (q (q (q (q (q (w 0x14ba0adc15b0c32 0xd9c194407d80fa 0x6c17385170622 0x6c05e82610012) (w 0xda404a80a90012 0x37e10380de817b 0xe14022407780ee 0x403b853d00c2)) (q (w 0x37a030c367066a 0x1b8400180610046 0x40417a830104ce 0x2f41b48335012a) (w 0x41407d84008047 0x1d402281e1070a 0x116017814f006e 0x1860f783850255))) (q (q (w 0x1e43ae853d0e6e 0xaec01180d1008a 0x40417a82ff0602 0xcd4000805f012a) (w 0x8e05e836706d2 0xec2cb80610321 0x402f8023052e 0x40405e833506ce)) (q (w 0x14b2011c09506d2 0xdfa01dc2ff0c26 0xea022c2d3028a 0x9b43708315083a) (w 0x2a417a851705ce 0xc7c04a8019018e 0xd9c2d040238046 0xcc0a6403b8576)))) (q (q (q (w 0x3d402181130156 0x44028047077a 0x2a401d829d0062 0x6400b800300ce) (w 0x1c6c01180cd0026 0x25417a82690202 0xee049852c8067 0xfbc1cf8385012d)) (q (w 0xaec00082df0dca 0x6400b8003053a 0xcc1b385bb0026 0x1c6c01180cd00ce) (w 0xbd417f82690202 0x51c01d4003812a 0x1140a385670a46 0x1b8438d81010006))) (q (q (w 0xb9c054851700ce 0xe1b48023012a 0x6c411582330869 0x86c31340138c4e) (w 0x5e0fd80710c7e 0x3e200cc23300b5 0x2c41d1865d0812 0x472011c3c707e6)) (q (w 0x21c08c40338242 0xac036403b819e 0x3242684043884a 0xac1b540438086) (w 0x11e0b58674808b 0x9aa02dc0ef0a45 0x224188406181fa 0x1c6018800080db))))) (q (q (q (q (w 0xca03bc0310b29 0x27c32c402b8056 0x1e605381368067 0x11e30380e1008d) (w 0xe12043c12f0a01 0x26c3704085810a 0x22608f81110412 0x11fc02f8597020d)) (q (w 0x564190405f82da 0x7f41fe80f08127 0x25e0988038812b 0x27e1f1851b098d) (w 0x3dc1b6866108dd 0x4d2054c36d0ad6 0x46c03f405980b2 0x15ac02c821d0166))) (q (q (w 0x734061407f86da 0xcec0ac873702da 0x2ce0b082988163 0x2f628483d50a51) (w 0x12c1cf40c386d2 0xca025c3190662 0xe9c0254033820e 0xf7c26385250d32)) (q (w 0xda42d7850907c6 0xdbc3a6404b8186 0x135a061c1590cbe 0x33629684f90fd2) (w 0x11406680c30065 0x16bc025836506d2 0x2f40c983690346 0xf8c216403386d2)))) (q (q (q (w 0xc3c01980c3898e 0x2c4292403386d2 0x30c28485af07be 0x2c618783690066) (w 0x14b422c85bf095d 0x8c27c40c389ae 0x135c0da80c30cc2 0x1ed42d780bd0a5a)) (q (w 0x64110402388b2 0x8c2d780bd09ae 0x11402580330162 0x131a00cc36906ca) (w 0x1ebc2d783e3093a 0x8e00c84e906d2 0x69424a865b0271 0x13940a483e3098e))) (q (q (w 0x38424240338166 0x6940b5849b0cea 0x142405e83e3098e 0x6401180330b5e) (w 0x6618783690c2e 0x64011c0a10071 0xe9c30e84cc8033 0x85c19180d28067)) (q (w 0x109426b87af0582 0x11400c84190a5a 0x14a2025c36506d2 0x1064296804b0066) (w 0x109426b84210a4a 0xd941b480450032 0x8aa00cc3650a46 0x46c32581bf0aaa))))))) (q (q (q (q (q (q (w 0x1630b8019000a 0x74020818700a1 0x37438c83190666 0x28c05f801f01aa) (w 0x192c02c85f70012 0x400c811b0156 0x17da002c00506ca 0x46c00280ed0c96)) (q (w 0x161b280010032 0x760d0866101ed 0xe200fc11b04be 0x21c1ea812f0086) (w 0xda426a80a1034a 0xd94000801f0ad6 0x9aa019c0190c2e 0x36424081d9061a))) (q (q (w 0x42c02080990666 0x1408d810d005a 0x22c2fb80a30ad6 0x6430b8001003e) (w 0x120432e400586ca 0x22c2fb80a30ad6 0x141b28001003e 0x21a016c0190c2e)) (q (w 0x1401680270c8e 0x1354050812f0086 0xda430b8001003e 0x16019801906ca) (w 0xa9c01080a504d5 0x1fc028810900f6 0x1c01f8057022e 0x17dc2b58033000a)))) (q (q (q (w 0x185c00c811b003e 0x17da002c3650002 0x46c2e7401f8496 0x1400f8001003a) (w 0x1600c83650c2e 0x11401780e90045 0xda41b2859500de 0x7600286170032)) (q (w 0x12ac00e809f011d 0x185c08d83690252 0xd9400c80050b2a 0x7640e680b8800b) (w 0x76002800a8033 0xc9c00fc0050a2d 0x141b54021895e 0x8601085228047))) (q (q (w 0x9e00280f30295 0x54a010c0310041 0x32c293826d05f2 0xaf42d683c70626) (w 0x80c0878529027a 0x16b2016c4570192 0xce09e83c7057a 0x80c08785290a3e)) (q (w 0xbc22b802d09f2 0x3cc29680ad0042 0xb6013801f000a 0xacc16a83ed0351) (w 0x2d41e385ad056e 0xb60168522807f 0x1bd4020c26d0205 0x13a401f80cb0a3e))))) (q (q (q (q (w 0x145c26b85290f82 0x115c087824d000a 0x12b40798021094e 0x7fc26b403f800a) (w 0x135c3e084e88087 0x12c00584f88097 0xdac256803f0086 0x14b4002802d004e)) (q (w 0x4a4291400b8a46 0x1074296400b8016 0x11400a8039003e 0xc00c40158016) (w 0x149c0a980370ffe 0x80c0194019824e 0x145c00c85290a3e 0x8422c810f000a))) (q (q (w 0x14b406484570406 0x148c0058045002a 0x13a200ac02f0b2a 0x1428b84d7002e) (w 0x14c27c4017802a 0x2c01080ef06a2 0x135a00bc0170017 0x178c0094019802a)) (q (w 0x145c256852d0032 0x542538017000a 0x148c09485230016 0xc42005c4af0062) (w 0x1401a4013812a 0xa414f806c802b 0x4640778281001a 0x9429180e3022a)))) (q (q (q (w 0x5600a814a802f 0x8243b6809b0ea5 0x2c002811f0222 0x9600280888033) (w 0x13200cc0310031 0x16c08a83510286 0xbec40b8436804f 0x179407080af0b4e)) (q (w 0x840028027024a 0xc4005808d015a 0x532013c01f002a 0x1420a803d0496) (w 0x13cc3d440298016 0x2b4014402d8ffe 0x2c00282090a2e 0xf5c27440298062))) (q (q (w 0xce05684f909ae 0x7a201ac5ab0075 0x2e40d884d703f6 0x1164010831105ce) (w 0x2b427c800b011a 0x1428b80290066 0x2443d64029804e 0x6e401686a100ca)) (q (w 0x2c00d80050412 0x147a016c00506d6 0xcd406380910462 0x6c10481b903e6) (w 0x6e005800506d6 0xce26383e10a49 0xa4013802d0036 0x11c26b401b8062)))))) (q (q (q (q (q (w 0x6c28b8029005b 0x6fc04e4037800a 0x2407f834d060e 0x2c00280af0df6) (w 0xdc06582710bc6 0x6c03384ad0016 0x141b5802902b6 0x6643e4849a8073)) (q (w 0x135c27c813b0326 0xdac00d800b074e 0x131c40d84c7000a 0x147a00dc039004e) (w 0xcc00d8027006e 0x6e01880270036 0x2c010864d0249 0x6400284ad0a2e))) (q (q (w 0x6c014802708b2 0x3600680548033 0x6200dc005012d 0x108c00b401980ee) (w 0x1425685170042 0xd440294017805e 0x5c010852301de 0x1a200bc0310032)) (q (w 0x46c00c800b0b36 0x2e2578031002e 0x13a200bc05f01b5 0x54428b4019805a) (w 0x4c2964021800a 0x150a009c0b709f2 0x9e28e832507a2 0x112a014c0170015)))) (q (q (q (w 0xae41f5836f0cbe 0x56401480cb0aea 0x9a016c00b0002 0x1428b802d002e) (w 0x1ffa00bc00b0002 0x32c17c826d0bfa 0x5c00285170052 0x5e22c800b0002)) (q (w 0x1428b801309ad 0x8c00b84590042 0x552009c523002a 0x83c02480c10126) (w 0xb240bf40178016 0x2c34c83430d1e 0xc8c2d9800a8043 0x5c00c8516804f))) (q (q (w 0x540118013000a 0x135a00cc00b0002 0x197434e4029802e 0x394073800c805b) (w 0x45432081030bb2 0x9c0148529016e 0x5c28b82af02f6 0x642918021000a)) (q (w 0x400a80230026 0xc8c020400d8016 0x5541d380110736 0x145c157800d0196) (w 0x540118013002e 0x16dc002800b0002 0x1b7415a8062801b 0x69416a815d06fa))))) (q (q (q (q (w 0x2c000805d000a 0x4e06d800a8023 0x854027868b0871 0x4a00ac00b0d1e) (w 0x41c011801388fe 0x5e0058001001a 0x13e4296812d09ad 0xf1c2bd82b301d6)) (q (w 0x41c0118689055e 0x43a00bc017001a 0x14b429484d703fa 0x1409884f902a2) (w 0x5c009801f001e 0x400681070046 0x80401140138016 0x4c005800d020e))) (q (q (w 0x3404b40138a46 0x147c0098141000a 0x13f2009c013001a 0x5e27a800d0246) (w 0xb5406b800702ed 0x6a003c00b0dba 0x42007c00d001e 0x21c00ac689002a)) (q (w 0x13f41ef83d309aa 0x34083800f0152 0x5e00980170026 0x14541e980150a65) (w 0x14bc2b5800f00fa 0x340838013002e 0x3e00e800d8062 0x3401780051055)))) (q (q (q (w 0x34005800f0cc2 0x46c0af80aa801f 0xc4006800f0027 0x1aa006c00b00e2) (w 0x134006800b0c8a 0x2e2007c0051056 0x1ac03a8003014e 0x34022800b001a)) (q (w 0x141403080088007 0x1e423f86890c32 0x4ca004c00d0176 0x50c12580a702ae) (w 0x7f401a4015801a 0x13e426b81790a5a 0x145c00580010aca 0xb200bc003000a))) (q (q (w 0x3400581470696 0x1a007c00f002e 0x11400080150012 0x1cc006846d0236) (w 0x14007800b0ad6 0x400880068013 0xee437140078016 0x31416583b704e6)) (q (w 0x29c04080830cba 0x4cc00681430496 0x24003800d0496 0x46c02280010006) (w 0x15ac039800d08da 0xe007800b000a 0xb2c1d881a50109 0xd2c1a1802b086e)))))))) (q (q (w 0x940a3808d042a 0xc004800d0016 0x2c000800f0ad6 0x20aa001c00d008a) (w 0xbc002800b0cc2 0x4c00040078006 0x600180070016 0x904053813f0d25)) (w 0xc4000800d000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h31 h45 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1412,(R (R Z2959 u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z404,(R u34 Z1800 34),Z3635,Z404⟩,⟨Z706,(R u98 Z2152 98),Z4075,Z706⟩,⟨(R (R Z1153 u31 31) u151 151),Z2488,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z185,(R (R Z1470 u31 31) u157 157),(R u63 Z3029 63),Z185⟩,⟨(R u90 Z488 90),(R u34 Z1923 34),Z3914,(R u90 Z488 90)⟩,⟨(R u15 Z780 15),(R Z2220 u123 123),Z4122,(R u15 Z780 15)⟩,⟨Z1216,(R (R Z2646 u119 119) u123 123),Z1216,Z1216⟩⟩,⟨⟨Z288,(R u126 (R u90 Z1533 90) 126),(R u63 Z3137 63),Z288⟩,⟨Z548,Z2019,Z3956,Z548⟩,⟨Z819,Z2262,Z4159,Z819⟩,⟨(R u90 Z1268 90),(R (R Z2748 u119 119) u125 125),(R u90 Z1268 90),(R u90 Z1268 90)⟩⟩,⟨⟨Z345,(R (R Z1657 u95 95) u128 128),(R u63 Z3271 63),Z345⟩,⟨Z618,Z2056,Z4047,Z618⟩,⟨(R (R Z967 u81 81) u84 84),(R u126 Z2375 126),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1337 90),(R u63 Z2824 63),(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 Z1424 90),Z2965,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z424 1),(R u98 Z1836 98),Z3854,(R u1 Z424 1)⟩,⟨Z718,(R u98 Z2160 98),(R (R Z4104 u45 45) u109 109),Z718⟩,⟨Z1161,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1161,Z1161⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1495 u95 95) u125 125),(R u63 Z3036 63),(R u1 Z205 1)⟩,⟨Z512,(R u98 Z1943 98),Z3925,Z512⟩,⟨(R u15 Z784 15),Z2233,(R (R Z4129 u45 45) u109 109),(R u15 Z784 15)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2679,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z300,(R u126 Z1542 126),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z300⟩,⟨(R Z561 u79 79),Z2040,Z4029,(R Z561 u79 79)⟩,⟨Z823,Z2268,Z4165,Z823⟩,⟨Z1277,Z2782,Z1277,Z1277⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1739 98),Z3317,(R Z352 u79 79)⟩,⟨(R Z643 u45 45),Z2067,(R (R Z4055 u45 45) u109 109),(R Z643 u45 45)⟩,⟨Z1063,(R u127 (R u111 Z2425 111) 127),Z1063,Z1063⟩,⟨(R (R Z1364 u31 31) u155 155),Z2897,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 Z1432 90),(R u126 (R u90 Z2998 90) 126),(R u65 Z115 65)⟩,⟨(R u65 Z443 65),(R u98 Z1841 98),Z3900,(R u65 Z443 65)⟩,⟨Z723,(R (R Z2193 u47 47) u171 171),Z4110,Z723⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2619 u179 179),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1499 u95 95) u125 125),(R Z3094 u188 188),(R u65 Z231 65)⟩,⟨(R u15 Z524 15),(R (R Z1984 u47 47) u167 167),Z3931,(R u15 Z524 15)⟩,⟨Z790,Z2252,Z4136,Z790⟩,⟨Z1235,(R (R Z2696 u84 84) u114 114),Z1235,Z1235⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1629 u31 31) u160 160),(R u63 Z3232 63),(R u15 Z317 15)⟩,⟨Z597,Z2045,Z4035,Z597⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),Z2329,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u63 Z2808 63),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z383,Z1778,Z3385,Z383⟩,⟨(R (R Z667 u79 79) u109 109),Z2106,Z4062,(R (R Z667 u79 79) u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2458 u47 47) u176 176),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2906 u119 119) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1447,(R u63 Z3019 63),(R u65 Z129 65)⟩,⟨(R u65 Z450 65),(R (R Z1899 u97 97) u109 109),Z3906,(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u111 Z2201 111),Z4115,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1190,Z2636,Z1190,Z1190⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1525 u26 26) u62 62),(R (R Z3120 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z541,(R u111 Z2002 111),Z3946,Z541⟩,⟨Z815,Z2257,Z4154,Z815⟩,⟨(R u90 Z1262 90),Z2733,(R u90 Z1262 90),(R u90 Z1262 90)⟩⟩,⟨⟨Z332,Z1649,(R u63 Z3241 63),Z332⟩,⟨Z614,Z2052,Z4041,Z614⟩,⟨Z961,(R u126 Z2369 126),Z961,Z961⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u63 Z2817 63),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z399,Z1792,Z3495,Z399⟩,⟨Z681,(R u34 Z2122 34),(R (R Z4069 u45 45) u109 109),Z681⟩,⟨(R u18 Z1081 18),(R u111 Z2463 111),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1394,Z2912,Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1413,(R (R Z2960 u123 123) u125 125),(R u65 Z24 65)⟩,⟨Z405,(R u98 Z1826 98),Z3745,Z405⟩,⟨Z710,(R u98 Z2154 98),Z4076,Z710⟩,⟨(R (R Z1154 u31 31) u151 151),Z2525,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1471 u31 31) u157 157),(R u63 Z3030 63),(R (R Z190 u66 66) u84 84)⟩,⟨(R u90 Z497 90),(R u98 Z1932 98),Z3916,(R u90 Z497 90)⟩,⟨(R u15 Z781 15),Z2223,(R (R Z4124 u45 45) u109 109),(R u15 Z781 15)⟩,⟨Z1217,Z2647,Z1217,Z1217⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u126 Z1536 126),(R u63 Z3139 63),(R (R Z296 u66 66) u86 86)⟩,⟨Z554,Z2020,Z3959,Z554⟩,⟨Z820,Z2265,Z4160,Z820⟩,⟨(R u90 Z1271 90),(R (R Z2750 u119 119) u125 125),(R u90 Z1271 90),(R u90 Z1271 90)⟩⟩,⟨⟨(R Z347 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3272 63),(R Z347 u79 79)⟩,⟨(R u15 Z621 15),Z2057,Z4048,(R u15 Z621 15)⟩,⟨(R u18 Z972 18),(R Z2377 u109 109),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1341,(R u63 Z2826 63),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1426,(R u126 Z2992 126),(R u1 Z100 1)⟩,⟨(R u65 Z434 65),(R u98 Z1837 98),Z3866,(R u65 Z434 65)⟩,⟨Z720,(R u98 Z2161 98),Z4105,Z720⟩,⟨(R (R Z1177 u95 95) u119 119),Z2594,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1496 u95 95) u125 125),(R u63 Z3037 63),(R u1 Z211 1)⟩,⟨(R u15 Z518 15),(R u98 Z1948 98),Z3928,(R u15 Z518 15)⟩,⟨(R u15 Z785 15),Z2235,(R (R Z4130 u45 45) u109 109),(R u15 Z785 15)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2681,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u15 Z308 15),(R u126 (R u90 Z1545 90) 126),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u15 Z308 15)⟩,⟨(R Z563 u79 79),Z2041,Z4030,(R Z563 u79 79)⟩,⟨(R Z825 u79 79),Z2269,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1280,(R u126 Z2787 126),Z1280,Z1280⟩⟩,⟨⟨Z353,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3318,Z353⟩,⟨Z650,Z2080,Z4056,Z650⟩,⟨Z1064,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z1064,Z1064⟩,⟨(R (R Z1366 u31 31) u155 155),Z2898,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 Z1433 90),(R u126 Z3003 126),(R u65 Z125 65)⟩,⟨(R u65 Z446 65),Z1852,Z3901,(R u65 Z446 65)⟩,⟨(R u15 Z735 15),(R (R Z2195 u47 47) u171 171),Z4111,(R u15 Z735 15)⟩,⟨Z1182,Z2623,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z232 65),Z1500,(R Z3096 u188 188),(R u65 Z232 65)⟩,⟨(R u15 Z525 15),(R u111 Z1986 111),Z3936,(R u15 Z525 15)⟩,⟨Z793,Z2253,Z4137,Z793⟩,⟨Z1247,(R (R Z2697 u84 84) u114 114),Z1247,Z1247⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1630 u31 31) u160 160),(R u63 Z3234 63),(R u15 Z320 15)⟩,⟨Z598,Z2046,Z4038,Z598⟩,⟨Z917,(R (R Z2354 u45 45) u62 62),Z917,Z917⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u63 Z2811 63),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z384,Z1779,Z3445,Z384⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z2111 u97 97) u109 109),Z4063,(R (R Z668 u79 79) u109 109)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2459 u47 47) u176 176),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2907 u119 119) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1453,(R u63 Z3023 63),(R u65 Z130 65)⟩,⟨(R u65 Z452 65),(R (R Z1900 u97 97) u109 109),(R (R Z3908 u45 45) u109 109),(R u65 Z452 65)⟩,⟨Z777,(R u111 Z2203 111),Z4118,Z777⟩,⟨Z1191,(R (R Z2641 u119 119) u123 123),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1527 90),(R (R Z3122 u123 123) u128 128),(R u65 Z239 65)⟩,⟨Z542,(R Z2007 u119 119),Z3949,Z542⟩,⟨Z816,Z2258,Z4155,Z816⟩,⟨(R u90 Z1264 90),Z2736,(R u90 Z1264 90),(R u90 Z1264 90)⟩⟩,⟨⟨Z333,(R (R Z1654 u95 95) u128 128),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z333⟩,⟨Z615,Z2053,Z4044,Z615⟩,⟨Z962,Z2370,Z962,Z962⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u63 Z2820 63),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z400,(R Z1793 u97 97),Z3560,Z400⟩,⟨Z700,(R u98 Z2145 98),Z4070,Z700⟩,⟨Z1129,(R u111 Z2465 111),Z1129,Z1129⟩,⟨Z1400,Z2919,Z1400,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1421 90),(R (R Z2961 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u1 Z417 1),(R u98 Z1827 98),Z3756,(R u1 Z417 1)⟩,⟨Z711,(R u98 Z2157 98),Z4077,Z711⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1478,(R u63 Z3031 63),(R (R Z191 u66 66) u84 84)⟩,⟨Z498,(R u98 Z1936 98),Z3918,Z498⟩,⟨(R u15 Z782 15),Z2229,(R (R Z4127 u45 45) u109 109),(R u15 Z782 15)⟩,⟨Z1218,Z2652,Z1218,Z1218⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 Z1538 90),(R u126 Z3220 126),(R (R Z298 u66 66) u86 86)⟩,⟨Z558,Z2028,Z4019,Z558⟩,⟨Z821,Z2266,Z4162,Z821⟩,⟨Z1273,(R (R Z2752 u119 119) u125 125),Z1273,Z1273⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1735 98),(R u63 Z3273 63),(R Z350 u79 79)⟩,⟨(R u15 Z630 15),Z2063,Z4053,(R u15 Z630 15)⟩,⟨Z1023,(R u127 (R u111 Z2414 111) 127),Z1023,Z1023⟩,⟨Z1349,Z2859,Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1427,(R u90 Z2995 90),(R u1 Z101 1)⟩,⟨(R u65 Z437 65),(R u98 Z1839 98),Z3895,(R u65 Z437 65)⟩,⟨Z721,Z2166,Z4108,Z721⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2615 u179 179),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1497 u95 95) u125 125),Z3071,(R u65 Z225 65)⟩,⟨(R u15 Z519 15),(R u98 Z1950 98),Z3929,(R u15 Z519 15)⟩,⟨(R u15 Z786 15),Z2240,(R (R Z4131 u45 45) u109 109),(R u15 Z786 15)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2690,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1606,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u15 Z309 15)⟩,⟨(R Z564 u79 79),Z2043,Z4032,(R Z564 u79 79)⟩,⟨(R Z826 u79 79),Z2271,(R Z826 u79 79),(R Z826 u79 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u126 Z2793 126),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R Z377 u136 136),Z1746,Z3321,(R Z377 u136 136)⟩,⟨Z652,Z2093,Z4060,Z652⟩,⟨Z1065,Z2435,Z1065,Z1065⟩,⟨(R (R Z1367 u31 31) u155 155),Z2901,(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u90 Z1436 90),(R u126 (R u90 Z3004 90) 126),(R u65 Z126 65)⟩,⟨(R u65 Z447 65),Z1881,Z3902,(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R Z2196 u47 47) u171 171),Z4112,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1184,Z2624,Z1184,Z1184⟩⟩,⟨⟨(R u65 Z233 65),Z1502,(R (R Z3118 u123 123) u128 128),(R u65 Z233 65)⟩,⟨(R u15 Z529 15),(R u111 Z1989 111),Z3937,(R u15 Z529 15)⟩,⟨Z796,Z2254,Z4139,Z796⟩,⟨Z1248,(R (R Z2699 u84 84) u114 114),Z1248,Z1248⟩⟩,⟨⟨Z323,(R (R Z1631 u31 31) u160 160),(R u63 Z3237 63),Z323⟩,⟨Z612,Z2047,Z4039,Z612⟩,⟨Z935,(R u126 Z2367 126),Z935,Z935⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u63 Z2814 63),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z396,Z1789,Z3488,Z396⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z2112 u97 97) u109 109),Z4067,(R (R Z670 u79 79) u109 109)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2460 u47 47) u176 176),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2909 u119 119) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z139,Z1455,(R u63 Z3024 63),Z139⟩,⟨Z455,(R (R Z1903 u97 97) u109 109),Z3909,Z455⟩,⟨(R u15 Z778 15),(R u111 Z2209 111),Z4120,(R u15 Z778 15)⟩,⟨Z1192,(R (R Z2642 u119 119) u123 123),Z1192,Z1192⟩⟩,⟨⟨Z244,(R u126 Z1530 126),(R Z3123 u128 128),Z244⟩,⟨Z546,Z2011,(R (R Z3951 u45 45) u109 109),Z546⟩,⟨Z817,Z2259,Z4156,Z817⟩,⟨(R u90 Z1265 90),Z2745,(R u90 Z1265 90),(R u90 Z1265 90)⟩⟩,⟨⟨Z336,(R (R Z1655 u95 95) u128 128),(R u63 Z3269 63),Z336⟩,⟨Z616,Z2054,Z4045,Z616⟩,⟨Z963,(R u126 Z2371 126),Z963,Z963⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u63 Z2821 63),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z402,(R Z1794 u97 97),Z3602,Z402⟩,⟨Z701,(R u98 Z2148 98),Z4073,Z701⟩,⟨Z1132,(R u111 Z2468 111),Z1132,Z1132⟩,⟨Z1401,Z2922,Z1401,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u90 Z1423 90),(R (R Z2964 u123 123) u125 125),(R u65 Z28 65)⟩,⟨(R u1 Z423 1),(R u98 Z1828 98),Z3823,(R u1 Z423 1)⟩,⟨Z713,(R u98 Z2158 98),Z4103,Z713⟩,⟨Z1156,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1156,Z1156⟩⟩,⟨⟨Z194,Z1490,(R u63 Z3035 63),Z194⟩,⟨(R Z507 u66 66),(R u98 Z1942 98),Z3923,(R Z507 u66 66)⟩,⟨(R u15 Z783 15),Z2230,(R (R Z4128 u45 45) u109 109),(R u15 Z783 15)⟩,⟨Z1228,Z2678,Z1228,Z1228⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R u126 (R u90 Z1539 90) 126),(R u126 Z3223 126),(R (R Z299 u66 66) u86 86)⟩,⟨(R Z560 u79 79),Z2031,(R (R Z4024 u45 45) u109 109),(R Z560 u79 79)⟩,⟨Z822,Z2267,Z4163,Z822⟩,⟨Z1274,(R u126 Z2781 126),Z1274,Z1274⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1736 98),(R u63 Z3274 63),(R Z351 u79 79)⟩,⟨(R u15 Z632 15),Z2064,Z4054,(R u15 Z632 15)⟩,⟨Z1038,(R u127 (R u111 Z2416 111) 127),Z1038,Z1038⟩,⟨(R (R Z1363 u31 31) u155 155),Z2869,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1430,(R u126 Z2997 126),(R u1 Z102 1)⟩,⟨(R u65 Z440 65),(R u98 Z1840 98),Z3896,(R u65 Z440 65)⟩,⟨Z722,Z2170,Z4109,Z722⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2616 u179 179),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1498 u125 125),(R Z3093 u188 188),(R u65 Z227 65)⟩,⟨Z522,Z1958,(R (R Z3930 u45 45) u109 109),Z522⟩,⟨(R u15 Z787 15),Z2242,Z4135,(R u15 Z787 15)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2695 u84 84) u114 114),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1628 u31 31) u160 160),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u15 Z314 15)⟩,⟨Z592,Z2044,Z4034,Z592⟩,⟨(R Z827 u79 79),Z2275,(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2802 u86 86) u114 114),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z380,Z1763,Z3325,Z380⟩,⟨(R (R Z666 u79 79) u109 109),Z2100,Z4061,(R (R Z666 u79 79) u109 109)⟩,⟨Z1069,(R (R Z2456 u47 47) u176 176),Z1069,Z1069⟩,⟨Z1381,Z2904,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1439,(R u126 (R u90 Z3010 90) 126),(R u65 Z128 65)⟩,⟨(R u65 Z449 65),Z1894,Z3903,(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u111 Z2197 111),(R (R Z4114 u45 45) u109 109),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1187,Z2630,Z1187,Z1187⟩⟩,⟨⟨(R u65 Z237 65),Z1503,(R (R Z3119 u123 123) u128 128),(R u65 Z237 65)⟩,⟨(R u15 Z531 15),(R u111 Z1993 111),Z3938,(R u15 Z531 15)⟩,⟨Z814,Z2255,Z4153,Z814⟩,⟨(R (R Z1260 u17 17) u26 26),Z2732,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩⟩,⟨⟨Z329,Z1646,(R u63 Z3238 63),Z329⟩,⟨Z613,Z2051,(R (R Z4040 u45 45) u109 109),Z613⟩,⟨Z960,Z2368,Z960,Z960⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u63 Z2815 63),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z398,Z1791,Z3493,Z398⟩,⟨Z671,(R (R Z2116 u97 97) u109 109),Z4068,Z671⟩,⟨(R (R Z1074 u81 81) u86 86),(R u111 Z2462 111),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z172,Z1457,(R u63 Z3025 63),Z172⟩,⟨Z486,(R u34 Z1916 34),Z3913,Z486⟩,⟨(R u15 Z779 15),Z2211,Z4121,(R u15 Z779 15)⟩,⟨Z1202,(R (R Z2645 u119 119) u123 123),Z1202,Z1202⟩⟩,⟨⟨Z275,(R u90 Z1532 90),(R u63 Z3135 63),Z275⟩,⟨Z547,Z2016,Z3952,Z547⟩,⟨Z818,Z2261,Z4158,Z818⟩,⟨(R u90 Z1267 90),(R (R Z2747 u119 119) u125 125),(R u90 Z1267 90),(R u90 Z1267 90)⟩⟩,⟨⟨Z342,(R (R Z1656 u95 95) u128 128),(R u63 Z3270 63),Z342⟩,⟨Z617,Z2055,Z4046,Z617⟩,⟨(R (R Z966 u81 81) u84 84),(R u126 Z2374 126),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u63 Z2823 63),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z403,(R Z1795 u97 97),Z3632,Z403⟩,⟨Z705,(R u98 Z2151 98),Z4074,Z705⟩,⟨Z1135,(R Z2487 u128 128),Z1135,Z1135⟩,⟨Z1404,Z2930,Z1404,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
