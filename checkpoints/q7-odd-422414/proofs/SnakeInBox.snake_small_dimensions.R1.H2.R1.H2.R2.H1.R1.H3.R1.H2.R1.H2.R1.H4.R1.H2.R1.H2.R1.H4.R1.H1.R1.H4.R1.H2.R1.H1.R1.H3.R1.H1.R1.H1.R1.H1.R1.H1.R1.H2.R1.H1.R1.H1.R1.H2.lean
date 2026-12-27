import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (lf 90119) (lf 101717107974297) (lf 8121032807) (lf 14630469667)) (node (lf 46732801122323) (lf 13490512009) (lf 3129438) (lf 128657491050586)) (node (lf 1318945) (lf 6510223437) (lf 3244363) (lf 1318945)) (node (lf 96218677297294) (lf 120960977617098) (lf 1425552) (lf 96218677297294))) (node (node (lf 5033287691) (lf 103366643761306) (lf 129207784521898) (lf 14631157850)) (node (lf 100065759912082) (lf 113813212455051) (lf 3244303) (lf 128658296356966)) (node (lf 1466531) (lf 133605361344659) (lf 3342685) (lf 1466531)) (node (lf 133602945179827) (lf 14832853149) (lf 102264782405656) (lf 133602945179827))) (node (node (lf 95118293082253) (lf 4094107681) (lf 1666395641519816754) (lf 128655075131446)) (node (lf 32437673615379) (lf 7315529805) (lf 3162407) (lf 32437673615379)) (node (lf 1324114368157466630) (lf 16443482325) (lf 3244397) (lf 1324114368157466630)) (node (lf 7852236853) (lf 12986944728738600452128) (lf 113260167282716) (lf 7852236853))) (node (node (lf 1204243) (lf 56630151028807) (lf 16443662549) (lf 15435874371)) (node (lf 981886983818403978) (lf 12322848423588720623630) (lf 3277117) (lf 981886983818403978)) (node (lf 1342130965958639626) (lf 12691792317210304249880) (lf 3424633) (lf 1342130965958639626)) (node (lf 1396146674501730326) (lf 1908965) (lf 786462) (lf 1396146674501730326)))) (node (node (node (lf 1335443) (lf 1531963) (lf 59930565173323) (lf 15435874339)) (node (lf 117108525703317) (lf 15638012041) (lf 3227907) (lf 1876064)) (node (lf 53328528793625) (lf 114912791199944) (lf 3440975) (lf 53328528793625)) (node (lf 1466419) (lf 120410617757850) (lf 13825605710) (lf 1466419))) (node (node (lf 10403029131) (lf 4094124085) (lf 15906726093) (lf 15436464230)) (node (lf 119307280507017) (lf 129207314800843) (lf 3490077) (lf 15704457322)) (node (lf 1417379) (lf 6241820755) (lf 3490145) (lf 1417379)) (node (lf 133603213631667) (lf 53332690034767) (lf 10201333784) (lf 133603213631667))) (node (node (lf 43432789794823) (lf 581699) (lf 134706483585203) (lf 113262180548666)) (node (lf 50031738740763) (lf 14832738507) (lf 3244331) (lf 50031738740763)) (node (lf 127005875364007) (lf 14564253847) (lf 3457393) (lf 127005875364007)) (node (lf 12148170901) (lf 106993846205060452603936802) (lf 126454307012636) (lf 12148170901))) (node (node (lf 5570256915) (lf 13893181639) (lf 66527500640313) (lf 119860592590926)) (node (lf 85837127663781805736280076) (lf 114363102478534) (lf 3522881) (lf 85837127663781805736280076)) (node (lf 102815948431499) (lf 119311240331416) (lf 3219847) (lf 102815948431499)) (node (lf 828762948696850582) (lf 57731273482311) (lf 15704342558) (lf 828762948696850582)))) (node (node (node (lf 4764852231) (lf 1414163272303001626) (lf 1630362445917274154) (lf 16241279011)) (node (lf 30238650343447) (lf 58829979639883) (lf 3350935) (lf 983136)) (node (lf 6509830169) (lf 12470404363979179180050) (lf 3293523) (lf 6509830169)) (node (lf 63225878454323) (lf 53332555816989) (lf 15436218470) (lf 63225878454323))) (node (node (lf 11476787339) (lf 103916399665309) (lf 893033) (lf 102266795671606)) (node (lf 7969714099905612644488) (lf 981897982156300426) (lf 3490079) (lf 7969714099905612644488)) (node (lf 1876137) (lf 5973385237) (lf 3309923) (lf 1876137)) (node (lf 8929043885775664726162) (lf 6376087631) (lf 10201530392) (lf 8929043885775664726162))) (node (node (lf 113811198713999) (lf 630857) (lf 134156727763122) (lf 15369453626)) (node (lf 102814874558603) (lf 15906513101) (lf 3391797) (lf 102814874558603)) (node (lf 1035927981531652258) (lf 14497235094) (lf 3359091) (lf 1035927981531652258)) (node (lf 16443187381) (lf 1053968771944571042) (lf 286750) (lf 16443187381))) (node (node (lf 14161191059) (lf 1646665) (lf 1693419987324829752) (lf 126457662455886)) (node (lf 8117414157133615939724) (lf 114363102445710) (lf 3227973) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 51133398212635) (lf 3408255) (lf 129204361715851)) (node (lf 100617260679318) (lf 1612345848116068390) (lf 1425571) (lf 100617260679318)))) (node (node (node (lf 110511187435657) (lf 103916399583387) (lf 129207851638955) (lf 12215238710)) (node (lf 100615582834835) (lf 99740291179273090748661770) (lf 3547567) (lf 16241279077)) (node (lf 417827) (lf 14295916691) (lf 3359067) (lf 417827)) (node (lf 63225878437907) (lf 14832853205) (lf 10200793112) (lf 63225878437907))) (node (node (lf 13624500363) (lf 12685107357) (lf 1990771) (lf 12214599734)) (node (lf 1269787) (lf 1679437) (lf 3227941) (lf 1269787)) (node (lf 1026919682631073954) (lf 16443416787) (lf 3457383) (lf 1026919682631073954)) (node (lf 4094074931) (lf 53332555800609) (lf 11678220316) (lf 4094074931))) (node (node (lf 7674566190327676371080) (lf 1745101) (lf 66528306159669) (lf 12483231802)) (node (lf 120409073868939) (lf 8707854109071898132620) (lf 3522871) (lf 120409073868939)) (node (lf 15637749897) (lf 1777753) (lf 3309941) (lf 15637749897)) (node (lf 31339772698647) (lf 860261) (lf 12482723870) (lf 31339772698647))) (node (node (lf 12013756563) (lf 7047159881) (lf 1941693) (lf 14630518874)) (node (lf 10551960966121102983190) (lf 5436465229) (lf 3211591) (lf 10551960966121102983190)) (node (lf 12684992683) (lf 12765570287955624935450) (lf 3539327) (lf 12684992683)) (node (lf 8120639543) (lf 127558852821158) (lf 12483584058) (lf 8120639543))))) (node (node (node (node (lf 9518817198302440800262) (lf 101717107875993) (lf 66527500755017) (lf 14631067738)) (node (lf 86321931657363) (lf 14564335817) (lf 3162371) (lf 133055537627226)) (node (lf 2214846493) (lf 6510223433) (lf 3342667) (lf 2214846493)) (node (lf 11745443982) (lf 990912328639266970) (lf 12214992950) (lf 11745443982))) (node (node (lf 2885902347) (lf 846779546229620890) (lf 1941613) (lf 1425504)) (node (lf 1253401) (lf 129207314784459) (lf 3326223) (lf 133056342933606)) (node (lf 1859747) (lf 1089990970819895442) (lf 3318163) (lf 1859747)) (node (lf 102816485367955) (lf 14832803997) (lf 10201096216) (lf 102816485367955))) (node (node (lf 112710479126669) (lf 499745) (lf 1666395641519685682) (lf 133053121708086)) (node (lf 50029859659795) (lf 5436448781) (lf 3211559) (lf 50029859659795)) (node (lf 100617059377319) (lf 9003002018649834406036) (lf 3285391) (lf 100617059377319)) (node (lf 93091568025198314593337364) (lf 12986944728738332016672) (lf 119857237147676) (lf 93091568025198314593337364))) (node (node (lf 1812127763) (lf 56630151012359) (lf 16443662517) (lf 15704342595)) (node (lf 981886983751221386) (lf 12322848423588720590862) (lf 3350935) (lf 981886983751221386)) (node (lf 102816082665643) (lf 12691900403601361141784) (lf 3449251) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 1941733) (lf 827422) (lf 1396146124410372118)))) (node (node (node (lf 10872832138) (lf 33539064487963) (lf 58830516477995) (lf 15436374118)) (node (lf 1237015) (lf 1663051) (lf 3285391) (lf 15435874400)) (node (lf 6509830175) (lf 114912656949392) (lf 3457359) (lf 6509830175)) (node (lf 32439284441139) (lf 1810525) (lf 14630912090) (lf 32439284441139))) (node (node (lf 11476770955) (lf 4094124061) (lf 15906726061) (lf 15704899690)) (node (lf 119307817394325) (lf 120410416439435) (lf 3359007) (lf 16241328242)) (node (lf 1482915) (lf 7852433491) (lf 3514795) (lf 1482915)) (node (lf 133602945163411) (lf 6510338139) (lf 126454038577176) (lf 133602945163411))) (node (node (lf 1216014781350232070) (lf 614467) (lf 133605898215603) (lf 119859250413626)) (node (lf 50031738707979) (lf 15906480331) (lf 3309867) (lf 50031738707979)) (node (lf 819750800968704162) (lf 14161600663) (lf 3482023) (lf 819750800968704162)) (node (lf 16443154611) (lf 106994141352965631956762658) (lf 128653330300956) (lf 16443154611))) (node (node (lf 5570453523) (lf 15503794375) (lf 1693419988130267224) (lf 13825212494)) (node (lf 6936696433977169445004) (lf 936862535504150670) (lf 3547567) (lf 6936696433977169445004)) (node (lf 129204227498123) (lf 1794139) (lf 3416479) (lf 129204227498123)) (node (lf 101167352135846) (lf 57731273482279) (lf 16241279006) (lf 101167352135846)))) (node (node (node (lf 2617434119) (lf 1414163272302936090) (lf 1630361895557480490) (lf 16241680498)) (node (lf 30238650327059) (lf 50033081278475) (lf 3449251) (lf 15435874405)) (node (lf 88521223381137) (lf 12470512450370236071954) (lf 3342675) (lf 88521223381137)) (node (lf 32439284424723) (lf 53332555767837) (lf 16241524850) (lf 32439284424723))) (node (node (lf 13624270987) (lf 12685107381) (lf 893009) (lf 12214362166)) (node (lf 7969822190145161576596) (lf 1053955576194228362) (lf 3522847) (lf 7969822190145161576596)) (node (lf 1482925) (lf 7852499029) (lf 3342691) (lf 1482925)) (node (lf 8929061900174174208146) (lf 6376087583) (lf 10469228572) (lf 8929061900174174208146))) (node (node (lf 113811198697611) (lf 11953940565911115726914) (lf 133605831098546) (lf 126456320278586)) (node (lf 120407060603019) (lf 14027432077) (lf 3359031) (lf 120407060603019)) (node (lf 12416524455) (lf 118761350283414) (lf 3391859) (lf 12416524455)) (node (lf 16443220149) (lf 1089997568963535010) (lf 1335326) (lf 16443220149))) (node (node (lf 10403111059) (lf 5973286983) (lf 2007261) (lf 128656685744206)) (node (lf 8117414155484147122316) (lf 113813011087502) (lf 3293509) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 50033349713947) (lf 3441023) (lf 129205167022219)) (node (lf 1515577) (lf 1612345298024710182) (lf 12214255651) (lf 1515577)))) (node (node (node (lf 1138699) (lf 102816351084699) (lf 129758144512202) (lf 12483674170)) (node (lf 10268893331) (lf 99740291233316286277107722) (lf 3383707) (lf 16242221170)) (node (lf 811043) (lf 16309248211) (lf 3391835) (lf 811043)) (node (lf 92487031319405306755432466) (lf 121510733455517) (lf 10939990040) (lf 92487031319405306755432466))) (node (node (lf 7453250302387237781643) (lf 12685058205) (lf 64329148424243) (lf 12214640694)) (node (lf 32437673631771) (lf 5436448843) (lf 3260709) (lf 32437673631771)) (node (lf 1368103) (lf 14295916693) (lf 3506535) (lf 1368103)) (node (lf 7852171315) (lf 53332287299617) (lf 100066027552796) (lf 7852171315))) (node (node (lf 936828446616682632) (lf 1876181) (lf 66528305913909) (lf 13825065027)) (node (lf 837755303000948874) (lf 1695823) (lf 3359035) (lf 837755303000948874)) (node (lf 1400875) (lf 66526963769429) (lf 3342709) (lf 1400875)) (node (lf 30239992635415) (lf 893029) (lf 548894) (lf 30239992635415))) (node (node (lf 14161240211) (lf 14027399367) (lf 1810621) (lf 14630559834)) (node (lf 10551960966121102983182) (lf 53331750412361) (lf 3293511) (lf 10551960966121102983182)) (node (lf 15906218155) (lf 12765570287405265141786) (lf 10470162460) (lf 15906218155)) (node (lf 66524279136281) (lf 127558852591782) (lf 1335363) (lf 66524279136281))))) (node (node (node (node (lf 1204363) (lf 101717040857256) (lf 128108407095464) (lf 786467)) (node (lf 117108257235091) (lf 15638077641) (lf 3187075) (lf 14630715482)) (node (lf 53328528793629) (lf 114912858316945) (lf 3359055) (lf 53328528793629)) (node (lf 11745411214) (lf 120960977617050) (lf 12483428410) (lf 11745411214))) (node (node (lf 5033385995) (lf 102816283967642) (lf 7315742797) (lf 1425509)) (node (lf 84122774184073) (lf 120410282221707) (lf 3162391) (lf 15436021862)) (node (lf 160535408967714) (lf 1744981) (lf 3375457) (lf 160535408967714)) (node (lf 133602810945683) (lf 14832738461) (lf 113259898847256) (lf 133602810945683))) (node (node (lf 1171471) (lf 466977) (lf 1666395090623021106) (lf 12214796342)) (node (lf 32437673615371) (lf 7315628109) (lf 3309863) (lf 32437673615371)) (node (lf 127005338443943) (lf 14564352199) (lf 3375473) (lf 127005338443943)) (node (lf 12416622771) (lf 1859683) (lf 10469769244) (lf 12416622771))) (node (node (lf 3422740499) (lf 12027628456416746422278) (lf 1103514964915290292) (lf 16241279043)) (node (lf 1286173) (lf 12322848423038629232654) (lf 3375425) (lf 1286173)) (node (lf 96218878664843) (lf 14564368537) (lf 3506553) (lf 96218878664843)) (node (lf 101717107859607) (lf 2007269) (lf 1875998) (lf 101717107859607)))) (node (node (node (lf 1543626759) (lf 32439015923739) (lf 1630362445917470794) (lf 15704342563)) (node (lf 17044108140563) (lf 50033081294923) (lf 3293443) (lf 15704342624)) (node (lf 53328528777241) (lf 1728595) (lf 3490127) (lf 53328528777241)) (node (lf 63225610018867) (lf 53332555817045) (lf 1179744) (lf 63225610018867))) (node (node (lf 13624254603) (lf 4094074909) (lf 1067481769849749676) (lf 16241770610)) (node (lf 119309428007061) (lf 129206509461643) (lf 3408159) (lf 119309428007061)) (node (lf 1417385) (lf 6241853525) (lf 3539297) (lf 1417385)) (node (lf 133603213598867) (lf 6510338127) (lf 128653061865496) (lf 133603213598867))) (node (node (lf 96216999387275) (lf 680003) (lf 134156727894226) (lf 12483035194)) (node (lf 102814874558611) (lf 13758980237) (lf 3162419) (lf 102814874558611)) (node (lf 1035923583082487970) (lf 14497235142) (lf 3506545) (lf 1035923583082487970)) (node (lf 12685090997) (lf 106994141370980030466244642) (lf 133051376877596) (lf 12685090997))) (node (node (lf 10403094675) (lf 15503843527) (lf 1693419988130267192) (lf 13825253454)) (node (lf 8117288054694580748428) (lf 936862535504150670) (lf 3178821) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 51133398278219) (lf 3359103) (lf 102816082649227)) (node (lf 101167352135830) (lf 1612345848116297798) (lf 983070) (lf 101167352135830)))) (node (node (node (lf 4765048839) (lf 1414162721943142426) (lf 130307900334283) (lf 983075)) (node (lf 30238650327047) (lf 58829174300683) (lf 3482023) (lf 15436914790)) (node (lf 319523) (lf 14698586323) (lf 3211609) (lf 319523)) (node (lf 63225878470707) (lf 53332555702301) (lf 1179768) (lf 63225878470707))) (node (node (lf 11476885643) (lf 103916399599773) (lf 860241) (lf 113261912113206)) (node (lf 7969822186296669536392) (lf 1053962173263995018) (lf 3178789) (lf 7969822186296669536392)) (node (lf 1876141) (lf 14564368595) (lf 3359079) (lf 1876141)) (node (lf 1482805) (lf 6375989279) (lf 10469269532) (lf 1482805))) (node (node (lf 95667176464522) (lf 1679561) (lf 2007157) (lf 128655343566906)) (node (lf 120409073885339) (lf 15906611405) (lf 3408183) (lf 120409073885339)) (node (lf 15637749927) (lf 14497136790) (lf 3424627) (lf 15637749927)) (node (lf 1499191) (lf 1089999767986790562) (lf 1425438) (lf 1499191))) (node (node (lf 12013723795) (lf 7047028807) (lf 2007229) (lf 133054732320846)) (node (lf 8117414157133615890572) (lf 1712209) (lf 3342661) (lf 8117414157133615890572)) (node (lf 6862972516324592599178) (lf 12765570287955625001034) (lf 3473791) (lf 6862972516324592599178)) (node (lf 3825655861) (lf 127008828350631) (lf 12215148598) (lf 3825655861)))) (node (node (node (lf 1812062219) (lf 103366643826858) (lf 129758144512170) (lf 1425475)) (node (lf 12282175639) (lf 120410416455883) (lf 3162383) (lf 983141)) (node (lf 1368227) (lf 14698569875) (lf 3490139) (lf 1368227)) (node (lf 102816619602099) (lf 14832853197) (lf 11678187544) (lf 102816619602099))) (node (node (lf 86321394720907) (lf 12684992669) (lf 63228563054643) (lf 15369420854)) (node (lf 50029859676187) (lf 6241755211) (lf 3309861) (lf 50029859676187)) (node (lf 56628540137479) (lf 14832836821) (lf 3391851) (lf 56628540137479)) (node (lf 3825639445) (lf 12986944728738600517712) (lf 102265050841116) (lf 3825639445))) (node (node (lf 936836693155233932) (lf 125358554317000) (lf 13724904574675183108148) (lf 14630469699)) (node (lf 981870491076804746) (lf 43435743043599) (lf 3391803) (lf 981870491076804746)) (node (lf 58827831861259) (lf 66526963769417) (lf 3252619) (lf 58827831861259)) (node (lf 1396146674501828646) (lf 958565) (lf 13825064990) (lf 1396146674501828646))) (node (node (lf 14161436819) (lf 14564270279) (lf 16443482301) (lf 15369715802)) (node (lf 10551960966121102950414) (lf 5436465225) (lf 3342663) (lf 10551960966121102950414)) (node (lf 96218677297294) (lf 121510733373595) (lf 1179678) (lf 96218677297294)) (node (lf 8120639541) (lf 127008761233574) (lf 13825064995) (lf 8120639541))))) (node (node (node (node (lf 1335435) (lf 101716906541208) (lf 1925227) (lf 1335392)) (node (lf 99516339658901) (lf 15638143177) (lf 3195139) (lf 827488)) (node (lf 2214846489) (lf 114912858284177) (lf 3408207) (lf 2214846489)) (node (lf 96218677297294) (lf 120960977551514) (lf 1179715) (lf 96218677297294))) (node (node (lf 9597722763) (lf 1548349) (lf 1639370194860933196) (lf 1876142)) (node (lf 119307280507029) (lf 129206375243915) (lf 3211543) (lf 133056611369066)) (node (lf 1384611) (lf 5973385299) (lf 3440993) (lf 1384611)) (node (lf 102816619585683) (lf 995415378645057692) (lf 119856968712216) (lf 102816619585683))) (node (node (lf 43432789794827) (lf 175925887434784) (lf 134706483716307) (lf 12482797626)) (node (lf 50029859659787) (lf 14027432139) (lf 3195179) (lf 50029859659787)) (node (lf 127005875314855) (lf 14564352151) (lf 3441009) (lf 127005875314855)) (node (lf 12685058227) (lf 63229100089443) (lf 10469810204) (lf 12685058227))) (node (node (lf 5570224147) (lf 12027736542807803314182) (lf 66528306077785) (lf 983107)) (node (lf 85837127663781805736280084) (lf 114912858300615) (lf 3440961) (lf 85837127663781805736280084)) (node (lf 129204361732267) (lf 14564270233) (lf 3187075) (lf 129204361732267)) (node (lf 100617327796375) (lf 1892455) (lf 15435874334) (lf 100617327796375)))) (node (node (node (lf 2617368583) (lf 1414163272303001642) (lf 1630362445917470762) (lf 15704809578)) (node (lf 17044108140551) (lf 58829174317131) (lf 3326211) (lf 16241279072)) (node (lf 6509830173) (lf 63228026200147) (lf 3162451) (lf 6509830173)) (node (lf 32439150206995) (lf 53332555817037) (lf 1876112) (lf 32439150206995))) (node (node (lf 10403045515) (lf 1423171021246464028) (lf 7315726417) (lf 1425528)) (node (lf 6789122479188201341064) (lf 129207314768011) (lf 3440927) (lf 6789122479188201341064)) (node (lf 1482921) (lf 7852466261) (lf 3162467) (lf 1482921)) (node (lf 6863008549520194945170) (lf 6510338079) (lf 133051108442136) (lf 6863008549520194945170))) (node (node (lf 113809185431691) (lf 811075) (lf 134156727894194) (lf 12483076154)) (node (lf 120407060603027) (lf 14832771277) (lf 3277107) (lf 120407060603027)) (node (lf 1035927981128999074) (lf 118761350283414) (lf 3539313) (lf 1035927981128999074)) (node (lf 12416622741) (lf 133606435250403) (lf 10469965852) (lf 12416622741))) (node (node (lf 12013707411) (lf 126457663258823) (lf 1693419988130136120) (lf 15369617486)) (node (lf 8117414157133615939732) (lf 114363102478478) (lf 3195205) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 51133398278171) (lf 3383707) (lf 129205167055019)) (node (lf 101167352037526) (lf 1612345848116297766) (lf 1425443) (lf 101167352037526)))) (node (node (node (lf 92919001391241) (lf 103916399648939) (lf 130307900137643) (lf 1335416)) (node (lf 10256632912558071889926) (lf 58829979607051) (lf 3514795) (lf 15704342629)) (node (lf 352291) (lf 16309199059) (lf 3342681) (lf 352291)) (node (lf 63225610002451) (lf 12839352759550854397980) (lf 85772107743256) (lf 63225610002451))) (node (node (lf 13624369291) (lf 12685107373) (lf 202317388120144) (lf 119858981978166)) (node (lf 7969822190145161576584) (lf 1053962173398212746) (lf 3195173) (lf 7969822190145161576584)) (node (lf 1876149) (lf 14832804051) (lf 3424615) (lf 1876149)) (node (lf 3825639475) (lf 53332555800657) (lf 10940022812) (lf 3825639475))) (node (node (lf 720655664502898824) (lf 1745097) (lf 66528306159701) (lf 133053390143546)) (node (lf 120409073868947) (lf 15906480269) (lf 3424567) (lf 120409073868947)) (node (lf 15637881001) (lf 14094483606) (lf 3473779) (lf 15637881001)) (node (lf 31339772796951) (lf 827491) (lf 12214255646) (lf 31339772796951))) (node (node (lf 14161207443) (lf 5973352521) (lf 1941725) (lf 13825409102)) (node (lf 17044242358287) (lf 53331750412365) (lf 3162439) (lf 17044242358287)) (node (lf 8633859947400709554314) (lf 12765570287955625000986) (lf 3506559) (lf 8633859947400709554314)) (node (lf 3825655833) (lf 127558852821190) (lf 12482723875) (lf 3825655833)))) (node (node (node (lf 2885804043) (lf 103366643826842) (lf 129758144315562) (lf 13825851470)) (node (lf 12282159251) (lf 129206509478091) (lf 3211535) (lf 1876088)) (node (lf 1400995) (lf 16309182611) (lf 3244381) (lf 1400995)) (node (lf 100617462112403) (lf 121510733389981) (lf 100065759117336) (lf 100617462112403))) (node (node (lf 112710479093899) (lf 499769) (lf 1666395641519816786) (lf 126456051843126)) (node (lf 50031738724379) (lf 6241787981) (lf 3326245) (lf 50031738724379)) (node (lf 1324087979878400006) (lf 16443449557) (lf 3457387) (lf 1324087979878400006)) (node (lf 7852204085) (lf 12986944728738600517664) (lf 10469531676) (lf 7852204085))) (node (node (lf 936836693155217544) (lf 1630279) (lf 13724918087123332661300) (lf 786499)) (node (lf 981886983818403986) (lf 12322848423588720623686) (lf 3522875) (lf 981886983818403986)) (node (lf 1342104577679573002) (lf 66526963769369) (lf 3375481) (lf 1342104577679573002)) (node (lf 1396146674501828630) (lf 1876195) (lf 14630469662) (lf 1396146674501828630))) (node (node (lf 7748434236364146507923) (lf 15638012103) (lf 134156258083004) (lf 126458467762266)) (node (lf 10551960965571011592206) (lf 6510223439) (lf 3195211) (lf 10551960965571011592206)) (node (lf 11745444006) (lf 120410684874907) (lf 1335440) (lf 11745444006)) (node (lf 8120639513) (lf 1908841) (lf 13825761358) (lf 8120639513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109a356c31b0699 0xbfc16f46af87b6 0x1a4434286770752 0xbfc1d682de8753) (w 0x92412783ec8d63 0x45408d83ee8d67 0x1ade141825c8d6b 0x12aa35cc56f0a69)) (q (w 0x100434844ab8ade 0xd7c2d546bb8d16 0x1afe06480f88d7b 0x17b432c83ab0216) (w 0xc402a46c18d0a 0x1b1618282ee8d87 0x126427446c780a2 0x1a9435e868a89d3))) (q (q (w 0x1b2605c821e8d7b 0x139c365c5630ac1 0x15842b1854689cf 0x1b36156800a8a8f) (w 0xfda367c0c90c99 0xd9c12e46d1879e 0x1b56255855e8da7 0x15862b085630a4d)) (q (w 0x1b5e08583af0785 0x2a36cc40108d5 0x12ac29246db80ea 0x15de2bb84808dbb) (w 0x3f436fc4b1092e 0x126c2b684808dc3 0x157a371c55f0937 0x15bc2b646e58ade)))) (q (q (q (w 0xf0c373c4810a4a 0x1bae35c855e8dd3 0x11ba26dc56f09b5 0x125429c46ed8dc6) (w 0x1b62378c3f30ddf 0x1b9426946d98dc6 0x1bce15483808dcb 0x101237ac1f303d9)) (q (w 0xc6c1c046f782aa 0x1bee16386b68df3 0xc1c12e46fd85e2 0xfd40f846ff860a) (w 0x17a2380c1ab08a6 0x126425947038216 0x13c42ae85408967 0x61a213c253084e))) (q (q (w 0x6a410e470582de 0x1c2608585e68e0f 0x1c2e24084990af1 0x1c36123822b0b85) (w 0x42c387c0c901f5 0x1bf637e82f28e23 0xaac179802f070d 0xfec0ab81ea8e27)) (q (w 0xebc2ef4715828e 0xecc2f047178756 0x163238bc7170cf2 0x6b400547198216) (w 0x159c266471b8242 0x1c760fc81dc899b 0x1c7e13d828306a9 0x3f2364c2270d91))))) (q (q (q (q (w 0x1392390c1090122 0x5241fc472389b6 0x1c9e11c821e8e4b 0x142a394c52b0a51) (w 0x14ac286450b8a96 0x124e24984d68a1b 0x2a26bc6dd0781 0x1462395c0cf01a6)) (q (w 0x1cb629285198ade 0x1cae2fc872b0c95 0x344301c6030015 0x1cae39580d5019a) (w 0x2a397c6070015 0x124427a45f98bf2 0xba2398c4bf04a6 0x15cc240473384da))) (q (q (w 0x1c2e38584d88e6b 0x1cde1ce829d070d 0x5fa369c3650da5 0x1406f47398292) (w 0x15bc26940df81c2 0x134e37281e081c3 0x2a257c493095d 0x5240f845f58bea)) (q (w 0x1cf61ce825c8e77 0x1a4224bc4970961 0x133a39fc63903f2 0x122e25d819b0916) (w 0x12fa267c4ed04a5 0x13d4248c1250922 0x113a0dec253037a 0xd410e44bf87ca)))) (q (q (q (w 0x4840f84741843e 0x5bc0bf4743823a 0x1d1e0b7841e8e8b 0x6123a4c3cf0839) (w 0x15bc282474b8292 0xb8c3a7c5250e9b 0x1d4e2b5851a8ea3 0x17523aac26905e1)) (q (w 0xe023abc61f076a 0x5240c347598556 0x194c11585c88eb7 0x173411586568ebb) (w 0x1d8620083f08ebf 0x2a3b1c5f10015 0x17fc00547438e86 0x1a2c1d785e68bff))) (q (q (w 0x1d9e1e385e88ecb 0xf1c34647698bd6 0x1da41d7868f0ed7 0x17941d786888ed3) (w 0x181c1d785d28edb 0xf7c1f2844c8c0f 0x1dc60b681828edf 0xc641a8477380a6)) (q (w 0x4740a6477586ca 0x125624a8548829b 0xc2e12b82590615 0x151e21b854708e1) (w 0x15a2a4c5630aa9 0x1542015c02b0062 0x1442be45518ade 0x1dde20084368aab)))))) (q (q (q (q (q (w 0x1de62a9856b09a9 0x87a3bdc2f505e1 0x8423bec1c5039a 0x120a3bfc2470e46) (w 0xc25a87818ace 0xd7c2374783824a 0x154e2b585528f0b 0x120e24284830005)) (q (w 0x12160f086e508e1 0x7de0fb81f90b61 0x137a372c1f90c31 0x7e433b44998932) (w 0x1e160fd878489bf 0xf4e09183df07a5 0x1e1e01a80370841 0x10823c4c2a905e5))) (q (q (w 0x11c23c5c0310066 0xebc2ee478d8802 0xed42f0478f875a 0xaa41dac78f0cd6) (w 0x56c0c3478f8e2e 0x1dfe115877e8f23 0x1dfa3c9c16f0305 0xebc2d4477f832a)) (q (w 0xebc2eb47958b32 0x65422247978c72 0x1cf61cc873c8f33 0xc741c4479b8702) (w 0x181c005479d81ae 0x1e7e19f84648c0f 0x1e862ea83af0c45 0x35c1c247a380a6)))) (q (q (q (w 0x1e9e134873c8f4b 0x60a29fc54b0a7d 0x65410847a982f2 0x14f62b5853c8f57) (w 0x13b4287c5670a1d 0x1ebe13483548f5b 0x14da3d8c31b0711 0x9b417947b38ac6)) (q (w 0x1ede19e825c8f6b 0x1ee6167871f06a2 0x81a3ddc18903e1 0x14fc20847bd825a) (w 0x5360a9814c8f7f 0x13b22cdc59b0015 0x13b612980030f02 0x62e0c581930f05))) (q (q (w 0x7c2093c1270015 0x6a411241938352 0x1cc639881248f03 0x15321e8c3df07a1) (w 0xc6c1a8454d8a56 0x1f0e1a0844c8f83 0xd423e2c2a905d1 0x4923e3c35704fa)) (q (w 0x1b741df448b8916 0xe0405c838b01f2 0xe1236ec31b0f62 0x114a3e4c3890592) (w 0x67c0f647cb8352 0x12b62b584ac8f9b 0x15c23e7c6e7077d 0x12041ba87d18ea6))))) (q (q (q (q (w 0xa3414984ec8fa7 0xa4e1e7844c851b 0xe141c080370565 0x72c224846489db) (w 0x104c10684448893 0x12b6256851a841b 0x146e14880bd06f1 0xac23eac0bb01f1)) (q (w 0xd5a3ebc25d062a 0xbc17747d984da 0x1cb41df47db806e 0x138c281472d86ee) (w 0x140e0018299091e 0x106a3eec1a90c35 0x1f8614f87df8852 0x14a23f1c6e308e1))) (q (q (w 0x12f409245298a9a 0x15360d4844e897b 0x11423f2c10b0ba9 0x1c2c0ef47e78312) (w 0xf0c3a782de8e17 0x1fae1c885b88fd3 0x186a3f3c4550fcd 0x1b7c07c47ed843e)) (q (w 0x1fc62af878c8fdf 0x14ec3f9c40107d9 0x1fde17f84368feb 0x1e023fcc03d0075) (w 0xbec1e147fb82e6 0x149417f83c28ffb 0x1ffe240856d0ade 0x15cc2b185370fe5)))) (q (q (q (w 0x4242ce45378902 0x15ce36f86be8ac7 0x186a2b8c5710901 0x16e2400c5d50ae6) (w 0x20161c888038472 0xf02403c56b0ae1 0x13d4129480985fe 0xecc084880089eb)) (q (w 0x14ac3fa48018baa 0xe3c281837b0a3a 0x138c28983130e5a 0x23c0468003091e) (w 0xd942ce88010212 0x18741ab835104be 0x18a419284070bde 0x186c2ea80c90756))) (q (q (w 0x274400859c811b 0x6c16d808d0116 0x23e04e859c811b 0x2341ac835f06a2) (w 0x6ac0d4800b0c46 0x11842268451078a 0x23621c85f10c5e 0x10041f686eb08e1)) (q (w 0xd5c12f85138c52 0x1d405046eb83f6 0xd641b2859d0dd6 0x11341e284510c32) (w 0x1b9428946eb88c2 0x3f2289c34d04be 0xbd41dd82ef008a 0x12c42b78545086e))))))) (q (q (q (q (q (q (w 0x1fd41f6852b0a6a 0xeac31484230802 0x97c04585130baa 0xf14375834d06a2) (w 0x2343178461089a 0x1602046c6230c42 0xbfc2a344b1809e 0x108c30c81fb0802)) (q (w 0x6a440045138b3a 0x11442ce862f0a26 0xd6419f83650c46 0x18a41ab834d0116) (w 0x1884046861f04de 0x85424c8578811b 0xe641c042158902 0x1d4366408d811a))) (q (q (w 0xcfc1a6835104de 0x10542f8844d08a6 0x13ac26c408d811a 0x13ae08887ce89b3) (w 0x1132289c5750901 0x23604683cf08c2 0xd4229ac26f0699 0x10a412e454786b2)) (q (w 0x236313808d0aeb 0x972366c7e50781 0x2343138429062e 0x1bae03b81ec811b) (w 0x94a396c14707f1 0x1bdc1fe44f189e2 0x201c26e46f787ee 0x87a3fac21309bb)))) (q (q (q (w 0x158c2ea41d383a6 0x158e2f8800b0136 0xfb2400c6e70779 0x3241bc4807878a) (w 0x203618286c29017 0xd341ab809d06d1 0x14e42a58512901f 0x13ce27982528a73)) (q (w 0x97c174880d05e5 0x106c1e2853907da 0x974046829f083e 0x14e631183ab0c4e) (w 0x175424d85250dad 0x14d417f83590a97 0x188c1d585390c3e 0x14e6314862f0802))) (q (q (w 0x1882406c2a30f35 0x189c12e880d0a72 0x20362b0846a8a73 0xd7c1a8809b0b39) (w 0x200c30d481186b2 0x94a401c0c9017a 0x1d441e147ad8f5a 0x1476295851c8ea3)) (q (w 0x15b42b785250d99 0xcf41c0456d8902 0x205606c83889027 0x18a229bc5370c51) (w 0x2241a148178db2 0x106c01c82b08687 0x13741084819883a 0x1b940ff808e89bb))))) (q (q (q (q (w 0xd3412f8536811f 0x118422683c50c5e 0x139c123481b8a72 0x89c0ff811108e2) (w 0xcf4369847f0b3a 0x188c200881b06b2 0x964046862708c2 0x1e84314862f0a72)) (q (w 0x12043e8837689cf 0x5e40ba4539817e 0x1b6c1a847d1842e 0xd3236dc0390be2) (w 0xcfc36d481b84da 0x106c22684530e92 0x1b6e273808d079e 0x1bc1de80f30fd5))) (q (q (w 0x1494005881100f2 0x97c35885050ade 0x189c2f8862f0dee 0x114c3e8861f05fe) (w 0xb3431087570be2 0x97415182c9053e 0xa2c31386230db6 0x1d241e7841b0072)) (q (w 0xf42273c08d09ce 0x4840d943d18246 0x52e08e814a8367 0x11920a8c11d02a1) (w 0x48c1ea446587ca 0x6c609081b087ab 0x5da0bac11f02e9 0x4740a74177823e)))) (q (q (q (w 0x6be09081ae829f 0x1012216c3e30859 0xf943cf440587c2 0x11261f284488a0b) (w 0x11720b0c11702c1 0x924133445d87ba 0xa6e125829a84cf 0x117a14cc24b0531)) (q (w 0x4640cd445f87ba 0x4fe08a813e8337 0xc4a188c24d0621 0x45c0af4313849a) (w 0x50608a814082bf 0xf2a132c24904c9 0x46c1e443cb8236 0xf3608d83cc8793))) (q (q (w 0x1dd22b7c3af0e41 0xecc35f45f18136 0x1b6e1d787108d7f 0xa32281c24b0a05) (w 0xeb43f4428d8496 0x123624680028e23 0xa247c48f0005 0x12240014487890e)) (q (w 0x122625a81248007 0x49225ac4b70249 0x12ec09244b78972 0x70e26881c2824b) (w 0x1202129c4ef04a5 0x15ac0e144818af2 0x12a629584a88387 0x13da25cc5670a5d)))))) (q (q (q (q (q (w 0x159c24e44bb8ace 0x12962b384a4893b 0x131a260c5670981 0x15a427f44c78ad2) (w 0x121e2b4848689a3 0x94a25ac5690969 0x157400142538ad2 0x12de2ae84b68007)) (q (w 0x492277c55d09e1 0x148c27d41258a86 0x13de291851089e3 0x13ca246c5230919) (w 0x138c25144f38a46 0x123e271848e8947 0x2a08ec11d0015 0x48c005412b8256))) (q (q (w 0x47e08f800a8247 0x2a090c1210015 0x17ec00541298252 0x13ee2e9800a89c7) (w 0x2a27fc60b0015 0x16dc00545118c26 0x14ae30b800a8a47 0x2a297c60f0015)) (q (w 0x1c09c400b8afe 0x260048138800f 0xf2209cc24f0795 0x93c1e643c9849e) (w 0x4e61eb81388797 0xf2a1e4c3d70791 0xf7c1ea43cb87ae 0xf5619c8448879b)))) (q (q (q (w 0x482224c7530ae1 0x126c3f84543800e 0x159e11582468abb 0x1fc22b4c49b09c9) (w 0xcdc3e1456b81c2 0x113c19c84528af3 0x16de07d85d48aff 0xba42e9c0330569)) (q (w 0x30c2ea45fb85e2 0x183e224851a8c17 0x1d8a0bbc74102ed 0x1bd2309c0070012) (w 0x27c3b146178312 0x2e418683848e43 0x1e7e19987308eeb 0x91a3e1c25f05bd))) (q (q (w 0x1fbc2ea47d189d2 0x15a62b482468fd3 0xd323f5c0f90ba9 0xdb6186836d0f86) (w 0x1d8a3e1c26d0ded 0x1cc3b147f18066 0xe1401b881186a2 0x207e18a881d8702)) (q (w 0x1bb2410c7db0ec5 0xc341a8482383fe 0x184e3138612904b 0xdd23d6c7ad0625) (w 0xa443e948278522 0x20a600882668fa7 0x20ae17f82e10d62 0x2002416c4590979))))) (q (q (q (q (w 0xe9412e482f85fe 0xbfc36648318746 0x20d62bb87291067 0x10da41bc3c50889) (w 0x103441586b107d2 0x126c29e850d0a8a 0x18ac14885710aee 0x2361ae8423011a)) (q (w 0x20ae23083170685 0xb8416f84f91051 0x20e61ae83b704a6 0x91a41dc6d70ba9) (w 0x11640fe84430372 0xee41b684f3097a 0xe3441d835906ba 0x143417f8833071e))) (q (q (w 0x120427485770e52 0x17bc31787350a92 0xd321b6c6250c3a 0x1dc1914833861a) (w 0x14c241dc355069a 0x4e609c831309ee 0xc4e170882905bd 0x9ac14886d10c55)) (q (w 0xffc20086291072 0x144c2868495086e 0x13e41db808d0aee 0x1874312835d04a6) (w 0x236211838d071e 0xdbe1b780670fd1 0x18ac3f4c3cf0835 0x18a441c828b0522)))) (q (q (q (w 0xe341c7861d0c4a 0x18941b787ac9053 0x182c247436f8c3a 0x98c1b7837b003a) (w 0x1abc14886b105c2 0x12544148401086e 0x15dc28987530a1a 0xedc1dc85ef0ae2)) (q (w 0xd74277854109ea 0xe341c7861d0c4a 0x18bc1b6862d011a 0x6fc22e401d906a) (w 0xbfc2a5408d88e2 0x113200ec01d037f 0x11aa1b6c461062e 0x2741aa408d811a))) (q (q (w 0x150613583fa86df 0x152e0d08463089d 0xb7a305c447101d 0x123a357c2bf057a) (w 0xb8c16f8021001a 0x20f616582b29053 0x147e277851f072d 0x110421f806b0621)) (q (w 0xa8c369881080d7 0x189c1c08385055e 0xc7406987629023 0xa6a41fc381070e) (w 0x210617182df0042 0x1d8a421c2cd00b1 0x41334845855e 0x13e4280829b1082)))))))) (q (q (q (q (q (q (q (w 0xd7412984ef1072 0x16e214dc3b706b6 0x211414d8395107e 0x18942038811063a) (w 0x18841af859d0c3a 0x22c3f5429b8716 0x1114205821489df 0x186c3f788290332)) (q (w 0x97c3b180d90baa 0xc7405c84ef06aa 0xa2c1c08387061a 0x187431284f51072) (w 0xd741ac838b0bde 0x12cc1db83b906b6 0x143439a85490902 0x6440af43b98aee))) (q (q (w 0x7c22184c7097a 0xc3423384f909e2 0x10dc17083130822 0xae416282bd09da) (w 0x189414d862b0772 0xedc1ae82db0bde 0x15c429e87350a92 0x144c24a85770a1a)) (q (w 0x18841c5862f037e 0xb142134191803a 0xee620084370537 0x18bc30e8625080e) (w 0x131e12f83548817 0x13c616282bd0819 0x133c287882d00d5 0x18ac1e384f109e6)))) (q (q (q (w 0x14f424a81910816 0x1cd42b885130a92 0x742f7861d0c4a 0x6fc1db835b06ba) (w 0xc6c40e41918c5e 0x12540c8862c892b 0x18841c581bf06b2 0x9ac1a6401d803a)) (q (w 0x1b44143834c8323 0x20d20dfc4e704d6 0x34c3d8401d803a 0x14060e5846489cf) (w 0x143e1fe827f07f1 0x87a388c2ff0e21 0xb2440c47eb81aa 0x6c2408c3cf0fd2))) (q (q (w 0x20761128221038e 0x88226bc4d701f1 0x26c3b1482981a2 0x95c135883a906b) (w 0x20fe04588249073 0x188a420c28b070d 0x13cc416401d803a 0x21160d481ea905b)) (q (w 0x1174423c4910ab5 0xe6c12e4849865e 0x13240b0439b873e 0x1b9c1e044c9896e) (w 0x110a426c2ff1097 0x52c1fc41998332 0x7bc0e281b2909f 0xcd437d41c583e2))))) (q (q (q (q (w 0x1b5e1ac86d690a3 0x1ade19e82cf0d6d 0x1f7a429c0cf0709 0x1e40d847df8546) (w 0xfda42ac21d0442 0xc341a9485787fe 0x2de00b80b686a7 0x184e11d823d0c25)) (q (w 0xf0242cc32108a5 0xb3c12e45298a52 0x21760d4821e90b7 0x1f3a42fc26d07ed) (w 0xcd437948618fca 0x16de02285b690c7 0x1d8a432c17b02e9 0xbca433c25d0be2))) (q (q (w 0x13c3b14869809e 0x11140dd845e90d7 0x104075443f887e 0x65c247486d8226) (w 0x13f422286190036 0x994186809d0ac6 0x9cc00a834d06aa 0x18741f683ef04be)) (q (w 0x1e9c1c041978bde 0x158e17a86cc89fb 0x9b439987f105e1 0x1fc603a821e8d9b) (w 0x1752437c2f50ad9 0xc1c2c0487181fa 0x2e42db487384ba 0x21de1cd838690eb)))) (q (q (q (w 0xc341ab808b10e1 0x1494259851906ea 0x167408883bf0a5a 0xa2c14f80450da6) (w 0x189c136873305e2 0x21c61ac801d0c3e 0x9b4366807706a9 0x9a441d48799036)) (q (w 0xc4177487b84ae 0x21fe156842110fb 0x21e2431c33d10c5 0x21c600e861f10e2) (w 0x20ec18c886b0615 0x3f2440c26d1036 0xc642ea87d90116 0x189c182886b04ba))) (q (q (w 0xf5423f4883808a 0x1f944418580910b 0xa0c1de852d0966 0x7430f888106b2) (w 0x188c310887105ea 0xd5441a859c910f 0x2004444c35906be 0xbd444387b5055a)) (q (w 0x7430f826d10e2 0x2006310862f0c46 0xd7c43d88670b39 0x1f843f283bf06b2) (w 0x7430f862710fe 0x158c2bb872907a6 0x188c40085770e52 0x21fc3b145638c5e)))))) (q (q (q (q (q (w 0xaa443a83869003 0xc1c361841e90cf 0x12cc433873d08ee 0x189c3f283c10a5a) (w 0xaa439982f50f6a 0x158c311801d0c3e 0x5d43ce87628d87 0x106c210817b10fe)) (q (w 0x1f94294479d8552 0x108c3148401086e 0xf4c20d879d05ea 0x188c2b182a90d86) (w 0x14a600e861f0c5e 0x1bcc1c3807b1041 0xa1c37b45638552 0x189c3cec8790d87))) (q (q (w 0x14a41e6885f04da 0x1f0a410c01d0c3e 0xf3442f8821050a 0x189c00e861f0a52) (w 0xc5404f87d88f87 0xaac12e87630296 0x21e43998287053a 0x1fa410c1550c4e)) (q (w 0xb9c1c04867810a 0x15862b083be90e3 0x94c00a84f904c9 0xc0c180845707de) (w 0x189429b88170802 0x1ecc314801d0c3a 0x94a43dc3bd0e6a 0xf0413284f90602)))) (q (q (q (w 0x65e1f78197002a 0xc0c18084571059 0x17bc30e8625102e 0x126c292887a902f) (w 0x21ee12984f8905b 0x189429b8401032d 0x1494314801d0c3a 0x1cd42a487b30936)) (q (w 0x16741ad835d06b2 0x18a41e3882d06be 0x188c294862b0f86 0xe9a0cbc62d0c5e) (w 0x10d4238452984ae 0x21ac14582ee8f87 0x21864308622905b 0x1b72443c2c90f6d))) (q (q (w 0x167415585d50222 0x7430f809d0e42 0xc0c39846dd8116 0xa1440047218602) (w 0x6fc36886f7063e 0x6fe1368627079e 0x44435f87dd08a1 0x203c2ce85d508c2)) (q (w 0x1f64141808b013a 0x1f7613686231036 0x200618f809f06a1 0x187c1ac886f10f1) (w 0xa7c362486f803a 0x3f409e804a8d8b 0x175430c801b07e2 0x22c04e883504be))))) (q (q (q (q (w 0xdd241ac351069a 0x20d4186831f105a 0xc042c084f50946 0x18942b682f50776) (w 0xd6c31484010c3a 0x15dc28e849706ba 0xd7c2ce87350f66 0x21bc00e861f06b2)) (q (w 0x1ab43d384948777 0xeec31044a38c4e 0x21841ac862f0946 0x65c311801d0c3e) (w 0x206c223885e832f 0x1ccc2e982f08777 0x1afc2ea44a384da 0x17ea2b6c7d90116))) (q (q (w 0x6b4112458184d2 0x1e9e27985588ba7 0x2e440180c90fd9 0x20b60ae84128fdb) (w 0xda2190c32110a5 0xc2c07980f10156 0x21ac01382831006 0xab417988810b6e)) (q (w 0x9e366826d0c42 0x15b423f88050c35 0x1bdc19a833f082a 0xe2c31382830dfa) (w 0x9b4179852d0966 0x12cc01387628157 0xe2c1c885b90a5a 0x187c3118621032e)))) (q (q (q (w 0x1fb2013c5d5003a 0x15bc30d8619034e 0x17542b6c0fb0e1e 0xa7c36980450b3a) (w 0x189c399887905e2 0x7430f826d0c46 0xd5403b881a8adf 0x220c02a461b84da)) (q (w 0x15bc30d82830156 0x14b42598027000a 0x188400e861f032e 0x1b7c2b640278c46) (w 0x1142ea86d30b3a 0x21e417886cd053e 0x9c1e182f50e66 0x7430f826d0c4e))) (q (q (w 0x1e72013c6230c42 0x126c29283c305ea 0x189c01383cd07ee 0x7430f826d0c46) (w 0x1ec03987d8804f 0xad4055881a8adb 0xdc1bd830d058e 0x14642db82f30516)) (q (w 0xf0c29685250966 0x2e42b686cd05ea 0x65c310826d004e 0x9e00e861f0c46) (w 0xf0c31188170c5d 0x2ae311849b0a4a 0x2222013c62d004e 0x2204179862f055a))))))) (q (q (q (q (q (q (w 0xd64311826d10f2 0xedc1ae83b88adf 0x18a424d85450c5e 0x187431284070ade) (w 0x65c3118621071a 0x1bda2b7c01d0c3e 0xd64313826d1072 0xf1c29b862e8b6f)) (q (w 0x20cc21f46cd8c52 0x99400a83ef0802 0x133c27984bb0ab2 0x1894366825f04e6) (w 0x65c1c6838f0c3a 0xf1c1ac801d0c46 0x1cd43d985710aa6 0x18ac1e685b70c52))) (q (q (w 0x7430f80270ade 0xfda013c6210c5a 0x20341e1443f8d86 0xbcc01787628adf) (w 0xaa418e83870b6f 0x9b40cb838b0de6 0x13ba361c01d0c3e 0x1b361c287d90172)) (q (w 0xa7439b887505e5 0x189c366831504ba 0x16dc39b46cd84da 0x207c30d825d053a) (w 0x12ac29283c306b2 0x208417a82850d9a 0x1b0c1e6885f07fa 0xe2c311862704da)))) (q (q (q (w 0x7430f8027032e 0x2ae31680ab0b6f 0x2e438f84b309dd 0x102c1c3825d0a9e) (w 0x189c2b182a90fbe 0x102e00e861f0716 0x14dc12f87131111 0x207c205862b078e)) (q (w 0x18b41c5862f06ba 0x18a4013801d0c3e 0xedc1ac85b707a6 0x65c055832d0c46) (w 0x2ae0fe8490804f 0x11fc16882cb0e65 0x203c22587150c26 0x189c12a82590dee))) (q (q (w 0xc5c439440b84da 0xf0c29684b30fba 0x189c20584a305ea 0x18841c885b90716) (w 0x9c0df8623032e 0x1bda205c01d0c3e 0xa141dd44ef8c16 0x13bc12a84a30506)) (q (w 0x9b4313840b08c2 0x7430f8027037e 0x1b2c3e183c2837f 0xeee2bb87350e52) (w 0x18bc31181bf0dca 0x1c2c0c487ec837f 0x2742ea86190fde 0xd542ce808b011e))))) (q (q (q (q (w 0x9b40df835906be 0x1884311801d0c3e 0x1b8c046408f8c5e 0xf0c18184f30ab2) (w 0x70423641bf8dce 0x12440fe82470817 0x1cd424d86cb09ca 0xe341c7835d09ea)) (q (w 0x18a420081bf0802 0xe3c1c6862f011e 0x17bc30e86250c42 0x9c21c81970c46) (w 0x6fe2b68762811f 0x186407c86d50f09 0xd5c04586dd0baa 0x11341b4845504d2))) (q (q (w 0x16740df83d106da 0x18bc14e80b90da6 0xe043ac83850de6 0x189c24a831b06b2) (w 0x9c0cb838b0c46 0x1f9400e861f011e 0x1c6c10f401d8c46 0x23e04d80b0804f)) (q (w 0xdda0cbc2690d59 0x1dc08e41bf817e 0xe4411c85ba88c3 0x128e01c8182892b) (w 0x39c16183310379 0x42c2eb40e781d2 0x6f60ff864481d3 0xd5c1ac825f0ea1)))) (q (q (q (w 0x892161c3ad06a2 0xf3c210433182de 0x304062848e89df 0x153e14f86c68a6f) (w 0x156611081c70449 0x18f400480070be9 0x167606a82208ac7 0x16de19f83350899)) (q (w 0x16da2f7c16f0441 0x14c179460b879e 0x140e01085028c27 0x18661c3807b0701) (w 0xad230fc14507f1 0xb2c15842b5858e 0x232311c421083a 0x6b410f408d8f4e))) (q (q (w 0x189e02881848c4b 0x1b6078806d01e9 0x18a62fa871b10b1 0x872315c14502fd) (w 0x17d2361c22100f2 0x3ea366c0730fb6 0x181a36ac0bd0766 0xb5420f46dd8f46)) (q (w 0x1bcc3c7825d02b6 0x136c1e8833f0426 0x1a3c272845308a2 0x2e43b6877f048e) (w 0x9a41a8856d00f2 0xed418e807306ae 0x171411585e10206 0x1c5c06b864d019e)))))) (q (q (q (q (q (w 0x1dfa109c7970e7e 0x181a086c0b9021a 0xaac08685b3019e 0x1b4c3ca85ed03f6) (w 0x1db438b83b5053a 0x1e94303410d875e 0xdf4155810d0bb2 0xebc38b83b506fe)) (q (w 0x114c03c8606821b 0xf9c1e8810d0bd6 0xed41bf82ab0f1e 0x181a086c3af0e2e) (w 0xaac08685e70ada 0x4361d78717076a 0xdfe1ab87b910e1 0x1e6a36fc13b0301))) (q (q (w 0x1db438b825d062a 0x1b9603986068dc7 0xb9c1a686b7070a 0xed41bf86e30556) (w 0x1c5c3b6825d062a 0xb9e1da8305060e 0x181a1bfc6e50705 0x1c5c1c480730fb6)) (q (w 0x204c1738351076a 0x1b8e3b6871704ba 0xed437186c70f41 0x13c37283888dc7) (w 0x1b8c134835705d6 0xbae1738717076a 0xb9c1da804f05dd 0x1c5c18e82ea8dc7)))) (q (q (q (w 0xbac371860685d7 0x1b8e39e838485d7 0xb9c17880510f41 0x27c30342e7876a) (w 0xed413482e68dcf 0xaac372835685cf 0x1e32389c3b50e2e 0xfb435c855f0dea)) (q (w 0xdb43b486b98802 0xd441ac83e707a2 0x179a3a8c717062a 0x17b43cb875104da) (w 0x1cc03c8351021a 0xe14389825f0c0e 0xb9c12e873d062a 0xa743c785e10eda))) (q (q (w 0xed438b82eb0556 0xb9e1bf8716821b 0xbcc35b802f0705 0xb9a175c2ab05d2) (w 0xb4443f42e78d6e 0x1db4134860704ba 0xdfe3c783b50836 0x1bcc3e286b70699)) (q (w 0x181a27ec4fd0e27 0x10841bf82f30062 0xc7418d831507a6 0xed43b6878f09fa) (w 0x4342be437f8e2e 0xd342308354821b 0xffc09d848489fb 0x482242c3f707fa))))) (q (q (q (q (w 0xf34228875180ea 0x1e5434881fb090a 0x22c3898365067e 0xbac373879706b2) (w 0x4341d7826d1036 0xed43ec876d0e2e 0x11bc09d84d2890b 0xa1c34883fb03f6)) (q (w 0x114414e845504ba 0x1e5c1ac808b0f62 0x1e5403a856d0dce 0xbac24286070136) (w 0x4341d7826d1036 0xed43ec876d0e2e 0xa74173873289a7 0xf341fb828704ba))) (q (q (w 0x1c4c175848509a6 0x1db413687d91036 0xba2242c717076a 0xd34175835705ce) (w 0xb9e3b683b50e2e 0x1e94174c47b043d 0x15ac0ef81950c9a 0x1a3c303807300ea)) (q (w 0x22c1ac84850eca 0x1b9c3cb869103f6 0x1b4c3ca835705d6 0x1c5c1da82e7053a) (w 0x4341d7876d069a 0xb9c3a8845285cf 0xd341ab83d105d6 0x1c5c1da876d0e26)))) (q (q (q (w 0xa743cd42e7890a 0xed417382690eda 0x12141bf44d38e2e 0x1d43ac860686ff) (w 0x16dc2bf857906a2 0x134c12e837f07a2 0x9a424287170eda 0xe121bfc3b505ce)) (q (w 0x1e41a884d3867a 0x1db439e456b80ea 0x1c5c1da82e704d2 0xd6435c86908af3) (w 0xe14039821306a2 0x97c38b856b0af2 0xdfc3b4810d075e 0xb9c30384850eca))) (q (q (w 0x84c155879a8427 0xb9c13487170eda 0xd43724213876a 0x218c210838906a2) (w 0xed438b82130f1e 0x84e242837f07a6 0x97414e86c70b19 0x1db417382690426)) (q (w 0x4341d783b50e2e 0xc142c642138f42 0x84c18a825d076a 0x4341d7876d0e2e) (w 0x43436e82ee821b 0x1c5c109831d076a 0x9a436e82f2821b 0x84c18e83b5021a))))))))) (q (q (q (q (q (q (q (q (w 0xaac303410d8e2e 0x84c18e83b5021a 0x134c12e410d8e2e 0xe1c19b885a8427) (w 0x6ba173c27b0712 0xdfe229844d0396 0xd5215ac2b505e1 0x9ba1dac2f110a2)) (q (w 0x12161ab835104fa 0xc6c22944d3863a 0x11340e584528ad7 0x6bc22941cb8636) (w 0x20720d7c31b0396 0x1f2410941cb82da 0x15e60b881828427 0x61a2bfc14903dd))) (q (q (w 0x52a0c3c11f023a 0x52e1fb83fd02aa 0x106a2dbc1110b4d 0xfea303c42110ca) (w 0x9b41fe46b9850e 0xbcc17382ee8dbb 0x1b96135825c85cf 0x992373c26d0295)) (q (w 0x110a389c24910f6 0x6540ee47178aa6 0xf8442f86948ec7 0xed43ec476587be) (w 0x1bf21dac26d0f6a 0x1e0a3b4c335068a 0xfea3b6c24f07ae 0x9fc1aa43fb84da)))) (q (q (q (w 0xd64263427f850e 0xd441358212898f 0x9ac1aa421386ae 0x95438f85808eff) (w 0x1e0e03b84508b03 0x1a0a3c2c13b0f75 0xb2c210478d878e 0x1d5c00e478f883a)) (q (w 0x1e5618d844c8eaf 0x19242ee80bb0b81 0x1e7616883088f2f 0x132a3d0c2ff05c1) (w 0x14420afc15f091a 0x4723d1c69b000e 0x1e9e0c1817f005e 0x58c3ddc2210d86))) (q (q (w 0x179400384fa8f87 0xfe23eec5e50012 0x8dc42a47e5879e 0x5ee0bd842c8fdb) (w 0x165a401c15302f9 0x169a402c5cf06be 0xb7a2d3c68506be 0xc7c242480d8522)) (q (w 0xe243e482b2901f 0x205e1e3863e9027 0x47a311c16f0c45 0x34c1c3481f82da) (w 0x106a419c2af1043 0x2c241ac41d0072 0x8e42ce48518032 0x214e25d84888b3b))))) (q (q (q (q (w 0xa442bb850d05c1 0xdc06d48558762 0x21862a4844490b7 0xde2432c2910bbd) (w 0x9f4368486f8522 0x1ac42f04287850e 0xa2c1d885130a16 0x10a43ef87e90bbe)) (q (w 0x10144274871879e 0xac2427c12d02ce 0x177412f836b10e2 0x84c2ef487184da) (w 0x1d401c85e510e2 0x1752109c07d00f2 0x13ea0b3c7dd02ce 0x13ea109c0390426))) (q (q (w 0x84c22985d5863e 0x972109c3cf0072 0x84c3c7826b06da 0xdb2109c3cf0bca) (w 0x1fa42f28575079e 0x16c2be42138426 0x84e13582128aeb 0x1f72226c5d50899)) (q (w 0x5c40b5814b0a96 0x1b441e783fd02aa 0x118c226414b8426 0x5540b3814b079e) (w 0x84c36883cf07fa 0x1e2c01685748297 0x1014142828909f6 0x84c36883fd02aa)))) (q (q (q (w 0x59e1e7814b0842 0x6940b5c42b0fb9 0x84c36883fd02aa 0x59c1e7814b083a) (w 0x113c231816a82cf 0x5540a5841d02ce 0xf3c10986d107fa 0x59e01b80e28297)) (q (w 0x144a0b5c2a905dd 0x1012109c3c70de2 0xd7c2cc4285850a 0x10ae03d83508513) (w 0x5fa226c3d108a5 0x1d40d944638062 0x6122bac1ef03d6 0x52c2f5446388c6))) (q (q (w 0x1b460aa81848bab 0x87c110816d0ea1 0x1c6638c857c8de3 0x202a435c05110d5) (w 0x242a1480b8766 0x146e1d8851a8a87 0x1c3a415c3651055 0xebc2bb470f8766)) (q (w 0x1db608d876c90e3 0x57a3d6c24d0f59 0xe8c415415f822e 0x1e861d687a09057) (w 0x72a404c3ad1011 0xeb441741cb800a 0x1f4e1d887d2905f 0xe00184a10095)))))) (q (q (q (q (q (w 0xfba439c28100b5 0xaa41734875878e 0x21ee137835490f3 0x10161fc850f0809) (w 0x107420d803902e9 0x1a8c20086aa82eb 0x1c004852a90ff 0xa4420948818d3e)) (q (w 0x1fc19a80b49107 0x15842384085810a 0xce619c8350816b 0x7b22b0c07301b9) (w 0x2742cc4889813a 0x1c00481229117 0x6742a1488d87be 0x1c004811c911f))) (q (q (w 0x49609284e09123 0x1eea270c40108d9 0x3541c3489382de 0x20561578814912b) (w 0x8941108235111d 0xd5c13e87b6912f 0xbc3d447b786a2 0x118a3d4c21d044a)) (q (w 0x1cc11248998292 0x1c163c587049137 0x7b244ec28b0711 0x52c2f4489f813e) (w 0x6540ef414b8bd6 0x228e119821e9143 0xb920e9c1d30a99 0x1ec2452c5770a1a)))) (q (q (q (w 0x1b0a453c0350072 0x2408f46c382c6 0x2400385fe9153 0x67c0f548ab8cde) (w 0x22be05d85c2915b 0x19e2458c3c70cfd 0x22ba459c66b0522 0xd7c3e748af8192)) (q (w 0x22d6086868f0b5e 0x22de00380090015 0x22e605f80c90b65 0x13fa45dc0bd0b79) (w 0x22f634a80070012 0xe123d1c0090f45 0x22fe18d87c90f6e 0x230613d82830d59))) (q (q (w 0x7b2461c2290921 0x1e0a462c1ab0f06 0x26c08f47838ea2 0x23260d48450918f) (w 0x232e03e807506a1 0x3c23dec1330f79 0x136438e48cd8716 0x23461578420919f)) (q (w 0x15d23fec35d0ff9 0x4c0a048d38872 0xfe4368840491ab 0x1ea60b687a88da3) (w 0x118c2bf875103d5 0x524202815711af 0xf407548d98e4a 0x2376028816a91b7))))) (q (q (q (q (w 0x237e24484c10281 0x212a470c78b0af1 0x1343b848e38722 0x239629f840e8ee3) (w 0x1862473c0530305 0xaac23048e98552 0x23b6062848291d7 0x23be1d7810b0ad1)) (q (w 0x1b7a478c0450309 0x25424148f3808a 0x314024848291eb 0x1eb41bb48f78182) (w 0x143e1e7850e91f3 0x117a47dc391037d 0x1304244432b8656 0x23f6022818288bf))) (q (q (w 0x23d2476c0c111d9 0xd741de48f58126 0xc4627b8310877b 0xf24220832b0889) (w 0x122424884b90ab6 0xf2422c84408657 0xb9a2adc531097a 0x1e2e210878b006a)) (q (w 0xd8e129851506c5 0x1cb246bc14911ad 0xcbc22e472d82ae 0x11aa22ec46d08e2) (w 0x216247fc3ed04e6 0xe2c42048598356 0x24060fc82469083 0x20a2481c1f90b75)))) (q (q (q (w 0x61400e482982da 0x72482c0450276 0x49411749078306 0x1222117c1b9024b) (w 0x6f42cf490983ea 0x50c0c241bd83ee 0x167e00388a883ef 0x376004800701b9)) (q (w 0x1e8a0bbc1770439 0x7e42c147a38d36 0x105c41e48a98b2a 0x4740f544178072) (w 0x20f633d851e83d7 0x242e2cf80dd0449 0x24361ca839309e9 0x1242487c22d048d))) (q (q (w 0x91c27a8911845a 0x15d60a385749227 0x24561ee83d908d5 0x17b42eb81f90ad1) (w 0x1b5624b86d48ad3 0x212c3a982bb06f1 0x3c248bc38f0ae2 0x223c45149198082)) (q (w 0x150c485488f800e 0x242e06486308a87 0x246248dc04301d9 0x1b40b34919847a) (w 0x33c2ff406d85b2 0x4840f5416781a6 0x2de10180b683d7 0x2222253c4a7012d))))))) (q (q (q (q (q (q (w 0x1cba0d0c2010342 0x16248ec0d1019a 0x1b4078491f807a 0x24860ca84dc80db) (w 0x173a1dec2fb0779 0x137c31a49039206 0x158c0fc888089bf 0x248e08785c08ac7)) (q (w 0x215e12f88570fed 0xdea492c3910a35 0x16f214bc0c7052e 0x1112493c655124a) (w 0x138432c437386e6 0x4143ea49298ca6 0x42c0888598820b 0x16941af86768223))) (q (q (w 0x24b61af86589257 0x16822c7c58f116d 0xbfc49545a1925a 0x181a45bc3bf0782) (w 0xccc04646078552 0xcce164803a811b 0x24b62d081051009 0xda2497c43f06a9)) (q (w 0x27c091493184b2 0x9b43b2892e9267 0x21a61568868925f 0x206c41c88eb0e65) (w 0x217c21f86f7050a 0x10141f3826d0eca 0x1bde1f3892e850b 0xfda097c12f0ae9)))) (q (q (q (w 0x9b41aa43f787c2 0xd5c13e83688aeb 0xce4232476586a2 0xc0c04643398a0a) (w 0x1f3c36c855f0602 0x236200849b0dd2 0x11962de80bd0c95 0x1f32282c0cf0a55)) (q (w 0x1afc2e147cd8132 0x47c21048eb8faa 0x20361d8880c925f 0x4121d5c3ab11f5) (w 0xecc14b4105875e 0x6760ce81d2852f 0xa6a0e9c3ad0ff9 0x197441e429b87b6))) (q (q (w 0xebe1d784d68767 0x22920c5c1190315 0xeb41de44d78762 0xec61d8886e875b) (w 0xef62c583910af5 0x4823a2c1430e89 0x52420247fd834e 0x196405a864c907b)) (q (w 0xfbc00a8712816b 0x1bdc0aa828490df 0x8420aac85f0dba 0x64412e42858176) (w 0x1bde1ac88248323 0x229612f813b0ec1 0x97c222878507e5 0xfce1a88355061a))))) (q (q (q (q (w 0x227a3c2c0bf0761 0x21ac17848fb834e 0x24de0d5889e926b 0x1d0a49cc04d0af1) (w 0x1f40e2493b813a 0x8dc447493d83e2 0x200c422493f8442 0x36401780dd0286)) (q (w 0x1c1c1128233046e 0x223a06ec1a902da 0x19c2447c93f02d2 0x1cdc12e493f8556) (w 0x69c08f494184d2 0x19fa4a1c221043e 0x251632985e70ae6 0x224a3c8311231))) (q (q (w 0x20c448c80ef0476 0x246604180170032 0xedc21b84090771 0xd6c200837b06ee) (w 0x2742cd494986ba 0x1b842be494b80e6 0x79c0be8045009a 0x124448641e78116)) (q (w 0x17f432d85c10606 0x1ffc37487cf122a 0x22f24a6c49b0abe 0x97c09d81430ec2) (w 0x25341ac835503de 0x79c12381f303fa 0x1cd427287b30ee6 0x8cc11b816d0936)))) (q (q (q (w 0x88411282270472 0x127426741e782da 0x12c181838d093b 0x25363ff86e90f9e) (w 0x157436c81fd0f3d 0x1ecc20086b30d6a 0x126c2af89150e6a 0x253400689448f3f)) (q (w 0x194c2f3867f0e1e 0xc04181879f0cc2 0x157c37487cf122a 0x24562bb84970936) (w 0x22c04e892d0b31 0x168435f85a6925b 0x2536045809d0b32 0x70422ec84708b9))) (q (q (w 0x10e40f9846d048e 0x4ec1eb81c503de 0x100435a87610fe6 0x12441148210908f) (w 0x133c27a848300ca 0x1c3c064800d122e 0x194c2f3867f128a 0x211c30486610d26)) (q (w 0xd744a6835504be 0x24541ac835f06b6 0x157c272801b000a 0x12642bb84970936) (w 0x253639a87b30902 0xe2c3cf893f070d 0x1ba43e783010606 0xf1c106493f8ffe)))))) (q (q (q (q (q (w 0xc3418d85ad0b5e 0xe1c1c2828b055e 0x16642d083a10fde 0x125c045809d125a) (w 0x15c42a9853d0aee 0xd5412f88468b33 0x157c27280050b32 0xd6439a87b30936)) (q (w 0x2104358459986be 0x97c4a086711012 0x2742a38355062a 0xd642cc86950d7a) (w 0x1494286894d127e 0x1d922ccc49b0aee 0x127402545ad8146 0x79c2cc449d8606))) (q (q (w 0x16660b888d083cf 0x211a0f3c1e70039 0x1cd4272855f0f66 0xc0c3cf47658936) (w 0x1e7e37487cf0602 0x210604587ef1115 0x1c140c9878d0d01 0x4ec1e283d71292)) (q (w 0xc3412f87610fe6 0xd7c420835106aa 0x1ecc359879f06b2 0x15dc39a85450a3a) (w 0x19c2340c4010936 0x1ace17a82ff0fb6 0x172433f83911096 0x2e406880d90d02)))) (q (q (q (w 0xd5412f87648d03 0x1e7c1ac835f1082 0x243405588ee8e0b 0x212c06985c90eba) (w 0x1a4c3308609129a 0x1405c87050bce 0x1c1435986e906ba 0x2e4002801d0d02)) (q (w 0x23ec0f540ab83ce 0x250c113824703e6 0x24f20f3c49b09ca 0x20042a38355114a) (w 0x24ec2cd4681813e 0x1e7c1ac835f0d02 0x208a2cdc7350f66 0x129410a80970876))) (q (q (w 0xdec267801f0f5a 0x4065838d0db6 0x198448a867f128a 0x125c3e786530d26) (w 0xc0c18085770a3a 0x1b8a000c5e70dd2 0xa2c1348001063a 0x19c402882ef05e2)) (q (w 0x1ba43ff82f50b22 0x60ea80610d2a 0x1724113886d0b21 0x8041d58247117a) (w 0x19fc272851d03e6 0x126c2bb8143113e 0xc34038807d063a 0x2744008547127a))))) (q (q (q (q (w 0x194c00083590d7a 0x740f3859b09fe 0x69c11240018156 0x252c3a1407182de) (w 0x25e27f879f06be 0x151c44f81f30775 0x25c03c807300f6 0x16ca000c0010156)) (q (w 0x13ea04bc10f0216 0x8e441480ab8216 0x236c04b40cb812e 0x6cc0e381c90202) (w 0x72608585dc838f 0x15720f3c3a10709 0x4ec0f983f1098e 0x10040e381c503da))) (q (q (w 0x1f720e3c7350f66 0xd9c08585e5128e 0x50c1f8825f06aa 0x25c38c81010276) (w 0x118c252c111013a 0x1ecc04e81c70342 0x44406584010e6a 0x32e05587090e32)) (q (w 0x7ba0d0c2391285 0x44404c87cd094a 0x151c400893c838f 0x8042ae84a506b2) (w 0x1cd43d981c703e6 0x1c2408880990802 0x32c00280970342 0x25a065c001003a)))) (q (q (q (w 0x13742ec41a181a2 0x22240c4810b0482 0xfc20e3c11103e6 0xd641aa825f0dbe) (w 0x1ecc04e81c70aba 0x1c2408884010e6a 0x2e401780350342 0x1c2437a855c8343)) (q (w 0x1e4039807b0a8e 0x7406581a10156 0x6402c40cb8002 0x71e065862e8343) (w 0x1340be8143111d 0x5b4065869f0b2a 0x7cc47d41ef838e 0x13944a18227048e))) (q (q (w 0x32c0f7852b0936 0xc9c0db873083df 0x1f3c48b84dd0606 0x2fc47183ab048e) (w 0x126c272822b0722 0x22020dbc5770a3a 0x12840b284b7036a 0xb6c02581f70306)) (q (w 0x13400d869d0c2a 0x1c7c43941658b2a 0x1ffc1ac835504de 0x22c00681650cee) (w 0xf42f686c10e1e 0x6dc2e78595009a 0x1a7433386150d0a 0x19642bb8497038e)))))))) (q (q (q (q (q (q (q (w 0xb9a0b2c0cb03de 0x71c34f80530556 0xe1a0dac1650196 0xe2c2ca804d0946) (w 0x5940da86771012 0x32c0e3849b0a4a 0x6d603387ac82cb 0xdda0fbc3a10b9d)) (q (w 0x15dc28e87cf0dee 0x7c46187f4864f 0x1276181849d09ea 0xfcc1bd83c70a05) (w 0x20041a886ab061a 0xe3424e86e906b2 0x1ecc387800d064e 0x245c24b851d0aa6))) (q (q (w 0x15dc2b887350ae6 0x18434e86670c2a 0x81a1f9c0c9013e 0x1fc0a181cf015a) (w 0xc7c49b880103e2 0x1b8a056c09f0356 0x1a1418e835704d2 0x1a7c16d85ed07e6)) (q (w 0x12414641cf813e 0x17b417183a904e2 0x1a1441d825f04de 0xc7418c8359065a) (w 0x121417f87ff1012 0x149428681cf0cee 0x27c056849b0aee 0x19640b2852b00c2)))) (q (q (q (w 0x1a7430a81c703de 0xc9a056c0cb0d4a 0x17b40b2c7ef0116 0xd40178182839f) (w 0x143d381c683df 0x185a0e3c0ad006a 0x1fbc47784dd0116 0x19642e7822b0bda)) (q (w 0x1a141c881ce840f 0x2e406680d70b9e 0x2b406581c70a56 0xb6c1f985ec839f) (w 0x1cc3528685090a 0x2b40e3852b00f6 0x9c606581cf0cb2 0x73c13880cf040d))) (q (q (w 0x2e406581c70a56 0x42c2f640ad815a 0x2b606580ad038f 0xc8c12b833510f5) (w 0x46408d84448197 0x73e01c887c8233 0x1c40b781210449 0x32e065848480e3)) (q (w 0x114a103c07d0dd5 0x1792138c07900f6 0x14c25843278216 0x6ac18f8452866b) (w 0xfce15283808753 0x10fa24ec09f09a5 0x48c36e43f787ee 0x10fe136861b09fa))))) (q (q (q (q (w 0x4ba1f9c3f309d9 0xf340aa412f8e5a 0x129609d850e8943 0x241a258c6e50d59) (w 0x4342b444b7821a 0x17743e985e889a7 0x3241bb44ed8bbe 0x3240b24377821a)) (q (w 0x7260e4866a82cb 0x16a2281c10b0d19 0x42c2ef450f820e 0x140e28185e88ad3) (w 0x166e2ef81030b85 0x6422f2c5690cf1 0xddc27641918ede 0x185e086884a89db))) (q (q (w 0x185a30dc8270bd1 0x1a561c5868185fe 0x172a359c2ff0cd1 0x1d4c08687d3037e) (w 0x23aa2e5c10d0ae2 0xc342f483510116 0x1d4c45c85cb0762 0x4342bb84970ae2)) (q (w 0x19e42d387ce8b97 0x13ac2d246bd821a 0x1b6e3c285c489d7 0x1702372c84d0cf1) (w 0xeae33586690756 0x17822dbc5b70d79 0x1d4c34685c50a36 0x4342e58571012e)))) (q (q (q (w 0x17040e481b68b97 0x19ac336865b0bfa 0x40c2f041b7821a 0x6da04bc0970b8a) (w 0x1b9433441b78b96 0x4341c58097036e 0x22cc40585e0836f 0x1d422945cb8d1a)) (q (w 0x27435ec35106fe 0x1af2372c30d06a2 0xd440c8809d07a2 0x172c45b84ed061a) (w 0x15c42bb87530e52 0x186a375c10d0412 0x1baa30dc10d06ee 0x1bae1d183a50716))) (q (q (w 0x64418684490c35 0x4341d183a50716 0x13b437281108323 0x8242b887530b96) (w 0x7240c883d1021a 0x6460db838b0dd6 0x19a433c85691099 0x646086838b0322)) (q (w 0x6de08684490b95 0x2042047c083011d 0x20941bb444988ee 0x15c43f787530116) (w 0x4341c585e10192 0xb541b683a689db 0x19e22b4c811079e 0x95429444ed89da)))))) (q (q (q (q (q (w 0x59608681648a53 0x5942e5c2ff0bb9 0x19a20b2c10d1096 0x13b41c581650d2a) (w 0x43429c85c482cb 0x97c40386bc89db 0x16a41a8834d013a 0x17841bb8107061a)) (q (w 0x1cd428e87b30d76 0xe2c224868b0aee 0x4340b281910412 0x109c3fb41078cf2) (w 0xeb4417840106b6 0x173c2e385bf0b92 0x151428e81bf0756 0x43424d85770a4a))) (q (q (w 0x6fc08785c2837f 0xc3419b83a70572 0xe2c22485290a6a 0x41c0c88165080e) (w 0xdde1938830837f 0x23c00e89390155 0x40438c81110032 0x59408381bf06ee)) (q (w 0x19aa083c10d0322 0x15c43a9868d0db6 0x248a0b2c10d0716 0x64608687cf105e) (w 0x41c1c5816506b2 0x1b643f384dc82cb 0x1a2c05f822b061a 0x43434885c509da)))) (q (q (q (w 0xe2c0b285690322 0x20b2c10706b2 0x7e431b809d0afe 0x74274824703e6) (w 0x43c11583bf0a5a 0x59434286790b86 0xd641c5852906d2 0x5960868107067a)) (q (w 0x1a2a0c8c38b036d 0x7fc0c882870aba 0x1a4441886d30b52 0xe9408383590d12) (w 0x13aa0c8c10d02ca 0x6de0868359105e 0x6dc369882f0cdd 0x41c1c5819106b2))) (q (q (w 0x16da0c8c165074a 0x64433e86790da6 0x41c1c58165074a 0x5960868570820f) (w 0x1e9a013c829004d 0x64606880cd023e 0x1eb20dbc10d0039 0x42c2ec41bf86b6)) (q (w 0x47c10e43698c9a 0x20a4013871b019a 0x43417f82e2804f 0xdde3a98164843b) (w 0xeae12382270f75 0xb5616a82c90e8d 0xcf619b833d0a69 0xd0619b83411191))))) (q (q (q (q (w 0x6fa213c2d50039 0x42c1e083bf05ee 0xeb41d880690bb2 0x126c2bb85250a3a) (w 0x193c1c586590fa6 0x43432486550c9a 0x1a6083864b0872 0xd6c1ae84e91225)) (q (w 0x100440480b50a5a 0x19242fb838b0572 0x43c32c86470c9e 0x15a4329864d0b7a) (w 0xe9a05ac10d020e 0x14a42b480b5067a 0x196431881f900d2 0x129449440b5820e))) (q (q (w 0x4940dc81c103ba 0x13a426c86cb048e 0x42c404852d0a4e 0x2d407288310bb2) (w 0x17dc328838b03f2 0x18c4034864f0c92 0x2d6083864d0cb2 0x23e20dfc51b0bad)) (q (w 0x9dc1ad87530126 0x1f3c2b887ef122e 0x177405e810d1096 0x19b433486770b82) (w 0x183c2f043ad8cd6 0x1a0408685c50d1a 0x241407d44a5812e 0x18940cd80b90e3a)))) (q (q (q (w 0x5b4266811f00c2 0x89c11687bb0912 0x13a425984d9048e 0x7e440486210a5a) (w 0x170c34285df0cf2 0x25c21c867b0c02 0x25c1d684a5021a 0x2d408384390716)) (q (w 0x149428c81be8337 0x18e4320810f1012 0x66c31b86350b76 0x109c1d3419b8716) (w 0x66c2b480b5067a 0x720cdc10d0a52 0x71c348401d804e 0x3a60748638837f))) (q (q (w 0x2d408682390039 0xac43a3401d8336 0x8e41d2882908ee 0x44428785e0816b) (w 0x66e43285e88223 0x1c1a0e3c2370f85 0x1d0a158c85d006a 0x15344648933063e)) (q (w 0x6a423d84730e82 0x2b2034c01d00d2 0x1a400e864d0892 0x1d5a083c10d020e) (w 0x1a41a083a705aa 0x1d5a00ec01d020e 0x1a4083801d016a 0x3f447981e0803b))))))) (q (q (q (q (q (q (w 0x1a608684b309b2 0x2d60f8809f023d 0x3f207cc10d01f1 0x4341e140fd821a) (w 0xb5608683be820f 0x3fa07dc10d01f5 0x4341bc40ff821a 0xd060868374867b)) (q (w 0xdea1bac10d0781 0x4341704379821a 0xb8e08682e285c3 0xb9216fc10d05bd) (w 0x43437042e5821a 0xe9608687ce86f7 0x1c2a1d3c10d0fa9 0x43424d43ad821a))) (q (q (w 0xf0608686ec877f 0x1cd21e1c10d0901 0x4342bb4427821a 0x11ce08685128893) (w 0x852189c10d0625 0x4343f74215821a 0x11ee08686ae88ef 0x84a240c10d0dd1)) (q (w 0x4342b74213821a 0x129608684dc8937 0x245a266c10d1209 0x4343fa44dd821a) (w 0x13b608688b689d7 0x232287c10d1241 0x4342ae408d821a 0x146608688ea8a27)))) (q (q (q (w 0x2b228dc10d0fc5 0x43400040ad821a 0x149e08687fe8003 0x15ca1ddc10d0775) (w 0x50c231410d821a 0x14a636a84488287 0x22ea29ac185036d 0x6da29cc0f90d7e)) (q (w 0xf4076454d8302 0x15a646b81b68abb 0xdd22b7c24703e6 0x3ea2b8c2f7071e) (w 0x1d3c1ba45738176 0x16a608585ea8aef 0x16de05886b700bd 0x3fc307c4b30785))) (q (q (w 0x186e168841e81ff 0x190a2d4c5a90d1d 0x8043d1462183f2 0x1406280847e8403) (w 0xa0e141827d0f89 0x226a083c2ff020d 0xad417941a7834e 0x19461e386a8856b)) (q (w 0xea256c4ad06f1 0xaac3ed81cf00a6 0x19342b385c48077 0x146429c864a839f) (w 0x106c16388188a33 0x19f62a484268a73 0x6541d64695888a 0x1af638b81648d5f))))) (q (q (q (q (w 0xe2236ac7d10785 0x1efc23946d98552 0x1b8604180ec8db7 0x1b52372c53f08e5) (w 0x1bbc23946e9844e 0x19424543ef87de 0x91c0ee81e10372 0x122e1e184e909b2)) (q (w 0x1122375c16f0755 0xa4436d46ed8a1a 0x1bd614883788db7 0x13d237bc0fd0bad) (w 0xcc2382c2fd05f2 0x9f4443470b8ea2 0xe1238bc2ef05e2 0x159a38fc38110b6))) (q (q (w 0xbc11245678206 0x1f2a396c16d1006 0x21140a4846107a2 0x104a39ac16d02de) (w 0x7e432c46e58dca 0x192c2cd870c8e87 0x40e08185ce8b37 0x852386c331036d)) (q (w 0x8a42444747832a 0x3dc47a82110e9f 0xeb4476890881ef 0x12640c580f708ee) (w 0x5c421040f78786 0xaa43c54171855a 0x1d7616388428eaf 0x4323b2c0730fe1)))) (q (q (q (w 0xe8444a476f8122 0x1e2e08988508f0b 0x6da3c6c7a7036d 0x1684083479f82fe) (w 0x1e9e02287928f47 0x11fa3dfc0cd01d5 0x1a2a1f1c3e507c6 0xb1c30d476b8ed6)) (q (w 0x186e0688896858f 0x1a223e1c04506f5 0x15c38c4327864e 0x5bc20e47c58202) (w 0x1f3e29282d48f9b 0x167a387c60f0e1d 0x6da3bec1530efa 0x1cec0db47358e6a))) (q (q (w 0xdec47b84768fa3 0x1f5605c80ec8fa7 0xd5a3f1c05105e1 0x1f9e136831f013e) (w 0x1e0c462877d03e1 0x21743c081790352 0x5da3f7c8c900f6 0x113c23a87bd030a)) (q (w 0x2b433541778352 0x1ef60d481e50fa2 0x6a40d3878d0449 0x1ef40f68735034f) (w 0x1d942ff47358352 0x27c2ff47418e82 0x17fc39681b68bff 0x7340d381791156)))))) (q (q (q (q (q (w 0x1cd40c988450e82 0x1ed41e841a78352 0xe404e884502ee 0x15320b9c1730062) (w 0x6a40b98225005e 0x5de0f781b682e7 0xbcc1e8834b0f95 0x6741f288908bff)) (q (w 0x17fc0a383f5089e 0x5e4018803905e6 0x5cc0bb87810ff6 0x12fa018c2b10352) (w 0x1e040bc877d111a 0x51e0e681530352 0x5ce0d48475089d 0xfd444687a90299))) (q (q (w 0xdc01782f302e6 0x7b40a981cd028e 0x6a4158803103e2 0x48c23a87ee8063) (w 0x6da0a3c3df0062 0x22340a3814d8d86 0xf7c09187ef03a2 0x7c40f681530062)) (q (w 0x9c408e41478352 0x7c40a3817310ba 0x47a0a3c0310352 0x5ca0bcc7070eca) (w 0xc40a381791266 0x5b40db4031834e 0x10b409987ec828f 0xc54371416d82f6)))) (q (q (q (w 0xac40bc417384ae 0x5ee0f3809682f3 0x1e0a0cec2390fd5 0x1d641f941a7800a) (w 0x5ce12d817283a3 0x223212bc1170991 0x1382119c2370466 0x175a12dc68b0e7e)) (q (w 0x2e446643e583f2 0xfba1f9c3790682 0xfbe345868f0ed6 0x10b627683bf0a49) (w 0x38c06f802901e9 0x12fe11c802681bf 0x177433480c90c91 0x13b606486f48993))) (q (q (w 0x6da2ffc149036d 0x55c20246c38e72 0xc7c0d68452880b 0x38e01780e28e5b) (w 0x1a4239ac033056d 0xf942f6425b84b6 0x1d063a186308e73 0x1d0e2f384e10bd9)) (q (w 0x137c33884e10ced 0x19dc29386908eb3 0x146630785188ecb 0x1fa3bec6d3011d) (w 0x37c077407f8136 0x1e0e404864881bf 0x12da273c2af09cd 0x48c22947a9808a))))) (q (q (q (q (w 0xd441c2875100e6 0x1ed637c831b055e 0x844107802304ad 0x39e13b80e6841f) (w 0x1132108c0830f7d 0x9de0d5831f0fce 0x6da226c555036d 0x1bac0db45558f9a)) (q (w 0xdde1bb83b08dd7 0x16f21d8c29105c1 0x11923dec0bd1172 0x1d140db4465915e) (w 0x1efe11585c08e8b 0x6cc03c806f01d9 0x1f2e48586368367 0x10fa3e6c16f036d))) (q (q (w 0x1f4639982f10066 0x13aa3f3c86f07d9 0x165a05fc0bf0456 0x9cc27a459783fe) (w 0xaec160840c8fd7 0xb061e782708577 0x1fb618b836506a1 0x1fbe32a83c70ca5)) (q (w 0x9723f8c8170c81 0x184a3fac8630506 0x10fc13687fb855a 0x182c143825c8fff) (w 0x182e0648378850f 0x6da401c1ff0775 0x5c40db48078eb6 0x204602881b682e3)))) (q (q (q (w 0x62a40bc04d036d 0x4ec38e81e1012a 0x1dc423185bd0b66 0xf0c26c81b70af6) (w 0x16fc2e385bb1206 0x2b20c5c01b0b9e 0x6dc2e2818b1132 0x7863b981b68317)) (q (w 0x208e0f982071205 0xd5a1fcc40507f1 0x148a202c31f0e02 0x137439847018136) (w 0x87c2de87bd0452 0x208c2d986d5044e 0x1ec2df85b50b8e 0x148c465831d0b86))) (q (q (w 0xd7438085470316 0x173c0c5880506b6 0x16d604b85c506b2 0x16d42e783bb0b89) (w 0x15fc05685c48b6b 0x165c48185230132 0x62c2e785b503e6 0x88204cc0970b72)) (q (w 0xe141bf879508fa 0x1d3416f418b8636 0x24435f447d8a4a 0x46c441860c8a47) (w 0xddc3354597822e 0x8e438343778d1a 0x45c08d840e8b6b 0x16e63ab86068237)))))))))) (q (q (w 0x30c23b806706f1 0x1ba2303c4490a3a 0x3be05980ef03e6 0x200a374c35f0775) (w 0x151c1dd470186be 0x153c2c94757927a 0x18b434d87ff0da6 0x26c21580ee8a9f)) (q (w 0x1d7c28881130106 0xd641c588931272 0xbfc29386170b26 0x89c347854f0cea) (w 0x1a3a077c62d0b52 0x3bc2d785a90e02 0xef8d56 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1035928527730122784),(1,23576488605835282509545478),(3,1026919682631073931),(4,1026919682631073939),(5,9799073930),(14,133605495619790),(19,1094478076094832797),(21,770203506942501000),(24,133603213631566),(29,8080610766818475344011),(52,1072108970797892674968132771862),(53,111838108835827811588194388),(54,39216688545572550453213186462837874828),(56,8670811988390866796682),(63,7748434236364347834515),(66,527418073891008798754985894024),(70,299615947693400735936191938592),(71,7969714102104837218440),(75,1277985),(76,1277980),(85,80273610645537),(86,15436537953),(90,824256599820648586),(91,65288746528717261354746001),(95,50031738830877),(101,8929260079450311278738),(110,73450656099160081296490635),(111,544759510679549847462585991314),(112,3383607),(113,981886983751221391),(115,3166841946426044148030950735741811172514701338),(116,12214255649),(119,1090000317943005245),(123,16616688732438838041762871605100363782),(124,1288047087694594070),(125,1288047087694594062),(126,1288047087694561294),(127,17044175241230),(129,85769960300575),(130,10551974491763392094230),(131,1585320401054588960),(134,409860003831472150),(136,1245217),(140,203417369329699),(141,199018853261347),(142,11208376458),(143,11476811914),(144,12013682826),(145,15234908298),(146,3689623566208507068444),(147,11342594186),(148,11611029642),(149,12147900554),(151,8929264587446643253417),(156,4206317070399232958482),(159,161631833481222),(160,161635054706694),(161,100617059377291),(163,12550758539),(165,127001244287006),(166,103366643785875),(167,126456052383911),(168,126456052433063),(170,133056410960079),(175,2435231450148756340742),(176,163834346430474),(178,416),(179,986401578629161038),(181,1058466322915647630),(182,8929291613443661979830),(184,129207784562827),(185,14698586266),(186,8707921672960638042284),(187,1269899),(188,1094478076094898327),(189,120410617364513),(195,96217066487946),(197,73450582456298424442765458),(200,102816082534555),(201,1094477526070509718),(203,1094495120471482569),(204,13651113095329265180691),(205,1053962164874338334),(206,120409074057373),(208,62871558931738411075223692),(211,134156727279763),(215,8966135553747634798738),(216,1089971177462849682),(217,599229476797202399425694245004),(218,34458075586179676921987095),(219,174),(222,12215058489),(223,983073),(225,126034796609696959604080660),(226,8929061901822569136274),(227,12550791341),(228,13825064993),(229,8929066404873044705419),(231,11806753962473153822752),(232,1053963273782313099),(233,12987052816778052313120),(240,13893066891),(243,120410617389210),(245,101167351873674),(247,11745321099),(251,121510732693532),(256,73146838206245638688153714),(259,116010826260627),(262,7505387856700126030729720984199195),(263,94904587999884968685109298),(264,56826413324833400894414988),(265,517972787932479526),(266,32438948806682),(270,1504255607157866510),(279,3689623566208439959580),(281,124807254859944),(297,14499591248083033849922),(299,477436539572674570),(301,1693479915943264352),(306,1468216364308684806),(307,1468229558448218118),(312,133605830647955),(315,1094503366204514451),(319,15638012054),(321,1058466323519627465),(322,11584825526706189361181),(323,8966176092744169758924),(324,684613670324084766),(326,2028466290842674116885172300431366),(329,1099011915513651410),(331,12765628834200420605963),(332,12175328513094859710474),(333,4021867640762111950914),(344,1094478076094898315),(346,8634058125027579117706),(349,1630361895557537869),(352,1094503917570711699),(353,63474139989883294159470606),(355,129206643695786),(362,1585320401323098144),(367,1504246261309063238),(368,1504246261309063182),(369,1504246261309030414),(370,1504245711217672206),(371,8412701699742960402574),(372,121508585685146),(373,68916852369334729495330955),(389,14295900304),(392,1824007332746125330),(393,100957333674368742474727496),(400,1094495670428213395),(403,1876001),(405,7504788693721075031212815026634786),(408,1058448728716075162),(409,66800715464475091397607563),(410,13892706443),(412,134706416222358),(414,1558296054712582170),(416,1558296054712647754),(417,73752592536779443454320793),(425,118760544583763),(433,297135835857880420980431011864),(436,12482723873),(438,16309305557),(439,118760544854169),(441,111829881506892948152139803),(442,1585320401323032608),(443,8634004020802041372698),(444,1558295504352788506),(445,17594266599438),(447,8966135548799832473746),(461,1026942225773822109),(466,53332488683552),(467,10551803340134145040406),(468,133605830877331),(469,11806758476523107713056),(470,30790016974870),(471,29319845686869884500394006),(472,12322906976431257542670),(473,65889888668765151050661916),(474,1040456872140914830),(476,61146942240142593863819813062277922882),(477,544988887131815968),(478,981870490338205789),(479,413),(480,66528238829624),(481,432),(484,194620672491619),(485,194621209395299),(486,16242262243),(488,15705358563),(489,16242229475),(490,16443400371),(497,15369732284),(498,100063678767134),(503,8929278100439044980774),(505,856711332602670283501880361034),(507,127008761389254),(508,127008761127078),(509,127558852665510),(514,1094501715326189715),(517,13872496536163193389109),(523,130305953980587),(531,420),(533,118757658902675),(534,927825092632346656),(543,127008090218634),(548,428),(550,13892706334),(558,930967483754975387403040489506),(559,162184676409378),(560,116009685147786),(561,11745411211),(562,981886983817388059),(569,424),(571,17594266632214),(573,1504253408134668358),(574,1589814654229102662),(576,53332220182560),(577,14351864145614343323654),(578,126457931743382),(579,14499438098204019736582),(580,213311967100962),(581,282280554242631612774928891936),(582,14942159955973048975366),(583,15089733908562725388294),(584,224856839192610),(585,3449143),(586,57128644878783260614418486),(587,3514655),(588,3547451),(589,36574286156395326617550880),(590,1035948324644380819),(592,133056612327631),(593,111612175433867),(594,32989308665882),(595,14462490561363849658374),(596,3514653),(597,3383583),(598,1292583126337929242),(599,2547999),(600,73450766964291902237212876),(601,3547423),(602,216060746170402),(603,1392782),(604,3187043),(605,3187015),(606,222108060123170),(607,133603213566109),(608,3186983),(611,10067058759),(612,981897980947316763),(614,319503),(615,14315123807345938333762),(616,3219787),(617,100059584921630),(619,409871001766641678),(620,3547447),(621,3383611),(622,436899196801646618),(623,113261912113209),(624,1693419988130259000),(625,9799024707),(627,1094503916765421707),(628,3547457),(629,32989308600346),(630,104576031409769848825667615),(631,1094503917571096746),(632,1630361895557636173),(633,14942313105852063088706),(634,15052993570294320398402),(635,3318099),(637,9799024670),(638,118760544723082),(639,126453636218982),(640,8929287102147990094003),(641,15704342561),(642,986374640459923576),(645,3481935),(646,3514703),(647,517946946456313882),(648,133050705985650),(649,66527366414392),(652,8043618171432110120982),(653,66527433523256),(654,3514715),(655,247616118703174372530829410332),(657,86441553675610017862246425),(659,53332220174368),(660,409845160357371918),(661,9799024760),(663,128652659474538),(666,1360014),(667,123615100291544634567647238),(668,8707921672962785812686),(670,3416427),(671,3481963),(672,127558852616358),(673,68916815340722098231640220),(675,14094090329),(676,3449203),(677,133605830877365),(678,11409866894),(680,3383667),(681,3416435),(682,129758144512187),(684,102816485294234),(685,8195009592078595304595242908794914),(686,66496823744058005491163275),(688,981870491076845706),(689,819754099772031033),(691,1441184320109928477),(692,15503655095),(693,133605831172274),(694,127007485812883),(695,1441278886632980512),(696,12986944727088460570656),(697,10551803340134145040398),(698,127008090218646),(699,1508759207657734176),(700,129204361478283),(703,1040432681274695830),(704,1053962173465305238),(711,98967590600848),(715,1630431714076123171),(716,1058470171944280203),(717,11806898094157930905656),(718,120409073991837),(719,1026919682631098536),(720,837753100084912186),(723,981868288160776281),(724,16241279009),(726,116562326634521),(730,1094477526070542493),(731,4624936607492623158634518515122312),(732,71032804635591001771557038),(741,113256207884318),(745,1094477525197996179),(746,129208119345182),(754,14630469665),(759,1058449279075868826),(760,14295441555),(762,100065357152310),(764,102264380407866),(765,8634058125577939419334),(767,15503646887),(769,119856566452314),(771,409868250168680467),(773,12765556771658043711519),(775,287),(777,932356186829086859),(779,53332488618016),(780,120960977551507),(781,68915671624569631903293579),(783,1044962122311000233),(784,1089971173502894137),(785,71032730812578761746538634),(786,1094478076094660755),(787,113811198886033),(788,73450582456301174027010102),(789,127005338452137),(808,1053908291220725859),(830,371),(832,53332488609824),(842,63228495937586),(854,133605361385670),(855,517946396499173398),(856,1504255607157899334),(857,981897974974726225),(858,196819561537571),(859,125359158403281),(860,1040450824424702118),(861,15435898976),(862,63779392602162),(863,10551947470165694996502),(864,10552519497143265533974),(865,15503646890),(866,1058459725644046478),(867,932357836364963985),(868,102816283074587),(869,3449209),(870,7674777879852000403510),(871,837722313356206107),(872,1040455770481934478),(873,125358889861273),(874,4026990624),(875,1585386372356243487),(876,1058466323049865370),(877,486447589735653418),(878,127008761307302),(879,96218677100583),(880,66496823744058005826723980),(881,1026941125658214554),(882,58830449360938),(883,1040455772629549230),(884,544988884984135705),(885,1441281085924638752),(886,335),(887,3481959),(888,846779546028163223),(889,1058466873409683663),(890,12765628834200420999194),(891,10552357294983006568462),(892,133605428519114),(893,1026940026280878283),(894,8412692695292820635790),(895,1026937277300465809),(897,128649974784033),(898,15052993570294656000066),(899,1094478076094898346),(900,126450683093025),(901,8670811983991410974858),(902,129205167079578),(903,409860003831472142),(904,3579064710502537543712),(905,30226244894692669781499910),(906,1040440377856114857),(907,8412710712440176369806),(908,1179681),(909,133603213598858),(910,1396182408629731366),(911,8117553796211801292946),(912,30226724537062932370325538),(913,2629947),(914,1044962122311065775),(915,102816283861146),(916,3514721),(917,86322065391674),(918,133605830910099),(919,9799024736),(920,30226244885683271100694562),(921,127007553347786),(922,1053962173398212751),(923,120410416455834),(924,12214280222),(925,1040432131183337622),(926,125359158419656),(927,12214599737),(928,102266795671609),(929,1693479911513587742),(930,129205167120553),(931,517946396431958042),(932,1094504467595583658),(933,127005875363982),(934,3383631),(935,1747451635095265314),(936,12013723786),(937,3416411),(938,114363102470286),(939,4908803693092799646065724668444704),(940,13872987484605790453838),(941,1040432130981970062),(942,7564079388915934544008),(944,1612355193964904486),(945,11437499272096421175334),(946,113257751445536),(947,1053905541636317214),(948,1026940026213752974),(949,1053968764360220768),(950,445884951620042758),(951,3357573164031870754841),(952,102816082436235),(953,113812004266123),(954,120960976576539),(955,1657391190574424144),(956,3039543),(957,113812742193233),(958,68916298710278198766231688),(959,127008090169494),(960,1094477526070542490),(961,106393073022368598888759328),(962,120410080764061),(963,129207784136843),(964,1058466322848465038),(965,65289410557456870878118033),(966,11409776786),(967,129207784546474),(968,96218408665131),(969,129205167054990),(970,134156727894235),(971,927843788289327131),(972,13651108582383788974135),(973,1026941125658230984),(974,130306155331784),(975,1392806),(976,1504255607157899278),(977,106392334999483262303682592),(978,990912328639144083),(979,129205167054863),(980,1392655),(981,11585073225236054728730),(982,34458075586179676921987090),(983,118761148981398),(984,133605361270938),(985,3449191),(986,1094503916833038552),(987,1026942225169875094),(988,1026942225169916054),(989,103366643802282),(991,927827290380279867),(992,133605361385622),(993,78617229123606),(994,78074721927201),(995,14094508182),(996,120410617782426),(997,8043618185727237677083),(998,15772115115),(999,1855536378965327904),(1000,1040450275138724038),(1001,963141229284199191599240175638),(1002,8117288054694178029595),(1003,68916557171886655438127242),(1004,127007687565462),(1005,114363102093451),(1006,98967590600734),(1007,129207784661197),(1008,129207784562893),(1009,936862535235526801),(1010,1094503917638443174),(1011,7261360160768999016160686343028808),(1012,1094504467595583690),(1013,123314123350373469155549250),(1014,133604958216342),(1015,8634112156672665083962),(1016,8634112154473641828406),(1017,1612355193965133894),(1018,8670996655769617293516),(1019,1657384043480358991),(1020,61057026490673648194666635),(1021,1058459725174530187),(1022,102816619585674),(1024,133605159788691),(1027,127005875323022),(1028,1585320401323024416),(1029,12765561280205473407007),(1030,12322906976431257542726),(1031,1094501167113879699),(1032,13892722831),(1033,8634062630277010899082),(1034,1058466323049701515),(1035,9731956875),(1036,8707921672962785788108),(1037,127008090243279),(1038,8929066404872709161106),(1039,102816082649234),(1040,990912328102027403),(1045,133604958249113),(1046,13355924648406880313355),(1048,125359158263965),(1049,1058466873409249419),(1050,129758144512139),(1051,1666456664415027250),(1052,1089998118048170185),(1053,1089990971088339142),(1054,1040455771018879144),(1055,14496194583),(1060,4317051578587109818402),(1063,71032915316044996990574763),(1065,179776862453794),(1066,481935193277063182),(1067,111229698818180833809653831),(1068,1094498968963309715),(1069,914332989407846546),(1071,127558852821199),(1072,1896078671618916402),(1075,64383048328715367900954771),(1076,1058459725174284427),(1077,113809252556943),(1080,28723388447),(1082,13208386729564038815782),(1083,8412701696994047139994),(1084,8670996655768945770638),(1087,133056342933609),(1088,98967590600824),(1089,13355924648408021327914),(1090,1062970472500002995),(1093,100615447625752),(1095,8412557571358463312011),(1096,1026919682631073959),(1100,127005875363979),(1102,120410617364555),(1104,11437499272096421175318),(1105,102816485359770),(1107,133605361016971),(1108,12214992953),(1110,828762948898177171),(1112,8486484121854260568154),(1113,981897975645864011),(1114,8928908745346887942176),(1118,1035926881885814886),(1119,1094500068474699926),(1120,133605361328329),(1121,1842027227270045730),(1123,94018513068170),(1125,14496981139),(1127,1950125162796302374),(1129,6863017558368784269427),(1130,161635054706711),(1131,127005942538415),(1132,127008761110703),(1134,8670956117324985655441),(1135,3763586179589405425670),(1136,129207784300683),(1138,1914089222441812010),(1139,113811198918795),(1140,1058466873409659027),(1142,117570471193471488694116358),(1143,53330340937759),(1144,11745411087),(1146,117570471175457090184601610),(1150,11745443855),(1151,931039112868096016611281748041),(1152,1441218405239021600),(1153,100066027577372),(1158,123314123386407213708361757),(1159,1441182670641168413),(1160,1842027227269840925),(1164,564549020739889268130908872841),(1165,66498483964537087903039633),(1166,102814874558560),(1167,62870046285209169762017416),(1170,104576031436796394391986205),(1171,7018293135022669957784852675117087),(1172,13872987473606244515896),(1173,927825092632322126),(1175,1058470170803191946),(1176,119310770569368),(1177,124806851911818),(1178,936862535235289233),(1182,8929174493463661822102),(1184,8412701702492075384986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a64308823f08b9 0x18b43b885928a9f 0x18b447e837a8d37 0x10cc20847018116) (w 0xe241c5828b0c2e 0x173405e86830f4a 0x11dc29f86f10472 0x1444039807708e6)) (q (w 0x56c353808b0c5a 0x16a42f5869b0e02 0x1d4403983308b9b 0x18b434d85cd0a22) (w 0x3f42f545cd8d1e 0x1d3c36a469b8116 0x3ea380c6990c22 0x1d7e1e184b30f4e))) (q (q (w 0x1b2c355887f0a9d 0x1e9627584270452 0x112424b87a901f5 0x80610182008f4f) (w 0x16a4240835f0d55 0x124303848e8407 0x142c14883b1008e 0x142c40687eb08e6)) (q (w 0xe415a47a988e6 0x9e41b147bd85e6 0x9b435183f10ec2 0x19d421387b30406) (w 0x185c196838f0f52 0x199434c85a90902 0x4ec3de825f0c22 0x1ea433a836b030a)))) (q (q (q (w 0xcb41c785eb0d4e 0x1a642d484810c2e 0x60c31686110cca 0x1a9c3d4867500a2) (w 0x18b434c86650c22 0x185c2f5838f065a 0x1e92101c5a90902 0x195c06484eb01de)) (q (w 0x60c3c9815b04f3 0x9e21f8c62d00a2 0x9e6316815b02de 0x11407d83710f41) (w 0xfc433a82790306 0x142c31685eb0406 0x185c224849708e6 0x1fda101c5930b52))) (q (q (w 0x109423d84f107d2 0xfa63e985ea84f3 0x97c16e869b06a9 0xfc62d4840907da) (w 0x22c2e683e90cad 0xfc4358825f06aa 0x21fc13c87f7099e 0x1a6433286110d46)) (q (w 0xefc2a284270f66 0x125c239853f0a16 0x185c19683590892 0x16a424086ab06ba) (w 0x1334380848a84f3 0x184418987a10976 0xd74239850b0d32 0xfa60fc85a90902))))) (q (q (q (q (w 0x18641c381ef0a21 0x236432183e90516 0xe2c316827907ce 0x1a0c35383cd0c2e) (w 0x7be2d486ab0406 0x147c25e81fd121d 0x21fc21b842509e6 0xd740f7867502aa)) (q (w 0x1a6433286110d56 0xcb41df854509ca 0x80c2d484810c2e 0x1aaa0f7c6a7079a) (w 0x15bc310420386ba 0xee435180ef0daa 0x16a434c86650d56 0x101c1df854509ca))) (q (q (w 0x120430b832d0406 0x22d2077c1ef0b52 0x3bc1db85a9013a 0x80e46b80ac83df) (w 0x71c10086e90b5d 0x16a4316820303e6 0x5243ab41c78d56 0x7bc1dd4201815a)) (q (w 0x7be2d4862d0402 0x71c0f781f30405 0x153a0e3c6ab0c5a 0x91c21a840b086a) (w 0x16a40e3864303f2 0xefc27284270d96 0x2b2077c6ab01de 0x1bb440641c78292)))) (q (q (q (w 0x3be077868e83df 0x11dc36a820b0759 0xe1c145820c8403 0x80e0f383a1061a) (w 0x11b2106c4390941 0xe3c2674279848a 0x15ac07743e9871a 0x1d1c3ba86bc87e3)) (q (w 0xef416a4409832a 0x102e22980ee877b 0x60c229c0510b29 0x12863b885948307) (w 0x144635488550d09 0x128611284a10e35 0x1f43a881830909 0x50c447454f8a56))) (q (q (w 0x12842a781cb0d3e 0x8dc4404143844a 0x1d7a250c5590442 0x40e2f681030172) (w 0x50c315816f0941 0x334081416f82de 0xbe0b7802f0a56 0x35c081c31d1025)) (q (w 0x14aa0b7c02f000a 0x5be0b78595009a 0x1a42250c5d301dd 0x19dc022851105fe) (w 0x3ba017c02f02de 0x114c017416f901e 0x114e2a382d4805f 0x83a288c7f30ca5)))))) (q (q (q (q (q (w 0x1fe20fac19503ea 0x1d24077420f809a 0xa2614485ec8a9f 0x3ba18dc31b01dd) (w 0x113c07741a5834a 0x114622880ee889f 0x3ba1e7c3cf01dd 0x10e41e6456b8e36)) (q (w 0x112e22580ee879b 0x6c2223c44701dd 0x10e419141b18872 0xc5e18b80ee8647) (w 0x3ba18fc31f01dd 0x6b407741a98352 0x6ae0d580ee835b 0xf4a2c9c7b101dd))) (q (q (w 0x64c07743d38872 0x16a621c883a8327 0x3ba1b6c36d01dd 0x1fa407745af9056) (w 0x174e21c88388b9b 0x3ba2f5c6ad01dd 0x65c07746119002 0xc8619080ee832f)) (q (w 0x7120d7c1af01dd 0x10e40e541c58872 0x188631480ee8397 0x3ba312c62501dd) (w 0x1c1c07746298f2a 0xdfe1bf80ee8c5b 0x3ba321c8a701dd 0x230407746578f82)))) (q (q (q (w 0x19d645f80ee8ccb 0x3ba0d3c1a701dd 0x13bc077454b8a96 0x55621c815489df) (w 0x3ba19cc4390671 0xea407742938526 0x1a0e42c80ee8753 0x32a347c4391279)) (q (w 0x37407740cb8872 0x4be21c812e81bb 0x3ba138c27101dd 0x9c077401d803a) (w 0x1a6637c80ee804f 0x3ba158c2b101dd 0x1e0407744b18962 0x140621c85008d37))) (q (q (w 0x5b2351c7e501dd 0xc4077416d8872 0x5e60bc80ee8063 0xfba353c4391039) (w 0x12fc07743ef8872 0x1aae3da80ee897f 0x6ca273c4e701dd 0x9dc07741b38872)) (q (w 0x10e639680ee84ef 0x3ba2dac5b501dd 0x101407742c18582 0xa1e14380ee880b) (w 0x3ba356c7ed01dd 0x11d422740ef8316 0xf1c441418b8466 0x189440f82208d7b))))) (q (q (q (q (w 0x1ba618d88128c4b 0x19cc23983c711c9 0x22c420746ed8ce2 0x103e239853f0db6) (w 0x192237cc40110e9 0x24c2380c64d0a4e 0x734102470784aa 0x8160c48450839b)) (q (w 0x7720e7c73f039d 0x175a0eec1df11aa 0x1c6e31886370e1e 0x19d235cc27d0d71) (w 0x6bc1f8827100ea 0xbfc23e837480eb 0x36431041af81d2 0x3ba23ec63d00ea))) (q (q (w 0xfc40d685f50c86 0x3be23e863d00ea 0xa7431a87110c71 0x9f41ac833f04ba) (w 0xd5c32b845104be 0xdc2fa807300f2 0x3a434c83850516 0x8120d6c31b0c7a)) (q (w 0x1cf40d6420588aa 0x3a4216427d8c7a 0x9f41b386390716 0x22c37b427d835a) (w 0x14b4259837d0cea 0x3a431e863905aa 0x1140d6838b06b2 0x2e407d85d6853b)))) (q (q (q (w 0x1c5c022829d0b26 0xb5429684b30d6e 0xd64074863d0c72 0x9f613e81ad0716) (w 0x1b3417a83af0bad 0xf4431c86d90172 0x3bc18d80e91036 0x195c04581ad0716)) (q (w 0x202431c429d84fa 0x16ec1d384ab0a4a 0x205427386310bae 0xe2c07480730bea) (w 0x18d432b808b035a 0xdf618d827d053a 0x97c0d6838b035d 0xa2c14e85eb0c6a))) (q (q (w 0x18e413e837d0b26 0xf44135873c835f 0x18f413e85eb01de 0x18e2077c1af035a) (w 0x6b607486350a4e 0x14d20d7c7210c2d 0x217c0288001029e 0xf84404866f0b1e)) (q (w 0x1f7443887290d3e 0xf7c09a81370262 0x213ec3270d12 0x89c36a85630e4a) (w 0xf8413e838b07c6 0x4d409b8131064e 0x6dc34f83df0d12 0x4d6055872e8263))))))) (q (q (q (q (q (q (w 0x4de02786ff05d9 0x14c230811f02fd 0x9f617981b700ee 0xa7635f80c90959) (w 0x6dc03b84a3030d 0x5fc02a42ed84fa 0xbb40198461023e 0x6da02ac27d00ee)) (q (w 0x21ac03b8187830e 0x1532176c05500ee 0xbb402a804f03ca 0x79613e82ed0072) (w 0x1a44345840107dd 0x1534403813b015a 0x13c17886ff062e 0x9f401c82ad00aa))) (q (q (w 0x1dc0f281eb0262 0xb401b80ec8073 0x4de098813680ab 0xe20f2c1130ab9) (w 0x1bfc49a40398696 0x4c418b834b00ee 0x1dc029800a85db 0x2a193c2ed036e)) (q (w 0x1dc19382f3055a 0xbc2156c2ed0696 0xbb62d4830b0f86 0x13ec193c7fb036d) (w 0x1dc045871905da 0xab61a3834b055a 0x1514022877b086d 0xefc1bd84230802)))) (q (q (q (w 0x22f4091841d0a56 0x49c094812b087e 0x1dc04588c709f6 0xe405083470696) (w 0x21a403b813500ee 0x1082094c34b055a 0xaa4193811f0246 0x4a61a580770252)) (q (w 0x13ec39780ab01f9 0x2ae03b808b008a 0x104a095c34b04f9 0x47c0c0427d8f22) (w 0x112424b80ab036e 0x4ac155846100ee 0x4ae03b84fa8157 0x157c2f683e50e85))) (q (q (w 0x1ce40ef42ad877e 0xe415642ed8312 0x22c176844e855b 0xf4415684550bae) (w 0x4a401c83c309b2 0x6540f085d8855b 0x4ac1568767088a 0x179c2138549061a)) (q (w 0x4ae09480390bae 0x4c418b86ff0af9 0x4ac1a583470fa2 0x4ae094812b041a) (w 0xab631b829d0c61 0xa7434281f90401 0x1d0403483c2853b 0x542034c2ad053a))))) (q (q (q (q (w 0x14620a8c7730dce 0xdc0f28151012e 0x17ec185804f05e6 0xe404584fd0142) (w 0x4a41e680770256 0x16a419b833b04b2 0x54605583470696 0x1560808055012d)) (q (w 0x14c0c0c7bd0301 0x544055834b036e 0x65443040538252 0x13fc2fc83c7084e) (w 0xc3402985f50a5e 0xf340a886dd00ee 0x1a9a029c0390252 0x22c08f84770172))) (q (q (w 0x14c01c812b00ee 0x14c0f08077026a 0x1ef4145806880a7 0xdec02281b70c26) (w 0x2ac04581e1061a 0xe41a5812b0252 0xb40d0825c80d3 0x1bfc02781370542)) (q (w 0x40438c802d8262 0xe403b80a100d2 0xe602983170696 0x2e01c80770015) (w 0x2c0db80510569 0xd2c09480ab0072 0xd241b286fc8017 0xc8c00e40398262)))) (q (q (q (w 0xfc19980f0809f 0x14e098825c807f 0x1b4a034c1310df5 0x4c43dc40778262) (w 0x2ae098873c8143 0x22094c1310fad 0x4c400340098262 0x4ae09886b6800f)) (q (w 0x20c209bc1310735 0x4c417541518262 0x79609883b48343 0x1e6a12ec13105cd) (w 0x4c4371429d8262 0xab609887688543 0x19d2173c1310f6d 0x4c42a142eb8262))) (q (q (w 0xc2e098859e85db 0x2502193c13110ed 0x4c425843338262 0xd2609885b6868f) (w 0x186a1a5c1310dfd 0x4c4448437d8262 0xe9e09888788737 0x16e2143c131050d)) (q (w 0x4c43fa43b58262 0x37609880dc87bf 0x1df21f0c1311231 0x4c403a43e38262) (w 0x206c005857480eb 0x56c47e82e48263 0x92422486e50a1a 0x1e62209c24f0496)))))) (q (q (q (q (q (w 0x182a216c24d049e 0xeba21fc24d0496 0x176a1d7c0a10116 0x19f4216443f887e) (w 0xa741418196885b 0x10fa141c31b0552 0x161a227c4490a3a 0x1fcc333446180a2)) (q (w 0x93c12484270f66 0x128e216864688fb 0x15da23ec47d0cc1 0x16fc35882ff021e) (w 0x9241c583a10cbe 0x11540d3410f8496 0xd640d0846f09c6 0x196c098826d0fb2))) (q (q (w 0x92c124865f0d62 0x199c18d847d03f2 0x1124213850d0d96 0x69e47384e28343) (w 0x138c1bc80d90cb9 0x93412583310172 0x1b940ad81a681b3 0x93c12580d90cc6)) (q (w 0x36630e84490a3a 0x93c06c81890d29 0x148a06cc4a3049a 0x197c32385db0212) (w 0x1e2438585a30cba 0x125c30e81e50072 0x9b409880050892 0x1874230847d0ada)))) (q (q (q (w 0xe41e683f68073 0x11f406c813104da 0x187420986628073 0x191c3c980390cb6) (w 0x196c172842d008a 0x187412582490072 0x191a01cc4490a1a 0xe442df84bf087e)) (q (w 0x68432e83410cbe 0x92c224851d0072 0x184201cc61d049a 0x74427185db0dae) (w 0x1d3429282ff021e 0x924125865f0d62 0x36618d80390c66 0x138c32182af09dd))) (q (q (w 0x198406c83cf0d06 0x14243d986670fe6 0x93c12582490d62 0x36632f80390c66) (w 0x4261c582f5075d 0x184425583590f9d 0x1f6c02284e301f6 0x176c085810902d6)) (q (w 0x1bcc36c838b0172 0xc6c32f80390c66 0x1872087c0d90cb6 0x176c04b81090076) (w 0x164c05c802901a6 0x9dc27182ab03a2 0xc6c06c865b021e 0xa632f80390c66))))) (q (q (q (q (w 0x138c11c80dd0c39 0xe4319809f02f2 0xac420281228077 0x6a40f681530466) (w 0x8dc15840d98326 0x10e42a584e30736 0x6a40f6815301b2 0xe4319803b0326)) (q (w 0x1434358865e8077 0xec33087f30a76 0x199c127824b0492 0xee01c86330062) (w 0x197401d844f0c8d 0x93c34a40298052 0xa1201dc029049a 0x4a41c240d98456))) (q (q (w 0x4ac39941098546 0x22c3e1410f8262 0x6240ad873b0eb6 0x93c125803b0dca) (w 0xe431985db0216 0xee30e847d0cbe 0x24cc23881f30afd 0xfec1ac87fb07fe)) (q (w 0x52436e826d0262 0x92c12486b08253 0x4a433341538cbe 0x142c2af81530cb6) (w 0x62422285570aa2 0x1874014824d049e 0x198c01c863308fa 0x23c407e40298076)))) (q (q (q (w 0x118c271403b8966 0x524014873b013e 0x11f430e80390c66 0xe60a488f08053) (w 0x47207ec12f1079 0x4a62cc807101ae 0x31e02380c701f5 0x4be19f83a308fd)) (q (w 0xfb4222825f06a5 0x5e617b837482a7 0x36a0c9c31500a5 0x61a06dc3870c32) (w 0xdb40294187808a 0x69e18f811e8343 0x6ba0f6c31910cd 0xe440d7c0290486))) (q (q (w 0x1f7c1434249824a 0x1dfa125c3cf0cae 0xd42126c053050e 0x51418541a7834e) (w 0x19320bac84f02ea 0x1aca05fc679017e 0x93e1d284810722 0x114a136c255109d)) (q (w 0x159435987290722 0x2fc3b2846b0936 0x40423a80f30132 0xc2c0ac8157015e) (w 0x5d435183ff04da 0xa4c0d2806f08aa 0xc7c21c83a90816 0x47c383835904e2)))))))) (q (q (q (q (q (q (q (w 0xb3415382c9034e 0x10a40ad85cd053e 0x92c12682550f1e 0x792057c3cf06da) (w 0x100c47f40bf8116 0x31c47a83e882af 0x12041d2849705f6 0x7ba0acc0290892)) (q (w 0xa41db83e904e6 0x69645688d282eb 0x69e0ef84af01f1 0x5aa125c27f0a81) (w 0xf441ef86f3059e 0x1cc1f8865702de 0x5fa126c07b00f2 0x26c173417f8832))) (q (q (w 0x9de04d835084db 0x123203fc31f00fd 0xa4247427f8052 0xa1e01483b8850b) (w 0x13ca149c0290a3d 0xa4267429f8052 0xb9601484f48563 0x120a129c02904a5)) (q (w 0xa424342e78052 0xc56014853685f7 0x23d20afc02902bd 0xa447643198052) (w 0xa6e014829a8663 0x23219fc0291219 0xa407b408d8052 0xd06014836281ef)))) (q (q (q (w 0xa1a9c0290e09 0xa439040038052 0x39e01480e686c7 0x1cc21bac02907d1) (w 0x8141d640298052 0x1b2436a42058782 0xe8e04f84048737 0x97619a82ab04b9)) (q (w 0x972155c0bb09d5 0x22a4123417782ee 0x5dc474892e84bb 0xcd630c81770246) (w 0x1d21d4c31b0709 0x1ec07643af8872 0xf7e01a84b68773 0xfa628984c70ec1))) (q (q (w 0x6da1fdc15f1105 0xa5441644038f26 0x2040c781c2852b 0x12d411481fd08b6) (w 0x4fc26182fb04a6 0x12940eb84768103 0x63e1548334827f 0x69a0e1c50f01d1)) (q (w 0x75e0ca81fb0122 0x7ee3d587231201 0x185c47784a901cd 0x3ea073c871074a) (w 0x125c26681d90736 0x1143c841d98892 0xaf430b439b8e8e 0x112428682f705c2))))) (q (q (q (q (w 0xf641ed87f6857b 0x9cc173837485ef 0xdc416f82e10022 0x129a061c0c70186) (w 0xd6c15842e185f6 0x125c063831902b2 0x205c09343718892 0x5c03b804300ae)) (q (w 0x26c055871e824f 0xc6c2f5865704d6 0x1016152832686eb 0x144a209c7090d15) (w 0x33c1c14419848a 0x208409a4383863a 0x83a1c1c0970706 0x4d408081b70056))) (q (q (w 0x1c640888019012e 0x4d40698383026e 0x1dc3c5442d812e 0x10b404d8083026e) (w 0x25c0888383073e 0x33c0bd43838e32 0x15a067c097063a 0xa9404480530032)) (q (w 0xe8401e80550066 0x44408080cf026a 0x1561c18719012e 0x4c2067c34b05dd) (w 0x1f1c029417b86b2 0x2c400b81cc854b 0x90435740b18166 0x1b8419140b38a1e)))) (q (q (q (w 0x73612c82cf05a6 0x90619182590611 0x23e047807b07c1 0x1a120c241015d) (w 0xfcc11dc23d0476 0x203414885070ea6 0x4d401e82410a06 0xc341a280b7011e)) (q (w 0x1c6404b82f50202 0x97c0e480550bca 0x44404e827b04de 0x179417a81ee847b) (w 0x90612f81c900aa 0x7c40e2819f0365 0x140c057853907ea 0x1dc16982d10482))) (q (q (w 0x27411e83510142 0x15404b81110202 0xc8a050c27b04de 0xd420cfc1cd00f6) (w 0x1d1c04580b9039a 0xc24163815b0d5e 0xda40808539079e 0x97c07481ef0a06)) (q (w 0x9bc2f281c905ea 0x154088809704f6 0x6cc0fc81be8367 0x9ec05080e90f3a) (w 0x15241b982de8367 0x112421387470a1a 0x6cc03b82c702b6 0x14e41e283cf032a)))))) (q (q (q (q (q (w 0x3a40f785030f3a 0x97c13d826f0142 0x17941b4811105ea 0x140a050c1c900aa) (w 0xac022841f0762 0x11fc11d801700ae 0xf0422484550a1a 0x25c088810103f2)) (q (w 0x8ec23f41b38e32 0xfdc22584470e2a 0xd6420c8412838b 0x3a40e281cd837e) (w 0x67c18f81350366 0x25c17a810106ae 0x6fc03483590bca 0xb4416983650256))) (q (q (w 0x1f12034c11100ee 0x26c05380ed01c6 0x15408080690152 0x4ac05081c9012e) (w 0x1a6088807705a6 0x2ca053c3170699 0xd3404583370faa 0x29e053810106aa)) (q (w 0xa440a7854f0a05 0x2e401a837902fa 0x29418480ed05a2 0x13402b80170032) (w 0xf40e481110202 0x14740db8719012e 0x4441b785e50892 0x16a41868355026a)))) (q (q (q (w 0x284034834d009e 0x224053403580aa 0x25c09a803d006a 0xdbc07483690e32) (w 0xd608880a100d2 0x1a401a809b06a9 0x2c201ac1110142 0x54423f83430016)) (q (w 0x10dc270842308aa 0x10041df85450abe 0x4040df80ad0e72 0x25c08880890e32) (w 0x13e09884130216 0x4ec1b082730ec1 0x56c248817d0a2e 0x1294275851b0376))) (q (q (w 0x9e40288243048a 0x1ecc0df86bb036e 0x3241df84270abe 0x13c30286870bc2) (w 0x1dc19281310826 0x28c18283070696 0x44438c83690bca 0xd601a82f500aa)) (q (w 0x1c62027c00b0699 0x97c3b0813b0c4e 0x109c3d9805105e2 0x104c0df80350e32) (w 0x23840db4069836e 0x116422b80288143 0xdbc07481950882 0x10943f9825f04c2))))) (q (q (q (q (w 0x1ecc20086b5078e 0xd3a053c3db084e 0x4d4463826f011e 0x206420e82a704aa) (w 0x1c6404b81010836 0xa44053840c811f 0x94c28a40a7878e 0x144c236832f06c2)) (q (w 0x1a1c12282f905fa 0x23c21187f7086e 0x28c20080a70a06 0x15140df85e507a6) (w 0x154c29e83bf0abe 0xda40e4841302ca 0x23e02a80690222 0x108c16c873500b9))) (q (q (w 0x140c1e38291081a 0x10c0e485e50202 0x1212053c0970e32 0x4d446380830772) (w 0x29c2148835083a 0xd9c03b81510086 0x104c0b2853d011e 0x4041e980970e32)) (q (w 0x444034803500aa 0x29e04d816e811f 0xd54137828100bd 0xf401a8101039a) (w 0x1a408880a7026a 0x2a638c808f012e 0x17e01e80a500bd 0x38c02c80170475)))) (q (q (q (w 0x2a402f80ed01ea 0x40438c8135007a 0x15400e8097006a 0x1a4088808f014e) (w 0x14c03d891a80b3 0x26c04185f106a2 0x1a636381b680bf 0x4e2047c3670f15)) (q (w 0xcf41bc840d0652 0x11240b2851d0a7a 0xadc14882d90846 0x141f382c10a06) (w 0x7242f280b900c2 0x6dc39d81c280c3 0x15b4113836900c2 0x3b407a80b900f2))) (q (q (w 0x23c02981510086 0x26c01a80550202 0x1c6404180590be2 0x205c09a4055812e) (w 0xf402e871900aa 0x15404b8719026a 0xd608880350202 0x643328033123d)) (q (w 0x1f241368137026a 0x35418d83a90b26 0x1c6404b81110202 0x20c03f4019806a) (w 0xd409a856b019a 0x6da02ac0970222 0x1c6402a80d1041e 0x3aa02cc097006a))))))) (q (q (q (q (q (q (w 0x15202ec0870462 0x15a030c035028e 0x9a40294057802e 0xfc00e8089005a) (w 0x1c11a80f101d6 0x18402c803300ae 0x154068803d00ba 0x44401a81010032)) (q (w 0x88a00cc719012e 0x3440b4837d0362 0x10411a8211026a 0xd40808133025a) (w 0x6438c80970222 0x1c640808126803b 0x1c0028111012e 0x1a9c00c402d803a))) (q (q (w 0xd404b80d1000a 0x1404e80b6800b 0x44438c801d000e 0x34402e802d0202) (w 0x40401a8111012e 0x17400380170056 0x44401a810101a2 0x1600e8719012e)) (q (w 0x3b400480170691 0x33404d808300ba 0xd40808005026a 0x7438c80970222) (w 0x240d181ec800b 0x20c3c5801700a6 0x1dc1f180cd0136 0x1401e8043026a)))) (q (q (q (w 0x44404b8719003a 0x6da002c0350202 0xab41ab40078396 0x15c41b8401d86aa) (w 0xae1df8525021a 0xe3c061837108ed 0xd7430b84970a1a 0x19cc29382ff0892)) (q (w 0xb638186970c1a 0x10da019c0490629 0xefc2a284670536 0xd61db835b06ba) (w 0x1ac3b183eb0791 0x14cc19f838f024a 0x12f424884f7053e 0x77c41f8442807f))) (q (q (w 0xd4236803f031a 0xefc2af86970c1a 0xf0c26c81650aa6 0xd61ad835d06b2) (w 0x6ba020c43508d9 0xd430b804108b2 0x1a5c306835b0daa 0x84a01ac3bf0abe)) (q (w 0x1b92007c00f0022 0x6da011c023004a 0x17bc0db404182c6 0x1561d581b68087) (w 0x19e202bc145036d 0x8fc0fa40598d9e 0x11c06280fe80bb 0x78c0a084c305f6))))) (q (q (q (q (w 0x1861e184d9032a 0xeea035c0510e95 0xa03cc5ed0e72 0xc0c240407f852e) (w 0x21e22f81dc8107 0x112424b803901f5 0x18c40e983708073 0x1ca42b8864f0cb2)) (q (w 0xc640ba40898892 0x19143548159011f 0x112424b80c70d3a 0x226044864c8137) (w 0xac4148860705cd 0x125c063863b0c82 0x1a3c2a340a58892 0x2ba054c09d014f))) (q (q (w 0x11405f40b18116 0x2540ae80f68167 0x18d4086870f0e8e 0x17f432484c90ce6) (w 0x2cc38740b78cda 0x2a449540b3821a 0x118c0d581208153 0x52401d808b0e76)) (q (w 0x6dc06180388077 0x112430b84970a1a 0x2fe32682ff0a4e 0x192c32785f70c92) (w 0x6dc0648038818b 0x24cc34782c281a3 0x23643a58045009a 0xe40db404d8292)))) (q (q (q (w 0x2740a480a68073 0x19e429385a7036e 0x27606280d10cd2 0x1b541d6818d0491) (w 0x1d04326835b0112 0x1c0432486590c62 0x1222053c64f0bee 0x434114801f0632)) (q (w 0x65425282150e1e 0x32434e86150c8a 0xac1ae8158818b 0xc8c19d80de8057) (w 0x44c1a885d300be 0x119c0cc828c80bf 0x46414d87f707b2 0x97c18681ef0d62))) (q (q (w 0x124045835506a2 0xd6c28685450aa6 0x43430b835906ba 0x11241df81650e1e) (w 0x37e06282ff0a4e 0x174c0a8805f0b11 0x89c3df83590116 0x7ec1dd81a70b4a)) (q (w 0x18d426f819503ae 0x29c06480df0cee 0x11c07b40df813a 0x69c04a870f01c7) (w 0x1cfc3028687032a 0x32406f866b0c72 0x17a053c09d014e 0x162c1c5808b044e)))))) (q (q (q (q (q (w 0x169c1d686d50b36 0x7e4274861706b2 0xf0c17f8527032a 0x192c34286790c6e) (w 0x27604e80a70cd2 0x1614035c06b036d 0x162a053c0d1013a 0x1ae053809d00d6)) (q (w 0x19643a083bb0c99 0x4c41ac80b3014f 0x29a06fc06b013a 0x5ec1dd40e982f6) (w 0x1a1433c863703f2 0x14035809d01be 0xae015810c80d7 0x236204ec8c305c9))) (q (q (w 0x17dc05f40df879e 0xe205fc0d10c9e 0x180a05fc0bf0992 0xd640db86111132) (w 0x2fc33c86690a4e 0xd6c0dc8248817f 0x149c04486d5075a 0x18c432c85f70c9e)) (q (w 0x26a068c7410c9a 0xb204dc6150162 0x165c18680a509da 0x26c0e980af06a2) (w 0x13744048359065a 0x1c3c02480c90a4e 0xefc292810d0116 0x1d3a016c4490a3a)))) (q (q (q (w 0x1cfc31c86d50632 0x14f401686050d0e 0x1c3c0868165008e 0xb603580bf01a2) (w 0x1eb428e807f0ce5 0x112400680b10126 0x19b4387810d09ba 0xd741ad86490bfa)) (q (w 0x19ac31a84df0776 0x2fc01684c90cee 0x97c23d402d80d6 0x22c11583550766) (w 0x14341ac835d06b6 0x149c30b82010daa 0x1fe0fc864b0892 0x1a1433c86370d66))) (q (q (w 0x1ac05f802d0cd2 0x1143a5862e805b 0x29606f81b68137 0x1ac0db803b0785) (w 0xec074802c8077 0x1ac059802c80d7 0x162c02881e480d7 0x7e410081b70116)) (q (w 0x1ac32586850c6e 0xb6002802d0076 0xee0b0827f0995 0x13142ad877903b9) (w 0x20cc084832680d7 0x13602681b6815f 0x192432682ff0b0a 0x1ac03383108163))))) (q (q (q (q (w 0xfc0dc844303be 0x154c14d87f708ce 0xd741ad854509b2 0xf0c0b286170daa) (w 0x17dc32780a7077e 0x18c432682ff0cb2 0xdac1f380b10e82 0xfe3248407005a)) (q (w 0x3f40a4817f070d 0xe40db838b0172 0x1ae01682ff0c2e 0x17419582290da9) (w 0xf0c0b284990aa6 0x1a7430a8645032a 0x10242f984b48163 0x124133825709f2))) (q (q (w 0xa4c15e847b008e 0x119c36a85670452 0xa6c3fb83d908d2 0xe2c27285450a1a) (w 0xefc224835d06b6 0x2c417f85270c2e 0x101c1b583e700d6 0x7aa035c03f005a)) (q (w 0xeec23181f3034a 0x2a633b81490152 0x92c1d08167015d 0x36409d808b0b82) (w 0x38426d87631142 0x59c1c240af832a 0x13542a98445061a 0x12e426083c903ba)))) (q (q (q (w 0x8a43df84890742 0x65405784e51202 0x6dc054863509be 0x1ac33685fd0cee) (w 0xfc016840707ce 0x2a6114808680d7 0xf14057c0fd036d 0x17140f3830d088a)) (q (w 0xe411580b90416 0x2c61df84e50ade 0x654059c0a91201 0x2c405fc6390e7e) (w 0x59427284d90aa6 0x1a1c34883bf0786 0xf9c01f806b0c0a 0x1ae052803f805a))) (q (q (w 0xdec023804901ed 0xb40358074814b 0xcd201fc03f079e 0xb401f82a9021e) (w 0x3040248060807f 0xfe002803e80c3 0x1ae32486810c99 0xe405d88090b89)) (q (w 0x1e5c3df80e68073 0x19b42fe866b0b82 0x1ac1df85250072 0x1842dd40398716) (w 0x11dc1bd81190b82 0xd34045830d020a 0x1524224849706aa 0x9ac0554061884e))))))))) (q (q (q (q (q (q (q (q (w 0x73c16a835900c2 0x1ac1df84e50a4a 0xe2c01683e70072 0x25a01cc02d0742) (w 0xe601680390742 0x34c1c284050325 0x30628283848163 0x19142e7819501b1)) (q (w 0x26c2b940d18cb2 0x8ac2b784e50956 0xf34057409b8cb2 0x2c429540af807e) (w 0xd441aa831d04d6 0x34405283590116 0x19dc32c86450eca 0xf0c24c869d0c2a))) (q (q (w 0x34e488833e8163 0x3c41c3803d0565 0xa4c089872b0572 0x161411380d30b7a) (w 0x74c3d18901065a 0x1934318870100d6 0xdac32785f70c92 0xf61df852509ca)) (q (w 0x11406d83df070d 0x97c35882e30516 0x112428683e700c2 0x186293835905fe) (w 0x366162885708f5 0xdac03080e50525 0x149c2928809065a 0x3641df854505ee)))) (q (q (q (w 0xf3401681d31012 0x14341df85450a4a 0x2a2030c03f0892 0x137c31a88ef032a) (w 0x124c030866d0bfa 0x2fa030c3e7084e 0xf403086050d0e 0x109c27284930162)) (q (w 0xb41f380af077e 0xe60028039007e 0xe601c803f0419 0xe8418d81d10181) (w 0xe4016809b0b9e 0x159a01ec03f037e 0x139405d822b027e 0x22c32b4061877e))) (q (q (w 0x19dc3b280a506b2 0x185434e8039005a 0xf43228659037e 0x2a603086448137) (w 0x5dc1d083210a55 0xf404d80a90b9e 0xb401c81bf0cb2 0xe6435c8346807b)) (q (w 0x48c0e8839d0156 0x52446c831b0746 0x48409183f08137 0xc6c1d0832103a2) (w 0xb404d81b68153 0xdd204dc039007e 0x29c1ac85a10152 0x26c01c803f005a))))) (q (q (q (q (w 0x195c1ac83ba815f 0x3bc0fc82010116 0xf401c802d015e 0xf1414a40af8136) (w 0x8a425e807504fe 0x1b5404a80930a7a 0x18e439f80a502ca 0x193430286870cd6)) (q (w 0xfc01680af0d1a 0x2be002809b0072 0x7e43ec808b0409 0x4c4077831b06b2) (w 0xe401e809b015e 0xcc23b402d805a 0x24c142403386f6 0x193201cc033012a))) (q (q (w 0xf63258649124e 0x1bb204dc3770cf1 0x8ac15540af881e 0x170c2e3802a8163) (w 0x1d1c03087bf022e 0xf40e780d10f56 0xefc27281d508ca 0xf0c24c84490a3a)) (q (w 0x240411783ac807b 0x192432c87410112 0x754325864f0bee 0xf407283bf09ca) (w 0x22605b8668807b 0x124414f833f02f1 0x6da05bc22d097a 0x7dc1c340bf8f22)))) (q (q (q (w 0x171206cc0b90176 0x36e05c80bb0406 0x92206fc6df036d 0x2404494835b08b2) (w 0x3863188741014e 0xefc272855f0002 0x17dc32c864d0c96 0x1912000c02d0c9e)) (q (w 0xbfc14340e5815a 0x6b440481d306b6 0x2b431f86350c76 0xefc2a2852501ca) (w 0x31434240e9805a 0xcc417b8488818b 0xe6c07d40eb8992 0x4ec08a801301d6))) (q (q (w 0x240438e82010452 0x6540db80c503f2 0x151427280e903aa 0x124c2248497077e) (w 0x7cc1f440e9884e 0x32c34782070276 0x116412b40cb890a 0x32c31c825b0e8e)) (q (w 0x19ac08680c70116 0x16434386910d16 0xefc2af80e90cf2 0x109c3d98449092e) (w 0x7c01d40cb805a 0x2b432287470126 0x1b04064870f001a 0x112424b86150d0a)))))) (q (q (q (q (q (w 0x10ec0ab87e68077 0xde410a838d087a 0x157c010801f1016 0x1ecc224851d077e) (w 0x134414c40e9884e 0xc0258607093e 0x43426e800d01d2 0x18dc3e584010e1e)) (q (w 0xb431f863b0be6 0xcc433d848881d3 0x11405f40eb8192 0x4c07580fb0e8e) (w 0x804114813b022a 0x6540fc89010e3a 0x139401d80ad01d2 0x124c2248497077e))) (q (q (w 0x4e16d802d084e 0xee12f84cd0ec1 0x11421387b3003a 0x1c3c086808b017f) (w 0x4c33c86910d16 0x4203802d0196 0xcc402380fa8003 0x1b5411484890632)) (q (w 0x1914052805d012a 0x185434e8677015a 0x126422484970cb2 0x1d1c07240138786) (w 0xaa421080d902b6 0xf4c32c86910026 0xd741434013880e 0x149c02ec54506b6)))) (q (q (q (w 0xbfc32783bf00d6 0x400984070c92 0x237206cc02d0ca6 0x151421b858505ea) (w 0xaa420d8423077e 0x194c20080d9076a 0xb4000801307a6 0x25411488de81b3)) (q (w 0x65405289010e3a 0x19c434986090c7e 0x109c24983bf09ca 0x74c1ad8286814b) (w 0xbdc17f85271012 0x6bc1b1828681cb 0xeec114835b06ba 0x19b431a84df1202))) (q (q (w 0x29420086b501ca 0x40098407015a 0xefc2a2852509ca 0xb406c84270f66) (w 0x14405c83a681d3 0x3b631f85910e8e 0x63c02883a10af5 0x100421b82f502d6)) (q (w 0x56c05880ad01da 0xaa420d84210846 0xefc2a280e9076a 0x400983d301b2) (w 0x12743974051805a 0x3a626680fa81b3 0x3661e9859901b1 0x12442118353086d))))) (q (q (q (q (w 0x116422b822708fe 0x96c48083a108aa 0x6dc06c8639039e 0x100434386050cd6) (w 0x139400080130d16 0x1441df855f0a8a 0xe840c74013805a 0x10840ad80b10b8a)) (q (w 0x14432680130552 0x6000802d07a6 0x1962009c02d0159 0xf43184051818a) (w 0xc64019403d8002 0x98c15882e50102 0x45414a83ed09e2 0x1be41ad8401078e))) (q (q (w 0xbdc2938809014a 0x1440e9803d0196 0x151429280130112 0x14f421387b3077e) (w 0xce016800102ca 0x17dc32c80e10c95 0xefc2af84e50c9e 0x1460ae8002807b)) (q (w 0x1c3c04a80930e8e 0x1aa436086450192 0x112424b86150d0a 0xa2c30380028113) (w 0xb6c15a82f30036 0x31612f80b1808a 0x1fc438d87f3001e 0x190431f85f30c6e)))) (q (q (q (w 0xf404484270f66 0x401982db0026 0x14407d400f805a 0x24c01a80eb0e8e) (w 0xeec1148115012a 0x7e4480871d03be 0xf4044800f032a 0x139401982db0026)) (q (w 0x124c2248497077e 0x3e0168001084e 0x181c173830f0561 0xa54276826109e2) (w 0x1474335809b1166 0x181434686790892 0x97c00a80b10d0e 0x1a2c3f9870f0df2))) (q (q (w 0x1a3432686050d22 0x3c3b5867900b2 0x59429e84270f66 0xa4a007c02d0002) (w 0x13c4480835b016e 0x1ac318870103a6 0x196432a87ef0c92 0x1494272864f0bee)) (q (w 0xe42904033877e 0x18414a84f1072e 0x19141e38809065a 0x1a9435486770eca) (w 0xe61df85250c2a 0xa5427880150101 0x1be40e988090fe6 0x190431a863b0fe2))))))) (q (q (q (q (q (q (w 0x1ad429e83bf0a4a 0xf621387b30802 0xd6401a83c702a5 0x77c01ac3bb0116) (w 0x100401e819503f2 0x4c0198039014a 0x109c2a487b30926 0xb400081650a7a)) (q (w 0x992019c00f06d6 0xd7400a81c110a6 0x144437c89011252 0x1fbc3188741014e) (w 0x17dc32c86550ca6 0xefc2af84e50c9e 0x30201cc4270f66 0x6541d08445061a))) (q (q (w 0x1aa432280d1078e 0x126421385490d4a 0x2ca01ec1770786 0x182431f819503f2) (w 0x124c1df84e50d26 0x13c43894051884e 0x120430b832506ba 0x1ae16d82f50696)) (q (w 0x5403587e3036d 0x1fc437c87f304be 0x14f4320863b0b06 0x109c3d9805102ca) (w 0xd4100406b805a 0x1004035819503f2 0x4c01c803d00a2 0x15243d9803305b6)))) (q (q (q (w 0x3c0168001084e 0xb7413e81b68067 0x1be201ac0450cd6 0x1a4434580db01d2) (w 0xcc3b5868d0c9a 0x1ecc2a4853d001e 0x11242138165092e 0x144a000c02d0002)) (q (w 0x109421b400f86b2 0x30c40440338576 0x704124403985fe 0x18c43a089011252) (w 0x193c046835b015a 0x192c32986590bee 0x41df855f09ca 0x3aa01ec64d005a))) (q (q (w 0x24041008229012a 0x1394064860103f2 0x2b43e54051877e 0x164064868500a2) (w 0x1e0a01ec02d007a 0x17ac0b9838b0666 0x193c04683590752 0xefc292864d0cb2)) (q (w 0x146000802d0ca6 0x170202cc1e70b89 0xe944048359032e 0xea40f382a10716) (w 0x2ec1df85250636 0x401e80b900a2 0x1ac18d805880d7 0xf405c80510176))))) (q (q (q (q (w 0x2b4326403d8002 0x24a40e0884880a3 0x1443a086d50a26 0x193c00083bf0abe) (w 0xb432986590bee 0xd2c3aa805280a3 0x1ae056869080b3 0x9a402986c50b29)) (q (w 0xf82040c08b003a 0x6c3ae852b04e2 0x18540018059019e 0x44c33b85af008a) (w 0x19dc04083d10b2a 0x173c2d885af01c6 0x1dbc0498095008a 0x191423b870f00c2))) (q (q (w 0x1a7430a868500d6 0x14401e8001005a 0x190437a863480d7 0x15e40c340818c6e) (w 0x22c0db816f008a 0x22630780f901f6 0xb8204dc1c70309 0x31c303830d0b5a)) (q (w 0x19e4302829109da 0x75404d868d0cd6 0x22c224851d092e 0x1141e8836d001a) (w 0x11dc224849701f6 0x2240168001036e 0x401e8051005a 0x18fc015867e8113)))) (q (q (q (w 0x149407282f70c12 0x272015c3bf0a8a 0x137436a835b06ba 0x137c33685fd011a) (w 0xae01586710cd2 0x100435a868701c5 0x3421387b30d16 0x11dc224849701f6)) (q (w 0x1fa04dc6390cd6 0x112428e84ed05fe 0x17f414b80f680ff 0x20403f86690cda) (w 0x14740b7837f061a 0x125c07d800d0116 0x101c1e884770892 0xb4044809b0056))) (q (q (w 0xf4028806b0002 0x22c05f868a8057 0x11dc24b80fb0026 0xf4035802d0892) (w 0x1ab402c40138056 0x164404886c50b56 0x68203fc08b0c7e 0x1fc3f983c50fc2)) (q (w 0x1ecc00e825f04d2 0x125c07d8045084e 0x1fe23b808b0892 0xb34164811300d9) (w 0x17242d582270596 0x244480834b019e 0x139431f859100c2 0xa5c301406d877e)))))) (q (q (q (q (q (w 0x127c1e5804b0036 0x94c186831f0a62 0xd6c1ae8351053e 0x1fcc1eb808d06b2) (w 0x14c12f82b900da 0x147416d8581003a 0x11421387b30892 0xf441b6808b001a)) (q (w 0x144035800100fe 0x125c07d84770056 0xf401680130892 0xc00f82148037) (w 0x1d8431c809303b6 0x22c16d801d04be 0x100435a800d008a 0x11dc224849701f6))) (q (q (w 0x6c34584270f66 0xf4016802b0026 0x1212009c06b00a2 0x4841f8401b8636) (w 0x6a00ec68302ee 0x7200dc4770116 0xa7401b801b0246 0xc6c17587c7049a)) (q (w 0x3ec02284770116 0x48200dc449092e 0x6a00ec40b03a2 0x4c01e8001005a) (w 0x1d0400786568037 0x401686590ca6 0xa8c1e8402b8116 0xc6c03a8699054a)))) (q (q (q (w 0x173c2d883a10b5e 0x22c32280610122 0x105409782a4806f 0xa74113871f0546) (w 0x93448083d10156 0x1d417586570f8e 0xac01b831b01de 0xefc27280010026)) (q (w 0x125c07d80450116 0xb400d84770892 0xe2c3554001807a 0x4e083880906b2) (w 0x6e03b87af00a5 0xefc293805d0c2d 0x600280008057 0xde12882bf050d))) (q (q (w 0x7201ec09f02dd 0x2024009838b07a2 0x443b0401d8636 0x1ecc04a813d06f6) (w 0xdc30b4011884e 0xd7404140378602 0xefc2a280368097 0x3ec01287a0806f)) (q (w 0x13c00d4025808e 0x6e029826900ee 0x1e1a023c31d04ed 0xe041c3830d106e) (w 0x13e02384fb055e 0x66c0ba84bb0625 0x178c224850d0bbe 0x179c2f1802a80a3))))) (q (q (q (q (w 0x216a015c4070296 0xea434c80a9008e 0x185c1ac82890716 0xd6402740478a4e) (w 0x109c2a485dd0a4e 0x13e2e586170716 0x1114186889d0dc9 0xa2029c4270a92)) (q (w 0x22c0a9402984e6 0x13643b381951142 0x109c2a487b30786 0x18631581b680bb) (w 0x6da035c7bb036d 0x1bc40db406d8c46 0x1de3b881b680eb 0x6da038c071036d))) (q (q (w 0x6440db4027804e 0x20e30f81b680ff 0x6da044c143036d 0x3740db402f805e) (w 0x2460c181b6811b 0x6da04dc81f036d 0x18940db409d8da2 0x29609481b6813f)) (q (w 0x12f2053c181036d 0x240401b829f0382 0x141ad835d08da 0xefc28984e50abe) (w 0x1ce420085e30ba2 0x17842f685e703aa 0x117201bc4070002 0xefc36a855f0452)))) (q (q (q (w 0x144c34540a983f2 0xf741eb84408157 0x1e603c85e08163 0xfc0ea813106b2) (w 0xfc2ec40b3806e 0xe2c027805e816f 0xd64144808b0b66 0xeb4113822b0c2e)) (q (w 0x134c2e580790afa 0x7542f683e50bc2 0x2dc0ca8037007e 0x21a027c0370166) (w 0x1b543b18229022a 0x152405883c309b2 0x13a02fc195084e 0xfc2ea404f800a))) (q (q (w 0x176201bc04f006e 0x204425b403f8002 0x100402e404f8e32 0x176439c807906b2) (w 0x75400085ed0bce 0x1a8202ec005006e 0x1a34354867301ca 0x21e1df85450a4a)) (q (w 0x17c0ea802d0e71 0x1402e803f07ce 0x178c20080a8805b 0xfc2f385ed0ba2) (w 0x1760028001005a 0x172c0d7804700a1 0x5ec1ad82290bba 0x17b42e885e30096)))))))) (q (q (q (q (q (q (w 0x17842f4807909a6 0xf9c000803f006e 0x1401681d500ba 0x175c05685e0805b) (w 0x14d201bc001005a 0xb42eb85ff089a 0x14d201bc001006e 0x1342be403f9022)) (q (w 0x17742f082ff015a 0xdc01680010bae 0x178417f802a808f 0xdc00085ed0bba) (w 0x42eb402b808e 0x20342ef402d805a 0x222c1b7865704be 0x14341ac835f0512))) (q (q (w 0x17b417f84490a4e 0xac2f48047005a 0x42f080370bba 0x2b43974001800a) (w 0xb610480008057 0xe4c13a84690681 0x202405182f7072a 0x240c3fb86b10a4e)) (q (w 0x1bac26f81bd0e7e 0x139429285450a16 0xaa400083bf08e6 0x155421184210516) (w 0x1f341e9859d012e 0x4c26f40378002 0x25c375873f0506 0x149427287cd0b3a)))) (q (q (q (w 0x4e01b8001077e 0x1f341e980a50f3d 0x62a01bc0010026 0xdc31687450352) (w 0x4e00087cd0026 0x1cdc1ea816d08fd 0x8e40ce83a103ce 0xd5201bc00101aa)) (q (w 0xe941ac834d0016 0x89c10f85010716 0xccc00d81bd0daa 0x5b4000873702e6) (w 0x47a00dc0010e6e 0x51c00d804781ae 0x1c4a00dc0010026 0xcc3f9845704e6))) (q (q (w 0x1dac12d80110a26 0x1a1c346873f0d76 0x18e42f086910d16 0x157c2a282db0036) (w 0x11cc29f86ef077e 0x34c404401b8026 0x136338890103a6 0xe840f384171109)) (q (w 0x35411c8785033a 0xba41c340518002 0x1b94029828b0312 0x134352405d8002) (w 0x1741eb87f1078e 0x1394409830d0232 0x109c2a483bf0a4a 0x14404c815b008e))))) (q (q (q (q (w 0x115c01440478002 0x144c01983ed08b2 0x1cfc35d876b04b6 0x1a4434586870c0a) (w 0x151400d8087008e 0x14fc37783bf0abe 0x40a3801308e6 0x25c01b80508037)) (q (w 0x37a00dc0130036 0x19042c186f91022 0x139402a81f90c7e 0x25c23986ef077e) (w 0x1242014c0010122 0x7e40fe833f0be6 0xbc25b40338096 0x137c40482f70066))) (q (q (w 0xa404c80550e7e 0x139400d859d012e 0x4c1df85450a4a 0x68c000401b8002) (w 0x11e3e68000806f 0x2026c56b0001 0x86c000405181ae 0x17e066800080bb)) (q (w 0x203cc2210001 0x8e400040a3843e 0x2a61128000814b 0x2058c1a90001) (w 0x51c00040418082 0x2de10b80008167 0x205dc2370001 0x78400040bf8432)))) (q (q (q (w 0x30e24a80008183 0x2064c4a10001 0xb40af4007800e 0x1ae03580008197) (w 0x2036c06d0001 0x18b4000407580ea 0x3464518000819b 0x2069c14d0001)) (q (w 0x2474000407780ee 0x1c6038800081ab 0x2013c0270001 0x154000407f80fe) (w 0x35e34d800080ab 0x206cc2ed0001 0x1c3400040438086 0x376016848a81b7))) (q (q (w 0x206fc5550001 0x1bac00040e18806 0x3a60b6800081c7 0x2018c0310001) (w 0x1a9c00040eb8466 0x3be21c800081db 0x2078c7450001 0x156400040898112)) (q (w 0xbe017800081eb 0x2046c08d0001 0x27c000409b8136 0x3de3fe8000813f) (w 0xfea07cc5b50001 0x1c9c000402d805a 0x60ec800081fb 0x19403387f10889)))))) (q (q (q (q (w 0x7c06540658126 0x19e05c87a6803f 0x1ba201fc13b007d 0xfc2065c3f100ba) (w 0x4c1e88177009a 0x7412d40ff8036 0xefc292855f0eb2 0xf441d7862908aa)) (q (w 0x1407f801b0026 0x7cc00581e88037 0x89c14586d50712 0xfbc05186e50276) (w 0x14434686bb0ed6 0xc404d80ad01ee 0x2e059815b05b6 0x2d40c4805d00a5))) (q (q (w 0x56c3b583ef0276 0x1aec065868d0166 0x4c1e8800b015a 0x2a2005c0b30036) (w 0x5dc07b802b00a2 0xd540ff800e803b 0x18c011808b05c2 0x97c01a80fb06f6)) (q (w 0x1be43f9813b002a 0x1a2c302868d0ed6 0x14fc05685e10d22 0xf0c23984b30dde) (w 0x2c41f8400f83aa 0xf44005801d001e 0x2e00280130036 0x1a92007c73f0da9)))) (q (q (w 0x11e406f40138ca2 0x16a00ac3d30086 0x33c02c834b059a 0x20444638017010a) (w 0x91c12e81f3037a 0x3f4068822701b2 0xf0c27480070146 0x3cc1de40178082)) (q (w 0x3a416582d700d2 0x14941d2838b08fe 0x2ac348401b877e 0xce41ac801b0e7e) (w 0xdc3a8806f1196 0x540038017016e 0x5e002809b0016 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6567288609662730231831),(1,2877845207782632013830),(2,33),(3,100065894031475),(4,98967590600851),(5,1884379),(7,100062001070112),(8,4464575966838048153607),(9,1053968764695896163),(10,129208052564083),(11,8486434619096294441075),(12,933921),(15,23640708079622),(18,100955857912324294663462923),(19,12617752690),(20,70730646882074902947659891),(21,126456119312522),(22,896300930824261719802469498886),(23,1171576),(24,12281856078),(25,450646747995707477632697499677),(27,12148170899),(28,3925385819705525377156455075451391926396510235),(29,1612398076126617615),(30,1035941176275001458),(31,13892722727),(32,1417387),(35,1925291),(37,66526963638304),(38,12013617266),(39,13892927521),(40,14698111123),(42,175933269409824),(43,15503532199),(46,12013887643),(47,10537361555),(48,15503540393),(50,916146359717950851494646571027),(51,93468890497055),(53,1540266),(54,1058470171877425290),(56,129204898447498),(58,12617728151),(59,1187979),(60,12617859226),(63,1286299),(64,856725237389638863758578597914),(65,127558852821161),(67,1053968770467184672),(68,126455246962808),(70,100615784063090),(71,1193225997186932651774779505996663598293901322),(72,13892927608),(75,1277985),(76,1277980),(77,1400978),(78,127008760971406),(79,12617728114),(80,15772434571),(81,12617924762),(82,1548445),(83,8634058125027579314318),(84,11946770586),(86,15436537953),(87,579425459663894030720105799722),(88,12282388594),(89,1400971),(90,824256599820648586),(93,1548461),(95,12684976283),(96,1695883),(97,6973688968326947758134),(98,38884340954537067292723242084295892998),(99,10551947481160811274251),(100,93468824330354),(102,103366375325810),(104,12148162714),(105,12617883795),(106,10537361504),(107,100616723710066),(109,15772041370),(110,34458075460063491642376224),(112,1925262),(113,175937631485984),(114,911230258850755473722701373472),(115,2028481148540296019733353320390682),(117,15235260584),(118,819748601005752435),(119,15167807602),(120,15772082345),(122,12148097178),(124,100616723734642),(125,1288047087694594062),(126,11946664090),(129,8634062628074497925258),(141,199018853261347),(142,11208376458),(170,127008761307251),(184,129207784562827),(214,113261912195126),(218,34458075586179676921987095),(228,13825064993),(262,128658364293235),(265,517972787932479526),(270,1504255607157866510),(295,8043708210992822616093),(301,1693479915943264352),(344,1747451636638908488),(346,8634058125027579117706),(379,202316918300751),(389,98967590625448),(396,14351814606019314769930),(399,14161174642),(477,544988887131815968),(479,413),(481,432),(486,15705333875),(488,15705358563),(489,15436898419),(508,127008761127078),(521,15435874337),(531,420),(533,118757658902675),(548,428),(552,134154512908402),(569,424),(571,17594266632214),(578,126457931743382),(597,3383583),(601,3547423),(603,1392782),(617,100059584921630),(619,409871001766641678),(622,436899196801646618),(623,113261912113209),(628,3547457),(641,15704342561),(646,3514703),(653,66527433523256),(654,3514715),(660,409845160357371918),(671,3481963),(676,3449203),(688,981870491076845706),(692,15503655095),(694,127007485812883),(741,113256207884318),(754,14630469665),(767,15503646887),(771,409868250168680467),(779,53332488618016),(862,109412029908202684592807978),(865,15503646890),(877,486447589735653418),(882,58830449360938),(887,3481959),(892,13208413755560050876454),(924,12214280222),(927,12214599737),(946,113257751445536),(949,1053968764360220768),(950,445884951620042758),(955,1657391190574424144),(963,129207784136843),(966,11409776786),(975,1392806),(1016,8634112154473641828406),(1017,1612355193965133894),(1028,1585320401323024416),(1030,12322906976431257542726),(1032,13892722831),(1113,981897975645864011),(1125,14496981139),(1127,1950125162796302374),(1152,1441218405239021600),(1153,100066027577372),(1170,104576031436796394391986205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x5c03c80a50051 0xcc3424015802a 0x137c49282f71012 0x3c26982471206) (w 0xf0c2748227014a 0x14741df85450a4a 0x121200bc0870892 0x28c04d807500fa)) (q (w 0x1c1e9806d002e 0x179200dc00b002a 0x140c0e484130d7a 0x11cc29f815b0036) (w 0x1c1e9801500da 0x25c00b401b8016 0x1b400d8079014a 0xf4c0058007002a))) (q (q (w 0x5605e80e6800f 0x18ec31b85bb0186 0x29448084d30be6 0x5e1e184e9044e) (w 0xe4400a401b813e 0x1a7411380a50b9e 0x17b4342809f0c2a 0xfc2c640158036)) (q (w 0x1a1c302873f01ba 0x6400580150c72 0x2c00d4015800e 0x23c23b401b800e) (w 0x1a1401280391012 0x17b432287650cee 0x143400d869d0c2a 0x112404384b30a4a)))) (q (q (q (w 0x5400583c3077e 0x1db200dc005008e 0x4406386070382 0x1a2c3488639001e) (w 0x6400ec3c30966 0x1b941df855f04b6 0x19ac34686791166 0x56c023801b0bc2)) (q (w 0x1e00a80070016 0x29404b80170111 0x3c00380790016 0x1e411380a5012e) (w 0xbdc3364007800e 0x26c2b0842a801f 0x7e41dd835900fe 0x3406240158182))) (q (q (w 0x1fc407d84770fe6 0x17cc2eb863f0c6e 0x11cc37783c30966 0x5602380b9002a) (w 0xad4000825f0425 0x1a9432286a908ee 0x2c00a85ed005e 0x1c02e80c10172)) (q (w 0x3bc04d4001808e 0x14000804707a2 0x5602280e08003 0x5c035401981f6) (w 0x400580910037 0x18d2000c001009e 0x8e31f86370d7a 0x185c22a838b08fd))))) (q (q (q (q (w 0x157c218843308da 0xa60fc8423077e 0x1a9433b86bd0d09 0x21c05780230052) (w 0x1c0ad8047017e 0x400584730a7e 0xce3c3806c8047 0x25401280650059)) (q (w 0x19dc009868508ee 0x21c00d85ed0c8a 0x14341e184b30172 0x1524239853f0892) (w 0xf4c0198023084e 0x4e00580070002 0x137c0fc80e50c7d 0xf0c274840701c6))) (q (q (w 0x6e1df85450a4a 0x400d802f01c1 0xc14782b08037 0xeec010835b0632) (w 0x7e4049811b0822 0x12c239853f0052 0x34049801f001a 0xd6c26e81b48007)) (q (w 0xc0d686370102 0xf0c259847701f6 0x151400784490a3a 0x1dda001c04b077e) (w 0x175c2f385cb0052 0x151404380170006 0x940474003877e 0x19dc34284771012)))) (q (q (q (w 0x18542f686450eca 0x1514286800f0006 0x112404384b30a4a 0x4c00083c3077e) (w 0x2c00380b90036 0xec15a4001800a 0x1bbc07d804501c2 0x2c1e184730966)) (q (w 0x1a2c34885e10172 0xe00080070182 0x1c00180d5012d 0x139407140038002) (w 0x2e400c873f0956 0x96c00e802c801b 0x12cc2af853f018e 0xefc23980110c0e))) (q (q (w 0x18e434688b30786 0x19ac33c868b0d22 0x17840018005001a 0x600580070002) (w 0x25c2e280150a51 0x40b8807101aa 0x2c33c85e107a6 0xc050806c8007)) (q (w 0x400583d3015a 0xb6c07580328007 0xc406b80f1019a 0x400580470006) (w 0x29c408858c8007 0x1fcc37c825f0276 0x1dac34684730dde 0xc056868b0d22)))))) (q (q (q (q (w 0x2003c0010016 0x98c26b400d815a 0x181c063802d0092 0x1dac459866b000a) (w 0x178434586790d1a 0x11cc259853f001a 0x2c00180070786 0x26c07c808c8007)) (q (w 0xc416d803d0056 0x34a000c0010006 0x26a001c0090176 0x18da003c0470206) (w 0x14404d40099202 0x3602f878c8017 0x36c1e681550001 0x11d418f8450801f))) (q (q (w 0x3c008c09b0146 0xbc2948008801f 0x1c04c809d008a 0x34407e830b00ae) (w 0xf3405980410002 0x89c26983c309d2 0x1405180db001e 0x832003c0a90022)) (q (w 0x1cfa004c001008e 0xd6428d84df043a 0xffc022802f04be 0x20c04e83fd1196) (w 0x26c01b830b00ae 0x14341e680410002 0x1c00480470892 0x3e00380b3009a)))) (q (q (q (w 0x3d400080610005 0x160a001c00f01da 0x1c0c483c3119e 0x12dc03b813b005e) (w 0x3c064879f023a 0x1e00580038006 0x11c4406842f0db5 0x1a3439f866b0cf2)) (q (w 0x157c224850d0eca 0x97c1ac824f077e 0x1ec1ab809906a2 0x26c039805f0017) (w 0x11c004800302b6 0x26a004c005000e 0x3e00080030ada 0x26c01380730015))) (q (q (w 0x11c00180bf02b6 0x140038009001e 0x19c39c8054800b 0xf0c27480050006) (w 0xc0068096800f 0x15a2001c007000a 0x1e7a002c5ff07f2 0x142ff83cd008e)) (q (w 0x2d2002c0010006 0x1b0c05985ff0162 0x8003000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h24 h31 h32 h55 h56 h59 h61 h67 h79 h95 h97 h107 h111 h119 h123 h125 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1423,(R u56 Z2652 56),Z3997⟩,⟨Z469,(R u98 Z1829 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4128⟩,⟨Z777,(R u56 Z2025 56),Z3665,Z777⟩,⟨(R (R Z1178 u88 88) u119 119),(R (R Z2323 u111 111) u125 125),(R (R Z3900 u8 8) u23 23),(R (R Z1178 u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R Z4024 u23 23)⟩,⟨(R (R Z559 u67 67) u79 79),Z1882,Z3385,Z4153⟩,⟨(R u82 (R u65 Z864 65) 82),Z2109,Z3749,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1265,(R u126 Z2365 126),Z3924,Z1265⟩⟩,⟨⟨Z287,(R u32 Z1618 32),(R (R Z2934 u59 59) u61 61),Z4045⟩,⟨Z630,(R u34 Z1917 34),Z3498,Z630⟩,⟨(R (R Z940 u20 20) u23 23),(R u98 Z2160 98),Z3813,(R (R Z940 u20 20) u23 23)⟩,⟨(R u18 Z1306 18),(R Z2459 u64 64),Z3949,(R u18 Z1306 18)⟩⟩,⟨⟨Z406,Z1752,(R u126 Z2997 126),Z4091⟩,⟨(R Z668 u79 79),(R Z1982 u55 55),Z3602,(R Z668 u79 79)⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z2245 u43 43),Z3860,(R (R Z1046 u22 22) u23 23)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),(R (R Z3972 u79 79) u112 112),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,Z2706,Z4005⟩,⟨Z498,(R u98 Z1841 98),Z3321,(R Z4134 u112 112)⟩,⟨Z784,(R (R Z2058 u112 112) u120 120),Z3683,Z784⟩,⟨Z1235,(R (R Z2328 u111 111) u125 125),(R Z3906 u8 8),Z1235⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1501 32),(R u126 Z2787 126),(R Z4028 u23 23)⟩,⟨Z600,Z1892,Z3456,(R Z4160 u124 124)⟩,⟨(R u82 Z902 82),(R u34 Z2122 34),Z3762,(R u82 Z902 82)⟩,⟨Z1274,Z2384,(R Z3931 u112 112),Z1274⟩⟩,⟨⟨Z318,(R u34 (R u1 Z1663 1) 34),Z2948,Z4053⟩,⟨Z634,(R u98 Z1936 98),Z3521,Z634⟩,⟨Z961,(R u107 Z2205 107),Z3829,Z961⟩,⟨(R u82 Z1322 82),Z2511,Z3955,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u107 Z1777 107),Z3091,Z4104⟩,⟨Z695,(R (R Z2005 u111 111) u119 119),Z3619,Z695⟩,⟨Z1057,(R (R Z2275 u112 112) u124 124),Z3868,Z1057⟩,⟨(R Z1388 u95 95),Z2597,(R Z3976 u79 79),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z4011⟩,⟨Z518,Z1866,Z3328,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u32 Z796 32),(R Z2086 u43 43),Z3704,(R u32 Z796 32)⟩,⟨Z1242,Z2333,(R Z3912 u8 8),Z1242⟩⟩,⟨⟨(R u65 Z232 65),Z1532,(R u56 (R u24 Z2872 24) 56),Z4034⟩,⟨Z613,(R Z1900 u97 97),Z3465,Z613⟩,⟨(R u82 Z909 82),(R u34 Z2132 34),Z3773,(R u82 Z909 82)⟩,⟨Z1285,(R u63 Z2396 63),(R Z3938 u124 124),Z1285⟩⟩,⟨⟨Z336,(R u34 Z1719 34),(R (R Z2961 u123 123) u125 125),Z4058⟩,⟨Z652,(R u98 Z1943 98),Z3564,Z652⟩,⟨(R Z969 u67 67),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3833,(R Z969 u67 67)⟩,⟨(R u82 Z1329 82),(R Z2537 u97 97),(R Z3961 u79 79),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z441 65),Z1799,(R (R Z3096 u59 59) u64 64),Z4108⟩,⟨Z721,(R (R Z2009 u111 111) u119 119),Z3635,Z721⟩,⟨Z1065,Z2285,Z3882,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R Z3982 u23 23),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z185,Z1481,Z2745,(R Z4017 u23 23)⟩,⟨Z541,Z1875,Z3339,Z4147⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2094 107),Z3733,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1254,(R u126 Z2361 126),(R Z3919 u79 79),Z1254⟩⟩,⟨⟨(R u65 Z239 65),(R u126 Z1536 126),Z2912,(R Z4041 u112 112)⟩,⟨Z618,Z1905,Z3491,Z618⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2151 98),Z3789,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1293 18),Z2448,(R Z3943 u23 23),(R u18 Z1293 18)⟩⟩,⟨⟨Z401,(R u98 Z1739 98),Z2969,(R Z4063 u124 124)⟩,⟨Z664,Z1955,Z3579,Z664⟩,⟨(R u82 Z1012 82),Z2223,Z3848,(R u82 Z1012 82)⟩,⟨Z1349,(R u34 (R u18 Z2557 18) 34),(R Z3965 u79 79),Z1349⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1813 34),(R u128 (R u126 Z3218 126) 128),(R Z4124 u112 112)⟩,⟨(R Z747 u31 31),(R u56 Z2014 56),Z3644,(R Z747 u31 31)⟩,⟨(R u82 Z1107 82),(R Z2300 u61 61),Z3886,(R u82 Z1107 82)⟩,⟨(R u32 Z1401 32),(R (R Z2642 u119 119) u123 123),Z3986,(R u32 Z1401 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1428,Z2655,Z3998⟩,⟨Z486,(R u98 Z1836 98),Z3317,Z4130⟩,⟨(R u32 Z780 32),(R u56 Z2028 56),Z3670,(R u32 Z780 32)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2324 u111 111),(R Z3901 u8 8),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1498 u125 125),Z2753,(R (R Z4025 u23 23) u112 112)⟩,⟨Z565,Z1886,Z3390,Z4155⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2115 u97 97),Z3756,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1267,(R u126 Z2374 126),Z3926,Z1267⟩⟩,⟨⟨Z288,(R u32 (R u24 Z1620 24) 32),(R (R Z2935 u59 59) u61 61),Z4047⟩,⟨Z631,(R u34 Z1918 34),Z3500,Z631⟩,⟨Z948,Z2166,Z3823,Z948⟩,⟨Z1311,(R Z2460 u64 64),Z3951,Z1311⟩⟩,⟨⟨(R u1 Z417 1),Z1765,(R u126 Z2998 126),Z4093⟩,⟨(R Z670 u79 79),(R Z1983 u55 55),Z3613,(R Z670 u79 79)⟩,⟨Z1051,(R Z2247 u43 43),Z3861,Z1051⟩,⟨(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z3973 u79 79),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z1453,Z2719,Z4006⟩,⟨Z512,Z1852,Z3324,(R Z4135 u112 112)⟩,⟨(R u32 Z787 32),(R (R Z2063 u112 112) u120 120),Z3684,(R u32 Z787 32)⟩,⟨Z1236,Z2329,(R Z3908 u8 8),Z1236⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1503 32),(R u126 Z2788 126),(R Z4029 u23 23)⟩,⟨Z604,Z1893,Z3460,(R Z4165 u124 124)⟩,⟨(R u82 Z903 82),(R u34 Z2125 34),Z3763,(R u82 Z903 82)⟩,⟨Z1277,(R u63 Z2385 63),Z3934,Z1277⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u34 (R u1 Z1666 1) 34),Z2958,Z4055⟩,⟨Z638,(R u98 Z1937 98),Z3524,Z638⟩,⟨(R Z964 u67 67),(R u107 Z2211 107),Z3830,(R Z964 u67 67)⟩,⟨(R u82 Z1323 82),Z2512,Z3956,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u107 Z1780 107),(R (R Z3092 u59 59) u64 64),(R Z4105 u112 112)⟩,⟨Z718,(R Z2006 u111 111),Z3620,Z718⟩,⟨Z1059,Z2276,Z3875,Z1059⟩,⟨(R (R Z1389 u95 95) u123 123),Z2598,(R Z3978 u79 79),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z4012⟩,⟨Z524,Z1867,Z3333,Z4141⟩,⟨Z814,(R Z2088 u43 43),Z3706,Z814⟩,⟨Z1247,Z2342,(R Z3915 u8 8),Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R u126 Z1533 126),(R u56 (R u24 Z2875 24) 56),Z4036⟩,⟨Z614,(R Z1901 u97 97),Z3467,Z614⟩,⟨(R u82 Z910 82),(R u34 Z2134 34),Z3774,(R u82 Z910 82)⟩,⟨Z1286,(R u63 Z2398 63),(R Z3940 u79 79),Z1286⟩⟩,⟨⟨Z342,(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),Z4059⟩,⟨Z653,(R u98 Z1944 98),Z3572,Z653⟩,⟨(R u82 Z998 82),(R (R u107 Z2220 107) u123 123),Z3835,(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),(R Z2538 u97 97),(R Z3962 u79 79),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1801 34),(R u128 (R u126 Z3215 126) 128),Z4109⟩,⟨Z722,(R (R Z2010 u111 111) u119 119),Z3639,Z722⟩,⟨Z1069,Z2294,Z3883,Z1069⟩,⟨Z1394,(R (R Z2620 u55 55) u59 59),Z3983,Z1394⟩⟩⟩,⟨⟨⟨Z194,Z1490,(R (R Z2747 u119 119) u125 125),(R Z4018 u23 23)⟩,⟨(R u107 Z542 107),Z1877,Z3341,Z4148⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2102 107),Z3735,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1260,Z2362,Z3921,Z1260⟩⟩,⟨⟨Z244,(R u126 Z1545 126),Z2922,Z4042⟩,⟨Z621,(R u34 Z1906 34),Z3493,Z621⟩,⟨Z917,(R u98 Z2152 98),Z3791,Z917⟩,⟨(R u18 Z1297 18),Z2453,Z3944,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z1742 98),Z2981,Z4079⟩,⟨(R Z665 u79 79),Z1958,Z3589,(R Z665 u79 79)⟩,⟨Z1023,Z2235,Z3849,Z1023⟩,⟨Z1355,(R u34 (R u18 Z2560 18) 34),(R Z3967 u79 79),Z1355⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1826 98),(R u128 (R u126 Z3219 126) 128),Z4125⟩,⟨(R Z748 u31 31),Z2016,Z3649,(R Z748 u31 31)⟩,⟨(R u82 Z1109 82),(R Z2302 u61 61),(R Z3896 u8 8),(R u82 Z1109 82)⟩,⟨Z1404,(R (R Z2645 u119 119) u123 123),Z3991,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1442 u96 96) u124 124),(R (R Z2699 u120 120) u124 124),(R Z3999 u112 112)⟩,⟨Z489,(R u98 Z1837 98),Z3318,(R Z4131 u124 124)⟩,⟨Z781,Z2041,Z3680,Z781⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2325 u111 111) u125 125),(R Z3902 u8 8),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1499 u95 95) u125 125),(R u56 Z2756 56),(R Z4026 u23 23)⟩,⟨Z593,Z1887,Z3422,(R Z4156 u124 124)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2117,Z3758,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩,⟨Z1271,(R u126 Z2375 126),Z3928,Z1271⟩⟩,⟨⟨Z300,(R u32 (R u24 Z1623 24) 32),(R (R Z2938 u59 59) u61 61),(R Z4048 u124 124)⟩,⟨Z632,(R u34 Z1922 34),Z3505,Z632⟩,⟨Z950,(R u107 Z2198 107),Z3826,Z950⟩,⟨(R u82 Z1316 82),Z2488,(R Z3952 u112 112),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1768 u43 43),(R Z3015 u124 124),Z4097⟩,⟨Z671,(R Z1984 u55 55),Z3614,Z671⟩,⟨Z1052,(R u107 Z2253 107),Z3863,Z1052⟩,⟨Z1375,(R u98 (R u82 Z2587 82) 98),(R Z3974 u79 79),Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1464,(R (R Z2721 u55 55) u61 61),Z4007⟩,⟨Z513,Z1854,Z3325,(R Z4136 u112 112)⟩,⟨Z790,Z2064,Z3686,Z790⟩,⟨Z1239,Z2330,(R (R Z3909 u8 8) u112 112),Z1239⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1512 32),(R Z2802 u120 120),(R Z4031 u23 23)⟩,⟨Z607,Z1894,Z3462,Z607⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z3764,(R u82 Z906 82)⟩,⟨Z1280,(R u63 Z2390 63),Z3935,Z1280⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨Z650,(R u98 Z1938 98),Z3553,Z650⟩,⟨(R Z966 u67 67),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3831,(R Z966 u67 67)⟩,⟨(R u82 Z1325 82),Z2513,Z3958,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u107 Z1789 107),(R (R Z3093 u59 59) u64 64),Z4106⟩,⟨Z719,(R Z2007 u119 119),Z3632,Z719⟩,⟨Z1063,Z2281,Z3880,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),(R (R Z3979 u79 79) u124 124),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1473 u31 31) u61 61),Z2732,(R Z4013 u124 124)⟩,⟨Z529,Z1868,Z3335,Z4142⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2091 107),Z3726,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1248,Z2344,(R (R Z3916 u8 8) u124 124),Z1248⟩⟩,⟨⟨(R u65 Z237 65),Z1534,(R u56 (R u24 Z2878 24) 56),Z4038⟩,⟨Z615,(R Z1903 u97 97),Z3488,Z615⟩,⟨(R u82 Z912 82),(R u98 Z2145 98),Z3784,(R u82 Z912 82)⟩,⟨Z1288,(R u63 Z2402 63),Z3941,Z1288⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),(R u98 Z1735 98),Z2965,Z4060⟩,⟨Z654,(R u98 Z1948 98),Z3574,Z654⟩,⟨(R u82 Z1000 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3837,(R u82 Z1000 82)⟩,⟨Z1341,(R Z2539 u97 97),(R (R Z3963 u23 23) u79 79),Z1341⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1802 34),(R u128 (R u126 Z3216 126) 128),Z4111⟩,⟨Z723,Z2011,Z3641,Z723⟩,⟨Z1070,(R Z2297 u61 61),Z3884,Z1070⟩,⟨(R u32 Z1395 32),Z2636,Z3984,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R Z4020 u23 23)⟩,⟨(R u107 Z548 107),Z1880,Z3382,(R Z4149 u124 124)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2103 107),Z3739,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1262,(R u126 Z2363 126),(R Z3922 u23 23),Z1262⟩⟩,⟨⟨Z275,(R u126 Z1546 126),Z2932,Z4043⟩,⟨Z622,(R u34 Z1910 34),Z3495,Z622⟩,⟨Z937,(R u98 Z2154 98),Z3803,Z937⟩,⟨(R u18 Z1302 18),(R Z2456 u64 64),Z3945,(R u18 Z1302 18)⟩⟩,⟨⟨(R Z403 u88 88),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2990 u62 62),Z4083⟩,⟨(R Z666 u79 79),Z1971,Z3591,(R Z666 u79 79)⟩,⟨Z1043,Z2240,Z3854,Z1043⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R Z3969 u79 79),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1827 98),(R u126 Z3222 126),Z4126⟩,⟨(R Z749 u31 31),(R u56 Z2017 56),Z3651,(R Z749 u31 31)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2311,(R (R Z3897 u8 8) u79 79),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u32 Z1407 32),(R (R Z2646 u119 119) u123 123),Z3993,(R u32 Z1407 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z1446 u96 96) u124 124),Z2700,(R Z4000 u112 112)⟩,⟨Z497,(R u98 Z1839 98),Z3319,(R Z4133 u112 112)⟩,⟨(R u32 Z783 32),Z2044,Z3682,(R u32 Z783 32)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),(R Z3904 u8 8),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),Z1500,(R (R Z2778 u22 22) u62 62),(R Z4027 u23 23)⟩,⟨Z595,Z1888,Z3424,Z4159⟩,⟨(R u82 Z901 82),(R u34 Z2119 34),Z3760,(R u82 Z901 82)⟩,⟨Z1273,(R Z2377 u112 112),Z3930,Z1273⟩⟩,⟨⟨Z315,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2946,Z4051⟩,⟨Z633,(R u98 Z1932 98),Z3519,Z633⟩,⟨Z952,(R u107 Z2200 107),Z3828,Z952⟩,⟨(R u82 Z1319 82),Z2499,Z3953,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1770 u43 43),Z3085,(R Z4099 u124 124)⟩,⟨Z694,Z1985,Z3616,Z694⟩,⟨Z1053,(R u107 Z2258 107),Z3866,Z1053⟩,⟨Z1381,Z2594,(R Z3975 u79 79),Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z4008⟩,⟨Z517,Z1855,Z3327,(R Z4138 u112 112)⟩,⟨(R u32 Z793 32),Z2070,Z3697,(R u32 Z793 32)⟩,⟨Z1241,Z2331,(R Z3911 u8 8),Z1241⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1525 u22 22) u62 62),(R u56 Z2871 56),(R (R Z4032 u23 23) u124 124)⟩,⟨Z612,Z1898,Z3463,Z612⟩,⟨(R u82 Z907 82),(R u34 Z2131 34),Z3765,(R u82 Z907 82)⟩,⟨Z1282,(R u63 Z2392 63),Z3937,Z1282⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4057⟩,⟨Z651,(R u98 Z1942 98),Z3559,Z651⟩,⟨(R Z967 u67 67),(R (R u107 Z2218 107) u111 111),Z3832,(R Z967 u67 67)⟩,⟨(R u82 Z1328 82),Z2525,(R Z3959 u124 124),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1795 u67 67) u97 97),(R (R Z3094 u59 59) u64 64),Z4107⟩,⟨Z720,(R (R Z2008 u111 111) u119 119),Z3633,Z720⟩,⟨Z1064,Z2283,Z3881,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),(R Z3981 u23 23),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z184,Z1478,Z2736,(R Z4014 u124 124)⟩,⟨(R Z536 u43 43),Z1872,Z3337,Z4143⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2093 107),Z3732,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1251,(R Z2354 u62 62),Z3918,Z1251⟩⟩,⟨⟨(R u65 Z238 65),(R u126 Z1535 126),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4040⟩,⟨Z616,(R Z1904 u97 97),Z3489,Z616⟩,⟨(R u82 Z914 82),(R u98 Z2148 98),Z3787,(R u82 Z914 82)⟩,⟨(R u18 Z1290 18),Z2446,Z3942,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z400 u88 88),(R u98 Z1736 98),Z2968,Z4062⟩,⟨Z663,(R u98 Z1950 98),Z3575,Z663⟩,⟨(R u82 Z1011 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3839,(R u82 Z1011 82)⟩,⟨Z1344,(R u34 (R u18 Z2551 18) 34),(R Z3964 u79 79),Z1344⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1810 34),(R u128 (R u126 Z3217 126) 128),(R Z4112 u124 124)⟩,⟨Z735,Z2013,Z3642,Z735⟩,⟨Z1072,(R Z2299 u61 61),Z3885,Z1072⟩,⟨(R u32 Z1400 32),(R (R Z2641 u119 119) u123 123),Z3985,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z4022 u23 23)⟩,⟨(R u107 Z554 107),Z1881,Z3384,(R Z4150 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2106 107),Z3745,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1264,Z2364,Z3923,Z1264⟩⟩,⟨⟨Z282,(R u32 (R u24 Z1617 24) 32),(R (R Z2933 u59 59) u61 61),Z4044⟩,⟨Z628,(R u34 Z1916 34),Z3496,Z628⟩,⟨(R (R Z938 u20 20) u23 23),(R u98 Z2157 98),Z3806,(R (R Z938 u20 20) u23 23)⟩,⟨(R u18 Z1303 18),(R Z2458 u64 64),Z3947,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z405 u88 88),Z1746,(R Z2991 u62 62),(R Z4085 u112 112)⟩,⟨(R Z667 u79 79),(R Z1979 u55 55),Z3596,(R Z667 u79 79)⟩,⟨(R (R Z1044 u22 22) u23 23),Z2242,Z3858,(R (R Z1044 u22 22) u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),(R Z3971 u79 79),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z455,(R u98 Z1828 98),(R u126 (R Z3228 u125 125) 126),Z4127⟩,⟨(R Z750 u31 31),(R u56 Z2019 56),Z3663,(R Z750 u31 31)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2320,(R Z3899 u8 8),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R u32 Z1413 32),Z2647,Z3994,(R u32 Z1413 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
