import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3825655849) (lf 208914457788476) (lf 9518817198302440800262)) (node (lf 792721505079361672) (lf 8486430125394151096454) (lf 3408215) (lf 792721505079361672)) (node (lf 1318945) (lf 118211594469526) (lf 95667712540696) (lf 1318945)) (node (lf 7315365933) (lf 128108608413863) (lf 12214640694) (lf 7315365933))) (node (node (lf 2617434119) (lf 33539064422427) (lf 3522841) (lf 2617434119)) (node (lf 5838675991) (lf 113813212455051) (lf 3457383) (lf 5838675991)) (node (lf 417827) (lf 14564368537) (lf 100066027552796) (lf 417827)) (node (lf 96218677297294) (lf 8855486620552901755048) (lf 13826023502) (lf 96218677297294))) (node (node (lf 5033287691) (lf 175925887434784) (lf 3309867) (lf 5033287691)) (node (lf 963870385950048390) (lf 13893157006) (lf 3219847) (lf 963870385950048390)) (node (lf 100617059377319) (lf 121510263619740) (lf 1335354) (lf 100617059377319)) (node (lf 132503030849681) (lf 7584161841) (lf 15369617486) (lf 132503030849681))) (node (node (lf 5301723147) (lf 1876169) (lf 3350935) (lf 5301723147)) (node (lf 6107127819) (lf 14832804051) (lf 10939924496) (lf 6107127819)) (node (lf 12416524425) (lf 1035953273856082082) (lf 11677417518) (lf 12416524425)) (node (lf 4094074901) (lf 136905641074869) (lf 16643981402) (lf 4094074901)))) (node (node (node (lf 1597575) (lf 3825639449) (lf 3195139) (lf 1597575)) (node (lf 1812127763) (lf 860233) (lf 3359067) (lf 1812127763)) (node (lf 2214797329) (lf 66526426882121) (lf 13087473688) (lf 2214797329)) (node (lf 26941189349415) (lf 127558852591782) (lf 136351656640566) (lf 26941189349415))) (node (node (lf 11208351879) (lf 1414162721943142426) (lf 3359007) (lf 11208351879)) (node (lf 47832446984211) (lf 6241755211) (lf 3285391) (lf 47832446984211)) (node (lf 1466531) (lf 9150562459341049888920) (lf 113260167282716) (lf 1466531)) (node (lf 3288719377) (lf 1941707) (lf 1876035) (lf 3288719377))) (node (node (lf 13624270987) (lf 614467) (lf 3162419) (lf 13624270987)) (node (lf 101715631349911) (lf 1728595) (lf 3441021) (lf 101715631349911)) (node (lf 127005875298439) (lf 778327) (lf 14362001443) (lf 127005875298439)) (node (lf 63225878454323) (lf 16175169712) (lf 14362034262) (lf 63225878454323))) (node (node (lf 96216999387275) (lf 1630279) (lf 3506497) (lf 96216999387275)) (node (lf 10470252682) (lf 16443482325) (lf 13087408144) (lf 10470252682)) (node (lf 32438747504683) (lf 893029) (lf 11677679662) (lf 32438747504683)) (node (lf 1499191) (lf 66528305946681) (lf 933989) (lf 1499191)))) (node (node (node (lf 1335443) (lf 8120639513) (lf 3326211) (lf 1335443)) (node (lf 14161207443) (lf 15638143177) (lf 3539291) (lf 14161207443)) (node (lf 2214830097) (lf 14564384981) (lf 10201374744) (lf 2214830097)) (node (lf 1360113478899417126) (lf 66528037642313) (lf 14362001466) (lf 1360113478899417126))) (node (node (lf 13356032135) (lf 499771) (lf 3522847) (lf 13356032135)) (node (lf 47832446984199) (lf 15906480331) (lf 3391859) (lf 47832446984199)) (node (lf 1482921) (lf 12765570287405265141786) (lf 15369207836) (lf 1482921)) (node (lf 3288670225) (lf 1941613) (lf 16107044931) (lf 3288670225))) (node (node (lf 112710479126669) (lf 1663171) (lf 3424567) (lf 112710479126669)) (node (lf 1269787) (lf 50033618214931) (lf 3383707) (lf 1269787)) (node (lf 3825606697) (lf 14765719712) (lf 1876003) (lf 3825606697)) (node (lf 92484965266054652776169490) (lf 63228563054643) (lf 131955757547606) (lf 92484965266054652776169490))) (node (node (lf 113811198697611) (lf 47834057990151) (lf 3195205) (lf 113811198697611)) (node (lf 8117288054694580748428) (lf 12617996332616565440534) (lf 15369109520) (lf 8117288054694580748428)) (node (lf 11745468587) (lf 1941733) (lf 11677876270) (lf 11745468587)) (node (lf 1396146124410372118) (lf 1693419987324829752) (lf 131956831289446) (lf 1396146124410372118)))) (node (node (node (lf 1006706695) (lf 136901614297241) (lf 3514795) (lf 1006706695)) (node (lf 1237015) (lf 50033081294923) (lf 3309923) (lf 1237015)) (node (lf 10805780625) (lf 14564384921) (lf 10201481240) (lf 10805780625)) (node (lf 96218744414351) (lf 132506789404873) (lf 15435874362) (lf 96218744414351))) (node (node (lf 756688309946753158) (lf 499741) (lf 3309861) (lf 756688309946753158)) (node (lf 118209782145171) (lf 43435743043599) (lf 3424633) (lf 118209782145171)) (node (lf 1876149) (lf 6241869853) (lf 136349911810076) (lf 1876149)) (node (lf 97318524526737) (lf 16175177933) (lf 16644595832) (lf 97318524526737))) (node (node (lf 1140973575) (lf 1646787) (lf 3359035) (lf 1140973575)) (node (lf 50031738724379) (lf 963886882651390098) (lf 3506559) (lf 50031738724379)) (node (lf 12416524455) (lf 14765719712) (lf 933923) (lf 12416524455)) (node (lf 3825639475) (lf 1666395090623021106) (lf 1876058) (lf 3825639475))) (node (node (lf 97317584773263) (lf 127008023060679) (lf 3211591) (lf 97317584773263)) (node (lf 1288081172622163990) (lf 118211661586583) (lf 136349106503696) (lf 1288081172622163990)) (node (lf 4094009387) (lf 1612345848116297798) (lf 13087719478) (lf 4094009387)) (node (lf 101167352037526) (lf 136904768684216) (lf 16643981426) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 3825655833) (lf 3129438) (lf 1138823)) (node (lf 1204243) (lf 8486466154191170060422) (lf 3424599) (lf 1204243)) (node (lf 2214830105) (lf 1777753) (lf 100065759117336) (lf 2214830105)) (node (lf 7315234829) (lf 127558852821190) (lf 15369420854) (lf 7315234829))) (node (node (lf 9597689991) (lf 1414163272303001642) (lf 3244315) (lf 9597689991)) (node (lf 47832447000599) (lf 13893197963) (lf 3211625) (lf 47832447000599)) (node (lf 811043) (lf 16711885001) (lf 10469457948) (lf 811043)) (node (lf 1450033) (lf 9150634525732254580904) (lf 14362894422) (lf 1450033))) (node (node (lf 2885902347) (lf 175925887369248) (lf 3457327) (lf 2885902347)) (node (lf 1253401) (lf 113813011087502) (lf 3375485) (lf 1253401)) (node (lf 127005875314855) (lf 6376087639) (lf 1597475) (lf 127005875314855)) (node (lf 1080961228892078224) (lf 1657386792527921200) (lf 131955220676686) (lf 1080961228892078224))) (node (node (lf 3154239495) (lf 1745101) (lf 3375425) (lf 3154239495)) (node (lf 6107389979) (lf 14295916693) (lf 95667175669776) (lf 6107389979)) (node (lf 15637881001) (lf 1876069) (lf 13087653934) (lf 15637881001)) (node (lf 12416622771) (lf 134705476960436) (lf 15436914790) (lf 12416622771)))) (node (node (node (lf 1204363) (lf 8120639541) (lf 3227907) (lf 1204363)) (node (lf 5570224147) (lf 14564270279) (lf 3391835) (lf 5570224147)) (node (lf 270361) (lf 48934106505241) (lf 113259898847256) (lf 270361)) (node (lf 26941189349391) (lf 127008761233574) (lf 548922) (lf 26941189349391))) (node (node (lf 13355835527) (lf 4094124085) (lf 3408159) (lf 13355835527)) (node (lf 3691175943) (lf 7315497035) (lf 3457393) (lf 3691175943)) (node (lf 1859747) (lf 12765570287955625001034) (lf 117658213859356) (lf 1859747)) (node (lf 7583703087) (lf 15235375275) (lf 1597541) (lf 7583703087))) (node (node (lf 13624500363) (lf 680003) (lf 3277107) (lf 13624500363)) (node (lf 119307280490633) (lf 50033618231379) (lf 3473789) (lf 119307280490633)) (node (lf 8486285992611741450374) (lf 778319) (lf 14362632278) (lf 8486285992611741450374)) (node (lf 32439284424723) (lf 16175136944) (lf 14362124374) (lf 32439284424723))) (node (node (lf 113809185431691) (lf 47834058006599) (lf 3522881) (lf 113809185431691)) (node (lf 85837127663781805736280084) (lf 12617996333166656897094) (lf 113259361976336) (lf 85837127663781805736280084)) (node (lf 32438747488267) (lf 958565) (lf 15369355310) (lf 32438747488267)) (node (lf 1396146674501828646) (lf 1693419988130267224) (lf 1876082) (lf 1396146674501828646)))) (node (node (node (lf 1597587) (lf 94300641405253634983526424) (lf 3350935) (lf 1597587)) (node (lf 14161436819) (lf 15638012041) (lf 3318163) (lf 14161436819)) (node (lf 88521223381137) (lf 136903762043093) (lf 15369175064) (lf 88521223381137)) (node (lf 1360113478899417102) (lf 66528037642281) (lf 737338) (lf 1360113478899417102))) (node (node (lf 7305658333200028598407) (lf 4094124061) (lf 3178789) (lf 7305658333200028598407)) (node (lf 100615582834835) (lf 15906611405) (lf 3424627) (lf 100615582834835)) (node (lf 1876137) (lf 1810525) (lf 126454307012636) (lf 1876137)) (node (lf 7583703081) (lf 7584194637) (lf 16107724912) (lf 7583703081))) (node (node (lf 918828892453707914) (lf 1728707) (lf 3473719) (lf 918828892453707914)) (node (lf 1946378259) (lf 63227757748243) (lf 3408255) (lf 1946378259)) (node (lf 3288670217) (lf 14765719712) (lf 15435874339) (lf 3288670217)) (node (lf 92487031301390908245950482) (lf 1666395641519816786) (lf 14362230870) (lf 92487031301390908245950482))) (node (node (lf 113811198697607) (lf 98531217785703672605851654) (lf 3293509) (lf 113811198697607)) (node (lf 2214813719) (lf 119311441748167) (lf 126453501706256) (lf 2214813719)) (node (lf 11745452171) (lf 2007269) (lf 136351119769646) (lf 11745452171)) (node (lf 828762948696850582) (lf 136905574121688) (lf 15435972710) (lf 828762948696850582)))) (node (node (node (lf 1543626759) (lf 136901614280857) (lf 3547567) (lf 1543626759)) (node (lf 1677910035) (lf 50033081278475) (lf 3342691) (lf 1677910035)) (node (lf 88521156264080) (lf 136903762043081) (lf 136349643374616) (lf 88521156264080)) (node (lf 96768768688294) (lf 136904835915977) (lf 16107044922) (lf 96768768688294))) (node (node (lf 900812294652502150) (lf 4094107697) (lf 3326245) (lf 900812294652502150)) (node (lf 118209782145159) (lf 13893189830) (lf 3449251) (lf 118209782145159)) (node (lf 1026919682631073954) (lf 6241755165) (lf 12214255651) (lf 1026919682631073954)) (node (lf 132503030849709) (lf 16175177901) (lf 117661569302606) (lf 132503030849709))) (node (node (lf 3154255887) (lf 1679555) (lf 3391803) (lf 3154255887)) (node (lf 3959644179) (lf 116562394103954) (lf 3539327) (lf 3959644179)) (node (lf 15637749927) (lf 1859683) (lf 1335410) (lf 15637749927)) (node (lf 3557187605) (lf 2007157) (lf 15435874394) (lf 3557187605))) (node (node (lf 792713258540826760) (lf 127008023109831) (lf 3342667) (lf 792713258540826760)) (node (lf 1288081172622163982) (lf 118761685926086) (lf 85772107743256) (lf 1288081172622163982)) (node (lf 3020251149) (lf 1612345848116297766) (lf 113261912113206) (lf 3020251149)) (node (lf 100617260679318) (lf 208914994790492) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 8120639543) (lf 3162371) (lf 1204359)) (node (lf 1812111379) (lf 1646665) (lf 3490135) (lf 1812111379)) (node (lf 2214830097) (lf 66526426882133) (lf 10201022488) (lf 2214830097)) (node (lf 11879686315) (lf 127558852821158) (lf 131953610063926) (lf 11879686315))) (node (node (lf 13355786375) (lf 1414163272303001626) (lf 3391773) (lf 13355786375)) (node (lf 3691175955) (lf 1679437) (lf 3244397) (lf 3691175955)) (node (lf 1368227) (lf 14564270233) (lf 10469531676) (lf 1368227)) (node (lf 3288719405) (lf 9150666052578913616040) (lf 737347) (lf 3288719405))) (node (node (lf 5033517067) (lf 175925618933792) (lf 3522863) (lf 5033517067)) (node (lf 84628054252200188107210772) (lf 7583948817) (lf 3391869) (lf 84628054252200188107210772)) (node (lf 100617059360903) (lf 778331) (lf 1597603) (lf 100617059360903)) (node (lf 1466419) (lf 16175169768) (lf 13825359950) (lf 1466419))) (node (node (lf 5301723143) (lf 1876173) (lf 3408193) (lf 5301723143)) (node (lf 85232590957988797898440714) (lf 14832836821) (lf 100065222246416) (lf 85232590957988797898440714)) (node (lf 15637749897) (lf 827491) (lf 113261375242286) (lf 15637749897)) (node (lf 16443154611) (lf 2039929) (lf 16107044965) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 3825541145) (lf 3260675) (lf 1335435)) (node (lf 3422773267) (lf 15638012103) (lf 3440987) (lf 3422773267)) (node (lf 270353) (lf 66526426882073) (lf 117657945423896) (lf 270353)) (node (lf 26941189316623) (lf 1908841) (lf 1597498) (lf 26941189316623))) (node (node (lf 11208417415) (lf 4094124077) (lf 3440927) (lf 11208417415)) (node (lf 5838659591) (lf 7315628109) (lf 3482023) (lf 5838659591)) (node (lf 10773348927599370633250) (lf 12765570287955625000986) (lf 10469720092) (lf 10773348927599370633250)) (node (lf 3288702993) (lf 1663147) (lf 1876163) (lf 3288702993))) (node (node (lf 86321394720907) (lf 811075) (lf 3359031) (lf 86321394720907)) (node (lf 101715631349897) (lf 63228026200147) (lf 3539325) (lf 101715631349897)) (node (lf 8486322021408760414342) (lf 14832836769) (lf 737315) (lf 8486322021408760414342)) (node (lf 63225878470707) (lf 132506990739632) (lf 15369683030) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 56630687899719) (lf 3547567) (lf 113809185431687)) (node (lf 85837127663781805736280076) (lf 12617996333166656897046) (lf 117657408552976) (lf 85837127663781805736280076)) (node (lf 10994466657705893576714) (lf 1876195) (lf 126455514972206) (lf 10994466657705893576714)) (node (lf 1396146674501828630) (lf 1693419988130267192) (lf 16643981413) (lf 1396146674501828630)))) (node (node (node (lf 873787397950750854) (lf 136901614297269) (lf 3449251) (lf 873787397950750854)) (node (lf 7748434236364146507923) (lf 1044953874296258696) (lf 3514795) (lf 7748434236364146507923)) (node (lf 10805813401) (lf 14564384969) (lf 126454038577176) (lf 10805813401)) (node (lf 1360113478899384334) (lf 108807456308923179341512744) (lf 827450) (lf 1360113478899384334))) (node (node (lf 84122371432583) (lf 499765) (lf 3195173) (lf 84122371432583)) (node (lf 100615582834823) (lf 14832738445) (lf 3252619) (lf 100615582834823)) (node (lf 1482925) (lf 6241869909) (lf 131951865233436) (lf 1482925)) (node (lf 7583703057) (lf 7584194605) (lf 933955) (lf 7583703057))) (node (node (lf 1171471) (lf 1859779) (lf 3522871) (lf 1171471)) (node (lf 3959660571) (lf 118211795902611) (lf 3441023) (lf 3959660571)) (node (lf 7046832169) (lf 1802400) (lf 15436374118) (lf 7046832169)) (node (lf 100617462112403) (lf 1666395641519816754) (lf 136353804124246) (lf 100617462112403))) (node (node (lf 783705509597364358) (lf 118211393167559) (lf 3342661) (lf 783705509597364358)) (node (lf 2214780943) (lf 119311441748119) (lf 131951059927056) (lf 2214780943)) (node (lf 783720904639398026) (lf 1892455) (lf 12214288438) (lf 783720904639398026)) (node (lf 101167352135846) (lf 136905574121656) (lf 16107061360) (lf 101167352135846)))) (node (node (node (lf 2617368583) (lf 833265998702641304) (lf 3383707) (lf 2617368583)) (node (lf 1677910023) (lf 12175202411205714526218) (lf 3359079) (lf 1677910023)) (node (lf 319523) (lf 136903762043033) (lf 10940022812) (lf 319523)) (node (lf 96768768688270) (lf 136905372803273) (lf 933946) (lf 96768768688270))) (node (node (lf 1812062219) (lf 4094107681) (lf 3162411) (lf 1812062219)) (node (lf 819738705199775878) (lf 113813011087502) (lf 3539321) (lf 819738705199775878)) (node (lf 1368103) (lf 14832803997) (lf 12215148598) (lf 1368103)) (node (lf 97318524493969) (lf 1974385) (lf 13825163342) (lf 97318524493969))) (node (node (lf 5301739535) (lf 1679561) (lf 3506491) (lf 5301739535)) (node (lf 6107127827) (lf 6241853525) (lf 83572547584016) (lf 6107127827)) (node (lf 12416589993) (lf 13060754226330580041762) (lf 16643981347) (lf 12416589993)) (node (lf 4094107701) (lf 8121131123) (lf 16107044954) (lf 4094107701))) (node (node (lf 792721505079378060) (lf 118211393151111) (lf 3211601) (lf 792721505079378060)) (node (lf 1288081172622131214) (lf 118761685926038) (lf 10200834072) (lf 1288081172622131214)) (node (lf 4094042157) (lf 1612345848116068390) (lf 117659958689846) (lf 4094042157)) (node (lf 1515577) (lf 208914994790460) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1335431) (lf 66524279136281) (lf 3187075) (lf 1335431)) (node (lf 3422724115) (lf 5973286983) (lf 3539287) (lf 3422724115)) (node (lf 270365) (lf 48934106603545) (lf 10201096216) (lf 270365)) (node (lf 1433647) (lf 1044962122311188646) (lf 12214747190) (lf 1433647))) (node (node (lf 10134610055) (lf 1414163272302936090) (lf 3522845) (lf 10134610055)) (node (lf 5838659603) (lf 630859) (lf 3309933) (lf 5838659603)) (node (lf 1400995) (lf 16711884953) (lf 13087506460) (lf 1400995)) (node (lf 3288719401) (lf 15906660555) (lf 1597530) (lf 3288719401))) (node (node (lf 11476787339) (lf 581699) (lf 3211569) (lf 11476787339)) (node (lf 84628054252200188107210760) (lf 1513271052682756168) (lf 3416479) (lf 84628054252200188107210760)) (node (lf 127005875364007) (lf 6376054863) (lf 13825064995) (lf 127005875364007)) (node (lf 32439284441139) (lf 132506990739632) (lf 136353267253326) (lf 32439284441139))) (node (node (lf 5301985295) (lf 1026937276964864194) (lf 3440961) (lf 5301985295)) (node (lf 10470252690) (lf 16443449557) (lf 9664151568) (lf 10470252690)) (node (lf 1400875) (lf 860261) (lf 117659421818926) (lf 1400875)) (node (lf 16443187381) (lf 66528306077753) (lf 16108003440) (lf 16443187381)))) (node (node (node (lf 1597579) (lf 8120639529) (lf 3293443) (lf 1597579)) (node (lf 12013723795) (lf 13490512009) (lf 3490139) (lf 12013723795)) (node (lf 2214830105) (lf 66526426767385) (lf 10201284632) (lf 2214830105)) (node (lf 25841409253391) (lf 66528037642343) (lf 13825065018) (lf 25841409253391))) (node (node (lf 13355901063) (lf 4094124061) (lf 3490079) (lf 13355901063)) (node (lf 5838921751) (lf 14832738507) (lf 3359091) (lf 5838921751)) (node (lf 1417385) (lf 12765570287955624935450) (lf 10469810204) (lf 1417385)) (node (lf 7583703085) (lf 129757540335786) (lf 15436636262) (lf 7583703085))) (node (node (lf 112709673787531) (lf 1630403) (lf 3408183) (lf 112709673787531)) (node (lf 7969714099905612644488) (lf 63228026216531) (lf 3359103) (lf 7969714099905612644488)) (node (lf 3825541159) (lf 1802456) (lf 1335386) (lf 3825541159)) (node (lf 63225878437907) (lf 64329148424243) (lf 126458199326806) (lf 63225878437907))) (node (node (lf 113811198713999) (lf 56630687948871) (lf 3178821) (lf 113811198713999)) (node (lf 121506572181645) (lf 12617996333166656798742) (lf 9664413712) (lf 121506572181645)) (node (lf 10994520700901422022666) (lf 1908965) (lf 131953073193006) (lf 10994520700901422022666)) (node (lf 1396146674501730326) (lf 1693419988130136120) (lf 16644874360) (lf 1396146674501730326)))) (node (node (node (lf 1105927) (lf 136901614297257) (lf 3482023) (lf 1105927)) (node (lf 86321931657363) (lf 1663051) (lf 3162467) (lf 86321931657363)) (node (lf 10805813393) (lf 16711885015) (lf 131951596797976) (lf 10805813393)) (node (lf 97318524510351) (lf 136905372803303) (lf 1876026) (lf 97318524510351))) (node (node (lf 110511187435657) (lf 499757) (lf 3227941) (lf 110511187435657)) (node (lf 118209782161559) (lf 1695823) (lf 3375481) (lf 118209782161559)) (node (lf 1876141) (lf 6241869901) (lf 10469916700) (lf 1876141)) (node (lf 91882494582086001678942224) (lf 13429734148748914294828) (lf 1597554) (lf 91882494582086001678942224))) (node (node (lf 1140973579) (lf 11953940565911115726914) (lf 3211577) (lf 1140973579)) (node (lf 6107144219) (lf 117661972979906) (lf 3473791) (lf 6107144219)) (node (lf 7046897705) (lf 1769632) (lf 16107044899) (lf 7046897705)) (node (lf 98968060313746) (lf 1666395641519685682) (lf 827482) (lf 98968060313746))) (node (node (lf 88520417992841) (lf 127007486189767) (lf 3162439) (lf 88520417992841)) (node (lf 1812127759) (lf 119311441649815) (lf 9664610320) (lf 1812127759)) (node (lf 3288703019) (lf 57731273252903) (lf 12214362166) (lf 3288703019)) (node (lf 101167352135830) (lf 136905573990584) (lf 136355548954736) (lf 101167352135830)))) (node (node (node (lf 4764852231) (lf 33539064487963) (lf 3375385) (lf 4764852231)) (node (lf 3691192343) (lf 13893214411) (lf 3424615) (lf 3691192343)) (node (lf 352291) (lf 16711885013) (lf 95667980976156) (lf 352291)) (node (lf 96768768655502) (lf 136905372803241) (lf 16643981370) (lf 96768768655502))) (node (node (lf 2885804043) (lf 175925887434800) (lf 3244331) (lf 2885804043)) (node (lf 963853893275631750) (lf 13893189774) (lf 3187075) (lf 963853893275631750)) (node (lf 56628540203047) (lf 14832738461) (lf 475171) (lf 56628540203047)) (node (lf 132503030849705) (lf 62129722695729) (lf 13825253454) (lf 132503030849705))) (node (node (lf 3154239499) (lf 1745097) (lf 3522875) (lf 3154239499)) (node (lf 3959644171) (lf 14564368595) (lf 85771570872336) (lf 3959644171)) (node (lf 15637815465) (lf 13060808269526108487714) (lf 16644333688) (lf 15637815465)) (node (lf 7852204085) (lf 66528306159669) (lf 933978) (lf 7852204085))) (node (node (lf 792721505079378056) (lf 127007486173319) (lf 3359063) (lf 792721505079378056)) (node (lf 1288081172219478030) (lf 118761685827734) (lf 10939990040) (lf 1288081172219478030)) (node (lf 7315267629) (lf 1612345298024710182) (lf 12214550582) (lf 7315267629)) (node (lf 3825655861) (lf 208914994659388) (lf 3825655861) (lf 3825655861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17ee0da81ab09c5 0xdee08e812306f5 0x10a224ec4d10939 0x17f6231842989a2) (w 0x134423145ff81f2 0x180e07180f88c03 0xafa302c04700e9 0x106c235460780de)) (q (w 0x91420c846888d7 0x12ec25c4469885e 0xb02233c4670973 0x6d41224609804e) (w 0x18361c783ea8c17 0x107620e84cf0805 0x1162307c4d1099d 0x124c21c445989a2))) (q (q (w 0x184612b812d08e6 0x12da309c4170941 0x1856201860f8c1e 0x9a415d46178c1a) (w 0x186e13d82ba8c33 0x10c230ec15b0749 0x4fc0c844318836 0x188626c84028c3f)) (q (w 0x14d2311c42f0832 0x9a41604625845e 0x904117852c8c4f 0x18ae07180fa8c53) (w 0x74c21984bf0891 0xa8415d41d3825a 0x1126118823e8543 0xe12316c45908c5)))) (q (q (q (w 0xc9c1ab462f828e 0x105620a84508c63 0x114626284c708c9 0x134424446338486) (w 0x116e263845a8913 0x153c00a46358856 0x1224261454f8b4e 0x16342a080148c6f)) (q (w 0x135626a84028a83 0x39a31cc4170885 0x1132073c0e90016 0x119c1f740e989a2) (w 0x3a60748462889b 0x12ec241463b83de 0x11fa31ec42d0907 0x1054216447f89a2))) (q (q (w 0x15e429e8014882b 0x110c25684d6885b 0x1112221c1950806 0x51c0fd44458836) (w 0x14f626384c4895b 0xfda20cc419085d 0x130421a442f863a 0x4ea22bc12d08ae)) (q (w 0x95a2a5c5cd0a96 0x104c21d463f88de 0x94c1804413825a 0x116c227443b849e) (w 0x190e263848a8c83 0x9ec16044818902 0x191e03882c08c8b 0x1d2324c3490acd))))) (q (q (q (q (w 0x192e16082bb0092 0x99a326c24f0505 0xd5415d8251055e 0xd241a285c88c9f) (w 0x194e0a381a08ca3 0x100c1218601099d 0x1672300c239099f 0x147a32ac537045e)) (q (w 0x9541c546578472 0xd142f04659849e 0x19761c7837c8cb7 0x84a234c46901f9) (w 0xbf2109c5ed08ae 0x4940a5445785aa 0x197e0f281d68297 0x19862cc80d50a65))) (q (q (w 0x3f226cc49509b1 0xdcc1fa46638c46 0xa441e5466586de 0x12ae20b84aa8ccf) (w 0xf2a334c27f0581 0x6a4122466b871a 0x12ce25d84b28cdb 0xf22257c4d1095d)) (q (w 0xec41e344d18762 0x93c12882ba8cdf 0x114622882408ce3 0x113e25884c7089d) (w 0xb02339c4b707e1 0x18b41124675805e 0x12fc20246778482 0x4b400084330cf3)))) (q (q (q (w 0x12c626384b08cf7 0x7ca33ec1a30791 0x101400041f3838a 0xf741eb4405880e) (w 0x80c102851a880f 0x106e20d845e8cff 0xd8222fc3dd07fd 0x114a1b0c12b06da)) (q (w 0xe3c3394417882e 0x190632081ea88a7 0x1282339c2750575 0x7341124417882e) (w 0x1a0620d82228943 0x13d21ccc3990789 0x6ac341c56f0352 0x17ec3414685830e))) (q (q (w 0xb7c170834e8d07 0x127e25d849e8d0f 0x70a25dc2e504cd 0x57c1d141c3826a) (w 0x99a0afc3c50792 0xc021d1c311062a 0xc8c133468984fa 0x19f61d8867c8d17)) (q (w 0xf8a346c2e104cd 0x1a3e1f983f903ce 0x105e1be841703dd 0xfcc1fb81630741) (w 0x7dc0ac814a8d23 0x13fc00a414b83f6 0xc5c1ab44ff8a12 0x433c846e8d27)))))) (q (q (q (q (q (w 0x72c33d446f84ae 0xdcc34741c7838e 0x68c1e6467987e6 0xd2405080f8879b) (w 0x1a5e263842a8d2b 0xf74201860f07dd 0x1a6632184d28c1f 0x90234dc31705f9)) (q (w 0x1134120469d8472 0x94147803a889b 0xe5c1e5402582c2 0xa3e34b848a82c3) (w 0x122e071832f0c06 0xb2e16882cb08dd 0x1a5e192832104cd 0xfc4335c1a30cd5))) (q (q (w 0x1a2a34fc211048a 0x35407c468b863e 0x137408284fa8d43 0x1a8e13d8300820b) (w 0xa74208846108f5 0x188c07c429d8002 0x1a9620a81ec88f7 0x3f2353c05d0cc5)) (q (w 0x1212354c2ed0c7a 0x180a26cc40309b2 0x134c20146238c46 0x131626284c709a7) (w 0x11d412b46ab87f6 0x121624a848488eb 0x136a356c11906ad 0x100c11486af8836)))) (q (q (q (w 0x115623684548453 0x1ac620181ed09b6 0x1ace17d802f05f9 0xae15f802b0575) (w 0xb0a35ac2330449 0x4041aa402f805e 0x1ae622a81f08d6f 0x1ace359828105f5)) (q (w 0xa0e15d802b0505 0xd3a35dc3170d21 0x2bc07c46bd862e 0x1b06159834e8d7f) (w 0xde2361c1190a01 0x50c1c246c5871e 0xe0c30e838a8d8f 0x1b261cb83f28c3b))) (q (q (w 0xa0a365c2970505 0x1b3e13386cd853e 0x7da368c15b0741 0x45c27146d3816a) (w 0xbbc05085008dab 0xcba36bc303064e 0x1b541ac46d981c6 0xccc19c851f058a)) (q (w 0x11ce23982568dab 0x43e108810f0481 0x1aca26bc4d70805 0x125424746db862e) (w 0x12563578402891f 0x15b62b686170add 0x892357c3110d65 0x1a641964495892a))))) (q (q (q (q (w 0xb941ab46998806 0x9ec17d46dd86aa 0x1b861cb83c48dbf 0xd82371c05d01f5) (w 0x4a40eb436184aa 0xb6612982d883af 0xb6a1f1c37307c5 0x49c0ba42db84a6)) (q (w 0xb5e12982d682eb 0xa020a6c1250299 0xdbc1d04281849e 0xe961b783a48743) (w 0x5b232fc1290cbd 0xd9c1ca416d823e 0x5be08f816e872b 0xeda0e8c12103a1))) (q (q (w 0x91c13943b786d2 0x9ce091835c848f 0x180a1aec12306bd 0x4840e9435f868a) (w 0x84e2ae821283a7 0xa72301c33d069d 0x92c165429d8492 0x193e12e864e8597)) (q (w 0x236bc3490dad 0x1044000440f881e 0x102620480008823 0x2205c40b0001) (w 0x10cc0964001881a 0x10ce21a812c881b 0x4b221ac4370259 0x11c412b412d8872)))) (q (q (q (w 0x100e26d840284af 0x1082212c4c70849 0x11b4213442188da 0x10de25f8496884f) (w 0x10f221cc4bf08ed 0x1304204443d897e 0x10ce26084328813 0x102a12bc4c104ad)) (q (w 0x12d421a440b896a 0x62548000886b 0x11ca207c493081d 0x1184208446d8926) (w 0x49609280148823 0x52095c12b0029 0x4a400a4127824e 0x11862aa80148253))) (q (q (w 0x52238c55b0029 0x157c00a44738a3a 0x56270801488ef 0x4ea003c0070275) (w 0x4409d400d801a 0x4ee2a2813a8023 0xd72139c24d04e5 0xd94139424d849a)) (q (w 0x9361b2824c84e7 0x4ea095c2550255 0x16bc230413b8b5a 0x11862db847086bb) (w 0x11da238c52708e5 0x13a400a44738b72 0x11de1a486be802b 0x193a245c3450915))))))) (q (q (q (q (q (q (w 0xc14236449384ca 0x36435a44978612 0xff411d83ec8953 0x12ac29e84b70786) (w 0x12d626b84d3083a 0x45428080e30d29 0x1a0c12144bf8202 0xccc1aa44c18462)) (q (w 0x136e1a28568898f 0x147a270c22f0481 0xccc19f832d01b2 0x149e108869c8a3b) (w 0x9122a2c2b30791 0x2440a545558422 0x1074231455b800a 0x16b623582428abf))) (q (q (w 0x1364327c0a105d9 0x1afe11b84128d6b 0x90a372c297057d 0xcba373c5fb0cae) (w 0xce406c84010c6e 0x9ac23746e98466 0x45c1aa426b84e2 0x912375c33f08df)) (q (w 0x5440e946ed8abe 0x91423383f08ddf 0xf140d1838d0de3 0x68c2d646f38792) (w 0x16b61d883c90922 0xcb237ac46b0481 0x8cc06c83ff0c6e 0x12a41e7832c8def)))) (q (q (q (w 0x116c32183cf87fe 0x8cc20e84d30986 0x1be62b084a981b2 0xcf4199851f0ae2) (w 0x158c2b582670ad2 0xd3c37dc569068a 0x8e431983fe8dfb 0x1402319c3dd0672)) (q (w 0x133408c846b0a4e 0x8e431983ff0bf6 0x149e08083dd0672 0xc3405081090d51) (w 0x1ad618186b48dff 0xe52327c47f0c9d 0x1bfa1cac4330946 0x42434a44a380ba))) (q (q (w 0x192618886488dff 0x184237bc3390ded 0x12da308c3b50766 0xb3c1ee83ef0c9e) (w 0x8c422643ef8422 0xfbc2b4464f8422 0xc4419085670a02 0x15ac13386fd0606)) (q (w 0xc462b885730ac6 0x99c1888649069d 0xc4637d85630ad6 0xbf21f7c0a10cc5) (w 0x12fc28f46498592 0x7f41ed83f6897f 0xce406c83ce8df7 0xc4418f86fc879f))))) (q (q (q (q (w 0xc462b1856b04ce 0x1bf606b83390659 0x14022adc0930ab5 0x40408a85fb0aaa) (w 0x138c25185008aab 0x1552251c117022a 0x147c2358555822e 0x18ca293c5270806)) (q (w 0xf2428f85fb8346 0x15bc1a782b3067e 0xc441ab81010a4e 0x149e2b885730ad2) (w 0x1582319c4b30919 0xf742b382cf0dee 0x84430747018ae2 0xcfc380851e8e07))) (q (q (w 0x1402380c31106aa 0x1c04381c3190e06 0x15a418185710ae6 0x4f41c247018a4e) (w 0xbec04882da8e0b 0x12941db470785fe 0x1c261ad83d4894b 0x1c22385c0b705fd)) (q (w 0xa341c24709838a 0x118c122470d8716 0xd4618183508e1f 0xf5c196821f07fd) (w 0x134c25986430a7a 0x128c1aa833309aa 0x15a416786f70a3e 0x159c2b9857107ba)))) (q (q (q (w 0x8c4267421f8ac2 0x147c32b810e8947 0x147c08886e6821f 0x43c361411189c6) (w 0x1c0a087c5550222 0x87c1a781118606 0xd5a2aac5730ae2 0x1c1a32bc701062a)) (q (w 0x19ba361c25f04f2 0xfb41fd81a3071a 0x11ac25c853d048a 0x84420184d509a6) (w 0x97c1a081150a02 0x4041a6852704ba 0x15c41ee821f0cae 0xd5a293c3330ae6))) (q (q (w 0x100c088846b021e 0x15c42aa85270ade 0xd3a087c21f0ae6 0x264324421f862a) (w 0x155613983d28a4f 0x10fe21a843f02d9 0x7ec0fc81e303ad 0x195e1dc83c48c93)) (q (w 0xb4e16980a705e1 0xc4e18d831304cd 0x1b24337c2e90d1d 0xe7434746e7872e) (w 0x8c412046f784be 0x1c0e11882428e03 0xf4a029c05300f5 0x11a203dc4d50966)))))) (q (q (q (q (q (w 0xccc1a7471180ba 0x158428e834e8e27 0x1bdc1888621091e 0x15c4167810f0ad6) (w 0x98c188451d8ad2 0x12a425f471584be 0x1b5420c83570ac2 0x15a428e856f0c42)) (q (w 0x1416d44bf8ae2 0x158c1cb86db0502 0x1af228ec28d0e2a 0x1bac260456f855e) (w 0x118c2b084a90a3e 0xd5c0808571083a 0xc4438982b70a3a 0x1c1c2b5868f051a))) (q (q (w 0x43c25f85670e2a 0x4c41f144a98ad2 0x1ad428044bf8742 0xc5c2b382cf064e) (w 0x15a42b884a9021e 0x12a614f82ba821f 0xcb21e7c233079d 0x9ec1c144c181e6)) (q (w 0xaec14582828a3b 0x1b561f083f68d6b 0x6de0db8433088d 0x10ce13e860905fd) (w 0x111e12f82750e0d 0x104e0d781b30825 0x74a304c0af01f9 0xabc25d41d383b2)))) (q (q (q (w 0x1c5e15182be8db7 0xd7a366c25d0d99 0x38c1964719815e 0x1a36157868c8e37) (w 0x7421f8c61507e1 0x9fc1c441d18896 0x24436f444b8292 0x187230ac27b05fe)) (q (w 0xbb238ec3830522 0xb3c175471f859e 0xfbe1f785668e43 0x140416080550216) (w 0xc4434b83a30516 0x43c2b283570dd6 0x1c8e08b85630ad6 0x15b2226c3dd0899))) (q (q (w 0x8441ee827b0de6 0x140418185730652 0xa2c18882b10ae2 0x159438a82bf0582) (w 0x136436b456d821e 0x9a42b683170ace 0x136608785650582 0x15b605082cf0d51)) (q (w 0x159c18b81110ae5 0x1542b883030ada 0x454280856909b2 0x4461a783550202) (w 0x1402229c41d08a5 0x1541d1869707de 0xc441ab828b0582 0x43c2b28111067e))))) (q (q (q (q (w 0x140408485630ad6 0x158c2b583570d2e 0x44419f872309c6 0xcac24082f089b3) (w 0x28424585608657 0xb0414b82750ace 0xc440878565057e 0x10cc325448b8a02)) (q (w 0x122c02a83ef04ea 0x4041a681150a02 0xcfc188856909b2 0x43c2b281110666) (w 0xce437c410f8e46 0x43e087851f0ad2 0x15c2088c0790c09 0xba4133410f821e))) (q (q (w 0xc4620d822684eb 0xfbe13382b30789 0x492245c2e707c5 0xbfa26cc02d0122) (w 0x10f40b744e384fa 0x8442c4416f881a 0x14060b3819c887b 0xe4e1c883930c21)) (q (w 0x147e10582350481 0x8d412081df07fd 0x6940d3840c83bf 0x374070840e834b) (w 0xcfc19e8266834f 0x9022b0c34f067b 0x181a2b1c22b0412 0x342164565853e)))) (q (q (q (w 0x10b600385830022 0xb0a2b4c1bb0339 0xb7c16c456b80e2 0x181632b868a8ae7) (w 0xbae198848105d5 0x1a5a216c5830859 0xe3c37844818dd6 0x56c0a646a98356)) (q (w 0x35c1a280fa82b7 0x19be33783f28daf 0x12fe34784bf0d21 0x1a3e17d84d905fd) (w 0x4a231dc63b0489 0xa2c14046f1811e 0x19ea379c30105fa 0x51c0fc46f982f2))) (q (q (w 0x49c09281a08e2b 0x14e09a80528e47 0xbfa31dc2030c75 0x9f613e868905be) (w 0xe2a320c6410449 0x7341eb472584f6 0x7ae0e681ea87af 0xdb41b7851d0bc5)) (q (w 0xa4414682fe8e4f 0x1bee37d83fe8e53 0xe1233ec67d0485 0x11f4163472b872e) (w 0xa34326425784ae 0x11f61ce83c4858f 0xb162c782c509cd 0x1936033805b09d5)))))))) (q (q (q (q (q (q (q (w 0x110a396c0670cc5 0x2bc1764443827e 0x163c06a85288e5f 0x166c06a85348e63) (w 0x8c434084028e67 0x3400384608d03 0x9fc01947358bd6 0x1cde17082d88067)) (q (w 0xb2a39cc3a306ad 0xd0214cc29b0532 0xd42165c25d04be 0xf1c2c243518666) (w 0x9c016819e8e77 0x1cf61b083ae805b 0xfd41fb82910da1 0x97c36883f88523))) (q (q (w 0x1b4614883e305ce 0xf0a39fc10106ad 0xf1a3a0c1ab071e 0x6fc1e54743872e) (w 0x1c1c00282808e8b 0xc34282474785b6 0x24c0eb47498b3e 0x7940fa474b83ca)) (q (w 0xbec14686b28e9b 0x1d46023819a8e9f 0x7e40fa808f03ad 0x1d463a8819e83af) (w 0xb023a9c69706ad 0xcfc3a942c7858e 0x1d5e033857a8eab 0x1b6a26cc25309b1)))) (q (q (q (w 0x94c34646db84a2 0x1b661a286d88d1b 0x1c7a397c3490e5d 0x5c42b4471f8686) (w 0x1bf61a286fc8ad3 0x18aa371c34b0dc5 0x98437b4759868a 0xb4e1a482d284c3)) (q (w 0x124a1a4c3490c11 0x1994148449384c6 0x18261b486108523 0xcaa175c34305d5) (w 0xd9c1c9432b8686 0x15b61a2856c8727 0x111a308c3430e41 0x51432446f78636))) (q (q (w 0xc41c0815a8e43 0x56e137837c8063 0x672126c49b0499 0xdc41e3437d875a) (w 0xa0417f438186de 0x12e02582be8503 0xe961c2870d0749 0x5d2386c6db06a9)) (q (w 0x7940fb475b830a 0x44391475d87ea 0x3400884728ebf 0x174a3b0c5ef000e) (w 0x5c40cd476387ba 0x1bf431b83fe8ecb 0xee149803a8c6f 0xf4a149c0b703ed))))) (q (q (q (q (w 0xf742f543d3859e 0xf7439a47678bde 0x1c006801108e6 0x4409547358ece) (w 0x1da61b68007001a 0x4921d2c1470749 0xf742c4476b8022 0x1dbe17484be8edb)) (q (w 0x93c15d47718d7a 0x65c15f46b58d6a 0x10ec14584ba832f 0x7da21dc2fd0602) (w 0x51c0fa44bb8172 0x12e023804a8ee7 0xff2262c4c508bd 0x122c1fc44d189a2))) (q (q (w 0xc241f5448b87ea 0x7b2184c6090726 0xd142874775839a 0x4400381268eef) (w 0x7560ea81f48ef3 0x1d643bdc0d50a59 0xdc41e2477d81f6 0x38c3bd477f86de)) (q (w 0x2bc04f850c8ef7 0x105e09f84168f03 0x16423c1c0d70a45 0x15f23c2c5050142) (w 0x1e1e3c085030142 0x34008800706b9 0x6ac121435d8bc6 0x80c08582408bc7)))) (q (q (q (w 0x72e0e581f08f13 0xfca1ebc2cf07ad 0x14521f9c37306de 0x814376478b8216) (w 0x8e419c86368ddb 0x38c02d80fa8c6f 0x68c08087028f1b 0xa3414583cb06ae)) (q (w 0x10a4315428d8576 0xa342e484630ca2 0xd5c08082bf00aa 0x168c13382bb0516) (w 0x129c1db428d8b9a 0x8d611a86be876f 0xf9e1e183e707f9 0x672253c06d0cd1))) (q (q (w 0x37c202462b82e6 0x19a61cb83f481bf 0x129235fc32707ed 0x19f42004435886a) (w 0xc461888402894b 0x168c141825f0519 0x130c0d184d08507 0x12062408356851b)) (q (w 0x43408384ed0a56 0x14342d185cd0202 0x38c24a44d18216 0x174c0e685c90ca2) (w 0x15f62c882310afa 0x3ec11380550a01 0x19f605584048a03 0xf2a3c7c69706b1)))))) (q (q (q (q (q (w 0x73424a439d873a 0x1e4e0d584a28f23 0xf2433382b304cd 0x36e06d80de8ccf) (w 0x29433e40df881a 0x19f63458356814b 0x1e5e1aa8795867e 0x4b413983df07a9)) (q (w 0x17c20743df8932 0x5a40c8479980c6 0x1e6e172866682d3 0x1e7610a82170a95) (w 0x89c111808d03a5 0x1d4401686f0811b 0xb60a3871503ea 0x74e14881e50da1))) (q (q (w 0x133a0b1c1630d8d 0x38c28041e58356 0x120428642918b92 0x13b412081170422) (w 0x128c20e81b508c6 0x164411885a30b9a 0xab40bf84348a03 0x174c3b184c507fa)) (q (w 0x130c28f8241041e 0xef4251841d08c6 0x164411885490b96 0x13141a886168a93) (w 0x14342e987630232 0x118c34e84ed0422 0x128c20e852b036a 0x8c42a485d10a02)))) (q (q (q (w 0xd462ea85cf0b22 0x9040d181fd0059 0xd442af82310e06 0x19442be85910b46) (w 0xa3425143518ace 0x1d8c3c985d1083a 0xd442ea85910462 0x199c1ab428d8ca2)) (q (w 0xd4608c83550dba 0x1b341e483a90505 0x68c14842838b46 0x100c25184310836) (w 0xa4632885910462 0x10c42dd80670eb1 0x68c20185c90506 0xa442b385910946))) (q (q (w 0x1e741dd86e08507 0xa0c1cb860507f2 0x15f414685a30b9a 0x140608b87968507) (w 0x168c2e6878d09da 0x11642e483cf0a56 0x174c232853d0912 0x6ac38184630852)) (q (w 0x159c14185d1051a 0xa0e32885910522 0xd4a146c14103ad 0x4641aa42918d16) (w 0xa0e2688282879f 0x39222cc2cf080d 0x43a072c40b0846 0x15409e818d033e))))) (q (q (q (q (w 0x1a9423b418d8346 0x7fc206440b815e 0x18403280e48847 0x13b603981a081cb) (w 0x672286c2cf0df9 0x10f428141b98372 0x19c07e443d8cfe 0x5040cf452b8142)) (q (w 0x343bc4141837a 0xaa414e41bd8276 0x11e623c8246853b 0x152627c820509c9) (w 0xfe2092c12503e9 0x50c0eb41f583fa 0x10640c587588287 0x8c431084a30622))) (q (q (w 0xd9c1f5455f81c6 0xe5c1fc456786d6 0x1724057857e8b23 0x172620c86d68b47) (w 0x173612a824f0705 0x2d403681490065 0x4a40924033806a 0x4a60d586ec824b)) (q (w 0x1d820a4c26f06fd 0x1c7a1bfc42d040a 0x6f2260c2cf0982 0x19c2c74185830a) (w 0x142c3988694837b 0x1c7c31e835e8b9f 0x175603582c08ba3 0x16c27780e309cd)))) (q (q (q (w 0x1f2333c0fd01f2 0x1b0c30e467f809a 0xdd413d87270e3a 0x50e09881428d4b) (w 0x1daa17fc27b05fd 0x1b1e006813b000e 0x35e29180d70b25 0x1b46350835f0a59)) (q (w 0x1b3201dc1650075 0x8543ae416584b6 0x10d61b4843484b7 0x14aa240c1130901) (w 0x4840e34347868e 0x14ae1a5872c838f 0x13020e9c66503a5 0xe043cd43438686))) (q (q (w 0xd5c36e83288703 0x164c19c85228653 0x40c08484de8983 0x10643be4105820a) (w 0x40e846cd8c42 0x74606a86948003 0x1b5e0a386590059 0x1cf2378c0710e2d)) (q (w 0x130422f4197832e 0xa36098828c88bf 0x1c7611980d50449 0x1922034c0690c55) (w 0x1c5a315c1fb0126 0x84428c464980d6 0x163c31185bc8e2f 0xa5c31382ea8e5b))))))) (q (q (q (q (q (q (w 0xb7c14042eb857e 0xf6212fc2db04be 0x1bca090c1210246 0xd2c2de425f84be) (w 0x42c2854281868a 0xd2e1a285da85bf 0x9f400282db0d11 0x9f632880bb0502)) (q (w 0x153a1ecc3450bb1 0xd142ee45db868a 0x1a2617b82ba8c4f 0xfca379c3450bbd) (w 0x12ac3a04751862e 0x111a265c3fb0996 0x1dc435d4741862a 0x93c17d46bb862e))) (q (q (w 0x8cc294475d84a6 0xc0405c85da8ec3 0xa04328827d0542 0x3c00985da8543) (w 0x194417984a88603 0x8c427342f38502 0x11360fe844d0c16 0x113430386a909b5)) (q (w 0x4f40fc829f03fa 0xa8413482f70cba 0x12dc235849d05e6 0x4041ee83eb097a) (w 0x194418183a306aa 0xc0437983d90502 0xa861a5838f04fa 0xbce0d1819d0d05)))) (q (q (q (w 0xa8631382a1069d 0x202082c1050899 0x9408286070eb6 0x11c32e813d03f2) (w 0x9a439e846b093a 0xafc34484bd096e 0x124c19f82b3056a 0xd341d186db07d6)) (q (w 0xf741c783030632 0x18ac0cc873c804b 0x99c05c855b0d82 0x1a3417082db057e) (w 0x136c1d884ca808f 0x12c15186f10e7a 0x11c17e80b90bb6 0xa84199802507ba))) (q (q (w 0x1bcc3a0827d0602 0xd2c140862707b2 0x1aec32d40258ca2 0xa041ec8741004a) (w 0x4441e440258ca2 0xe8c1dc815e820b 0x19440128317062a 0x9613e830107b2)) (q (w 0x2dc2ed86490235 0x158402382fd0172 0x941ab834f0e82 0x9f432883d90602) (w 0x4ac39240258502 0x11e13d86150d1e 0x12402384a90745 0x186c13d82c104a2))))) (q (q (q (q (w 0x941ba827d0e4e 0x50a012c2810ca2 0x11441fe411182c6 0x941a2857e8257) (w 0x94414f83a28287 0x93c1dc83a282c7 0x58c30d82bb02be 0x11a0ccc34f062a)) (q (w 0x95415181630866 0x139a13dc6a50c36 0x12f4235864f0c16 0x15941aa81010c1a) (w 0xe8c32e813f09b6 0x81c1808269093a 0x1ddc01582bb096e 0xc0c18c81630c1a))) (q (q (w 0xa040a183d90ca2 0x9f61a285928057 0x9ec1a5802b069d 0xa0432881990c4e) (w 0x1bcc32d83dd07b2 0x66610281428057 0xae32886bd0055 0x11a150c0090601)) (q (w 0x11e219861b0546 0xabc159861b02bd 0x11543ba827c85ef 0x2641d883fb099a) (w 0x11c21d819902be 0xbdc13383a305c2 0xf740a186510666 0x196c01583d90542)))) (q (q (q (w 0x27c0f642f78502 0x1ddc25e820708aa 0x194418183190c1a 0x149c20343018286) (w 0x12dc22a84af03da 0xc040cc83ed097a 0x50c328827d039a 0x189c1a5838f07ba)) (q (w 0xbdc32d83d904f6 0x1bcc32882810e82 0x9ee3b786908333 0xacc1d7804b02e9) (w 0xf8c1338135055e 0x4141d7404b85d2 0x41615782b3057e 0xbec04c8269082d))) (q (q (w 0x41413382e105fa 0x136c02583f703fa 0xd2c21983570286 0xe34140804706c2) (w 0x19440cc83170cde 0x12e01583d90542 0xabc15981970791 0x1bc0e08052820b)) (q (w 0xec005811b043a 0xbf41fb80c9017a 0x41413382e105d2 0x94337839f0096) (w 0xf642b0802b06ae 0xa0421982a1008e 0x9ec3288199062e 0xf64140802b008e)))))) (q (q (q (q (q (w 0x66432883170542 0x66418b8281088e 0x87433240258ca2 0x1072015c1390266) (w 0x118c120403b804a 0x14e01284a28097 0x2f6086810709bd 0x188c331805d09dd)) (q (w 0x27c28940c9804a 0x32439641058b06 0x9438d40c9804a 0x27c1018710826b) (w 0x45c28284e7036a 0x50e0128101022a 0x14b20bac0250c41 0x42c27d4199820e))) (q (q (w 0x1e2404f85fe843b 0xacc0af427d804a 0xa8610c82928503 0x872157c11706ad) (w 0x38c112421d820e 0xbde01284ce8567 0x1aba180c31906ad 0x844287431585c2)) (q (w 0xd2e08686e2868b 0x13521b0c05d09cd 0x9437643af804a 0xf8e083853087b3) (w 0x1d1a1fdc0250d31 0x19da18ac6b3062a 0x1c540fd81fd038a 0x9407c41fb828e)))) (q (q (q (w 0x3f601280fc81f3 0x3fa07dc02501f5 0x9419740ff804a 0xcb6012832c865f) (w 0xbc2177c02505dd 0x9417642f1804a 0xcc6012833085db 0x11a220bc0250cc5)) (q (w 0x94300441d804a 0x10ee012860e8867 0x1ac2223c0250d41 0x9425a444d804a) (w 0x100e012840288a3 0x135a234c02509a5 0x941144493804a 0x11ee012847a8453))) (q (q (w 0x43a24ec0250dd1 0x94340410f804a 0x1ee012807a8947 0x1aaa257c0250c2d) (w 0x943be44b5804a 0x131601284c4897b 0x1e4a24ac0250929 0x9422144cb804a)) (q (w 0x636012818c8887 0x1a9a188c0250621 0x942af44cf804a 0x4a6012812889a7) (w 0x1e420f2c02503c9 0x9422944d5804a 0x135e01286cc88a7 0x199a26dc0250da1))))) (q (q (q (q (w 0x941f84527804a 0x96012862287e3 0xbba2adc5c902e9 0x18f417842ef890a) (w 0xa6014814c8abf 0x53607c835f0f05 0x15161a785450681 0x43a2b2c4810a6d)) (q (w 0x9040fe81a3005a 0xd5a016c2430bc6 0x115a2e4c3550702 0x2ec27144578172) (w 0x176e39483a089c7 0x3ea2f1c1b509ed 0x1d3433445ff81aa 0x2c05f4601842a))) (q (q (w 0x53c37c400b8006 0x64c04480430042 0x111407e80fb032a 0x1d0a010c1dd0862) (w 0x8412140898776 0x3e205fc46b048a 0x21604d80c5010a 0x3fc0a7c4310805)) (q (w 0x100401d84c28777 0x183e3aa83548c17 0x13da30ac6ad09ed 0x41c2b24617821a) (w 0x185e30b85b70bd6 0x1462310c1670621 0xe2a311c6170216 0xb3c1fd438b828e)))) (q (q (q (w 0x18f616783308c4f 0x1b22147c28f0661 0x1d7a327c3970c0a 0x15a4003c00d000e) (w 0x99c3708164801b 0xe5c2e6416588fa 0x173608583468ad3 0xcb2320c1cd0c81)) (q (w 0x3dc178432d8c66 0x38c14787588c67 0x194601d870e851f 0xbc232dc055082d) (w 0x5342c94663859e 0x42c31d44db89b6 0x42c13e463b813e 0x9b6136837884fb))) (q (q (w 0xbb618680a105d9 0x6e21bcc48502e9 0x42c34a41b982e2 0x19a624282f08ccf) (w 0x194233bc1070a51 0x19c07f46818356 0x3fc15c82f08d07 0x1bd420142b98662)) (q (w 0x674014819a8d13 0x1a3619286ac8053 0x183a0aac1550729 0xec25b4395822a) (w 0x1a3e0a780fa8c1f 0x1cbc3ba83e907ad 0x120c2488455015e 0xf5e167848d0966))))))))) (q (q (q (q (q (q (q (q (w 0xfa623184b70d3d 0x123606c822f0621 0xbbe13782ef02e9 0x640be81e10cf5) (w 0x91404280c502a6 0x182a00cc0fd018e 0xf7425a40858462 0xb0414586da818b)) (q (w 0xc5c18a40c7857e 0x33401c41538d7a 0xb040ac80770046 0xd5c1fc82950712) (w 0x8e191839b04ee 0x14d201cc10709c1 0x4343284077820e 0x6600c8240819b))) (q (q (w 0xd5a0acc1070865 0x31e1aa806f018e 0x1c320bec2050b3d 0x66431441e1864a) (w 0x7841ab428b8b26 0x1494297802083c3 0x8e42228195023a 0x8620182f70ca2)) (q (w 0x66430b834309a1 0x5d432184850042 0x41c29c402188d2 0xc641818020852b) (w 0x68c02a810f0666 0xf3c1ab8481018e 0x166a010c1e1057e 0x100a063c5dd01c6)))) (q (q (q (w 0x73411441e18d72 0x6460d58190864b 0x1c021c4c6350e39 0x592074c77501d2) (w 0x37c07d41658772 0x2ac0ff8201045a 0x105c32882f70862 0x8ac20644338806)) (q (w 0x124607b80a5044a 0x11ec22680db0845 0x100c20d81c70922 0x8b4100806100ca) (w 0x118c12182450866 0x27c01241c78076 0x10ce0a385868847 0x1246101809f0839))) (q (q (w 0xa42270c099082d 0xa4619e86eb022e 0x149608087970439 0xd62297c26f0cc5) (w 0x53c2ff460b8202 0x53c3ac461780aa 0x7dc0e284948c53 0x19c42d046638132)) (q (w 0x86419383f88cf7 0x1a662b485b28d23 0xb0a018c0310795 0x111a161c24f04a2) (w 0x34407843898712 0x198e331847a8d3f 0x192a1cfc39f0e89 0x40c0e8464b8baa))))) (q (q (q (q (w 0x7462b4864e8207 0x1242010c1190041 0x1dfc0af44918216 0x193e3ae86b282bf) (w 0x1d3a337c3f30cdd 0x97414046a18eba 0x1e09d80068503 0xbf209dc11f087d)) (q (w 0xd9c0aa40938126 0xe001864a82ab 0x9ea21fc3f3097d 0x1d7418a427b87e6) (w 0x9961328280862b 0x1912047c08f0125 0x284287409380aa 0x12fe10186888503))) (q (q (w 0x192e287809f0afd 0x1a9628282110b3d 0x1a9e2de80e30b1d 0x3ea014c1710051) (w 0x15d2354c4bd01ae 0x8142fb417d82fa 0x38c18846ab8b0a 0x1abe10287008d5b)) (q (w 0x148a358c0670b85 0x57a359c2310472 0x9d41a7415f843e 0x195c0e886050046) (w 0xb941f741d1872e 0x77c0bf840c843f 0x90c12081510802 0xb960bb813a84eb)))) (q (q (q (w 0xfbe11282230086 0xd5c1e7868d0db5 0x1bac39c468d8c0e 0xe5c10f86e68d73) (w 0x404318821c843f 0x1b0610c86be8d77 0x11ac34e81fd07ed 0x1dec06b46cd8806)) (q (w 0x1b4608684e481af 0x2fa36dc10d09dd 0x16c434284f5021a 0x1bba370c5570bca) (w 0x90c0bd808703b6 0x11ac07680eb0482 0x84427d4087884e 0x6940b4840c81d7))) (q (q (w 0x72a0b4c1ff0402 0x98c0b240a98152 0x5ee08684f482cb 0x137427484f10729) (w 0x72e05e810b021a 0x4d616783d70269 0x2fa0edc0e30661 0x16d427b805b80b6)) (q (w 0x16e0d4805a84c7 0x172a1ebc21108a5 0xd942eb85e907a6 0x116427c43d386d6) (w 0x9c33a442789de 0x1166085851a88a7 0x199a278c05b0805 0x155c2b181a501b6)))))) (q (q (q (q (q (w 0xbdc28b85b10bca 0x696201846b03ca 0x16c617486c10235 0x1a2c36e834f0ac2) (w 0xdbc25484a704ce 0x2413f844b0736 0x197c10c86d284ff 0xe6e00282190d7e)) (q (w 0x1c04225c5fd06bd 0x28418185d0894f 0xfcc2ec85eb0216 0x1c822e5c5970a26) (w 0x14042934005800a 0x5d423d841901ae 0x141d6802e8ba3 0xbe039814509da))) (q (q (w 0xec418f87130109 0x68c1ce83c90d9e 0x241188703034a 0x11ac0ba8419002e) (w 0xa0c2e5827f0806 0x1ce017810f0736 0x2403987850ba1 0x43c1cd82830b96)) (q (w 0xa0c2e58525005e 0x138a017c39b0012 0x1cfa017c02f062e 0x21610e80738632) (w 0x71420380d70659 0x6940738094834b 0x66404082cf0196 0xc9c15a82d7052a)))) (q (q (q (w 0x40439f86970642 0x84059808509a2 0x2f410e83e30026 0x8741e786230666) (w 0x41c2384085817a 0xd4010807e812b 0x1d4a01ac00900da 0x1ac010807d009e)) (q (w 0x21401a8095001e 0xf8c05e821d0202 0x123c1a18622809f 0xd5c1818175090a) (w 0xde438f406d8202 0xd5c181852d010b 0x148405786230202 0x70a065c529009e))) (q (q (w 0x7641ef40e78262 0x14e435984c48263 0x6d40298522834b 0x131c080811909be) (w 0x1c4c0d241c3834a 0x70c075843b0606 0x1da439540eb8a72 0x16406d41a58d8e)) (q (w 0x1ae202cc0fd01f2 0x45c2f140db822e 0x37e2b180de8387 0x6c4371809d0b3a) (w 0x45c27b84cf035a 0x4042f485b50ab2 0x100c23581750832 0x17cc05082ee835b))))) (q (q (q (q (w 0x1af40b083030ba6 0x8442fc8519069e 0xccc0d685370d3a 0x11ac0d181010bea) (w 0x2320b0c5190806 0x134c2ce408d8476 0x146408585710bbe 0x6c611c8564835b)) (q (w 0x17ac336868909ee 0x118c0d685710b6e 0x13da13fc6230076 0x6ac0d485f506a2) (w 0x15c42db85eb0346 0x19fc2304295835a 0x171404180350042 0x2fc02a80670f32))) (q (q (w 0x4b429b811504c6 0xa5417b82370472 0x15642fc820f0416 0x16dc2f585e90b6a) (w 0x9fc20181ad0ae2 0x17ac0d840358c46 0xbdc13181ad0b6e 0x100c2b885e90ab2)) (q (w 0x6a430a40838c46 0xd419385710106 0x841c04035835a 0x20e08c83cf06ae) (w 0x161a068c0d108f5 0x7f410281ad8dae 0xd402986890346 0x6720d8c59d0462)))) (q (q (q (w 0x35411980350c42 0x14a119c59d0a6e 0x8cc08082638346 0x14dc08086170b3a) (w 0xc416042338b3a 0x8c41884031833e 0x7de10c81f684ff 0xa5616880a70571)) (q (w 0x9fe0b3827f0b39 0x16720f1c1e30959 0x81415ac6230e02 0x68c31180528573) (w 0x81c0d642d78b3a 0x17e41c683f103fa 0xc6418b85190796 0xd42e982d70606))) (q (q (w 0x8cc1ab41ad869e 0xe04361833d040f 0x174c2db85eb035a 0x6c42fc41ad85ae) (w 0x188c1ab82d7862e 0x1b0c2b0431f8ba6 0x17ac18f834d0466 0xd4a18fc5d30b6e)) (q (w 0xd4a190c31f0466 0x188c2ce80530386 0xc8418f81ad0bea 0x6b631185d305ae) (w 0x6c62fc86230361 0xb5e2ef86230845 0x161c18fc2310059 0x16dc01d846305ae))))))) (q (q (q (q (q (q (w 0x6c419385190c46 0x158410342d78b3a 0xb5c12e85b70bd6 0x8cc0e18052840f) (w 0x38c21486fe85af 0x1c0c27b851908c6 0x8cc0e18117022a 0x1a2c1ab859d0c46)) (q (w 0x6b42ef85b70bd6 0x6c60d885f5040e 0x6c42db82330b91 0x6c62ce862304c6) (w 0x188c2ef844b0e05 0x14640d680a10b3a 0x16dc2f581b1072a 0x9f4219819a835b))) (q (q (w 0x16dc1ca851904fe 0xd40d681a30462 0x6b60d8859d0bd6 0x16740d680e30bbd) (w 0x6c6029859c835b 0xcf432a41c38c46 0x1294103c5b70bd6 0x1672131c6230666)) (q (w 0x9f62fa862305ae 0x9fe01d84630571 0xd5c15cc1150465 0x17e41018519064e) (w 0xec23182b504fe 0x1a5c1f4851884ff 0x188c2db85eb0606 0x17e41eb8518856b)))) (q (q (q (w 0x16dc2f5868b0d2e 0xb5e18181ad0be6 0x36424680870449 0x188c2f4859d0caa) (w 0x14dc13f84030836 0x1a24118859c810f 0x5842e243218c46 0xec415884010d6a)) (q (w 0x6b40d1823b0792 0x130c1908327077a 0x17ac34583170076 0x6c41aa827d0b6e) (w 0xae428c41618c46 0x9f4181862307d2 0xec0b085f906aa 0xad412e820682c3))) (q (q (w 0x188c2fc803b05ee 0x16dc0b083810346 0xc8c10382f6835b 0x16dc1c081a3035a) (w 0x177a0d6c1610c46 0x17d416b833f010e 0x21e0b08333035a 0x8cc38083950e2d)) (q (w 0x188c2db85eb0b3a 0x21c1ab803b08c6 0x118c13182610bf2 0x21c1a7803b0986) (w 0x1543ac85de810f 0x1c040468167033a 0x68c0d781b30b3a 0x188c01a85e90386))))) (q (q (q (q (w 0xec23181750832 0x21c2fa84030836 0xf74257403584fe 0x145418180350a36) (w 0xee40af4087862e 0xc5c043851704ca 0x21e28985090746 0xd41ee860f07d5)) (q (w 0xe3418b851b0606 0x144c28483a30cae 0xb3421b8554811b 0xf740c08393081a) (w 0xcd411a847482bf 0x13f40ee815f018a 0xebc25985110a0e 0x4c20afc39102ae))) (q (q (w 0xcd41da839308da 0x13f40af83ff07fa 0x130c1ee85110a0e 0x55c1d784b30076) (w 0x12dc1f5850f0722 0xd41ee843b0076 0x14241d182a50606 0x146c04383750a26)) (q (w 0x21e0468517062e 0x127406c85ad065d 0x1372046c2310672 0x21c1a740d98352) (w 0x55e08084c68263 0x8c428d84c50069 0x21c1a783330a0a 0x586130831482bf)))) (q (q (q (w 0x4c60af80870262 0x15bc15f80790235 0x1b3203cc2670a8a 0xd5c080834f05d2) (w 0xcf427d8079010e 0x4c41a7835704c2 0x21c284851302be 0xbec170870680f3)) (q (w 0xec40624131869e 0x57e08085fa818b 0x146c0af80c50791 0x13ec28780350dce) (w 0xccc0988279067a 0x1e4289834f06ae 0x1dca03cc509010e 0x35427d4087838a))) (q (q (w 0x6d426e866301b6 0x145c28485130486 0x43402940c580f2 0x3142814131836a) (w 0xe406a81fd09aa 0x137406d84fb043a 0x8c401d84630262 0x1e428b85090a26)) (q (w 0x1c0201cc505006a 0x1e619982310df6 0x62411140c5869e 0x15ea0afc1cd03d6) (w 0xe20c0c4e500ba 0x1d2c17e409f813e 0x6a618b864e833b 0x1e020d6c25304b2)))))) (q (q (q (q (q (w 0x1dc17b409f813e 0xf9a0d8c59b0c4a 0x8fc105820f0c12 0x1b20e1c4750826) (w 0x66426883cf0666 0x2f410e81010602 0x7ae033868e80db 0x7ac2de84d30b1d)) (q (w 0x8ce08684f2840f 0x137211ac17f0869 0x1ea11dc10d0216 0x89203dc2cf07ba) (w 0x12d211fc0e30462 0xcc212ec3370766 0xa52131c0e10536 0x7fc1f7426581ba))) (q (q (w 0x1d9213cc151039a 0x63c0f0427d8376 0x166a0c7c325039a 0xc740ce41e18c4a) (w 0x86421782a1016e 0x9fe34382da833b 0x10f214ac1cd0899 0x1624181843b0632)) (q (w 0xc9c3c342a1862e 0x121438f857e854b 0x15f418182b182ea 0xa8615082a50542) (w 0x68c1df83b10e75 0xe3411c815907fa 0x12dc1f584c30a42 0xa842c4876d0076)))) (q (q (q (w 0x160c1ca41598606 0x10ec21e81590af2 0xac20acc30307ca 0xc5c193857d0f0e) (w 0x56618181590b12 0x1202150c1070a41 0xa8615085790b06 0x1e3a077c0ef06b1)) (q (w 0xa9601b833d00a2 0x33a150c2a10da1 0x146028869701de 0x33e150810b0a05) (w 0x1a54070843d0031 0x160406180a1061a 0x162406785770a76 0xec20f84630a06))) (q (q (w 0x15fc2be81750832 0x45c24080db0f2e 0xd5a061c5790b06 0x4c42ba40ef82b2) (w 0x1614077811709ca 0xa8636c857481df 0xa82158c57f052e 0x15d2150c175091e)) (q (w 0x60606781810c52 0x15f402a83070ad9 0xadc33982bf04ae 0xac415082a70302) (w 0x15dc2c08175091e 0xa1428183bd019e 0xd3c199833d0afe 0x5642bc8583022a))))) (q (q (q (q (w 0x5641ab80ef0186 0x1132077c0350187 0xeea0c0c1cd040a 0xa24136418f831e) (w 0x1b240f381a484af 0x6fe0df81bb0b22 0x5d20f3c2050481 0x1a74298426d8cd2)) (q (w 0x4561ab8101022a 0x179c1b8836f0799 0xd7c2cb42858356 0x8c42cb42898852) (w 0x28414484630482 0x144c0fe854b0216 0xdcc36086650ea2 0x4e409b81330bb2))) (q (q (w 0x70c14386c48513 0xcdc25782cd07a2 0xa5c39a8331065e 0x15441b883630e7a) (w 0x4cc09b835d0b52 0x1dfc2f385ef0272 0x14f432183af093e 0x118c24984ab08d2)) (q (w 0xd424a81c90076 0x38c118831102ce 0x70e14485d90b2e 0xdb403387050329) (w 0x18cc31e428986de 0xafc14b8035059e 0x4f4134819500aa 0x14741c283830a96)))) (q (q (q (w 0x190c31c82890b82 0xebc23484930906 0x70c317810f050a 0x4e4099836f06da) (w 0x19020cac5d9026e 0x165c01a823101c6 0x19941bf41c38bb2 0x4dc099813903fa)) (q (w 0xac19383f2850b 0x160c14281c28057 0x1d9c1f641c3832a 0x9a41c3835d06ee) (w 0xdb409c82cf05e2 0x17bc1b781370266 0xd424184b9027a 0x4dc2a580af0bb2))) (q (q (w 0xa141d781330272 0x70c0ca85830056 0x41418c81148057 0xa14015803b08c6) (w 0x6341dd402b832a 0xac2cb80e30892 0x118c0e182850bb2 0x12015c1950076)) (q (w 0x1cfc20b40bb8176 0x41602a82f50132 0xaf208ac1a30839 0x4540cd4105820a) (w 0x49c03a812503fa 0xb0402a804909b2 0x24412980990476 0x41405b82f509c6)))))))) (q (q (q (q (q (q (q (w 0x1d632d82c08093 0x24404c84ff0216 0x41605b82f509c6 0x12208ac6810b35) (w 0x11ea024c1050baa 0x26403a410581ae 0x8ec2b982ae80eb 0x52093c091043a)) (q (w 0x49c05a80950902 0x2441298075021a 0x182a03ac02b0092 0x1d204ac5730e6e) (w 0x53c29341278546 0x3c2099c56b021e 0x4cc089804d01a2 0xb641718127020a))) (q (q (w 0x2c04a80990e6e 0x2e048804900ea 0xa0c13482c904d9 0x2e00582f90132) (w 0x2c04884530181 0x40414785408017 0xaec2a782970e72 0x2c17c82c90952)) (q (w 0x94c048802700aa 0x2c17c82c10056 0x12417c80028093 0xbe402486470016) (w 0xac2b040038016 0x12601580da8017 0x1872026c02b04cd 0xac34540758056)))) (q (q (q (w 0x4601580108123 0xc4a04ac02b0dcd 0xac30240c18056 0x36e015848081a3) (w 0x1e5a078c02b0f29 0xac0b141058056 0x49e015833c8227 0x1a006c02b0019)) (q (w 0xac1ca40078056 0x8601580208267 0x140209bc02b0309 0xac14841398056) (w 0x58e01581d0829f 0x5920c2c02b0d19 0xac10f41658056 0x66e01581a4832b))) (q (q (w 0x19f2041c02b0105 0xac15241a58056 0x14601580508387 0xbfa015c02b037d) (w 0x1c0a001c6df0006 0x6fe118870104f2 0x746125824903b5 0xa0b7c17902dd)) (q (w 0x123c0e84179862e 0x7462c585a502ea 0x3ea089c1130c35 0x902070c06101c2) (w 0x16ea0edc0f90bfa 0x33210fc50b0cce 0x12411d40cd836a 0x4bc0144049843a))))) (q (q (q (q (w 0x4be08585088053 0x47409181490aa5 0x5260e8826a8247 0x3e20eac1d503ad) (w 0xeda0f6c1ed082a 0xaac0208183081e 0x3b4200808b0036 0x14f407c86fd065e)) (q (w 0x11942148489084a 0x1060e8833908c6 0xc4420c818b0bfd 0x14d42cd81750362) (w 0x52a045c07703c2 0x2bc1c440ed830e 0x1460e180508297 0x8403f81c300f9))) (q (q (w 0x10c4210801880fb 0x15b4243805708d6 0x125a00cc1d10e3e 0x744207407f83a2) (w 0x61e0e884108307 0x10120d8c1d10c7d 0x74420441c383a2 0x69e0e881a683c3)) (q (w 0x29211dc1d10611 0x74407240a583a2 0x2fe0e880be81cb 0x13c20e3c1d1038d) (w 0x74402d424983a2 0x37e0e880de80b7 0x162000c1d10001 0x10a407d405983a2)))) (q (q (q (w 0x54e0d6815283a3 0x64a00cc1090031 0x111407d82430442 0x5d4201841908d6) (w 0x6b606a83108213 0x40405e81850439 0x2bc2af8476817b 0x49e0938358830b)) (q (w 0x141210ec1470c01 0x1372110c58f0b9a 0x9c00240a18142 0x9bc16980e4804f) (w 0x69c2c940e58a5e 0x3e41068237025a 0x14c2ca853f0a0a 0x10c417b865103ba))) (q (q (w 0x67c0d180170806 0x9c00280b50132 0x38c2874017828a 0x42c28282310622) (w 0x2d40d08167002e 0x160a28027000a 0x103200bc7330115 0x10c1124027814a)) (q (w 0x36c28b40438446 0x16cc03b817b0216 0x22e322828280ef 0x31c2cd81cd0816) (w 0x4ee01f813a816b 0x1c520a2c3330c4d 0x18b40f3416783c6 0x194000417b8942)))))) (q (q (q (q (q (w 0x10640708417004a 0x174314400182ea 0x77605f8402834f 0xf94262833901d5) (w 0x3ae075853483c7 0x67c0d0815d026d 0x6863bd84d482bb 0x520f3c1070a45)) (q (w 0x8f414a4015821a 0x1bc087420d89aa 0x1cc09780488447 0x1ce0e0810e8093) (w 0x7ba0e0c10d0a91 0x6ac0ee41ef8406 0x6c421c824683bb 0x6ee0dd810e8363))) (q (q (w 0xa640c3824d04ad 0x8f61cf810e844b 0x13d2088c1110749 0x69e2ee859b034e) (w 0x90e27781310b25 0x116c01d8463037d 0x78423c41bf88d2 0x15fc286852083c3)) (q (w 0x132c0df424781de 0x3cc0a283588497 0x404308826d0606 0x3ce1678175090a) (w 0x17b20a2c15d0e29 0x59c0a2415d8ace 0x26402a8145828e 0x5d420c847b01f6)))) (q (q (q (w 0x8dc187815482cf 0x1a24328843b07da 0x12dc29f85050d4a 0x5562cf83dd0076) (w 0x55409986b308bd 0x11a4235853d0a3e 0xdd42c6859f0806 0x8c42504237877a)) (q (w 0x1604172424d8b12 0x1ab434481c902a2 0x1acc15982f70342 0x3ba12bc46908b6) (w 0x38c0f582570d5e 0x18a4030803b08c6 0x116c0878145049a 0x11a40f5809900aa))) (q (q (w 0x8dc07180250c52 0xccc181834280c3 0xd541ab8643090a 0x124268846902ea) (w 0x7ea030c0610202 0x18401a41458132 0xa2c099864a80c3 0x15fc0e68205089a)) (q (w 0x100c23585930b4e 0x4cc1a2870083f7 0x164c2d3816701ae 0x172211bc40308d6) (w 0x135c27781a3022e 0x43c0338249017e 0x169c2eb854d046e 0x143a05fc4030b26))))) (q (q (q (q (w 0x169c0cc810b0266 0x8dc05f81fa846f 0x18603085e1006a 0x129c11f81fd010d) (w 0x21e1af842b08b6 0x21a05fc23102f5 0x21e0718231028a 0x29c31e81210539)) (q (w 0x191414182cf0c4e 0x12c402a805f00c6 0x11a40128629091e 0x18f202fc0e302ea) (w 0x15432282830dca 0x59c103810e80c7 0x11a0a2c0610d4e 0x147c0aa40478226))) (q (q (w 0x35c07181330b3e 0x11ac1de837502ce 0x20c28241138806 0x167c12482ed09ce) (w 0x43c02f8175090a 0x12c41e981210226 0x11c14182cf08d2 0x17e0a280610cf6)) (q (w 0x163c2e386af0af5 0x167c0be843a8227 0x5140498628828b 0x1d22001c0030606) (w 0x1cbc38c85230266 0xb3c33d82470dfa 0x11ac08980030506 0x100c3218419090a)))) (q (q (q (w 0x18402f846902ea 0x134c043810e8007 0x1c6402a808a80bf 0x93422e84190eb2) (w 0xd2043c0e30b12 0x1acc0ed40038006 0x119c1f5408b81ae 0xf140d1838d0e06)) (q (w 0xfaa049c3dd0792 0xe0c264838d0972 0xf741d883a707fa 0x1c0c33583ea8227) (w 0x1334264846b0972 0x8c404983b107fa 0xccc262409387ba 0x17840498303069e))) (q (q (w 0xc01a85930462 0x168409986768007 0x4cc282409385be 0xe6408982ba828b) (w 0xca4181823104ee 0x514099835708b2 0x19c402481010216 0xc0308093009e)) (q (w 0xccc09a4113806a 0x20c1aa84590a0a 0x12426881010216 0x24c0e58671046e) (w 0xc08980cf00c2 0x59c0874003806a 0x9a089c1eb00c3 0x8b4115803f0366))))))) (q (q (q (q (q (q (w 0x8a40e38629004a 0x16242fb81cd092a 0x9607185ed0aba 0x43c1ea835b0221) (w 0x3740f4852b0002 0x1c2425640018226 0x3dc0ee810f0222 0xf7428f80010132)) (q (w 0x11a423584b10226 0x163c2cf859b0806 0x17c00185950a7e 0xf741e083ec8003) (w 0x166c1ec803b096e 0x9e2cf857502fa 0x9c07180bf0b09 0x78a07bc0030002))) (q (q (w 0x3dc11884d50186 0x401380e3004a 0x2fc2bd40258006 0x9c07180250b8e) (w 0xc7a000c0030002 0x11ac2ee85930b4e 0x1abc2bf40258806 0x1784201846b004a)) (q (w 0x600180010b26 0x51c36b80e703ad 0x924066810f03fa 0x166c29f859509ce) (w 0x1bc1d58652804b 0x1aca013c6070222 0x154352811900fa 0x9c08781dd0d02)))) (q (q (q (w 0x100c235802d004a 0x166c29f85950b1a 0xc7a012c0010006 0x92013c40308d6) (w 0x169c013405f80be 0xc012805f0bba 0x2d402a8628804b 0xc2c2859b0d56)) (q (w 0x167a013c0250002 0xccc237405f810e 0x2bc0c2832b01ae 0xa5c1348283059e) (w 0x1bc30382c10c8a 0x4a408780cd09ce 0x9c02f857502fa 0x18a013c001004a))) (q (q (w 0x38c0ba8629091e 0x1772013c001004e 0x168c074405f819a 0x17c277806f0c8a) (w 0x15fc1028129021e 0x9c2c985e10bba 0x60018001004a 0x96000800300ed)) (q (w 0x1fc0c182710c21 0x99413182730932 0x123c1ee807b04ba 0x100c0ba8431090a) (w 0x165429f858f0b3e 0x9cc03d4027859e 0x3ca02fc1870936 0x99413183350292))))) (q (q (q (q (w 0x121420184310b8e 0x12c40908175091e 0x12426882cf08d2 0x4441ad807a80c7) (w 0x7c18281b080ef 0x9b404280ff050e 0xaa420184310d06 0xb3c0ba848f0662)) (q (w 0x11402f401f8c4e 0x3d405680a70326 0x1dc08781ab003e 0xf4c09082a900c6) (w 0x111424784b10662 0x100c0ba84690c4e 0x9c07182cf0006 0x402484d1004a))) (q (q (w 0x36c287401f86ea 0x169c0cc80458db6 0x4085801f00bf 0x9c071820c803f) (w 0x9e02484d1015e 0x9c2c981810bc1 0x9400f80cf015e 0x402484d106ea)) (q (w 0x20401b8074803f 0x3cc1ad805104d2 0x1ac2a0807b0166 0x141403e80330042) (w 0x4042c6859f09ce 0x86027804909a2 0xcc414b861901e5 0x13441678175091e)))) (q (q (q (w 0x7c01080e30092 0xc000810d0216 0x139c06d85048007 0x113c21340218b1a) (w 0x12426881c10eea 0x49a012c0cf039a 0xbac160830304ee 0x43c012806f0ce2)) (q (w 0x32c01080e3031e 0xb3c00180cf015e 0x41c08684d10202 0xadc00080490216) (w 0x4085805f003e 0xda41e14001806a 0x169c022400386ce 0x5b40c18440803f))) (q (q (w 0x961c5810e8043 0x9e0a381d50249 0x155a019c0ab01f9 0x77201bc11d0322) (w 0x132c358404580ce 0x17e11781ac809f 0x1452031c2930505 0x3ea035c5330266)) (q (w 0x26c06f818300ae 0x10340db8059013a 0x16bc0354059825a 0x17c09d85fe80d7) (w 0x8203ac1750832 0x5dc01f801b039e 0x17fc38e811f0316 0x5d420c805f088e)))))) (q (q (q (q (q (w 0x16200dc4030836 0x38c269822702ee 0x100c20d81750832 0x1c0402981510462) (w 0x178401d84630ac6 0x6c29c81330a36 0x15742dc859f00a6 0xfb2010c3bd0bda)) (q (w 0x12dc35286510cd6 0x8d202cc03b07ba 0x13141fe820f0676 0x1acc291868905ee) (w 0x163429f80590266 0x147c1ee84c3077a 0x16601d84630042 0xf1c21a838d06f5))) (q (q (w 0xec40bf82ad00d6 0x68c0a8801b0422 0x14c38084c507fa 0xf7428f80590462) (w 0x118c261849f0042 0xef4000803b075e 0x1661d8812a8043 0xa0c34a80e30bc1)) (q (w 0x8241f781c50976 0x100c20d859f0bda 0x11cc34481fd02a2 0x43c00281a300d2) (w 0x1254199869e80d7 0x25c0e481df00a2 0x1ac28d82130166 0x45c002806908e6)))) (q (q (q (w 0x6c0df80eb0b12 0x132c08785b90bda 0x130c231813109f2 0x1a240a881a30076) (w 0x167c02981af0462 0x1460ba84190bee 0x1974203813d03e5 0x1c2c17e82690592)) (q (w 0x4b403f8283016e 0x1a9410783b3076a 0x114428f81fd02fa 0x12dc24f84b307da) (w 0xebc1c7830308c6 0x16642cd84af0076 0x1a61ee85950a7e 0x1834096807f0505))) (q (q (w 0x145c27e85150072 0x71403f80628073 0xefc09683ef07d6 0x8c42f885530996) (w 0x10d2035c17f06d2 0x8ec03140778aae 0xfbc1bd82dd038a 0x1dc265838f0c1a)) (q (w 0x6c07580ef00d6 0x106c1d7849f096e 0x8140fe81510806 0xab41b486890416) (w 0x130c1fe817f098a 0x1441ee82310076 0xab40bf803900a6 0x82c10883fd06d2))))) (q (q (q (q (w 0x131425b84c302a2 0xf7401d80530d12 0x8402880690462 0x7f433140218002) (w 0x8601080348073 0x148a01cc0390d11 0xda41fe40518266 0x1040e8406386d6)) (q (w 0x1acc291824108c6 0x36c3c540418a7e 0x1ae2c6814480d3 0x8da03bc0d70216) (w 0x1de010807701c6 0x12426881570c4d 0x1de0108077046e 0x411985af00d1))) (q (q (w 0x1aa034c02100da 0x84036810b01c6 0xa6c056822480d7 0xebc24f812305de) (w 0x1ee02484d105a2 0xa5c03d86b50125 0xc0c1fd832f02ba 0x72c23783570666)) (q (w 0xec25b806d0202 0x1ac0248175091e 0x4010807700d2 0x84036810b003e) (w 0x860d98244803f 0x166c2c2823109a9 0x8040104069818e 0xce03280328043)))) (q (q (q (w 0x1e0dc8141000d 0x1960ca831b0129 0xa32035c31b04c1 0x1643a1406d842e) (w 0xac11881fd07b6 0xae0ac85910d92 0xc202cc1330a59 0x14bc2c7403180de)) (q (w 0x169a037c5990b26 0x28c037407781c6 0x5940d2407b8a0a 0x1fe0b9810e80fb) (w 0x43a040c171021d 0x51c0874085833e 0x1c6038810e810f 0x43a049c723021d))) (q (q (w 0x194c08740958c0e 0x26e317810e812f 0x43a04ec197021d 0xdf408740a78de2) (w 0x36006810e8157 0x43a056c27d021d 0x2f408740298052 0x2d610e810e8167)) (q (w 0x43a002c005021d 0x1c08740318062 0x1b6036810e800f 0x43a013c027021d) (w 0xac08740b78176 0x2ee02484d08057 0x110c30f803f02dd 0xf5201fc53f0b32)))))))))) (q (q (w 0x70a05ec36b06ca 0xfa054c0a90162 0x6ac0f2802103fe 0x118c2ca859b022a) (w 0x8620184450076 0xfe0f484cb00d1 0x9ec35e40218042 0x332034c3170dee)) (q (w 0x4cc27385050406 0x15f4057814d0272 0x16340f4859300d2 0x7c2cd81750832) (w 0x6d408c84e680d3 0x1acc25f82f70a0a 0xb18286 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031847),(1,202317723639856),(2,12282028078),(3,824257697587249198),(5,118760679162013),(6,8892204440823035707438),(8,98967590600851),(10,657604719695413281),(11,131951865233455),(12,19109680905700217567991042188113002513),(13,517946396029222941),(15,248),(16,8855473046520489959456),(17,136904701501641),(18,1040455772025577518),(19,69822624248208380157542446),(20,1035927981665919022),(21,5050916748230382704389428429045792),(22,96722588838731328396951584),(23,136903090692231),(24,8892262988718240047150),(25,1288072927828508679),(26,114),(27,1360219032015683619),(28,824191721117319194),(29,413),(31,8854955101777016774688),(32,47152239445502504439382042),(33,1414163272303001611),(34,4169414564054959407136),(35,127008023109826),(36,1761313),(37,226503422312480),(38,116561924391106),(39,8855364929342570496015),(40,106662896025628),(41,3959816224),(44,106662896287772),(45,15975330753636013965329),(47,3959767069),(48,1040432122323795994),(49,25502195772),(50,9187564043225978822850),(52,8855473097098226229280),(53,136905372655817),(54,136901479964718),(55,103371644007129451826987030),(56,113809051181102),(57,132503030603822),(58,247605841431583944200744599581),(59,13086711835),(60,114859759901114763456241696),(61,846820507706571117947999698999),(62,9187564033879190290592),(63,11476754478),(64,11611234350),(65,1085481322670137489),(66,96768164479022),(67,127005875298350),(68,1121528813869990061),(69,85765665325078),(70,8891740511779984506909),(71,118761685672083),(72,136903761952962),(73,7157994304219489812526),(74,113813010653230),(75,1040432130646196270),(77,1044962122311065646),(78,8707899144518214492206),(79,10200997911),(80,684626314036174864),(82,1751930493898776586),(83,13892673582),(84,7890624884941170270823672992423946),(85,111612242542638),(86,132502762340398),(88,5940360541926970548256),(89,113809922834465),(90,9187564043223428407342),(91,118209782013998),(93,704545),(94,203417369485362),(96,1121515618656944322),(98,14020966784803711442976),(99,16107044891),(100,927820692035207190),(103,12214255649),(104,1121528813937434818),(107,1277979),(108,684626311486234648),(112,1288079526508888075),(114,465525387689586840804952077866808587239439),(116,4243016880121228558358),(118,8486326530504804843567),(119,12215099446),(120,1121517816270553245),(124,157232310468630),(126,157232310435854),(129,1288077326143430681),(130,136902218088605),(132,265738769448304654),(151,13087473697),(153,13020405913),(155,98967926169768),(156,136902218064017),(165,3209999211443402309661),(167,1121506271398437009),(169,1121522765482541256),(172,119309226369078),(173,13208337187767973437478),(175,6369444173129812637842476311650351),(176,75264524637603618956697806),(177,1121528813870244034),(178,9187564033879190380738),(180,7870322672225898957079418149060642),(186,428),(188,136904701567183),(198,3288653839),(205,9187564043223227007144),(206,136903627563161),(208,702624767815409719),(210,136902889455776),(211,1080943082922958880),(212,9187514494833246453960),(219,2271877479334687806636249575604240),(221,132503030833198),(222,113253590360079),(223,4243201529355218305056),(225,1751918947952836614),(233,9187559539074112315559),(238,4169414546461900931086),(240,252563344724350982228952563718),(242,62126433886240),(243,10469457953),(246,2066283061724913549334),(247,1396146123604959254),(250,136904768684089),(251,1121496924475826326),(259,113252852039706),(271,10552501493742019657754),(272,10552465435253824503855),(273,113809185431598),(286,136905372278830),(287,172629432950834),(289,9664602202),(292,450385803542265873),(293,4243260098690631000096),(301,1121523862846480534),(303,8486470661086043586694),(304,136905372664009),(314,960756330244685100811729256480),(319,1728658),(320,83568924221463),(321,1753174),(353,13893132430),(354,113259362263098),(355,8597218683924583137414),(357,14832705692),(376,1540278906820018198),(377,1080957378722119729),(379,4026925088),(419,10551929466763308433433),(420,1288077325875019790),(421,157235464585233),(432,79170139275279),(464,1080992019110232232),(471,420),(513,432),(523,2147663886),(524,3514655),(525,3547451),(526,252227969559478286),(532,3383583),(534,819754099772031030),(535,1121530462063755417),(536,3547423),(543,9187559539076260069576),(546,3547439),(554,3547447),(555,972895731307700371),(564,416),(571,1288077325875019802),(574,136905372827849),(575,3383639),(578,3514711),(581,136904768422068),(584,30239791194126),(585,424),(586,32989308665882),(592,11585073225236054728730),(593,3959832618),(597,3481969),(601,3449203),(606,1288115259294613518),(608,10469744698),(613,62126366777376),(617,50031738871840),(618,517946946456313882),(621,157240632016918),(624,10133700622),(670,3416445),(672,80273610948666),(685,50029926785038),(692,136905372786883),(702,14362787926),(712,1121528813870317752),(728,75263786691258582496936080),(743,86445796863649464919375904),(749,8855486620552029077654),(767,1288061931168702478),(769,14497259677),(777,3481959),(786,1080949679992578107),(788,50031738748942),(789,116010759012502),(792,16711418009),(794,2580767),(795,63777781989405),(796,3481903),(797,30239791300633),(804,13892722827),(806,113259361722383),(808,3758489632),(812,15503745190),(816,126454307012635),(817,6789226010846232313882),(819,157236001456153),(823,136904768725208),(824,1695939),(828,136904768684244),(829,1597518),(834,131951059410991),(836,4026990624),(840,136904768413849),(841,16711868576),(842,1288077324331466777),(844,136904701403248),(845,136903627784342),(848,8597218685024632193230),(849,1040449725517127830),(851,13825064987),(852,157240632016910),(856,1080977167783157775),(857,1278013),(859,1802273),(861,16711385121),(862,16711909591),(863,136905573728409),(869,8486466158039527866443),(874,1121515068766748853),(880,15975961310915394396174),(881,1288072926284955665),(891,136903627759817),(896,175925820325920),(908,10551947485560669921312),(920,113260167282715),(939,927841582420713487),(940,1288079525166710798),(944,927827290380279867),(948,124806650757288),(957,10469466139),(962,117657945194519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8e41aa833304e9 0xf407280d30386 0x15f4057834908ee 0x163c01980b10d26) (w 0x121423184c300d2 0x166c0ba803b0832 0x7a429f85950b32 0x2f40df4033803e)) (q (w 0x7341d784b3007b 0x79a019c03300d3 0x2fe080858d020a 0x30e08080f10d6d) (w 0x8c426a81a100ee 0x1dc08240cb817e 0x2fc11884d50342 0xcc05fc101003e))) (q (q (w 0x1772010c0bf0042 0xd2019c4cb09a6 0x2741e440218042 0x8fa04ec3b9053e) (w 0xa2066c7190c6a 0x1cc01840298376 0x2bc20c84da8063 0x1ce3bd84a108ba)) (q (w 0x10606b80410b25 0x7b42be80990d35 0x7f402081cd00e6 0x35c17482e107ee) (w 0x984005804d0d66 0x2441a783bd03d2 0x19ec04e81a50202 0xd400f8021056e)))) (q (q (q (w 0x27c0f785048083 0x100c27384550106 0x16542cc813f0492 0x1ce15b867b0a7e) (w 0x18c0b480a503e1 0x57c08f816b0312 0x111422a841b0462 0x100c02984a30986)) (q (w 0x8403981cd0076 0x12403e40418082 0x10415b867b0202 0x10601a801f0042) (w 0x12610180a301d1 0x18e0b480a903e1 0x1ba039c06b02a5 0x7a4039857d015e))) (q (q (w 0x5d424280410042 0x73401e409f803e 0xf61d784b3013e 0x10c08f818900c5) (w 0x8c402984a30e02 0x73405e80730afa 0x115420d84b3013e 0x100c1d78463088a)) (q (w 0x7c0f4803d0076 0x8601a80410042 0x10400f863100f5 0xf601080bb0202) (w 0x121401e86b30341 0x8fc2d3404182ea 0xf40e68041020a 0x100c0ba841b090a))))) (q (q (q (q (w 0xd400f80210202 0x148a000c0010043 0x1afc09983db0c6e 0x40fe82030a0a) (w 0x3740f0403d8b1a 0x10a423f80f905e2 0x91400e805708c6 0x6431d830b0922)) (q (w 0x4cc2738505036a 0x2bc01e808b029e 0x14fc01182b706ea 0x164c167858d0b2a) (w 0x8400081790afa 0x143a00cc59b03d2 0x3340a585a700b2 0x40bc857d0092))) (q (q (w 0x640e681e90042 0x7606180b28033 0x4c12880950029 0x2600e8009001e) (w 0x3e00080cb0031 0x84007856902c5 0x29413a400f8002 0x41435984c109b6)) (q (w 0x118c261843101c2 0x163c01d84030162 0x14fc2ca859b0b26 0x1a4007c00f0002) (w 0x163412586988027 0x5600080210b56 0x54009803f001d 0x344337834e801f)))) (q (q (q (w 0x401083970ad2 0x601a80bf001e 0xda004c009003d 0x1e435e400f823e) (w 0x20417986508027 0x122c003801103fa 0xb0c04980b904b6 0x90c2ee4007805e)) (q (w 0x4602a82230c52 0x29c37b83a1000d 0x4dc10a8026800f 0x1b404b808500fe) (w 0x1a8a00ac0870cb2 0x107404c87850c56 0x662cd84e7036a 0x15d4117801b05ed))) (q (q (w 0x76403a401b8002 0x125434481770366 0x354117805f05ee 0x6e00d8034803b) (w 0x8600080ef0a42 0x68c16381f50ca1 0xafc14f80ab0122 0x840368005000e)) (q (w 0x115c21f40078586 0x7a011c3170dee 0x1443c24007800e 0x150420b855b0046) (w 0x154008858d0b26 0x7c00280a7000e 0xa02003c0090042 0x10a4008c0fd0eb2)))))) (q (q (q (q (q (w 0x86400c870108c6 0x88c038802703fa 0x1400f801500aa 0x21c32c80470506) (w 0x1600480070042 0xf84046842f0d95 0x15fc16583410436 0x8f42ba8029085a)) (q (w 0xd5c08d8521069e 0xc404e85790122 0x40778005003e 0x140158034800f) (w 0x7c00380010aea 0x30436a804c800f 0xb9c026401580d6 0xb1c23e83f507f2))) (q (q (w 0x85400a82bf0752 0x27401782c3001a 0x2c2d8804c801b 0x2440d28261069e) (w 0x1b400682230cf6 0x1415b801f013a 0x1e1420b400b800e 0x562ff84fa801b)) (q (w 0x1b40cd81bb0111 0x2c002801f016a 0x6a002c009000e 0x40778521019e) (w 0x260198004800f 0x139c005c1390d65 0x6ac201805b05ee 0x14fc2ca858d0b36)))) (q (q (q (w 0x240028019803e 0x1aec33d80c28013 0x2600f82b70012 0x3b200dc0c30d75) (w 0xc5c01780b9011e 0x1e1408b84da8043 0x19242a0802100fa 0x92421884e70106)) (q (w 0xbc29f85950806 0x7c00380090ce2 0xc5c0094005800a 0x312003c03b08c6) (w 0x118c00381650122 0x19c4234803b0a7a 0x58c002801f0012 0x6c004801f0ce2))) (q (q (w 0xb14002c01f0ce2 0x3bc00e8520800f 0x42ba85810013 0x97c16a86788027) (w 0xc5c036869b0bb6 0x1400f8013016e 0x9fc3508678803b 0x1418b84db0c06)) (q (w 0x10c400e80990172 0x7600f80130806 0x8640fb81d303f1 0xa0c03780990f0a) (w 0x860028175090a 0xe8434a86910a11 0xe2011c25900ee 0x8c09c877b0d66))))) (q (q (q (q (w 0x4c03684030862 0x8e00f801d0506 0x90c07182310071 0x7400980210046) (w 0x4e43124013803e 0x170c06381a70072 0x4c2c285b30b36 0x4e00f80050002)) (q (w 0x15d42c080090b09 0x4c01a40098002 0x193408480188027 0x7c00981390d0a) (w 0x1143b0401d800a 0x640d581e50006 0x18e400e8017001e 0x4c00284930956))) (q (q (w 0x16cc02285a0803b 0x1400e85430b56 0x8c400340138026 0xec231802d0016) (w 0x1e009801f0012 0x2400980c700c1 0x13c0ee4007800e 0x6ac00c800f0006)) (q (w 0x1c24986390956 0x4e43704003800a 0x1420186b1002e 0xe003801f0006) (w 0x1e1a380670029 0x92004c1190c61 0x16cc12a824f0996 0x4c00185790b1a)))) (q (q (q (w 0x6c00f40038002 0x18c400f400b8006 0x2c0018101025e 0x76437181b68007) (w 0x1254218817702a2 0x100c02f868905ee 0x15ec29080d5045e 0x42ba853b0b02)) (q (w 0x2e00183bd000a 0x4f40c684e103f1 0x163c0ad8598801f 0x56c3304013800a) (w 0x3c00986630e62 0x1424982f70c26 0x6741c686b30506 0x4cc00582190d22))) (q (q (w 0x6f4354400b803e 0x81a007c133000a 0x4e09980050e62 0x3c00980670979) (w 0x2c09984030862 0x140b086bc8017 0x3e00f83170006 0x3bc29081030a05)) (q (w 0x87a009c0010aea 0x3200ac0050d4e 0x284064400d86c2 0x3409c84da802f) (w 0x36005801f0f0a 0xe400b813901ad 0x34008823100ba 0x100c2188013002a))))))) (q (q (q (w 0xa0c005801f000a 0x4e406c400b801e 0x19c00383470212 0x13aa003c1750832) (w 0x16fc2e782490272 0x106411080070a8e 0xa0c00f800502ea 0x1b40568768800f)) (q (w 0x3604d80b5010e 0xc000802b0ae9 0x360018397001a 0x164421481fd0095) (w 0x14840ac822f0bfe 0x42ba80ef0eae 0x60068003000a 0x2c00180650d79))) (q (q (w 0x1a440068007003e 0xc00583970002 0x7c00d8035003e 0x13a400485088003) (w 0xa0c218834b0cce 0x7c03b81a90806 0x16842c6825304b2 0x7a002c0050002)) (w 0x400180050ad2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h32 h40 h55 h59 h61 h62 h79 h95 h96 h112 h117 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1399 32),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z405 u104 104),Z1795,Z3718,(R Z405 u104 104)⟩,⟨Z777,(R (R Z2222 u111 111) u123 123),Z3922,Z777⟩,⟨(R u18 Z1094 18),Z2630,Z4042,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1455,Z3439,(R u1 Z102 1)⟩,⟨(R u15 Z519 15),Z1882,Z3789,(R u15 Z519 15)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2262 112),Z3944,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2696,Z4080,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3524,(R u1 Z207 1)⟩,⟨(R Z564 u79 79),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3868,(R Z564 u79 79)⟩,⟨Z948,(R (R Z2380 u109 109) u126 126),(R Z3986 u93 93),Z948⟩,⟨Z1218,(R u40 Z2878 40),Z4107,Z1218⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1737 98),Z3613,(R u15 Z315 15)⟩,⟨(R u15 Z633 15),(R u98 Z2148 98),Z3899,(R u15 Z633 15)⟩,⟨(R u82 Z1010 82),(R Z2538 u121 121),(R Z4018 u93 93),(R u82 Z1010 82)⟩,⟨(R u18 Z1305 18),Z3007,(R Z4131 u109 109),(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1406 32),Z3319,(R u65 Z27 65)⟩,⟨(R u1 Z417 1),(R u40 (R u34 Z1811 34) 40),Z3733,(R u1 Z417 1)⟩,⟨(R u15 Z782 15),Z2231,Z3927,(R u15 Z782 15)⟩,⟨Z1130,(R (R Z2645 u119 119) u123 123),Z4048,Z1130⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1473 u31 31) u61 61),Z3460,(R u65 Z126 65)⟩,⟨Z528,(R u34 Z1910 34),Z3823,Z528⟩,⟨(R u82 (R u65 Z864 65) 82),Z2273,Z3949,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1190 32),(R u125 (R u117 Z2734 117) 125),Z4088,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1666 1) 34),Z3553,(R u65 Z233 65)⟩,⟨Z597,Z2064,Z3876,Z597⟩,⟨Z963,(R u63 (R u15 Z2401 15) 63),Z3995,Z963⟩,⟨Z1242,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4114 u109 109),Z1242⟩⟩,⟨⟨Z329,Z1746,Z3618,Z329⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z2160 98),Z3905,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨Z1025,(R u34 (R u18 Z2560 18) 34),(R Z4024 u109 109),Z1025⟩,⟨Z1341,Z3087,(R Z4147 u121 121),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1413 32),Z3327,(R u65 Z31 65)⟩,⟨(R u65 Z447 65),(R u98 Z1839 98),Z3741,(R u65 Z447 65)⟩,⟨(R u32 Z791 32),(R u112 Z2250 112),Z3932,(R u32 Z791 32)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2664,(R Z4054 u93 93),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R u62 (R u32 Z1504 32) 62),Z3467,(R u65 Z130 65)⟩,⟨Z532,(R u98 Z1937 98),Z3835,Z532⟩,⟨(R u82 Z907 82),(R Z2302 u61 61),Z3954,(R u82 Z907 82)⟩,⟨(R u32 Z1199 32),Z2753,Z4095,(R u32 Z1199 32)⟩⟩,⟨⟨Z288,(R u98 (R u65 Z1692 65) 98),Z3575,Z288⟩,⟨Z618,Z2077,Z3881,Z618⟩,⟨(R u18 Z981 18),(R u112 (R (R Z2483 u104 104) u111 111) 112),Z4002,(R u18 Z981 18)⟩,⟨Z1256,Z2932,Z4120,Z1256⟩⟩,⟨⟨Z342,Z1764,Z3633,Z342⟩,⟨Z719,(R Z2196 u59 59),Z3911,Z719⟩,⟨(R u117 Z1053 117),(R u98 (R u82 Z2586 82) 98),(R Z4031 u121 121),(R u117 Z1053 117)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3096 u59 59) u64 64),Z4154,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1430,Z3337,(R u1 Z89 1)⟩,⟨Z512,Z1854,Z3773,Z512⟩,⟨(R u112 Z821 112),(R u112 Z2256 112),(R Z3937 u121 121),(R u112 Z821 112)⟩,⟨Z1167,Z2679,(R Z4059 u93 93),Z1167⟩⟩,⟨⟨(R Z188 u66 66),(R u62 (R u32 Z1516 32) 62),Z3495,(R Z188 u66 66)⟩,⟨Z554,Z1971,Z3860,Z554⟩,⟨(R u82 Z914 82),(R u62 Z2339 62),Z3959,(R u82 Z914 82)⟩,⟨Z1211,(R u117 Z2782 117),Z4100,Z1211⟩⟩,⟨⟨(R u15 Z305 15),(R u98 Z1730 98),Z3589,(R u15 Z305 15)⟩,⟨Z628,(R Z2112 u109 109),Z3885,Z628⟩,⟨(R u82 Z998 82),(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z4011 u121 121),(R u82 Z998 82)⟩,⟨(R u18 Z1290 18),(R (R Z2938 u59 59) u61 61),(R Z4126 u109 109),(R u18 Z1290 18)⟩⟩,⟨⟨Z387,Z1780,Z3644,Z387⟩,⟨(R (R u15 Z747 15) u31 31),Z2211,Z3916,(R (R u15 Z747 15) u31 31)⟩,⟨(R u18 Z1081 18),(R (R Z2615 u55 55) u59 59),Z4037,(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R Z4165 u121 121),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1400 32),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u65 Z24 65)⟩,⟨Z406,Z1796,Z3719,Z406⟩,⟨(R u15 Z778 15),Z2223,Z3923,(R u15 Z778 15)⟩,⟨(R u18 Z1095 18),(R (R Z2641 u119 119) u123 123),Z4043,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1469 u31 31) u61 61),Z3445,(R u65 Z115 65)⟩,⟨Z522,(R u117 Z1894 117),Z3794,Z522⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2266 112),(R Z3945 u93 93),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2697,Z4082,Z1182⟩⟩,⟨⟨(R u1 Z211 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3540,(R u1 Z211 1)⟩,⟨Z565,(R (R Z2010 u111 111) u119 119),Z3873,Z565⟩,⟨Z952,(R u63 Z2394 63),Z3990,Z952⟩,⟨(R Z1234 u96 96),(R (R Z2881 u55 55) u64 64),Z4110,(R Z1234 u96 96)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1739 98),Z3614,(R u15 Z317 15)⟩,⟨(R u15 Z634 15),(R u98 Z2152 98),Z3900,(R u15 Z634 15)⟩,⟨(R u82 Z1011 82),Z2541,Z4021,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),(R (R Z3016 u121 121) u126 126),Z4142,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1407 32),Z3321,(R u65 Z28 65)⟩,⟨(R u1 Z421 1),(R u98 Z1827 98),Z3735,(R u1 Z421 1)⟩,⟨(R u32 (R u15 Z783 15) 32),Z2232,Z3928,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1132,(R (R Z2646 u119 119) u123 123),(R Z4051 u93 93),Z1132⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1501 32),Z3462,(R u65 Z127 65)⟩,⟨(R u15 Z529 15),(R u34 Z1911 34),Z3829,(R u15 Z529 15)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2297 u61 61),Z3950,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1191 32),(R u117 Z2745 117),Z4089,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),Z3559,(R u65 Z239 65)⟩,⟨Z606,Z2065,Z3877,Z606⟩,⟨Z966,(R u63 (R u15 Z2402 15) 63),Z3996,Z966⟩,⟨Z1247,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4116,Z1247⟩⟩,⟨⟨Z330,Z1751,Z3619,Z330⟩,⟨Z694,(R Z2191 u59 59),Z3906,Z694⟩,⟨Z1037,(R u34 (R u18 Z2561 18) 34),Z4027,Z1037⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3092 u59 59) u64 64),(R Z4148 u121 121),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1418,Z3328,(R u65 Z32 65)⟩,⟨(R u65 Z452 65),(R u98 Z1841 98),Z3756,(R u65 Z452 65)⟩,⟨Z814,Z2252,Z3933,Z814⟩,⟨(R (R Z1153 u31 31) u55 55),Z2665,(R (R Z4055 u93 93) u109 109),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z139,(R u62 Z1510 62),Z3488,Z139⟩,⟨Z541,(R u98 Z1948 98),Z3837,Z541⟩,⟨(R u82 Z909 82),Z2329,Z3955,(R u82 Z909 82)⟩,⟨(R u32 Z1200 32),(R u62 Z2767 62),Z4096,(R u32 Z1200 32)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 (R u65 Z1694 65) 98),Z3577,(R Z298 u66 66)⟩,⟨(R u15 Z619 15),Z2080,Z3882,(R u15 Z619 15)⟩,⟨(R u18 Z982 18),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4005,(R u18 Z982 18)⟩,⟨Z1259,(R (R Z2933 u59 59) u61 61),(R Z4121 u121 121),Z1259⟩⟩,⟨⟨Z345,Z1769,Z3639,Z345⟩,⟨(R u15 Z725 15),Z2198,Z3912,(R u15 Z725 15)⟩,⟨(R u117 Z1065 117),(R u98 (R u82 Z2587 82) 98),Z4032,(R u117 Z1065 117)⟩,⟨(R Z1388 u95 95),(R (R Z3118 u123 123) u128 128),(R Z4155 u121 121),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1436,Z3339,(R u1 Z99 1)⟩,⟨(R u15 Z513 15),Z1867,Z3774,(R u15 Z513 15)⟩,⟨(R (R Z824 u79 79) u96 96),Z2257,Z3938,(R (R Z824 u79 79) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2681,(R Z4061 u93 93),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1617 32),Z3496,(R Z191 u66 66)⟩,⟨Z558,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3861,Z558⟩,⟨(R u82 (R Z916 u66 66) 82),(R u62 Z2349 62),Z3983,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1212,(R u117 Z2783 117),Z4103,Z1212⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1731 98),Z3591,(R u15 Z308 15)⟩,⟨(R u15 Z630 15),(R (R Z2115 u109 109) u121 121),Z3886,(R u15 Z630 15)⟩,⟨(R u82 Z1000 82),Z2488,(R Z4012 u121 121),(R u82 Z1000 82)⟩,⟨(R u18 Z1296 18),Z2965,(R Z4127 u109 109),(R u18 Z1296 18)⟩⟩,⟨⟨(R Z402 u104 104),Z1789,Z3670,(R Z402 u104 104)⟩,⟨(R (R u15 Z748 15) u31 31),(R (R Z2217 u111 111) u123 123),Z3918,(R (R u15 Z748 15) u31 31)⟩,⟨(R u18 Z1082 18),(R (R Z2616 u55 55) u59 59),Z4038,(R u18 Z1082 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1401 32),Z3317,(R u65 Z25 65)⟩,⟨(R u1 Z411 1),Z1799,Z3722,(R u1 Z411 1)⟩,⟨(R u15 Z779 15),Z2226,(R Z3924 u93 93),(R u15 Z779 15)⟩,⟨(R u82 Z1103 82),(R (R Z2642 u119 119) u123 123),Z4046,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1470 u31 31) u61 61),Z3452,(R u65 Z118 65)⟩,⟨(R u15 Z524 15),Z1905,Z3813,(R u15 Z524 15)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2267 112),Z3947,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1184 32),Z2699,(R Z4083 u109 109),(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z213 1),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3543,(R u1 Z213 1)⟩,⟨Z588,(R u40 Z2021 40),Z3874,Z588⟩,⟨Z960,(R u63 (R u15 Z2398 15) 63),Z3992,Z960⟩,⟨Z1235,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4111 u121 121),Z1235⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1740 98),Z3615,(R u15 Z318 15)⟩,⟨Z643,(R u98 Z2154 98),Z3901,Z643⟩,⟨(R u82 Z1012 82),(R u34 (R u18 Z2551 18) 34),Z4022,(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),Z3071,Z4145,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1411 32),Z3323,(R u65 Z29 65)⟩,⟨(R u1 Z423 1),(R u98 Z1828 98),Z3737,(R u1 Z423 1)⟩,⟨(R u32 (R u15 Z785 15) 32),Z2233,Z3929,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1135,Z2647,(R Z4052 u93 93),Z1135⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1502 32),Z3463,(R u65 Z128 65)⟩,⟨(R u15 Z530 15),(R u34 Z1922 34),Z3830,(R u15 Z530 15)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2299 u61 61),(R Z3951 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1196 32),(R u125 (R u117 Z2746 117) 125),Z4090,(R u32 Z1196 32)⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1669 1) 34),Z3572,Z275⟩,⟨Z608,Z2070,Z3879,Z608⟩,⟨Z967,(R u112 Z2474 112),(R Z3997 u109 109),Z967⟩,⟨Z1248,(R (R Z2911 u104 104) u128 128),Z4117,Z1248⟩⟩,⟨⟨Z333,Z1754,Z3620,Z333⟩,⟨Z695,(R Z2193 u59 59),Z3907,Z695⟩,⟨(R Z1046 u53 53),(R u98 (R u82 Z2577 82) 98),Z4028,(R Z1046 u53 53)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3093 u59 59) u64 64),Z4149,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1424,Z3333,(R (R u65 Z34 65) u66 66)⟩,⟨Z455,(R Z1850 u104 104),Z3763,Z455⟩,⟨(R u112 Z816 112),(R u112 Z2254 112),Z3934,(R u112 Z816 112)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2670,(R Z4057 u93 93),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z172,(R u62 (R u32 Z1513 32) 62),Z3489,Z172⟩,⟨Z546,(R u98 Z1949 98),Z3854,Z546⟩,⟨(R u82 Z910 82),(R u62 Z2335 62),Z3957,(R u82 Z910 82)⟩,⟨(R u32 Z1202 32),(R u62 Z2768 62),(R Z4097 u121 121),(R u32 Z1202 32)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1695 65) 98),Z3579,Z300⟩,⟨(R u15 Z621 15),Z2094,Z3883,(R u15 Z621 15)⟩,⟨(R u18 Z983 18),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z4006,(R u18 Z983 18)⟩,⟨Z1264,(R (R Z2934 u59 59) u61 61),Z4122,Z1264⟩⟩,⟨⟨(R Z347 u79 79),Z1777,Z3641,(R Z347 u79 79)⟩,⟨(R u15 Z729 15),Z2200,Z3914,(R u15 Z729 15)⟩,⟨(R Z1070 u93 93),Z2594,(R Z4034 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R Z4162 u121 121),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1441 u96 96),Z3341,(R u1 Z100 1)⟩,⟨(R u15 Z517 15),(R Z1875 u53 53),Z3784,(R u15 Z517 15)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2259,Z3942,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2690,(R (R Z4062 u93 93) u121 121),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1618 32),Z3517,(R u1 Z205 1)⟩,⟨(R Z559 u79 79),(R (R Z2006 u104 104) u111 111),Z3864,(R Z559 u79 79)⟩,⟨Z917,(R u112 Z2368 112),Z3984,Z917⟩,⟨Z1214,Z2859,(R Z4104 u109 109),Z1214⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1735 98),Z3595,(R u15 Z309 15)⟩,⟨(R u15 Z631 15),(R u34 Z2128 34),Z3895,(R u15 Z631 15)⟩,⟨(R u82 Z1007 82),(R Z2511 u53 53),Z4013,(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),(R u62 Z2966 62),(R Z4129 u109 109),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z403 u104 104),Z1790,Z3690,(R Z403 u104 104)⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z2219 u111 111) u123 123),Z3920,(R (R u15 Z749 15) u31 31)⟩,⟨(R u18 Z1087 18),(R (R Z2619 u55 55) u59 59),Z4039,(R u18 Z1087 18)⟩,⟨Z1394,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1404,Z3318,(R u65 Z26 65)⟩,⟨(R u1 Z414 1),(R u34 Z1801 34),Z3724,(R u1 Z414 1)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2227,Z3926,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1129,(R Z2644 u123 123),(R Z4047 u121 121),Z1129⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1471 u31 31) u61 61),Z3458,(R u65 Z125 65)⟩,⟨(R u15 Z525 15),(R u40 (R u34 Z1906 34) 40),Z3816,(R u15 Z525 15)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2268 112),Z3948,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1187 32),(R u117 Z2732 117),(R Z4084 u109 109),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1663 1) 34),Z3546,(R u65 Z232 65)⟩,⟨Z590,(R (R u40 Z2032 40) u48 48),Z3875,Z590⟩,⟨Z961,(R u63 Z2399 63),Z3993,Z961⟩,⟨Z1236,(R (R Z2907 u119 119) u128 128),Z4112,Z1236⟩⟩,⟨⟨(R u15 Z320 15),(R u98 (R Z1745 u66 66) 98),Z3616,(R u15 Z320 15)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z2157 98),(R Z3902 u93 93),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z1023,(R u34 (R u18 Z2557 18) 34),Z4023,Z1023⟩,⟨(R u82 Z1329 82),Z3086,Z4146,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 Z1412 32),Z3325,(R u65 Z30 65)⟩,⟨(R u65 Z446 65),(R u98 Z1829 98),Z3739,(R u65 Z446 65)⟩,⟨(R u32 Z789 32),Z2243,(R Z3930 u109 109),(R u32 Z789 32)⟩,⟨Z1141,Z2652,(R Z4053 u93 93),Z1141⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1503 32),Z3465,(R u65 Z129 65)⟩,⟨(R u15 Z531 15),(R u98 Z1936 98),Z3833,(R u15 Z531 15)⟩,⟨(R u82 Z906 82),(R Z2300 u61 61),Z3953,(R u82 Z906 82)⟩,⟨(R u32 Z1197 32),(R (R u117 Z2749 117) u119 119),Z4092,(R u32 Z1197 32)⟩⟩,⟨⟨Z277,(R u98 (R u65 Z1689 65) 98),Z3574,Z277⟩,⟨Z613,Z2076,Z3880,Z613⟩,⟨(R u18 Z972 18),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z3998 u109 109),(R u18 Z972 18)⟩,⟨Z1254,Z2922,Z4118,Z1254⟩⟩,⟨⟨Z336,Z1763,Z3632,Z336⟩,⟨Z715,(R Z2195 u59 59),(R Z3908 u109 109),Z715⟩,⟨(R Z1048 u53 53),(R u98 (R u82 Z2583 82) 98),Z4030,(R Z1048 u53 53)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3094 u59 59) u64 64),Z4150,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1429,Z3335,Z88⟩,⟨Z486,Z1852,Z3765,Z486⟩,⟨(R u112 Z818 112),(R u112 Z2255 112),Z3936,(R u112 Z818 112)⟩,⟨Z1158,Z2678,(R Z4058 u93 93),Z1158⟩⟩,⟨⟨Z185,(R u62 (R u32 Z1515 32) 62),Z3491,Z185⟩,⟨Z548,Z1958,Z3858,Z548⟩,⟨(R u82 Z912 82),(R u62 Z2337 62),(R Z3958 u121 121),(R u82 Z912 82)⟩,⟨Z1205,(R Z2776 u53 53),(R Z4098 u121 121),Z1205⟩⟩,⟨⟨(R u15 Z302 15),(R u34 (R Z1729 u2 2) 34),Z3582,(R u15 Z302 15)⟩,⟨(R u15 Z622 15),(R (R Z2111 u109 109) u121 121),Z3884,(R u15 Z622 15)⟩,⟨(R u18 Z985 18),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z4009,(R u18 Z985 18)⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R Z2935 u59 59) u61 61),(R Z4125 u109 109),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z384,Z1778,Z3642,Z384⟩,⟨(R u15 Z735 15),Z2205,(R Z3915 u121 121),(R u15 Z735 15)⟩,⟨(R u18 Z1077 18),Z2604,Z4036,(R u18 Z1077 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),Z4163,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1453,Z3432,(R u1 Z101 1)⟩,⟨(R u15 Z518 15),(R u117 Z1881 117),Z3787,(R u15 Z518 15)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2261 112),Z3943,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2691,(R Z4063 u93 93),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3521,(R u1 Z206 1)⟩,⟨(R Z560 u79 79),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3866,(R Z560 u79 79)⟩,⟨Z935,(R u112 Z2370 112),(R Z3985 u93 93),Z935⟩,⟨Z1215,Z2872,Z4106,Z1215⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1736 98),Z3596,(R u15 Z314 15)⟩,⟨(R u15 Z632 15),(R u98 Z2145 98),Z3896,(R u15 Z632 15)⟩,⟨(R u82 Z1009 82),(R Z2513 u53 53),Z4014,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),Z2969,(R (R Z4130 u109 109) u121 121),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z404 u104 104),Z1791,Z3716,(R Z404 u104 104)⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z2221 u111 111) u123 123),Z3921,(R (R u15 Z750 15) u31 31)⟩,⟨(R u18 Z1089 18),(R (R Z2620 u55 55) u59 59),(R Z4040 u109 109),(R u18 Z1089 18)⟩,⟨(R u32 Z1395 32),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
