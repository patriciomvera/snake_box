import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214255651) (lf 90119) (lf 90119)) (lf 15906250925) (lf 133605361377491) (lf 133605898215603)) (node (node (lf 2214731791) (lf 128655343566906) (lf 2214731791) (lf 2214731791)) (lf 11363716799950764785684) (lf 119311441666201) (lf 3424537)) (node (node (lf 50031738724379) (lf 16241279077) (lf 50031738724379) (lf 50031738724379)) (lf 175925887369248) (lf 6510338127) (lf 3359063)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 59930565173291) (lf 3383707))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 14295916693) (lf 1990887)) (node (node (lf 10403094675) (lf 15704342595) (lf 10403094675) (lf 10403094675)) (lf 12282388647) (lf 12765570287955624935450) (lf 3408175)) (node (lf 1286173) (lf 1745091) (lf 63229100089443) (lf 3539297)) (node (lf 127005338443943) (lf 15906480331) (lf 62129722712141) (lf 119856431841296))) (node (node (node (lf 110511187435657) (lf 119858445107246) (lf 110511187435657) (lf 110511187435657)) (lf 91882494582086001678942224) (lf 47834326425623) (lf 1711436585662906428)) (node (node (lf 47832447000599) (lf 133054732320846) (lf 47832447000599) (lf 47832447000599)) (lf 102816351084699) (lf 68725718605909) (lf 3440955)) (node (lf 10335993998) (lf 98531217785703672605851654) (lf 1892455) (lf 3178861)) (node (lf 15637749897) (lf 6510207053) (lf 8855504637150434525356) (lf 13087473688))) (node (node (node (lf 43433863553039) (lf 12214640694) (lf 43433863553039) (lf 43433863553039)) (lf 63225878470707) (lf 5973401685) (lf 3285391)) (node (node (lf 7896026202252887867526) (lf 131956025983066) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8389107757) (lf 121510733455517) (lf 3260741)) (node (lf 1335331) (lf 7047028745) (lf 1044962122311188646) (lf 3252619)) (node (lf 129205167055019) (lf 1728595) (lf 64329148555347) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 1597475) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 8929188018558074372242) (lf 7852679253)) (node (node (lf 79724123619464) (lf 13825065027) (lf 79724123619464) (lf 79724123619464)) (lf 16443154611) (lf 1008925627905638552) (lf 3326241)) (node (node (lf 10404368996933625331722) (lf 128658296356966) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 614467) (lf 1843297) (lf 3539287)) (node (lf 1026919682631073954) (lf 129207314800843) (lf 1630362445917470762) (lf 3506559))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 16443482325) (lf 1892535)) (node (node (lf 14161207443) (lf 16241279043) (lf 14161207443) (lf 14161207443)) (lf 101717040857240) (lf 121510733373595) (lf 3211569)) (node (lf 51129505521685) (lf 1745101) (lf 133606435250403) (lf 3359079)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 59930564993069) (lf 126453501706256))) (node (node (node (lf 2885787659) (lf 126455514972206) (lf 2885787659) (lf 2885787659)) (lf 132503030849705) (lf 12617969311018801217558) (lf 139104597410012)) (node (node (lf 10268893331) (lf 14362124374) (lf 10268893331) (lf 10268893331)) (lf 846779546229620890) (lf 68725987057749) (lf 3277117)) (node (lf 10335993998) (lf 118210990497927) (lf 1612345848116297798) (lf 3285391)) (node (lf 58827026571307) (lf 7583948873) (lf 7584194665) (lf 123155503644696))) (node (node (node (lf 9731956871) (lf 131953610063926) (lf 9731956871) (lf 9731956871)) (lf 92487031319405306755432466) (lf 5973401673) (lf 3416479)) (node (node (lf 119307280507017) (lf 15369764960) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021045) (lf 139103322218709) (lf 3211591)) (node (lf 811043) (lf 15638143177) (lf 7047274569) (lf 3449251)) (node (lf 1053944579064422562) (lf 63227623530515) (lf 1666395641519816786) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 13825761358) (lf 1597587) (lf 1597587)) (lf 1360113478899417126) (lf 6241820755) (lf 8389566517)) (node (node (lf 96766755176584) (lf 14630469699) (lf 96766755176584) (lf 96766755176584)) (lf 16443220149) (lf 1794139) (lf 3309861)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 1663171) (lf 6510288929) (lf 3490139)) (node (lf 56628540153895) (lf 1679437) (lf 130307900334251) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 3288719377) (lf 1761367) (lf 206715971502168)) (node (node (lf 7748434236364146507923) (lf 117661569302606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064487963) (lf 120960977617050) (lf 3359031)) (node (lf 121508719730843) (lf 1630279) (lf 827491) (lf 3506535)) (node (lf 7046832169) (lf 6375989319) (lf 110016824881924623227781164) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 138550143057966) (lf 2885902347) (lf 2885902347)) (lf 797232803100295312) (lf 14564384967) (lf 1139544861982818492)) (node (node (lf 14429659287) (lf 131955757547606) (lf 14429659287) (lf 14429659287)) (lf 4094124077) (lf 68725987057693) (lf 3440961)) (node (lf 2214830097) (lf 8486430125394151096454) (lf 15638257891) (lf 3539313)) (node (lf 58827026554891) (lf 7583948817) (lf 1657386792527921200) (lf 128653061865496))) (node (node (node (lf 13892722831) (lf 13087752250) (lf 13892722831) (lf 13892722831)) (lf 102816619585683) (lf 53332287332377) (lf 3547567)) (node (node (lf 828746454143238280) (lf 133055940280416) (lf 828746454143238280) (lf 828746454143238280)) (lf 139100905971869) (lf 139103322218653) (lf 3342667)) (node (lf 1859747) (lf 50033081294923) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 16443662563) (lf 15369207836)))) (node (node (node (node (lf 2617368583) (lf 14631067738) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 7852499029) (lf 139104664330421)) (node (node (lf 5570224147) (lf 1597541) (lf 5570224147) (lf 5570224147)) (lf 170427993702438) (lf 51133398278171) (lf 3162411)) (node (node (lf 14698111123) (lf 138554572243056) (lf 14698111123) (lf 14698111123)) (lf 696393) (lf 1843420) (lf 3408225)) (node (lf 56628540137479) (lf 761933) (lf 129758144315562) (lf 9664225296))) (node (node (node (lf 9740205152083657170950) (lf 11677491246) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7583703085) (lf 52232775720983) (lf 2072701)) (node (node (lf 954862087519248530) (lf 15369617486) (lf 954862087519248530) (lf 954862087519248530)) (lf 1414163272302936090) (lf 53332555817045) (lf 3506487)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 1876195) (lf 3359083)) (node (lf 12416589993) (lf 113813011087502) (lf 139104127639757) (lf 95667712540696))) (node (node (node (lf 112161729937549) (lf 113261912113206) (lf 112161729937549) (lf 112161729937549)) (lf 63225610018867) (lf 14430134423) (lf 3187075)) (node (node (lf 118209782145171) (lf 14630559834) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860061) (lf 123709890977997) (lf 3547567)) (node (lf 53328528744465) (lf 5973286983) (lf 128108608413863) (lf 3506547)) (node (lf 90068884532266470469812234) (lf 6510157841) (lf 16175169712) (lf 10469269532))) (node (node (node (lf 113811198697607) (lf 123157785346106) (lf 113811198697607) (lf 113811198697607)) (lf 1482805) (lf 123709622509781) (lf 3490065)) (node (node (lf 972878684850667656) (lf 15704342629) (lf 972878684850667656) (lf 972878684850667656)) (lf 1135011022027194524) (lf 9298154428528259072156) (lf 3162451)) (node (lf 1417379) (lf 50033081278475) (lf 1049465172316979368) (lf 3473789)) (node (lf 11611234445) (lf 118211795902611) (lf 134706483585203) (lf 133051376877596))))) (node (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (lf 12684992653) (lf 120410953375891) (lf 1099011914909499570)) (node (node (lf 3288473615) (lf 131953878499386) (lf 3288473615) (lf 3288473615)) (lf 12416622771) (lf 123709622493337) (lf 3162395)) (node (node (lf 50031738707987) (lf 16242221170) (lf 50031738707987) (lf 50031738707987)) (lf 21475229728) (lf 6376087639) (lf 3408215)) (node (lf 1482925) (lf 120410416455883) (lf 59930564976683) (lf 3408255))) (node (node (node (lf 9597689991) (lf 15436374118) (lf 9597689991) (lf 9597689991)) (lf 96768768688270) (lf 14832836821) (lf 1990871)) (node (node (lf 12013707411) (lf 15705071722) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3440943)) (node (lf 18143888236565) (lf 1679561) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 100617059360903) (lf 13758980237) (lf 62129722712109) (lf 123154966773776))) (node (node (node (lf 756688309946753158) (lf 123156980039726) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524526737) (lf 12617996333166656897094) (lf 1711436585126035516)) (node (node (lf 47832446984211) (lf 138552290541646) (lf 47832446984211) (lf 47832446984211)) (lf 103366643826858) (lf 68725718605901) (lf 3473723)) (node (lf 1261718) (lf 118211393167559) (lf 57731273482279) (lf 3244397)) (node (lf 1400875) (lf 7583948877) (lf 9298226494919463764140) (lf 113259898847256))) (node (node (node (lf 43433863536651) (lf 15369420854) (lf 43433863536651) (lf 43433863536651)) (lf 63225610002451) (lf 48934106603545) (lf 3293443)) (node (node (lf 1253401) (lf 133055537627226) (lf 1253401) (lf 1253401)) (lf 8389107741) (lf 139103053766861) (lf 3293509)) (node (lf 319523) (lf 14564270279) (lf 1908841) (lf 3375481)) (node (lf 837765199746654370) (lf 50033618231379) (lf 64329148555315) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 26941189349415) (lf 8929206032956583854226) (lf 7852679221)) (node (node (lf 792713258540826760) (lf 13826023502) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685090997) (lf 977398781112287384) (lf 3178789)) (node (node (lf 10537361555) (lf 131956831289446) (lf 10537361555) (lf 10537361555)) (lf 680003) (lf 6510321753) (lf 3359067)) (node (lf 1368103) (lf 981897982156300482) (lf 1630362445917274154) (lf 3539327))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 3288719405) (lf 14832803989) (lf 1761463)) (node (node (lf 12013756563) (lf 16241942642) (lf 12013756563) (lf 12013756563)) (lf 101717040758936) (lf 120410684874907) (lf 3277107)) (node (lf 86322065875085) (lf 1876173) (lf 8634112179769926238370) (lf 3408231)) (node (lf 8486285992611741450374) (lf 1695823) (lf 68727060930637) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 128654538260526) (lf 1812062219) (lf 1812062219)) (lf 132503030849681) (lf 12617996333166656798742) (lf 139104597409980)) (node (node (lf 118207768879251) (lf 15369683030) (lf 118207768879251) (lf 118207768879251)) (lf 102816283967642) (lf 53332555767837) (lf 3350935)) (node (lf 18143888220177) (lf 127008023109831) (lf 1612345848116297766) (lf 3375473)) (node (lf 58827831877675) (lf 5302198289) (lf 62129722695729) (lf 10201374744))) (node (node (node (lf 96216999387271) (lf 133053121708086) (lf 96216999387271) (lf 96216999387271)) (lf 102816619602099) (lf 48934106505241) (lf 3449251)) (node (node (lf 119309428007063) (lf 126458870415456) (lf 119309428007063) (lf 119309428007063)) (lf 103916399599773) (lf 123709890928797) (lf 3260743)) (node (lf 1368227) (lf 14564270217) (lf 7047274537) (lf 3539321)) (node (lf 4094009387) (lf 63228026216531) (lf 1666395641519816754) (lf 119857237147676)))) (node (node (node (node (lf 106663500726406) (lf 14362001443) (lf 106663500726406) (lf 106663500726406)) (lf 1360113478899417102) (lf 7852433491) (lf 112434676543674628493180980)) (node (node (lf 1204243) (lf 14631329882) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 52233044189267) (lf 3326245)) (node (node (lf 120407060603027) (lf 133056611369066) (lf 120407060603027) (lf 120407060603027)) (lf 1728707) (lf 12986944728738600517664) (lf 3244381)) (node (lf 30239724199943) (lf 630859) (lf 130307900137643) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 7583703087) (lf 52232775721043) (lf 25233883240)) (node (node (lf 86321931657363) (lf 119860592590926) (lf 86321931657363) (lf 86321931657363)) (lf 32439015923739) (lf 120960977551514) (lf 3408183)) (node (lf 846763051944411276) (lf 47834058006599) (lf 860261) (lf 3539303)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 139104396091627) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 1080961228892078224) (lf 119311441649815) (lf 1139544861982818492)) (node (node (lf 118207768879239) (lf 133055269191766) (lf 118207768879239) (lf 118207768879239)) (lf 4094124061) (lf 68725718491165) (lf 3473729)) (node (lf 53328528777233) (lf 8486466154191170060422) (lf 128108608643239) (lf 3359091)) (node (lf 58827831861259) (lf 7584096333) (lf 132507057856689) (lf 131951596797976))) (node (node (node (lf 113811198713999) (lf 113262180548666) (lf 113811198713999) (lf 113811198713999)) (lf 133603213598867) (lf 6510288969) (lf 3383707)) (node (node (lf 972861642219094152) (lf 138553498501216) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100905906333) (lf 139103053717661) (lf 3457359)) (node (lf 368681) (lf 58829174317131) (lf 132506789404873) (lf 3391869)) (node (lf 7315365933) (lf 102158438002440724053245970) (lf 16443662547) (lf 126454307012636)))) (node (node (node (node (lf 4764852231) (lf 15033172003) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 14564368595) (lf 1135041812513980596)) (node (node (lf 5570256915) (lf 1876163) (lf 5570256915) (lf 5570256915)) (lf 170427993702422) (lf 50033349713947) (lf 3244331)) (node (node (lf 14698373275) (lf 138554706460786) (lf 14698373275) (lf 14698373275)) (lf 11953940565911115726914) (lf 1843416) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 893005) (lf 129207784521898) (lf 13087408144))) (node (node (node (lf 84122371432583) (lf 13087653934) (lf 84122371432583) (lf 84122371432583)) (lf 3288670225) (lf 48934106488855) (lf 68727329235005)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 1414162721943142426) (lf 53332555817037) (lf 3522871)) (node (lf 990895282651824268) (lf 56630151012359) (lf 1908965) (lf 3391851)) (node (lf 11879653513) (lf 13893189774) (lf 139104127639725) (lf 100065759117336))) (node (node (node (lf 112161730035853) (lf 117659958689846) (lf 112161730035853) (lf 112161730035853)) (lf 63225878454323) (lf 14430036119) (lf 3195139)) (node (node (lf 12282159239) (lf 15369715802) (lf 12282159239) (lf 12282159239)) (lf 4094074909) (lf 139103322218715) (lf 3178821)) (node (lf 6509830169) (lf 7047028807) (lf 15504007367) (lf 3539315)) (node (lf 102816082665643) (lf 7584096273) (lf 16175136944) (lf 10940022812))) (node (node (node (lf 13892968591) (lf 12483076154) (lf 13892968591) (lf 13892968591)) (lf 4094074931) (lf 119311441764505) (lf 3162391)) (node (node (lf 1269787) (lf 15705350250) (lf 1269787) (lf 1269787)) (lf 4094042145) (lf 9298167940976408625308) (lf 3277139)) (node (lf 1482915) (lf 58829174300683) (lf 1080992018976014504) (lf 3506557)) (node (lf 15906218155) (lf 133605361361107) (lf 16309313747) (lf 138548935098396))))) (node (node (node (node (node (lf 155659) (lf 12482723875) (lf 155659) (lf 155659)) (lf 15906349229) (lf 133605361344659) (lf 2007157)) (node (node (lf 3288604689) (lf 133053390143546) (lf 3288604689) (lf 3288604689)) (lf 12685058227) (lf 123709622395033) (lf 3244315)) (node (node (lf 50031738707979) (lf 16912449637) (lf 50031738707979) (lf 50031738707979)) (lf 1597507) (lf 6376087631) (lf 3424599)) (node (lf 1876141) (lf 129206509478091) (lf 58830516477995) (lf 3441023))) (node (node (node (lf 10134560903) (lf 15704342563) (lf 10134560903) (lf 10134560903)) (lf 96768768655502) (lf 16443449557) (lf 1990839)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 101717107974297) (lf 121510733439179) (lf 3457327)) (node (lf 33537319477275) (lf 1745097) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 127005875364007) (lf 15906611405) (lf 68726792478797) (lf 9664503824))) (node (node (node (lf 900812294115631238) (lf 11677769774) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849709) (lf 103366625961301253300994070) (lf 139104664395965)) (node (node (lf 47832446984199) (lf 119861129461846) (lf 47832446984199) (lf 47832446984199)) (lf 103366643826842) (lf 51133398229021) (lf 3506491)) (node (lf 1261710) (lf 127007486189767) (lf 57731273252903) (lf 3309933)) (node (lf 32438747504683) (lf 5302231057) (lf 9298240007367613317292) (lf 117657945423896))) (node (node (node (lf 43433863536647) (lf 126456051843126) (lf 43433863536647) (lf 43433863536647)) (lf 63225878437907) (lf 6510288983) (lf 3326211)) (node (node (lf 48930482233367) (lf 138553095848026) (lf 48930482233367) (lf 48930482233367)) (lf 95509714816837451367415836) (lf 121510733389981) (lf 3342661)) (node (lf 352291) (lf 15638012103) (lf 7584161895) (lf 3408249)) (node (lf 1053937981860438178) (lf 63227757764691) (lf 64329148424243) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 1597603) (lf 1597575) (lf 1597575)) (lf 26941189349391) (lf 1744981) (lf 68727329415221)) (node (node (lf 96766755192972) (lf 14362001475) (lf 96766755192972) (lf 96766755192972)) (lf 12416622741) (lf 1008925627905540248) (lf 3195173)) (node (node (lf 12550643867) (lf 133056342933606) (lf 12550643867) (lf 12550643867)) (lf 811075) (lf 53332555800609) (lf 3391835)) (node (lf 30239724216359) (lf 1053955576194228418) (lf 1630361895557480490) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 16241279011) (lf 11208351879) (lf 11208351879)) (lf 3288719401) (lf 16443416725) (lf 133056343752886)) (node (node (lf 14161240211) (lf 16912449603) (lf 14161240211) (lf 14161240211)) (lf 1531963) (lf 120960977617098) (lf 3326259)) (node (lf 121506572230805) (lf 1876181) (lf 8929260084949279064226) (lf 3424615)) (node (lf 8486322021408760414342) (lf 5302214727) (lf 68727060930605) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 131953073193006) (lf 2885804043) (lf 2885804043)) (lf 132503030833297) (lf 12617996332616565440534) (lf 139104597278908)) (node (node (lf 10268893319) (lf 126458199326806) (lf 10268893319) (lf 10268893319)) (lf 1548349) (lf 68725987057741) (lf 3375425)) (node (lf 2214830105) (lf 118211393151111) (lf 1612345848116068390) (lf 3457393)) (node (lf 32438747488267) (lf 7584096335) (lf 7584194609) (lf 15369175064))) (node (node (node (lf 113809185431687) (lf 138550679928886) (lf 113809185431687) (lf 113809185431687)) (lf 102816485367955) (lf 5973401625) (lf 3482023)) (node (node (lf 119309428007061) (lf 128657893703776) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021037) (lf 139103322218701) (lf 3342663)) (node (lf 1400995) (lf 1044953874296258696) (lf 7584161865) (lf 3187075)) (node (lf 7315234859) (lf 50033618214931) (lf 1666395641519685682) (lf 123155772080156)))) (node (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 1360113478899384334) (lf 6241853525) (lf 139104664576213)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 52233044189211) (lf 3162407)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 1859779) (lf 15101296856) (lf 3318163)) (node (lf 56628540203047) (lf 6241755211) (lf 129758144512202) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 100067235512366) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 48934106587159) (lf 25233883224)) (node (node (lf 117108525670547) (lf 123159127523406) (lf 117108525670547) (lf 117108525670547)) (lf 1414163272303001642) (lf 120410617757850) (lf 3424567)) (node (lf 990878240020267148) (lf 56630687899719) (lf 893029) (lf 3211625)) (node (lf 11342766217) (lf 113813078204559) (lf 132507057873101) (lf 10200834072))) (node (node (node (lf 5033517067) (lf 12214362166) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 14430134471) (lf 3129438)) (node (node (lf 12282159251) (lf 138552827412566) (lf 12282159251) (lf 12282159251)) (lf 8389107771) (lf 105181121517887267174711324) (lf 3506497)) (node (lf 6509830173) (lf 1646665) (lf 15638257863) (lf 3391859)) (node (lf 90067113590792198824411146) (lf 6510190609) (lf 16175169768) (lf 133051108442136))) (node (node (node (lf 11745222791) (lf 117660227125306) (lf 11745222791) (lf 11745222791)) (lf 6863008549520194945170) (lf 53332287234073) (lf 3326217)) (node (node (lf 972878684850667668) (lf 15435874405) (lf 972878684850667668) (lf 972878684850667668)) (lf 851282596235411612) (lf 139103053652125) (lf 3490127)) (node (lf 10773348927599370633250) (lf 58829040082955) (lf 132506789404841) (lf 3416479)) (node (lf 11879686315) (lf 102158438020455122562727954) (lf 16443662515) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 14832804051) (lf 1103514964915290292)) (node (node (lf 5570453523) (lf 15435874371) (lf 5570453523) (lf 5570453523)) (lf 170427993604118) (lf 12765570287955625001034) (lf 3309867)) (node (lf 120409073868947) (lf 1646787) (lf 15101296856) (lf 3490145)) (node (lf 100617059377319) (lf 7315628109) (lf 1941613) (lf 113259361976336))) (node (node (node (lf 92918464454791) (lf 113261375242286) (lf 92918464454791) (lf 92918464454791)) (lf 7583703081) (lf 52232641470535) (lf 1711436585663037532)) (node (node (lf 30238247673875) (lf 128656685744206) (lf 30238247673875) (lf 30238247673875)) (lf 103916399648923) (lf 68725987057755) (lf 3359035)) (node (lf 10403111055) (lf 56630687883271) (lf 1941733) (lf 3441003)) (node (lf 15637815465) (lf 13893157006) (lf 139104396091597) (lf 102264782405656))) (node (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (lf 63225475784723) (lf 972895731106496662) (lf 3219847)) (node (node (lf 14429642887) (lf 126458467762266) (lf 14429642887) (lf 14429642887)) (lf 8389107765) (lf 123709890977949) (lf 3195205)) (node (lf 6509830161) (lf 729161) (lf 15504007335) (lf 3277173)) (node (lf 129204361732267) (lf 12396716463577138528272) (lf 132506990739632) (lf 95667980976156))) (node (node (node (lf 927837190414786694) (lf 15369453626) (lf 927837190414786694) (lf 927837190414786694)) (lf 7852171315) (lf 123709622509769) (lf 3277079)) (node (node (lf 50029725442067) (lf 16107044965) (lf 50029725442067) (lf 50029725442067)) (lf 21475328048) (lf 6510338139) (lf 3293523)) (node (lf 1417385) (lf 58829979607051) (lf 1925227) (lf 3539325)) (node (lf 12685025453) (lf 120410819158163) (lf 16309313715) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 8043744303020015894674) (lf 8389566579)) (node (node (lf 82208726765350394861289480) (lf 138550948364346) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12148170901) (lf 1008925627905638600) (lf 3293473)) (node (node (lf 10404224881745549475850) (lf 16913309820) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 581699) (lf 6376054863) (lf 3490135)) (node (lf 1876149) (lf 129207314784459) (lf 1630362445917470794) (lf 3473791))) (node (node (node (lf 11208302727) (lf 15704809578) (lf 11208302727) (lf 11208302727)) (lf 96218677297294) (lf 14564368533) (lf 1892567)) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (lf 101717040857256) (lf 121510733439131) (lf 3522863)) (node (lf 51129505521691) (lf 1876169) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 127005338427527) (lf 14832738445) (lf 68726792478765) (lf 15369109520))) (node (node (node (lf 900812294652502150) (lf 15369355310) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 12617996333166656897046) (lf 139104127525053)) (node (node (lf 10256777027746147745798) (lf 123159664394326) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 103366643761306) (lf 68725718605853) (lf 3522875)) (node (lf 1228942) (lf 113812943986823) (lf 56631493189671) (lf 3342701)) (node (lf 25841543503883) (lf 6510207049) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 9961593089371192508422) (lf 128655075131446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92484965266054652776169490) (lf 53332287348761) (lf 3350935)) (node (node (lf 10330573015638421454856) (lf 15033213024) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916399665309) (lf 139103053766813) (lf 3162439)) (node (lf 417827) (lf 13490512009) (lf 62129454243881) (lf 3424633)) (node (lf 1053944578930204834) (lf 63228026200147) (lf 63228563054643) (lf 113260167282716)))) (node (node (node (node (lf 1335443) (lf 13825064995) (lf 1335443) (lf 1335443)) (lf 25841409253391) (lf 5973385299) (lf 8389566549)) (node (node (lf 96766755192968) (lf 14362894422) (lf 96766755192968) (lf 96766755192968)) (lf 16443187381) (lf 1008925627771322520) (lf 3260709)) (node (node (lf 14698127515) (lf 138553901154406) (lf 14698127515) (lf 14698127515)) (lf 1630403) (lf 6510321697) (lf 3440987)) (node (lf 56628003282983) (lf 1053962173263995074) (lf 130307900334283) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 16241680498) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 9003002018649834406036) (lf 7852597337)) (node (node (lf 14161436819) (lf 16913031292) (lf 14161436819) (lf 14161436819)) (lf 33539064487979) (lf 990912328639266970) (lf 3424565)) (node (lf 121506572230797) (lf 1026937276964864194) (lf 8929278099347788546210) (lf 3457383)) (node (lf 3288670247) (lf 5302214671) (lf 110016382146554406048989228) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 133052584837166) (lf 5033287691) (lf 5033287691)) (lf 132503030800529) (lf 119311441748119) (lf 139104060407996)) (node (node (lf 12282175639) (lf 128657222615126) (lf 12282175639) (lf 12282175639)) (lf 4094124085) (lf 53332555702301) (lf 3408193)) (node (lf 53328528777241) (lf 127007486173319) (lf 1612345298024710182) (lf 3482023)) (node (lf 58827831894059) (lf 6510206993) (lf 7584161841) (lf 126454038577176))) (node (node (node (lf 11745239183) (lf 12482797626) (lf 11745239183) (lf 11745239183)) (lf 133603213615283) (lf 6510288981) (lf 3514795)) (node (node (lf 119309428007049) (lf 131956428636256) (lf 119309428007049) (lf 119309428007049)) (lf 139100906021021) (lf 123709890863261) (lf 3162443)) (node (lf 1466531) (lf 1663051) (lf 7584161833) (lf 3219847)) (node (lf 4094042157) (lf 63228026183699) (lf 1666395090623021106) (lf 10469810204)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 1360112928808026126) (lf 7852466261) (lf 139104664576181)) (node (node (lf 3422740499) (lf 15033983072) (lf 3422740499) (lf 3422740499)) (lf 30239992635415) (lf 51133398278219) (lf 3309863)) (node (node (lf 12550627475) (lf 133057014022256) (lf 12550627475) (lf 12550627475)) (lf 630857) (lf 15101296856) (lf 3375457)) (node (lf 56628003266567) (lf 7315497035) (lf 129758144512170) (lf 102264245534736))) (node (node (node (lf 7305658333200028598407) (lf 102266258800686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702993) (lf 52232775721031) (lf 25233784920)) (node (node (lf 99516339658901) (lf 13825253454) (lf 99516339658901) (lf 99516339658901)) (lf 1414163272303001626) (lf 1810525) (lf 3473719)) (node (lf 990895282651873428) (lf 56630687948871) (lf 958565) (lf 3342697)) (node (lf 15637749927) (lf 13893189830) (lf 132507057873069) (lf 10939990040))) (node (node (node (lf 112710479126669) (lf 13087719478) (lf 112710479126669) (lf 112710479126669)) (lf 32439284441139) (lf 118211661586583) (lf 3162371)) (node (node (lf 14429642899) (lf 123159932829786) (lf 14429642899) (lf 14429642899)) (lf 68723570860085) (lf 123709890978005) (lf 3522881)) (node (lf 2214797329) (lf 598087) (lf 15638257831) (lf 3424627)) (node (lf 90068884478223274941366282) (lf 7584096329) (lf 132506990739632) (lf 138548666662936))) (node (node (node (lf 13892706439) (lf 119859250413626) (lf 13892706439) (lf 13892706439)) (lf 8929043885775664726162) (lf 6510288921) (lf 3211535)) (node (node (lf 7969822186296669536392) (lf 15436914790) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1135011022429913260) (lf 9298167940976811344076) (lf 3211601)) (node (lf 1384611) (lf 58829979639883) (lf 132506789159081) (lf 3441021)) (node (lf 12684992683) (lf 120410953392339) (lf 134706483716307) (lf 131951865233436)))) (node (node (node (node (lf 4764917767) (lf 1335397) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 16443416787) (lf 1135041811574325428)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3359023)) (node (lf 981886983818403986) (lf 1679555) (lf 1859683) (lf 3514795)) (node (lf 96218610196615) (lf 14832738507) (lf 68727060930667) (lf 117657408552976))) (node (node (node (lf 110510650499207) (lf 117659421818926) (lf 110510650499207) (lf 110510650499207)) (lf 7583703057) (lf 52232641470487) (lf 1711436585663037500)) (node (node (lf 47830433718279) (lf 131955220676686) (lf 47830433718279) (lf 47830433718279)) (lf 103916399583387) (lf 53332555816989) (lf 3391803)) (node (lf 10335993998) (lf 98530627489893313900199942) (lf 2007269) (lf 3457387)) (node (lf 15637881001) (lf 113813011087502) (lf 139104396091565) (lf 10201096216))) (node (node (node (lf 25839664226315) (lf 123157516910646) (lf 25839664226315) (lf 25839664226315)) (lf 32439284424723) (lf 1777753) (lf 3227907)) (node (node (lf 14429905047) (lf 128657491050586) (lf 14429905047) (lf 14429905047)) (lf 4094009373) (lf 139103053766869) (lf 3227973)) (node (lf 10625756950164750401552) (lf 860233) (lf 15503777959) (lf 3342709)) (node (lf 129205167038635) (lf 12396716473472743178256) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 123709622509721) (lf 3293463)) (node (node (lf 32437539397643) (lf 16108003440) (lf 32437539397643) (lf 32437539397643)) (lf 21475328032) (lf 6510338135) (lf 3342675)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 59930565173323) (lf 3359103)) (node (lf 11879686285) (lf 133604958691475) (lf 16309182643) (lf 11678277678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24763d182351085 0x247e11f82330f25 0x2486183830d0a91 0x248e0b181690a95) (w 0x1a8a492c7810e51 0x159447549278ed2 0x24ae3c086cc9253 0x24b647784770fa5)) (q (w 0x1b5a497c0730775 0x3ec16246d78ce2 0x24ce3b487669263 0xc0c31989358da2) (w 0x24e611f8302926f 0x1a7a49dc481065d 0x1da438d493d8f02 0x1594318493f8ece))) (q (q (w 0x19cc3bf86549283 0x25163c087629287 0x251e33587670c69 0x1c5c4a4c7810efd) (w 0x24943b1494b8caa 0x253e3c086bc929b 0x254648583db0f51 0x5d437187150d21)) (q (w 0x19b439749538636 0x1d8a4abc54f12ab 0x250432a89499292 0x256e3b1863292b3) (w 0x1ac24aec92b0d3d 0xe242564945928a 0xc4418a859492bf 0x258e19883b692c3)))) (q (q (q (w 0x4a4b2c34b076d 0x1b41de49678056 0x19e638f867892d3 0x8424b5c1e1044d) (w 0x8cc181496d832a 0x238425f87f692df 0x25ce3c4865492e3 0x25d632a86710f15)) (q (w 0xef24bbc2d30fed 0x2940a249798662 0x51a4bec14712f7 0x1ec112497f819a) (w 0x13f427f88c49303 0x231c28188d69307 0x73c10949839306 0x5bc1398012930b))) (q (q (w 0xd942ac8578930f 0x262616a82fc8ab3 0x8cc4c5c21112ba 0x8bc2b785d0931b) (w 0x24c61668930845f 0x263e0fb81fb0c95 0x17524c8c94f0d99 0x136c28c49938b66)) (q (w 0x265e2d98594932b 0x1c624ccc4850a35 0x51a4cdc7730eea 0x3440a1499d81a2) (w 0x216a4d0c83f133f 0x268e0a180cf01a2 0x4a4d2c07b0289 0x3ca4d3c88f102a))))) (q (q (q (q (w 0x4a4d4c47f01a2 0x4a4d5c8571006 0x1dc24d6c833115e 0x1c7c38e49af8ce6) (w 0x1bca36ac6d50e3b 0x1c7c37a49b18e9e 0x26d633586b49367 0x26de3b987750d9d)) (q (w 0x1e0438549b98602 0x1b124ddc7170e17 0x1dd435f46c58cde 0x1b163628710937b) (w 0x26fe44988190025 0x1dc24e0c99f1305 0x225c00949c38e16 0x201c00949c5903a))) (q (q (w 0x272608589c790e2 0x19524e5c4030025 0x13b428c49cd8f0a 0x1214241832f139f) (w 0x25d435d49d18a36 0x13b4274832e92eb 0x138c1c184b293a7 0x11ee23d893a93ab)) (q (w 0x24ee44988db13a1 0x275e420807b1165 0x276628285071189 0x276e465888f13a1) (w 0x8544eec66d0d49 0x13fc4d349df8da6 0x141c46349e1938a 0x3444f049e38a02)))) (q (q (q (w 0x1dc24f2c1430192 0x1ec42149e7927a 0x272c25a49e9916a 0x22c403d883e9397) (w 0x21724f5c9e909fe 0x236a4f6c85b0a06 0x4a4f7c8cb0a06 0x205446289f18232)) (q (w 0x27ce2828507111e 0x27d618883130959 0x27de47484fd11b5 0x27e647984fd11c9) (w 0x18d24fdc7810d61 0x27ec36649fd926a 0x1ae2500c29d13ff 0x14fc324466f8cde))) (q (q (w 0x1da43824a038a7a 0x281e3c08700940b 0x1d3c3c34a098ec6 0x1a9632a86a51417) (w 0x19c43534a0d842a 0xcba507c2150d4f 0x119442d4a1189c6 0x1dd43b94a1390be)) (q (w 0x285e4958700942b 0x24ea50cc07b0291 0x1ec111493b89b6 0x9a433086aa9437) (w 0x20540c442698d1e 0x1b6c18d46ab9196 0x14f429f864a943b 0x241c4198188943f)))))) (q (q (q (q (q (w 0x5d433386929443 0x1a4e05484b08ccf 0x45c511c0c90285 0x289e36a8300944b) (w 0x21d2514c11b0291 0x26fa515c87909fe 0x882516c11b022e 0x45c0094a2f83c2)) (q (w 0x28ce4de86b29463 0x14a42cb4a35856e 0x28e608c8142946f 0x1c0c386c7750e19) (w 0x28ee4e985148e07 0xef21a5c34b0779 0x1cb42a64a3d8686 0x29064e98518947f))) (q (q (w 0x1ad251fc66b147d 0x15cc4e94927924e 0x291618783529487 0xedc188839f065d) (w 0xfac46e4a478a32 0x1fea525c90d1493 0x1dfa526c2d505a6 0x24ae32a83011256)) (q (w 0xb4c3f94a4f85c6 0xb4c4424a5190fe 0xb8c4284a538ff2 0xb8c48a4a558fba) (w 0x15942a64a578fea 0x1ffc41d801294b3 0x10ac09680b894b7 0x204400940b98142)))) (q (q (q (w 0x1484476412d9116 0x6ae0b581aa94bb 0x176a3c4c71f0f11 0x19b43a64a5f86d2) (w 0x298e232883e94c3 0x1fb447984c711ad 0xdb62b9836c94cb 0x1d8c39cc7810e71)) (q (w 0x334064801294cf 0xd3c1de4a69828e 0x29b62b185da94d7 0x29be33986bd0571) (w 0xb64538c1cf0571 0x43c43c87ed14e7 0xaa253ac0fb0236 0xc0a154c2ab02fe))) (q (q (w 0x160431f42ab8462 0x8c44ef830294ef 0x29ee2ed88ee94f3 0x29ea53ec7690ead) (w 0x1d8c31985631252 0x14842f587530ce6 0x23cc30388ed11d6 0x29fe3c0875294f7)) (q (w 0x16742ec4a818d9a 0x2a160df85da9507 0xe32543c34d0779 0x2a2625884b5073e) (w 0x2a2e10489d700f6 0xeda546c2710589 0x4a547c30f0622 0x29c0a14a9180ee))))) (q (q (q (q (w 0x2a5606b81429527 0x26de32089b705fd 0x2a662688a9785c6 0x117254dc19514f1) (w 0x2a6254ec3b508f6 0x1ce43b84a9982aa 0x1d543ba86b2953f 0xedc22a84b49543)) (q (w 0x19044d787529547 0x26be13082d90bd6 0x13ea552c34d077d 0xc844fa84b5021e) (w 0x13ee1888313063e 0x50a553c4d1135d 0x1d8c31b4aa98216 0x2ab61ed88d09557))) (q (q (w 0x2abe15a894f0ec5 0xf84439811b1511 0x222c2f585e904c2 0x2ace08d81449563) (w 0x37455ac0d70025 0x4a55cc149156f 0x234255dc119150e 0x2af62ce859f0bb2)) (q (w 0x245a55fc5d9122d 0x170a560c8d10c46 0x188c4864ac38a7a 0x18844694ac58c4e) (w 0x170a562cac5119a 0x14ec2bc85d90646 0x2a165428ac78bb6 0x4a564c0330779)))) (q (q (q (w 0x5140528acb81ba 0xa2c1624acd828e 0x28543b24acf8506 0x51406e8a2c95a3) (w 0x17ac1308877028e 0x18d43b186730ea6 0x35c51c4ad388ee 0x1dc56bc01315ab)) (q (w 0x2aee55d8ab895b3 0x62c0ca82251085 0x2b76559887895b7 0xada56fc0bb028d) (w 0x2b8e17f8ae19322 0x21d2572c15d14f1 0x70c0e782550596 0x1a7c35882170532))) (q (q (w 0x2ba6493829895cf 0x2bae13081cf042e 0xb1416581f703c9 0x10c44c1811b15db) (w 0x28c45764aef903a 0x141446b4af180ee 0x2bc408d8af3916a 0x2bd640e8aed112e)) (q (w 0x1a2c57bc76d0cad 0x74457cc175000e 0x158c3194afb8392 0x2bac57a887895fb) (w 0x954104805d11e2 0x2c06304863495ff 0x16341ba831b08e2 0x19f400380c703a2))))))) (q (q (q (q (q (q (w 0x197433086db0cb6 0x1b9c37486eb0cb2 0xc1c1ad801f067e 0xa742a5854f0a66) (w 0x1d8c39d86b50e5a 0x1a8c33986690cd6 0x13fc280869f0d42 0x1c43cb43758a42)) (q (w 0x1a43d0465d90e6 0x1974165811b145a 0x28aa330c50109fa 0x21dc438880715b2) (w 0x19f628084fd10e6 0x85c0e18ae50cc1 0x174575826306ea 0x234a1bac25502ce))) (q (q (w 0x230447188ab15b2 0x140427f8375105e 0x22021bacaff09fa 0x140413088bd15e2) (w 0x23b445188271226 0xdd612a820906ea 0x1d8c330c4770c69 0x180c33987c50c0a)) (q (w 0x4642028ae713ca 0x22c429580770026 0x13fc46788cb102a 0x188c4c189e300ba) (w 0x18d421c829c8dd7 0x19cc33587630d6a 0x180c34f86a30c0a 0x27140e78405042e)))) (q (q (q (w 0x2bd4295807710f2 0x23a447688c7116a 0x260c27d86eb103a 0x9541ba862313c6) (w 0xdd6104854100ba 0x271253dc54114f5 0x22d457a827300ee 0x23c4572c62313c6)) (q (w 0x23b40e7887914f6 0x85411482170412 0xa6435a866b0d46 0x21d253dc05d06ea) (w 0x73c375801304e6 0x205444788b100ee 0x13fc2808623119e 0xa1454982768dd7))) (q (q (w 0x28b416582c702de 0x14845584af580ee 0x230c46088b30c0e 0x19a43aa829515ea) (w 0x140427e81c30d66 0x1a8c10b8a7b0dd6 0xdd414c86b50cd6 0x237a375c54100ba)) (q (w 0x209c46788bd15b2 0x13fc28084fd1146 0x73c375867c9563 0x19ac35182171562) (w 0x1741ba82990d6a 0x1dd43aa437594f6 0x4642018a888cfb 0x278c03a88d7138a))))) (q (q (q (q (w 0x27a442183ab0a0a 0x100c54546eb912e 0x20f403a812d0232 0x1ffc56b49e993ae) (w 0x13ec4f4807b00ee 0x13f428089eb13ae 0xdd61ba8a7b8dd6 0xdd61ba819514f5)) (q (w 0x1acc31a84390535 0x1d5433986690ec6 0x251431a4a7b8ea6 0x17b421f84330536) (w 0x2bbc43c443f94f6 0x1ec21f825504c2 0x278c46388b50c0e 0x23ac310862711e2))) (q (q (w 0x2bc253dc37511e6 0x22c443a8a8980f6 0x13fc2808815111e 0x227c544887e9517) (w 0x2a2c31388bb1046 0x2b14280825504c2 0x2b6446e4a8989fe 0x189c45d8823113e)) (q (w 0x1762558c50109fa 0x23441098ad78452 0x18f41ed859d0b02 0x17b41f084b1096e) (w 0x1a7c3a987730bd6 0x1d8c3b286730cd2 0x1c43cf805d0c6a 0x22c403b89a70232)))) (q (q (q (w 0x1f122c0c4ff0a02 0x27ac2c084771446 0x22c403b89a70232 0x23544c184ff0a02) (w 0x13fc5628ab1119e 0x16061ba8a7b1512 0x2b14544c60711a9 0x189c303890e9563)) (q (w 0x13fc56285811562 0x21621bac37514f6 0x215c401885d15b2 0x140427e83750c56) (w 0x29ee0e782168b03 0x46456cc0d50285 0x216c03b89a715eb 0x13fc2c089831162))) (q (q (w 0x27122c0c3750a02 0x260c45a807715ea 0x160442f862b13c6 0x9c4578437586ea) (w 0x2bc62ce85d48b03 0x2a862f58aa1053d 0x2bfe3aa87750e55 0x1124f4c88b13d1)) (q (w 0xac0a14b0386d6 0x2c1e31288d2960b 0x188c4354b0990b6 0xc02584cb090c56) (w 0x1a585c21312ba 0x2b1232bc6590cae 0x354009465984c2 0x251c3bb4b0d81b6)))))) (q (q (q (q (q (w 0x2ac43208477128f 0x43c0a24b0f91aa 0x2c4e4de872a9623 0x2af63b88abd0c85) (w 0x2af435082290421 0x1af435f86730cd2 0x2af60e781950572 0x52258ac0350779)) (q (w 0x17b2349c1190d26 0x27741084b178c0e 0x4644e24b198d86 0xa744a286369637) (w 0x2ace5598982928b 0x1fb258ec81d14d1 0xbfc0a68145021e 0xa7435886730d9a))) (q (q (w 0xb5458e87c90182 0x260c56d8ab310f2 0x79a559c85f118e 0xc40a34adb83ea) (w 0x2c7e08c89c5163b 0x1afc590c7750d41 0x73c58c8a749647 0x2c7c1138843032a)) (q (w 0x217c476881d15b6 0x260c0a282ad0452 0x13ec1ba8ab315ba 0x2b7253ac8f31306) (w 0x23c4303843f04c2 0x217c53a88eb0c42 0x231c479898306ea 0x2ace586814694eb)))) (q (q (q (w 0x13ec1ba881d14ea 0x20545594a759306 0x2c541134ab389fe 0x89c56d822495bb) (w 0x2c3c55e883f15b7 0x51c06680310f8a 0xb542688ab310b6 0x43c0098a2b0fd2)) (q (w 0x233c07d811b0232 0x29d427f88d5102a 0x5144c184fb06ea 0x5b41134a7586ea) (w 0x2af656d8ab382d6 0x2aea56dc9910571 0x13ec53a83751566 0x14843038aa69577))) (q (q (w 0x208c41787db100e 0x271400988271006 0x4640878a87135a 0x189c31583750236) (w 0x2a9e27d8a750c46 0x181c40382611541 0x1ffc16581950a42 0x209c4018823105e)) (q (w 0x2ec0b6816f1066 0x2aec55381491572 0x188c313862b06ea 0x1f9a419c4fb14ea) (w 0x2a6630385011532 0x2a8647885011181 0x2a9e42f850110b1 0x2aee461850111e5))))) (q (q (q (q (w 0x2b32587c11b0961 0x2a8454c8b19903a 0x20cc55d8b110c46 0x20ce53a837509f6) (w 0x2bcc27e85011165 0x267456987c69533 0x238c303862b10ba 0x238c290862309fa)) (q (w 0x189c27e88df11ba 0x125415b4ad38c46 0x1dc436082d50c82 0x1d4c3ab86730cd6) (w 0x28c224ac2610bd6 0x35c4e24af3950e 0x2bcc0a48b1f81ba 0x1484303849510f2))) (q (q (w 0x217c47588f111ae 0x2b4c44b881d11da 0xdd441989f91532 0x29d431186270c56) (w 0x125654f858c86eb 0xaea419c45f0c69 0x65410b4a7584c2 0x19c633886c6953f)) (q (w 0xb642ca859d0c85 0x23543f4852d09a2 0xefc1a6834f1196 0x181c32046c789fe) (w 0x1f9c26882d915a7 0x4c3638af39576 0xdd427d8119021e 0x1faa363c5df0a02)))) (q (q (q (w 0x26fc31f810b05b2 0x16541a686070b3a 0x224c313852d077e 0x260c4fb89f91532) (w 0x177c27e83750d8e 0x134416c86408d8f 0x2c9e06e8146964b 0x2c943f5810b137e)) (q (w 0x13f44c189f90c0e 0x2ca635e86730ee2 0x2ca41c4810f15e5 0x5b428083750d8e) (w 0x51435e86730ee2 0x275c54f88dc8d8f 0x1dc4e54af380ba 0x2ec0a149cb8712))) (q (q (w 0x1acc130829b1653 0x20f2595c6bf0cd2 0x464009807500ee 0x2bcc27d816d1656) (w 0x19a435086c70c4e 0x13f428081c30d7e 0x14b41c485949657 0x78c47b88bb03f6)) (q (w 0x2cac1048217032a 0xdd43138af309f6 0x70c0b6850109fa 0x19a435082ad0bbe) (w 0x2cae363805d0d7e 0x7ec2f5851f0b29 0x6541c481e31562 0x27ac4588209042e)))))))) (q (q (q (q (q (q (q (w 0x13fc28083751306 0x98415681c302da 0x1d5c35f86690d42 0x1b1c02e86c10cd6) (w 0x267c33087c28d8f 0x1b1e59586c6965b 0x50c01580d70259 0x5b428083751396)) (q (w 0x5b427d8ab909f6 0x50c03b8ab49657 0x2cac54c8893028a 0x102255ac16d09fa) (w 0x12cc20e81430152 0x22c41c48b2b896a 0x3ec55a8983111e 0x14041ba86c714ea))) (q (q (w 0x1b1e2ef81c309fe 0x2caa55ac0a90285 0x22c443a83890236 0x14041ba8983111e) (w 0x1b1c54a8b2b89fe 0x2b2c0a14b2f8bbe 0x177c3638b2b165e 0x2a92565c4fb02da)) (q (w 0x21cc009838900ee 0x13ec565811b0232 0x1b1c595850106ea 0x2a1a565c16d0bbe) (w 0x13f45168b2f80ee 0x2cce05d81489663 0x1a7c3588af3053a 0x1f1c33087630ce6)))) (q (q (q (w 0x21040ca8b311382 0x237443b860703c2 0x189c56589f91532 0x13f41ba86c71656) (w 0x1b1e2ef81c30a02 0x27064c1862b10b9 0x78c009807b1549 0x7ec551811b0232)) (q (w 0x2a8e29683890b2a 0x18ac313886310b2 0x1ec1dd4aa582da 0x2cac15681e31597) (w 0x18a4296859503f6 0xe24465816d10b6 0x177c27d8aa51162 0x1b1c4e084ff0a02))) (q (q (w 0x2782363c37509fa 0x12d420283bb00ee 0xeea552c3750712 0x2cd64d38af380ee) (w 0x234c1c48aa50232 0x1b1c28083751162 0x240c5514b3789fe 0x13ec59b86231182)) (q (w 0x15040b6850106ea 0x2a8e27f86c7158a 0x2cde4c1862311c5 0x1b1e27e86c71546) (w 0x20bc1c4852d0b35 0x153a551c8c11206 0x1ca441f8b39832a 0xcc401a8673044e))))) (q (q (q (q (w 0x1dc32183bf0ee2 0x28ac3f489a705b2 0x46c08c810f096e 0x17ec2ce84b5095a) (w 0xe242cd85990a3e 0x2a8c31188d51162 0x2c242a08b3709f6 0x140427e8375158a)) (q (w 0x18f2394c6c709fe 0x19cc2598771096e 0x17ac4f087530232 0x216c1df826100ee) (w 0x1504314855b1562 0x166428f852d0b3a 0x22c459583890b36 0xdd4465881511aa))) (q (q (w 0x177c36384ff0a02 0x14b22adc4fb0e52 0x2cb2551c1710a72 0x18f43b986690eca) (w 0x167420184b1096e 0x2aec28086070b2e 0x189c551859b0712 0x1b1c2ef84fb0ab6)) (q (w 0x50a595c72906ea 0x14044088b2b12ce 0x189c551859b0712 0x1b1c2ef84fb0ab6) (w 0x2adc0a4872906ea 0x166c28083891022 0x1ca42ef86271546 0x13ec2ad83750d8e)))) (q (q (q (w 0xadc4a7877092cf 0x98416c8b251657 0x46c08788730fce 0x2aec303896701f6) (w 0x2a8c2cd8389154e 0x13ec2ad862b0c4e 0x177c363850106ea 0x2a744ce44fb8e52)) (q (w 0x17b433083e10f8e 0x19cc33487530eca 0x181c44987710ee6 0x13f4598887704c2) (w 0x1d4e03b81468ab7 0x2c943f5810b137e 0x181c59888770ab6 0x13f44498819156e))) (q (q (w 0x259e268863c8ab7 0xe8455b855b0285 0x189c29685970b36 0x2a6444988191382) (w 0x13ec4c189f713f2 0x13f436387290bbe 0x19b435b44fb86ea 0x1b1e12a8ae88ab7)) (q (w 0x1fb416c8b2b0c81 0x9844e2810b14ca 0x207444b8a3110f2 0x2a1c394c0fb11e6) (w 0x23cc3038b1f0286 0x18ac42f862311e2 0x1dc4c18a9909f6 0x181c58f81430e52)))))) (q (q (q (q (q (w 0x18ac311885f11e2 0x13ec47989831532 0x11740178acc8e53 0xe2445a89e31066) (w 0x17b425b83e1095a 0x1d8c3b887570c82 0x1af436086730cd6 0x225c1ba8261056e)) (q (w 0x1ca427d88f3103a 0x27e60e182b88d7b 0x188c4f187531169 0x1af627d86bd11e2) (w 0x22d4543c38915e5 0x13ec1ba862b13c6 0xe241df4a9d8e52 0xcc4f188b51577))) (q (q (w 0x27141ba813d01ba 0x2ba627d87290232 0x22d4592c3890775 0x13ec394837513c6) (w 0x188c30388f09657 0x22d403b8b2a965b 0x2ba435e8b2d13c6 0x271416c8a9d10be)) (q (w 0x46408788790fda 0x1ca427d88f30236 0x2adc0a146bd81f6 0x1af4574c81d153b) (w 0x10fa595c4fb112e 0x2cc61308b2d8c0e 0x278459dcab50969 0x278c45a80770712)))) (q (q (q (w 0x1ca427d83751656 0x2a9445a4b2b8d7a 0x116405489e30812 0x2cac27d88970292) (w 0x1af425a84b3083a 0x278c45a4aa58e52 0x5245528389156e 0x207439486bd1656)) (q (w 0xdd61ba84fb112e 0x13ee45a84ff1161 0x1af64f189830712 0x18da394c3db117d) (w 0x204454e4aa58aca 0x1af41c483110a02 0x2cf62d985969657 0x85c48e81c311de))) (q (q (w 0x1ad433586a3042a 0xdd442181950532 0x19b633686d2923b 0x1af41888b2b15d1) (w 0x1af458f81428da7 0x8a42ed88e095d3 0x18dc10a85630aca 0x19cc33587630d46)) (q (w 0x2a72358c6b10d6a 0x1b4c57484fd1032 0x2472369c6bd0622 0x2a8c02e806900ea) (w 0x2714188862711d6 0x46c43c82610232 0x23c4315885f0da6 0x1922574c6bd0c46))))) (q (q (q (q (w 0x70c1134b2b8c0a 0xb4c5714b3f8316 0x20745748acc95c7 0x1d32574c3110d7a) (w 0x1d36181866d8cda 0x2474518826110f1 0x17403d807100ee 0x18ac42f8aa3028e)) (q (w 0x188c478862711d6 0x1af4369881d156e 0x24765748a990622 0x2ba640883891031) (w 0x117414c845f0d61 0x65443b80ad04c2 0x23744eb8a2d137e 0x1dc1da89c1166e))) (q (q (w 0x51c02e86270712 0x13f42808ae9156e 0xc4435e86d3123a 0x20f40a98a9a8d63) (w 0x1f9c03480750f3a 0x22ec08c810f0026 0x1743588a99154e 0x2adc313862b028e)) (q (w 0x247427e850115d2 0x1ac618886bd0da6 0x1af630282cd0c99 0x2b8a369c5b30c91) (w 0x272c55c491d84c2 0x78c03a80129397 0x2adc0a1811b0232 0x16540b685bb159a)))) (q (q (q (w 0x188c3138aa30b36 0x2ae613085ee9537 0x14b2574c3db0f3d 0x14b25a0c6250c52) (w 0x78a5a1c171062a 0x51c03b807b145a 0x5b454e816d156e 0x166c54c84fd1126)) (q (w 0x188c5a185950b76 0x1ac44fb89830c4e 0x28c40f14a9d86ea 0x50c0a3807700f6) (w 0x2a6454e8897163e 0x16542dd859b02da 0x260c31386231686 0x2a761ba86b113ee))) (q (q (w 0x272c551816d0b35 0x12d418986270c46 0x284626f8a109397 0xd2458fc9f10969) (w 0x14044454b4388aa 0x278c27d4b45912e 0x116c01989e089f7 0x2d1454d84fa968f)) (q (w 0x4645a383bf1693 0x1ac41ba8145028e 0x2d241ba4b4b953a 0x78a5a4ca9d0d62) (w 0x46c2cd85950b76 0x2a6c4e5880d062a 0x2a6e08c8b3a9397 0x1dc03d89cb13c2))))))) (q (q (q (q (q (q (w 0x2a7435883751692 0x18744c746b19696 0x109430e49cb8306 0x11ec065845c93c3) (w 0x6545754a9d8022 0x17a42ce8b2a9677 0x2d264e581e49657 0x2bb416382e904ed)) (q (w 0x12dc302864c9697 0x2d3e08e84b0969b 0x1cfa519ca330569 0x1634361873f8e9e) (w 0x23c443c81cf14ea 0x193c14886488d87 0x7dc0fe822296a3 0x2d560d9822296a7))) (q (q (w 0x89c0d980310359 0x13f440c4b578446 0x156c3974819903a 0x2d6655e88428ab7) (w 0x23a45a1cb43065d 0x2d0a5adc30f103a 0x2d6c28088111172 0x2a6425684df09c6)) (q (w 0x115418783750776 0x1924148861c88ab 0xca4408c3a10c9e 0x2a641c688b90952) (w 0x2d0e31186b106ea 0xe3c194839f1021 0x188c358837513ee 0x153c5898a749023)))) (q (q (q (w 0x201c2908195039e 0x208c4178ab30ffe 0x28b400988271006 0x13f42808b43069a) (w 0x188c313862b0d62 0x204408c80fb0662 0x116c0a4830f08aa 0xd43618b5893ef)) (q (w 0x23ac47889c50a42 0x27dc08d88ed10be 0x11541b788110232 0xc3c22d814901f6) (w 0x188c313862b0d62 0x116e13082b688ab 0x2c6428083bd1685 0x13f44e046c388aa))) (q (q (w 0x1b0e36181449023 0x12d24e0c7750e75 0x4b24fbc14908b2 0x2b32589c9c50a02) (w 0x27dc08c8b130016 0x115436183bf1532 0xc441df8b448d87 0x12b222ac4550d86)) (q (w 0x13ea361c4df07f6 0x51a4fbc4550776 0x11544c18693168e 0x1a4e22a84fb077a) (w 0x27dc34984a90289 0x180a22ac4551306 0x1cf2349c6210a56 0x161c39ec7570ed2))))) (q (q (q (q (w 0xdbc1f0859d0bd2 0x1d5e25984b10c9e 0x1cf62f4873d0b19 0x2aba4fbc6710569) (w 0x18a442d866104c2 0x73c39e8521119a 0x101405788d31516 0x12cc258836f07c2)) (q (w 0x233c46389e313d6 0x1dc00981190d62 0x223c22a84fb102a 0x15cc2ea473d9306) (w 0x2b361ed88d1155f 0x464586cb0d0285 0x13ec40a80770026 0x2c664c1888f08aa))) (q (q (w 0x6543b1878115cd 0x233458c885b0cc2 0x1cf45088647159a 0x27ac02e8375059a) (w 0x232c35888cf13c6 0x4c08c80710f3e 0x115427d881500ee 0x1cf64638983111e)) (q (w 0xd142b9852f0ac1 0x62c0ca88cd0c42 0xf6c33988d115ce 0x27ac02e86610ec6) (w 0x46435888cf13c6 0x231c40a80770026 0x115427d80710f3e 0x260c44788cb1422)))) (q (q (q (w 0x2c3442d4acd86ea 0x4c08c8acd15cf 0x260c447881500ee 0x2332566c45509f6) (w 0x10c2e0852106da 0x12240bf81830eae 0xff430e88d3065e 0x193c32683b5080a)) (q (w 0x1cf456684b30962 0x1c446586b1119e 0x1dc009811913aa 0xdd44478455102a) (w 0x1cf607184fb1306 0x2bac2b9818b0ac1 0x814545832f0b82 0x193432480af07fa))) (q (q (w 0x27ac02e86b10962 0x4644ea89e308aa 0x1d5e27d898306ea 0x15cc02181b50ac1) (w 0x28442448aad06da 0x233c1ba875709be 0x38c4c180770026 0x115427d80710f3e)) (q (w 0x231c39e8ac50c0a 0x1ac446586210a5e 0x18a442d8815111e 0x28442594043919a) (w 0x233402183b5068a 0x4c08c88cb06ea 0x115427d881500ee 0x260a021c983111e)))))) (q (q (q (q (q (w 0x205403b80131536 0xdb622a888f09f6 0x16341098b210e75 0x73c5498a8a8eaf) (w 0x233c46389e313d6 0x1dc00981190d62 0x223c22a84fb102a 0x1b1c3494a8b9306)) (q (w 0x2c242028195153e 0x260c02e852111a6 0x1ac446789e313d6 0x205403b80131196) (w 0x1814447845509f6 0x1b1e54580430e7a 0x19a43508a9f15cd 0x2a2c363858d0e76))) (q (q (w 0x174021836d06de 0x278c4f586b1119e 0x205403b80130232 0x260c447845509f6) (w 0xdb608c8a228087 0x13ec40a80770026 0x1f144c1888f08aa 0x1b1e54a80438086)) (q (w 0x1b1c08c8a2d10ed 0x50a39ec00909fa 0x2439e88791462 0x10c06b8011001e) (w 0x200c5488aa68e7b 0x18ac5a5480390ae 0x46c16548158c46 0x5bc40c880713c7)))) (q (q (q (w 0x271427e89be900f 0x21ca40cca9900ee 0x21e4009850100ee 0x28c6403845510e2) (w 0x2064518811b1029 0x201c22a86b106ea 0x10c1048a95100f 0x82439e8806902b)) (q (w 0x13f443c473d8086 0x28c608c811710ee 0x1cf60e181cf0e79 0x1dc00981190d8d) (w 0x13f428088df117a 0x1cf447688a3104e 0x245a39ec4550d62 0x8a42ed4a8b87b6))) (q (q (w 0x23ac27e88dc9523 0x2046408885e9533 0x29d447884fd166d 0x2a7c35086690d7e) (w 0x3ec08c8a991022 0x18ac22a805d0d8e 0x1cf402186230c4e 0x1b1c51888148d8f)) (q (w 0x2046214864e8d8f 0x7dc4c781fb1396 0x3c36381e5030a 0x10c31186b106ea) (w 0x60c13b46c78412 0x7a40f2811b15da 0x2056311862b02da 0x272e18883130969))))) (q (q (q (q (w 0x2a7c47585011175 0x29d435f86690d42 0x2a3c5894a319542 0x3ec0a14a758026) (w 0x37403b8a311533 0x188c313805d14ea 0x2054403862b1006 0x82435884551032)) (q (w 0x208c59d882e9463 0x20544038a31104e 0x1cf436388031032 0x115402e86b10412) (w 0x10c31186270c56 0x1be63b686f88d8f 0xc6c1f8873d8db6 0x296c55b8a389007))) (q (q (w 0x1dc03d87ff1076 0x13f428089e913ae 0x1ac402186c70dd6 0x181431a404388aa) (w 0xa7412a84390d26 0x19ac3b186b50532 0x2a7c34f86a30ce6 0x2b942028a2b039e)) (q (w 0x23b4474805d0c5a 0x207400982090d62 0x13ec27f889700ee 0x65414a85411306) (w 0x141c22a843113d6 0x158c2a445018086 0x19a42ed872b0d27 0x8a411a873b11de)))) (q (q (q (w 0x12d41b787570b1a 0x1e8c02e83e1087a 0x14844c1811900e2 0x28ac0e7862511e2) (w 0x824280885f0b02 0x207427d80770026 0x1ac427f88ed112e 0x141c22a843113d6)) (q (w 0x8c4109443d8086 0x1c43d1805d0d8f 0x217c2c08a2b039e 0x1dc00982090a02) (w 0x23b444b881d09f6 0x10c44f586b109fe 0x1bae021850708aa 0xdfc36d876d0ddd))) (q (q (w 0xd5415c80ff0636 0x139c50882cd0fda 0x181430484b30c96 0x17a41b7859d072e) (w 0x1cec3aa858d0b12 0x1bac35086690d7e 0x28ac29081cf087a 0x217c312858111e2)) (q (w 0x225428183750a02 0x1ac447688e911ce 0x46428389eb0412 0x225c03b881d0026) (w 0x260c22a84fb09fe 0x2bba07fc0430862 0x27ac10486b11526 0x207400981190a0e))))))))) (q (q (q (q (q (q (q (q (w 0x115427d889700ee 0x10c27f84311306 0x158c1a2856086ff 0x10e432686371422) (w 0xa6c0c58605059a 0x984575843f056a 0x1d8c35a837f1456 0x1a7c35186730cd6)) (q (w 0x141c4f5805d06ea 0x188429788f111da 0x225c40e88e90d62 0x10c44c1845509f6) (w 0x3fc475862910be 0x174363804309fe 0x1c43d1850713d6 0x13fc218845509f6))) (q (q (w 0x28aa1bac6bf0086 0x1ac447681cf06fe 0x10c422a850713d6 0x1f2221cc04309fe) (w 0x9844f2829b0182 0x19a4359837f1456 0x217c478843906ea 0x3fc47586290c42)) (q (w 0x207403b80130232 0x13fc4c184fb112e 0x10e22a80430862 0x145207fc6071185) (w 0x1ec52d437589b6 0xe2425a437f80ee 0x10f603b897e8873 0x158221fc119138d)))) (q (q (q (w 0x5b457644558ac6 0x8c43d644fb8596 0x8241198501909a 0x140648f85008b03) (w 0x1452334c59f0c85 0x19ae197841b083a 0xcba339c7690e59 0x108c197469f89b2)) (q (w 0x1ad608c81488d63 0x17542ec81bd0af1 0x11e423e832e8d7f 0x1bae1b1832e8d8f) (w 0x1172377c6c70a35 0x167456b472b8d8e 0xe7c252872a8e5b 0x1cee4a6854a8e57))) (q (q (w 0x1a7a3aac41d065d 0x283c3b5475789ae 0x20562368634900f 0xa7240ccb2b0b0d) (w 0x10a2adc54d0ab6 0x12a428c481d8a36 0x25fe39f858a923f 0x167c10989e70c85)) (q (w 0x1ec1df4983839e 0x6544038aa493cb 0x26fc28189a6900f 0x1f043db801293cf) (w 0x22e428288da8f6f 0x249e493829c93d3 0xc6c0038af70db5 0x95c12f8af893d7))))) (q (q (q (q (w 0x1914148861e9457 0x5de0bb80128c8b 0x28c64df85050259 0x29d63e185050f8d) (w 0x2a6e3d083d111c1 0xc8c194848b0a35 0x22cc28188b09543 0x2940a34aa793b2)) (q (w 0x232c28388b8959b 0x4b428389a695cb 0x2bae212864895cf 0x2bb644785071115) (w 0x2bbe3cf85070f39 0x2bde41e8507107d 0x2c364688507117d 0x21da589c1951199))) (q (q (w 0x1fa258cc8750a06 0x2372590c8c50202 0x2102595c8cd0a06 0x1f1a59bc83f0a06) (w 0x1f3a59dc7c50a06 0x140c4704b43832a 0x14e42954b4591a2 0x2d1e05480e08a57)) (q (w 0xc02513ca270a25 0xe241db4ae195c2 0x2d6626d864c9697 0x2d6e14d89ff0605) (w 0x9a40ba4b5d906a 0x12d41cf84b084d3 0x19544a4863496bf 0x144a5b0c6071293)))) (q (q (q (w 0x1c343c14b639296 0x2d9e32a849d16cb 0x14b631186270a59 0x2da61b8837913d5) (w 0xbfa5b5c38d0959 0x17e430e4b6d85c6 0x27f417f45f98512 0x170e1d285c293fb)) (q (w 0x17ba5b7c11b0589 0x10ba5b8c58d0566 0x18c2217c45708a6 0x161a22bc5630c0a) (w 0xd9c0234b738b3e 0xf8c4f540478052 0x120c1974b7587da 0x8a45364b77890a))) (q (q (w 0x2dee181863716f3 0x176c2ea82010b85 0xa2414882c296fb 0x2e0625e84a096ff) (w 0x18d25aacb55044d 0x2e162328b838c0e 0x26ee24f89bb0a25 0xe0433286cb0de1)) (q (w 0xf6c3c94381800e 0x19be33787068de3 0x16cc5c3c3cd1099 0xf1c18d4b8990a2) (w 0x12f45c44b8b8dca 0x2e3625b8b629713 0x1c1a09cc1390fb9 0x19523c4c6550f12)))))) (q (q (q (q (q (w 0x13445b14b8f8f06 0x214417787dc9723 0x2e3a5c9c4bd097e 0x18f45cac7730eea) (w 0x2e6625e8b62972f 0x1dce3b987750f05 0x144a372c6e50635 0xb6409c47759712)) (q (w 0x1e0e28a88428273 0x152432a8a0b0e5d 0x18da397c84d0aca 0x21342b28549129a) (w 0xd4c1db4a0b9092 0x1c1a5c4c83b0c46 0x1dcc3214b9b8e3e 0x2ec22547738caa))) (q (q (w 0x1e143b481470e0a 0x2dd23c2c5050caa 0xf041e38379018a 0x1c1c1d9844b0886) (w 0x25cc02e871f0dea 0x21143fe88390f0a 0x1e1628286f5866e 0x20fc5318625106a)) (q (w 0x1ee4241851a973b 0x1c7c383844b0182 0x2e7e282833712e6 0x188c41f8b9d1086) (w 0x21244208b89107a 0x1e2a5d0c625106a 0x195415d8ba38ce2 0x2e9622f851a8577)))) (q (q (q (w 0x188c5ce88431742 0x21244208b89107a 0x2c7e41d87ff163e 0x18f25c4c7650c69) (w 0x18142ce84bd128e 0x21043c1861510a2 0x1e0a5cec429084a 0x10a45ce8ba194c6)) (q (w 0x2a4a5cec623084a 0x20ec3ff80130156 0x2ea61e6883c974f 0x163c5ce8ba70c05) (w 0x1b6435d4bab963e 0x195414d878b0d77 0x1f725d6c0c10db3 0x146c4214baf85b2))) (q (q (w 0x20ec3ff89f09763 0x20dc16c877293e3 0x10a43ee8603130e 0x2ece41d84b709c2) (w 0x12c25d0c45f1741 0x2ece57b8bb313e2 0x185425880ab0c05 0x4c5d9885109be)) (q (w 0x163c3118bab0712 0x167441d87ff163e 0x2eae0ad8b62963f 0x210c4268af31751) (w 0x1dc44b387dc9767 0x19543bf8781021e 0x2bdc3c188510b3a 0x2e7425684b10712))))) (q (q (q (q (w 0x181421286150852 0x1e1441e44258c46 0x189441a884915e6 0x2c7c311883f14c6) (w 0x51a3bfc8411086 0x259e1de87858066 0x21341ed879300da 0x2ed621e87b8973b)) (q (w 0x180c12a8bb7975a 0x20ec3bf858f0716 0x20fc31288350652 0x188c59b8b1f084a) (w 0x2bcc5cf883c8eff 0x20fc31288351092 0x1dfc3118841163e 0x51c01180f2973f))) (q (q (w 0x1ee428a842b019a 0x20fc5cf845f08da 0x10ae3bf8623163e 0xe2c004837f12cd) (w 0x2c7c194883b0856 0x166c16081e28857 0xb0c41b42c18bfa 0x16443b982cd05b2)) (q (w 0x2ecc2db82c10c06 0x135c42887dd0086 0x12b436184b709c2 0x10942ce87ff096a) (w 0x1452160c42b163e 0x174534459188be 0x1e1c3a786f30766 0x1ffc5d686550f72)))) (q (q (q (w 0xcdc41f88351076 0x180c41e8af704aa 0xb041b7858f0712 0x188c41f84250856) (w 0xb0631088490c4a 0xd4a212c0710f25 0x210a1a9c3b715e6 0x20f41e6842b8a32)) (q (w 0xe941d0862306a6 0xb0419785b5109a 0xb0631088471076 0x3ec09281370fb9) (w 0x190c24f85fd859a 0x1c5c3b8870f0eea 0x1c0438287810ed2 0x1b0e41e83370886))) (q (q (w 0x21341e68b9d1079 0x1c8c3b686da8de7 0xf2430785270636 0x1cc44a085490db7) (w 0x1c1c3c0871f0ec6 0xcdc2b284430e02 0x211c41d866a8e03 0x1c1e2b285488cd7)) (q (w 0xc6a380c3c30e01 0x1c41dd46df8dbe 0x2bdc5d087008e63 0xe941a98851107a) (w 0x1ff441c83a10b72 0x21242be883b108a 0x4a380c84d107e 0x1e0c41d87ff0de6))))))) (q (q (q (q (q (q (w 0xcbc1ff841b083a 0x177c41d88470e02 0x188c31082c107c2 0x12741b783528de7) (w 0x1c0638287690e1e 0x1c0422380c11769 0x20d441d87ff0026 0x12f436184bd107e)) (q (w 0x20fc424859d14c6 0x10744208b370f06 0xffc1fd84210836 0x16cc2da8851065e) (w 0x188431286230de6 0x20ec42382c107c2 0x70c1b785988583 0x1b0e1c2835287ff))) (q (q (w 0xcba379cba91076 0x136425647018d86 0x1bcc4264705870e 0x1b8e371831a8de7) (w 0x19523a7c14d05fd 0x57421247738f0e 0x211c16086be8eeb 0x42c03480128eff)) (q (w 0x1f743c98ab7028e 0x1ffc0aa815d1342 0xc6a3c0c4311076 0x1c7c388473d8e7a) (w 0x1c7e5d186548e23 0x21223c1c9591099 0x1e0c424472f8e5e 0x1e1e35f884c8f07)))) (q (q (q (w 0xcc41ed84250779 0x1652212c84d0e5e 0x17f432047ff8716 0x1c3c3bb85131702) (w 0xada2fec4bd0e36 0x135c421470f8e3e 0x20fc59b84ff12be 0x268627486488e3f)) (q (w 0x19244284a698c2a 0x2c7e07d849e956f 0x2d9632a8b65093d 0x2e7628c84230a35) (w 0x180c12a8bb7174d 0x189441a84250a3e 0x2e74421884d1752 0x211c35f8623107e))) (q (q (w 0x1b6c39744258582 0x21143fe88390f06 0x1b6e4268849066e 0x1b6a3c1c9d30c91) (w 0x20f41c8857d174a 0x1c043c188510d7e 0x188c41f82c10bbe 0x211c41d8425065e)) (q (w 0x210c35f86f2973f 0x211c212832f173e 0x109631182c11076 0x211c57b871f0e01) (w 0x2e944ac46f39076 0x10943028849109a 0x211c35f86230de6 0x17f4428471f8582))))) (q (q (q (q (w 0x210430a842d0852 0x20f41c28389065e 0x25043b38769079a 0xdbc302883b108e) (w 0x1c7c4218a630f0e 0x211c21285f10b2a 0x188c37988490582 0xae441b44258c42)) (q (w 0x17f63c48442885b 0x2a8a335c66b0849 0x5c429546f3862a 0x6a60b581a88a57) (w 0x1872203c313080d 0x5c4297461d8a7e 0x9de0b782768a5f 0x78a205c3130815))) (q (q (w 0x5b40f341e382da 0x7960b681e483cf 0x10221c5c3110715 0x5ac0d644098626) (w 0x156629d8558835b 0x186a1a8c30f06a1 0x5bc13a461b8a7e 0x187e29f861e84eb)) (q (w 0xe3a0f4c16d03d1 0x14f42e0438f8622 0xe36188838c8b83 0x17122bdc53b0af5) (w 0x14ec2bc45c58a7a 0x1c7e29f89e08af3 0x17e23b3c1711681 0x10a432245f98a7e)))) (q (q (q (w 0x14b60b8852c8c8b 0x15c20ebc16503ad 0x14dc30945718a66 0x7660b281d88c27) (w 0x16c2133c16704cd 0x14d42d745b18a6a 0xfd618583f48b5f 0xfca1f8c30b07e1)) (q (w 0x5940ea43f38616 0x66e0b1819a83ab 0xcfa1a0c3070681 0x5a4292433f860e) (w 0x148e0b485228a4b 0x2e02293c1690a4d 0x2acc5ab478789fa 0xe06184838093c3))) (q (q (w 0x2da2551c16515f5 0xc443954ab38612 0x2bee27e8b988e57 0x26ea5a0c30b16e9) (w 0xc8c52349bb89fa 0x2d260b68b4896af 0x1a331c663000d 0x196c00346658cca)) (q (w 0x1e32f80068cb7 0x5d232fc68b02e9 0x1a3c0ba468b8d1a 0x5d634881748d1b) (w 0xc6a140c6af0501 0x1b8418d468f8dba 0x19563c586548637 0xa02340c7690d01)))))) (q (q (q (q (q (w 0x1db439142818ed2 0x1abe3b686e68d23 0x1a0a33dc76d0cf5 0x1db434a46838eda) (w 0x1a663b686988d2b 0x1a2a32dc76f0cb5 0x1dbc347468b8ede 0x1e3b080068d1f)) (q (w 0x1a3236ec7610dbd 0x1d2418d468d8e92 0x19fe38a867e8637 0x1bf2343c7150d0d) (w 0x1c5433146df8e2a 0x1b8638a86e28cc7 0x1a2233ac6cb0ce9 0x1b2c35646898d96))) (q (q (w 0x199636586648d5b 0x4a0b5c16b0025 0x5c4009417b82f6 0x5860b0801282e3) (w 0x4a0b6c16d0025 0x5e4009416f82de 0x1b2e405801282f3 0x4a371c81f0025)) (q (w 0x20bc00946e79046 0x1c5641580128dfb 0x4a391c7db0025 0x1e440094749904e) (w 0x2e00581888027 0x622007c00f0311 0xc342924189901a 0x148e18685228a4b)))) (q (q (q (w 0x1492293c30d0a4d 0x14c429145258a62 0x149e29885268a47 0x14ba3b0c3150a55) (w 0x6dc2ac452f8a72 0x1d9e18a87668ab3 0x19122fcc41f0bf1 0xc5429646458a7e)) (q (w 0x5c618a81708a5b 0x1b2a0b0c80902c1 0x226437146cb860a 0x62644d81888dc7) (w 0x1bf2373c89f0dcd 0x229c38a46fd9156 0x1c8e3f287228e2b 0x4a3a4c8a30e91))) (q (q (w 0xcac5ab40138f36 0x11a423086e08ed3 0x1dbe39285268edb 0xe7c35f85910db5) (w 0x16544288af7107a 0x17ec3c1883f0e02 0xca41c885f30c46 0x177c423883b0cd6)) (q (w 0x188421282c10afa 0x5f42bc85da8cd7 0x1afc36dcac30402 0x1e0e4a1895a8e03) (w 0x14623c5c00b02dd 0x12dc28c479189de 0x202e4e788508fb7 0x2e3a406c2d305fd))))) (q (q (q (q (w 0xddc5b3481f8e1a 0x209e56889409047 0x20ae2b4856b12a5 0x5140a1802b01c1) (w 0x256e5d78640905f 0x1b324e7c0ad09f5 0x24c424f4b579286 0x2e3c3b8870d0c82)) (q (w 0xdfc1de49319286 0x18d4504844696d3 0x2dd61c183529413 0x20ec4238b9d065d) (w 0xf240258b409703 0xecc250849d0332 0x19cc4d887110a9a 0xcdc4e6877312e6))) (q (q (w 0x213441e856506ee 0xe941cf86bf06a6 0x2114423883b096e 0x189441a88490ffa) (w 0x2cdc5c08391107e 0x19ac42588410c46 0x16f435f43918a32 0xe4426c85188cd7)) (q (w 0x3ec0a243919702 0x2e7e1c783b69733 0x17542ed82011585 0x193410285c09587) (w 0xb124d0c9a11743 0xb843334ba3821a 0xce419989ea974f 0x2ebe33287269753)))) (q (q (q (w 0xc0a5d9c1b10ccd 0xf245a04bb596ae 0xc0c49a8636976f 0x175411485631773) (w 0x2c52d4bbb8bb2 0x2408f4bbd801e 0x115e22b85d4977f 0x21325e0c81f0941)) (q (w 0xf842584bc38b3e 0x18841c84bc581f6 0x2f1e1f78ab28723 0x127a5e4c6d705fd) (w 0x30450449c39386 0x4044e186409413 0x15fc31e49c385b2 0x15fe50a849d0bd2))) (q (q (w 0x1d8c3b2870b14fe 0x16dc2ec47658c0e 0x19f412a85ec9797 0x1652498cb8f1262) (w 0x107c3264bcd8b3a 0xb8c4dc8640979f 0x26e60a88607098e 0x166c5e8c1fb0b89)) (q (w 0x3042234bd38b2a 0x2f5e016816a97ab 0x7cc2d786e10e89 0x1a2c39a857097b3) (w 0x2ebe5d785228e6b 0x2dca5edc069028d 0x181c290894114ce 0x12ac5798a5a94cf)))))))) (q (q (q (q (q (q (q (w 0x2f7631488348957 0x2a74069c0d314b5 0x2f7e06d8146953b 0x254a4e1c4c71385) (w 0x2ca25f0c5ad0b56 0x2e843244be381f6 0x2f4e1c48bd29743 0x2ada5f2c5b70bad)) (q (w 0x193a55bc6050c0e 0xa4430e4be78522 0x3ec12a82c48523 0x50c3888b1e97d3) (w 0x5b42f480cd0eb2 0x20ec2ca85990a3e 0x2df45e1863c8eb3 0x18c438885630ef6))) (q (q (w 0x212c1bb8765093a 0x270c41b8a250eb2 0x211c41f8aa107d6 0xe4442786070c72) (w 0x1f741cf83a5096e 0x299a3accb8109de 0x1654426884b06ee 0x189c29688490d7e)) (q (w 0x211c1d2839f0eb2 0x14645c08391109e 0x20f45c0880b08be 0x193a3acc51b1082) (w 0x1652148c6490522 0x7b42d84765873e 0x2ef23bdc58d0b0e 0x1cf41f9480b908e)))) (q (q (q (w 0x12dc5c9864e87e7 0x212437a883e9387 0x18943108623106a 0x1bd6420883d109e) (w 0x128c02880950cc9 0x1b9458fc3770b16 0x127419983390976 0x1c344e08443088e)) (q (w 0xddc4e68b8f140a 0x16cc197884b081a 0x211c41d859d0b7a 0x10363fe8839108a) (w 0x2ade25b8ab71291 0x210c41e83eb081a 0x110c1d6849c881b 0x27345c78a050e1a))) (q (q (w 0x1dec2f089489727 0x208c1f386dd0e86 0x2ef65c789c106ee 0x212c1bb85210b0d) (w 0x21245e1c59d0b66 0x103441f8627156e 0x2e3c4e083cd109a 0x18da206c83d1086)) (q (w 0x212c2d985d50ac6 0x24cc1e383c1177a 0x214441c8845139a 0x1bd420683cd109a) (w 0x2144420883d1086 0x13cc27a832e881b 0x50255bc64f0deb 0x8a41814beb80ba))))) (q (q (q (q (w 0x14445f7c5d917db 0x21241e6884d1786 0x2e3c36b89c10c4e 0x17ba5f8c83d0caa) (w 0x2fc44204bf38a3e 0x188c5314bf194c6 0x21445f88bf5909e 0x17640fe864e97e3)) (q (w 0x210c5f8840c97ef 0x2fc63338746881b 0x18143ee82f10c95 0x158c405863102aa) (w 0x17642ea824f049a 0x2d8c49983cf0f26 0x2baa5fcc851139a 0x189c4244aeb8846))) (q (q (w 0x2bac1484bc39786 0x2dc65b884a297f7 0x2ef61e383c11779 0x18f25fec15b05fd) (w 0x1e043dc4bff8b3e 0x300e0d781749803 0x11dc3dc878114c5 0x301e2d98bee980b)) (q (w 0x18f432081f30b5d 0x301c428860703e7 0x30141e086dd0e86 0x1b5c4268839108a) (w 0x11cc5c78a150caa 0x2f622d7c84b08de 0x2f6631e86410782 0x189c42485210ef5)))) (q (q (q (w 0x1afa3bdcb8f1382 0x2bf42ea4c058c4e 0x181c31e859d1813 0x2734499884d0ef6) (w 0x1d0c1bb8b8f142a 0x11bc2d783c10dba 0x20e44228a6308e6 0x16cc5fc45af879a)) (q (w 0x158c578477b90a2 0x2fe6318863d15e3 0x2734499877b0c0e 0x2ef23bdcb8f142a) (w 0x16bc3bd884b16c2 0xf344268839108a 0x1dee0ad8c008b5f 0x21425dec50b0b5d))) (q (q (w 0xc941484bc39786 0x14241d5840d881a 0x177c2488bc310a2 0x16cc58f884a9787) (w 0x10343fe88390b3a 0x110c19c83330dca 0x2f0c41f83eb088e 0x2e3c5cd87111382)) (q (w 0xeac41c884512e6 0x12dc2ef84910a12 0x12f442884b90976 0x2ef41e6884d0b5e) (w 0x16be311884e881b 0x2fd258fc3650ba9 0x1b7c3924bbd881a 0x16be20685ae9787)))))) (q (q (q (q (q (w 0x195c250804b0765 0x112c2a7801d1566 0x1b8450e87250a4e 0x19cc38689b30782) (w 0x27345c78973140a 0xcdc5c983e307da 0xd54310884917eb 0x20e4422857d0582)) (q (w 0x20fc206884f0ffa 0xeca600cbbd0b5e 0x302e19c844b002e 0x1441e383c11682) (w 0x27044d984a10b16 0x2e3c4b98a050e1a 0x30044258377139a 0x2e4c3fe88450b3a))) (q (q (w 0x30065de85af107e 0x1ffc5fa85291091 0x15f4212832306aa 0x1ff441c88451076) (w 0xf8442784910756 0xcdc2924bf59726 0x12c02883b30b1a 0x28743928c0b0cae)) (q (w 0x12841e383c10dc2 0x281438689c11366 0xddc4e68b8f12e6 0xf8c6008bf51096) (w 0x16bc41f8b9307da 0x10343fe8839108a 0x18844274b93977a 0x10362068bf59092)))) (q (q (q (w 0x16742d9858b1095 0x270c166842c9803 0x2d040268c010c9e 0x126460583b3078e) (w 0x27044d98443092e 0x2e3c4b98671140a 0x103419b8655139a 0x16bc41f83cd109a)) (q (w 0x12ec25b87fd108a 0x2ef45c984bd10a2 0x10b622b8648881b 0x24cc32a86d716f5) (w 0x2641fa4457939a 0x115a24cc4430896 0x2f722d7ca630a1e 0x43c0a04b938186))) (q (q (w 0x2f761d0838c977b 0x2ef605d805d1779 0x12c2605c73d0931 0x2a452d4c0d821e) (w 0x514258814300d2 0x1b7438984d4981f 0x16be2d78b8689ab 0x17ac2f4809d07e1)) (q (w 0x304639285228e27 0x1f7425b84011819 0x2d844274c1389a2 0x16bc20688411826) (w 0xd2401f80369827 0x62c4f880dd00d2 0xf3c1d687930a9e 0x14842c3836f0966))))) (q (q (q (q (w 0xfdc19786271092 0x16cc2de884b16d6 0x211c41d842d0b3a 0x19cc2d784b70756) (w 0x2e3c4e089cd1266 0x10344208c1310a2 0x2fb42ee4037970e 0x158c4c98b6b0b7a)) (q (w 0x210425b883b0c6e 0xf34287884d10a2 0x210442784010756 0x1b5c4998c13006e) (w 0x10342d78655139a 0xe741ca8586806f 0xde2858036807f 0x19340e982ef106d))) (q (q (w 0x18d437286050cca 0x2c043fe8839108a 0xeb4424858b1726 0x110c22383370672) (w 0x5545b587dd07c2 0x16742d985bd1096 0xf045c28851085a 0x281449989c1078e)) (q (w 0x20ec4e68b8f16c6 0x20fc20688410756 0xd2601b83cd109a 0xe5627381550fb9) (w 0x2d8c4998b8510a2 0x10344208349139a 0x2fd41a4c037107e 0x25243078c0a873b)))) (q (q (q (w 0x20e4422839d066e 0x28141a4883f081a 0xe761e083c7139a 0x2ef41d9836f0959) (w 0x112c1f081550fba 0x2d8c5fa83370886 0x25cc4d989cd140a 0x2d8c1ce8851072a)) (q (w 0x1034420883f0692 0x1dec5b14349806e 0xd261a48037072b 0xe7617f86d50a25) (w 0x7ce370874503e5 0x20e4422857d17b1 0x181c2e3846f08e6 0x169439e8712885b))) (q (q (w 0x18f4216884b0a42 0x27345c78a7d142a 0x213c30386271092 0x11942398839108a) (w 0x298c01b862308de 0x78a01bc349081a 0x12c432782bf03ee 0x2c7c54e845c885b)) (q (w 0x211c41d842d1422 0xfdc2528290885b 0x16542cb8387085a 0x10b62d986270de6) (w 0x197c1b985a90b0d 0x1bec1e0831a8b4b 0xc6e41c88450e26 0x34a2d2c5a51439))))))) (q (q (q (q (q (w 0x129c14840cb8196 0x2d242c382cb0b3a 0x98432b883706f6 0xfdc2f7825504c6) (w 0x1694065845d07c2 0x152c198833b0322 0xc6c317860b0a92 0x2124290862b106a)) (q (w 0x19cc53e89c10c4e 0x10b442589cd171e 0x20e44228847109e 0x1194239845f0ffa) (w 0x11dc3dc8a6308de 0x214420688410692 0xd245318623006e 0x34e3038bfe806f))) (q (q (w 0x187201bc037170d 0x32452d431b8512 0xb2c17681e48693 0x169608a82c4881b) (w 0xb2c163828504ed 0x1b561b489928b5f 0x1bee25980ad0811 0xca426c83870e0a)) (q (w 0x10ae01b842a8e0b 0x17b424f82b10c81 0x2e3c53e870d142a 0x256a389c4b7139a) (w 0x285421584b709ba 0x181c01b8843171e 0x146239ec851109e 0x1cf442083eb0e26)))) (q (q (q (w 0xdc421884f0c0e 0x1c4e41b883f10a2 0x24aa39ec23d1311 0x189441a477b85aa) (w 0x121422587b90182 0x2734502851b08be 0x20fc3108849066e 0x256e01b88430722)) (q (w 0x295432047138e26 0x12dc26e8b8f142a 0x181c01b88430856 0x24c254ec851109e) (w 0x21041f5842b096e 0x213c303883f153a 0x110a389c8510e26 0x256c3894931866e))) (q (q (w 0x146c22f8b608e27 0x2bc4e7495b90a2 0x1f7452a874e939f 0x2a7619b844a8e9f) (w 0x183c5f0823d05f9 0x2c0632186410c22 0x166c2ca81df0b89 0x2e1e23e851a970b)) (q (w 0x15cc56147598eb2 0x24cc5fc4b938646 0x13643ac4bbd942a 0x1c4c1d58b810856) (w 0x1c4c5c380371086 0x146a215c0371086 0xce455947138daa 0x111c226846117b3))))) (w 0x3ec07e81430176 0x2814386849f093a 0x21141f589cd171e 0x5fac3550ffa)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073939),(9,80274013601808),(27,783679667785293870),(31,1630361895557636173),(33,1835103),(35,109412682498185),(92,121508115734677),(101,968369587665166382),(105,14020088509202183315548),(127,1135020363647705166),(150,113259496652878),(156,36557583407940355795128713618502672430),(176,9798991907),(181,106663836270726),(182,106664104706182),(183,106664641577094),(184,15234908294),(186,14905419600110310195234),(187,106663970488454),(188,106664238923910),(189,106664775794822),(196,107214464712872),(205,10847144907794660253702),(212,819750800968704134),(213,1035923583082487942),(214,1035927981128999046),(234,10994520702001000833034),(235,10994736874783114616842),(236,10994736881380184383498),(241,102266259734699),(242,128654538801323),(243,128655344107691),(244,128655344124075),(249,517249969260297448407461202620828462153794),(279,1657386792527454249),(307,11289668611578937106450),(308,2312442300355490579888528234397714),(314,837769598330101906),(315,1089971177462849682),(320,15532680960609123450900),(328,1139543762471190740),(340,12416630936),(341,175925014822929),(349,423370803921633306),(352,8966185102140568354862),(397,134706416484531),(415,12027664488512367419398),(416,12027736546106405347334),(420,783710457936527406),(421,127008023109774),(424,1035941177416278150),(425,8486466158039662133442),(438,14698094739),(442,139103322202328),(447,113809252540462),(448,262466865186225991416331452422),(453,119860593524939),(454,128656686547147),(455,128657491853515),(456,1094498417932353582),(458,64986182708124816140599342),(462,3579091739248066789408),(504,12470404365078758055954),(505,2312442308819152052944432278290450),(506,12470512453668838203410),(511,129758143275051),(515,981902380739747986),(516,1089988771796639890),(517,1089990970819895442),(518,76473192018134937227346074),(530,8966176081197418266670),(533,1135002769917861934),(534,42041744306580179592927945495042793518),(535,73752592532275843088703636),(540,1058466323049865370),(542,13892788359),(543,986390583378493498),(554,1040455772025438313),(555,132497460101152),(557,11585073225236054728730),(573,8412692696941886718105),(586,1715930288477519914),(588,6937420966373282454330931436748870),(597,66196474082240843526324270),(618,2515266406971510306941989988876316),(637,1053945129088696474),(640,131953073455153),(657,194620672491619),(658,194621209362531),(659,194621209395299),(661,128658297348290),(662,15302680791),(663,133056612294850),(684,15637995687),(685,3837386676579804168214),(696,13282160193960348811304),(700,128108541313192),(701,131957033337000),(703,567652471836953652352421959925243681923154),(704,131951059410991),(712,15101296729),(722,986391685037965469),(727,8929066404872709161106),(728,13429788193594314162220),(736,1080994218401956012),(737,9298226494919463903404),(738,1135039063399170220),(764,16443400371),(766,423386749323591750),(777,13724936101522781667380),(781,138554908754100),(782,134706416484532),(783,138554908508340),(802,16443482301),(810,3539038),(811,14351864145614343323654),(812,459414444951658547),(813,14499438098204019736582),(814,837748151007264784),(815,14315123789751604543522),(816,206715971444761),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,14020088508102268911676),(821,9335137995266369102024),(822,3023169),(823,2810167),(824,3547451),(825,3449191),(826,3350793),(828,3514641),(829,3186967),(830,3416435),(831,3318039),(832,3449113),(833,3186971),(835,3318049),(836,3350817),(837,14499591230488700059682),(838,14794739135668052885538),(839,14499591248083033849922),(840,3187043),(841,1612416766616289350),(842,3186983),(844,3186987),(847,68917073748282960657318082),(850,2482270),(851,3547439),(853,963869287847886934),(854,3350835),(855,3187015),(856,8412710712439907877058),(858,120406590775438),(861,3547447),(862,139102985822269),(863,1085497268005273800),(865,71032878368517503877447874),(866,2842939),(867,8412728726839155589314),(869,9798991939),(873,1139544862318485724),(874,1139543212648243401),(875,3547457),(876,51680737902614),(877,76171219033846935994335432),(878,14647165200672710262850),(879,3318099),(880,14942313105852063088706),(881,9798991973),(882,15052993570294320398402),(883,126453636186214),(885,8412692695292619317442),(887,1026944424528675010),(888,783705507583762478),(889,16242229475),(890,9335079443521531822237),(892,3187027),(893,73148129640483477639553226),(894,133050705952882),(896,76171219020333937954750664),(897,2842967),(898,8929282601297611768013),(899,1612350795918622790),(901,3383643),(902,3416411),(903,423371354281492506),(904,3514715),(905,1139543212648308937),(906,131951194325104),(910,3514721),(911,134706416525492),(913,85771705958428),(916,1080977166776778769),(917,564568668145934015354218528918),(918,16174129201),(919,72544035462831874417147950),(920,13893189777),(922,2271889873848535090615370251567138),(924,3383659),(925,1697914241036337190),(926,1441220607819079721),(927,3481963),(932,128652659441770),(934,24763564064),(935,11807051209948191375385),(937,13892763783),(938,8412710709141372993730),(939,8412728729038447247554),(940,68010121102126209701756974),(944,15705358563),(946,1062978719844114637),(947,15302680759),(948,1013426478284120262),(950,14942313108601580388418),(951,222109000089699),(953,3473502),(954,7637735751472508157985),(957,563001634427633696),(959,73451135930704620059738158),(960,7932883662149419122721),(961,7785480286),(962,13355827335),(963,12765709902292852490266),(964,2809950),(965,68915929865480813025755282),(968,15101173917),(987,83572682702872),(1005,1843293),(1023,71335294344911141176180930),(1025,2028463815567242959403672777801746),(1027,34155954829739465353060366),(1029,810743601982406702),(1030,175925820129309),(1032,1139545411738575036),(1034,206715971362841),(1036,7505387898412235848170025041674314),(1038,1769567),(1039,2842718),(1041,3948026620722459328591),(1043,1715935237286715480),(1045,2129908054257763068531062230843426),(1047,963870386151424146),(1049,25234710644),(1166,4243016879569929216026),(1167,123709756629147),(1168,196819561537603),(1169,196819561537571),(1170,3383655),(1171,166579702906902),(1172,1035951067181686880),(1173,51681073430560),(1174,1080987066072694873),(1175,113813010899089),(1176,103366958029716727928602703),(1177,3449209),(1178,3088705),(1179,63778654126112),(1180,175929444007953),(1181,1139534415615172698),(1182,3383599),(1183,3088737),(1184,1693417239149863000),(1185,3383390),(1186,468422743449452566),(1187,25569427544),(1188,7785398360),(1189,2891870),(1190,3088743),(1191,3383611),(1192,1080990364070625377),(1193,2028448957264014187371642338213922),(1194,3481959),(1195,1914086473058533414),(1196,522479686094930008),(1197,9298172418731002282030),(1198,2629935),(1199,1058466873409683663),(1200,15839617219),(1201,13893189703),(1202,127008023109834),(1203,13892698247),(1204,113812742217863),(1205,1058448728514674830),(1206,11142297321521979711530),(1207,175929444130848),(1208,8855419025868775497821),(1209,3506270),(1210,2547806),(1211,1080949679992578107),(1212,13892698183),(1213,10134642830),(1214,1204366),(1215,1914089222441615402),(1216,113811266068646),(1217,2535581007247497444784843050573838),(1218,11142315338119512449038),(1219,1094481374629748870),(1220,175930249535536),(1221,4611951757196836290598),(1222,4612194957624028250150),(1223,139104596893867),(1224,2629947),(1225,139104396075240),(1226,16980386011),(1227,1139543212648317130),(1228,15101141145),(1229,3121505),(1230,14429659278),(1231,14429667481),(1232,626471413208890032881827225804),(1233,84672663699510),(1234,13892968602),(1235,117657543163990),(1236,1013428123927216264),(1237,100065357119542),(1238,138548264091772),(1239,309520072913306433269021466653),(1240,3481935),(1241,3514703),(1242,3449143),(1243,563013731270230048),(1244,4612203982415536037905),(1245,29319845736440270149648410),(1246,3416379),(1247,119856566419546),(1248,3416427),(1249,626468993401625645455355109422),(1250,123155101302880),(1251,102264380375098),(1252,837755852756664378),(1253,14698438810),(1254,3440734),(1255,1053958323832209555),(1256,1139536065151385753),(1257,9335079445721964413122),(1258,1139531116141191322),(1259,981863339888590894),(1260,119861129502799),(1261,1139534415145410646),(1262,3481903),(1263,1445681871819423758),(1264,8486322025257252348046),(1265,120409074057386),(1266,113813011087535),(1267,981902376309932127),(1268,125908712800351),(1269,2028448957264014187361744988487686),(1270,981902378725531702),(1271,125908712865887),(1272,986383986308726830),(1273,963855541401804879),(1274,14765744323),(1275,1950091627960090666),(1276,1414224295265525786),(1277,3383607),(1278,63777580482592),(1279,2629943),(1280,176475307556886),(1281,16980418780),(1282,3449175),(1283,3383639),(1284,35062317153074704929972249),(1285,72544035462831874014494766),(1286,423364756406321166),(1287,1950085030084919310),(1288,9335079443522806939842),(1289,1008923976489705526),(1290,3416445),(1291,2810177),(1292,113811198787734),(1293,113811266068650),(1294,14315123807345938333762),(1295,16980418748),(1296,1135006073687965820),(1297,10336018579),(1298,12550611091),(1299,29319919527920163138961440),(1300,120409073827982),(1301,16616688732438838669006218255830958086),(1302,102814740168794),(1303,1058448728581857446),(1304,981897978263421023),(1305,1400652473420890154),(1306,1400652473420890138),(1307,1094504467595583658),(1308,14698070163),(1309,9335079445721628868802),(1310,118211393167502),(1311,1896072624640409638),(1312,1139536065151434946),(1313,626470506256257395728733413570),(1314,1035945575462789254),(1315,8412728724089839616198),(1316,8486484121853924925523),(1317,8929260079443331440723),(1318,138548934582331),(1319,563001633689305117),(1320,1035930179346415677),(1321,1089973374874959933),(1322,1135002774078464046),(1323,1135035759427665981),(1324,1612350795918393382),(1325,95667310608430),(1326,8634085096041432768608),(1327,132505715417264),(1328,3481969),(1329,963865984279191598),(1330,9298167939323382202461),(1331,37783175123059703584325706),(1332,1139544312227045589),(1333,127007485706375),(1334,16174678121),(1335,1860019635412615194),(1336,11585037196439035699226),(1337,94905289007684416478355482),(1338,981897978665754648),(1339,114852565071884586276323371),(1340,211690075354963982),(1341,11142315338119445266446),(1342,3449203),(1343,3383667),(1344,3039553),(1345,16174678125),(1346,76171219020333935068840108),(1347,129207314800775),(1348,1135024761694216278),(1349,1090003058870198289),(1350,846779546565034131),(1351,1695939),(1352,16175136817),(1353,12013748371),(1354,14429667475),(1355,563013731270000669),(1356,1228827),(1357,1080983767000760399),(1358,103366958029716727928578070),(1359,11142297321521912561678),(1360,123709421101208),(1361,2170465435547780508135207559380998),(1362,206715770167384),(1363,119861130412127),(1364,10537320595),(1365,27649704024),(1366,1080981564823355409),(1367,132506990731465),(1368,1135024761694109782),(1369,2028466290842674116885172300431366),(1370,14161232019),(1371,76473265980758765432438941),(1372,13651108582383788974135),(1373,1058466322848465038),(1374,1053944579131490446),(1375,1090000864007831664),(1376,131949046661206),(1377,1135039612953886924),(1378,7651246166),(1379,76171219020333934464827560),(1380,113809588076679),(1381,13893189807),(1382,10403078286),(1383,102816753819802),(1384,3121529),(1385,1711436585595797564),(1386,14698602643),(1387,16175169585),(1388,12282183827),(1389,1445688469694529562),(1390,932341341542793351),(1391,1163287),(1392,2213875028714173235226),(1393,265739867953274906),(1394,125908444364895),(1395,963883579753939039),(1396,963849492678582358),(1397,139104060383445),(1398,117661570195551),(1399,963883579619401744),(1400,16174129257),(1401,13893189767),(1402,14698340499),(1403,963883581632667694),(1404,2028404384168011861222355525255174),(1405,563003285842886688),(1406,25234841716),(1407,3039591),(1408,63144820480375838162978865977171083298),(1409,977373487780929670),(1410,10335936647),(1411,117660026028118),(1412,7651115062),(1413,2213825487468602064910),(1414,1080981572138434655),(1415,120960977617083),(1416,14698127502),(1417,8486466091509342396455),(1418,113810661818503),(1419,1666400589322010674),(1420,981902378993967162),(1421,1008926723457204320),(1422,11208343687),(1423,132506990485703),(1424,8043744272225300602907),(1425,2580783),(1426,129207314800782),(1427,14429569159),(1428,1261591),(1429,1035947775424774239),(1430,4612203984617176752178),(1431,14430101639),(1432,4612203984617176784951),(1433,10335928343),(1434,963884133267947606),(1435,981902378188660782),(1436,13208332681418425950255),(1437,981902376712265752),(1438,1139543212648317098),(1439,96216797241383),(1440,2028466291749516060052333485178886),(1441,8486186851289478258712),(1442,1080983771698561119),(1443,7896156823134823178374),(1444,76473487368724642081915051),(1445,129207314800838),(1446,139100838338653),(1447,990912328639144083),(1448,139104060407989),(1449,103915594293390),(1450,96218677321870),(1451,2629726),(1452,1139544861244612796),(1453,247725470517559318),(1454,55012544484609651107954710),(1455,120410617782426),(1456,68727195025496),(1457,436900847076180000),(1458,423388948615282714),(1459,423388948615282762),(1460,113812742225966),(1461,70730278001252019864174786),(1462,175930249314333),(1463,120409141239986),(1464,503678057627796674783938580335646133010491),(1465,13356005721448725102666),(1466,69521315265629595798929602),(1467,8412728726838417309849),(1468,16174096433),(1469,1693529397925707808),(1470,9298244509318241878237),(1471,134702725243050),(1472,1013422079767593006),(1473,206716575572056),(1474,76171182131347189529133243),(1475,15101255881),(1476,27918237784),(1477,123314123386402266375880770),(1478,995348850271780896),(1479,3407966),(1480,4612122919274195189789),(1481,1135039612953878729),(1482,3121246),(1483,563013732344250460),(1484,1163291),(1485,3514711),(1486,1843413),(1487,1053962173465329862),(1488,9335151511563212128460),(1489,103366643826845),(1490,1843289),(1491,123617277192007761833295906),(1492,16617114724944771795730637837180223498),(1493,436900847076179993),(1494,423386197420032025),(1495,262474119589653374185372729350),(1496,118758933528622),(1497,123616539322239865447612450),(1498,6308626464),(1499,18777373906753686220839840057850413062),(1500,57180510617632),(1501,132506989559840),(1502,127254828184433431862280280),(1503,981886983818403975),(1504,423388948615217178),(1505,2908499),(1506,120960976576539),(1507,19109680905699008494701080303833989126),(1508,29058629664),(1509,132506923172013),(1510,129207784521837),(1511,1139531666299707580),(1512,1135039063399170219),(1513,76171182131347190535807180),(1514,103366625961301253300871193),(1515,106663836270735),(1516,16617195862012337906097615703833329682),(1517,10067517575),(1518,130307833053387),(1519,12282085511),(1520,20771479616325677961960456857401491490),(1521,221207),(1522,1085496718383251629),(1523,1139545411738632373),(1524,103366642786331),(1525,10335993871),(1526,21476286496),(1527,175938035613728),(1528,13466573562360965169186),(1529,1666456664415027250),(1530,33400382818121668884371111186377588765),(1531,1139543212715376813),(1533,1139543762471190745),(1534,175928370495513),(1536,896345061893104036624434839594),(1537,122105197364106410166902818),(1538,1085497267870949576),(1539,1441290985154633760),(1540,206724361191540),(1542,120960977617053),(1543,8117553776418444419118),(1544,222108463186019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21045fa8b87107d 0x274c27884db0fba 0x211c41d8519096e 0x213c01b88430856) (w 0x2fe61c684b297eb 0x2ffe5b58409015a 0x264c3ff85730de5 0x2ec54e47ff8b66)) (q (w 0x3ec31081431092 0x2e3c502870d0942 0x20fc4258377139a 0x146c3ac871308be) (w 0x136c42084b70756 0x210c5fa83910a32 0x2ec2215c42b006e 0x2a944244037806e))) (q (q (w 0x27344998bf50c42 0x10ac01b845f109a 0x252435e82fe806f 0x1af61f08c0c8857) (w 0x138627284e1065d 0x16542cd83a517a1 0x1d660878c0e89cb 0x206254ec05d0289)) (q (w 0x12c425983e106de 0x2ec62da85d49033 0xbfa37dc6fb0959 0x44c2584bd185aa) (w 0x302e16a830097eb 0xb0c16380ab04ed 0x197c34c81d4981f 0x273453e85e89827)))) (q (q (q (w 0x202c0dc85da982b 0x153260bc5d50b6e 0xbcc3274c198ac6 0x158c4c945bb8b76) (w 0xc941948b809837 0xbc4179880a983b 0x74c1f786649017 0x270c372883716e2)) (q (w 0x20e442284bb0972 0x161c2ce858d0ffa 0x3086313883e983f 0x1f725e3c3e7178d) (w 0x16ee25b84bf0b76 0x24c63c483eb1261 0x12fc326880b0fb9 0xe842564c23896e))) (q (q (w 0x16fc3254c25874a 0x149c348865e984f 0x258e1b789629853 0x1272615c0710289) (w 0x281c385844312c6 0x139419486fa92c7 0x106c37d44e597a6 0x16d41974c2d92be)) (q (w 0x30c60878c2a985f 0x30ce1db836306a5 0x1bea61ac41b12bd 0xc5c1a04c378706) (w 0x25433283810dda 0x127424f801f00a6 0x78a18bc4470886 0x1a2c354438183f6))))) (q (q (q (q (w 0x119c5ea42418482 0x1bb603886f08d53 0x13922e7c5cf0605 0xd240a344e58712) (w 0x56c3ba87b9087a 0x1bc627387588693 0x2f5630682590bd5 0x111c221801f0681)) (q (w 0xcbc2dc82909873 0xc5e1f583168b73 0x2ef638c8bbd0e35 0x7ce31e839b03e5) (w 0x16cc36a8aeb090d 0x30d62118c34890f 0x194261dc345076d 0x2b42554c3d8bf2))) (q (q (w 0xe244af84b30957 0x310649f8512987f 0x310e37483d30d1d 0x250c3b18aa51099) (w 0x1ba2623c849188b 0x310c19f4c498d1e 0x1cbc2b2854b0042 0xdc41c8845109a)) (q (w 0x310e1ca88428e5f 0x312e11c823d0ccd 0x21141e986e50606 0x18cc30587fd1072) (w 0x250c36687630a22 0x21342b2846f08e6 0x7ca626c6271092 0x171c41c88450ee2)))) (q (q (q (w 0x21442be86071286 0x30161a18c04989f 0x301422e83e116cd 0x1654420836f0196) (w 0x117c62785b3085a 0x11dc3dc846f08e6 0x210c4278c43189a 0xdc41e88470a5a)) (q (w 0x1484218872e8197 0x11bc23989cd0ce6 0x10b63138849072a 0x1cbe2b581910a95) (w 0x158c3c08bed0bb5 0x1ee43b186cd0c66 0x250c1ca842d08ee 0x16a41c98586885b))) (q (q (w 0xcfc374868f0d16 0x18bc2a4854b0042 0x11bc397842d0c16 0x19cc4e0839508e6) (w 0x212c29089cd171e 0x189c41a88490196 0x20e442284310c56 0x213c42180370ffa)) (q (w 0x252c1a485128197 0x32c5318037107a 0x15444c940cb9086 0x172419885488693) (w 0x10b602e83bc872b 0x17f22a8c39f0d61 0x47425a45a98662 0xe842ea45fd880a)))))) (q (q (q (q (q (w 0x1b0e19186c28d63 0x16cc36a8aeb065d 0x2fb61c789648f03 0x9d236dc3a10db5) (w 0x1ac45614275850a 0x1b6e36d86be8d63 0x9cc1654c0586a6 0x31362d985d89887)) (q (w 0x1594627c9431555 0x3014310877e98a3 0xdc41e88471076 0x18843118a63188e) (w 0x16405181388eff 0xb1c038837f106e 0x164c3218603059a 0x20f42ce85b70b1e))) (q (q (w 0x3ec3028bef006e 0x12743c38bbd07c2 0xdbc1c4884109ee 0xc9419183bd076e) (w 0x311c01b883d0efe 0x1c8436b862110a2 0x1c6450a87170e16 0x32c3118a630a26)) (q (w 0xa3460b40a39086 0x3043dc80f901e6 0xd9c1b1844b0176 0x281c051833106ca) (w 0x1dfc41a85130e2e 0x188c41f8a63188e 0x210c06586250c42 0xd1c4be8a5a8147)))) (q (q (q (w 0x1dfc0518775077a 0x210c0658037107a 0x2d8c3ba83bc8147 0xc8c0518ac306ca) (w 0xdc41e8c470efe 0x210c3118a630c42 0xe7c3aa40a38196 0x17cc2fd86490b2a)) (q (w 0x211c41d84250582 0x188c5318c4e8273 0x1884424884d0aca 0x1c6c49986368583) (w 0x17543ba85630a26 0x16cc09c8b1f077a 0x2d8a27bc62314c6 0x1e4a2fdc62314c6))) (q (q (w 0x5743ee84df0eb2 0x16f40aa832f071e 0x211c41d83530d7e 0x1f74378838e8e33) (w 0xc8c3ba81550776 0x17ec0ae87930e32 0x188c05182c109ee 0xdc41e80cb0c42)) (q (w 0x1c2c18b40a39086 0x32e2898717140e 0x30fa160c35f0a91 0xdc41e80a3096e) (w 0x13de3b18634862f 0x16322fdc3fd0961 0xdfc51e46f183a6 0x20ec1fb8403065e))))) (q (q (q (q (w 0x12cc1c184b1108e 0x12dc26887dd021e 0x12f44208037107a 0xfde42180a310a2) (w 0x13dc5038b29088d 0xf841fb883f0c0e 0x210425b810f0962 0x12f426887dd109e)) (q (w 0x142c42188510146 0x2fd238cc8430146 0xcc45b4471b880a 0x25cc5cd86bd0886) (w 0x1c6438d83f7107e 0x13443ee8037107a 0x210c42884bd1082 0x210c28580a3096e))) (q (q (w 0x1c41de43f78146 0x1c660f185968d7b 0x16ee2d985bb1386 0x1d1c1f780210cc9) (w 0x2dc40e9854b0a92 0x7b441b85630b62 0x161c2c689c30baa 0xedc5cf836f0b7a)) (q (w 0x12ec31c87fd1072 0x212c29085c71082 0x10bc08580b083a7 0xfe405a860504aa) (w 0xeec1bf85e90bde 0x161c197836f092e 0x158c2ea859d0b7a 0x74c19883430a92)))) (q (q (q (w 0x1c444e0867d0ce6 0x14844b98b8f139a 0x1bcc62385bb1096 0x211c41d8c211092) (w 0x12fc3ee883f109e 0x12dc1fb88431082 0x2d601b883d0146 0x74e051850b1085)) (q (w 0x1d8c31840b5816a 0x28743578c3883db 0x10be166830087f3 0x21341eb878907f1) (w 0xfe601b8839108a 0x210c05184b90976 0x210442780b507d6 0x8a4217471b8a82))) (q (q (w 0x15d43ad85d70dae 0x193c302880b0bd2 0x16ec2d986d30a3e 0x12fc3ee84b70e36) (w 0x2d41f588430146 0x1c6e1fb8841109e 0x1e4c390c3310d79 0x25cc5cd83db0886)) (q (w 0x1c6c37985bb109a 0x28c1fb8037107a 0x213c05a83eb1086 0x16f4148471b9082) (w 0x15d454847558652 0x18143268c23085e 0x1c2450386d709ee 0x1d545cf83310886))))))) (q (q (q (q (q (q (w 0x12e42a083f9096e 0xfac38d80a30976 0xfdc05a884f1082 0xfe601b883d1086) (w 0x1b9460f837d0cc9 0x17bc00f8335012e 0x270433e84470886 0x25cc5c78b9b0e22)) (q (w 0x212c1fc88490a42 0x1ff441c88450e36 0x28c25c84bb07ee 0x213c05a83eb1086) (w 0x28c421850b1082 0xdfa1bec317016b 0x29ac4f843f98232 0x12dc1f084b107f2))) (q (q (w 0x2d401b883d0146 0x20f4376884c885f 0x6cc0d444f7806e 0x15cc2b085db0ddb) (w 0xdfc03b83fd065e 0x211c41d83f90962 0x13dc1db8383077a 0x12dc42183bd0c52)) (q (w 0xdc41e80b50146 0x16a41be883b0a5e 0x298c2178627107e 0x2132217c8430c4e) (w 0x15242b185c90baa 0x161c1de859d0662 0x27344e0867307f2 0xdbc4258521171e)))) (q (q (q (w 0x12dc25684b112be 0x2d401b883d0146 0xfe6427842f1092 0x270433e84ab1031) (w 0xdf44258521171e 0xfdc05184b707f2 0x212401b883d016a 0x264a05ac84f085e)) (q (w 0x17dc40584250aee 0x16ec2d986d30c9e 0xdf625f87dd096e 0x1e4c29387211415) (w 0xd5450e83db0d22 0xdf442686210272 0x20f441c88450afa 0xfdc05a85df006e))) (q (q (w 0x28c42084b90976 0x19ac19741399086 0xdf4194838e86fb 0x21a1a9c62306a6) (w 0x2d0401c804d0092 0x314114856b1802 0x18dc1ee84970182 0x1bdc221844b0bb6)) (q (w 0xcc458f83650cea 0xd545cf86e50d1e 0x2a9442683530646 0x19e45cd89331382) (w 0x20fc4b989cd171e 0x188431188351092 0x211c41d81390c4a 0x20f43fe8839108a))))) (q (q (q (q (w 0x12ec05a83f7006e 0x210c05188410972 0xca42e0403983a6 0x1b342e786368093) (w 0x21e4e689431266 0x12b209cc6230169 0x74e1c189d50956 0x9d21a9c6210169)) (q (w 0x12c430180ab057a 0x296c1a38b6884eb 0x9d41fd8405065e 0x74c423883b0c4a) (w 0x12dc3268037107a 0xc5c41d852b0146 0xd4c01c83f7016a 0xe430289488073))) (q (q (w 0x2d61a383bc8073 0x210c09c8a630071 0xe642180a30a1e 0x502051c3eb088d) (w 0xfac22141398216 0x1524578858683a7 0x2e041b186bc84eb 0xdc41e851b0f22)) (q (w 0x181c4fe43178072 0xe0e28c803886a7 0xf7630383eb1411 0x1b3430183e112c5) (w 0x5fc12a83030c3e 0x163c114825116ba 0x31142ea85db0b6e 0xf7442786211092)))) (q (q (q (w 0x42c56c88350182 0x210425b831706fe 0x1ee41b4845f10a2 0x2e7c363883f16ee) (w 0xd8c1db83bd09ba 0xe0c2778b810a36 0xdc41e8039183a 0x1ee40ab883b108e)) (q (w 0x20ec423851b16ee 0xe0c27783170f26 0x1b1415c43178072 0xf764ad803886ff) (w 0x14621fbc4d9186d 0x1b5c3a743f989f2 0xc5c24287b90caa 0xe41ee884f0722))) (q (q (w 0x290418bc0390a36 0xf7601c883b108e 0x2d9a212c9d30b71 0xfac1b78383096e) (w 0x11f41b1883f076e 0xdc41e8c1d084a 0xe418b883b108e 0xd8c5cf4383909e)) (q (w 0xe0c1ee8323085f 0xe0e4208037107a 0xc8c1b186d5173d 0x99c35686e487bb) (w 0xe41c1851a84cf 0x188462888488707 0x146c1c1845f109a 0x1e0421744ab8072)))))) (q (q (q (q (q (w 0xe44255851b0646 0x211c01b883d0706 0x265401c83171076 0xae201bc039062e) (w 0x80432540398ce2 0xe0e0678146862f 0x51a1c8c5270a91 0xf4c37244ab80e2)) (q (w 0x127a2d4c66709ef 0xf3c42c45b98202 0x21b417787de8b77 0x21622e7c4bd097e) (w 0x42c4d545f7879a 0x19ae0e182128c3f 0x217a33ac3cf10bd 0x21a233cc869079a))) (q (q (w 0x134451346ad879a 0xf3c3ca46c585c6 0x1d3e06887ba8e37 0x1d3a3acc1e10595) (w 0x1d3e2848a1308ee 0x190a3bacb571311 0x17dc434477f85b2 0x15b42b78be08bef)) (q (w 0xe7623b839c8f13 0x197a3c9c2dd05fd 0x302a3eec22b045a 0xcba3fec2d515b6) (w 0x16c2405c4ef09d6 0xb3c17f48198736 0x8ac1168174906f 0x20f608d84b49077)))) (q (q (q (w 0x210616382850595 0x210e431800f1355 0x1bb2422c115058d 0x210a376c02d0436) (w 0x1ac11248438016 0x212e0f082c69093 0x101a4adc2450445 0x6b411349638836)) (q (w 0xa1432649c396aa 0x282e28c885e93e3 0x89a51ec2190bb1 0xe246164a5b806a) (w 0x1a7e211869e94c7 0x12b625980ad0959 0x512578c1e70441 0x1ec1de4b5d821a))) (q (q (w 0x19d633a879496cf 0x2da629586030c59 0x21a2555ca071555 0x1c0c2214b718bae) (w 0x45c4d54b818946 0x165c1d0838a977b 0x2b744e14be18b36 0x12325f7c07b15bb)) (q (w 0x210a244c489064a 0x9cc162448d90c6 0xef41cf86ea9087 0x6ec02346eb8776) (w 0x8925fac089011a 0xd942bc4c0180e6 0x15945dc4c058aaa 0x157c0d64bb98466))))) (q (q (q (q (w 0x18dc4a6854c982f 0x30760db81ac929b 0x88260fc1e50585 0x2ac1614c218342) (w 0x7f42ec4c23858e 0x27541a2832e985b 0x30de0c5822693ab 0x12c24b4c34d12d1)) (q (w 0x9842f54c3f9422 0x2bfe57f85e8988b 0x5ba623c28904ed 0x1762629c0a70056) (w 0x82c2c44c55848a 0x255439f85d10a96 0x2dcc4794c5794c2 0x315e62b877898b3))) (q (q (w 0xbe235ac0d70d69 0x28041814c5b850a 0x3176053816e9403 0x270c0d6817d03cd) (w 0xf443d14c5f957a 0x318e0f58af898c3 0x31960b6816b044d 0x2796187831113c9)) (q (w 0x319e06e80d7137d 0xc02591cb230571 0x24e2634c2d302a2 0x1dc5ef4c6b82ae) (w 0x166c1c0859498db 0x2d6e1188b5a8703 0x31be3e280d70f6d 0xee618783110771)))) (q (q (q (w 0x166a638c1950dcd 0xf842f74c738712 0x65c0c78af898eb 0x31e629085e898ef) (w 0x166263dc2610bd9 0x312419f4c7d8b3a 0x19f42f64c49860e 0x31fe35382108bdb)) (q (w 0x842640c2610531 0x27ec14c495d92ba 0xb345854c838d9a 0x8c46054c858386) (w 0x43c27384b2990f 0x36c06a89a69913 0x103620682c49917 0xb2a335c66b0595))) (q (q (w 0x2be2646c2c5190a 0x18fa57cc1c5039a 0x10742044c8f95a2 0x324e0ca88ea9923) (w 0x325656183650779 0xc9426f8bcf187d 0xb5c15a44df9396 0x3045004bcf84ae)) (q (w 0x3344df4a0182ae 0x1e445bb4c3f8192 0x224c021881d192f 0x326e02e81469933) (w 0xc04366893d042a 0x32643f5815105c6 0x1f1c4e888e5187e 0x224c4f780431402)))))))) (q (q (q (q (q (q (q (w 0x30fc0a34a018a06 0x2fd41de4c9d80e2 0x2b244df4bf5825e 0x2a9c64fc145014a) (w 0x28043d080710956 0x11a500c503154e 0x176c04783bd0382 0x1e845a28071193a)) (q (w 0x280411482310466 0x50a0e0c503154e 0x1dc5354a018142 0x29c1188c8c993b) (w 0x1c44df81430f42 0x2d74086805d00ee 0x71c02f8b0a991b 0x1ba4345865b05be))) (q (q (w 0x17941b084490682 0x1a0431a863701ce 0x1b343688a071266 0x2d6c181826304b2) (w 0x17e23680c10462 0x146428d8b9d0dd5 0x1faa073c04300e2 0x98402f8b19191a)) (q (w 0x2ec61f829b1676 0x224440b88d913b2 0x1884471818d0326 0x8c418186cd13f6) (w 0x2a9c44980e70f42 0x7040ca8b2b13de 0x24743f5405f8a06 0x3ec516810b1632)))) (q (q (q (w 0x51c0a18077137e 0x18844718aa700be 0x140c0e081951656 0x1fac64c87c680bf) (w 0x1e8402f815102ae 0x27bc553889301ce 0x1da202fc9ed0a06 0x120c5bb8485148a)) (q (w 0x2a9c4f78043087a 0x24f43668c688383 0xa8c58c818b042a 0x2b6406a80ab145a) (w 0x2a9c02e8077137e 0x36c06a89e6838f 0x1fac11881c685bf 0x50c03b89bf0216))) (q (q (w 0x1e8402f82df028e 0x224c55389ef01ce 0x8c43d0405f8a06 0x2a9c16f814700e2) (w 0x65c0c78af8838f 0xb4c53c825b1616 0x238c0e3815115c6 0x224440b88d90c4a)) (q (w 0x1c43d080fb00ba 0x1fac5168b190126 0x51c03b89bf0216 0x140c16f8143154e) (w 0x181c472418f9656 0x63a1a0c8e3038f 0x10bc4e9418f8c52 0x146c55085190086))))) (q (q (q (q (w 0x2a9c4f7804313a2 0x10be28c804286c3 0x181c224c94701a5 0x201c595862111c6) (w 0x30145234681846a 0x2d145be8369037e 0x108c375805d0d02 0x39c3d0804308be)) (q (w 0x12dc4f78aa71126 0x146c46f88e5085e 0x224c4f6804306c2 0x28b4353866a837f) (w 0x95431a8b190ed6 0xd8659686071662 0x201c595862111c6 0xd82335c503046a))) (q (q (w 0x30449343618a06 0x7040ca8b3b042a 0xd8447186211656 0x70622f85031126) (w 0xd862ec8a5f185d 0x19ac5a281c10452 0x117c375805d00ee 0x1e84021851b173a)) (q (w 0x27bc553889301ce 0x10c28c850311ca 0x274415441c193da 0x10c0c781bf0382) (w 0x17c281889313de 0x63e1b28a4480bf 0x51a0dfc3631489 0x276428189d7193e)))) (q (q (q (w 0x17aa02fcaa700be 0xe842cd41c18a42 0xf443cb42a98b2e 0x1a9410b466b90e6) (w 0x1a960ca8a0c8d03 0x2162375cc9310bd 0xb8c3f646758cea 0x201e08681428ed3)) (q (w 0x242a33cc67910b1 0x16dc2cb4927879a 0x275e11985d0928f 0xb544ecc9f70ca9) (w 0x754331869c93db 0x240c00586fc93ef 0x2c0b68220940f 0x2836005816b0312))) (q (q (w 0x2b8e43e800b138d 0x51a506c1891419 0x2c660668af980ea 0x2cae1e885d910d1) (w 0x882596c3cd0e29 0x26ea598c22317ae 0xf3c3cb49bb87d6 0x2b8a5adc873168b)) (q (w 0xf440964ae3801e 0x131c327886c97af 0x308c5984c05896e 0x28360078a0c985f) (w 0x30fe253841d0815 0x193c32584290c39 0x323e6478632991b 0x324e06481170291)))))) (q (q (q (q (q (w 0x50a64cc07502f5 0x1d40b64c9f819e 0x32861228221044a 0x12d2620cc410c69) (w 0x1d9c5f04ca3815e 0x329e14582c2994b 0xe32203c41d080d 0x32a625a8b5f00f6)) (q (w 0x3152408c8110c39 0x1d40a44cab8b7e 0x76c5a982c6995b 0x33406489aa96a7) (w 0xa0c6534caf819e 0x186e408861a8507 0x1fea394c3cf0e51 0x2712408c4bd097e))) (q (q (w 0x1c52653c879022e 0xf343f34cb187a2 0x22cc1e688e09967 0x32de23b87b2996b) (w 0x220a65cc4770f8d 0x12fc3f04cbb8cd6 0x16cc2eb4cbd90f2 0x146c23e8a40997f)) (q (w 0x330e0858a949983 0x331628b845f0c6d 0x4a54ac1171529 0x1eb2663c07500de) (w 0x2d7c1c64cc9879a 0x3746564b5f896a 0x100c65486b49997 0x46c4e58ccb02da)))) (q (q (q (w 0x46c16346b583c2 0x332e62e81489953 0x1e82666c3cf0f55 0x33464598ccf879e) (w 0x20443f584d111c9 0x334e1e788b29023 0x1eba66ac0ff1181 0xb1266bc7b10c0e)) (q (w 0x2192629c14518a6 0xdc45a04cd98a42 0xe942e04b4186f2 0x337617482c299b7) (w 0x50a66fcc5d0285 0x7845f04ce181c2 0x33960f0859a99c7 0x89a673c03112d5))) (q (q (w 0x18845b44ce980ea 0x22d463088ee99d7 0x23841e888b298c3 0x33243ce4ced8f42) (w 0x318663087298e52 0x13e2664cab516bd 0x2992677c323064a 0x33bc28c4a659022)) (q (w 0x784310852a99df 0x210c0568c230c06 0x336c326452b8022 0x33c61478cdb8c96) (w 0x101a679c4b70b21 0x180c3118407894e 0x320e64182fc894f 0x33d601580310449))))) (q (q (q (q (w 0x17420eec1dd128d 0x33e61198cf78aca 0x1b4a422c2ef1089 0x192a5f3c5b317ce) (w 0xddc2504cfb8b66 0x33fe08a84b099fb 0x15ea57fcaff0a91 0x12c15c4d0186d2)) (q (w 0x73c49e894f0426 0x34160e785889a07 0x184a504c46d1411 0x56c5da4d078ebe) (w 0x14844ab87729a13 0x2f060808bc092af 0x1f12685c46d0f79 0x1eea686c7bb0c56))) (q (q (w 0x11b43db4d0f88da 0x344e10285d89a23 0x3456232846d0f91 0x345e46384770f89) (w 0x345a68cc11902d5 0x119c4584d179a2a 0x18ac4d34d1b8f86 0x347e5bb851a9a3b)) (q (w 0x34860de81b70449 0x3252691c1171a39 0xe3c1dd4c958646 0x27940964d258646) (w 0x137428c4d2782d6 0x34ae2778d1e9a53 0xcba696c0bb01f1 0x11f434f4d2f8c32)))) (q (q (q (w 0x14be18a852e9a63 0x14b23b3c5390ecd 0x10c402f452d8a72 0x30fe0568c3e80bf) (w 0x322a2e1c53d0b85 0xd460b4c8b81be 0x15461888550982f 0x28a3c5c00f0f15)) (q (w 0x3345ed40a38a06 0x2dae4fa8b6a9a67 0x24c21f9c30b07e5 0x5944fb49318a0a) (w 0x275618789d493ef 0x1b1226fc32d09bd 0x46466446c582aa 0x2dd61918b749993))) (q (q (w 0x2e023ffc31d0ffd 0x14cc3c44b818a06 0x31de0b18c768f13 0x2ffa415c5331055) (w 0x13f40654bff93ea 0x13f61c585948197 0x1aa23c5c1890f15 0x140c0e946a989fe)) (q (w 0x140e139852a83a7 0x1ffa295c5051045 0x56c1ce47ff8646 0x208e169892a873b) (w 0x2b8a18dc5f50635 0x12dc2584ae390fa 0x34de290854a9a6b 0x34e646183cf0f61))))))) (q (q (q (q (q (q (w 0x34ee3c783cf0fcd 0x12ba69ec1fb03cd 0x34f41104d3f87c2 0x350619b854c9a7b) (w 0x1ea26a1c7270a4d 0x14f42eb4d45879e 0xcdc4874d478a76 0x18a40d54d499186)) (q (w 0x34f42ec41ab82fe 0x35360858ad89a97 0x2d9c692cd251489 0x354606a816c9a9f) (w 0x14625ebcbd7198d 0x15944874d538aa2 0x355e03781469aab 0x356651b81f503c5))) (q (q (w 0x31926adc0770169 0x51c6aec0d501b6 0x358603c8ac89abf 0x17126afc2191abd) (w 0x24322e2c5970552 0x3c6324d638aca 0x235c05188c69acb 0x234a6b4c8f11acf)) (q (w 0xddc2c64a899512 0x35b606a81469ad7 0x2caa6b7c5bf0bb1 0xea402d4b2b8b3a) (w 0x35ce05282c49ae3 0x17a26bac5bf0c9d 0x15dc2ed4d7787d6 0x16fc30d8c269af3)))) (q (q (q (w 0x35f627786c69af7 0x35fe4818607120d 0x3c4d68607140d 0x23026c0cd7f0016) (w 0x5c26c1c7af07a2 0x361629c800b001e 0x5aa6c3c26b0f15 0x181c48b4d89801e)) (q (w 0x7ac6094d8b9232 0x1b2634686c89b1b 0x1c1a6c7cd0f10b5 0xc3c1db4d918a42) (w 0x15943194c339866 0x47465182c49b27 0xc4418f8b849947 0x4542594b85862a))) (q (q (w 0x365e12582229b2b 0xb2c16382eb1b0d 0x33c60c18cf09b33 0x17e62fc8c3f0c99) (w 0x28a6cdc3c30dc9 0x12430e4d9d88da 0x3232024ccdb191a 0x165a6cfc0490402)) (q (w 0x34d2100c5c50402 0x2e545694d3587c2 0x144c4cd8ad2972b 0x36862ba85da9337) (w 0x2d8a6d1c11d1661 0x315c31f4da588ca 0x315e2cf86070aca 0x251623680c11289))))) (q (q (q (q (w 0xeca6d3c2610535 0x1f526d4c9731366 0x1f4a5c1c6211706 0x2e0c3e7856516fa) (w 0x1f1428387c31696 0x136434f86c706c6 0x18e422f87c10f9a 0x2c8c1094b838ac6)) (q (w 0x260c3e885990386 0x8d43de82d90202 0x1f4c3db878d152a 0xeec35f805d00e2) (w 0x1ee44b287cd15e6 0xe9427787b31596 0x2cec23e86c70aa2 0x1f043e687c714ea))) (q (q (w 0x6545074965896e 0x8d42e887bb0ea2 0x1e342b2859f15b2 0x1c43dc87d30f6e) (w 0x2df4254805d00ee 0x1f3c61983bd16ce 0x2d2c3e886390f9a 0x8d63e285070f86)) (q (w 0x1d4606986210fa9 0x10c28d8b8312c9 0x24cc11989838ba2 0x1d443bc877714c2) (w 0x2b2a507c59f096e 0x88c0e1858b06de 0x24cc03d89830452 0x1ddc3dc873914c2)))) (q (q (q (w 0x1d4450787710ef2 0x1f4c3e8859f096e 0x1f5c1a28b4b1726 0x135c26c84db065e) (w 0x1f043e686271676 0xda411a43458086 0xcbc1a2881d06c6 0x13643e087cd09ae)) (q (w 0x8d602184db0fae 0xb340e1849515a5 0x26bc3de82c50596 0xac62e8d0d0c0e) (w 0xef41b7872b0952 0x13743d984b7076e 0x148421884db0fae 0xd143e786230faa))) (q (q (w 0x8d41a18b4b0fa2 0x1f043e684d7065e 0x207211ac04309b2 0xd0e11a804312ca) (w 0xd0c3eb8b8713a5 0x1f043e682351676 0x1b1c40e42358086 0x29d428384d90f8a)) (q (w 0x1f3402182350f86 0x37463742358f82 0x36c3db43438862 0x277c17e434581aa) (w 0x3c0058748892b 0x2c0b6472b91f6 0x2c0964751801e 0x17523bcc8b9001e)))))) (q (q (q (q (q (w 0x23724b2c53b0a7a 0xddc46b49838a42 0x70c11049af916a 0x6542ad49df8316) (w 0x214c0e788668ab7 0x1ef423b8b62941f 0x26fa530c04310f2 0x29d639189c5097e)) (q (w 0x2c8e007800b1389 0x2e0e39181530025 0x31be0a9814f0f19 0x343601681e70445) (w 0x1b9a591c8e91645 0x36ae47b800f0016 0x162a503c00f140d 0x19526d6c59d06de))) (q (q (w 0xe644f54c7f98fe 0x36c627885149b5f 0x854108804d18c5 0x8cc3a68cf898c7) (w 0x25764ae82fc8e9b 0x2546d9c25f053d 0xadc02881d69b6b 0xfac63d41d7856a)) (q (w 0x36de4c4891498f7 0x12826cbc06f1b2d 0x67c112437f86fe 0x36e635d8298833f) (w 0x30a26ddcc8b0285 0x190c0f886070c22 0x143417f4c298c82 0x2e3c36b8a151852)))) (q (q (q (w 0x13243704c298caa 0x2e9e16e8ba69b7b 0x50a6dfcb19134d 0x37060868c5398a6) (w 0x370e26684c90dc9 0x2d72266c4cd1b79 0x9b41624dbd80de 0x75c0b9819a9b8b)) (q (w 0x369c1308c81003a 0x66a6e3c94f13f6 0x4346154dc9803a 0x37360858a229b97) (w 0x373e17682e90d55 0x31164698a891889 0x124e24984111005 0x512036c06d14d5))) (q (q (w 0x312c27b480380de 0x374639f858889ef 0x1fa26e9c3890959 0x1d44d34dd589a2) (w 0x167c6e887729baf 0x376e54185889bb3 0x1aaa01cc0390ca9 0xef26eec249048a)) (q (w 0x176a6efc6bf163e 0x1a746e34de1983a 0x371e02886630d2e 0x2c9268fc7911a3d) (w 0x746e34de380f6 0x320415b82b5012a 0x1b344fd894f1b4e 0x26226e3c26105fe))))) (q (q (q (q (w 0x8a44a78de58d9a 0x269c0e18cf50572 0x51405289e101f6 0x1ec16a8de7828e) (w 0xae40e18adc9bd3 0x37a443a4add9732 0x18bc1d885489bd3 0x16743018bbb0a3e)) (q (w 0x12dc4db86430c0a 0x269c4f984050962 0x1b3c50a892500ea 0xec617f86cd1286) (w 0x5144f080fb13f1 0x22c41d889f3828e 0x1b344a18aa7129e 0x233443a82d505fe))) (q (q (w 0x1bc4f943b19bd2 0xec446883d10f3e 0xb5417f86cd129e 0xec66f488b110ea) (w 0x5443e28dcd0fd1 0x1d43cf89a702ae 0xec46f389f380de 0x4e21d8c87505aa)) (q (w 0x18841d849f98192 0x2d7c2908c748763 0x379e0e18be098eb 0x31126f4c3cf118d) (w 0x29fc50a82b514ee 0xbfc36686cf129e 0xb54409888d1b8e 0x18e455888d304c2)))) (q (q (q (w 0x3ec51a8da694ef 0x27cc0a381450176 0x98416a820914ee 0xec4316854111a6) (w 0x2b721d8c87510b6 0x253c4a18aa700f6 0x29467a89a6946b 0x2ac6553894294ef)) (q (w 0x160e32185830941 0x2940ab8dbf0f89 0x2b764f98147028a 0xfda6e3c519118d) (w 0x62c10f43f78652 0x37b626388c49bd7 0x176a6f7cd1716c5 0x2c6466f4df18ae6))) (q (q (w 0x2c6405589a69be7 0x37ce1d8888f1be6 0x514053807501c1 0x253c15b80fb0286) (w 0x9546f982ff0d9a 0x37ce43a82d50762 0xadc36089b50535 0x5140a380fb0176)) (q (w 0x95442d8df313e6 0xec643a82d50762 0x1b0617882f30d55 0x2ab26f9c575197d) (w 0x2ab646a86c10492 0x19242eb860515f9 0x37d632385d895fb 0x10c6fbcbc90ca9))))))))) (q (q (q (q (q (q (q (q (w 0x37ee0168c1c9bf3 0x1b041238aad0f3d 0x1982123c8c711aa 0x91e123864d0c0a) (w 0x1b062de8d79065d 0x197a556c4f10a31 0x91c4634d798d2a 0x1b44499851911aa)) (q (w 0x14640218942848f 0x269a6fec2ff0d9a 0x36fa6ffc1430192 0x2b743cf806f13f2) (w 0x56c6e34add9bfa 0x37f456e8dbf8f8a 0x37fc08589a695bb 0x91c1814dfd9632))) (q (q (w 0x375a123c7c50452 0x375e0a181470216 0x29de0a38a770289 0x4da700c1050575) (w 0x269c6eb810b013e 0x91c04fca7700ea 0x2b7416683b11bfa 0x109e213813a848f)) (q (w 0x320256ecdfd1b7d 0x91a4bac8d312ea 0x208c3f4424795ba 0x10bc1148875048e) (w 0x36fe0aa8dc695bb 0x2b7612387e915ba 0x514258802b168d 0x2d1e07d8b210286)))) (q (q (q (w 0x343417a817f0359 0x2bf42d982051a7a 0x2b7412383b111aa 0x2bf6021865495bb) (w 0x1daa6e3c07b14ed 0x1fa41698add1792 0x2b763108875048e 0x1b5c4998cc515f9)) (q (w 0x23442b282ff0da2 0xb4c31088cd15ba 0x2b7643a82470fd2 0x3ec38789d10085) (w 0x223c4658b191bfe 0x2bf45a3891c95fb 0x216c56e88d304c2 0x1fa416983b111aa))) (q (q (w 0x37e256ec875048e 0x18144fe845f0a2a 0xb4c1d888d50c9a 0x2b7443a82470fd2) (w 0x91e12387e91b7e 0x1afa56ec2610e1d 0x22c45b38b1f0aaa 0x232c46383cf0baa)) (q (w 0x2bf6052811e8aab 0x235426d8d57028a 0x2d1e03782470762 0x33161e68dc71161) (w 0x56c6dfc0431bdd 0x13c46fe87c5118e 0x91c25b83b111aa 0x305c2d98abc9b8f))))) (q (q (q (q (w 0x1ec1d888d50aaa 0x2d9c46383cf1162 0x9243cf83cf1162 0x47a2aac8c70496) (w 0x51c0a280a50952 0x1e7c458806f0776 0x155446883db079a 0x15566e38247118e)) (q (w 0x116c46986211469 0x1e7c63486cd129e 0x155426d8b471642 0xec446a885b0452) (w 0x371c3f482d3048e 0x155c60e455590ea 0x16fc69e85db1a1a 0x331446885d90b66))) (q (q (w 0x15541d888d5118e 0x70c50d8ab0946b 0xbfc366894f0572 0x2d1c590879f02a2) (w 0xec446a8a3509b6 0x371c3f482d3048e 0xe02123c55510ea 0x73c29343b18712)) (q (w 0x5c00f82170a9e 0x1f74348867b018e 0xa74640825704be 0x2d822aac1950532) (w 0x18844698c451852 0xb5440988c90afa 0x1dd44e68a7d118e 0x19ee466804311aa)))) (q (q (q (w 0x233c0e7865913d9 0x2ff42aa822d0cf6 0x19cc16a88c70dae 0x195435386bb139a) (w 0x23543ba88c91026 0x216c123883f0086 0x36d4387467b90ea 0x28d632a86bb04be)) (q (w 0x1cba558c2331311 0x198c32f87250a4e 0x7340e280170cae 0x27ec4928211053a) (w 0x98412b825f127a 0x262464184950d9a 0x146a24ac19505aa 0x8cc4688b9d06c2))) (q (q (w 0xd8644788cb0452 0x25439381cd0cc9 0x116c29182b50326 0x31141308c811b4e) (w 0x2d1e409888d11a6 0x2d1c60bc6211199 0x1b344fd894f14fe 0x19ec1b084951312)) (q (w 0x15f444688c91026 0x91c41f88d505aa 0xcba24ac87510b6 0x176452f8b47874a) (w 0x2e7428c851b183b 0x262c622c2291853 0x232c0ca898d11a2 0x233c0e788d5111e)))))) (q (q (q (q (q (w 0x169c2928d04931b 0x195c331865f0e4a 0xad45e7826104be 0x6344a787391a06) (w 0x26244c586cd0326 0x14624c5c1cf05aa 0x2e4c2ec8b9d168e 0x262c114823311a2)) (q (w 0x1254467898d119a 0x204c46588c9111a 0x19ec41f885b111e 0x125643a824711aa) (w 0xa6233dca330531 0x73c467498b831a 0x27660e789d8931b 0x1cba519c5270a9d))) (q (q (w 0x97c51586651a86 0x33163ed8ad2968f 0x19cc5fe855505f9 0x273436b86a70d76) (w 0x31344684d038caa 0xbf46a1c2290466 0x204c4648d029b6b 0x340e42d88c70086)) (q (w 0x21d26e3ccbf11a1 0x340e123883f1a06 0x73c46785b3146d 0x31c00b82170386) (w 0x95c46881750cfe 0xa74119822d0456 0x1aec5fe82fd0532 0x195451a86d70d4e)))) (q (q (q (w 0x216c43a88131192 0x10c24a8247107e 0x216c43a8975118e 0x163446749758086) (w 0x14c34885251b6a 0xae412b8a2b0fba 0xbf4115820b056a 0x19544de89c10dae)) (q (w 0x232444685df171e 0x10c24a88751026 0x20fc42d818d0326 0x82c17e4a35848e) (w 0x19544de86d7056a 0x28d44698261171e 0x20fc42d887512ea 0x340c4668043048e))) (q (q (w 0x2eac20c861292eb 0x1d7c2aa84770cc2 0xabc108822d0cce 0x24cc33982991902) (w 0x19544e686a70d76 0x155616782d1032a 0x10c4638975182e 0x91c41f84950c72)) (q (w 0x2324409887510b6 0x198c0e68e00946b 0x17bc304809907e2 0x1b7c5c7867d0bd6) (w 0x25bc40c858a87e3 0x31c331815b00a6 0x148c0e782bb012a 0x19fc348874707e2))))) (q (q (q (q (w 0x64c0ba865f0cce 0x1b5c35d8c811316 0x2e3c32a86d91382 0x155451a88d304c2) (w 0x216c40988c9111a 0x125431c8247107e 0xb3c16888c70086 0x371a1f8c87512ea)) (q (w 0x153411485630aca 0x155600b801f042a 0x5d4291860b0bd5 0x185432646df8e4a) (w 0x2d1c2aa829c8e8f 0x71449e89fb124a 0xbf44ae86cd039a 0x232444688cf1a86))) (q (q (w 0x274a2aac1951026 0x146c28c808f06d6 0x24f644788cb00ba 0x26d415c8be30539) (w 0x2a7c35086a3137a 0x8a4118879f127a 0x6542aa81cf12ba 0x19ec6a1898c8aab)) (q (w 0x9842aa467b9906 0x1fa22aac1950cf6 0x1554350c2d3155a 0x12541f886590aab) (w 0x21d442d8247107e 0x198c36f8ac48cb3 0xad404a81cd038a 0x253c53f829b056e)))) (q (q (q (w 0x350c17e86cd13f6 0x204c464888d119e 0x19ec0c681930aaa 0x176c52185188cf7) (w 0xbf4114823311a2 0x73c15a894f0d9a 0x223c46586590cf6 0x12541f88555119a)) (q (w 0x21d442d8247107e 0xfc424a88750d42 0xfc62118c1c848f 0x125630180ad094d) (w 0xe0a253c625048d 0x34722aac7c513e6 0x34cc4d187e90216 0xbfc3cf87c502aa))) (q (q (w 0x1dd4366823117fa 0x231c02182951286 0x1966123887505aa 0x10c1ce8555136d) (w 0x91c43a82d5118e 0x345c0ad83528aab 0x375233dc8c70f8a 0x155646385551bfa)) (q (w 0x19ec2aa8659107d 0xb5425388d31512 0x17622aac87511aa 0x73c15a46598496) (w 0x93c12686aa8cf7 0x1b3468b8b7a849b 0x1a8e02189430ec6 0x357a3bac5210bdd))))))) (q (q (q (q (q (q (w 0x2cf46268247111e 0x22c249ec2470ece 0xdbc4ab8acb075a 0x167469e85870316) (w 0x233c5c789c10a42 0x208c11485d9119a 0x24f43518dfd0fd2 0xa5443a86291612)) (q (w 0x23442aa8043048e 0x1e7c0378a768d47 0x10c5da8229047e 0x1a8e41f86a3107e) (w 0x24f635581fd1af5 0x2cf24aecb5712dd 0x129c379897583c6 0x1a8c2aa82090306))) (q (q (w 0x268e0de8992931b 0x2cf40f181f71af5 0x8244c684a70de6 0x12824c6c5550d46) (w 0x253c38582b907fe 0x1fa416983010d9a 0x284437a88c51642 0x2abc25b888f1196)) (q (w 0x2f9c62685b30452 0xffe2aa804310ea 0x1c2e2d98d591899 0x1c2c49e85751325) (w 0x26341ff8c4d0412 0x2ed21ffc5550d46 0xffc46882330086 0x18a412343ff8d46)))) (q (q (q (w 0x18dc20b86128aab 0x2fc42d844178c66 0x167456b8bb48e17 0x129c46985211a0a) (w 0x10c5c789c1119a 0x25bc468493d90ea 0x10c4a186cd127a 0x1a8c1ff8555119e)) (q (w 0x155635e879e87ff 0x269a351cc9b1309 0x26366a6893d9a66 0x1a8a4decaaf156d) (w 0x26343cf46a38d4e 0x1fa40ad87c502ba 0x2636463824702aa 0x14845c789c10b19))) (q (q (w 0xffe4c683fe93e7 0x23544c6c2d51bed 0x28f40a44a3590ea 0x70c3fe8c8b01f6) (w 0x189437988750b2e 0x18fc2ce8ad7048e 0x21d416a86cf142a 0x1ff643a82d505fe)) (q (w 0x24cc5698cf31281 0x250636786d1142a 0x2a243fe88d105fe 0xb541ff862511a6) (w 0x2334123887511aa 0x15241ac86308ffb 0x169c4158493146f 0x104404e825b007e))))) (q (q (q (q (w 0x31e40e08ad30c7e 0x1ce453f8a151266 0x1b3436786d1124a 0x2a2417f84938a42) (w 0x2324446862511a6 0x21d446a82d51026 0x233c4668a35048e 0x91c314883f0ffa)) (q (w 0x165c0fa8bca8e73 0xd8460547fd8e32 0x167431f877d0dae 0x21d416a83ff0ffa) (w 0x302a1b0c6f30412 0xd8446882331282 0x235416a83ff119a 0x2a24469873910ea))) (q (q (w 0xd861238629094e 0x315c6058c4511a1 0x232444685210926 0xb5444788131196) (w 0x250631488cc8927 0x2a241b088cf0926 0x1ce451a84a711a6 0x91c43a83ff11aa)) (q (w 0x91c07d8dba86c3 0x1fa4278809e8927 0x8a417f82cd05a6 0xffc4a186cd0606) (w 0xcba04fc36110ea 0x30a446844a78aee 0x1b3418182290466 0xffc44788cb1286)))) (q (q (q (w 0x274a04fc09f107e 0x1ec6ef47398ffe 0x14523ffc8cb154e 0x1ffc51ac4db17f6) (w 0x91c31283ff0c52 0xae459f854a8fff 0xbfc366894f124a 0x24cc15b86330bc6)) (q (w 0xbfc36686d1129e 0x2a9c249807b0d42 0x189446983ff10ea 0x91c31488cd0aca) (w 0xd8404f87ff11a2 0xffc1238625146a 0x2e64537449386c2 0x2c2c180805d0d9a))) (q (q (w 0x1d9c3fe47ff839e 0x176411487ff119e 0x1a841238493107e 0x1ff643a83ff06c2) (w 0x60c0fb861b131d 0x233c3b387190b2e 0x1ff446882330ffe 0x91c43a86250d42)) (q (w 0x124c41f836107fe 0x16f41c78aca8927 0x19b467b46a18b66 0x1e7a336c23f1272) (w 0x1a84468866d01ce 0x223c4658629119a 0x2a9c249859d048e 0x1ffa336c361013e)))))) (q (q (q (q (q (w 0xd9416985db0452 0x146427889d30fd2 0x16cc2de88cf173e 0x1a86553888f1196) (w 0x1a84468874d1281 0x91c43a866d107e 0x167404f836107fe 0xd841ff89950926)) (q (w 0xb545ca8b06813f 0x146425b824710ea 0x1f121b0c8d507fe 0xcbc249c14d1332) (w 0x137426b84d90fd2 0x274c24987e889b3 0x223c465851909e2 0xd8604f83ff06c2))) (q (q (w 0x124e44788cb09b1 0x1e7c6a681510fd1 0x51c3a98071134e 0x14642498aa7019e) (w 0x1c45fa8c2a89b3 0x55c0a6879f0fd2 0x124c55384d90f8a 0xffc12383610a32)) (q (w 0x2bec42e409f813e 0xffe232851286c3 0xb1416581f705f1 0x136603c82248927) (w 0x19b6183830b0899 0xb92350c23b0605 0xb8c3f342e58d92 0x22f41e689108d93)))) (q (q (q (w 0x1ff619b8b388e9b 0x34e23ffc079044d 0xffc4a0cd3b09a2 0x23041e787ae87ff) (w 0x250c36682aa946b 0x144c25e8cd2947b 0x76c12182229487 0x24641e688c28487)) (q (w 0xd861b0886c94df 0x1d4253bc2331255 0x16f432747518312 0x281a54fc6f5065e) (w 0x164c5ee4a079206 0x22e127808a956f 0x1e823c3c3770f0d 0x246256bc7b1097a))) (q (q (w 0x1b92583c7f705c6 0x195a265c4cf0996 0xebc250849d0136 0x35d21d7c06500c6) (w 0x31343fa44cf85e6 0x14cc3184b218fee 0x351c47f4b3f8a6e 0x2c0078012968f)) (q (w 0x2f7605b80f09797 0x36825f8c3c71b85 0x1a140834bf5849e 0x5743c74007800e) (w 0xf34441410782aa 0x12845e3849e8d0b 0x305e0ca8d4097fb 0x153a60ec4650c6d))))) (q (q (q (q (w 0x1a409f4c29866e 0x1aaa62bc0cd188b 0x3c3914c7985ce 0x1a144394c838016) (w 0xbcc1788ae28d0b 0x334e0e78d6a95c7 0x340e005800f0e29 0x17ba682c1550fcd)) (q (w 0x254a69ec26107d6 0x350641488fd114a 0x350e48a84bd11bd 0x4d617b82030269) (w 0xe026acc1fd1add 0x4b26afc3150622 0x4143314d6f879a 0x7d43a841058206))) (q (q (w 0x65469b4d75837a 0x333666688bc9b6b 0x36ee43f8d931105 0x24426e3c565182d) (w 0x1c626eac883039e 0x56c3e94dd78a7a 0x3c00589be9bbf 0x340e47f8d02801f)) (q (w 0x1f0a6f7c3371215 0x24b41e68df988ee 0x3e46d800e9bfb 0x37e41e784770f19) (w 0x1e9c5e54df98a26 0x1ecc0ac878e9797 0x11dc3eb415998de 0x37fe23b87bc98df)))) (q (q (q (w 0x380628984bd1a71 0x31ba701c3cf0f4d 0x38067008df9097a 0x252c2848dfd0a25) (w 0x37f623387ce9297 0x38163e1814f0fcd 0xf343e9814f0fed 0x4341634e059c0a)) (q (w 0x235454486409c0f 0x249e49388ba9c13 0x2b5c4728cb91485 0x123a521cdf91c02) (w 0x2d8448b448f8652 0x73c48a4cb99232 0x11c43724df9910e 0x36221e9c3d307ae))) (q (q (w 0x336a6c4c1890016 0x2e343264317862e 0x32f665e8876971b 0x166a700c59f172d) (w 0x1fc46414e0b82da 0x1f4c23388d09907 0x383e06d8bda9c1b 0x2562702ce0516c5)) (q (w 0x314438a4e118c0e 0x81c6b84e138dce 0xd0e06883429ae3 0x2b8a1a2c0cf0689) (w 0xa2c6784ae385de 0x2dd618f8b7499e3 0x35ca361c31f0d85 0x13a44d04d73814e)))))))) (q (q (q (q (q (q (q (w 0x35ee0c18d7a9343 0x3632609c1651825 0x14d43854d8d82ca 0x28ae0b38a2a8e17) (w 0xffa6d4c5051b51 0x14141d743ff89fe 0x13fe2828cfc875f 0xfc24d0c6151341)) (q (w 0x14145fe43f19a8e 0x33f606d8d5097fb 0x102420e832917f1 0x74c4464bf996be) (w 0xb2a6a8c3071152 0x2b640158cfd02de 0x46c4e581450286 0x385e67b88e09c2b))) (q (q (w 0x1bf270cc1fb0ea1 0x28b453a89a71376 0x1b9a4ddc0fb0a12 0x1d546974e1b8a42) (w 0x38760c38a110c9a 0x79254eca9d1309 0x167c4764e1f83ea 0x1c3433e857e9c43)) (q (w 0x388e31488ea8aff 0x389628d8b9d0915 0x342c43a4e2799de 0x21dc26387e09a17) (w 0xa140d582a29c53 0x313c5b08d548357 0x13ac21385169c57 0x23cc5328b94884f)))) (q (q (q (w 0xcdc46e44eb91e2 0x2232716c44b0146 0x8142e2466d8cda 0x1fcc08088dc9c5f) (w 0x38ce138816e9c63 0x21d643a846510f1 0x2e160f08b85185d 0x358e6278e2b1ac5)) (q (w 0x38ae466846d0f9d 0x23526b1cd631971 0x312271ac8f308ca 0x1eaa624c54b0042) (w 0x36aa71bc8bd07a2 0x340c6c086330aca 0x32de65b87ec9c73 0x271270bce1711b9))) (q (q (w 0x2bc26b7c7151ade 0x11945914e3b833a 0x11944774b238d56 0x22744a94e3d91a2) (w 0x34640a24e3f9042 0x17160b685c49a33 0x39063738bb90e29 0x358a721c11715b1)) (q (w 0x1ca2722c5091a2e 0x1ca60a48a1900de 0x1eda723c15d198d 0x1ef2721ce4302b6) (w 0x18947224e4982b6 0x349669283bc9c8b 0x51a722c62b1c89 0x26b2725c0cf1c8e))))) (q (q (q (q (w 0x289437e86e71c22 0x43464f4e119c8a 0x32e2722c1550fee 0x28947254e119c22) (w 0x393e3158e3c9c9b 0x233454485650f05 0x384472784650c56 0x27a708c6250a12)) (q (w 0x39462328e4f8c56 0x392a708ce111ac6 0x18947084e4b9a9a 0x394e4f28c649c23) (w 0x522721ce4d1c85 0x16743284e4d80e2 0x181425b82cd19f2 0x25645b1892b0e96))) (q (q (w 0x257401b46519286 0x395e1778dc09cab 0x5540ad87b30f82 0x5b272cce111caa) (w 0x396e16382c504e2 0x26ea72ccc9f1cb1 0x45c4ddc10d0c56 0x19443734e5d8c4a)) (q (w 0x384472c8e5d023a 0x3962328c0370466 0x194632884651a46 0x348e08b810d0e45) (w 0x194632881551cb2 0x181425985930c91 0xe744fe84b712e2 0xe7451287d2873b)))) (q (q (q (w 0xb2c71e82cd05de 0x9c43158e5b081a 0x384428487150022 0x45c38a439d8ca2) (w 0xe76328839d1c23 0x19441ce8e451bbd 0x2b6464f87b6873b 0x391672a865182b6)) (q (w 0x396605280cf0f6d 0x3144373810b0fe5 0x391472a851102aa 0x395656c87149c8b) (w 0x2d8c08c810b12e1 0x1c5472a8e5d9ca2 0x1c521cece45073a 0xe740aa87f71a9a))) (q (q (w 0xb3417f439d9c8a 0x223c72ace5b1c8b 0x3144232862b1cbf 0x37da730c9430d9a) (w 0x398e0088e5b059a 0x3142730ce610dce 0x2ec50c4e659ca2 0x1cc1de83310896)) (q (w 0xf345cd89511176 0x22ea733c09f12e6 0x399c06c83cd1432 0x398473286e71ca2) (w 0x9c416540d9873a 0x25e45c04e6183c2 0x34725c0c3bb06de 0x1b9c6288d1d88ca)))))) (q (q (q (q (q (w 0x39a606c81171ccf 0x1cc5c086251495 0x23741e689511176 0x233406c8e5101f6) (w 0x25461ce8e691cca 0x25440898a511bed 0x39a473280d91cce 0x139c25840d98c56)) (q (w 0x292e1778e5a92a3 0x3d607a8b0301e1 0x1fca581c46518a1 0x2c0c37381551a9a) (w 0xe7406c8e431c9e 0x1c5406a872881b3 0x3972394c0d9073a 0x3643948715022e))) (q (q (w 0x2c0e02080888e53 0x377c0aa8e4b0fed 0x3661ce80d90e52 0x17ba1cec3371181) (w 0x99a394c16702d2 0x2e5c2f583ef0736 0x38d454482dd0afe 0x273453e8b8f1c12)) (q (w 0x232444689430ee2 0x2b3c0d54b8191a6 0x2b3e2908b808357 0x11bc23988cd119e) (w 0x14245328b6308ca 0x29d46d289a69703 0x11944694da58a12 0x10345328b8116c6)))) (q (q (q (w 0x142414a8da504e2 0x182c1334b81855a 0x24c60a85ef06ae 0x26b429083eb0886) (w 0x350c46a891b121e 0x354459f84b90976 0x25cc5cd8b6315f6 0x99e4e68a7d1266)) (q (w 0x234c46784bd159d 0x11bc2398e35119a 0xa54133c26708ca 0xfac3ba4acf8a12) (w 0x22ac12a86e70eeb 0x1034008888f1146 0xab45c08acf1496 0x2b3e4e68a7d0c56))) (q (q (w 0x1b3457d88af1ca9 0x12f40f94b819286 0x38d444688c91512 0x2e04232846f08e6) (w 0x2e064a187710a12 0x12fc49582291641 0x289468b4b2196c6 0x292c72d82cd1642)) (q (w 0x16cc2ca831102da 0x2b3c2be8b81167a 0x18ac37980d90b8e 0xc440b74acf8a12) (w 0x39840f082cb0b36 0x99e28482669643 0x14245b18e6314e9 0xb1418d8b8c9703))))) (q (q (q (q (w 0x2e0452582ef0642 0xab43798b2104ce 0x397a133cacf052a 0x18ac133846516ae) (w 0x18ac46242678c4a 0x99c06c845708ca 0x112c1ce890c84cf 0x8c44c2431b8146)) (q (w 0x35ea1cec7d10f1a 0x292e4ba8b3d03ee 0x2b3e3b186cd16f5 0x1afa5abc46508ad) (w 0xedc191832b0742 0x2d5c06c43a1973e 0xdf2133c267013e 0x18ac1334b578652))) (q (q (w 0x9240ce822084cf 0x16de2db8c5496f7 0x10ae4a186cd0855 0x110a5c0ce1504cd) (w 0x5bc2064b8d9a92 0x2d844c68884881b 0x163415782fe931b 0x12cc1f0836f0bde)) (q (w 0x29f44e084b70962 0x2e3c5b185210d9a 0x221c48a8943139a 0x31564c6890f1236) (w 0x26b42018b8d013d 0x12c425983e10712 0x25cc5b18b9b096e 0x99c5c08c55131a)))) (q (q (q (w 0x99c5c08e5084cf 0x100e14489f084cf 0x99c5b184b70855 0x3da133cb811ca2) (w 0xeda4c6c36306ce 0x189413349f1963e 0x2e064fa8e0a84cf 0x99c08b89bb04cd)) (q (w 0x46c13381171a3a 0xddc45d426784ce 0x394422b80d89377 0x1e32133c62504ce) (w 0x99a22bc15d02b6 0x5546914b8d8ca2 0x3964255812c98ab 0x5740ad89310026))) (q (q (w 0x394437389bf0dfa 0x1c43f34d1d98aa 0x1fe43f9878f1262 0x51c0aa815d0fd6) (w 0x347423280a50216 0x99c62a8e4f04ce 0x1c8a5c6c625171a 0x19440878d1d82aa)) (q (w 0x99e1338b8d15ea 0x1532328c5211ad5 0x5d42b58637086e 0x7340e2866318ee) (w 0x253c49289330572 0x1b34368825b04ca 0xb4c1188c6915c2 0x2b6c634426582a2))))))) (q (q (q (q (q (w 0x89411382290386 0x99457b81a300ea 0x230445d87e705a6 0x22dc4448873101e) (w 0x2bbc00a809f0a0e 0x189407d810f1c1e 0x385406d81430c52 0xd3c379426598da)) (q (w 0x2aee1c48abb0702 0x10ce219843715fd 0xd4a21bc2e306a5 0x2146427885114aa) (w 0x1d4a132c62b04c9 0x9961328aa705be 0xb7e66a85050681 0xd0629c81851bad))) (q (q (w 0x394a132c62b04c9 0x28ec0214a5580f6 0x299c1b78c329477 0x1c7c5ac4a6788be) (w 0x136c5fd8183040a 0x2b8453185c095c3 0x10c1fb84db17f6 0x170608c85fa87ef)) (q (w 0x18ac31283f70a29 0x2b9a2fdc04309b6 0x9942fd8a6395ea 0x299c37e45fb8c56) (w 0x26b438a87490dce 0x17ec272826515ea 0x10c28a86250de6 0x1484219882694cf)))) (q (q (q (w 0x181c2cf863d0aca 0x269c3a486e70dfa 0x99457a89ad0e2a 0x189437985fb09ca) (w 0x10ce3158a67096e 0x10cc272c26514c5 0x45c04f44338c56 0x17c13289a715b2)) (q (w 0xdf2219c62b0866 0x1ac223cc47908fa 0x1c022fdc6db0a76 0x10a29dcac30a76) (w 0xda435846db932a 0x1c0661983890bf6 0x1b6c21980430a36 0x2d5c3c083a08db7))) (q (q (w 0x99428d83dd037e 0x223c4f784330086 0x2b0a413c6db00be 0xe840c78a450646) (w 0x108c6a684f894c7 0x1b0c4f3851b085e 0x10cc021826514c6 0x28ea132c6db104e)) (q (w 0x10ce021896508f2 0x2a9a132c62b04c9 0x27f2132c26509ca 0x141446144e585c6) (w 0x18ac13246db91ca 0x14143f542658c52 0xe1436345058fce 0x2b4406943858622))))) (q (q (q (q (w 0x241c48188fb1c72 0x61c0c0818511fe 0x2d2c5c98700904f 0x10dc487470186c6) (w 0x139221bc90d0fe6 0x28c216fc6db05be 0xa62272c00d0022 0x46c62946db832a)) (q (w 0x293417188871463 0x5443c64a3b859a 0x299e06e8bda94c7 0x27f216fc14d05bd) (w 0x1fc4561c2e3029a 0x2b0a568c9071afe 0x22ac45787230c0e 0x2b4434f800d0022))) (q (q (w 0x10c26e84db08be 0x10c23f82350c46 0x141431182de8d3f 0x13944e986c709de) (w 0x10bc11a869f13d2 0xb7e021845f08fe 0x2072272c2590531 0xdd402142df85be)) (q (w 0x14160688d5689df 0x2bb44f4c7570a31 0x10c16f8ae5154e 0x2b0e28388c285bf) (w 0x1e3a568c46d0f85 0x242a570c14d02ae 0x291a36dc8690db6 0x10c28d8b9d08a2)))) (q (q (q (w 0x25944134a4785be 0xcac5f68519096e 0x188c16f8043148e 0x286408b8c5e904f) (w 0x2d9c1a6845318ca 0xd36547826500f6 0xb7c5478a410085 0x1cec31b4a47904e)) (q (w 0x117c1a68847032a 0x23fc29085650a36 0x240c5f6843311ee 0x291c195886311f6) (w 0x9940218623104e 0x1eca1a6c2df151e 0x55c3e9443394c6 0x2a5c3c7473b8f5a))) (q (q (w 0xeda413ccd70f62 0x10c16f838508a2 0xef422984aa870b 0x31ac3d3445180e2) (w 0x2a943b586d708a2 0x1f34681862711ee 0x61c0c0818512ca 0x207422f847f070a)) (w 0xd3616f834d0086 0x14621c2c1790b89 0xd34021881d0d3e 0x69b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,163425615864559321056148537350),(5,1026919682631073927),(7,981883686357368922),(9,80274013601808),(27,11677712430),(28,423371354281426970),(31,1630361895557636173),(33,1835103),(35,109412682498185),(36,76473487395749536770457772),(47,14630510679),(54,127007485730951),(67,62128715923488),(69,8892091831589153112200),(79,14362820694),(81,12618090910408166268950),(90,113812943519879),(92,121508115734677),(101,1282437145588709876344517400990511179273355296),(105,14020088509202183315548),(108,8855473083909187313758),(115,1026934527514255455),(122,55616786497414924738887814),(127,1135020363647705166),(130,122407096840672632358789126),(131,85771571437601),(150,113259496652878),(154,623988277693617491513252724884),(156,86321730314382),(172,702645114417979425),(176,9798991907),(181,106663836270726),(182,106664104706182),(183,106664641577094),(184,15234908294),(186,14905419600110310195234),(187,106663970488454),(188,106664238923910),(189,106664775794822),(196,107214464712872),(199,1049465171377447046),(205,10847144907794660253702),(207,792729753027199111),(212,819750800968704134),(213,467997858884264306003884032134),(214,1035927981128999046),(223,1035947225669755014),(224,13651113095330943262770),(227,1135026960717471834),(233,12618090910408166268998),(234,10994520702001000833034),(235,777516413555760094553181634604),(236,10994736881380184383498),(238,1085496717980590253),(241,102266259734699),(242,128654538801323),(243,128655344107691),(244,128655344124075),(246,226507180802136),(249,63140865388219903370051416335550316610),(256,9298240006267967250602),(279,1657386792527454249),(282,121506236194840),(288,2271877479334687806636249575604240),(289,842269349196734606),(291,117660227911766),(294,8892294512816187121750),(306,1499231),(307,1035928528602538078),(308,2312442300355490579888528234397714),(314,896376796195283413657660768326),(315,1089971177462849682),(320,15532680960609123450900),(321,102816753819818),(328,1139543762471190740),(340,129207784546474),(341,175925014822929),(349,423370803921633306),(352,1612345298024734790),(367,13826064479),(370,2515266397298923014271456770277404),(395,9335151511563211866289),(397,6937183316948720518830955654995990),(415,12027664488512367419398),(416,129207985717422),(417,14429642776),(418,12282159128),(420,1139543212648358115),(421,127008023109774),(422,14430044255),(424,1035941177416278150),(425,563013181245980704),(432,76170370235846239772393504),(438,14698094739),(442,139103322202328),(446,76473450457222096153542850),(447,232760536037143348928926007322),(448,1058470170803519662),(449,12282175630),(450,76171182131347188857585798),(453,119860593524939),(454,128656686547147),(455,128657491853515),(456,108211921663782136115421254),(458,13208765035231608365154),(462,747786511497275891038583717902),(464,8892384612299277197510),(471,7890714018136336792444254701240335),(472,8670987648569691291822),(476,13893132430),(489,123314603015266129202921497),(494,9335137988668561154249),(504,1085489020795371696),(505,282280555275775397087943393298),(506,12470512453668838203410),(507,626470808745912667174380101727),(508,9298172442926768554140),(511,871585957584304634248542478368),(513,139102986346675),(515,995413179554291858),(516,1089988771796639890),(517,1089990970819895442),(518,626468389197028844303149056134),(523,13873626950668336824372),(530,626470808561485763231843156162),(531,1013427026764472460),(533,1139531658312744992),(534,13893156879),(535,1802335),(537,702645114417455128),(539,76171255895766996477476896),(540,1058466323049865370),(542,13892788359),(543,986390583378493498),(548,37783212025558349061521496),(554,1040455772025438313),(555,83572548182049),(557,11585073225236054728730),(572,626470506145563418837789630658),(573,8412692696941886718105),(579,9335137998014879834326),(580,123159866687640),(582,819754099772031030),(583,1008925627301560472),(585,9298001285247925452954),(586,9003105606939358675099),(588,6937420966373282454330931436748870),(595,72846377841457033391915177),(597,13892763793),(598,120960977551507),(613,123314123386407213708361757),(614,122408351372412926619615298),(615,1139543211641249949),(618,2515266406971510306941989988876316),(620,932341891634348167),(623,1139531116543705242),(624,8412710713539151020189),(626,1396179110094872614),(629,623994928077041559123224412220),(631,139102919524447),(635,2292159902540046336915620455915554),(637,1053945129088696474),(638,8707921672962785788108),(639,12765628834750780792858),(640,131953073455153),(641,9003105586046356021395),(642,118209245290641),(657,194620672491619),(658,194621209362531),(659,194621209395299),(661,481935743771099215),(662,1859799),(663,16242262243),(669,9298244509318107463880),(680,1026942225639629000),(682,963884132999020560),(684,15637995687),(685,3837386676579804241942),(696,13282160193960348811304),(700,128108541313192),(701,131957033337000),(703,8458074324795659913752771180585042),(704,131951059410991),(705,63145347823023719496319548222385512474),(712,15101296729),(722,986391685037965469),(724,18777373921608059592012762774524723234),(727,8929066404872709161106),(728,13429788193594314162220),(731,132506923163821),(732,104575551798932480008347677),(733,927841585306451985),(736,120960977641619),(737,1135037413930541228),(743,57128644878783260614418486),(758,1878064824006098994),(763,1080977172481187894),(764,9335142488417951441051),(765,9298244509318107455688),(766,1094495119531794579),(777,13724936101522781667380),(781,1103514965451964596),(782,134706416484532),(783,819741454247182390),(802,16443482301),(808,109412029908202684592807978),(810,3539038),(811,14351864145614343323654),(812,132506990272657),(813,14499438098204019736582),(814,837748151007264784),(815,14315123789751604543522),(816,206715971444761),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,14020088508102268911676),(821,927843787484307514),(822,1540348726613663766),(823,2810167),(824,3547451),(825,3449191),(826,1008919578443644982),(828,1080987069697146934),(829,11585037196439035723823),(830,3416435),(831,3318039),(832,423364206314962958),(833,3186971),(834,1080977172749623354),(835,3318049),(836,3350817),(837,14499591230488700059682),(838,14794739135668052885538),(839,14499591248083033849922),(840,3187043),(841,1612416766616289350),(842,3186983),(844,3186987),(848,175924612169745),(849,15975555966604409176111),(850,3800452647788931833870),(851,3547439),(852,12618009843415447429145),(853,963869287847886934),(854,1080963972637253686),(855,3187015),(856,1135039612953886923),(858,986406528444915883),(861,3547447),(862,13893157009),(863,1085497268005273800),(864,626470506403817828721353949353),(865,1058472370632253645),(866,4612122919274195320861),(867,8412728726839155589314),(868,927827293534535741),(869,9798991939),(873,1139544862318485724),(874,1139543212648243401),(875,3547457),(876,51680737902614),(877,93700606493217118994448431),(878,14647165200672710262850),(879,67133518563449852033142546417290903586),(880,14942313105852063088706),(881,9798991973),(882,15052993570294320398402),(883,126453636186214),(885,8486511180284925698087),(886,100067437764751),(887,1026944424528675010),(888,13355924648406880313355),(889,16242229475),(890,9335079443521531822237),(892,3187027),(893,8929215044004330766538),(894,133050705952882),(896,76171218952772795779113161),(897,2842967),(898,8929282601297611768013),(899,1612350795918622790),(901,307042983687456028022492430370),(902,3416411),(903,423371354281492506),(904,3514715),(905,1139543212648308937),(906,131951194325104),(908,8707921672960638042284),(909,819734303528837174),(910,3514721),(911,134706416525492),(912,13892722759),(913,85771705958428),(916,203417369329699),(917,1053941280395296874),(918,16174129201),(919,1612345298024587305),(920,13893189777),(922,2271889873848535090615370251567138),(924,42041744306580179925009874519949164738),(925,1080947483117223969),(926,1441220607819079721),(927,3481963),(931,1139544311153205436),(932,128652659441770),(934,1080992567254663265),(935,819738151819616310),(936,1026919682631098536),(937,13892763783),(938,1139543762806735053),(939,8412728729038447247554),(940,1058448728716075162),(944,15705358563),(946,1062978719844114637),(947,1859767),(948,1008892086827352125),(950,14942313108601580388418),(951,222109000089699),(953,3473502),(954,111829881547431942942285874),(956,927840490828922958),(957,563001634427633696),(959,14020088505352482938909),(960,76473450479740094625972418),(961,7785480286),(962,13355827335),(963,104576695564622343550132250),(964,309519165997612314212440637474),(965,1026919683100868776),(968,15101173917),(969,175930249486368),(987,83572682702872),(1005,1843293),(1006,14315123789751940145186),(1022,108202661326189092844003375),(1023,932341341542989959),(1025,11745312913),(1027,12550643862),(1029,8412728729037172129949),(1030,175925820129309),(1032,1135026963334570077),(1034,206715971362841),(1036,1639378441600868396),(1038,1769567),(1039,2842718),(1041,423370803787333661),(1043,76171255562494026310746128),(1045,259998541189180248672323338274),(1047,963870386151424146),(1049,25234710644),(1051,175925820301344),(1053,14905419600110645796898),(1054,120410617757883),(1056,102816485294234),(1057,1094478076094660755),(1058,1139531114798727325),(1060,792729752825897095),(1061,1058449279075868826),(1064,76171255643565416404860960),(1082,1008923976758140986),(1166,4243016879569929216026),(1167,123709756629147),(1168,196819561537603),(1169,196819561537571),(1170,3383655),(1171,1080990368231374945),(1172,1035951067181686880),(1173,51681073430560),(1174,1080987066072694873),(1175,113813010899089),(1176,4243215057748501389391),(1177,3449209),(1178,3088705),(1179,63778654126112),(1180,175929444007953),(1181,1139534415615172698),(1182,963854442695893078),(1183,3088737),(1184,9298086840444423774301),(1185,3383390),(1186,468422193693638681),(1187,1085496717980573866),(1188,7785398360),(1189,72543149920036594800885792),(1190,468430992001515558),(1191,3383611),(1192,1139531116342124698),(1193,2028448957264014187371642338213922),(1194,3481959),(1195,4243233078744483151910),(1196,522479686094930008),(1197,1085463729074946190),(1198,62128715587616),(1199,1058466873409683663),(1200,15839617219),(1201,981904030141407378),(1202,1974501),(1203,13892698247),(1204,118211392708743),(1205,1058448728514674830),(1206,11142297321521979711530),(1207,175929444130848),(1208,8855419025868775497821),(1209,3506270),(1210,76473450479738993033724076),(1211,1080949679992578107),(1212,13892698183),(1213,10134642830),(1214,1204366),(1215,1914089222441615402),(1216,113811266068646),(1217,8486484121854260568154),(1218,11142315338119512449038),(1219,1094481374629748870),(1220,175930249535536),(1221,1396146124410445865),(1222,7416487435122425118868),(1223,139104596893867),(1224,2629947),(1225,139104396075240),(1226,16980386011),(1227,1139543212648317130),(1228,15101141145),(1229,309519770017750728561620647968),(1230,14429659278),(1231,14429667481),(1232,76473524289237686672859340),(1233,1139543212647915689),(1234,13892968602),(1235,117657543163990),(1236,1013428123927216264),(1237,100065357119542),(1238,138548264091772),(1239,8265123242997524987979),(1240,3481935),(1241,3514703),(1242,3449143),(1243,563013731270230048),(1244,4612203982415536037905),(1245,8486430074260350001227),(1246,626470506366937860168910078109),(1247,119856566419546),(1248,3416427),(1249,8486322025257252274310),(1250,123155101302880),(1251,102264380375098),(1252,837755852756664378),(1253,14698438810),(1254,3440734),(1255,1053958323832209555),(1256,1139536065151385753),(1257,9335079445721964413122),(1258,626467483757186866425871523994),(1259,1657386792527921199),(1260,3948026603128125538351),(1261,1139534415145410646),(1262,3481903),(1263,96768767647783),(1264,8486322025257252348046),(1265,120409074057386),(1266,13893132463),(1267,981902376309932127),(1268,1026944424797077698),(1269,2028448957264014187361744988487686),(1270,563001634427650090),(1271,125908712865887),(1272,1085497266461556937),(1273,4243233078744483184682),(1274,14765744323),(1275,163425616307353245215308726278),(1276,86321931640974),(1277,3383607),(1278,63777580482592),(1279,2629943),(1280,10067550355),(1281,16980418780),(1282,3449175),(1283,1089970077414260850),(1284,4280068011299847987225),(1285,120958493655094),(1286,8412526042313250930856),(1287,8633913996085943459883),(1288,9335079443522806939842),(1289,1008923976489705526),(1290,3416445),(1291,2810177),(1292,113811198787734),(1293,113811266068650),(1294,14315123807345938333762),(1295,16980418748),(1296,1135006073687965820),(1297,10336018579),(1298,12550611091),(1299,29319919527920163138961440),(1300,120409073827982),(1301,2028404386284037923462673126735878),(1302,102814740168794),(1303,1058448728581857446),(1304,120409543901371),(1305,108211921663782136048042022),(1306,1089984369185931361),(1307,113652235435006656753975369),(1308,14698070163),(1309,9298145408131105529885),(1310,51680200884241),(1311,1896072624640409638),(1312,1139536065151434946),(1313,7140032168159245733069954675884064),(1314,1035945575462789254),(1316,8486484121853924925523),(1317,76473487400253688703828142),(1318,138548934582331),(1319,563001633689305117),(1320,1035930179346415677),(1321,1089973374874959933),(1322,113811198722182),(1323,1135035759427665981),(1324,1612350795918393382),(1325,896312544523829383),(1326,8634085096041432768608),(1327,132505715417264),(1328,8264979098121628237856),(1330,1135030266030686301),(1331,14429593735),(1332,1139544312227045589),(1333,127007485706375),(1334,16174678121),(1335,1135039061318140001),(1336,11585037196439035699226),(1337,94905289007684416478355482),(1338,8265123215512351850589),(1339,508958438966288416),(1340,211690075354963982),(1341,11142315338119445266446),(1342,3449203),(1343,3383667),(1344,3039553),(1345,16174678125),(1346,76171219020333935068840108),(1347,129207314800775),(1348,1135040161366581334),(1349,1090003058870198289),(1350,846779546565034131),(1351,1695939),(1352,16175136817),(1353,12013748371),(1354,14429937811),(1356,1228827),(1357,1080983767000760399),(1358,11142527033691016134703),(1359,626470506071704371203474423965),(1360,123709421101208),(1361,2170465435547780508135207559380998),(1362,206715770167384),(1363,119861130412127),(1364,10537320595),(1365,23019192408),(1366,16980385949),(1367,132506990731465),(1368,1441220607819079727),(1369,2028466290842674116885172300431366),(1370,14161232019),(1371,130305953980587),(1372,13651108582383788974135),(1373,599234011486632664189098901639),(1374,1053944579131490446),(1375,1090000864007831664),(1376,131949046661206),(1377,1135020364117303383),(1378,7651246166),(1379,76171219020333934464827560),(1380,113809588076679),(1381,13893189807),(1382,10403078286),(1383,226515569279008),(1384,927825092095434830),(1385,1711436585595797564),(1386,14698602643),(1387,9298140877039728304144),(1388,12282183827),(1389,1445688469694529562),(1390,4243174508307478405146),(1391,1163287),(1392,85771570913305),(1393,1139514620849135674),(1396,963849492678582358),(1397,139104060383445),(1400,8633913992795529773222),(1401,13893189767),(1402,14698340499),(1404,11745280135),(1405,563003285842886688),(1406,981886983818403991),(1408,63144820480375838162978865977171083298),(1409,905307647472943244),(1410,10335936647),(1411,1135039057962598461),(1412,7651115062),(1413,2213825487468602064910),(1414,1080981572138434655),(1415,120960977617083),(1416,14698127502),(1417,8486466091509342396455),(1418,113810661818503),(1419,1666400589322010674),(1420,11745304711),(1421,1008926723457204320),(1422,11208343687),(1423,132506990485703),(1424,71032730672954528108855430),(1425,8265105214309727010905),(1426,129207314800782),(1427,14429569159),(1428,1261591),(1429,6715407536293379751953),(1430,1080944183911129167),(1431,14430101639),(1432,873795096478564498),(1433,10335928343),(1434,963884133267947606),(1435,981902378188660782),(1436,13208332681418425950255),(1437,981902376712265752),(1438,1139543212648317098),(1439,25233760344),(1440,2028466291749516073564784185065478),(1441,8486186851289478258712),(1442,837748702038319162),(1443,15369371760),(1444,76473487368724642081915051),(1445,129207314800838),(1446,139100838338653),(1447,990912328639144083),(1448,139104060407989),(1449,842269349196808334),(1450,96218677321870),(1452,1139544861244612796),(1453,927843787484176442),(1454,12550643854),(1455,1053962723422486682),(1456,68727195025496),(1457,436900847076180000),(1458,423388948615282714),(1459,13893157039),(1460,604185469818179189645885489330),(1461,8634067138824709456076),(1462,175930249314333),(1463,120409141239986),(1464,8707908137971828523062),(1465,13356005721448725102666),(1466,1035948325181448397),(1467,8412728726838417309849),(1468,16174096433),(1469,1085468127255675049),(1470,9298244509318241878237),(1471,134702725243050),(1472,71032730821593108833255558),(1473,5756041755716806778913),(1474,76171182131326297667141807),(1475,15101255881),(1476,27918237784),(1477,123314123386402266375880770),(1479,3407966),(1480,4612122919274195189789),(1482,563013181648896060),(1483,563013732344250460),(1484,1163291),(1485,3514711),(1486,1843413),(1487,1053962173465329862),(1488,9335151511563212128460),(1489,103366643826845),(1490,1843289),(1491,15089999657227509891106),(1492,16617114724944771795730637837180223498),(1493,436900847076179993),(1494,423386197420032025),(1495,262474119589653374185372729350),(1496,132506923630797),(1497,123616539322239865447612450),(1498,6308626464),(1499,18777373906753686220839840057850413062),(1500,508963388647661600),(1501,132506989559840),(1502,842273196279382070),(1503,981886983818403975),(1504,3468402267055859392541),(1505,2908499),(1506,120960976576539),(1507,2332724719933924086383570313297926),(1508,29058629664),(1509,810742502202146832),(1510,129207784521837),(1511,11585118260682304167978),(1512,175930249535520),(1513,76171182131347190535807180),(1514,13651153627726985224245),(1515,7600846768577071595633),(1516,16617195862012337906097615703833329682),(1518,6789217056979600720008),(1519,12282085511),(1520,1058470171877425322),(1521,221207),(1522,1085496718383251629),(1523,1139543212648267957),(1524,103366642786331),(1525,10335993871),(1526,8634116677871190270156),(1527,1035941725963935914),(1528,123315045737123898500702274),(1529,1666456664415027250),(1530,132506654679185),(1531,1139543212715376813),(1532,73148646149317541103878290),(1533,1139543762471190745),(1534,57491443542417847953778846112267059206),(1535,599233709292125307270466224332),(1536,932341891634348177),(1537,122105197364106410166902818),(1538,71333560152741101678542877),(1539,1441290985154633760),(1540,206724361191540),(1541,1441220604195110944),(1542,120960977617053),(1543,8929070911221921120426),(1544,222108463186019),(1545,247605539200129040543652315146),(1546,522480785271013458),(1547,108202698242195238399959087),(1548,1612416766616059942),(1549,139104396075113),(1550,206715166138455),(1551,8633923006042299809964),(1552,1040428282691272873),(1553,103366643761299),(1554,130306826453197),(1555,1139544862318100653),(1556,13208332681419566997542),(1557,13892796561),(1558,132506990387373),(1559,7158183480145401471146),(1560,120410416062609),(1561,1035947225669820618),(1562,1058466323519676623),(1563,96218677100583),(1564,6937391252185562137352696987500616),(1565,127007486197961),(1566,9335115471769533120691),(1567,133055739748507),(1568,4280081525947692154912),(1569,1094477525197996179),(1570,84672462856327),(1571,1103514961828012178),(1572,487301631484064890391735115939970007236679),(1573,15089945614031377539106),(1574,139104396075184),(1575,6980091992),(1576,62129319952472),(1577,106665245892762),(1578,842258351462817825),(1579,84672664182919),(1580,896344759033901351275193958474),(1581,1135011021960085660),(1582,106664641618054),(1584,131956429406352),(1585,3367548648892260790728930442054176270729756678),(1586,873794544776364166),(1587,119861197070426),(1590,13893034119),(1591,1134990677303369817),(1592,8486159873122960269351),(1593,1058470171944542378),(1594,7505070975485792990906023131537458),(1595,2089335797133173826439968242941962),(1596,64684505060910222651138134),(1597,111829918476942290041921591),(1598,129206173646957),(1599,423364756406353958),(1600,1396179110363324454),(1601,810742502202245148),(1602,6973639401789924311054),(1603,11806479189566281744401),(1604,139102919409821),(1605,12282159190),(1606,1139543762470928564),(1607,563013732344332348),(1608,1089992620221554834),(1609,102814606057614),(1610,9298244509316563935374),(1611,8412728726837745918105),(1612,873797845257437327),(1613,1228815),(1614,15503843463),(1615,12282183833),(1616,8892204438074592379026),(1617,986399381686542483),(1618,8670996655219123085482),(1619,1008891537675518010),(1620,120409141239978),(1621,139104395583661),(1622,96217603424391),(1623,10268893238),(1624,1080944183910981649),(1625,927827292729384988),(1626,1080983771161567322),(1627,1008892088639234076),(1628,9298249016208349970520),(1629,1080977172750008378),(1630,8265123232005697019962),(1631,1139543212648366256),(1632,1139536065151557826),(1633,14429692051),(1634,1711491561848463420),(1635,96217066496016),(1636,128657558978707),(1637,873796744336490630),(1638,1053955572166901857),(1639,981863890114265167),(1640,981897978128900186),(1641,109411734719758510718410799),(1644,8486321992267675230262),(1645,9335151511563211866284),(1646,1139513522210095274),(1647,106664641642630),(1648,7896026203352466604166),(1649,8670987648019868377263),(1650,1058470170803527855),(1651,8670811983991209574535),(1652,96218677297287),(1653,604188190048847275151204991154),(1654,1080983771161952346),(1655,1135030815786868892),(1656,1139542662825058485),(1657,15100256345),(1658,96768768532615),(1659,1657386792527913008),(1660,1657386792527913007),(1661,1139544862318485692),(1662,106664910217367),(1663,990912328639144093),(1664,131957033476264),(1665,1080962878159519856),(1666,927827291655487521),(1667,15053101674829869383732),(1668,53332622573593),(1669,963872585039945786),(1670,70729023428980979902242951),(1671,819738701038542902),(1672,684627416702459991),(1673,132503836164269),(1674,123155503587415),(1675,123159664853081),(1676,986394982230376582),(1677,7896134288640320413774),(1678,702641815212007457),(1679,1026944423119003801),(1680,128104850071694),(1681,102814740168732),(1682,70730646931632093517693062),(1683,788221753809748046),(1684,15101288605),(1685,8412728729036769173657),(1686,972878684850552855),(1687,76473598022154291630325941),(1688,68917073748282960992985282),(1689,10268844167),(1690,120406858768467),(1691,13208386729564038815782),(1692,1135020365459718241),(1693,927827294809759772),(1694,111829881506892948957519927),(1695,990912328102002771),(1696,594245071879327059109264850984),(1698,1035907085978312783),(1699,16175112368),(1701,8892384588107202551974),(1702,12282208403),(1703,579425459663930110099156222086),(1705,1026944424662884552),(1706,1135033558256984169),(1707,11745280145),(1708,139104395698349),(1709,13893181575),(1710,873798944769106062),(1711,129205704016046),(1712,113811198763143),(1713,9298249016216268816472),(1714,564559297458000805908477755526),(1715,846818694760842776950768074774),(1716,846824135148410040490903928854),(1717,13355924648408021327914),(1718,12282126478),(1719,1080987069696852102),(1720,15906078861),(1721,103366643605651),(1722,1049464069583937707),(1723,13651113095330339184727),(1724,10884029392041627942946),(1725,1139543762806472877),(1726,68917073748281861346967709),(1727,138554707320949),(1728,9298248983227028275317),(1729,1089984369185931377),(1730,124806650757288),(1731,8412557571359201657000),(1732,1026919682631073959),(1733,1135040163111411824),(1734,247606446115881703097323814922),(1735,963870386016690230),(1736,13208386732862775025734),(1737,206715971575911),(1738,990912328102273181),(1739,132502896590993),(1740,68915671624569631903293594),(1741,123314603015258981706301506),(1742,12618090910408098652182),(1743,76473487395749536770457777),(1744,132506654736553),(1745,66195846802871445708161179),(1747,1396179110363324438),(1748,409871001766641678),(1749,1035926881885814886),(1750,1630433370859986986),(1751,2028471242602572963435951522136070),(1752,139103322177693),(1753,11437247068317056942099),(1754,108203104088588605979025455),(1755,11807051242930184871984),(1756,238047958810662),(1757,13873032533796472127546),(1758,102816082534545),(1759,8265105198911530434592),(1760,106665245892765),(1761,123315045737123898500644930),(1762,846779546430816403),(1763,108203030283588565171888175),(1764,10847144907794660253719),(1765,113812004118673),(1766,10537345171),(1767,9335016375533689962582),(1768,1914089222441812010),(1769,1058466873409659027),(1770,8855491099955487432747),(1772,4612194984015730294826),(1773,13356528173640116355114),(1774,8892294512816187367510),(1775,1080947480969617441),(1776,8892366571509669748870),(1777,129207314800815),(1778,226507784413232),(1779,1058470171877425195),(1780,1008923970047172625),(1781,792729753094307879),(1782,8043744255183340355613),(1783,8855473044873370263623),(1784,132506654941360),(1785,9335137998015349260457),(1786,1139543211708489904),(1788,9298212957725321977899),(1789,1049465169229701263),(1790,8486186877131357364311),(1791,837753100084912186),(1792,4612208498113751269468),(1793,125903745851471),(1794,594273484292761436827440349272),(1795,103366643761309),(1798,8855401009271242760281),(1799,12282110087),(1800,1080966725309087856),(1801,8855473063568222175320),(1803,111230030877649032968880176),(1804,1067478468093370536),(1805,8486159873126987292771),(1806,626470808782806145974608036021),(1807,128654740144299),(1808,8634085101539662078048),(1809,123157584068704),(1810,123709421060248),(1811,9298172442926902378648),(1812,8043618171438351753274),(1813,1035945572240769113),(1814,6937153602757642903437406078885910),(1815,76171182140359338062487722),(1816,8486484144393913065499),(1817,873801144329461894),(1818,1135030265761988697),(1819,1053955572166959210),(1821,70729023460506727251017897),(1822,1080987070233444441),(1823,4665206778834143300767217378230312),(1824,72544035336750875657232416),(1826,21476384800),(1827,788210208736026657),(1828,837753100084658209),(1830,113809789468817),(1831,12483747926),(1835,139101241565341),(1837,7158183480145871061126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146451285511669 0x207416f80431c4a 0x17c132824713de 0x2a3c4f44451869a) (w 0x114e22882df0086 0x12a4301843d19bd 0x14e43108c33094a 0x10c28c889b0a7e)) (q (w 0x240c6bf84488b8b 0x2f4c47f88fb0b8a 0xcac29c845f12ca 0xb7c49d8907096e) (w 0xd34196848b0a32 0x11442488043103a 0x2e1c55342df88a6 0x10a1a6c04305be))) (q (q (w 0x2c2a224c2df170e 0xb2c0e1823102ae 0x50c62980a7059a 0x2cdc02e81170f3e) (w 0x2d9c1de89e701ce 0x2cec28d8d5b06c6 0x10c4cc8449048e 0xb7c193831d04ca)) (q (w 0x190202fc34d00be 0x39e48c8b071b16 0xd361718607136d 0x23521c2c1710709) (w 0x141c3f344519586 0x7fc02d44538fd2 0x38fa0ffc089011e 0x2a942d585ad0ade)))) (q (q (q (w 0x18dc2ce8bbb161a 0x1b4450a89330c86 0x14dc30786110d9e 0x117c0a689fd16da) (w 0x266428d8621046a 0x114c25b82df06aa 0x112402f804309ba 0x10c26e84531476)) (q (w 0x112422882df063a 0x1716021851900be 0x141e46985071181 0x1ddc49988330a35) (w 0x137422982e315a6 0x181c02f8043096e 0x171428385190892 0x265422484510086))) (q (q (w 0x19a2228c05f0086 0x1b6c426445385c6 0x10de55284368a0f 0x1c021fbc3f709dd) (w 0x10c28c851b09b6 0x1124228805f05be 0x18d43028b6889df 0x1b440a1893318ba)) (q (w 0x1c42808ae10606 0x2d9c25284a900ee 0xd8c61983bd1696 0xb7c18e826508be) (w 0x1884277844908a2 0x146c02f804309ba 0x26642178043046a 0x39a132c2df0086))))) (q (q (q (q (w 0x28544998561086e 0x29e436786d10316 0x140441388510606 0x174038852f15c2) (w 0xd8c1de8b4b16ce 0x17c16f845f06d2 0x146c13284ef08a2 0x17c02184dd096e)) (q (w 0x39e0218519046a 0x112422883f700bd 0x39a02fc26509de 0x10c16f805f1332) (w 0x1f7c53988528087 0x114c46a405f90ce 0x39e3f488cf11a2 0x13f211ac9e50701))) (q (q (w 0xc345d742658b66 0xfde570843285bf 0x10be3de814d0fc1 0x2392219c0431285) (w 0x10de48a88c309fe 0x1e32224c81f09fd 0x5743ce445187a2 0x5743d04453916a)) (q (w 0x13be0ae87aa894b 0x1dea2e2ca6f11e5 0x3ec27f469f8086 0x1f1c0a687ea8d9f) (w 0x1b6e0ad87d08da3 0x21e2380c0dd18b9 0x13bc476477b879a 0x1f240ab87a289df)))) (q (q (q (w 0x56c4e2445788ae 0x10c0ca8680903b 0x22d422488ec8d03 0xe9435f44498086) (w 0x209e71088ee903f 0x4a419c15d0f51 0xddc5b9484780c2 0x1b6e36d88ec909b)) (q (w 0x37c2428c24b0449 0x16cc35f48f78496 0x24ee0a887a0920f 0xbf24a1c1550fd5) (w 0x11f44e949e78466 0x24ae021892a93df 0x1c8c51dc14d0f6d 0x51c03483f6948f))) (q (q (w 0x291e54a8a4701ba 0x146a364c6c91185 0x6543ca4a6388fe 0x76c3c54a6f8f52) (w 0x29ce16382c504de 0x13ea424c1a71091 0x9240cf4a79930e 0x2a9e086899e952f)) (q (w 0x15ea561c1c30591 0x1dec4414ae19a42 0x209c479477b90e6 0x2b966be851a904f) (w 0x30ba573c51f0701 0x2bb617f8229059a 0x2bbe485819510d1 0x2ed24e6c0431399)))))) (q (q (q (q (q (w 0x2bb41814af78086 0x2bfe68288b495db 0x2c1e3fb815511dd 0x2c2e021895d11dd) (w 0x2d924a5c0431295 0x287c4834b0d8086 0x2cd60218c40920f 0x144a221c0430885)) (q (w 0x10c25045138086 0x127e021849e8943 0x112a24ec0430939 0x10c226444b8086) (w 0x111e0218446889b 0x1112251c0430945 0x10c1d944458086 0x293e0218a4e8767))) (q (q (w 0x289a59bc04316c5 0x10c5b04a278086 0x1b6602186d89677 0x25225abc0431759) (w 0x10c3c149498086 0x195602186548f07 0x25ca5b0c043171d 0x10c3b949738086)) (q (w 0x28260218a088ee7 0x126215dc0430575 0x10c01b44998086 0x2d8e0218c38806f) (w 0x1b124f6c04313d9 0x10c5e046c58086 0x16e602185b896cb 0x30524abc04312ad)))) (q (q (q (w 0x10c5d54b698086 0x2e360218d08970f 0x2562411c0431045 0x10c5cb49598086) (w 0x2e4e0218b94971f 0xdfa387c0430e1d 0x10c6ec437f8086 0x160e0218582972b)) (q (w 0x27ca4ecc04313b1 0x10c63f49f38086 0x1a9602186a4972f 0x257201cc0430071) (w 0x10c53b495d8086 0x2b760218adc94ef 0x31425d5c0431ac5 0x10c65c4bad8086))) (q (q (w 0x2ed60218e00975f 0x38b2275c04309d5 0x10c7094bc18086 0x290e0218a4297a7) (w 0x2e425edc043189d 0x10c7024b918086 0x19b6021866c982b 0x266a2bfc0430afd)) (q (w 0x10c133499b8086 0x28f60218a3c84cf 0x36218dc0430635 0x10c04340d98086) (w 0x10e021842a810f 0x1740308223006d 0x30e65cd844a8857 0x6b21bfc10106fd))))) (q (q (q (q (w 0x37ec1114c41805a 0x28d44784c4f8442 0x11c423a86e498a3 0x11d61f8851a88e3) (w 0xbfa62fc1151b31 0x31ae6e18c69974e 0x31fe0a1810b0df9 0xb3c17e4cb99a66)) (q (w 0x7140e6866302ea 0x854109818d0326 0x1bf266ac6d70d4e 0x4bc0444cd780d2) (w 0x57465c87ae825f 0x56c3ea81550ff2 0x32406686fc9a0b 0x56c3ea8d051a13))) (q (q (w 0x3486012808e9a0b 0x23c26a1c3b71181 0x3ca6a4cd050a32 0x1dc205cc5170172) (w 0x358e3218d518866 0x22ac481899913a5 0x2c026bfcd0511e2 0x195421986d70ee2)) (q (w 0x34ac3fc4d8b85aa 0x23c4455890302a2 0x32e26ccc7af1a0a 0x1b5c17e4cb99a12) (w 0x370e1198da58caa 0xb8c6848d57109e 0x246c6cc8cb90ff2 0x10cc3664d999afe)))) (q (q (q (w 0x17641148da49baf 0x1fe45bb82e3074a 0x366448b8d1f0a36 0x22ac4818d7f1236) (w 0x35266a48d0511e2 0xc410f81c30071 0x29444280fb0dfa 0x1bc6ab8dbd1006)) (q (w 0x5343fc81570f5e 0xbec1148d490faa 0x35fe23a8518843f 0x87c4278233122e) (w 0x341447888ab0452 0x29c5618212843f 0x2d74403805d19ae 0x26241668885021a))) (q (q (w 0x1dcc36689dd05fa 0x1ebc0a687f90866 0x2b0e6a487d502ae 0x23c45618aad1235) (w 0x1f540a687f91a0a 0x2b6c4c44ac39a92 0x70c556891b05aa 0x3ec37e8031044e)) (q (w 0x36f440180a5110a 0x2b0c01b806f1aae 0x1ebc0a687f9043e 0x23c46a487d502ae) (w 0x8a4495421f9a0a 0x335e0e782ba9587 0xd42682c0711339 0x2d2a1a8c45d0c4e))))))) (q (q (q (q (q (q (w 0x6bc5d34b4b86c6 0x338a6a4c30305fe 0x80c0484d998ece 0x4740548b5e8407) (w 0x37de0f089c29bb3 0x2c321a7c34f16cd 0x15d41be4dfb87d6 0xdf619183291762)) (q (w 0x128a253c4a71325 0x7f41014bb187d6 0x38061cf838a8407 0x303a6b2c00b1ac9) (w 0x9844414e058506 0x382e1b78bb09c13 0x13fa709c0770289 0xfbc2514e158e22))) (q (q (w 0x180c3b38cea9c43 0x38b6276875499d7 0x4a39cc4db0e71 0xfac24f4e398022) (w 0x390e1f5844c9c7f 0x392e43c880d0fd9 0x29c2728c1571479 0x2a4457b4a718202)) (q (w 0x39560f08aec9ca7 0x2bda19ac3350a91 0x2e6c2264e59847e 0x397e35d86549cbb) (w 0x2d82730cd510c7d 0x398e1f585ed8bda 0x12825e4cbc90ca9 0x2f943554e6586de)))) (q (q (q (w 0x37741108c210aa6 0x223c6e0455383c2 0x399e6de87e897cb 0x223c0ad8d7f118d) (w 0x34cc51289a69cd3 0x39a4735c7c5013e 0x9341738be49cd3 0x39aa126c09f1cd2)) (q (w 0x9343f48be5829a 0x39a61668da4849b 0x1a411989a71ae6 0x36f45ae8807107e) (w 0x1fa404f824d11a2 0x25fc3b9424d97ca 0x1e7c0ae88c692ff 0x347c3f44be5849a))) (q (q (w 0x2f940ab81510f8a 0x232c447824d0f3e 0x2f9664f8246849b 0x28940a180cd134d) (w 0x43404f4be597ca 0x12f42894be597ca 0xa3e14782a69b7b 0x25ca153c2eb18f1)) (q (w 0x1cfc3b94c798e3a 0x39862cf8e609cd7 0x882736c2cd1791 0x24f2620c2231882) (w 0x4063493d9926 0x9344ae4001800a 0x25c1344005907e 0x39be13d8268818f))))) (q (q (q (q (w 0x128a738c0bb1aad 0x39ce1bb8d6b0bce 0x27344da8e710539 0x1b34181823f0f3e) (w 0x10cc42d8005049a 0x1ffe0d387fe9ceb 0x39a73bc0bb100d 0x39e3f488d509a2)) (q (w 0x11bc23982db0b51 0x21c17f823d0472 0x223440988c915ee 0xf4c5c345a9849a) (w 0x16a636685a887a7 0x2ec086806f027d 0x8e4172827b0db2 0x1f145c682ff047a))) (q (q (w 0x23242d487e917ca 0xab442d824d1026 0x18e43668247000a 0xf5c63545a995d2) (w 0x2e346a4823d07a6 0x23540738be50f8a 0x223440988c90b52 0x15f473a85c7049a)) (q (w 0x399a073c7710d9a 0x14123824d16da 0x1e7a1e9c8d50d9a 0x1b3412683d31272) (w 0x16a61268e5887a7 0x5140528d2101c1 0x8a4002806f1aae 0x16a43cf8af713b6)))) (q (q (q (w 0x93407388c707a6 0x8a457b40e78866 0x62c0f0822107a7 0x1407388cf1cea) (w 0x2bda002c247049a 0x2dfc32540e7849a 0x78459e45a985d2 0x276e5368bda9273)) (q (w 0x37c44e94a6d9a2e 0x26042ab85da95d3 0x39c114800511a2 0x2ba42c8804296ff) (w 0x1cd60d887348b23 0x178c3708c030531 0x192c2ce85890782 0x2f6c319846f0c0a))) (q (q (w 0x164446383c70e6a 0x223c40988c904f2 0x8a446888cb111a 0x195435d87630a82) (w 0x7bc16687730e7e 0x93421986cd05fe 0x70c0ed8da10d56 0x22c421986cd15da)) (q (w 0x216c126888f16fe 0x234449c88cf11a6 0x39c1148247000a 0x2bb40e18dda84f3) (w 0x10cc3b986cd0e7e 0x8a413c88cd0a42 0x234c126888f01ce 0x144688939119e)))))) (q (q (q (q (q (w 0x9341e940e7848e 0x164608b8b3084f3 0x9e42ed85630f05 0x1446885e39512) (w 0x37b2073c0e71273 0x1fa43ac89b71b46 0x30bc16682a7050a 0x223c46a8a8904f2)) (q (w 0x1bcc2a9817f049a 0x14bc0f0800511a2 0x16a2153c24701ce 0x154c0f082a70b66) (w 0x91c073852f0de6 0x24da073c00511a2 0x17642ea82290ac6 0x18142a9c24d054f))) (q (q (w 0x23442d9864b0b53 0x91c35582e9000a 0x23441a4852e926f 0x2bb649c86f3000a) (w 0x264c0ef81bd126d 0x23441238b3d189a 0x1e0a0decaed000a 0x6f449c4aed9512)) (q (w 0x14ac2f08586837b 0x193446284b706ee 0x1e0c17486191c3a 0x36842b986ab065e) (w 0x16f42df8db5119a 0x176c2ec85630b3a 0x216c447824704f2 0x234c00288d11196)))) (q (q (q (w 0x1dcc39f8955119e 0x39c41f88b1037a 0x6f600288d10bc6 0x17862b086ed0779) (w 0x234413cc2790bb5 0x3ec25045e3800a 0x2a246e7864a8ddb 0xa9e12682a70c0a)) (q (w 0x2ba453680711279 0x186451e864d0f3e 0x223c2df86ab05d2 0x2bb441f88cb049a) (w 0x39c12382a70ba6 0x178c2ba8563037a 0x2bb230cc00511a2 0x186419782a70b7a))) (q (q (w 0x223c12385750ae6 0x158c00288d11196 0x10b435242a78bc6 0x1552216c83f10b6) (w 0x1534198842d0462 0x158c0de877312aa 0x233442d81950bc6 0x39e073883f054e)) (q (w 0x9bc539840719d5 0x25fa0dec50302fe 0x2d646f442a786ee 0x1e7c45882a7118a) (w 0x269c0cf806b00f2 0x1aac6ee8c2f0386 0x16742d988cf037a 0x223c326864b0a06))))) (q (q (q (q (w 0x232c360406b9196 0x223c30b8ddd0c2a 0x185c3558ddd0bb2 0x234412380e700d6) (w 0x934736406b800a 0x394a035c06b033f 0x154c2de832f0aee 0x93444786050c2a)) (q (w 0x39c00288d11196 0xcbc2bb8278837b 0x19341d288cb111e 0x368458942798c96) (w 0x2bdc35d82290532 0x107467582550caa 0x1934126888f04f2 0x39b441f864b0b66))) (q (q (w 0x216c00288d101ce 0x1ac35581bd049a 0xba449b8c1e837b 0x39c0de817f04de) (w 0x309a035c06b048e 0x1ac17685bf0b52 0x16123800511a2 0x934035cdd716d9)) (q (w 0x4343f4800511aa 0x39e0cf8247058a 0x1b345b688070fd1 0x95436c80bb0866) (w 0x235442d824d01ce 0x2832002c247000a 0x128a073c2eb05ce 0x216443383eb06ee)))) (q (q (q (w 0x70c2cc419f90ba 0x91e5528864837b 0x51a13cc3c91b35 0xe2203c07b1ac2) (w 0x140e080842d85a6 0x101c2a9c97d1355 0x2b6c180440780f6 0x3ec3ef885305a6)) (q (w 0x25cc6028e148aab 0x219c42e82a70b3a 0x15544b5811b057e 0x3ec2038859029a) (w 0x8a406687bb028a 0xc411381c319ea 0x154e0a387df0aa6 0x8a42aac1511045))) (q (q (w 0x214c03787950fbe 0x154c03a89ab022e 0xf446bf88688aeb 0x16e22d4c85910ae) (w 0x217443583eb0fb6 0x101c2ba85a88b73 0x15d62a9806f0f2a 0x21ac2dc87031b39)) (q (w 0x30e44b945a98922 0x16a22f1c3370b73 0x21642f188650c42 0x18845c9886a8b53) (w 0x21b416c85e310ca 0x217428c84b709b6 0x50c05d88590b52 0x217459582a68b53)))))))) (q (q (q (q (q (q (q (w 0x70c10c88671992 0x16a442982cb0eb2 0x1f7c20388591b1e 0x215c62e806f0f2a) (w 0x35c0028caf0f76 0x1d44d585750286 0x2e6c4b945538aa6 0x16a62028b5e8aeb)) (q (w 0x2e4a30ac23f0d3d 0x13c443684b705aa 0x363c2f146198aa6 0x21ac360c62110ca) (w 0x35c00285190c32 0x1d44d580bb195e 0x101c42c81450286 0x1b04002461990a6))) (q (q (w 0x21ac2ba8d9c8d83 0x374360c0050d82 0x21740a387bb0176 0x187c08780751632) (w 0x154c20388590c32 0x217436087ba8c33 0x26ac05d8caf01ae 0x2d740a18d2900ea)) (q (w 0x21642a98619021a 0x92c3564553880e 0x51c05289ab19ea 0x101c42c806f1006) (w 0x216438d855310be 0x101e2a9885f080e 0x2c9a2a9c61f0285 0xb546b1461980ea)))) (q (q (q (w 0x1b063038b8e8d5b 0xeec1de83630aa1 0x149c0cb854e86c7 0xe463928390832f) (w 0x122150c2a10595 0xd8c28d470399e2 0x245426387f4907f 0x2336735858c90b7)) (q (w 0x17cc16286450961 0x191c2e145f38bea 0x181c2f54205840a 0x234e33e8b608b87) (w 0x84246ac2610575 0x92461049378466 0x19be3378da69273 0x25f66d389ff17a1))) (q (q (w 0x112c226840f07e9 0x25d40fa8c4c92ff 0x273c5af41f5967a 0x268c6264975823a) (w 0x88c0d9896a9347 0xbbc70341b383c2 0x120c2428424939f 0x53472b87ea884b)) (q (w 0xbbc5d144839126 0x156e2b2855a890b 0x8844ffc2450f15 0x22c2135c26b16f6) (w 0x230445e88bb0eea 0x297447548bd9166 0x29b6233878c94bb 0x281459b8d35088d))))) (q (q (q (q (w 0xcdc7214a73939a 0xe8e1d1805a9513 0xe3e26d84ed071d 0x2b6e477882713ad) (w 0x22ca576ce0d11dd 0xb8c3c74b139782 0x2cae0f08596964f 0x112a598ca8f1115)) (q (w 0x2b344d24b5f8182 0x27946ae4acd80f6 0x38ec5064b7f80f6 0x14641ee89d2941b) (w 0xf764b2851b132a 0x36825c3ca5f0a29 0x2e1c1974ba38492 0x2f962328512970f))) (q (q (w 0x522601c0770291 0x301608d807501b6 0x3862610cd730291 0xbbc2d24c278a7a) (w 0x251e0ef89468b4b 0x1d524d0c3291341 0x267449e44e389c6 0x26764b28b7c927b)) (q (w 0x207a35fc9650d7d 0x604253481f8646 0xdf6195837c894f 0x1cd25bec1891ac9) (w 0x1ec6a747358a66 0xd460688350985f 0xdf240fc32b103d 0x17cc301437d863e)))) (q (q (q (w 0x31ae0668cac9873 0xda656c10f0285 0x25bc1148a1b9436 0xc543014cf18606) (w 0x2ec2234ceb99d6 0x34d62328b349a43 0xbb617682e91b09 0x17726a4c22b0e69)) (q (w 0x1f6c27f45778aee 0x358611887a29a9f 0x21e24a0c941166d 0x100c3c54d639c92) (w 0x17646ba85d48f17 0x1f5a154c2a90b6a 0x4da2dac8f30cc2 0x16fc5fb4135826a))) (q (q (w 0x26c20783f28cc3 0x23bc49486328137 0xaa6154826487e7 0x221a5fbc4bd1185) (w 0x293652687e105c6 0x1cd25fbcbf71165 0x9244ff4d659056 0x35d619b844293ff)) (q (w 0x12d62598c910969 0x309e2ca8c270b35 0x33bc3988d530a35 0x354e6f788be9923) (w 0x111c43280c10f9d 0x5443d14d9b9aea 0x144a6d0c1070fda 0x2ec36c4bf197e2)))))) (q (q (q (q (q (w 0x1bbe3c886ee9b9f 0x91a504c3eb1411 0xcdc6c842479b1e 0x3e414680f29b23) (w 0x1fc43f289d281f3 0x8c42aa428d89e2 0x37762368ace9bb7 0x129a6f4c1cf0071)) (q (w 0x37ca253c5b314d2 0x20543e34a698492 0xce44bf4815918a 0x37b64d8877292ff) (w 0x238448887751215 0x23826f7c8d1122e 0x364446e4df19bf6 0x17b26f9c8df118a))) (q (q (w 0x381e1f58dfb17d2 0x1522680cd010a35 0x12fc6684c499892 0x178a706cb371a76) (w 0xc442cd4e158182 0x38ee0f08e19862a 0x18c3404e439caa 0x30c6d94e49839a)) (q (w 0xdd65bb83749b67 0xe6e1c9839b0b0d 0x3792279c4f30e8d 0x5543e447478866) (w 0x5343f64de58f66 0x2204290887e9ca7 0x336666c88669cab 0xcba733c1cf12d9)))) (q (q (q (w 0x5b25a5cc351696 0x355c6cb8b190192 0x31344d18250986b 0x161433987fc84a3) (w 0x37b41d98681139a 0x261c3ac4e6b866e 0x16cc3b282649ceb 0x14419d89ea84cb)) (q (w 0xd5c1f783e71ad6 0x148427f83b30736 0x1cfc4d883770a56 0xf9e4b987110ee6) (w 0x1aec5ed843b0539 0x181c63d443b8caa 0x43c5828b108ecb 0x9d639f827493d7))) (q (q (w 0x2a0e1148a830b01 0x3ca582c0db1805 0x297462c4c7b8836 0xeea62cc8ef11da) (w 0xb8c3f945fb8bf6 0x280c3c54e79921e 0x24046bb88c88f17 0x232629b853111b2)) (q (w 0x23663d487750f55 0x2bda564c02b1591 0x80c17b45018a02 0xbde5cd84468407) (w 0x2f726bbca3d0f45 0x108463d4bdd854a 0x27f668b89fc8843 0x31ee05480a50871))))) (q (q (q (q (w 0x146c28c83a716ed 0x39ee19b8a58874f 0x39f634f85cd0d59 0x316e3ac8c5b1095) (w 0x6b273fc3ad0b15 0x9e01381b504ce 0x183c4a484150c79 0x1b3417e8ba70dca)) (q (w 0x17442b684330ee2 0x1f9a0dac4330e96 0x172c31f441587a2 0x36c3914e8185fa) (w 0x17243604e8381aa 0x1fb42858b3a8b93 0x1e2413d86de9d0b 0x181c3198d930ade))) (q (q (w 0x29f42d586e10b5a 0x1fbc4e68b930d82 0x181c5da87e30fb2 0x11bc23984330ec6) (w 0x7b22d6ce850fda 0x3a142d684330b92 0x2e9459d41ed8c0e 0x38bc2cb41ed83da)) (q (w 0x172611f87aa8b5b 0x23aa1a5c07b0695 0x1d45ef46df9bfa 0x3345df813e8f13) (w 0x35ac412413f80ea 0x1f225dac16502d2 0x14aa4a2c85f128a 0x13fa6fec4c107c6)))) (q (q (q (w 0x840cd4e2f99e6 0x16b41008b848043 0x69c674420183c2 0x2e1608b86fc8b5b) (w 0x1bf2674c0750df9 0x1bf2742ca251a66 0x26644f44e8786da 0x3a2656f829c93d3)) (q (w 0x213a745c43d1d0d 0x3592746c15b12ba 0x9fc0f7841906be 0x2f2457b894917b6) (w 0x20b463c85130732 0x3a3423b815b1152 0x139c6ca4c798faa 0x2cdc25c8b8a9acb))) (q (q (w 0x2bda5c5c3c108e2 0x22ac6bf4d95845a 0x8a463c88f11d1b 0x87c4ae8af7122e) (w 0x347c3fc4c79909e 0x2f244e8891b05c6 0x87c63c88ab1206 0xcdc232844a9d1f)) (q (w 0x9446ac8d7a9d23 0x31fe6848c7e84a3 0x3a1a65cccb918f1 0x50a6accc791a66) (w 0x22143fc810d1a12 0x3a1e63c82d505c6 0x35643d782311255 0x87c7438bc89d27))))))) (q (q (q (q (q (q (w 0x1fe453888849d0f 0x195465c86711d0a 0x8c462687af1226 0x3a1c48d8c790452) (w 0x87c53b891711c6 0x3a4c10f892b109e 0x28d2538c21f109e 0x3a3c4788d591d16)) (q (w 0x34245f54a3598f2 0x31e416381c30426 0x19543538a71059a 0x12fc7324beb909e) (w 0x43437e87f915e6 0x23c45f580fb022e 0x25cc38888e31d1e 0x27e437e4a35946a))) (q (q (w 0x294c4c2805d087a 0x29c463c8a35110a 0x213c32a86a71226 0x32e47428a52946b) (w 0x3142538ca7118f2 0x28d25f5ca711d1e 0x213c53887af0462 0x944545484f97d6)) (q (w 0x246c53887af109e 0x213e74788f11d0e 0x1bf451ac3d319e9 0x1bc4018147014a) (w 0x245a538c21f109e 0x29c410f87af1cb2 0x213c58c8c7e94e3 0x317408b87589517)))) (q (q (q (w 0x2fae42788ab0dfa 0x2fac628c07519cd 0x31741654beb909e 0x31e637e80a51156) (w 0xa9c2ce8d83157d 0x200c55fc8c11226 0x376447181c3014a 0x213c10c86fd17d6)) (q (w 0x2fae37e897b18f2 0x1bf4427807b12f5 0x28d44274beb97d6 0x1bf251acbeb043e) (w 0x2ec14e46fd92f6 0x2fae314886a92f7 0x77263cc2d51791 0x11b45af41dd8aba))) (q (q (w 0x31fe5d38bc896bf 0x1cd265cc21f15ed 0x29644864ce786be 0xef40c583310abe) (w 0x23043d780731802 0x157e42783cd07b6 0x87401682671881 0x70c73f88c09803)) (q (w 0x15346008223077a 0x6dc2ab8559121a 0x16743b9873f109e 0x245c2ed85630bb2) (w 0x15664e686730abe 0xdbc19883ad1a85 0x153460e8ac4875b 0x8840e1858b075a))))) (q (q (q (q (w 0x1cfc499884f0ab2 0x244c2ec859d0ee6 0x245c2ed8563189a 0x8a44e686730abe) (w 0x9fc4a943ad9972 0x18cc0f7835d08de 0x273449982ff17b6 0x162c1c984330d9a)) (q (w 0x62c0d782210386 0x16744898563075a 0x245c2ec8c4d0bb6 0x2404454882d0abe) (w 0x2734339821f109e 0x32e411487730e7e 0x1536037884e875b 0x1334370846f166d))) (q (q (w 0x8dc1ec83d502ea 0x10cc36687930d42 0x68c0d28266846f 0x1fe473b88848ab3) (w 0x21ac5b68bd1053a 0x1534112818b0ab2 0x213c11489cd136a 0x8dc3d784330d9a)) (q (w 0x87c65c83ad1236 0x8de41688a91202 0x2b120eec1dd0441 0x146c47843ad8a82) (w 0x1d45c2454d846e 0x157e51a884f028e 0x210450389ff03b9 0x78449c855f0eb2)))) (q (q (q (w 0x776538884f1206 0x157e71687810a35 0x8dc4788e8d14e1 0x157c34f891a8f5f) (w 0x22ac48187af0452 0x29c411b88f1043e 0x51a0eec1dd110a 0x213c0d3821d0dfa)) (q (w 0x28945458a52846f 0xa745e480c10faa 0x88c67486550d76 0x213c10f818b046e) (w 0x33244714223875a 0x1bc03d81c3157e 0x88c112822119d2 0x7765f581dd109e))) (q (q (w 0x7760ee82291971 0x2b3a111c5d3189d 0x243210fc21f08be 0x77622f81dd175a) (w 0x87a11bc46d0085 0x77448b421f8866 0x12ca0eec54d043e 0x11b42dc421f89b6)) (q (w 0x15362c08984875b 0x1b7412e83e90bdd 0x1c2c3a087430cae 0x7c40d885cb0b62) (w 0x2e5c1ad804f0036 0x19543538d37042e 0x2d8433e877312aa 0x6e29088cd072e)))))) (q (q (q (q (q (w 0x976093812515a5 0x39821cbc2d91725 0x29043eb43e98c0e 0x11f422f89590c0e) (w 0x7743e987cd0f82 0x16c631387cf0c46 0x1f042d8862708f1 0x117c4a444798f9a)) (q (w 0x1bf631181dc8b63 0x11e43eb85b10c0e 0x8fc3c644798a36 0x1d06290884c8b63) (w 0x16cc36a8aeb0915 0x1d0e3868b608dab 0x277c15a47af89fe 0x98435d86711902))) (q (q (w 0x1fe6085816c8fab 0x178a416c10b0f6d 0xbec5cb484f8a22 0x12ec50e486b8072) (w 0x65c5a048858972 0x1a441d783b306ee 0xf1c1e0850f143a 0x25cc3b9871112aa)) (q (w 0x65e19b83e307d6 0x1bc0a380bb109d 0x65a454c4570f92 0x22a43dc89731366) (w 0x1f243e587bf0f6a 0x299c66187b6832f 0x37940cb87c50f73 0x1ee46f2419788ae)))) (q (q (q (w 0x18840ee47bf88ae 0x1f3a455c3eb1153 0xfac0ee81970c42 0x111a0cbc7bf0f8a) (w 0x2ec4b98b9b0a22 0x1efe3dc81430f8a 0x1ee40a38d210f89 0x25cc5868b9b0a1a)) (q (w 0x3ec08587b700d2 0x1f246f281970f7e 0x2b243db419788ae 0x1c461581470216) (w 0x115c6f281970f86 0x65c61887c6832f 0xad2286c4571bca 0x1efe1308c810416))) (q (q (w 0x77431085e30f9d 0x1f0c3e28d151676 0x25443eb80bb0a1a 0x50c4f587b70152) (w 0x65c3e38de5021e 0x143622b8de50f72 0x98446a8bc50bd9 0x23bc2b289448bdb)) (q (w 0x21a2310c6eb11d6 0x1f1a3e2c7d30182 0x112c22683eb08da 0x1f240608d689183) (w 0x2ac2fa8c4691c7 0x98c12c8aa28beb 0x2634014804491e3 0x12c207bc45d01ee))))) (q (q (q (q (w 0x188c002490189b6 0x177c316462383ba 0x240e26d89f48c5b 0xe02486ca2b0569) (w 0x17c40ee49138412 0x245e08d89ca8be3 0x1464195832d09f1 0xb0436e432d9922)) (q (w 0x7544fb869b0676 0x27343398377119a 0xb0662181dc83ab 0x8fc2e483e90f61) (w 0x1b9462582fc8d37 0xe001897e8dbb 0x2da248dc0c10a19 0x25161f589398c0e))) (q (q (w 0x16ae26185ab171d 0x2cda423c8470259 0x254e23b8949169a 0x772200c40103b9) (w 0x9bc0ee46258c4a 0x185e30b81dc84df 0x772301c60303b9 0x177c30e45298a52)) (q (w 0x25664c381dc8c3b 0x772297c5df0a5d 0x177c13b46018c02 0x102e2ef840a84ef) (w 0x10221fdc3fb03b9 0x10140ee44098bbe 0x17fe2ff81dc880b 0x2d22139c27303b9)))) (q (q (q (w 0x177c379497f8bbe 0x1c7e2ef871e8de7 0xa424c3c9a103b9 0x177c5ff42918bbe) (w 0x1bee2ef86fa931b 0x1c122fec5fd03b9 0x177c5fd47058bbe 0x1d562ef87549343)) (q (w 0x30fa30dc5df0c35 0x12540ee49df8bbe 0x210e42181dc892b 0x36024fac5df1af5) (w 0x177c64649f78bbe 0x1262ef8048940f 0x17e251ac5df1b3d 0x177c5d545f98bbe))) (q (q (w 0x294e2ef8bae9483 0x3872275c5df09d5 0x177c18d4a718bbe 0x292e2ef8a4a8637) (w 0x2aea271c5df09c5 0x29e40ee4a8b8bbe 0x2aee2ef8e2c94f3 0x381255fc5df17f1)) (q (w 0x177c6074ac58bbe 0x2d2667581dc95d7 0x77239cc5df0e71 0x16a40ee45f38be6) (w 0x22f62ef88bc8b53 0x10922d7c5df0b5d 0x30e40ee44258bbe 0x12d62ef84b4969b))))))))) (q (q (q (q (q (q (q (q (w 0x7725c2c5df1bdd 0x13cc0ee44a7894e 0x9462ef825089e7 0x772464c5df1191) (w 0x177c2af41dd9cea 0x1c0e2ef87028abf 0x220a2efc5df11c5 0x73c4e348e392ee)) (q (w 0x51c02e82170e92 0x2eae1698bc892ef 0x1c45d7c10b1b41 0x23525e2c1470286) (w 0xf1c5fe4beb8386 0x2fee63788f297f3 0x2ff6421816d058d 0x1eba5ffc9af18b1))) (q (q (w 0x5345e44c01898e 0x30c60a88af6981f 0x30e666381511791 0x30e461fc6271385) (w 0x30e630c81171a46 0x310e31582c3059a 0x30fe30c862b187d 0x1b9c32684b707cd)) (q (w 0x17431386fd0bea 0x30e417189ad187e 0x28b46918c43057a 0x4b437186cb02c2) (w 0x46c52a8ce30e92 0x186408b862b02e2 0x1bf470d88cc857b 0xaf42fac1c30c4e)))) (q (q (q (w 0x1d24516812d06ee 0x5c408d8a5519c6 0x16ba15ec619022e 0xa5415e83770bea) (w 0x17d630c8a55025a 0x17d44df86b50b5d 0x1bf414a82bd0c32 0x38ec2d781dc8beb)) (q (w 0x18642fa874903c2 0xaf654a8295057a 0x101a2fac62b1355 0xae215ec2bd0c56) (w 0x40426382d90b06 0x160e72f829c8573 0x186636689fb1b4d 0x1b6235ac50518c1))) (q (q (w 0x100c1624c3984c2 0x34ba61fc18303ce 0x61c327864d0b7a 0x1dcc2908dd08b7b) (w 0xa9c4c185889887 0x235a4c1c7730e7e 0x1a9c32a4c4788ca 0x32366dc8654989f)) (q (w 0x3246440895710fd 0x214a65cc5651a6d 0x33a6440887f1b6a 0x2cda27bc3d709ed) (w 0x56c0cb4ceb896e 0x342653389c4832f 0x335a690cc3910d1 0x32bc2a94cd784c2))))) (q (q (q (q (w 0x2522697cd330aa7 0x35665a48d438c0a 0x2fe26b4cb3b10d9 0xd8a5fcc9730e22) (w 0x4046fd4363827a 0x217c22f8cea9af7 0x55442b886313de 0x215c43189ef10be)) (q (w 0x36061718b9293df 0x1f7c25b89ef10da 0x360e22f8b3a93df 0x10a6cfc9ef0a31) (w 0x360c4368db988be 0x27bc6cf885f02aa 0x2eac42949ef8fbe 0x123e191848e9b3f))) (q (q (w 0x36e26e8c4d1072d 0xdb44d54de5896e 0x54c3dd87951a66 0x12fc42e8de5029e) (w 0x55459b414f8fbe 0x53e3ef845f029e 0x1eea0a9c7db1af5 0x215c431814d13a2)) (q (w 0x215c43189d09bcb 0x21a26f7c14f10be 0x8dc114823f07e2 0x10cc36688570606) (w 0x53c42f8de50f76 0x27bc0028def0fbe 0x50c0348bbc87e3 0x1e540a98853028e)))) (q (q (q (w 0x2e6c05180bb07e2 0x2174002845f12e6 0x1f7c4f7814f10be 0x53e0a7885f132a) (w 0x1dc43ef82e31989 0x54e0a7886d0866 0x21721f8c59d16e1 0x37ec42982cd1462)) (q (w 0x13446e8825d1726 0x1f7c22f88571722 0x53c43684330ee2 0x217a0a7c9ef000a) (w 0x325a0a7c14f02a6 0x28a0a9c85710c6 0x14b42ca40a38aea 0x14642788d6893df))) (q (q (w 0x27a5b8c14f08be 0x2ecc57b4b918c4e 0x182c5e486e505a2 0x5343ef4bb38c12) (w 0x1eec0ad885f09e2 0x5544e8885e992f 0x325c662c85710c6 0x13c40ae885e9ba3)) (q (w 0x4ba6f2cdd10fbe 0x502097cc5700d2 0x4bc2a94def995e 0x218c42b86f50082) (w 0x37443ef8de50f2a 0x33143ef4041992e 0x56c505412f9a5e 0x4be09787bb0082)))))) (q (q (q (q (q (w 0x1042a9c15d1415 0xe2020c12f0f2a 0x21b4429805f037a 0x4be11482fc80bf) (w 0xe9c21980910d9a 0x146c42b886301de 0x5343dd886d05c6 0x217c0a887950082)) (q (w 0x217a077c7df02aa 0x6f63ef8155173a 0x20d407d8bbd00bd 0x19546ab81430ce2) (w 0x146c1cf83a501d2 0xb8c01d81bd09f2 0x55442f89e90a32 0x218c0a8879510ae))) (q (q (w 0x21b43ef814d0f76 0x2804078405f8082 0x1eec0348caf1356 0x1f7c0a88795029a) (w 0x222074c05f01de 0x1e5402f80e9074e 0x5340a8885f0f76 0x215c43187df02aa)) (q (w 0x3a665780f080bf 0x224074812b1bdd 0x1a44d540ef80be 0x3bc07480b3037b) (w 0xa2c10140e980be 0x3ac403810b0266 0x3a402f804101da 0x3bc0de808881df)))) (q (q (q (w 0x4ce69989aa81df 0x4d409b82850161 0x108c20d81330216 0x3ac40380ed0082) (w 0x297c19740b180be 0x279c11488690162 0xb5421986cd05fa 0x355c403883510a6)) (q (w 0x215c43180ef00ae 0x3ac02f804110da 0x315c4d5405781d2 0x32bc07980b30256) (w 0x6f4044805f00ae 0x15c65780f30166 0x187c511405780be 0x15c01d805f037a))) (q (q (w 0x17c30f81448113 0xee04480570076 0x15e01d85530f29 0x17c6e6843d1355) (w 0x15c695885f0b76 0x1e54431885700be 0x1474630403b8076 0x214c1668dc080af)) (q (w 0x21b442b898905fa 0x190a044c05f0082 0x8a417d8b0107e2 0x215440088610112) (w 0x1b343b8804110da 0x202c1aa83690866 0x215c4318519096e 0x217a020c51b00be))))) (q (q (q (q (w 0xec3dd804102b6 0x1065b8851a8077 0x28c42186cd1c89 0x50c4d580bb0866) (w 0xec5ae810d00ee 0x1b3401d8bd080bf 0x2ab443640898866 0x1402f88530112)) (q (w 0x34a442e405f9b1e 0x2dc437e405f80be 0x218c02f8ae50a2a 0x2d041d9405f90ae) (w 0x2e6c0a38d7500ba 0x25cc05d80bf1366 0xd5400283370bc6 0x2004430880b1afa))) (q (q (w 0x117c3dd885710c6 0x22a4432851910ba 0x34a402f885916e2 0x1dca02fc51b02a6) (w 0xbcc4fa408992aa 0x27344998c088163 0x2ce2df864b0c0a 0x3405fc1511c71)) (q (w 0x3a6276832f051a 0x2ce2df8c2d0165 0x3ae3f0815510f1 0x3b63f2814d0f81) (w 0x3132077c0890a95 0x40448e40f387a6 0x4ae46f87f51102 0x3102099c2d315b9)))) (q (q (q (w 0x1fca09ac17d03b6 0x209bce310266 0xb0c0ec82cd181e 0x1f740e1867f0d32) (w 0x1a94340822b1076 0x96405d88811936 0xa6414e8c8104aa 0x1aec47c8909032a)) (q (w 0x23c414c40018caa 0x14cc0ca85210e5e 0x8b417e41539b6a 0x98c1618aa3059a) (w 0x6f60e1825504b2 0x153c183833b02a5 0x1aec29081951ad6 0x1cfc4e686730caa))) (q (q (w 0x176428341538ee6 0x260c11482330b3a 0xa545518c9b0426 0x64c4c584910d4e) (w 0x2ec32a86bb0532 0x3f471042038db2 0x48c09484fe81fb 0x182c16d82811792)) (q (w 0xddc07e89cd0406 0x1b9a091cb610e1a 0x6f41658015022e 0x95447a889d0386) (w 0xb340938bc88253 0x3ec2f382c5093a 0x9540948e731ad6 0x23d409b812310fe))))))) (q (q (q (q (q (q (w 0x41bb8153113a 0x195436b81210922 0x1cfc5da8b610e1a 0x372414c40018ee6) (w 0x11945d641238536 0x4a61a78a54824f 0x30e209bc15b1acd 0x22d20dec24d1236)) (q (w 0x3ec0818c2b17b2 0x1c44226849f093a 0x25cc473881b1736 0x118c46b83eb08ae) (w 0x934286846708d6 0x40e27884b709ce 0x14340818575026d 0x388a081c4f109ce))) (q (q (w 0x115c25588b51262 0x2ec072815b11ae 0x358c0de803b0206 0x13c4273824d0a1a) (w 0x65c44b8e5681cb 0x139c28680e50906 0xbec3df40e589e2 0x4de6618d088207)) (q (w 0x18ac01d41bd82b6 0x14340de84568407 0x39627880e5037b 0xa06286815b1ca5) (w 0x12743da8ab30f85 0x31406085330c12 0x2f6c4a487110186 0x1c41f589730146)))) (q (q (q (w 0x117c712835503fe 0x5343f842858a36 0xdac142428b8f9a 0x9341fb82810a36) (w 0xbce07d8dfa850b 0x2b621a7ce830286 0xd3c0a687b705e6 0x934142803b1c1e)) (q (w 0x1b4428d86c707ee 0x136c276828b13a6 0x39425b80ed0502 0x2f2c0a88c8281cb) (w 0x3a64cc80e8850b 0x13a407282850302 0x61c07442f39b42 0x368427480e505e6))) (q (q (w 0xbcc0c280e885e7 0x3a66d084e901ca 0xbce47581550fe5 0x2da21a7c647169d) (w 0xcd21d3c3e50832 0x2cec26a433586be 0x219466c83a7066a 0x53c090885510c2)) (q (w 0x117c01d8b370732 0x27343398b7110be 0xf961f58b62866b 0x150442c8bed000a) (w 0x106431a43f18922 0x287435783f08847 0x28141cc842309aa 0x1e0459b89cd1266))))) (q (q (q (q (w 0x2154430845f0c72 0x48443188570076 0x35a45b8885f029e 0x21c43443f188be) (w 0x2172211c45f0076 0x12340e982f114e2 0x1e543138bf5000a 0xd541ec83570162)) (q (w 0x108c502886d07e2 0x215c22f89cd1b06 0x2c65b8885f029e 0x121432684030e3d) (w 0x2dc442f814f0b9e 0xd7c5d943d9896e 0x20044308bdb1292 0xf6442984bb10aa))) (q (q (w 0x217c59b8afb10da 0x217401d845f16e2 0x2c45a5833487b3 0x124443188570756) (w 0x34bc3ca40b187b2 0x140588859079e 0x217c431885708f6 0x17d2058c14f16e2)) (q (w 0x2c42448cc313d6 0x2c61ec8b71029e 0x2dc42478d2f029d 0x1d5443443358162) (w 0x217c19a879507b6 0x2c40a784f516e2 0x522058cd8310da 0x30dc14c414f8c3e)))) (q (q (q (w 0x27344da88d50386 0x391c4e2433584c2 0xfac29543d980ea 0x28c59d88e487e3) (w 0x2cec3eb44238182 0x11ae0608da688c7 0x3282241c4651675 0x24006800b034e)) (q (w 0x4c0ae89c48913 0x123e46a89c6891b 0x1e8a24fcd1b1169 0x285c15544d594da) (w 0x246c4ae87c489d3 0x33ac11b44ed8db2 0x2ec227ac03b10be 0x1c341bb829917d2))) (q (q (w 0x27345b089bf136a 0xc440c4883d05d2 0x5ac69387490626 0x87461045078316) (w 0x2f222a5c1171846 0xa2e10e8c930516 0xa2c16582551919 0xb341748ae31b12)) (q (w 0xab428381170a96 0x21046c4428b8316 0x2cac0b5853d022e 0x157414581e11c76) (w 0x18a420381a1034e 0x94c1768b3c8517 0x338c1a78b2a8a0f 0x17bc1f58cec869f)))))) (q (q (q (q (q (w 0x20f417e86cd14fe 0x380419482908aa7 0x240463045bb8716 0x147c2a9858f0b76) (w 0x2bc2838249069e 0x308c3ac82cd04aa 0x1ec0f08229022e 0x278c671434f80de)) (q (w 0x1ec1a7816f02e2 0x78471d896b0b5a 0x1c8a1a7c28b145e 0x141e03a8cc71862) (w 0x4408b8cdf0595 0x8a410c89cf0a0e 0x3d4688455380ea 0x25241628117027a))) (q (q (w 0x1814149828902fe 0xb343818cdb0092 0xddc09640f59792 0x28b4144cbb10e92) (w 0x26fa149c0fb022e 0x12dc3a4812d07e2 0xba41628c3f04da 0xa4e3a1829284db)) (q (w 0x4b40c48ba31961 0x1ec03a816d198e 0x17644d080568313 0xa9c295859d096e) (w 0xbbc3f5405787d6 0x2e8c07a804902a2 0x18a4002800f0f42 0x1eca007c06f00ea)))) (q (q (q (w 0x5440ab82ef144a 0x1265d180f50092 0x18a400287ab0e56 0x1de207ac06f00ea) (w 0x3d402b879d0092 0x70c1368189001e 0xa4c03785530442 0x18a4002807500f6)) (q (w 0x3c6648abe801f 0x1403a807b0526 0x9245be400f8c52 0x892024ca1f146a) (w 0xa2c1a7800f07a6 0x340202bc629000a 0xfdc14085610496 0x124066803302fe))) (q (q (w 0x51c08682bf0526 0x894113852f028a 0xa2c1a7800f00ae 0x5b2024c629000a) (w 0x1241dc8c9d159a 0xa2c1a7800f044e 0x3e01b8629000a 0x25ca024cacd0251)) (q (w 0x2b3452a40579cba 0x26fc3038e6281eb 0x4a614989ad157e 0x954094801118a5) (w 0x18a40028293058a 0x3c024822103c2 0x26e4663412980ea 0x9b65168d23135a))))) (q (q (q (q (w 0x86403a82c71846 0x4a600781290452 0xa2e1658a930b5d 0x18a4145811704d9) (w 0x1d400782210452 0x2f24042850684db 0xb34663818905ce 0x1cec6bf84568313)) (q (w 0x1a6c5e48011144a 0x78410c81891b4a 0x3c09482cd04da 0x39c62d412980de) (w 0x38ec10085911a8e 0x1cac1f48a208313 0xa4c2ed88411a06 0xa4a0c4c2cd0312))) (q (q (w 0x62465482c719c6 0x68403a855d0aae 0x1e6a0c4c21b043a 0x62400241a187a2) (w 0x3c0248129034a 0x319471d82928253 0x51408b82bf0b5a 0x5aa0c4c0050092)) (q (w 0x38ec4b5854b0b5a 0x160c4d5421b83c2 0x51c05d854b0316 0x120c4e241a7834e) (w 0x9b664980cd135a 0xcc42b0856317b5 0x9b468b828b8b72 0x9b610d852f000a)))) (q (q (q (w 0x9b40028ba50515 0x51c05d821b0a5e 0x3c0948189034e 0x4a601b8629001f) (w 0x19a20c4c4c71c7d 0x136c50141a79aa2 0x21f444d8a308437 0xb3426e87f1072e)) (q (w 0x21f2136c4b71726 0x37ec7038b170562 0x29f413688db07d6 0x27dc5c989cd059a) (w 0x61c0c281811442 0x1afc47f426d896e 0x14f41938bad0517 0x61c0c081851b56))) (q (q (w 0x9b4149c8a9174a 0x24cc6c9828a84db 0x1bf46d589f7139a 0xc9c13688cb0c4e) (w 0x61c0c281810a7a 0x27344998d9284db 0x9b613685188517 0x21f415e8001006d)) (q (w 0x18ac313810110c6 0xfac38688cb09fe 0xc9c146852b16c2 0x86c46d8a03096e) (w 0x2e7a080c8fb04da 0x36ac29087070662 0x6140c081870c4e 0x23fc4e686730656)))))))) (q (q (q (q (q (q (q (w 0x23ec08088b912ca 0xc02158c26d0436 0x1cc43d380e9047e 0x1aac1f5849d06de) (w 0x2d8436b870d0562 0x22e44b288ff0caa 0x6140c081870202 0x14fc32582cd09e2)) (q (w 0x236c50184b70a7a 0xda080c26d0436 0x23fc43e8b2b1b86 0xdbc0e1896506fe) (w 0x61c0808c270b2e 0xc9c14681810a72 0x14f429f864b059a 0x86c46d8a03096e))) (q (q (w 0xd02080c29304da 0xcac29c84fd134a 0x4c44d2421b8a7a 0x192c0c2818705ea) (w 0x9b6501853d0a7e 0x9b445c88031c05 0xbd4098810111d2 0x14fc3258185030e)) (q (w 0x2d1a136ca030a7a 0x1744c282290466 0x1a9c1368037028a 0x139c10d88fb0caa) (w 0x61c43e82f50262 0x14f429f864b030a 0x55473641319406 0x14fc32582ef0fe2)))) (q (q (q (w 0x4c408088e90a7a 0x86e2cf8c428263 0x60409889f70515 0x259447f8187030a) (w 0x1bf409386aa84db 0x6140c08dab04da 0x23a44b288ff030e 0xa2e313826d8202)) (q (w 0x4c4149cb3b1441 0x6040c281871646 0x22a413641018202 0x33fa080c28b0202) (w 0x1194043413189ba 0x6162ba84468303 0x146c28c875712c5 0x2a418980e11332))) (q (q (w 0x113c28d41878202 0x18920c3cac9030e 0x145420e826d8812 0xa2e0c380df0152) (w 0x2a4145841b04d9 0x4a06fc18701be 0xc0c1558229011e 0xed422287090dae)) (q (w 0xf8405d8331008e 0x295401b8177019e 0xc4c0ad8c8b08ce 0x11e05480db068a) (w 0x11c35e8e510025 0x36c1a28a55006e 0x13a422240478152 0xedc03883310026))))) (q (q (q (q (w 0xf8405d80470776 0x322c2338a55006e 0x2a406d834502b6 0x37c05480db138a) (w 0x2a456480e0808f 0x6120c3c459008e 0x5e40bb817b1646 0x2a41f083130176)) (q (w 0x34400280cd01be 0x2c5a023c047030e 0x40437740df84c2 0x18dc3038e34830f) (w 0xd8442f426d8c66 0xa2e23184230076 0xac619483870df5 0x274217ac101065d))) (q (q (w 0x4044e943018202 0xca6080847a864f 0x2842195c10112fd 0x404363432f8202) (w 0xd3e0808b768683 0x1382005c1010015 0x40437a437f8202 0xe5e08089d4870f)) (q (w 0x15421dac1011949 0x4046c343f18202 0x107608089bc8837 0x1d42211c1011a3d) (w 0x4043ab44458202 0x11660808d7c889f 0x317a231c10116f9 0x40439c447b8202)))) (q (q (q (w 0x39e08080e68907 0x2832270c10115d1 0x4046c444e98202 0x9ae080826a89fb) (w 0xdd2212c1010849 0x40454f43758202 0x14e608089fe8a0f 0x20fa154c1010551)) (q (w 0x4044f4453d8202 0x152e0808b4a8a7f 0x2e1a2a8c1011981 0x4042af45538202) (w 0xd8e08083628aaf 0x12222aec1011a61 0x30414e41018202 0xc2c18689388913))) (q (q (w 0x146c23288948abf 0x189c446844308be 0xc2c18389731736 0xc2c1868ab88b1f) (w 0x2b24365459191a6 0x16e603d8acd028e 0x2234185830700ad 0x16fe6f683b28b77)) (q (w 0xc1c184814700ba 0x16e444485bb0176 0x16ee2c885b98dfa 0x5441668dc10fc5) (w 0x92c3cc8af71b4a 0x2cac11185db0452 0xc142dd886f03c2 0x163c2dc86f3052a)))))) (q (q (q (q (q (w 0x654044854e8447 0xc1c1118839060b 0x88e2c7889d061a 0x227418683070609) (w 0x1dcc3398274860b 0xc341848307139a 0x88c450858f113a 0x136c2ff84b08447)) (q (w 0x22a4383889c84eb 0x153e044830d060e 0x12dc24e8b6f1121 0x1c442f782550c9a) (w 0x27344b9860514fa 0xc2c186830916d2 0x8cc2af88ad1cd2 0x157e41c8223114a))) (q (q (w 0x157c111854f1149 0x157e2c8886e8a9f 0x14a41d8454f8a9e 0x153c45483048b23) (w 0x19cc38343059072 0x22941868307139a 0x19b22a7c89d0446 0x1b2a2dcc3051ce2)) (q (w 0x173e0f085bb8ffe 0x228446681c30b75 0x153c18683090b9e 0x22422afc55f060a) (w 0x286407d81190946 0xc2c184866d0176 0x25cc3888b9b060a 0xc142a7855f0696)))) (q (q (q (w 0x1e6431385b8860b 0x2294182888907a2 0x25cc5cd854f0446 0x2152111c54f1152) (w 0x2152182c2230c4a 0x2482111c2230c56 0x2e6c33984430c5e 0x22344b98b69139a)) (q (w 0xc1c2c7889d0446 0x88e182830b061a 0x38ec590811d02d5 0xb9c6e2416b8346) (w 0x18d4305873485cf 0x37462243058c6e 0x37406b89ac860f 0xc2e2548b508613))) (q (q (w 0x118a186c40304ed 0x7840d98b531082 0x100e2968b3c8367 0x300a296c4a90c9d) (w 0x5743cd454f81ba 0x13b4434455f912e 0x57457b44ed92ba 0x88c27b458f8f5a)) (q (w 0x8ac13d866689ef 0x2e2c36c8bc91b2a 0x16e6111815b171a 0xaaa2ddc14d1019) (w 0x12fc65a45cf82ae 0x2f4444145e7966e 0x257445f46099232 0x19403186568c3f))))) (q (q (q (q (w 0xb0c44146478446 0x191c10b81c3055e 0x95404b827b0fba 0x2bbc14e829915ee) (w 0x257447e882910d2 0x27744e689b50c3e 0x9ee5e482cd0ee6 0x88c5c58d950ccd)) (q (w 0x19b62b48a368cd3 0xc0a132c26517cd 0xddc1d980810106 0x195436b87731362) (w 0x128c0258dae8103 0x11845598da9093a 0x20e11183eb08d2 0x58c0b48c291041))) (q (q (w 0x25041e784d48cff 0x99613282a889ab 0x3372154c2231751 0x2f2234cc00b0836) (w 0x22a4485469b91c6 0x3562355c8bf0bc6 0x101408c86ab0872 0x23441b687d308da)) (q (w 0x4640a180bb014e 0x1cdc2b840a78dfa 0x4462e8a388873 0x313c4c246ab8012) (w 0x46435582c48d8f 0x4c43fb46ab9cda 0x1f4c6ef814d11de 0x46455a86ab144a)))) (q (q (q (w 0x1aae29089108263 0x12c415883fd05e9 0x3482158c01106fe 0x2bd408c81430176) (w 0x29e05381311106 0x362098c6191019 0x37ec46846198c52 0x29c47086250c56)) (q (w 0x23bc3ed8a2301f6 0x23ba365c0090c32 0x29c25b89710a32 0x1172377ca230216) (w 0x11fc4d4835106ce 0x147c302860286a3 0x24643fe82d90c82 0xd9e6ab8301006e))) (q (q (w 0x2d0434881991465 0xd9c3d683cb143a 0xdc415488a91216 0x255425084ff06f2) (w 0x1dcc1f187710e22 0x35ec586843312e6 0x4445f835111a2 0x238447e88290126)) (q (w 0x28405580fb0192 0x247088883015a 0x288c08587f7014e 0x88c37786cb10d2) (w 0xdbc63e877e8157 0x2d940e18dd50ee2 0x3ec47080390866 0xdc44182d9014e))))))) (q (q (q (q (q (q (w 0x2ac56683011232 0x1fdc0048e110022 0x2ae3778a230216 0x42c0558b070d35) (w 0x2ae0048a231c22 0x21a43d6814b0261 0x4c61f08bf2815b 0xdc3138aef1901)) (q (w 0x52e43486550d76 0xd2c07d8beb1385 0x21a40a58a1900f6 0x52e37e862b0012) (w 0xaa614a8aef0911 0x1f4c1548acd006d 0x195435d88d10156 0x16ec3fb42a98296))) (q (q (w 0x353416cc4330d9a 0x2ac3e982a910d2 0x22a21a5c6290553 0x1f1415484ab015a) (w 0xd2c0a588d10fee 0x2b655480ab0fa6 0xc0c01b82291301 0x30ac3d6873b0b9e)) (q (w 0x52e3e9829d0316 0x52a154c8a915dd 0x1b3405280bb0156 0x21a432a86bb0866) (w 0x354a056c0ad01aa 0x1f4c6ce8b5f1152 0x23844b98b9b015a 0x330c46887c5014e)))) (q (q (q (w 0x21a2056c2950156 0x1f4a056c0ad1a9a 0x2b605680ab05b2 0x52e0568a951105) (w 0x2cdc48c848512e1 0x9c416ccddf15f6 0x2b444180a711c2 0x2ac0a58aed11de)) (q (w 0x28c4ac82d88697 0x2344576834b0f8a 0x4400488ef0296 0x220c05580a711c2) (w 0x654244414b815a 0x45c73682c485b3 0x2466f80ad1106 0x2b444181170022))) (q (q (w 0x1fdc05587d3029a 0x23845d280a28697 0x201c06b88d10176 0x2b4441814b0696) (w 0xaa401b40a7814e 0x2f2414e873b1006 0x1aec0538843059a 0x2ec06a88690caa)) (q (w 0x220c08b834b100e 0x1462053c0ab015a 0xb5448c40ab8a7a 0x52e1118aa2815b) (w 0x198a154c2230ed9 0x88c332434b8446 0xd9e11186e086a3 0x1b921b8c2231439))))) (q (q (q (q (w 0x88c34743798446 0xf8e11186568797 0x2c02242c2230cb5 0x88c06545cf8446) (w 0x180e1118c768197 0x133232bc2231055 0x88c63144cd8446 0x198e1118a2a8cb7)) (q (w 0xeba265c2230995 0x88c0f943af8446 0x416111810483e7 0x11c2003c223000d) (w 0x88c6c544718446 0x1a3e1118cd48ccb 0x2fc213cc22304f1 0x88c1f346cb8446))) (q (q (w 0x1b861118b8a87cf 0x6a0dac2230369 0x88c0ea401b8446 0x1b96111890c83ab) (w 0x1b72377c2231109 0x2bbc2c142238446 0x65a36ec869006e 0x240c1ba41978a12)) (q (w 0x1bd66868af086eb 0x3a2efc5df118d 0x5f40d6400f857a 0x1bee26889b6835b) (w 0x1c0e48a8bd11101 0x12b40b88dd31701 0x1c3620084b08e13 0x84a38fcabd006d)))) (q (q (q (w 0x34da030c23100c2 0x179417b472b8112 0xbde4a486d912e6 0x179414d47318182) (w 0x39428c429b8c6a 0xdee1bd86f08bcb 0x2f43e98b190e29 0xb3c32f83e30126)) (q (w 0x2f641488fd1106 0xad615a8051056d 0x1c22378c3e30cbd 0x295239cca870712) (w 0x10f407a4751963a 0x1db657085608eaf 0x178c373848f1151 0xe2247c12d08be))) (q (q (w 0x123c6d889ad05aa 0x2ccc14f448f938e 0x23544e680fb136a 0x1de613081c30316) (w 0x2af411285d30b29 0xc3c18e876d0ac2 0x5b40b887790622 0x174e4e389ab1152)) (q (w 0x26b430382d5191d 0x16542ce8563132e 0x2f5a3b6c1710622 0x352a3bcc71500f6) (w 0x8642b087790eda 0xc3c0b885d3043a 0x87614a816d138e 0x8740f4c38103d1)))))) (w 0x8760b6831102e2 0x8741c0c62910ad 0x10ec8a902da 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,38884584261755522812954895052156821533),(1,846853145309220564802562342919),(2,14362787926),(3,17530678889124769464139782),(5,98967590600839),(7,69822365984779753204113454),(9,80274013601808),(13,168799163856272483143475468774585410043938),(16,10847144921538958262311),(19,126455045496929),(27,1425454),(28,32989308600346),(29,12214255649),(31,1630361895557636173),(32,123707272880182),(33,139102985584672),(35,14161666199),(36,15503843503),(43,47834259308566),(47,123707273224246),(48,1360130521329647633),(53,8388870173),(54,127007485730951),(64,481935193209880593),(65,470969905499484533953110006233995854102534),(67,7584022560),(68,359),(69,8892091831589153112200),(77,282280555386464868729455443995),(79,14362820694),(81,517963990832963606),(83,16107331696),(85,15101190286),(86,1135039055009390651),(88,119309226369078),(89,16980517037),(90,113812943519879),(92,68010047157495888950247560),(94,326701980344701921864874975172573725278214),(95,878281101167304733),(99,2312442300355490579888528234397719),(101,156547503123621811077211596800599508926496),(105,14020088509202183315548),(108,1080990366688133217),(111,13651153627725911515191),(114,1139532211961094177),(115,6973711529761297465501),(116,9335047882586253582369),(117,1008908581581832225),(118,107212853936161),(119,57181517660198),(121,139104396075040),(122,13892968582),(123,4381532852081048213366829793575056),(124,972877035583225992),(126,12765664862996902682643),(127,1135020363647705166),(128,8892371074009718390919),(129,777520040665255825968759955489),(130,14942272559708702466054),(131,85771571437601),(145,93702598165046504173453352),(147,62129319977047),(148,8523359635189950996526),(149,579421831705618386133667209248),(150,113259496652878),(151,21476286524),(152,1666456670857748530),(153,517946396431851546),(154,8486344547104082747565),(155,1008924524568256608),(156,86321730314382),(159,8043618181885793083527),(165,264949393471234821048244518918),(167,6715321990444676595766),(169,34760565381073157317124143),(172,702645114417979425),(176,9798991907),(181,71032730817071915745009831),(182,106664104706182),(183,106664641577094),(184,15234908294),(186,14905419600110310195234),(187,106663970488454),(188,106664238923910),(189,106664775794822),(192,62128917241888),(194,48384350765078),(195,123709488119965),(196,104576695600647841765367834),(199,1049465171377447046),(203,83569394016289),(205,10847144907794660253702),(207,7018293144695921571928420030791706),(208,107212048310351),(211,563012083009683516),(212,819750800968704134),(213,467997858884264306003884032134),(214,1035927981464543366),(217,1058448728514576526),(218,309519165960696303667630112802),(222,1008924524568313889),(223,1035947225669755014),(224,13651113095330943262770),(227,1135026960717471834),(233,12618090910408166268998),(234,9774940824157369249809953751065154881345405730826),(235,777516413555760094553181634604),(236,10994736881380184383498),(238,71031550081329411241590898),(241,102266259734699),(242,128654538801323),(243,128655344107691),(244,1017924578943811755),(246,702630269064978460),(249,7707625169460437423101979533148232),(250,9335137998015013798062),(255,918820095622496392),(256,9298240006267967332527),(257,14428848161),(258,130307833176253),(269,4612203994514123972650),(270,1040433779980779654),(271,1139534415481356442),(273,6490650877843657917288518311641122),(279,1657386792527454249),(282,8670987641972286054586),(283,1139531657842524185),(288,2271877479334687806636249575604240),(289,842269349196734606),(291,113647513509919434833010742),(294,14362001441),(296,9335137998011523793011),(302,14020088509196813967387),(306,9335137998015014060238),(307,126456119214177),(308,2312442300355490579888528234397714),(309,72844680538322124993282214),(310,13873086573695344730216),(311,102816485367922),(313,102816350888050),(314,9335065931621728469106),(315,819754100241612915),(316,1837530777085706319),(317,8855473096556791848992),(320,123155772538913),(321,102816753819818),(322,6641602578040793202721),(324,7018293141066930287622905515401242),(325,623989487689330232623090040919),(326,1139534415615557660),(327,134702591033512),(328,1139540462862499955),(329,9297969755651815923800),(333,113650464543063183574097942),(336,842273747042099354),(339,486447589735653418),(340,1824012830639841356),(341,175925014822929),(344,581898015048859899945064489075),(346,1414163272303001611),(348,940939013525403961419945697309),(349,32438948806682),(350,14429937839),(352,842266599142613106),(364,11437445244293988343833),(367,32040297801453765893636102),(370,2515266397298923014271456770277404),(371,842272646657949843),(374,1139535512979595432),(377,1035951070067343393),(378,116561924391106),(379,517962341498150934),(384,139103321997465),(386,7626470771035750198224399838314530),(387,118207835938951),(388,138552894742652),(389,9335115471219240378523),(390,9335043393282626437235),(395,9335151511563211866289),(397,846820507706404471567714803734),(403,1139534415615557826),(404,977399330331181209),(405,9335106460169748701299),(406,9298172442926432616593),(407,1139532216458084546),(410,6457000000171308146714),(415,12027664488512367419398),(416,1013429227600052418),(417,14429642776),(418,12282159128),(420,1139543212648358115),(421,1823976541990764550),(422,563013181514186781),(423,1013429226861772953),(424,1841990940500246534),(425,563013181245980704),(432,76170370235846239772393504),(433,995414828553298071),(435,1824012830304206920),(438,14698094739),(440,1747451636638908488),(442,1139534415481372825),(444,1837523629186318408),(445,13355924648407215857675),(446,1139543212648145065),(447,995415927595483293),(448,15503745078),(449,12282175630),(450,9298240006265819512966),(451,1139532215182966941),(453,119860593524939),(454,128656686547147),(455,1139539363686490315),(456,122114716163302961300955206),(458,13208765035231608365154),(459,76473081472792229632860314),(461,199018786078797),(462,747786511497275891038583717902),(464,8892384612299277197510),(465,111611974221965),(467,517967839459205205),(470,47833453633558),(471,963221926042033299857642635279),(472,8670987648569691291822),(473,1504245711217672206),(474,1058465773025419434),(476,13893132430),(485,1769969634775760968),(489,1450016),(492,1008902533597487137),(494,1139543211977072834),(497,1751918947952836614),(498,6937391256114866212516770131591240),(499,2332742054721878788405404268511246),(500,563013182924087356),(504,121510599155912),(505,13873032533799022264416),(506,12470512453668838203410),(507,85772108693537),(508,9298172442926768554140),(509,120410819158130),(511,871585957584304634248542478368),(512,120410953375858),(513,1139543212648226986),(514,120410684416114),(515,12215246902),(516,963886882650996851),(517,981901281160478835),(518,626468389197028844303149056134),(522,927827292728819729),(523,13873626950668336824372),(525,842273747646120104),(526,76473450484245341977149597),(528,959382729375531144),(529,123708078530713),(530,76473229073769164979773555),(531,1013427026764472460),(533,792726998207307791),(534,32438411829274),(535,837755302798901281),(537,413),(539,856730678146176996341057290266),(540,15053047625036465766440),(541,468422194767519782),(542,13892788359),(543,986390583378493498),(545,1540279456911474758),(546,98967590625448),(547,1540279456911474710),(548,70730425516595134570651674),(549,1540279456911376406),(550,1540278906820018198),(551,1013431426891710658),(552,684626315781464088),(553,1008919575892967457),(554,1040455772025438313),(555,123155504037921),(556,8302030247998388715677),(557,11585073225236054728730),(561,810744151738220686),(565,11437499287489785290777),(568,15052993577442018426905),(570,1085491220087062704),(572,123709487775768),(573,8080516178031825715357),(577,626470506330017346576241410163),(578,1769933346462318598),(579,9335137998014879834326),(580,1396163716931960857),(582,1008886590544592929),(583,306288361622653022283047263170026679779350),(585,9298001285247925452954),(586,9003029042994028437618),(588,846853145309220565352855535686),(590,1558296054712647754),(591,8265105228602035347534),(592,1558296054712582170),(593,1558295504352788506),(594,981863890114265121),(595,626470506330017337229587062898),(597,13892763793),(598,120960977551507),(602,8080637785666051260531),(613,15052993577442286829597),(614,14942425704640249831496),(615,1139543211641249949),(618,41875225637054517871645300465569751072),(620,932341891634348167),(623,1139531116543705242),(624,76473450461724047117402288),(625,1139543211574403187),(626,1396179110094872614),(628,70729023460508926341406892),(629,76170591758937148277653564),(630,594278925418180388991111913504),(631,1053965467771551777),(633,1139527816330846322),(634,76472823051673833711255577),(635,34155844189823362929139746),(637,1053945129088696474),(638,98967590600871),(639,12765628834750780792858),(640,131953073455136),(641,50031738830877),(642,118209245290641),(643,76473450376141908490027165),(646,123155503128600),(649,1585320401323098144),(657,194620672491619),(658,194621209362531),(659,194621209395299),(660,129208120270962),(661,481935743771099215),(662,9335115471219240435867),(663,15705333875),(668,1085466478256726191),(669,9298244509318107463880),(670,123709890879630),(671,123709756555417),(677,8670956122272788218050),(678,91282754466637057448337422),(679,118211392782471),(680,139103322169538),(681,72846082657523057020125360),(682,32438814482449),(683,9335137998014946754675),(684,100617059360865),(685,4169428069906576171030),(686,8302030249098034733250),(687,123158389719073),(696,13282160193960348811304),(698,343),(699,1085497266058690729),(700,128108541313192),(701,131957033337000),(703,1032479775976032704315389599826),(704,131951059410991),(705,3691298838),(711,1080943082923106352),(712,71032915284523648158122098),(722,1139531114798792861),(724,8634062628074497925234),(725,563013732679770189),(726,127005338452103),(727,6899902032168378056819),(728,684626315781218328),(730,13873086573691184054388),(731,132506923163821),(732,2028481148238765635688335702958102),(733,175925820104729),(734,76473450412170705508991157),(735,43435675926542),(736,120960977641619),(737,1666400589322141746),(738,1135039062526771324),(740,1053921485226065969),(743,7708107968795878682004256100679714),(751,6937138747480824195424324179132471),(752,70126220951337874474057905),(753,463919145969901590),(754,1139534410984349729),(755,72543592885088743304986653),(758,66499000275189672045895722),(760,16443531378),(761,1103502317779632242),(762,118207298977846),(763,1080977172481187894),(764,9335002864184515059827),(765,76171219020333936545431694),(766,986399381619105906),(767,14161436786),(768,124808731189362),(769,255045873156951779398740230154),(772,11807051246234088898592),(777,13724936101522781667380),(778,563012079787966481),(779,139104664068210),(780,131953677353057),(781,1103511663695790195),(782,134704402956403),(783,1080977165501456416),(784,594280740356571456852512661551),(785,12214747222),(786,1499250),(790,126458199982195),(802,16443482301),(803,14351922699557398528015),(808,109412029908202684592807978),(810,432),(811,31738103172507353634668578),(812,132506990272657),(813,411077715827796721407849408258558233034758),(814,837748151007264784),(815,14315123789751604543522),(816,139104395952301),(817,247605841542286926641138581510),(818,37783101277528365172482082),(819,15089887040847405711394),(820,16617317566371967976878387134537662489),(821,927843787484307514),(822,13873563895874768879689),(823,1544797898066550806),(824,3547451),(825,3449191),(826,1008919578443644982),(828,1080987069697146934),(829,11585037196439035723823),(830,3416435),(831,1612415116274950179),(832,463901001343385614),(833,3186971),(834,1080977172749623354),(835,3318049),(836,3350817),(837,14499591230488700059682),(838,14794739135668052885538),(839,8782530964222715566986650928168974),(840,3187043),(841,1612416766616289350),(842,3186983),(844,76471457997162163891142791),(845,1080966175620202528),(847,68723436552224),(848,175924612169745),(849,15975555966604409176111),(850,463901001410535438),(851,3547439),(852,12618009843415447429145),(853,8855491060922825105507),(854,68726725247035),(855,3187015),(856,1135039612953886923),(858,8855446079908441612441),(861,3547447),(862,13893157009),(863,132506990723272),(864,68727195140188),(865,1058472370632253645),(866,563003285641232413),(867,481917598943272974),(868,1135020366264647741),(869,1010265462141132823407404638240),(871,12765845015779298992207),(872,981870490875019297),(873,1139544862318485724),(874,9335137998014410047640),(875,3547457),(876,3691397142),(877,1053965468308422689),(878,8855473083362115977238),(879,8486511163792654278743),(880,123314123386406114666217497),(881,9798991973),(882,52174227224088951577941800193437548550),(883,126453636186214),(885,8486511180284925698087),(886,1558330689396105290),(887,14315123814493904920648),(888,247603725516224686323537100806),(889,15436898419),(890,8633913992795529773191),(892,3187027),(893,4612208489314503622685),(894,1761394),(896,118210520572055),(897,11807051242935553966112),(898,8670983144970533838963),(899,1612350795918622790),(900,8670960626971927199878),(901,307042983687456028022492430370),(902,990912328974418034),(903,32989308665882),(904,3514715),(905,1139543212648308937),(906,131951194325104),(908,8707921672960638042284),(909,819734303528837174),(910,3514721),(911,1053944578527313966),(912,13892722759),(913,85771705958428),(916,203417369329699),(917,517972787999858726),(918,16174129201),(919,1612345298024587305),(920,517962341498150937),(922,277330306866150144393750085666),(924,129207382008015),(925,1080947483117223969),(926,1441220607819079721),(927,3481963),(928,896306371617738378730550288463),(929,347),(931,8389091376),(932,128652659441770),(934,1080992567254663265),(935,819738151819616310),(936,932341341341499534),(937,13892763783),(938,1139543211641512051),(939,13892968601),(940,1058448728716075162),(944,15705358563),(946,111830250518335616813850679),(947,1859767),(948,1008892086827352125),(951,222109000089699),(953,424),(954,111829881547431942942285874),(957,1080987069697179706),(961,950376),(962,13355827335),(963,104576695564622343550132250),(964,12282355847),(965,1139531664017686696),(968,15101173917),(969,175930249486368),(983,481935743771074586),(987,83572682702872),(988,968360241749172248),(994,8855256894083166822423),(1002,130872714015390714659561527),(1005,1843293),(1006,14315123789751940145186),(1020,873792346491412614),(1022,108202661326189092844003375),(1025,11745312913),(1027,12550643862),(1030,175925820129309),(1032,1135026963334570077),(1034,13872933445806295253082),(1036,1639378441600868396),(1038,1008886589872676889),(1039,132506587996365),(1041,32438814507037),(1043,9298240005718076661856),(1046,707150363849965592),(1047,963870386151424146),(1049,1035907085978312737),(1051,175925820301344),(1053,14905419600110645796898),(1054,120410617757883),(1056,102816485294234),(1058,1139531114798727325),(1059,7600716163087761530895),(1060,1040428282691068039),(1061,1058449279075868826),(1062,109412398870107956041179215),(1063,3800466176182080249878),(1064,1085463728604979342),(1069,9298212941231439978587),(1077,2176927492972508094490),(1082,1008923976758140986),(1108,1892466),(1109,126999700627539),(1118,7505070978810781986970028349177906),(1120,103371201042077302919839766),(1124,1666451723256750181),(1126,58830449360938),(1130,517946396431958042),(1132,7505070978808051422927532427984912),(1147,1085494517279613073),(1152,1139534415481421978),(1153,139103322202307),(1155,9335137998015282348220),(1161,1058470170803519535),(1163,14698438843),(1165,8264825939997686505495),(1167,123709756629147),(1169,196819561537571),(1170,3383655),(1171,1080990368231374945),(1172,1035951067181686880),(1173,4026925088),(1174,1080987066072694873),(1175,113813010899089),(1176,4243215057748501389391),(1177,3449209),(1178,3088705),(1179,1360149213027319846),(1181,981863889644036125),(1182,842257252689756246),(1183,3088737),(1184,76169927396920719559032864),(1185,981870487184031777),(1186,563013181917323351),(1187,1085496717980688557),(1188,950360),(1189,8855364980473217122336),(1190,468430992001515558),(1191,3383611),(1192,1139531116342124698),(1193,1139514066327568409),(1194,3481959),(1195,517972787932479526),(1196,873801144060657778),(1197,1085463729074946190),(1198,7583686688),(1199,1058466873409683663),(1200,15839617219),(1203,13892698247),(1204,118211392708743),(1206,11142297321521979711530),(1207,175929444130848),(1208,8855419025868775497821),(1209,428),(1210,8634062628076712738963),(1211,747786512751681557483191918630),(1212,13892698183),(1213,170434436194342),(1214,4612203964823819780118),(1218,11142315338119512449038),(1219,9335133493865563725938),(1220,175930249535536),(1222,579422437386274564424498511987),(1223,139104596893867),(1224,2629947),(1225,139104396075240),(1226,16980386011),(1227,1139543212648317130),(1228,15101141145),(1229,37783175050993862202327072),(1230,1135039612953886941),(1231,14429667481),(1233,139104396075177),(1234,13892968602),(1235,117657543163990),(1237,100065357119542),(1238,138548264091772),(1239,8265123242997524987979),(1240,3481935),(1241,3514703),(1242,3449143),(1245,8486430074260350001227),(1247,119856566419546),(1248,3416427),(1249,8486322025257252274310),(1250,123155101302880),(1251,102264380375098),(1252,837755852756664378),(1253,14698438810),(1254,420),(1255,139100771664029),(1259,1657386792527921199),(1260,481918149437308975),(1261,16174678104),(1262,3481903),(1263,121510196109427),(1264,8486322025257252348046),(1265,120409074057386),(1266,13893132463),(1267,175929444237359),(1269,14698127495),(1270,68723436568618),(1271,129758144422090),(1272,1085497266461556937),(1273,517972787932512298),(1276,86321931640974),(1277,3383607),(1278,8265105198912805240864),(1282,3449175),(1283,1139540460714754163),(1284,4280162589091381567513),(1287,8633913996085943459883),(1289,1008923976489705526),(1290,3416445),(1292,113811198787734),(1293,113811266027566),(1298,12550611091),(1299,3579082729847909646368),(1300,120409073827982),(1302,102814740168794),(1304,120409543901371),(1309,684627416702001181),(1310,3154378769),(1311,1896072624640409638),(1312,1135039062928679000),(1313,871585958027251676400140951584),(1314,1035945575462789254),(1315,968376734692081697),(1316,8486484121853924925523),(1317,76473450479738993033724019),(1318,138550948626493),(1319,68722698223645),(1320,1035930179346415677),(1321,1135039055211135064),(1322,113811198722182),(1323,1135035759427665981),(1324,1612350795918393382),(1325,896312544523829383),(1326,8634112177563386011744),(1328,8264979098121628237856),(1329,15101255833),(1330,1135030266030686301),(1331,14429593735),(1332,9335137998015349252265),(1333,127007485706375),(1335,8486322008206566809616),(1337,66194370657973198062354454),(1338,8265123215512351850589),(1339,62126433886240),(1340,70729318626425204192100466),(1341,11142315338119445266446),(1342,3449203),(1344,3039553),(1345,79172152467503),(1346,76171219020333935068840108),(1348,103367400792108542871592982),(1349,581898014790542441863391010931),(1350,846779546565034131),(1351,1695939),(1352,16175136817),(1354,14429937811),(1355,1085463728806281351),(1356,1228827),(1357,1080983767000760399),(1358,11142527033691016134703),(1360,123709421101208),(1362,206715770167384),(1363,118210050629785),(1365,23019192408),(1366,16980385949),(1367,132506990731465),(1368,1441220607819079727),(1369,2028466290842674116885172300431366),(1371,130305953980587),(1373,1139543211977056371),(1374,1053944579131490446),(1375,70730241085243671794827379),(1376,131949046661206),(1377,11878760480),(1378,6936818046562150465651),(1379,76171219020333934464827560),(1381,13893189807),(1382,13892968595),(1383,226515569279008),(1384,927825092095434830),(1385,1711436585595797564),(1386,14698602643),(1387,9298140877039728304144),(1388,12282183827),(1389,911200040096166724809433808943),(1390,517946946456313882),(1391,1163287),(1395,1058456975590146147),(1397,6936818044912748806259),(1399,8855473083357954695207),(1400,8633913992795529773222),(1401,13893189767),(1402,14698340499),(1403,393248),(1404,11745280135),(1405,563003285842886688),(1406,981886983818403991),(1407,1008919576698273825),(1409,905307647472943244),(1410,113811735658631),(1412,7651115062),(1413,1080987062314065952),(1414,50583642456090),(1415,120960977617083),(1416,14698127502),(1417,6937153602761000305435512970862614),(1418,113810661818503),(1419,1666400589322010674),(1420,11745304711),(1421,1008926723457204320),(1423,132506990485703),(1426,129207314800782),(1427,702640715096104976),(1428,1261591),(1430,1080944183911129167),(1431,14430101639),(1432,1597518),(1434,522470889263661088),(1435,53332488683552),(1436,13208332681418425950255),(1437,8389550168),(1438,1139543212648317098),(1439,25233760344),(1441,8486186851289478258712),(1442,837748702038319162),(1444,9003065067944904376434),(1446,68312389427989571186147442),(1448,139104060407989),(1449,842269349196808334),(1450,96218677321870),(1451,47832447205401),(1452,1139544861244612796),(1453,927843787484176442),(1454,12550643854),(1455,1540278906014588953),(1456,416),(1457,846849518089030855946956030024),(1459,13893157039),(1460,63779392733266),(1461,8634067138824709456076),(1462,175930249314333),(1463,120409141239986),(1465,13356005721448725102666),(1466,1035948325181448397),(1468,16174096433),(1469,1085468127255675049),(1471,113811735830679),(1473,5756041755716806778913),(1474,7505085835300621971024521898885170),(1476,27918237784),(1478,6509953049),(1479,68727262249052),(1480,15503671382),(1481,68727195009084),(1482,563012083009732650),(1483,26391433527334),(1484,1163291),(1485,3514711),(1486,1843413),(1488,9335151511563212128460),(1490,1843289),(1491,15089999657227509891106),(1493,3959685149),(1494,7584145496),(1495,1008891538548326433),(1496,12765664862997775466522),(1499,18777373906753686220839840057850413062),(1500,508963388647661600),(1501,132506989559840),(1502,842273196279382070),(1503,981886983818403975),(1504,846820508149126327687409426454),(1505,2908499),(1506,1008920126051999777),(1507,2332724719933924086383570313297926),(1508,491552),(1510,129207784521837),(1511,11585118260682304167978),(1512,175930249535520),(1513,1080990364205105240),(1514,13651153627726985224245),(1517,852056),(1518,6752323568832181616776),(1519,12282085511),(1520,1058470171877425322),(1521,221207),(1522,1585320401323089952),(1523,1139543212648267957),(1527,1035941725963935914),(1530,132506654679185),(1531,9298140911124588765262),(1532,2332724721747644911244232848785414),(1533,1135030261601239129),(1534,7158183480143924740210),(1535,492770742851743850281249112283767907377248),(1536,4612167953620597448730),(1537,113809789468807),(1538,986391135013691527),(1539,1441290985154633760),(1541,1441220604195110944),(1542,120960977617053),(1544,222108463186019),(1545,247605539200129040543652315146),(1546,72543149938081230081458264),(1547,108202698242195238399959087),(1548,1612416766616059942),(1549,139104396075113),(1550,206715166138455),(1551,8633923006042299809964),(1552,846779544618819726),(1554,130306826453197),(1557,13892796561),(1559,70730646931632093517963398),(1561,1035947225669820618),(1562,1085474174569488529),(1564,63225878470678),(1565,127007486197961),(1566,9335115471769533120691),(1569,517973337956999210),(1570,84672462856327),(1571,1008926169338945623),(1572,59485062437019639940397353020015870024),(1573,15089945614031377539106),(1574,139104396075184),(1576,1058448728514551943),(1577,106665245892762),(1578,842258351462817825),(1579,84672664182919),(1580,7342856270845887814182767992504394),(1581,76170997447705630625464474),(1582,106664641618054),(1584,131956429406352),(1586,873794544776364166),(1587,119861197070426),(1588,123624471534807938914074656),(1589,96217603448967),(1590,13893034119),(1591,1134990677303369817),(1592,8486159873122960269351),(1593,1058470171944542378),(1594,7505070975485792990906023131537458),(1596,8389091360),(1597,1058466322848080019),(1599,15089999657226100555808),(1600,1396179110363324454),(1602,6973639401789924311054),(1603,11806479189566281744401),(1604,139102919409821),(1608,70730646787462470421659686),(1610,9298244509316563935374),(1612,873797845257437327),(1614,15503843463),(1615,12282183833),(1617,986399381686542483),(1619,1008891537675518010),(1621,139104395583661),(1622,14698127510),(1625,927827292729384988),(1626,1080983771161567322),(1627,1008892088639234076),(1628,13208386732862775025702),(1629,1080977172750008378),(1630,8265123232005697019962),(1631,1139543212648366256),(1633,14429692051),(1635,96217066496016),(1636,128657558978707),(1637,873796744336490630),(1638,1053955572166901857),(1639,981863890114265167),(1640,981897978128900186),(1641,109411734719758510718410799),(1643,4243233054552609906714),(1644,8634112154473641828406),(1645,9335151511563211866284),(1648,7896026203352466604166),(1649,8670987648019868377263),(1650,1058470170803527855),(1651,33853797224860848480419874),(1652,7261682063565781206096727329161263),(1655,1135030815786868892),(1656,1441265691621466144),(1657,15100256345),(1658,96768768532615),(1659,1657386792527913008),(1660,1657386792527913007),(1661,1139544862318485692),(1662,106664910217367),(1666,118211392774289),(1667,15053101674829869383732),(1669,963872585039945786),(1671,819738701038542902),(1672,684627416702459991),(1673,132503836164269),(1674,123155503587415),(1675,123159664853081),(1676,986394982230376582),(1678,702641815212007457),(1681,102814740168732),(1682,70730646931632093517693062),(1684,15101288605),(1686,972878684850552855),(1689,10268844167),(1690,522470889263652896),(1691,13208386729564038815782),(1692,1135020365459718241),(1693,927827294809759772),(1694,111829881506892948957519927),(1695,990912328102002771),(1696,594245071879327059109264850984),(1697,2007128),(1698,1035907085978312783),(1700,277330306866150144393750110242),(1702,12282208403),(1703,12766160267753147719706),(1705,8855473096552094556231),(1706,1135033558256984169),(1707,11745280145),(1708,8634040112276994670680),(1709,13893181575),(1710,873798944769106062),(1711,129205704016046),(1712,1008885487811043375),(1713,1008908581313396769),(1714,1139531115805499549),(1718,12282126478),(1719,1080987069696852102),(1720,15906078861),(1721,103366643605651),(1722,12618036865563303231567),(1723,1008885487811026976),(1724,10884029392041627942946),(1727,132506252230832),(1728,68727195009053),(1729,14563647603),(1730,124806650757288),(1734,247606446115881703097323814922),(1735,963870386016690230),(1736,108203104115611853010952271),(1737,206715971575911),(1739,132502896590993),(1740,8670951612624504545455),(1741,846820506821127387566534443087),(1742,12618090910408098652182),(1743,837769589873180701),(1744,123155772473377),(1745,66195846802871445708161179),(1746,491568),(1747,1396179110363324438),(1748,409871001766641678),(1749,1035926881885814886),(1750,1630433370859986986),(1752,139103322177693),(1753,11437373171306787553299),(1755,11807051242930184871984),(1756,139102986641440),(1757,13873032533796472127546),(1758,12987070831177367224352),(1759,8265105198911530434592),(1760,106665245892765),(1763,108203030283588565171888175),(1765,113812004118673),(1766,10537345171),(1767,10133889074),(1770,8855491099955487432747),(1771,321),(1772,8634062628076712550547),(1773,32438747373585),(1774,1855615543466524697),(1776,8892366571509669748870),(1777,129207314800815),(1779,1058470171877425195),(1780,481918149437284378),(1781,792729753094307879),(1784,72543592475269423820365850),(1785,7261682063566961941832633420562511),(1786,1139543211708489904),(1787,71032878246906568029356166),(1788,9298212957725321977899),(1789,517964540790104090),(1790,4612167953621134778447),(1791,837753100084912186),(1792,121510666289355),(1796,8855274888140710928435),(1797,12766061192959392145434),(1798,65894057930196371574030368),(1799,12282110087),(1800,1080966725309087856),(1801,13892796551),(1802,3800425643785434095641),(1803,111230030877649032968880176),(1804,15772180650),(1807,128654740144299),(1810,123709421060248),(1811,9298172442926902378648),(1812,8043618171438351753274),(1813,1035945572240769113),(1815,104580384913433786791354394),(1816,8486484144393913065499),(1817,873801144329461894),(1818,1135030265761988697),(1819,1053955572166959210),(1820,107212048482320),(1821,129205704024239),(1822,1080987070233444441),(1823,12765664863547799822362),(1824,72544035336750875657232416),(1825,1441281085925613600),(1826,21476384800),(1828,3800385095994014294027),(1829,11806925115755695177760),(1830,113809789468817),(1831,12483747926),(1834,8634112156672665083962),(1835,139101241565341),(1836,7583563793),(1837,7158183480145871061126),(1839,311),(1840,563013732679901244),(1843,91277847448039477437923375),(1845,32342566095827116572925966),(1846,1548320),(1847,2312442301262406305528384630046738),(1852,1135033560404377661),(1853,13208377720164619771942),(1854,563012082002780192),(1856,114859759342610678390005820),(1860,170433832214566),(1864,12618036870511105531926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c0d4857b0ac1 0x3c45441a983c2 0x6a40c181e50412 0xc3c188862902fe) (w 0x8740b8816d063a 0x1586104800e8353 0x1d2c0c584550ba1 0x1c541198433172e)) (q (w 0xcac2ca89970b3a 0x18744c78561006e 0xc3c0b881c31152 0x5b410e83110642) (w 0x5b20d4c1a90c52 0x228a10ec21d122e 0x28542bf863d179a 0x1f6c5c4832b8622))) (q (q (w 0xfac303817108be 0x26fc28d8627134e 0xcac5b04455935a 0x181c22a89c5097a) (w 0x5c431389a707d6 0x87445489ad137e 0x310a0d4c1a902da 0x175c453401b8036)) (q (w 0x7ec5cb85630b96 0x79470f8c430e56 0x6540b681c30e92 0xdc0d486e71356) (w 0x7bc0cb866883f7 0x12f45c786430c1a 0x10cc3b886e302c2 0x2d741fc421d8f6e)))) (q (q (q (w 0xc4c41e831f0642 0x2b7c54443218622 0x271410e893d0657 0x211c41e89bf0642) (w 0x2e6c02e83b9025a 0x26b44b98681172e 0xdc0ca8313132e 0xc440b885950b3a)) (q (w 0xdc1198b96843b 0x87438a8037032a 0x1b9c0e189ab03f6 0x5b418881e90352) (w 0x1c43cd41fb82e2 0xee402e82130462 0x87601b877313ba 0x8cc1e586f707bd))) (q (q (w 0x36a403082130726 0x24c44ee846108d2 0x26fc4d38773066e 0x1b8c284883d0bea) (w 0xc8614a83110626 0xc841c9c2671389 0x7a40fd821d025a 0x1b9c01b81710622)) (q (w 0xc860e1816d0352 0xcdc1f58adf00ad 0x20f42fa89bf134e 0x874096832100ba) (w 0x70c0f481fb052a 0x5b4188831302e2 0x1a020fdc1a90dce 0x7ec31289ab0386))))) (q (q (q (q (w 0x87601b81a90dce 0x87402e808d108d 0xdc0f28e1f03f2 0xfb422641f98756) (w 0x20f41a589bf0186 0xc4c0b0806300ca 0x35c4046421d8622 0x8a402e884716ba)) (q (w 0x1ccc353896d042e 0x8743b7408d832a 0x1bf44d383370ffa 0x7e42ca808d0afa) (w 0x7a431289ab0756 0xdc0fd81710622 0x70c0b681a90dce 0x18944d58b9b0d02))) (q (q (w 0x6a4373803703f6 0x2cb2046c9730386 0x23459841e9932e 0x2cc40b6408d82da) (w 0x79c0d68abc83f3 0xf3c6ab879a835b 0x2340b68e910176 0x1b9c0fc89731736)) (q (w 0x7ee37e89a70352 0x2ec07d8e2f0bc5 0x269c0a38145043b 0x26fc71d82bd0e92) (w 0x5b404689730e22 0xc860d486e703f2 0x2ec07d848f023d 0x1bf44d38147028a)))) (q (q (q (w 0x7e41d581c31356 0x7ec44b86250642 0x269a190c16d00ba 0x2e6c02e862b0656) (w 0x2e6446a432b92e6 0x7844e3832b1356 0x1dcc39f86511146 0x1b9c0fc81c30642)) (q (w 0x2344df805d0352 0x10b4391432182da 0x70c4e580fb021e 0xc44189883d138e) (w 0xc860b683210657 0x16fa195c32b02d9 0xaf44d343b9866e 0x6a437383770772))) (q (q (w 0x38ec3a4832103f2 0xcac4df808d02da 0xc440b881e88797 0x200c1e7879a83d3) (w 0x26b416a803901f6 0x7ec32888a303d2 0xf2c4e387730e7e 0x6a437381f90386)) (q (w 0x5b4046832b137e 0xd0c0ab8bd083d3 0xee424d805683f7 0x2ec0fd89a7066e) (w 0x3ec40181430f36 0x10cc36682d50072 0x2ab445741fb8dce 0x271c281872303f6)))))) (q (q (q (q (q (w 0x26fc0f488970796 0x2340fc83210656 0x2360e1816d0352 0x6a63e98d5316bd) (w 0x2320f4ce0910d1 0x16dc01b41fb8022 0xf2e2a185ea8643 0xf7e22d899105fd)) (q (w 0x18ca1fccdff1669 0xe1c2de442d8e6a 0x312c1bc444d85e2 0x10e25b804288ab) (w 0xb3c16881af0481 0x123e17f8af70532 0x126e5338a951389 0x198a281c9cb0e01))) (q (q (w 0xadc01c81c5039a 0x11720e2c6550ce2 0x1f409e802f1b06 0x1bac14e413d8412) (w 0x1fec0f687f6856f 0x15860c5829e83db 0x5d22bdc6eb172d 0x1b1c43c457f899a)) (q (w 0x11fc05c459591da 0x102e210840a8173 0x4f43d8815d11e5 0xdc06e80090816) (w 0x1dc01180691632 0x37465681430dfa 0x23aa09ec0691b42 0x18ac01d86a50c4e)))) (q (q (q (w 0xdc02e87a30462 0x108631388328817 0x16de01d805d0d4a 0x1bf4210815309dd) (w 0x160405981e30806 0x129401b84530b6e 0x4f4205862b0076 0x2e46d08cad154e)) (q (w 0x1dc01180691632 0x194a05cc0dd0286 0x3c4147813b0752 0x2dc5ee82f1070e) (w 0xca423f8da1027a 0x2e40bf80f90902 0x8c03480dd001a 0x1ea40ae88ea8047))) (q (q (w 0x3740118146816f 0x145c4ef81428047 0x27ba05cc0dd08ba 0xd0423e83f1074a) (w 0x3e622b8519001a 0x11f4006844f0a31 0x1a422b802f0172 0x54c3d4413b8046)) (q (w 0xec3ce87a10f56 0x3e409d862b02ae 0x115c01b84790172 0x1a403a802f00ee) (w 0x3740a386270046 0x157428c40238dfa 0x34469480ed0a36 0x4cc37e402f8286))))) (q (q (q (q (w 0x18ac21f87230076 0x8c01780fb021e 0xd0c656402f95aa 0x2b5401189c502b6) (w 0x34744e240b9805e 0xbc56a80230172 0x2f8400087f4805f 0x250c21886270de6)) (q (w 0x235466b81c3006e 0x80c01b802f01f6 0x2bfc0688d5701d6 0x1bf41408da100e2) (w 0x2e65268adc8003 0xa040688001028d 0x1bf456e82028003 0x3ec00087ed05a6))) (q (q (w 0xa04068814301d6 0x3440cb8c668003 0x4ce0468be081f3 0x4ee01780f90955) (w 0x189c5f08c7112ed 0x5c401786550d4e 0x355c01b8023011a 0x4ec315803b1986)) (q (w 0x4dc000802f01f2 0x330c246402f8002 0x6000802f0046 0x1e5a017cbc50919) (w 0x365c01b40f982ae 0x5345c987fa8277 0x146425b8459149a 0x26b209ec0110aa2)))) (q (q (q (w 0x53459d8723155a 0x146c22f86fd027a 0x453184790046 0x4f605387148003) (w 0x18ca0a9c24b006d 0x2cec18441979d02 0x13c437e845f100e 0x298c28c851b148e)) (q (w 0x31540a141e38002 0xa046d080d10936 0x8e0f180010046 0x78c0118aa70379) (w 0x16e44df40018002 0x1b8c15e80370047 0x278a068ca9502c2 0x2ec06841bd8a06))) (q (q (w 0x18ac4d58aa70f72 0x4340de8dcb025a 0x201c06e8a95011a 0x6542c140d18936) (w 0xdc0a386e70176 0x26ac52a80710c4e 0x8c1a141bd94ce 0x1b8c0a38b110176)) (q (w 0x26b2011ccc302c2 0x1c543a48b3d17a2 0x1a043668233039e 0x5c400084330d4a) (w 0x8a0f1c6e7011a 0x4b44e381e300ba 0x26ac01b86271986 0x18ac5338cc3037a))))))) (q (q (q (q (q (q (w 0xa741148dea8047 0x19545c680bb0d76 0x141403787b9028e 0x4dc4d5808d0046) (w 0x3443158a671986 0x10ec51f89cc8047 0x4de064874881a3 0x42c3a441bd8286)) (q (w 0x5543fa8d33037a 0x6f628486db09de 0x14602880531199 0x1fac47286c511ad) (w 0x78e122803680a7 0xda0edc1db006d 0x147c349420396a6 0x217449888648497))) (q (q (w 0x10c59b428f90b2 0xc262d98bba8087 0xda194c2d506a5 0x151447541b38366) (w 0x281414d84468683 0x313214dc933136a 0x390c01b434382a6 0xea60c5829c870f)) (q (w 0xd5c1f286af0ddd 0x25cc59b8b9b03a6 0x126437c837083a7 0x28141cc84c9078e) (w 0x2c4a1abc9cd166e 0x27340608a050146 0x256c01b428f851e 0xf96672803686e3)))) (q (q (q (w 0x333a088c11105cd 0x91409a42e79262 0x19f40f48b84826b 0x9740c441e996c2) (w 0x916343815e8313 0x97630b82f119f5 0xbc642c886106ad 0x1c9a1abcd790245)) (q (w 0x1072201c52706a2 0x984247440b8b66 0x1086170842c883b 0x10b643c87871101) (w 0xf7a21dc8af0845 0x120c5f3444785aa 0x99453480b31b0a 0x230a227c5b312c2))) (q (q (w 0x221a22cc87317a2 0x21d46de445d9676 0x24d4318447990f2 0x175411485631816) (w 0x18c223ec6070bb2 0x1b5c4998c0b16f2 0x167431f877d0eee 0x11f630382d508fa)) (q (w 0x3074240c35f0609 0x123e40b88d7188e 0x1f7a24cc4651721 0x104413c449b9756) (w 0x11c623886ca894b 0x1f8452684d11725 0xcbc5f344c9910e 0x13be1a5869c89a3))))) (q (q (q (q (w 0x1d8c23982dd0841 0x2014219845d1792 0xd5a210c8870c0e 0x140e16882cf047a) (w 0x1ce2197c32f0e71 0x108457b455d896e 0x241420e442190f2 0xbfa20ec86d1062)) (q (w 0x11bc36545038a06 0x160e1e083c706f2 0xe5c2b985e10bb5 0x44c4a883fd05ea) (w 0x1cd45ed411389c6 0xc4f3819a872f 0x312c32f86ff0d2a 0x1b346d28239047a))) (q (q (w 0xe4b98b9b0866 0x66e0b189371051 0x167c1e1822f0369 0x220444188870466) (w 0x10cc3a5887b10e6 0x112622488d687fb 0x16de46b89af1761 0xb3456145b991da)) (q (w 0x107c226864d09d2 0x133c315898d064a 0x13da192c4e716d6 0x2bdc6dd846f0c16) (w 0x21ec4028883010e 0x140a043c4330ec6 0x21941308af712ba 0x1b3448588f51042)))) (q (q (q (w 0x107e4e689b50866 0x2bec237847303e5 0x7ce2198771097a 0x11360e585a70b11) (w 0x72e0e581f10b11 0x7c63f984230f9d 0x133e2b58ba517b5 0x36c2274c89f03e1)) (q (w 0xe6c38544f7884a 0x11bc1b387448a07 0x2cdc1cd835d1032 0xdf61be84a686bb) (w 0x105a0f8c1f111d5 0x1f3a1cdc6670ebe 0x1afa253c8eb0602 0xd962d9899306ca))) (q (q (w 0x92e132824b1325 0xda2c4c45f1759 0x15745f245a78cb2 0x16f664a85fa8abb) (w 0x16fe29b85350c7d 0x2eea197c9f1065d 0x16cc19745cb88ca 0x11946ba432f8712)) (q (w 0x254438683e1013e 0x1cc57345d189ce 0xedc1dd83310e0e 0x65e308819680e7) (w 0x221a21dc43b0fad 0x174e43887bd0602 0x24522ebc23d0605 0x27b448745d998f2)))))) (q (q (q (q (q (w 0x2e8461286488bc3 0x17ac2f7860507c2 0x20945ca88308bf7 0x17aa30ec16502d2) (w 0x6f42ca41c7838e 0x1cc43de463d930a 0x6f60de88ec8c7f 0xefe1df8a5b1385)) (q (w 0x1ca201c1690805 0xe242ae8717124a 0x96c16b89d880e7 0xb5e10d801a84b7) (w 0x96416b833d0295 0xa7c648856704c6 0x201443d819519d2 0x26d4440885310fe))) (q (q (w 0x2d7a16bc9cd0ce6 0x2b44552433d9556 0x21ca2aec8bf1176 0x192643f88771512) (w 0x12243de46598aea 0xda44ce4669832a 0x21fc5d6888286d3 0x19c24286768d0f)) (q (w 0xb7c69e4067802e 0x25403342df818a 0x2f945c844858096 0x50a33bc9730e3a) (w 0x1d4455e469398f6 0x7ca362c07b159a 0x37344df41f38c0e 0x34f40828c108d8f)))) (q (q (q (w 0x21dc23c88868d97 0x50c05d8a7288f3 0x1ad635a894a8db7 0x71e1308d3d038d) (w 0x12ec25c83d71891 0x22cc45f85210aca 0x273433988bb116e 0x22ec07f81c08973)) (q (w 0x12ee1b689c48383 0x1fda37bcbf717c9 0x1a1465a89190572 0x19c44b98711079a) (w 0xae621987710caa 0x44006808d1c31 0xe2456583b08df3 0x11ae23587c68dff))) (q (q (w 0x2992380cd171675 0x1c7428984b70e72 0x135424f470b92e6 0x366c3e1449f9282) (w 0x15145ed44d58d52 0x18ca2a2cb5f0912 0x9843038c810796 0x1aa65d28bac8c67)) (q (w 0x8d2386c46d0e61 0x269211ac3150622 0x1462395c0f5177e 0x440994731864e) (w 0x1a1a099c315001a 0x9842fd46879a16 0x21fc6e388728bf7 0x2c641c247339106))))) (q (q (q (q (w 0x100a3a2c36d006e 0x1c429e4751818a 0x1594068453d8a32 0x1db60ca888301a3) (w 0xcdc06180c50105 0x21dc43986491262 0x19264b987111736 0x21fc52480df121d)) (q (w 0x1dbe2b281a881bf 0x35fa0d0c1a11115 0x342c31f47778452 0x2cea3bcc09f0c7f) (w 0x16ac29187250552 0x221c43b8607128a 0x67401b45239106 0x7860f08036833b))) (q (q (w 0xda0d1c1a3006d 0x1d401b407980f2 0x1f6104807c80eb 0xda110c221006d) (w 0x92401b4225844a 0x79610481e48493 0xda113c227006d 0x1bc01b41a5834a)) (q (w 0x1ee03d803680df 0xda10cc219006d 0x24bc01b45ab93c2 0x1dfe5aa80368efb) (w 0xda3c0c9c3006d 0x319401b478796ce 0x1e6e4f280368f33 0xda3d3cb19006d)))) (q (q (q (w 0x338c01b47b39956 0x1efe66380368f73 0xda3e6ca19006d 0x33d401b47e39aba) (w 0x1ffe64c80368fe3 0xda405cd57006d 0x1bd401b4819985e 0x20966d180368deb)) (q (w 0xda38cc2090e31 0x8246af42438486 0x20ce1048a4a9057 0xda1d8c2090761) (w 0x824545483596f6 0x1036104840c9073 0x6aa0fac20903e9 0x82427d41ab8412))) (q (q (w 0x20fe1048a7889f7 0xda421c849006d 0x200c01b484791ee 0x21266cc80369007) (w 0xda231c463006d 0x1d6401b484b9096 0x39e07380368eb3 0x307a42ac9a5006d)) (q (w 0x101c01b48638412 0x21be1048974880f 0xda282c505006d 0x301401b487d952e) (w 0x9ae1358036910b 0xda444cc6b006d 0x14e401b488d96fe 0x140610485008a73)))))))) (q (q (q (q (q (q (q (w 0xda128c20904a1 0x30d401b489197de 0x4fe09f8036912b 0xda428c851006d) (w 0x80401b41dd83ba 0x226e62d80368403 0xda26cc4d9006d 0x38ec01b489d98a2)) (q (w 0x1f563ea80369143 0xda2acc559006d 0x4d401b4335866a 0x4060808036826b) (w 0xda2d6c5ad006d 0xaf401b48a594aa 0x3e0078036857b 0xda1ecc3d9006d))) (q (q (w 0x5ac01b48ad95e2 0x22e66fb803682d7 0xda36ec2090db9 0x6b401b40bd817a) (w 0x232e57c8036835b 0xda3c4c789006d 0x1d5c01b40498092 0x23466f180368eaf)) (q (w 0x1642227c44f006d 0x1ad401b42098412 0x1ad636280368b23 0xda192c325006d) (w 0xefc01b40f581ea 0xde3958036877f 0x9320fdc00d03f5 0xa40c7424d8002)))) (q (q (q (w 0x39243a84029811e 0x1e9c5c1418f8ffa 0x37344e3415982b2 0x5c45f046c58f4e) (w 0xec4098895e8e57 0xe2461d837e8263 0x441741318262 0x19e027806686ff)) (q (w 0xe123a8cd171829 0x1a1a417c36d1a66 0x33cc59d48d38602 0x238e1e88e3891b7) (w 0x21e237fc6f30dfd 0x1ec1124087810e 0x8a414c818b032a 0x195457b841f0d76))) (q (q (w 0x51a474c261052a 0x1b3418182290fe2 0x21e474808691e3 0x21e443f81271105) (w 0xdbc5d88e1691d3 0xbec2cb859b0b3a 0x3ec46a845b0386 0x1c4433880bb0286)) (q (w 0x25cc32a86d90e96 0x98412686f30866 0x21c12688e908b7 0x8a411240878dfe) (w 0x1aec6408af70316 0x1bfe03d859b8caa 0x166c47bc06f18c1 0x123247dc29504f6))))) (q (q (q (q (w 0xdb6465880b06da 0xdb40ca8cad05e5 0x2ec47d824d1236 0x195435d82990db2) (w 0x116c47d48ff84c2 0x21e043877b11fe 0xa54316800101e5 0x14143cb4087810e)) (q (w 0x141ed8dff12ba 0x21e44748bad049a 0x116e14a888310fe 0x1ce37e80730009) (w 0x37fc31b893f0a25 0x21e40118505197a 0x894013808e91d3 0x1dac36b83030452))) (q (q (w 0x1cc4748005183a 0x21e404383db0f2e 0x1ec43f8565052a 0x9c3ab8d62804f) (w 0x2ee437e8874804f 0x19744bc894c80e7 0x1cc000815d10ea 0x220c2b28027032a)) (q (w 0xeac043887910fe 0x1ce0ca80d0804f 0x34614a81810c45 0x34405388f11149) (w 0x21c3abc07b0866 0x8e4167839a8ed7 0x2bdc5e48763047a 0xe6e494823d8866)))) (q (q (q (w 0x1dac40d88e711de 0x1dae01380870c72 0x56c4758bad11dd 0x3d43d3850d1a2e) (w 0x2b7a3b5c76b0002 0x257428086dd00e2 0x2d8a474c76b052a 0x1d7437486130826)) (q (w 0xb44167868d0d16 0x15b42b789e71042 0x15b62998465024e 0x15b4053843d0e29) (w 0x2f6c4a48b9b0d9a 0x11941d589730866 0x1a2e0ad850d049a 0x1cc477468d8c72))) (q (q (w 0x934346807391d6 0x9c043876b11d2 0x34604380d0804f 0x231c3e48d170679) (w 0x206c473839a867b 0x21c06888790737 0x10cc47840d18c72 0x29c38a868d80ea)) (q (w 0x3182068c0d10dd3 0x1e9c5e980c91016 0x1dae1ec87988ebb 0x56c232875d0a19) (w 0x202c5d748e9849a 0x1e9c4e280c90286 0x22d44948337067a 0x93447488eb11de)))))) (q (q (q (q (q (w 0x34601380d10002 0x344013829504f5 0x15b61e6856c867b 0x22fc36e8db3031d) (w 0x19cc2b6890b15de 0x25245cd86cd0d76 0x10cc32a89cd17b6 0x119414a845b12e6)) (q (w 0xcf41268639031f 0x15f4043802701a2 0x34419e824d00e6 0x36cc20187fc804f) (w 0x19544e686bb0ce6 0x9c1b2878681a3 0xaa42b18390867b 0xcdc1e289931776))) (q (q (w 0x239c47588b50f46 0xd0c36689250b96 0x16cc2be833d180e 0x21c01386fd000a) (w 0x10f422b42a9852a 0x92a19ec5a701ea 0x19cc05d891b06da 0x1daa1a1c9cd0bc6)) (q (w 0x22543d381071b9a 0x12ea083c15b0a1a 0x19cc68a824b0f4e 0x22d419b89cd0686) (w 0xaa419e810711d6 0x1bf400286f90b66 0x92e14a8087004e 0x22d2154c0f3004d)))) (q (q (q (w 0x24aa19ec8eb0ffa 0x306c5ed4343859a 0xd941de436d88ca 0x34b414e436580e2) (w 0x1aec65f81b90376 0x361407786550ac6 0x115c6d0819504ba 0x2cc0438365016e)) (q (w 0x121c12581f50a3e 0x21e01382a90002 0x27341b686730679 0x92c0fa851f010e) (w 0x9e154824d004e 0x116c03d859b0ead 0x3be63c88f2810f 0x21e013845b010e))) (q (q (w 0x116c4ae80ad1791 0x1712043c027010e 0x21c22d8bc905aa 0xd045ed4087804e) (w 0x345c14e844b02b6 0x51c3d380bb0a1a 0x934000807b01ea 0x25cc5cd86550d76)) (q (w 0x315c07d81c4815b 0x29c36e8385018a 0x26244f38581045a 0x290459f868b05aa) (w 0xa540ad84650a1a 0x1d8c3668a8f049a 0x2b403980ad0866 0x21c013845b049a))))) (q (q (q (q (w 0x3924062834a80e7 0x22fc36e81751b66 0x8b4414890b15de 0x262430889e70456) (w 0x2cfc3ae818f05aa 0x11942868a411292 0x9342be829502b6 0x1b3422d8027010e)) (q (w 0x195435d84330ec6 0x1844111408780e6 0xf0c16a860f015b 0x22d447983f30792) (w 0x21c40d88e711de 0x116c21986cd0ec6 0x1e1a039c073004e 0x2ec3e687f9006a))) (q (q (w 0x286c112818b053a 0x2f2411486bb149a 0x1e6c0138af70caa 0x149c59c408780f6) (w 0x199c64083310e4e 0x1aec33982cf077a 0x2f24038822b045a 0x1ec457b8655139a)) (q (w 0x24144878a3d032a 0x11e20c7c8871062 0x1c5c5268b250046 0x1e5c32e84331792) (w 0x63c63c83ab147a 0x21e013857d010e 0x2f6c0c7c02310e9 0x31fc11d856b0f2e)))) (q (q (q (w 0x2f2438b8a4d0b06 0x221c4398af70866 0x6e6402887b10fe 0x1b3414a83cf0839) (w 0x6ee32a86bb0866 0x90211dc0231a71 0x141e78c1d0ad6 0x1d8c52682cf0476)) (q (w 0x2bdc2198bc903de 0x20c448288c3121e 0x21c0dc80730b8e 0x6e463c8295004e) (w 0x198a11dc027010e 0xa7414c8005018a 0x1ec472481950046 0xb5422c8905121e))) (q (q (w 0x8b436686bb149a 0x10cc32a8bc90456 0x6e411d8a3d15ee 0x21e0438027052a) (w 0x21c077c0ef10f1 0x1743404087804e 0x50607d82b30282 0x41c0fd813b0abd)) (q (w 0x21ac15781c4820f 0xa7405d80c50282 0x2f6c35d856b0532 0x241448781950caa) (w 0x36920dcc24d110e 0x25c13482e10456 0x15ac3088299053a 0x2f6c59d89490d76))))))) (q (q (q (q (q (q (w 0x21ec43f81950caa 0x5040e2423b900a 0xa7405d80c5038b 0x195435d81950532) (w 0x339a125cda5045a 0x1844115824b1042 0x2f6c4a48da50a66 0x8ec12ec2d508ca)) (q (w 0x11942e380270372 0x1cc0438107049a 0x104c5e183f48373 0x110c31a85270186) (w 0x2e6c3b187fd0896 0x1adc35c89fb12aa 0xace6e68da08553 0x225c3d38895138a))) (q (q (w 0x1fe401a86bc867b 0x1bc40188b5044a 0x345c2f1813b02a6 0xcf448d84570502) (w 0x23ac44b824d0002 0x23ac47982d50496 0x9340dc887911ce 0x9e0398027010e)) (q (w 0x2ec062822d0389 0x1aec14e8da50532 0x1ddc6d240358caa 0x301c354888280e7) (w 0x9c43f84330d9a 0x36c42788db8810f 0x146c2c48a508373 0x2f2440681b90fee)))) (q (q (q (w 0x10cc3668087004e 0x61c21186d4810f 0x301c04341c59b62 0x2722043c4330d9a) (w 0x1e5c40588030fe2 0x8f4037859a8683 0x20c44828d550f62 0x8fc526834117a2)) (q (w 0x182457b8bc90452 0xe4621986cd010e 0x154c03f8059084d 0x21c41a0805988ea) (w 0x164120407f8f22 0x2414457890f099e 0x1fc5e882cf1062 0xb3452681ef0f22))) (q (q (w 0xc8457b8bc90452 0x21c01383910b8e 0x1664ae84330d9a 0x35fa03fc8711afd) (w 0x8a403f8bd1115e 0x1b3402c860915ee 0x16604380270866 0x13e2043c07b0155)) (q (w 0x14645ce881f0a96 0x11b455542418a36 0x38c2e9432196be 0xc8619b83208683) (w 0x1c5201bcaad006d 0x29c0d483918f4e 0xdc4b98b9b0d52 0x5342534037932a))))) (q (q (q (q (w 0xf1455687f2878b 0x1be41268509006e 0x264a01bc059004e 0xdc1be87130af2) (w 0x414a86f90c5a 0x1f4a01bc02700b2 0xb64180851b0b12 0x4ca1bec6550d76)) (q (w 0x9341be8903046a 0x4ce013803700b2 0x13c4326845f1a85 0x279c3f982cd1b62) (w 0x4cc44f890b078a 0x16428484330d9a 0x1cc2099c037004e 0xdc09987131056))) (q (q (w 0x18cc3eb4037804e 0x1d8c35d8a7d1c56 0x19544e68a4116ae 0x1d1434382610866) (w 0xdc02c824d0002 0x2ec61c86868267 0x1ec07a8147087a 0x192211ac0590002)) (q (w 0x20c472437d900a 0x151c06180c51186 0x369c640863302d2 0x10cc3b1837d038e) (w 0x25cc38886550d76 0x37c0b4c9cd14fa 0x27345208a7d1192 0x9340008133046a)))) (q (q (q (w 0x2b206fc03700b2 0x14dc3eb82d50786 0x2eb46c9832108c2 0x10cc3b186cd0ede) (w 0x19fc4b98b9b0352 0xa056c9cd0ce6 0xb540608489032e 0x2b447a890f0f9e)) (q (w 0x15740d483c90cfe 0x1dc435d8b9b0ce6 0x25cc4e686cd0ec6 0x1a1c46884330caa) (w 0x93400084910e8a 0xe06f803700b2 0x37e03d896701e9 0x1e9c1c286a9014d))) (q (q (w 0x6a41e480ac8267 0x9c09986870aba 0xdc02c824d0002 0x25cc5cd84330ec6) (w 0x130c1b340ad81be 0x8e42e781750982 0x1cf44c481970792 0x243c46e88bb05aa)) (q (w 0x21fc41088f51216 0x1b343b18771015a 0xdc00180df0866 0x150c5ed40038df2) (w 0xdf40b48c81038e 0x273435d8a7d1192 0x293403940ad8caa 0x385443940738846)))))) (q (q (q (q (q (w 0x93400087bd1a16 0x1f0c568854481bf 0x25cc5cd86550d76 0x5a63bb89888267) (w 0x4cc19b8b5f0fae 0x1b345cd807301be 0x21c126843312e6 0x14640a9847480e7)) (q (w 0x13a40a887a88353 0x1ea20e3c0e3112a 0x71c3e781570352 0x16401b800300e6) (w 0x36ea001c6f9004e 0x243a039c8870c0e 0x369c0ca8435162e 0x29040398c8104c2))) (q (q (w 0x195435d84330ec6 0x8420e3c9cd14fa 0x16043b68da5055e 0x1aec0ca82990d4e) (w 0x279c45f42118caa 0x21ac0e682af01a2 0x84429e87330282 0xa6414e80bb018a)) (q (w 0x10cc3668027032a 0x273433986550d76 0xdc001857d038e 0x243a0e3c059049a) (w 0x71c43f890b1562 0xc01b84330d9a 0x14fc12080ac838f 0x320443887bd0846)))) (q (q (q (w 0x71c01b8001004e 0x195435d82d9032a 0x2b602c824d0006 0x10ec11489890cd1) (w 0xdc1208d7f0846 0xc16c8027038e 0x92a108c059049a 0x34a433487cb149a)) (q (w 0x195435d82d90a7e 0x2acc714849c846b 0x108c2308469086a 0x1ef411d887310ee) (w 0xc86062887b110e 0xabc06888b70495 0xc840a0886b039a 0x2b437c8211046a))) (q (q (w 0x59c04b80bb018a 0x1c4416c8299053a 0x19544b986cd0d76 0x9c2be81950866) (w 0xc01b8059049a 0x16644f87768007 0x2b60f881570f51 0x243c16a80591b49)) (q (w 0xdc001887f01a3 0x1a7a001c027038e 0x2ec40540278eee 0x8943cb818b053a) (w 0x1aec57b8229047e 0x14c42f540378caa 0x25c27741c78a6e 0x5c0b281eb03b2))))) (q (q (q (q (w 0x320414c829d009a 0x279c0ca86a512da 0x1bc3cb40178466 0xde57b8037047e) (w 0x200a026c0230f2d 0x5743d387971392 0x76643c8d6301d6 0x1ec42a80fb0669)) (q (w 0x115c06483d883e3 0x8464018143028a 0x320416881910ccd 0x1b343708bc9106e) (w 0x71c32a86bb0866 0x64613089cd14fa 0x8d643f87fd10e5 0x220a157c02318c1))) (q (q (w 0x58c1ab4037806e 0x320416882cf035e 0x195435d8bc915ee 0x9844e68a7d038e) (w 0xc863378d9c835f 0xcd62a081af006d 0x2ebc3b543578006 0x2ec59487a71016)) (q (w 0x9345ab86d90a1a 0xdf61ab81d904c2 0x34a43bc84f70a45 0x93400085410afa) (w 0xc1ab887b06fa 0xc0421f8522878b 0x1e9c0a887971006 0x21ec1e2842f0fc2)))) (q (q (q (w 0xd5c12685410afa 0x1caa1e2c37d0006 0x2ca4465810b0ff2 0x98402486d90176) (w 0x109428b40499a52 0xfdc3878a4d01d2 0x2ec594880b01f6 0x200a085c2610db2)) (q (w 0x12408543f381f6 0xf141be83570006 0x202c57e88028093 0x1be4024410b87ee) (w 0xd5e2e580048093 0x1a74091817303ad 0xd5a091c34b0d2e 0x5ce14a85b30c4e))) (q (q (w 0x75e4cf87a71391 0xf3c43b873910e5 0x75c1fc84b7097a 0xd5e43c80230f2e) (w 0x43c43988031689 0x12dc25e88770e72 0x21e41ab80051a6a 0x1bec3f04357852a)) (q (w 0x221c3038357149a 0x124001887902e6 0x1e9c6e689ac82e7 0x7404a812286af) (w 0x32046d382b502c6 0xf7c36689fb129e 0x6bc0b9412385fe 0x1fe20b9c0030a82))))))))) (q (q (q (q (q (q (q (q (w 0x54c09d88031086 0x41e083833d08ae 0xad66d088950501 0x1240018173020e) (w 0x181c5048876820f 0x221c3de8d29000a 0xa540e28423030e 0x1220b9c1070092)) (q (w 0xd4a19ec1070aae 0x2934443834d19e6 0x41c0b987e1067a 0x23940608320867b) (w 0x2f8c4be43218876 0x34a40028321088e 0x71614a81c5030e 0x15f42ab8a4d0245))) (q (q (w 0x71413080030a82 0x48e0248107067a 0x1f8444a81510f2d 0x48c0248173085e) (w 0x7164ca844e82e7 0x3040a188cb1059 0x1d9440a433d8176 0x19f43b183210c0e)) (q (w 0xcf46d386b313f6 0x1ec2190c4231a52 0x1faa19ec7fb02a2 0x4bc3ea434d9276) (w 0x135c17a412f8dae 0x42c5508519108e 0x1d6a1a9c00107ee 0xcf41a68765025e)))) (q (q (q (w 0x29341a9853f112a 0x21c0b981c50642 0x41c0918001049a 0x12637c80490006) (w 0x124083c95d1105 0x23bc2c0858e8247 0x4bc011869a825f 0x23ba097c04912ba)) (q (w 0x38f419489190086 0x48c024895d025e 0x4be26e8c0c8247 0x1a6c3668aad0c11) (w 0x48c024895d0866 0x4c46fd88768247 0x84c439850f090a 0x196c0f58297079a))) (q (q (w 0x15bc06280c305ca 0x1a9c53e829b04fe 0x27346d2894917b6 0x2cec0ae81550caa) (w 0x21d443c80eb0466 0xc402887b1106 0x48c12680010092 0xbec107868e8263)) (q (w 0x50c07d870f11aa 0x30c64081c702c6 0x1b6435d8a7d0176 0x9841268655139a) (w 0x48c024813102e7 0x293469485228263 0x15f43bc8da50602 0x93400080030a82))))) (q (q (q (q (w 0x8cc43d81310246 0x1240b980491106 0x3cc21041238246 0x3ce2e380030a82) (w 0x8c71a848104d9 0x8ac52688310f62 0x301c17f8bd10556 0x171c024854115ee)) (q (w 0x3cc21987630d9a 0x1fa079c1230006 0x2bda03fcaf70452 0x48c07981318eee) (w 0x71603b883881e7 0x21e443a836d08b9 0xa7a0f5c24d0002 0x7aa107c0c50326))) (q (q (w 0x3cc091804902e6 0x1f840c488868247 0xc043b8871110ee 0x10cc4b9853f0846) (w 0x3cc12680010ef2 0x5cc02441238246 0x12637c812301e6 0x38f411582cf072d)) (q (w 0x257457b8bc91052 0x38f41af8bda81e7 0xa079c95d01e6 0x1f32001c0491152) (w 0xf5c2bf40498232 0x48e73e860d089a 0x70c1de83951885 0xa543bd807b1122)))) (q (q (q (w 0x395443f89cd0ce6 0x7ae00188831102 0x3ec3e680330359 0x22440e183bd11aa) (w 0xce001829500f6 0x120d6c74d11d9 0x17ea14fc59117ca 0x392a190c9cd14fa)) (q (w 0xc8425b84e7053e 0xa540d6841f0a42 0xcc21987170d9a 0x1bc2190c00303d6) (w 0x66404c8239059e 0x369c57b8bc902c6 0x71c32a86bb1902 0x175c4e68a7d04c2))) (q (q (w 0x12e2194c4330d9a 0x35021a9c181079a 0x1cbc30583c70396 0xfc1a98af7117e) (w 0x19cc2198717053e 0x17bc2098b611382 0xa5420f85210bd6 0xa7e13089cd14fa)) (q (w 0x22d41a9c37b0651 0x14842f7829f11de 0x29f414a81ad083e 0x9845b089c1139a) (w 0x7ac00180330642 0x3ec08780b8835b 0x1c7c05d85608173 0xa7e001807b0f9a)))))) (q (q (q (q (q (w 0x17bc1b784b71a7d 0xf3409188c28643 0x2d844e085210bd6 0x273453e8261038e) (w 0x249c21986cd0bae 0x2462091c5d90c3a 0x10cc366812317a2 0x2e432a86bb053e)) (q (w 0x7ac00181ad04c2 0x316419086ac8247 0x48c41388f314ba 0x27044e68a7d0172) (w 0x7ac130800316c2 0xcc0f54123835a 0x6441ab87d68067 0x243c46188e50572))) (q (q (w 0x2b720c8c0030bb2 0xb5473e8ad707e6 0xcc30e819107b6 0x7ac00181ad0246) (w 0x22fc15782b88323 0x176414a819103d2 0xc0d681230066 0xcc2ec8bff03d6)) (q (w 0x27040f581ad0246 0x30e2019c00316c2 0x23dc091c1470176 0xc01981d90d6a) (w 0x36320c8c9950067 0x1545e481ad85ba 0x644443821b16e6 0x395444088830bae)))) (q (q (q (w 0x10cc366887b10fe 0x7ae0018b611382 0x1fd2157c6ab1215 0xa7a15cc7d10b76) (w 0x98432a86bb0172 0x1ea214fc19103d6 0x702190c90f0c2a 0x17bc5b089c106a6)) (q (w 0x9844e68a7d0a42 0x176463a83208383 0x98414f80b91006 0xc0c889cd14fa) (w 0x1b340c8860903d6 0xc35a41918866 0x17341a1865283d7 0x75402884ff096e))) (q (q (w 0x17ac20983ef0c0a 0x29f44b987110bde 0x16842d1859d139a 0x2d844e083770b0e) (w 0x13fc25284a283ab 0x964609866700a2 0xddc2c385a303aa 0x1c440f588730ca2)) (q (w 0x20145b089c112e6 0x220472a887f10f6 0x220c2eb819110ee 0x75600184330d9a) (w 0x6b43cb823f1255 0xdbc02a88730efa 0x221c10d8b730e82 0x220c43b85d703aa))))) (q (q (q (q (w 0x21ec43f8e551102 0x2d844e084330d9a 0x4aa0d6c1910006 0xcfa095c003155a) (w 0xca40cc835906f6 0x1abc65c8707175a 0x2d844e086730cbe 0x10cc36685d7038e)) (q (w 0x273453e85210bde 0x75616882cf04c2 0x59440b8651101d 0x1dd46f988bc8437) (w 0x86c5e481d50862 0x29f43398295083e 0xc5b089c1139a 0x6b40f5812b04c2))) (q (q (w 0x2f2095c0330322 0xa641bd8da70332 0xabc0e5872f05fe 0x242c4888af7117e) (w 0x1aec21986cd0256 0x27044e686730caa 0x6b4130800316c2 0x70420f40bd83d6)) (q (w 0x2f40f585d9052a 0x2f430481ad0006 0x18fa05ec4330d9a 0x93400088710602) (w 0x32420c8c1f10257 0x21cc19b8775052e 0x21fc44088770cb2 0xf4446c41998006)))) (q (q (q (w 0x22f4091806f1536 0x6440cc8261035b 0x29f414a899503d2 0x40198003139a) (w 0x1ca019c0bd049a 0x1ce01984330ec6 0x2e66d380b91651 0xcc03986550d76)) (q (w 0xcc0d681e88067 0x934039826103d6 0x29f414a80bd0002 0x220a019c003139a) (w 0xa5443f8ce90aca 0xcc00189cd0ce6 0x2f60ca8c8080e7 0x1aec14a8073083e))) (q (q (w 0x2da2039c0330caa 0x11040a585ef04fa 0x159c06280c3126e 0x220c16b81951672) (w 0x21fc72a8ce91102 0x1954353829510f6 0xc4e68a7d0ce6 0x5c48441918066)) (q (w 0x1a9c21986cd1222 0xcc00186550d76 0x6665f18c38802f 0x64400b81ad99ae) (w 0x5e0198073049a 0x9840e780bd0bc1 0x1ce2a081ae8067 0x76205ec335002d))))))) (q (q (q (q (q (q (w 0xacc22b41918256 0xd320d7c06f07b2 0x706126846b0d8e 0x154061858505bd) (w 0x1c4446a8c391762 0xfac3948d3d12e6 0x1564e68a7d049a 0x195435d81c10332)) (q (w 0x1bc0d789950333 0x15040c8812300ea 0x48a0e5c0bd002e 0x7a60ec81d5835e) (w 0x1dc422e8cf301a5 0x220405e81e90866 0x72c44388830006 0x150405c819883d7))) (q (q (w 0x1bc32a86bb002e 0x7ac05e812300ea 0x18142f640b98396 0x5960b2819a817b) (w 0x2d62083c1070171 0x244205ec4db017a 0x8cc54e419b92de 0x16020e5c6550d4e)) (q (w 0x1fdc57b80f30046 0x66c66b80fb0396 0x1b342a08bc905a6 0x10244a840f38866) (w 0x257455687f68337 0x5c0798bc905a6 0x3ce08380030172 0x73c4f6896f1231)))) (q (q (q (w 0x41c13080f30bb2 0xc05c84330d9a 0x162c1e6806681e7 0xb940a585a30426) (w 0x15bc30580c50186 0x30744f386350536 0x1d8c36689cd10ea 0x270432a86a70866)) (q (w 0xc440887b16c2 0x21ca033c8790466 0x21dc5d8806d06ee 0x220407d89c9021e) (w 0x5540ae806680db 0x18e4126800110f2 0x59407988830256 0x19e05c86550d4e))) (q (q (w 0xb44061818d0de1 0x12c61c8937059e 0x73c66b89d90097 0x71c35381bd0c7a) (w 0x98410789cd14fa 0x93400186550d76 0x1b2c02a41078466 0x9344e68a7d11be)) (q (w 0x2764025898480ab 0x265402a81cf19ae 0x71c3538233020e 0x98410789cd14fa) (w 0x93400186550d76 0x12c0d689108097 0x5c2a0816500ce 0xc05c86550d4e))))) (q (q (q (q (w 0xe640da401781e6 0x8cc2cf80d3045e 0x21ec4408883110e 0x5c21987710e96) (w 0xc32a86a702ca 0x1b346db404b8172 0x12c00b80030866 0x40c05c804b035a)) (q (w 0x1aec33880f30096 0xda00bc0b90caa 0x37a01bc88312ba 0x22a435a887f0682) (w 0x76400180170c72 0x184422a404b806e 0x364c1e48cf70786 0x1d8c3a5887b100a))) (q (q (w 0x178c02b840f0866 0xf443cb880b0176 0x21fc35a8873066e 0x220444188870b3e) (w 0xdc12680030096 0x1561d4871e8097 0x22a402540578176 0x2ec726404b802e)) (q (w 0x327419889c90896 0x116c34285110d7a 0x5743cb89731736 0xdc126887901d6) (w 0x443888d280cf 0x33e201bc03700ce 0x221c219859f0e96 0xc440887f006e)))) (q (q (q (w 0x5c45488830096 0x12e2b2823c806f 0x19e00b82950c45 0xdc03381810735) (w 0x1bf2033c0170c72 0x106432b40b9802e 0x30744a480d38732 0x2e40028e3d17ca)) (q (w 0x2bdc17f81ef059e 0x19c414890b11de 0x1c5c3668037052a 0x152033c4330ec6) (w 0x2ec00186550d76 0x19c02ac1af028e 0x11942b689488173 0xa54119857b183a))) (q (q (w 0x1d8c3668639002e 0x9344b98b9b0866 0x6f401b80b9039e 0x399a079c00300ce) (w 0x242c081c24b05f6 0x6f405c80f311fa 0x19543538067049a 0x5c4548003006e)) (q (w 0x2e6061864680cf 0x110a061c0a70721 0x356439a83e10666 0x8ac33d825504ae) (w 0x2f6c126800105f6 0x1b62079c6550ce2 0x2e6331865f0172 0x2f444828d550479)))))) (q (q (q (q (q (w 0x1b34304861d002e 0x41e01b80030866 0x4ae00b88a900ce 0x6bc0c0c057028d) (w 0x15409541b58006 0x8cc3a3890e8397 0x97448c4127824e 0x2b6a093c037024e)) (q (w 0x93409388ef1252 0x72c219874b0256 0x5c454800300ce 0x49e0c9829c80cf) (w 0x202c40180c9023d 0x1fbc3ec804a8257 0x20340dc869b14a2 0x22a421986cd1792))) (q (q (w 0x19c00b8639006e 0x2d7c34a80208097 0x1f5c002865f0912 0x24141ab86270bae) (w 0xb4452686091062 0x1aec5cd82d5059e 0x19544b98bc90d9a 0xa5408385410866)) (q (w 0x602010c0370096 0x229a083c07b0006 0x2574304418192ba 0x8402584330d9a) (w 0x2ab44ca810a8043 0x5443fa404b8602 0x2ab41fb41cb8f56 0x19a0f8c30103d7)))) (q (q (q (w 0x1e02025c0210096 0x229c44583d10f7e 0x12c006801103f6 0xc14a88a90d6a) (w 0x4dc405404b802e 0x10cc3668db70b92 0x202c0378056826f 0x15e00186550d76)) (q (w 0x8e411f824502e9 0x16fc4c4873d032e 0x1b34090835705aa 0x83e07187710ec6) (w 0x1e3c1e484d30445 0x16fc20c823f0f3a 0x69c73081971b4a 0x41c1078a4d067a))) (q (q (w 0x14243d3813700ae 0x1b3401b861d00ce 0x1aec21987710ec6 0xc02580210caa) (w 0x1ec40ab87d6820f 0xd5425b8664826f 0xb542df8e250a32 0x19c0838057026e)) (q (w 0x1dc401b861d0002 0xc02580210866 0x30e061873a8097 0x12e010804b00ae) (w 0x23a02bc3570679 0xb3402e8605062e 0x279c1b589851292 0x146c24582b908be))))) (q (q (q (q (w 0x1b340008301155a 0x8cc32a86a70866 0x22a473386e6811f 0x5c00680111146) (w 0x12c32a86a7006e 0x261c04741078006 0x65e55681ca811f 0x5c01b808f03e1)) (q (w 0x41c001802100ce 0x1fda047c04b0466 0x2ab4083c7d3029a 0x23c0d3c8a70602) (w 0xaea033c02100ce 0x198c1f186d9012a 0x1c9c29288cd009e 0x640c686670cbe))) (q (q (w 0x37e47338985126e 0x36dc16782d1120a 0x5c11989e71312 0x59421986cd006e) (w 0xc03386550d4e 0x314093404f8096 0x14940288663011f 0x8ac11687dd0d22)) (q (w 0x2f3c4f6824b1bd2 0x24446ea82d50e8e 0x5c02788fd1232 0x59433886bb006e) (w 0x93403386550d4e 0x5e02580030042 0x862ed80290d79 0x1a8433383d506f1)))) (q (q (q (w 0xa6428282590f2e 0x21d46ff846f08e6 0x7bc45689db0316 0x2f2436686bb0452) (w 0x2cc219865515ee 0x21ec4028003002e 0x4c2014c1d910f2 0xa443880170322)) (q (w 0x62c11488ac8053 0x2cc001829915ee 0xa413086550d76 0xa40ea8037802e) (w 0x66429081968097 0x1d403781c11a7a 0x273409186bb14fa 0x1462027c24d0caa))) (q (q (w 0x2654027406781d2 0xc014804b006e 0x22b437a8de08053 0x2cc0018af70452) (w 0xa5400b80291152 0x51c0f385aa806f 0xa5401b88a9035e 0xa400b80b30006)) (q (w 0x12e3bb88228053 0x146419380bf0519 0x42c095813f1332 0xa401b8aad132a) (w 0xb940ca84e48053 0xde402887b10fe 0x2ec1058a9911a9 0x18e401b8da71902)))))))) (q (q (q (q (q (q (w 0x8ac32a86bb1792 0x4840148af7045a 0x1e5c0c789da806f 0x44c26f819a809f) (w 0x189c002848f1396 0x2562a085c7052a 0x123c271838d1911 0x41404a8627000a)) (q (w 0x82c0ba88d501f6 0x32040e381630326 0x150402782cf04c2 0x28f42e38295006e) (w 0x195435d84330ec6 0x8ac11489cd14fa 0xb340148af7045a 0xc29780171792))) (q (q (w 0x52c1ae8c42806f 0x199c2b4801f0996 0x33a4648809704b2 0x21ec4408e550fc2) (w 0x320414e8299100a 0xc14a8a51032a 0x1aec5e480170b8e 0x27044e686730caa)) (q (w 0x2bdc116822b16c2 0x13c24c89da809f 0x1b3431c80371c96 0x2bdc11480170866) (w 0x63c02140378052 0x188a027c8790f2e 0xa5404ac04308ca 0x860388020817f)))) (q (q (q (w 0x28f405f87a30046 0x2bdc11480170052 0x119402140bf806e 0x29ec6d9864681d3) (w 0x23b437588b50fba 0x14074881b11ce 0xc14a80bf0dfa 0x195435d86a715ee)) (q (w 0x28f401b804f059e 0xdc4548bc90052 0x13c04a8e4a809f 0xa5421986cd006e) (w 0x8d43908796806f 0x21fc72a815d1672 0x9340b98879009f 0x8ac5cb40958006))) (q (q (w 0x25c06282690296 0x15ac14c829d04fa 0x21d460e81951292 0x201443d887910fe) (w 0x195435d84330ec6 0x2dc3d2824a812f 0x369411482310042 0x1b9a05fc24d0002)) (q (w 0x1af428389f9068e 0x2dc44f87cf00ba 0x15ec7338985171a 0x2fc16682fb09e6) (w 0x73c32a86a7052a 0x27343398095012e 0x6f4000824d002e 0x3160148003006e))))) (q (q (q (q (w 0x2cfc12580f31175 0x36942198763049a 0x23aa079c9d902ce 0x3cc23288e70496) (w 0x2e2079c1bd049a 0x22ec00c8063031a 0x26145cb882111ea 0xbec16882cf1cce)) (q (w 0x1954353824d01e6 0x294200cc1bd039e 0x31405cc2fb1cce 0x25404b8019017e) (w 0x27345cd86a70ce6 0x5c2e389730caa 0xdc0de824d0002 0x2ca200cc0290006))) (q (q (w 0x22a4001829b00da 0x3ac43a815d0f2e 0x2734126800110f2 0xdc00c89730e22) (w 0x2560b988a880db 0xa401b801900da 0xb642a880048033 0xa54438887f0ba6)) (q (w 0xde00c80290c72 0x4cc03280630cc5 0x843408299000a 0x73c0ca85510602) (w 0x29443f787e50f1e 0xdc40681b90fea 0x10cc3668bc9147a 0x8ac11486550d76)))) (q (q (q (w 0xc00c8af7045a 0x1b60148017052a 0x25e43884e10a31 0x23540828aad0fd5) (w 0x64c1058175017a 0x98464081c702c6 0x273453e86550d76 0x25c40682cf1152)) (q (w 0x8ac11682cd00da 0x2bdc5e486cd0452 0x5c00c80290866 0x195435d803680db) (w 0x228c18082b8806f 0x6544bd8140812f 0x2e44ec8de91c62 0xa401b8aad012e))) (q (q (w 0x10cc366806d132a 0x6432a86bb0d4e 0x3e43de40378006 0x1f840a685d2812f) (w 0xda05cc639155a 0x1b405c8029012a 0x8ac4b640198032 0xc8c1c640298392)) (q (w 0x37fc0eb84c8806f 0x6422e887910ea 0x6ec37f88c280db 0x1b45e482d511e6) (w 0x1b600c80170b8e 0xaac43a804d0991 0xcc00c845d10f2 0x10cc366870300da)))))) (q (q (q (q (w 0xc00c86550d76 0x21e402781d8809b 0x2734339804d049a 0x7a4026404f8006) (w 0x195435d804f0066 0xc02681bd0032 0x8a423a851c8067 0x6422e8af708be)) (q (w 0x1360198871002e 0x10ec0c38b570009 0x2f2416a8a4d115e 0x13e1308019052a) (w 0x18b2019c033009a 0xce0198001052a 0x8ea026c057026d 0x18ec4a44057974a))) (q (q (w 0x29343628dff14c2 0x221c21986cd05fe 0x5a036c8790032 0x1b6036807f80fe) (w 0xa7416e822d018d 0x1b3417f8af70532 0x2e632a86bb0866 0xeec1988c190d61)) (q (w 0xa405c40bd877a 0x21fc443806d032a 0xcc402887b1102 0xc00c86550d4e) (w 0x2f6c0698b368053 0xb3c1ab8c6f0b6a 0x243c17f82d1149a 0x1d8c366883111e6)))) (w 0x2f4401480190866 0x2fe01484330d9a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,15772106807),(2,14362787926),(3,17530678889124769464139782),(5,98967590600839),(7,8523238035251232923694),(9,80274013601808),(11,16107651127),(12,16980066359),(13,20605366676720917908702815054700265506),(16,8892366589103936241809),(17,123159732002961),(19,8892344060105179226144),(20,1035930172769361952),(23,8265073672617781674017),(25,126456320385079),(26,255045874448282419600975847462),(27,128656686538953),(28,32989308600346),(29,12214255649),(31,1630361895557636173),(32,123707272880182),(33,139094731194400),(35,14161666199),(36,986402127915147310),(37,8892344060100749819933),(38,1134986279256440865),(39,8301872565925867610144),(40,58830448975883),(41,76170591758937146599866416),(42,1008908574803738657),(43,69521536500412600904245295),(44,1085493969133813809),(47,123707273224246),(48,1360130521329647633),(51,9335065896984763064353),(53,8388870173),(54,837701420219482144),(55,9731956782),(57,8522913708450244837408),(58,9597673518),(60,113809051148334),(61,13892706350),(62,927820697673187375),(63,1013412174632509472),(64,481935193209880593),(65,470969905499484533953110006233995854102534),(67,15101190190),(68,359),(69,8892091831589153112200),(70,11476811910),(71,1396163716932034567),(74,1040363953206976545),(75,837753103238774817),(77,282280555386464868729455443995),(79,14362820694),(81,517963990832963606),(83,16107331696),(85,15101190286),(86,69520392613116204728721436),(88,119309226369078),(89,16980517037),(90,113812943519879),(91,1035951069262037025),(92,20771499876439666115364323888728391712),(94,886441239347352598115571785766),(95,8486511182481197482016),(97,1080943082922688545),(101,156547503123621811077211596800599508926496),(104,9298244507118747828283),(108,1080990366688133217),(111,62266542583552594552479777),(114,1139532211961094177),(115,6973711529760827613230),(116,139094731186208),(117,1008908581581832225),(118,107212853936161),(119,1135030263882711072),(122,13892632622),(123,4381532852081048213366829793575056),(124,837748699420696601),(126,12765664862996902682643),(127,1135020363647705166),(128,8892371074009248358446),(129,6125552650604741135147948325593121),(131,1080949682677350433),(136,102816485187731),(148,8523359635189950996526),(150,113259496652878),(151,123709756686493),(152,132506252230688),(154,8892366574258851520558),(155,1134990678645768225),(156,86321730314382),(157,132502560841774),(158,16107225200),(165,264949393471234821048244518918),(167,6715321990444676595766),(169,132503030603822),(172,5756041755714323333153),(176,9798991907),(178,166042362306595),(180,11807001698392387592251),(181,71032730817071915744944174),(182,106664104706182),(183,106664641577094),(184,15234908294),(185,517946396431999009),(187,106663970488454),(188,106664238923910),(189,106664775794822),(192,131954481946656),(194,48384350765078),(195,123709488119965),(196,940939006552489656765099810845),(206,100616656707630),(207,7018293144695921571928420030791706),(208,113262785069169),(209,100616522227758),(210,127005875298350),(211,1139542662220480545),(212,1085491218274721838),(213,467997858884264295008499187759),(214,517972784979566639),(215,123154899255329),(217,1058448727105191982),(218,11437990234274725740577),(222,128657893703713),(223,1035947225669755014),(226,71032472508611135305310255),(229,1053928084376207393),(233,2332729674414680884921992781348896),(236,1008908575005065249),(237,102815948431406),(238,71031550081317865027158062),(240,129205167022126),(241,132503030833198),(242,128654404575279),(243,128655344107691),(245,1139534410984587297),(246,1135039057962623004),(248,1139534413803159585),(249,309519770571207098367086387232),(250,9335137998015013797935),(252,94018043166798),(253,1597611),(255,918820095622496392),(256,9298240006267967332398),(257,842268248410013742),(258,130307833176253),(260,71032915284523648157630511),(264,123155637452833),(268,97318255845422),(270,7018270842732603296528385440407631),(271,1139534415481356442),(272,96768433111086),(274,96768164479022),(275,93469629595694),(283,1139531657842524185),(288,623994626251469106223670378652),(289,842268247806033966),(291,113647513509919434833010742),(292,132503030800430),(293,31133529595737600048947247),(294,704545),(296,9335137998009510289455),(301,4612203991212367454255),(306,9335137998015014060238),(307,126456119214177),(309,72844680538322124657705006),(310,13873086573695344730216),(311,102816485367922),(313,102816350888050),(314,9335065931621728469106),(315,819754100241612915),(316,1837530777085706319),(317,8855473096556791848992),(320,123155772538913),(321,102816753819818),(322,6641602578040793202721),(324,7018293141066930287622905515401242),(325,623989487689330232623090040919),(327,569518312129322200471960215577),(328,1139540462862499955),(329,9297969755651815923800),(333,15532676472404940611606),(336,842273747042099354),(339,486447589735653418),(340,423330208098777844438874704313498806444079),(341,175925014822929),(344,581898015048859899945064489075),(346,8892339556507632123937),(347,767592345856524664549312684054),(350,14429937710),(352,842266599142613106),(364,11437445244293988343833),(371,539785382701146987553343856719),(374,1139535512979595432),(376,280422912815340880835117043783107663544352),(377,1035951070067343393),(378,116561924391106),(379,517962341498150934),(384,139103321997465),(386,7626470771035750198224399838314530),(387,118207835938951),(388,1139543212647186464),(389,9335115471219240378523),(390,9335043393282626437235),(395,9335151511563211866289),(397,846820507706404471567714803734),(400,76170812786576019994140704),(402,23112682198632012567248851873155260485559847862304),(403,1139534415615557826),(405,120408000053382),(406,9298172442926432616593),(407,9335137998014544208066),(414,1134992877669023777),(417,12683968544),(418,12282159128),(420,1139543212648358115),(421,1823976541990764550),(422,981870490338148385),(423,1013429226861772953),(424,1841990940500246534),(432,76170370235846239772393504),(433,995414828553298071),(434,9335137998015282405521),(435,1824012830304206920),(436,9298244509317503590601),(438,1139543212647260247),(440,1085462629361762350),(442,1139534415481372825),(447,819739804778512417),(448,15503745078),(449,12282175630),(450,9298240006265819512966),(451,1441281085924556832),(453,119860593524939),(454,128656686547147),(455,1139539363686490315),(457,1035951071879643270),(462,747786511497275891038583717902),(464,8892384612299277197510),(465,111611974221965),(467,517967839459205205),(470,47833453633558),(471,963221926042033299857642635279),(472,8670987648569691291695),(473,1504245711217672206),(474,1058465773025419434),(476,463918595677175822),(479,69520872489714884996612142),(485,111829918476949987696984103),(489,1450016),(492,1008886590476763169),(494,1139543211977072834),(498,1058470170803527726),(499,2332742054721878788405404268511246),(500,563013182924087356),(504,121510599155912),(507,85772108693537),(509,120410819158130),(510,623994323983012606577423540258),(511,871585957584304634248542478368),(512,120410953375858),(514,120410684416114),(515,12214255662),(517,76473450479741742349779101),(518,626468389197028833307495809071),(522,927827292728819729),(523,13873626950668336824372),(525,842273747646120104),(529,123708078530713),(530,76473229073769164979773555),(533,792726998207307791),(534,7018293146508572174869041974296602),(537,413),(539,856730678146176996341057290266),(540,15053047625036465766440),(542,13892788359),(545,1540279456911474758),(546,98967590625448),(548,70730425570698803507068954),(550,13356005718149585920045),(552,684626315781464088),(553,1008919575892967457),(555,123155504037921),(558,1135009368396988474),(561,810742502202130478),(568,8276094665860160089348510792810521),(572,871585958248666682567862730784),(573,8080516178031825715357),(574,8891893656709249851424),(577,626470506330017346576241410163),(580,1396163716931960857),(582,1008886590544592929),(583,62478259601418881878923705619048701996),(585,9298001285247925452954),(586,9003029042994028437618),(588,127006076051545),(589,819740898048262176),(591,41875225656876670220566574954529349664),(592,1558296054712582170),(593,1558295504352788506),(597,13892763793),(598,120960977551507),(602,8080637785666051260531),(614,14942425704640249831496),(616,76473450479735145682714805),(618,56829162284100301369451494536578220087),(620,932341891030114350),(625,1139543211574403187),(626,1396179110094872614),(629,76170591758937148277653564),(630,594278925418180388991111913504),(634,76472823051673833711255577),(637,1053945129088532527),(638,98967590600871),(639,12765628834750780792858),(640,131951059394592),(641,60150082105389812032584132286841421858),(646,123155503128600),(649,1585320401323098144),(658,194621209362531),(660,129208120270962),(661,481935743771099215),(662,9335115471219240435867),(668,1085466478256726062),(669,9298244509318107463880),(671,123709756555417),(678,91282754466637057448337422),(679,118211392782471),(680,139103322169538),(682,32438814482449),(684,100616521916462),(685,4169428069906576171030),(686,113647882516871697201291342),(696,13282160193960348811304),(698,343),(699,1085497266058690729),(700,128108541313192),(704,131951059410991),(705,123323420671525002857275424),(714,70730425426523139070091278),(722,1139531114798792861),(724,8634062628074497925234),(726,127005002620974),(727,6899902032168378056819),(728,684626315781218328),(731,7018268385895135562577349572223002),(732,7018293146509753131294524483231770),(733,175925820104729),(734,9298244509318107488398),(735,208915598712892),(736,120960977641619),(737,1666400589322141746),(740,1053921485226065969),(744,56829628811708835489834907310490394703),(751,6937138747480824195424324179132471),(753,463919145969901590),(754,1139534410984349729),(755,72543592885088743304986653),(760,16443531378),(761,1103502317779632242),(762,118207298977846),(763,1080977172481187894),(764,9335002864184515059827),(766,986399381619105906),(767,14161436786),(768,124808731189362),(769,255045873156951779398740230154),(777,13724936101522781667380),(779,139104664068210),(780,131953677353057),(781,1103511663695790195),(783,1080977165501456416),(784,594280740356571456852512661551),(786,1499250),(790,126458199982195),(802,16443482301),(803,14351922699557398528015),(808,109412029908202684592807978),(810,432),(811,31738103172507353634668578),(814,837748151007264784),(816,139104395952301),(819,15089887040847405711394),(821,927843787484307514),(822,13873563895874768879689),(824,3547451),(825,3449191),(826,1008919578443644982),(827,1040433775014281248),(828,1080987069697146934),(831,1612415116274950179),(832,463901001343385614),(833,3186971),(836,3350817),(838,9060073504),(840,3187043),(841,1058466322848104595),(844,76471457997162163891142791),(847,68723436552224),(849,15975555966604409176111),(850,463901001410535438),(851,3547439),(861,3547447),(862,13893157009),(863,132506990723272),(864,68727195140188),(865,1058472370632253645),(868,1135020366264647741),(871,12765845015779298992207),(872,981870490875019297),(873,1139544862318485724),(874,9335137998014410047640),(875,3547457),(876,3691397142),(877,8080367511959618904096),(878,8855473083357954695190),(879,8486511163792654278743),(881,9798991973),(882,52174227224088951577941800193437548550),(883,126453636186214),(884,131948911902752),(885,8486511180284925698087),(886,1558330689396105290),(887,14315123814493904920648),(889,15436898419),(891,871585958027251646159745826848),(892,1925315),(894,1761394),(896,1008923974476734579),(897,11807051242935553966112),(898,8670983144970533838963),(900,8670960626971927199878),(901,623992812456807693926334660640),(902,63227757518873),(904,3514715),(906,131951194325104),(908,8707921672960638025775),(909,819734303528837174),(910,3514721),(913,85771705958428),(918,16174129201),(919,1612345298024587305),(927,3481963),(929,347),(930,76171182131343340566945838),(931,8389091376),(932,128652659441770),(935,819738151819616310),(936,594278926599015242028397895772),(937,13892763783),(938,1139543211641512051),(940,1058448728715903022),(944,15705358563),(947,1859767),(948,1008892086827352125),(949,8265015123622930792481),(953,424),(954,111829881547431942942285874),(955,132506252230705),(956,7896044216648980709431),(959,93469830922286),(961,950376),(962,13355827335),(963,13893156910),(964,12282028078),(965,1139531664017686696),(968,15101173917),(969,175930249486368),(972,873778601589260334),(973,13893132334),(979,10268762158),(983,481935743771074586),(985,139104395567150),(987,83572682702872),(988,8670987648019868377134),(991,80273945772048),(994,8855256894083166822423),(998,113809789468718),(1005,1843293),(1006,14315123789751940145186),(1009,873798943158419502),(1016,96767157788718),(1020,873792346491412614),(1023,873797843311255598),(1025,10335952942),(1027,12550643862),(1029,10067517486),(1030,175925820129309),(1032,1135026963334570077),(1036,70730646931632093517627438),(1038,1008886589872676889),(1042,66195846802871445372493870),(1047,76171182131343340566945937),(1049,76473450479738993033240623),(1050,1085468126920122414),(1053,14905419600110645796898),(1054,120410617757883),(1055,70729318626414207733481519),(1056,102816485294234),(1057,1040428280677720110),(1058,1139531114798727325),(1060,8670951612624504545326),(1061,1058449279075696686),(1062,109412398870107956041179215),(1063,3800466176182080249878),(1064,1085458779393343534),(1066,13892796462),(1069,9298212941231439978587),(1073,8633923006042299793455),(1079,8634062628076712517679),(1082,1008923976758140986),(1086,1085460428459401262),(1090,986391135013363758),(1092,84672664100910),(1094,113811735633966),(1098,1085474173093027886),(1101,76170997447703980284264494),(1102,1058448726903808046),(1104,129205704024110),(1106,113809252466734),(1108,1892466),(1109,126999700627539),(1116,71032878246906565814698030),(1118,7505070978810781986970028349177906),(1120,103371201042077302919839766),(1124,1666451723256750181),(1125,10067435566),(1126,58830449360938),(1133,123703447674973),(1137,878281101167960143),(1152,1139534415481421978),(1153,139103322202307),(1155,9335137998015282348220),(1161,1058470170803519535),(1165,8264825939997686505495),(1167,123709756629147),(1169,196819561537571),(1172,1035951067181686880),(1173,4026925088),(1174,1080987066072694873),(1176,4243215057748501389391),(1187,1085496717980688557),(1188,950360),(1192,1139531116342124698),(1193,1139514066327568409),(1194,3481959),(1195,517972787932479526),(1196,873801144060657778),(1198,7583686688),(1200,15839617219),(1204,118211392708743),(1208,8855419025868775497821),(1209,428),(1218,11142315338119512449038),(1219,9335133493865563725938),(1220,175930249535536),(1223,139104596893867),(1226,16980386011),(1227,1139543212648317130),(1228,15101141145),(1229,37783175050993862202327072),(1233,139104396075177),(1235,117657543163990),(1237,100065357119542),(1238,138548264091772),(1240,3481935),(1241,3514703),(1245,8486430074260350001227),(1247,119856566419546),(1248,3416427),(1250,123155101302880),(1251,102264380375098),(1252,837755852756664378),(1254,420),(1255,139100771664029),(1259,1657386792527921199),(1260,481918149437308975),(1261,16174678104),(1262,3481903),(1265,120409074057386),(1267,175929444237359),(1269,14698127495),(1270,68723436568618),(1273,517972787932512298),(1277,3383607),(1278,8265105198912805240864),(1282,3449175),(1283,1139540460714754163),(1287,8633913996085943459883),(1289,1008923976489705526),(1298,12550611091),(1299,3579082729847909646368),(1300,120409073827982),(1302,102814740168794),(1304,120409543901371),(1309,684627416702001181),(1310,3154378769),(1313,871585958027251676400140951584),(1314,1035945575462789254),(1318,138550948626493),(1319,68722698223645),(1321,1135039055211135064),(1323,1135035759427665981),(1324,1612350795918393382),(1326,8634112177563386011744),(1328,8264979098121628237856),(1330,1135030266030686301),(1331,14429593735),(1333,127007485706375),(1335,8486322008206566809616),(1337,66194370657973198062354454),(1338,8265123215512351850589),(1339,62126433886240),(1342,3449203),(1344,3039553),(1345,79172152467503),(1346,76171219020333935068840108),(1348,103367400792108542871592982),(1350,846779546565034131),(1352,16175136817),(1354,14429937811),(1360,123709421101208),(1366,16980385949),(1367,132506990731465),(1371,130305953980587),(1373,1139543211977056371),(1375,70730241085243671794827379),(1376,131949046661206),(1378,6936818046562150465651),(1379,76171219020333934464827560),(1383,226515569279008),(1384,927825092095434830),(1385,1711436585595797564),(1388,12282183827),(1397,6936818044912748806259),(1401,13893189767),(1402,14698340499),(1403,393248),(1405,563003285842886688),(1407,1008919576698273825),(1409,905307647472943244),(1410,113811735658631),(1412,7651115062),(1413,1080987062314065952),(1414,50583642456090),(1415,120960977617083),(1416,14698127502),(1418,113810661818503),(1421,1008926723457204320),(1423,132506990485703),(1426,129207314800782),(1427,702640715096104976),(1431,14430101639),(1432,1597518),(1435,53332488683552),(1437,8389550168),(1438,1139543212648317098),(1439,25233760344),(1441,8486186851289478258712),(1444,9003065067944904376434),(1446,68312389427989571186147442),(1448,139104060407989),(1451,47832447205401),(1453,927843787484176442),(1454,12550643854),(1455,1540278906014588953),(1456,416),(1460,63779392733266),(1462,175930249314333),(1463,120409141239986),(1466,1035948325181448397),(1481,68727195009084),(1483,26391433527334),(1485,3514711),(1490,1843289),(1491,15089999657227509891106),(1494,7584145496),(1496,12765664862997775466522),(1499,18777373906753686220839840057850413062),(1500,508963388647661600),(1502,842273196279382070),(1503,981886983818403975),(1504,846820508149126327687409426454),(1506,1008920126051999777),(1507,2332724719933924086383570313297926),(1508,491552),(1511,11585118260682304167978),(1512,175930249535520),(1513,1080990364205105240),(1514,13651153627726985224245),(1517,852056),(1519,12282085511),(1520,1058470171877425322),(1522,1585320401323089952),(1530,132506654679185),(1532,2332724721747644911244232848785414),(1533,1135030261601239129),(1534,7158183480143924740210),(1536,4612167953620597448730),(1537,113809789468807),(1547,108202698242195238399959087),(1550,206715166138455),(1552,846779544618819726),(1557,13892796561),(1561,1035947225669820618),(1566,9335115471769533120691),(1570,84672462856327),(1571,1008926169338945623),(1574,139104396075184),(1577,106665245892762),(1578,842258351462817825),(1582,106664641618054),(1584,131956429406352),(1588,123624471534807938914074656),(1590,13893034119),(1593,1058470171944542378),(1599,15089999657226100555808),(1602,6973639401789924311054),(1603,11806479189566281744401),(1604,139102919409821),(1614,15503843463),(1615,12282183833),(1617,986399381686542483),(1619,1008891537675518010),(1622,14698127510),(1625,927827292729384988),(1627,1008892088639234076),(1629,1080977172750008378),(1636,128657558978707),(1637,873796744336490630),(1638,1053955572166901857),(1640,981897978128900186),(1641,109411734719758510718410799),(1644,8634112154473641828406),(1645,9335151511563211866284),(1648,7896026203352466604166),(1651,33853797224860848480419874),(1655,1135030815786868892),(1656,1441265691621466144),(1657,15100256345),(1660,1657386792527913007),(1661,1139544862318485692),(1662,106664910217367),(1666,118211392774289),(1667,15053101674829869383732),(1671,819738701038542902),(1672,684627416702459991),(1673,132503836164269),(1674,123155503587415),(1675,123159664853081),(1676,986394982230376582),(1681,102814740168732),(1682,70730646931632093517693062),(1684,15101288605),(1689,10268844167),(1691,13208386729564038815782),(1692,1135020365459718241),(1693,927827294809759772),(1698,1035907085978312783),(1700,277330306866150144393750110242),(1702,12282208403),(1703,12766160267753147719706),(1709,13893181575),(1712,1008885487811043375),(1713,1008908581313396769),(1714,1139531115805499549),(1718,12282126478),(1719,1080987069696852102),(1721,103366643605651),(1723,1008885487811026976),(1727,132506252230832),(1728,68727195009053),(1735,963870386016690230),(1736,108203104115611853010952271),(1742,12618090910408098652182),(1743,837769589873180701),(1744,123155772473377),(1746,491568),(1749,1035926881885814886),(1750,1630433370859986986),(1755,11807051242930184871984),(1759,8265105198911530434592),(1760,106665245892765),(1763,108203030283588565171888175),(1765,113812004118673),(1766,10537345171),(1767,10133889074),(1771,321),(1772,8634062628076712550547),(1773,32438747373585),(1774,1855615543466524697),(1779,1058470171877425195),(1780,481918149437284378),(1784,72543592475269423820365850),(1786,1139543211708489904),(1789,517964540790104090),(1790,4612167953621134778447),(1792,121510666289355),(1797,12766061192959392145434),(1798,65894057930196371574030368),(1799,12282110087),(1800,1080966725309087856),(1801,13892796551),(1802,3800425643785434095641),(1810,123709421060248),(1811,9298172442926902378648),(1812,8043618171438351753274),(1813,1035945572240769113),(1817,873801144329461894),(1818,1135030265761988697),(1819,1053955572166959210),(1820,107212048482320),(1822,1080987070233444441),(1823,12765664863547799822362),(1824,72544035336750875657232416),(1826,21476384800),(1829,11806925115755695177760),(1831,12483747926),(1835,139101241565341),(1836,7583563793),(1837,7158183480145871061126),(1839,311),(1845,32342566095827116572925966),(1846,1548320),(1847,2312442301262406305528384630046738),(1852,1135033560404377661),(1853,13208377720164619771942),(1860,170433832214566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc00c88af0261 0x10cc3668bd1002e 0x17474440bf8052 0x1aec48781950d02) (w 0x1b3438181cf0caa 0xa400180190866 0x10cc3668bd1017e 0x92c12640298052)) (q (w 0x19cc03880bc817f 0x5c0018019139a 0x26400340bd90fe 0x12f4427842d0a56) (w 0x19402e8b1110ee 0x2f44398e6b00c6 0x6540ae81550f2e 0x21fc443887901d6))) (q (q (w 0x25cc388880503b2 0xc0de824d0032 0x15401440078052 0x2414081890e80ab) (w 0x26ec0844099849a 0x5540108051119a 0x1a0c47587a90a4a 0x97c3ee80bf0d22)) (q (w 0x37a4114823102ce 0x16fc3a389ed179e 0x1540e7809905aa 0xcc00b81bd000e) (w 0x19c435384330ee2 0x400180190caa 0x5443f040078052 0x37c44a84230f2e)))) (q (q (q (w 0xa4043887110fe 0x132019c017000e 0x5a202ac8af0352 0x14ea043c4330d9a) (w 0xcc043831d063e 0xa400380550006 0x221a019c0170032 0xcc003801900ae)) (q (w 0x245416a824a80af 0x16fc01a40bd91f2 0x65405e809905aa 0x10cc3b880d1049a) (w 0x5c02b86550d4e 0x1c01480030032 0x1cc45440078066 0x2c42014c00700da))) (q (q (w 0x8c2c184790cba 0x2934116879718fe 0x21e417f8af70556 0x1b34402887b110e) (w 0xa400c84330e2e 0x1b340d687028067 0xa400180190866 0x339c20b40358066)) (q (w 0xb3c11686670ebe 0x2bdc418890505a2 0x5c2e38bd105fe 0x1d8c36680070a82) (w 0xcc01a80190866 0xce03f80298052 0xa4019804f1151 0x108c3f04029800e))))) (q (q (q (q (w 0x3e43cb87bd02a2 0x152019c8710352 0x1aec0da8033010e 0x6400b86550052) (w 0x4ec0428e38806b 0x262401a800d03f6 0x15401984330d9a 0xa432a86bb036a)) (q (w 0x2e5a019c0170032 0xd60c68bdb0362 0x22a2027cba70871 0x64003887508ba) (w 0x341a02ac0290002 0x8ac6a486670632 0x15e4ec8da504ae 0x1d7c2b883190c25))) (q (q (w 0xb4416786670e6e 0x307431a803500ae 0x20c448288f31c6a 0xd60e784330ec6) (w 0x1494028808f0dc9 0x16fc0b386670e4e 0x2f3c115822d1bd2 0xd43a382d513da)) (q (w 0x171c02a81cf02e6 0x10cc3b880070a82 0x5c32a86710d76 0xcc12680010032) (w 0xe0148003037a 0x14fc5268e291725 0x21c400087790846 0x6444380030052)))) (q (q (q (w 0xa404a80071152 0x1f42001c0070066 0x51a003c7ab02ae 0xc203888d00f6) (w 0xc3128406802f 0xa600184068033 0xce48a85c90d3d 0x1ec3f180490f31)) (q (w 0x257443440358f36 0x12600b80030076 0xeac0fc8cf10e29 0x1246b684330d9a) (w 0x1402028c04917be 0x5c028805580e2 0xd146ce89be80a3 0x15e05d80db01aa))) (q (q (w 0x47c55686f90709 0xd34705891280db 0x1b4379824d1a9a 0x1d4c0a1802f01f6) (w 0x1bcc1d880570956 0x25cc3888b9b049a 0x18940288049002e 0x3444720402f8092)) (q (w 0x27c0a380d5019e 0x15400b80490c56 0x31b40244055802e 0x1c42a6405580aa) (w 0x3543a4405780ba 0x35343a4406d828e 0x1b603680710396 0x3541a2846d17a5)))))) (q (q (q (q (q (w 0x12402a824d028e 0x5446a687e080e7 0x1c402b8797138e 0x1954353806d00e6) (w 0x5c017804900aa 0x1afa017c04918da 0x2bcc1b7858b0b3a 0x156001814e8093)) (q (w 0x15402bc80d0fbd 0x10cc366800310a6 0x10cc3a78ace80ab 0x1b4055885e80db) (w 0x156001802f00aa 0x84c10a81cd0c05 0x8c416782d10126 0x1c43ca82ff1356))) (q (q (w 0x1b34353805500ba 0x218442984330caa 0x15600b800310ca 0x8c57b82290041) (w 0xb34483886c8043 0x1b63ca82ff190e 0x14240108a130e15 0x9c42f402186ca)) (q (w 0xd944b4886d0042 0x10cc366885700da 0x12443340219ab6 0x27046ad8021141e) (w 0xc4298b6100aa 0x1972010c02f002e 0x271c06a8147147a 0x9e01080170756)))) (q (q (q (w 0x20cc024cbd111e5 0x5c31280558de6 0xbc13384330d9a 0x1b60558021004e) (w 0x7d2039c2670041 0x1e8c64388f30ece 0x27c6ee87b680ff 0x21621181871a9a)) (q (w 0xeac59883dd0482 0x1b4038807300fe 0xbc21986cd004e 0x1892036c0170042) (w 0x73c1dd836f13e6 0x1452039c8ed11d6 0xef431581bf071e 0xbc03985bd0776))) (q (q (w 0x84036802704ce 0x35842ca4073802e 0x16ec51e878e80ff 0x6fa043c4330d9a) (w 0x14fc28d83a108fe 0x2cc40428087073a 0x1cc02e807100fe 0x1954353802704ce)) (q (w 0x8401783ab0866 0x84636801700da 0x35341ee82408043 0xbc13389c710f2) (w 0x21c401080030076 0x271406a8bc4804f 0x1d1c09b406d98da 0x1b0c038834f0452))))) (q (q (q (q (w 0x2ac28d8d7f07ba 0x9c133806d1662 0x401783ab18da 0x9e00180210076) (w 0x1464619836907e1 0x1b4598851b07ba 0xec0138c6d04ce 0xc01780210002)) (q (w 0xb544cd40218756 0xbe3148020804f 0x1c2443684b7004d 0x5c0e28389065e) (w 0x8424c885710a6 0x2a0417f40278006 0x147c30282cd0bd2 0x1f7c0fa86d30816))) (q (q (w 0xfac25f886d096e 0x9c42e8afb0196 0x5c1d58627013e 0x215c400857d0a82) (w 0x9e00180210932 0x14a410481f506c1 0x8424c8017004e 0x144001885f0006)) (q (w 0xa42013c0210c52 0x26ac2e084ad1b5a 0x327423e885d10da 0x21a425b89c103a6) (w 0x257433b8b61013e 0x214c2a083ab0c4e 0xc010849910c2 0x219c01088a9002e)))) (q (q (q (w 0x5c001885f141e 0x21a2013c02f004e 0x1f7c1698a770096 0xc429885700be) (w 0x843148027002e 0x3ac4e48c9e802f 0x9e001803b1ac6 0x5c017c6290075)) (q (w 0x29da00bc0030042 0x21a402f87df05a6 0x102010c00310a6 0x2cc43bb40418006) (w 0xc33c404b8756 0x2eb445d4051802e 0x27c00b862908ca 0x1ba41e680510c56))) (q (q (w 0x5c00185f680a3 0x1ce067880a80db 0x216001862b10bd 0x1e8c0398d150c6d) (w 0x18a4043c3d11252 0x1d8c45a800310be 0x23bc042809f0866 0x3182028c051002e)) (q (w 0x383c30c40859a66 0x2c2c00b806d18c2 0x5c630405180a2 0x1d8c0438e4e80db) (w 0x22d4001885f0866 0x104028408f802e 0x25600b8cba8083 0x114204cc2370f85))))))) (q (q (q (q (q (q (w 0x136c1ba8099046e 0x24ac2dd85b08133 0x1b343a28a4d03da 0x34a404c86f90866) (w 0x25404f80510e0a 0x26600b80410c56 0x15946c880ff0f05 0xc84019877312aa)) (q (w 0x14404a8099132a 0x104315809f002e 0x4b468885e28067 0x2ec06d80d50dce) (w 0x27c019880b00e6 0xce02080170c56 0x19aa04ac62b0081 0x24c0094099802e))) (q (q (w 0x24c452c801d0106 0x1e743d083371512 0x2e6c3c48af7047e 0x159449189730e22) (w 0x202c00b877312aa 0x7472c87a8803b 0x2b4418d401d9016 0x38ac5e040839166)) (q (w 0x20e4608083066e 0x232400e80bb019e 0x2e6c53e8095013e 0x5c0198973139a) (w 0x1e2438a401d8082 0x740208033814e 0x14401080198032 0x860108050803b)))) (q (q (q (w 0x383c09e895d0031 0x6600c8501003a 0x1e6200ecaad1231 0x200c0378843014a) (w 0x8a411f87951016 0x17c3ef82d31256 0x144001885310d2 0x8400c86290032)) (q (w 0x641c080190c52 0x186c4c740198006 0x165c38c81f70306 0x1d8c67c859d04da) (w 0x437984330e96 0x23c31288eb1252 0x6401d8e0f01b2 0xeb428640218006))) (q (q (w 0x8cc35180bb019e 0x23ac0478655066e 0x36401381bd116a 0x9340368e0f0042) (w 0x6400b80030076 0x1bc3f1880a8043 0x9e00180190076 0x2f82020c3010bc9)) (q (w 0x17410981c3105e 0x2bd41c540518706 0x5c5508913070a 0xc00c803b0002) (w 0x1dcc4ee804100a2 0xec70780170de6 0x8411980030032 0x6401d8625004e))))) (q (q (q (q (w 0x10400c40518006 0x37a416a89ac8083 0x35402e814501f6 0xff46db86a3130a) (w 0x277436681650082 0x5c3b984330caa 0xc00c803b1c1e 0x14401380210466)) (q (w 0x64001803b0c4a 0x3ec6f38038804f 0x13416a8c9f0e8a 0x35341c2404183e2) (w 0x2640f8804107ee 0x9c01080170de6 0xc00c803b0f12 0x64001803b0c4a))) (q (q (w 0x14655680668083 0x13416a83e91c6d 0x6400b809900a2 0xc01d80410c4a) (w 0x10601380210032 0x70c5f0891f1225 0x327c1c1805d0426 0xc00c803b002e)) (q (w 0x262409b404d8b02 0x27743668099009a 0x1bcc0f887730866 0x10401385810032) (w 0x189401d404d8042 0x64026800300a3 0x33c3518e36809b 0x4dc16a83e880cf)))) (q (q (q (w 0x264033800703d6 0x5c001803b0caa 0x13431285810032 0xec01080270082) (w 0xec31480030032 0x1c52010c0030032 0x6401d80a71c1e 0x262400e40278006)) (q (w 0x23bc3fb84330d9a 0x1eb42c0815d02a2 0x6444180270186 0xed4451401d8042) (w 0x8cc65686550d46 0x21c40fd80cf00e6 0xec00e8017114e 0x2f4a010c0190006))) (q (q (w 0x440108d110c52 0xec00e824d001a 0x3692010c0190006 0x1f94039823305a6) (w 0x21c4453802101da 0x64001803b003a 0x43c26e84ae8033 0x5c00c81a08043)) (q (w 0x20ea00cc01d114e 0x1e4c16a8ad3099a 0xf04238401d8d3e 0x1eec23b89da804f) (w 0x10600c800310be 0x2994526803914c1 0x52407d811904ca 0x5c67e808d0272)))))) (q (q (q (q (q (w 0x68c09d81c30de6 0x1bc11288950082 0x79a01cc01902a6 0x200a026c0190f66) (w 0x68c68c40678ff2 0x640378153044a 0x1b413384ea80db 0xe40268067149a)) (q (w 0x54c11280410346 0x6409d806f112a 0x5c00186748073 0x118c18581488083) (w 0x313410c8cfd0492 0x16cc1328997167a 0x13600c80170f66 0x1b3438b83ff1c95))) (q (q (w 0x27c036c0170866 0x1ce067862b195a 0x23e3d38d4d0725 0x104047806d1c9d) (w 0x24e08786da80db 0x23cc16a860713f9 0x24c24f409590f2 0x18ac04f8d17012a)) (q (w 0x24e0368041002e 0x1c5c521804910f1 0x24c21980170d9a 0x104379804d00da) (w 0x3a472540498072 0x10cc366862b013e 0x99a026c041011e 0x16ec3f6406d8f12)))) (q (q (q (w 0x1b443c87c9064a 0x1b34020801909c6 0x12402680170866 0x79c113404d8072) (w 0x161a036c1a300ea 0x23b41bb8af70e5a 0x99c45a8a5d11ae 0x643d9804d00da)) (q (w 0x1dcc39f80390082 0x34e2026c049002e 0x23c68b8b5b08fa 0x10cc38b801907fe) (w 0x104315809f002e 0xe9c32b854880db 0xcdc569844d007e 0x297447682d50f26))) (q (q (w 0x206c45a88eb11e6 0x18ac04f806d10f2 0x10cc3b886cd0082 0x5c3b9873f12aa) (w 0xe601c8049009a 0xdbc42e8c8900ad 0x219c507858d0ca2 0x74436883319b2)) (q (w 0x1b343b8873f078e 0x216443284330ee6 0x214c400886110be 0x5c37980190006) (w 0x1267078266807f 0x640fa80ef00e6 0x13601c803f0de6 0x13469c862b0e01))))) (q (q (q (q (w 0x640fa80ef0092 0xe401f80170de6 0x15e6448e4a809b 0x19b441d841106cd) (w 0x1a7c16a86410bd2 0x15c479825b0c0e 0x73c2c6836f06e6 0x22d44758a5d11da)) (q (w 0x1b3443c88e71036 0x255421987710ec6 0x273453e87730e7e 0x5c5ad4057802e) (w 0x1eac6ed87f480db 0x1e746ed87e680e7 0x184406878e811f 0x1b3403981cf011e))) (q (q (w 0x5c32a86a70866 0x23e3158abe80e7 0x240368073021e 0x13402b804904ce) (w 0x13601c803f002e 0x23b2024c049007d 0x235c02a8a5d19a6 0x1b3400c8879116a)) (q (w 0x5c3b9873f0866 0x15e51e879c80ab 0x15c036c2e71a89 0x27c02a804908ca) (w 0xe401f804d0c56 0x367c3ef4039802e 0x210c4288067034a 0xc09d806f02a6)))) (q (q (q (w 0x18a4020403f8032 0x27a01fc039007e 0xf1c00e886d01d2 0x216421987710d9a) (w 0x218442f803f002e 0x189c00188531002 0x7601c86290072 0x6201cc05f0935)) (q (w 0x1eda00ec01d0262 0x1dac3df842302ae 0xec3c48d4d0f32 0x5443df403f8006) (w 0x1e2457a87230f32 0xfc15a80188083 0x28415280f08093 0x92408f8285008a))) (q (q (w 0x327c4cc8d7f03c6 0x1240d483f7019e 0x643c4803f0082 0xfe001801d0076) (w 0x43c64f881d0a19 0x1194036404193d6 0xee41b7891300fe 0xe4c0348453016e)) (q (w 0x104126838300ba 0xc01d80171a9a 0x383c40e40418de6 0x72022c4570a1a) (w 0x104017c003005e 0xec01f8d4d008a 0xa4a020c003003a 0x117c0bc817702f6)))))))) (q (q (q (q (q (q (q (w 0x353428c851b01ca 0x108c001801d0076 0xbec6f440498082 0x1a404b8007130a) (w 0x3ec1c589130092 0x2ec0a3814300ba 0x19545cd86a70106 0x412686f312e6)) (q (w 0x34a43c88423002e 0x18a401f801d0082 0x1e001801d0076 0x16dc1b789130379) (w 0xbcc13383b91636 0x5c57f824d0de6 0x17407d8da11c1e 0xec1408c9f0706))) (q (q (w 0x25cc388802f0006 0xbe003803f003a 0x29346fd8b9311c9 0x3ec28c8301096e) (w 0xec126853f193e 0xbc0038003003a 0x2e4c57a89ac807f 0x3947128a4d19de)) (q (w 0xec0008519096e 0x1c00e803f0006 0x14fc1fb403f805e 0x36c7078143177e) (w 0xbc01f80030076 0x1742003c01d000e 0x5c42c810f0aea 0xeca00ec0070006)))) (q (q (q (w 0x1bbc1f684970c8e 0x284c19b8be50886 0xf1c38d8023013e 0x25cc38b89b11736) (w 0x200442e84330ee6 0x217c00b885910c2 0xcdc178402f8006 0x7404f8a1310da)) (q (w 0x1c01784910dfa 0x217c014801710b2 0xc429849b0006 0xc42988650072) (w 0x740038624803b 0xc02880071152 0x341334007800e 0xc0038857112e))) (q (q (w 0x1c00188570c52 0x1f945488554803b 0x21c418883130042 0xa6003801d0032) (w 0x24c44578cf30d81 0x258431282650b3a 0x222c44f801d062a 0x224c315809f002e)) (q (w 0x3409d8e390052 0xc42b88350af2 0x1c00c831d03f6 0xbc04088a2805f) (w 0x15e471c80291126 0xc7400c88350276 0x18ac04f833703f6 0x222c0018857001a))))) (q (q (q (q (w 0x66003889f002e 0x3ec6f489131145 0x1b342dd87c1193e 0x843f28a4d0866) (w 0xc4418983151206 0xc42b801d10e2 0x1a00cc019000e 0xe0c71240218df2)) (q (w 0x228c1bb83b900ba 0xc7400c88930042 0x5c445889f003a 0x1c42b862b013e) (w 0xc1c040178006 0xab4001c007002e 0xf9403c8170800f 0x7841c483bf0bfa))) (q (q (w 0xf9437986250006 0x30f200bc0030712 0x16942738951156e 0xc08a82ef1aca) (w 0x7613780028033 0xa010c2e90005 0x784001402983be 0xe64ac8002805f)) (q (w 0xa01fc11d0005 0x43400140418236 0x13608b80028093 0xa028c2c30005) (w 0xb240014055858e 0x19e162800280af 0xa036c2cb0005 0x9cc001407383b6)))) (q (q (q (w 0x24e138800280ff 0xa04ac2eb0005 0x28940014097857e 0x27e51680028133) (w 0xa050c5fd0005 0x2d7400140a5977a 0x2f65148002816f 0xa05fc2c10005)) (q (w 0x314c00140c3951a 0x31e0038ca6818b 0xa065c7b90005 0x211400140d18406) (w 0x37e54a800281a7 0xa072c2830005 0x328c00140eb8836 0x3be412800281db))) (q (q (w 0xa078c2430005 0x6ac00140f3881a 0x40e72d800281f3 0xa082cd230005) (w 0x124c00141099b82 0x43670880028217 0xa087c4fb0005 0x21240014113907e)) (q (w 0x45e5628002822b 0xa08ccaeb0005 0x1d64001411b9096 0x47e5878002823b) (w 0xa091cdd90005 0x28c4001412788f6 0x39e07380028257 0xa098c9cf0005)))))) (q (q (q (q (q (w 0x17cc001413390c6 0x4e64378002826f 0xa09ecd730005 0x20f4001413f8542) (w 0x53e17680028283 0xa0a9c8850005 0x3084001415584d6 0x5762d7800282af)) (q (w 0xa0b1c9470005 0x2d34001416996de 0x5d61c3800282e7 0xa0c3c1dd0005) (w 0x226c001418b8402 0x64644e8002831f 0xa0c9c8410005 0x395c00141979142))) (q (q (w 0x66e4f180028333 0xa0d0cc550005 0x2ff40014135826a 0x6a66e58002834b) (w 0xa0d5c2bd0005 0x4a4001400f801e 0x6b640380028253 0xa0b5c16b0005)) (q (w 0x44400141b19c66 0x6d645c80028223 0xa0d9c1b30005 0x1c73740038d32) (w 0x1e00380b88373 0x2e6068877f08c5 0x5b401c840502e5 0x9246fa84b281a3)))) (q (q (q (w 0x842718445071a 0x53c59e4021805e 0x554379816a8377 0x556017811d0c4a) (w 0x5ec0c881a30545 0x1440dd82f901ca 0xfc07781e301d6 0xbc41a812702aa)) (q (w 0xe340768abe807f 0x882010c4e30042 0x1ecc3158021027e 0x6741514021807e) (w 0x24c0918ac7150a 0xfc039862b157e 0x170c47940938042 0x8842ac825514ba))) (q (q (w 0x29f4010809300da 0x19a010c03f139a 0x78c12480eb0686 0x8631280210452) (w 0xfe03c8b1509b1 0x1b40b780790171 0x32ca049c0bf0326 0x1b5c0ba40bf8bce)) (q (w 0x31b413340e58caa 0x3b60d5862c81d7 0x3492077c4bf1bf5 0x6ac03d87870f0a) (w 0x61c03a81b2824f 0xe41e987f0827f 0x1d843e6804702e6 0x11e0768041027e))))) (q (q (q (q (w 0x17fc03a832b0335 0x12dc05d84b1017a 0x16a42328b3714e6 0x6ac00280470082) (w 0x2f60768041027e 0x2d7c0d288890f91 0x27345e48a05059a 0x217c07681ab000a)) (q (w 0x23ac45a833702ab 0x6ac0028047017a 0x33241ec40478082 0x4fc0238855028a) (w 0xfa023c0ed0082 0x6ac03d8d2507a6 0x19a01fc0e5008e 0x5246e782551cda))) (q (q (w 0x3a400240bd80ea 0x2f472281a482d7 0x2f621986cd01da 0x1340248a7517c9) (w 0x5d625f84fe82e7 0x1f220b5c1ab02d5 0x31c3d18b5f1a66 0x25cc0aa80811736)) (q (w 0x235c47688b5066e 0x140b5885f11d6 0x39401f80470356 0x29946998dbe8103) (w 0x2f4024817307fe 0x10cc38b8005080e 0x6ac01f80470102 0x1da40248154817b)))) (q (q (q (w 0x22d45e488f3066e 0xfc04080bd11d6 0x31a01fc1ab000a 0x5143d380818342) (w 0x2f60cc81af0502 0x3d2072c211007d 0x6d207ac1270322 0x300409641278322)) (q (w 0x13407d8105013e 0xc4428875082ab 0x1c4421b81550f4e 0x299407d81ab12e6) (w 0x6f403781470092 0x1bc0a380f5024e 0x394024804d02b2 0xc601f80bd008e))) (q (q (w 0x1ee03d80f5028d 0x1f2404c87a71389 0x25cc19b8b9b16be 0xc4475807b116a) (w 0x14023803f0076 0x1d8c04340318356 0x22d421981ab118e 0xd4010803301b2)) (q (w 0x8601881530082 0x2ec0678d170145 0x235c46380c70f9a 0x6ac636862501d6) (w 0x36c03a81488067 0x1fa201fc267006b 0x233c46288b102ea 0x22cc07787e6808f))))))) (q (q (q (q (q (q (w 0x1343c48392810f 0x18bc5b4403f807e 0x25541f589310a92 0x23b43b986250a42) (w 0x231c475833711ae 0xfc45a8115017b 0xc40d580210066 0xe0c06a80448043)) (q (w 0xc401081af028e 0x27c53a8e3e8043 0xc6026804901f6 0xf3c3e38d330f41) (w 0xfe01889a68067 0x12c205ac0b505e9 0x2d2063c4d707f6 0x1bf40688b7500f2))) (q (q (w 0x31c00b80930ec2 0x180409740178042 0x7f429c818f0316 0x9d40c3802d0442) (w 0x6cc08e811b0326 0x2e2016c021005e 0x6dc112402f8326 0x38203cc5db158e)) (q (w 0x6ac0a1814500ea 0x8429f85a90127 0x104076802d002e 0x51a016c07b002f) (w 0x2d60b880750322 0x3b409f80cb009a 0x2d2200bc02d002e 0x1fc05485190c8a)))) (q (q (q (w 0x6ac06281430126 0x2e612388688127 0x195436b8e450189 0x1d246a7812c819f) (w 0x3ec01087a7013e 0x385437340d1809a 0x1a3406cc7b71a22 0x1d8c06880b90aba)) (q (w 0x144b984330e22 0x13401680170356 0x1d0c06840b9819e 0x36606c812c81a3) (w 0x1e430b84950c99 0x2c00e8af70452 0xb3406c807510fa 0x1d840d580051792))) (q (q (w 0x3442038135009a 0xb400b80cf0172 0x108c142401781da 0x2643ff817902ee) (w 0x51403a80211006 0x48c0418092805b 0x25cc5cd802d06fe 0x2ec03a8c5d023a)) (q (w 0x8442a8143028a 0xb600b81ab000a 0x13406880b50195 0x1e6016804100f6) (w 0x841fb8aa103fd 0x232c01280750092 0x1ec026803b01b2 0x1e40168041002e))))) (q (q (q (q (w 0x2f2200bc1ab000a 0xddc42d40218d92 0x1faa012cdfb1762 0x94016c8e516da) (w 0x1b5c4b987110042 0x25412940218caa 0x204c5e3407581ce 0x128458683551162)) (q (w 0x1c4425b83271c7e 0x39b4061407992e6 0x33f40b681ad07ee 0x5c01a8803193e) (w 0x5c01a81b100da 0x1e2445280ca806b 0x206203dc04d0082 0x20e02081ab18da))) (q (q (w 0x269a049ccfd0285 0x1e2405ac09f0512 0x1ec04189730e22 0x1bcc01a80fb009a) (w 0x5e0d580170c4a 0x14a01ace4500a9 0x78c6894053988e 0x14c5328e3e80f7)) (q (w 0x20e00788a880a7 0x15205cc01700e6 0x1d60be880300ea 0x30e479876909d5) (w 0xd621986cd0069 0x2641fb40cb8172 0x1d4065880302f2 0x2e42d681ab0252)))) (q (q (q (w 0x1d600b88a9002e 0x5c03985ad02f1 0x1d404180b9809a 0x1bc0784075802e) (w 0x4a4039803480df 0x2541fb40358356 0x5e401a809900aa 0x1cc05c806f0202)) (q (w 0x5c094818302fa 0x5c45480750356 0x84a00bc0170c52 0x17401ac77313ba) (w 0xbd458f83bd00e7 0xe7c70084290452 0x193c3258c4d0952 0x16cc4cb81c3012e))) (q (q (w 0x1d63798017167a 0x16cc4cb80970a59 0x52a041c265167a 0x181c39785eb04c6) (w 0x273453e8bd50d02 0x255a04ac77312aa 0x83457b401b8036 0xd2a05cc1950036)) (q (w 0xa6414e8263003e 0x139405c82151076 0x74432a86bb0d4e 0x6e0ca89570036) (w 0xbfa00cc01901a5 0x8b4634401f85b6 0x275c47e4027804e 0x177205cc5330a6a)))))) (q (q (q (q (q (w 0x5b40ae40cb849e 0x50c015807c819f 0x3cc00b40d1828a 0x5c03e8cca81a7) (w 0x66c642806680fb 0x55c0e1807281b3 0x60c0f2407380aa 0x386087815d04ee)) (q (w 0x1f600b807d021d 0x3182072c0690289 0x5bc02b40e7988a 0x25c46f8405783f2) (w 0x37ec4d340eb91de 0xa0404c80ce81db 0x50c0a2802b0332 0xd40e1815c81df))) (q (q (w 0x1c4401840f18466 0x368414089731a66 0xc612680410092 0x3ce00b895d0e29) (w 0x5c079895d014d 0xc1c71e830481e7 0xaac18187ad0456 0x20a44778541078e)) (q (w 0x9ec30f86d70ec6 0x3cc32a843312ba 0x8cc03940f3802e 0x2f241668057014e) (w 0x15e07983ab002e 0xb34470825502d1 0x28c5e4895d09da 0x2ec06680051a2a)))) (q (q (q (w 0x3cc02b8c030a9e 0x545fc4057802e 0x23bc38a88e112e2 0x1d2c4ae861f0172) (w 0x195435381650866 0x3364ae810c8173 0x1459b8d051259 0x23bc07589710a02)) (q (w 0x12402680b912ba 0x5c02b80fb0082 0x2e630c88ee80af 0x5c53b82cd0205) (w 0x2e602b80b900ae 0x2e406d8c0301cd 0x18a41c940b980ae 0x2fc0428d1681cf))) (q (q (w 0x39c00b862b1616 0x1040248057009a 0x25c45fc40858172 0x23f441488ef11c2) (w 0x10407d8085117e 0x13407380150092 0x39c63680570172 0x15e02b80b9009a)) (q (w 0xa6c68b80c901e1 0x41268017139a 0x51402e81430176 0x21602b80310076) (w 0x3bc0428e3d14a5 0x21602b80310002 0x21456c8c9f0089 0x34ea022c0570062))))) (q (q (q (q (w 0x2a0c321405785c6 0x299469d82e3149e 0x32da042c4330ee2 0x299459b8bfb16da) (w 0x25cc38e8a430046 0x5a205cc6550dae 0xbfc08f82cd015e 0x195459b86d7096e)) (q (w 0x33c04c80df1a2e 0x2bc1b6828a815f 0x11406f8d17000a 0x1e2a057c0cf0132) (w 0x1f425b866117ea 0x4e459b828b021e 0x37c68b8005015e 0x5c0678099008a))) (q (q (w 0x13541f0811e80fb 0x1f431640af896e 0x1f2203ec0cf01be 0x1403e885f0e1a) (w 0x1f6067809901be 0x189c05fc23114dd 0x195401a86a7042e 0x374183814900ba)) (q (w 0x240ae81c3002e 0x2abc268800a81bf 0x31343168251049e 0x164c0148045002e) (w 0x2e004815d096a 0x34cc05d8d1714e5 0x37c0688005188a 0x85a06fc07d002e)))) (q (q (q (w 0x1743138035017e 0x70c06e83070292 0x1954353800902ba 0x1141a48264817f) (w 0x1468b828a81d7 0x3c469980d081e3 0x99407586f281e7 0x5c06f80bf01e6)) (q (w 0x5c070807d008a 0x35da06fc07d0012 0x1e8a079c017060e 0x2cec51e8d171a66) (w 0x5c079800b11e6 0x177a005c07d01be 0x1843d18d331a2e 0x25cc32a8b9b0d4e))) (q (q (w 0x5740e1800b017e 0x22d403e8009002e 0x2407080df10be 0x18ac005c01700fa) (w 0x11144d1810a80c3 0x35340cd80f903ee 0x39c0d8810301aa 0x94400b407d802e)) (q (w 0xee43ce40bf808a 0x18c206fc79f0f52 0x22c412a84650796 0x85406c80ff1176) (w 0x18a406f8231079e 0x2734353876314fa 0x17405f86550866 0x311425a814906de))))))))) (q (q (q (q (q (q (q (q (w 0x18403e800901b6 0x1860058045002e 0x99a05fcc9f1485 0x99206cc00b0c52) (w 0x1c7405f80df8ece 0x36406d8c4512e6 0x186005804500c2 0x35da03ec07d0089)) (q (w 0x5c03e80db188a 0x40a05fc00b00c2 0xb343d18d17060e 0x327c5e48a3d1676) (w 0x18405f80df11e6 0x1860058045002e 0x18409c808f0015 0x2f445a408f802e))) (q (q (w 0x2fe314862b04ce 0x1ea43d087750f3d 0x29f445e8ccd079e 0x29f445e80bd139a) (w 0x43c12a862b139a 0x18a405f80db188a 0x2e4c69c40bd802e 0x18404780bc817f)) (q (w 0x39b409e400b8016 0x524038825080c3 0x2c067801700c2 0x29bc14c408f808a) (w 0x1cc033823104aa 0x1aec36b82ff059a 0x7cc42e40678caa 0x19c430885f10da)))) (q (q (q (w 0x35c0a480710c4e 0x1a4c2be85c7002e 0x23c022800b019e 0x1ce1a1807280cf) (w 0x1e8c3d881f30f41 0x1cc0a4823100e2 0x273453e88c900c2 0x33c349808f00ce)) (q (w 0x2c02285c7002e 0x19e0058e130afa 0x19c00b8c5d021d 0x2407040738286) (w 0x19e00b806700e6 0x3582039c0d501cd 0x70c314803504ce 0x6c402e807100da))) (q (q (w 0x2c00b80730292 0x2c0338b0500ce 0x20c27f87488017 0x1ac4b989ad0e22) (w 0x414096817114ea 0x13402480fb013e 0x15c69c40358082 0x30c05c8d33017e)) (q (w 0x124313807514ca 0x11400580350082 0x2c02080ea80af 0x37ec115848e80cf) (w 0x15040338a6500a6 0x3ec02285c7002e 0x1d8c4b987110092 0x10402b80050866))))) (q (q (q (q (w 0x1ac3f540538016 0x29946fd88e500cf 0x15c002805300ea 0x10402480fb008a) (w 0x3a42ef40538016 0x144b98b9b1a2e 0x37ec668844880af 0xb34099830d096e)) (q (w 0x2cc02b8d3305fe 0x140cf86550dae 0x8402bc9730e22 0x3ec00b8627000a) (w 0xd4020804d0092 0x8602980450016 0x1f443e787b50035 0x5d443340738f96))) (q (q (w 0x217c42c87df10ba 0x2f2416689528107 0x3da039c63900e6 0x45c2fc817f050e) (w 0xb3422f81330232 0x1cc69982ff1c1a 0x10432a86d70092 0x23aa039c1e501ba)) (q (w 0x206c47388ed0036 0xd431c80b300e6 0x1244b987110106 0x2e2039c0fb0082) (w 0x10dc22480851a66 0x1c4401a807314ca 0x3ec020804912e6 0x10dc012806680e7)))) (q (q (q (w 0x16e4043805714ca 0x25cc3888073000a 0x5c01a80530042 0x13402480fb008a) (w 0x212010c00b0082 0x18ac68b8e351a66 0x299407380c3166e 0x124022801701be)) (q (w 0x840058041009a 0x14e3158020806b 0xfe020804d007d 0x37ec04384670065) (w 0x1c442248513008e 0x22a019c9730e3a 0x142c7068069007a 0x23b42db88c6807b))) (q (q (w 0x1d5402d803c808f 0x204433081e50006 0xfc01984b7008e 0xd402989730e22) (w 0x3ec02280170042 0xe00580410092 0x6c4d680750e91 0x5843138dab00d6)) (q (w 0x1b8c0bb817b02f2 0x11400b80a5020a 0xc597800b009a 0x29ac316401b8c56) (w 0x25cc388803f00ee 0x8600d80030016 0x31b404f8a7501d9 0x134001801b0042)))))) (q (q (q (q (q (w 0x2c07d80410092 0x15cc06584448007 0xa42c982b10222 0x2a40cd82810282) (w 0x33c0688c5d0132 0x4022801700fa 0xc0a181450056 0x33c04c80f08017)) (q (w 0x514015800101de 0x18a400580030286 0xac42c985768017 0x1b7a00dc24f0282) (w 0x111400d828f0d02 0x2a4140850d0222 0x33f40b6803b0132 0x34462e806d0386))) (q (q (w 0x5c00586f302c6 0x1741268001008a 0xc0a181450056 0x6e09c8abe8017) (w 0x3bc07880c9019d 0x2c00d81430056 0x5c0018001028a 0x2c56c80e68017)) (q (w 0xc40a181450056 0x3734246400b8006 0xac0388da108ae 0x20200dc143028a) (w 0x1246d082811a66 0xe001800b0036 0x2e0d8809300d9 0x146c22f82f70161)))) (q (q (q (w 0xc0a180bb000a 0x33c03081428043 0xc60b6806c8053 0x1ec2014c00b0051) (w 0xce51e8bc9164e 0x5a01aca3d0f3d 0x384c01480e501a2 0x1c343e340298052)) (q (w 0x4010403d90ba 0x50c0a2802b0016 0xbe4028400b8052 0x5bc0bc816d02f6) (w 0x86005804d0092 0xa60b8816d17c1 0xae0058041009a 0x146c22f80a30079))) (q (q (w 0x299c002800b0082 0x1a40a380bb1c1e 0x412015c02b0006 0x140201fc04d1476) (w 0x1662022c04907ee 0xe2c5a88a07012e 0x11455d85b30906 0xac0058041002e)) (q (w 0xfdc01940478006 0xac02380538092 0x230a015c00b002e 0x9471f87e7098e) (w 0x26b2023c24d0da2 0x15e026874902aa 0x1401e87db1bf5 0xf470780b4807b))))) (q (q (q (q (w 0x3ec2a889730e22 0xac0058041009a 0x299c0aa403d8006 0x33bc25b8e25086e) (w 0x11c5e4851914ae 0x12407d89730e22 0x2c001803d0082 0x12dc186403d8056)) (q (w 0xb3427f80b30266 0x2f243d5879d0f42 0x25cc3888045147a 0xac020804d01f6) (w 0x12401e83f7002e 0x28f4009402b8016 0x1241fb804d002e 0x1e411b40138016))) (q (q (w 0xc07d878d0f42 0x1044e68a7d1192 0x18ac01a8a3d0016 0x5c0158013002a) (w 0x2c024803d07ee 0x2c00b803d00a6 0x4c212851a8027 0x236c6fd40158006)) (q (w 0xcc126833d069a 0x5c00a80211a66 0x2c020804901f6 0xa00ac0030026) (w 0x1f9a015c0130602 0xcf41a68189004a 0x15c6998033049a 0x25cc21987110ee2)))) (q (q (q (w 0xac020804901f6 0x2c00b8013002a 0x5602080288027 0x2aa012c03f0199) (w 0xf74012802980ee 0x4c001800b002e 0x4c0148020804b 0x3602010c003004a)) (q (w 0xc0402689ad098e 0x8421e809f020a 0xe00580130006 0x9c436400b8dfa) (w 0x4e430885f0f76 0x21b402f8b6d0fbd 0x2f2417080068043 0x9e0018624804b))) (q (q (w 0x1241bf80090225 0xc00b82810013 0x10420089008053 0xd600188a88057) (w 0x5a01ec15b0a19 0x22a4310803d04f6 0x5c001800b000a 0x1bac01288f2808b)) (q (w 0x5c40d88e710be 0x65400340258006 0x1ed43eb87cf05c2 0x1222003cbc90f96) (w 0x27ec3e4885f0dd6 0xb3425b86cd144e 0x8a467d86d30606 0x6462681370502))))))) (q (q (q (q (q (q (w 0x345c0028003002e 0x104022800b006a 0xb6419b82a88033 0x5c3e488b511d6) (w 0x268c0a740478006 0xc13285f119f6 0xf40578512809b 0x15f468b8005008e)) (q (w 0x25cc5cd84330e2e 0xf6248800b006a 0x200442c801315ed 0x1b3400c803d0076) (w 0x4e00b84330e2e 0x9fc33f8657121d 0x1bdc1cc84190c76 0x25245ed8be50456))) (q (q (w 0x1c5c5e48af7004a 0x5c4e686730866 0x246c0ad82b68033 0x1402680190a1a) (w 0xd432a86bb1a2e 0x4c00b80450016 0x1eec27a8018804b 0xd400980250076)) (q (w 0x4e0058d17000a 0xa45e482cd0255 0x3a437540258026 0xb3409982550532) (w 0x2cc32a8bc90d76 0xf600b80031152 0xc01e88a90031 0x22a40748018807b)))) (q (q (q (w 0xa4012803d10be 0x2c0028d170026 0x1b72009c003008a 0x338200cc95d0f8a) (w 0x6400b402581ca 0xf636a851a8053 0xa7408481951cf1 0x19545e486bb059a)) (q (w 0xf400380170182 0x22a400580050052 0x1160098003002e 0x1fcc3f383370ab5) (w 0x424126814d0182 0x1b7436689e7059a 0x5c12680c10866 0x15943398c16808f))) (q (q (w 0x1f0c3e987cf139a 0x11e00b824d008e 0x2f6c1ad804f1b49 0xeb459f890f00b2) (w 0xa740c6819508da 0x1b643b186bb02ce 0x4c06084330caa 0x11c2e38017049a)) (q (w 0xfdc034803e809b 0x2ec0d68143028e 0x19540ca86bb053a 0x11c01e804d0f9e) (w 0x5c02280011152 0x363a01fc0130006 0xc00b8bb90dfa 0x375c01040458076))))) (q (q (q (q (w 0x21a45848d0f0612 0xec4548865008a 0x860098003007e 0x87c28a80370915) (w 0x104063802b09b6 0x94019402b8006 0xdfc694802b0dfa 0x4c00180410272)) (q (w 0x312012c0170042 0xb343648a570d9e 0xc45480288057 0x242014c00b000a) (w 0x336c3258317040e 0x25246d28605059a 0xbd422f836b0466 0x7ac550851b034e))) (q (q (w 0x840098003130e 0xde0148001002e 0x279c16681091c4d 0x5c21986cd0002) (w 0x41c024837e807f 0xdc01f8045814e 0xde01280130052 0x1b6414c80c11685)) (q (w 0x5c059813304aa 0x1f7201fc6550d76 0x7c1dc84b7075e 0x21744328377046e) (w 0x216443387bb0fbe 0x42401f880110c2 0x2f243668711059a 0x14219897315ee)))) (q (q (q (w 0x9400b80210016 0x7e01b80031152 0xb428c84b70055 0x1b3438882cd0212) (w 0x7c21989731792 0x7e00980250042 0xfc2b182050ba9 0x146c22f8bdb0a32)) (q (w 0x4c01b80031152 0x7c01d824d0042 0x60008e268057 0x9400f802b0012) (w 0xc00b80130042 0x7dc0f24009804e 0xb62009c19b02d2 0x345c184401f9cbe))) (q (q (w 0x8600186fd007a 0x844ae80191581 0xc3128035002e 0xc31280288033) (w 0x2f24166803e8043 0x189401086fd000a 0x6601a80190006 0x21a40058d8f1771)) (q (w 0x6401a8865002e 0x217a010c0030c4a 0x363c57b80430096 0x189400c80210dfa) (w 0x31ca00cc0030012 0x28403b817102da 0x860018389164a 0x20840c2809d0371)))))) (q (q (q (q (q (w 0x3042368b5711ea 0x1c0018017003e 0x8ac116800b000a 0xc3128bc915ee) (w 0x1e01a80170032 0x1e5417181a90fbd 0x1c4368a3d1792 0x2431280170032)) (q (w 0x12414040078006 0xd8c0a340198036 0xfdc0388c2b0a32 0x640cc801f8a36) (w 0x7a012c009000e 0x8cc6d282cd0212 0x1c00c8017008a 0x7e00480030c4a))) (q (q (w 0x48411486a50159 0x46bf805d00e2 0x5c010801f0156 0x142400186250076) (w 0xd400480070032 0x1fc1bf4001804a 0x189400b80410026 0x600080070006)) (q (w 0x64084832d07ed 0x40128009000e 0x8a46bf80448003 0x416682fd13ce) (w 0x1c00c84330d9a 0xc00b80090c4a 0x1e02b81128003 0x400180171a66)))) (q (q (q (w 0x6c21e80808013 0x5401c80308027 0x2646998003002b 0x10408940198002) (w 0x46998003002e 0x4b453a87ae8037 0x34c07d809f0e92 0x404c8d330332)) (q (w 0x5c00c80070036 0x1e0008d330006 0x29140bc83a31605 0x34140d486bd0776) (w 0x34cc04c800700e2 0x342003c0350002 0x3a46bb401b8092 0x5c003800b000a))) (q (q (w 0xb340848032800b 0x1432a86d705fe 0x6a002c007002e 0x1c0028da10026) (w 0xc04002c001002e 0x6401940078002 0x400280170846 0x24019400b800e)) (q (w 0x1400b800b0846 0xbe2005c0070002 0x5ec03680510092 0x10f401c816d02f2) (w 0xc003800b0027 0x1ea2005c0010132 0x1eb4537879d1cf6 0x54420a87f68033))))) (q (q (q (q (w 0x34cc00a80088037 0x2600080990006 0x93400d80890031 0x1b5c16682fc802b) (w 0x160400a86550212 0x1c0048017006a 0xe9435f40078016 0x266428d8519069e)) (q (w 0x1400180071152 0xc0400940078002 0xc0028099000e 0x600186250002) (w 0xc4c0004003801a 0x1e1878000800b 0x2004c0110001 0x2024000400b8622))) (q (q (w 0x4644c8000801b 0x4e00180090119 0x5600180091add 0x223a00bc6f90001) (w 0x200cc0010c4e 0x4944f3401b8302 0x14643f284b709fe 0x40a088930262)) (q (w 0x7e00580050026 0x1c940af80fd0a49 0x38c0e8868906a2 0xdfc153827906ce) (w 0x15c426859f1bfa 0xce400d801f115e 0xecc1e883c90786 0x26cc38886d71382)))) (q (q (q (w 0x644b9865516c2 0x1c5414a83cd112e 0x5c45183770a82 0x340a088931116) (w 0x400180090022 0x225a00dc00b000a 0x14ac25b83cd0a32 0x215c447862507d6)) (q (w 0x228c38a801b0bea 0x504449888b002e 0x2400280030002 0x13145db401b8016) (w 0x3ec38884a30942 0x2dc3f2814512e6 0x228c1bb87150032 0x1740a08893002e))) (q (q (w 0x222c00d806500c6 0x4001800d0022 0x660058009000a 0x6ac03781291151) (w 0x1c54445801911c6 0x6600480030002 0x371c000824d0301 0x273433987151116)) (q (w 0xc0048019113e 0x2e94498401b8002 0x17d442b888f0c4a 0x227c44580150036) (w 0xc0a088930032 0x2c00080050012 0x202c10e8802802b 0xf341e888971c72)))))))) (q (q (q (q (q (w 0x228c44789730e22 0x224c00a81970356 0x1c5400c889f0282 0x2400080031116) (w 0x2cda00ac0050016 0xf9c29584a10136 0x189c011889f14ea 0xf1c388824d111e)) (q (w 0x25cc1e78e390782 0x228c0a0889306ee 0x4444b888b002e 0x40048003001a) (w 0x22ba00cc00b000a 0x2f9457d8a750262 0x25cc38e81411126 0x4009889708ca))) (q (q (w 0x2c00280090006 0x143c455852a8037 0x641dc889f0036 0x222c0a0889306ee) (w 0x1444b80171146 0x13fa00cc00b0002 0x51407d804914ea 0x504449801900ba)) (q (w 0x5c45189730e22 0x400480031116 0x161a00cc00b000a 0x13942b580950a06) (w 0x1aec2e38d370a42 0x27044e686730caa 0xddc1d9833b16c2 0x25cc4d981411126)))) (q (q (q (w 0x1a040e481951116 0x228c2fa8627113e 0x440068015002e 0x1400180090002) (w 0x14aa004c6fd0016 0x227c45483eb0fb6 0xddc004888f0772 0x5c45181411126)) (q (w 0x1400080191116 0x12dc37640098016 0x2402e8519028a 0xddc4b987110032) (w 0x228c44581411126 0x2c0028001002e 0x1ec07d80548013 0x18a4454800f1762))) (q (q (w 0x224c1bb83b9113e 0x223c4b987110282 0x5c45180090356 0x400980151116) (w 0x72006c00b000a 0xbc02880fb1762 0x1f940a8892b059a 0x2dc113822909fa)) (q (w 0x17421583710efe 0x223c4b98711001a 0x2409d81ab1c72 0x228c0a0889306ee) (w 0x4c4458015002e 0x1400580030002 0x3800b076e 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h40 h55 h59 h60 h61 h69 h79 h80 h95 h96 h111 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3983,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1115 82),Z2102,Z2958⟩,⟨⟨(R u40 Z362 40),Z4060,(R u40 Z362 40),(R u40 Z362 40)⟩,(R Z1311 u28 28),Z2258,Z3434⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2390 63),Z3716⟩,⟨(R u82 Z909 82),Z1875,Z2707,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u123 Z1382 123),(R Z2300 u61 61),Z3538⟩,⟨Z671,(R u98 Z1732 98),Z2499,Z3764⟩,⟨Z950,(R u98 Z1937 98),Z2756,Z3908⟩⟩,⟨⟨⟨Z185,Z4024,Z185,Z185⟩,Z1205,Z2185,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,Z1490,Z2335,Z3593⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1769,Z2594,Z3810⟩,⟨(R u82 Z1012 82),(R u40 Z2013 40),Z2802,Z3927⟩⟩,⟨⟨⟨Z310,Z4042,Z310,Z310⟩,Z1248,(R u60 Z2226 60),Z3324⟩,⟨⟨Z562,Z4129,Z562,Z562⟩,(R u32 Z1515 32),Z2362,Z3637⟩,⟨Z830,(R u34 Z1815 34),(R Z2643 u119 119),Z3854⟩,⟨Z1064,Z2064,Z2920,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2114,(R u60 Z2968 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4079,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u82 Z1323 82),(R Z2272 u124 124),Z3475⟩,⟨⟨(R Z640 u15 15),Z4153,(R Z640 u15 15),(R Z640 u15 15)⟩,(R u34 (R u1 Z1666 1) 34),Z2435,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),Z1892,(R (R Z2722 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R u98 Z2160 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4097,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1443 u96 96) u124 124),Z2311,Z3546⟩,⟨Z684,(R u98 Z1739 98),Z2525,Z3784⟩,⟨Z964,(R u98 Z1950 98),Z2763,Z3912⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4028,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1215,(R Z2194 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z539 79),Z4116,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1498 u125 125),Z2341,Z3602⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1781,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z1027,(R u40 Z2017 40),(R u40 Z2871 40),Z3931⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1260,(R u60 Z2231 60),Z3331⟩,⟨⟨Z600,Z4134,Z600,Z600⟩,Z1533,Z2367,Z3644⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R u60 Z2655 60),Z3861⟩,⟨(R Z1075 u69 69),Z2074,(R (R Z2933 u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),(R u60 Z2978 60)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4083,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u82 Z1332 82),Z2276,Z3495⟩,⟨⟨Z650,Z4158,Z650,Z650⟩,(R u98 (R u65 Z1692 65) 98),(R u40 Z2453 40),Z3739⟩,⟨Z926,Z1905,Z2733,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1190 32),Z2170,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,Z1453,(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨Z707,Z1746,(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u18 Z983 18),(R u40 Z1963 40),Z2779,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4033,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1229 u96 96),(R u123 Z2204 123),(R Z3228 u125 125)⟩,⟨⟨(R u79 Z545 79),Z4120,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1502 32),Z2345,Z3616⟩,⟨(R u32 Z791 32),Z1795,(R u123 Z2622 123),Z3832⟩,⟨Z1039,(R u40 Z2021 40),(R (R Z2881 u55 55) u64 64),Z3935⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4052,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1273,Z2236,Z3339⟩,⟨⟨(R Z612 u80 80),Z4138,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1545,Z2371,Z3670⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,Z2670,Z3873⟩,⟨(R u18 Z1089 18),Z2086,(R u123 Z2940 123),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,(R u34 Z2134 34),Z3010⟩,⟨⟨(R u1 Z421 1),Z4089,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2283,Z3517⟩,⟨⟨(R u79 Z657 79),Z4164,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u34 Z1720 34),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3759⟩,⟨Z937,(R u40 (R u34 Z1916 34) 40),(R (R Z2750 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4020,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u32 Z1197 32),Z2177,Z3177⟩,⟨⟨(R Z510 u66 66),Z4107,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3578⟩,⟨Z722,Z1764,(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨(R u82 Z1007 82),(R (R Z2006 u104 104) u111 111),Z2787,Z3922⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4038,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1239,(R u123 Z2212 123),Z3318⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,Z1510,Z2357,Z3620⟩,⟨Z795,(R u34 Z1801 34),Z2630,Z3840⟩,⟨Z1048,(R u40 Z2029 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨Z345,Z4056,Z345,Z345⟩,Z1288,Z2250,Z3397⟩,⟨⟨(R Z616 u80 80),Z4143,(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1552 u96 96),Z2380,Z3697⟩,⟨(R u82 Z902 82),Z1867,(R Z2697 u124 124),Z3877⟩,⟨(R u82 Z1108 82),Z2094,Z2948,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3984,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1119 82),Z2103,(R Z2963 u125 125)⟩,⟨⟨(R u40 Z363 40),Z4061,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1316 82),Z2262,Z3441⟩,⟨⟨Z637,Z4148,Z637,Z637⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u63 Z2394 63),Z3718⟩,⟨(R u82 Z910 82),Z1880,Z2710,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z440 65),Z4094,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1388 u95 95),(R Z2302 u61 61),Z3539⟩,⟨Z672,(R u98 Z1735 98),Z2511,Z3765⟩,⟨Z960,(R u98 Z1938 98),Z2757,Z3909⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4025,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1211,(R Z2191 u59 59),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z528,Z4113,Z528,Z528⟩,(R (R Z1495 u95 95) u125 125),Z2337,Z3594⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1777,Z2598,Z3813⟩,⟨Z1023,(R u40 Z2014 40),Z2804,Z3928⟩⟩,⟨⟨⟨Z316,Z4043,Z316,Z316⟩,Z1251,Z2227,Z3325⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R u32 Z1516 32),Z2363,Z3639⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2647,Z3858⟩,⟨(R Z1070 u69 69),Z2065,Z2921,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1130,Z2115,(R u60 Z2969 60)⟩,⟨⟨(R Z402 u104 104),Z4080,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1325 82),(R Z2273 u124 124),Z3488⟩,⟨⟨(R u79 Z645 79),Z4154,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u34 (R u1 Z1668 1) 34),(R u40 Z2446 40),Z3733⟩,⟨Z917,(R Z1900 u69 69),(R (R Z2724 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1184 32),(R u98 Z2161 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4098,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1445 u96 96) u124 124),Z2320,Z3559⟩,⟨Z702,(R u98 Z1740 98),Z2537,Z3786⟩,⟨Z966,Z1958,Z2767,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4029,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1218,(R Z2195 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z542,Z4117,Z542,Z542⟩,(R (R Z1499 u95 95) u125 125),Z2342,Z3613⟩,⟨Z788,Z1789,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z1032,(R u40 Z2018 40),Z2872,Z3932⟩⟩,⟨⟨⟨Z332,Z4047,Z332,Z332⟩,Z1262,Z2232,Z3333⟩,⟨⟨Z601,Z4135,Z601,Z601⟩,Z1534,Z2368,Z3647⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R u60 Z2656 60),Z3864⟩,⟨(R u18 Z1081 18),Z2076,(R (R Z2934 u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3995,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z2990⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,(R u82 Z1334 82),Z2277,Z3496⟩,⟨⟨Z651,Z4159,Z651,Z651⟩,(R u98 (R u65 Z1694 65) 98),(R Z2458 u64 64),Z3745⟩,⟨Z934,(R u40 (R u34 Z1906 34) 40),Z2736,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1191 32),Z2171,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,Z1464,(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨(R Z718 u80 80),Z1751,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),Z2781,Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1234 u96 96),Z2205,(R Z3229 u128 128)⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,(R u32 Z1503 32),Z2349,Z3617⟩,⟨Z792,Z1796,Z2624,Z3833⟩,⟨Z1043,(R u40 Z2025 40),Z2898,Z3936⟩⟩,⟨⟨⟨Z336,Z4053,Z336,Z336⟩,Z1280,(R u60 Z2240 60),Z3341⟩,⟨⟨(R Z613 u80 80),Z4140,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1546,Z2374,Z3684⟩,⟨(R u18 Z890 18),Z1855,Z2679,Z3874⟩,⟨(R u18 Z1094 18),Z2088,(R u123 Z2941 123),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3999,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,(R u98 Z2145 98),(R Z3013 u124 124)⟩,⟨⟨(R u1 Z424 1),Z4090,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2294,Z3521⟩,⟨⟨(R u79 Z660 79),Z4166,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u34 (R Z1729 u2 2) 34),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3760⟩,⟨Z940,(R u40 (R u34 Z1917 34) 40),(R (R Z2752 u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨Z172,Z4021,Z172,Z172⟩,(R u32 Z1199 32),Z2179,Z3196⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3579⟩,⟨(R Z723 u80 80),Z1765,(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨(R u82 Z1008 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2788,Z3923⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4039,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1242,(R u123 Z2216 123),Z3319⟩,⟨⟨(R u79 Z555 79),Z4126,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1512 32),Z2358,Z3632⟩,⟨(R u32 Z796 32),(R u34 Z1802 34),(R u123 Z2634 123),Z3841⟩,⟨Z1051,(R u40 Z2031 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4057,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u18 Z1293 18),Z2253,Z3422⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,(R u32 Z1620 32),Z2381,Z3703⟩,⟨(R u82 Z903 82),Z1868,(R Z2699 u124 124),Z3878⟩,⟨(R u82 Z1109 82),Z2096,(R u123 Z2952 123),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3985,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1120 82),Z2109,Z2965⟩,⟨⟨(R u40 Z373 40),Z4062,(R u40 Z373 40),(R u40 Z373 40)⟩,(R u82 Z1319 82),Z2267,Z3445⟩,⟨⟨Z638,Z4151,Z638,Z638⟩,Z1659,(R u63 Z2396 63),Z3719⟩,⟨(R u82 Z912 82),Z1881,Z2719,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4095,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1423,Z2307,Z3540⟩,⟨Z674,(R u98 Z1736 98),Z2512,Z3773⟩,⟨Z961,(R u98 Z1948 98),Z2761,Z3910⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4026,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1212,Z2192,Z3222⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,(R (R Z1496 u95 95) u125 125),Z2338,Z3595⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1778,Z2604,Z3816⟩,⟨Z1025,(R u40 Z2015 40),Z2805,Z3929⟩⟩,⟨⟨⟨Z319,Z4044,Z319,Z319⟩,Z1254,(R u60 Z2229 60),Z3327⟩,⟨⟨Z572,Z4132,Z572,Z572⟩,Z1525,Z2364,Z3641⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R u60 Z2652 60),Z3859⟩,⟨(R Z1072 u69 69),Z2067,Z2922,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1132,Z2117,Z2972⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4081,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u82 Z1328 82),(R Z2274 u124 124),Z3489⟩,⟨⟨(R u79 Z647 79),Z4155,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u34 (R u1 Z1669 1) 34),Z2448,Z3735⟩,⟨Z922,(R Z1901 u69 69),(R (R Z2726 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1187 32),(R u98 Z2163 98),(R (R u123 Z3068 123) u124 124)⟩,⟨⟨(R u65 Z450 65),Z4101,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨Z704,(R u98 Z1742 98),Z2538,Z3787⟩,⟨Z967,(R u40 Z1959 40),Z2768,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4030,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1224,(R Z2196 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u79 Z543 79),Z4118,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1500,Z2343,Z3614⟩,⟨(R u32 Z789 32),Z1790,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z1037,(R u40 Z2019 40),(R u40 Z2875 40),Z3933⟩⟩,⟨⟨⟨Z333,Z4049,Z333,Z333⟩,Z1267,(R u60 Z2233 60),Z3335⟩,⟨⟨Z607,Z4136,Z607,Z607⟩,Z1535,Z2369,Z3651⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1850 u104 104),(R u60 Z2664 60),Z3866⟩,⟨(R u18 Z1083 18),Z2077,(R (R Z2935 u59 59) u61 61),Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,Z3996,Z88,Z88⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z2997⟩,⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,Z2280,Z3498⟩,⟨⟨Z654,Z4161,Z654,Z654⟩,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3756⟩,⟨Z935,(R u34 Z1910 34),(R (R Z2747 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4017,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,Z2174,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z492,Z4105,Z492,Z492⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨(R Z719 u80 80),Z1754,(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u82 Z999 82),Z1997,Z2782,Z3920⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,(R u123 Z2210 123),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4123,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1504 32),Z2354,Z3618⟩,⟨(R u32 Z793 32),Z1799,(R u123 Z2628 123),Z3835⟩,⟨Z1044,(R u40 Z2026 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4054,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1282,Z2241,Z3359⟩,⟨⟨(R Z614 u80 80),Z4141,(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1547 u96 96),Z2375,Z3686⟩,⟨(R u18 (R Z900 u2 2) 18),Z1862,Z2680,Z3875⟩,⟨(R u82 Z1103 82),Z2089,(R u123 Z2942 123),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,(R u98 Z2148 98),(R Z3015 u124 124)⟩,⟨⟨(R u1 Z426 1),Z4091,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2297 u61 61),Z3524⟩,⟨Z663,(R u98 Z1730 98),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3762⟩,⟨Z948,(R u34 Z1922 34),Z2753,Z3906⟩⟩,⟨⟨⟨Z173,Z4022,Z173,Z173⟩,(R u32 Z1200 32),Z2181,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z515,Z4109,Z515,Z515⟩,Z1479,Z2332,Z3589⟩,⟨(R u79 Z761 79),Z1766,(R u98 (R u82 Z2586 82) 98),Z3805⟩,⟨(R u82 Z1009 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2793,Z3924⟩⟩,⟨⟨⟨Z300,Z4040,Z300,Z300⟩,Z1245,(R Z2218 u111 111),Z3320⟩,⟨⟨(R u79 Z556 79),Z4127,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1513 32),Z2359,Z3633⟩,⟨(R u32 Z797 32),(R u40 (R u34 Z1810 34) 40),(R u123 Z2635 123),Z3847⟩,⟨Z1053,(R u40 Z2034 40),(R (R Z2911 u104 104) u128 128),Z3943⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4058,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u18 Z1297 18),Z2254,Z3427⟩,⟨⟨Z625,Z4145,Z625,Z625⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 Z2385 63),Z3704⟩,⟨(R u82 Z906 82),Z1872,Z2700,Z3879⟩,⟨(R u82 Z1113 82),Z2097,(R u123 Z2953 123),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),Z2112,(R u60 Z2966 60)⟩,⟨⟨Z374,Z4064,Z374,Z374⟩,(R u82 Z1322 82),(R Z2270 u124 124),Z3473⟩,⟨⟨(R Z639 u15 15),Z4152,(R Z639 u15 15),(R Z639 u15 15)⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2399 63),Z3722⟩,⟨(R u82 Z914 82),Z1886,(R (R Z2721 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4096,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1442 u96 96) u124 124),Z2309,Z3543⟩,⟨Z675,(R u98 Z1737 98),Z2513,Z3774⟩,⟨Z962,(R u98 Z1949 98),Z2762,Z3911⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4027,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,(R Z2193 u59 59),Z3223⟩,⟨⟨(R Z534 u15 15),Z4115,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1497 u95 95) u125 125),Z2339,Z3596⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1779,Z2610,Z3817⟩,⟨Z1026,(R u40 Z2016 40),Z2859,Z3930⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4045,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1256,Z2230,Z3328⟩,⟨⟨(R Z590 u28 28),Z4133,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1532,Z2365,Z3642⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2654,Z3860⟩,⟨(R Z1074 u69 69),Z2070,Z2932,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1141,(R u34 Z2119 34),(R u60 Z2977 60)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4082,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u82 Z1329 82),(R Z2275 u124 124),Z3493⟩,⟨⟨(R u79 Z648 79),Z4157,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u98 (R u65 Z1689 65) 98),(R u40 Z2450 40),Z3737⟩,⟨Z924,(R Z1903 u69 69),Z2732,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,Z2166,(R u60 Z3085 60)⟩,⟨⟨(R u65 Z452 65),Z4102,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1452,(R Z2324 u111 111),Z3566⟩,⟨Z706,(R u98 (R Z1745 u66 66) 98),Z2539,Z3789⟩,⟨(R u18 Z971 18),(R u40 Z1962 40),Z2776,Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4031,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1227,Z2200,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z544 79),Z4119,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u32 Z1501 32),Z2344,Z3615⟩,⟨Z790,Z1791,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z1038,(R u40 Z2020 40),(R u40 Z2878 40),Z3934⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4051,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1268,(R u60 Z2235 60),Z3337⟩,⟨⟨Z611,Z4137,Z611,Z611⟩,Z1536,Z2370,Z3661⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,(R u60 Z2665 60),Z3868⟩,⟨(R u18 Z1087 18),Z2083,(R (R Z2938 u59 59) u61 61),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z2998⟩,⟨⟨(R u1 Z420 1),Z4086,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1355,Z2281,Z3505⟩,⟨⟨(R u79 Z656 79),Z4162,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u34 Z1719 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3758⟩,⟨Z936,(R u34 Z1911 34),(R (R Z2748 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨Z139,Z4018,Z139,Z139⟩,(R u32 Z1196 32),Z2175,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3577⟩,⟨(R Z720 u80 80),Z1763,(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R u82 Z1000 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2783,Z3921⟩⟩,⟨⟨⟨Z288,Z4037,Z288,Z288⟩,Z1236,Z2211,Z3317⟩,⟨⟨(R u79 Z551 79),Z4124,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1507,Z2356,Z3619⟩,⟨(R u32 Z794 32),(R u40 (R u34 Z1800 34) 40),(R u123 Z2629 123),Z3837⟩,⟨Z1046,(R u40 Z2028 40),(R (R Z2907 u119 119) u128 128),Z3939⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4055,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1285,(R u60 Z2242 60),Z3384⟩,⟨⟨Z615,Z4142,Z615,Z615⟩,(R Z1548 u96 96),Z2376,Z3690⟩,⟨(R u82 Z901 82),Z1866,Z2692,Z3876⟩,⟨(R u82 Z1107 82),Z2091,Z2946,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R u98 Z2151 98),(R Z3017 u124 124)⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3536⟩,⟨(R Z669 u69 69),(R u98 Z1731 98),Z2488,Z3763⟩,⟨Z949,(R u98 Z1936 98),Z2755,Z3907⟩⟩,⟨⟨⟨Z174,Z4023,Z174,Z174⟩,(R u32 Z1202 32),Z2183,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z521,Z4110,Z521,Z521⟩,Z1481,Z2333,Z3591⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1768,(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z2794,Z3926⟩⟩,⟨⟨⟨Z303,Z4041,Z303,Z303⟩,Z1247,Z2223,Z3321⟩,⟨⟨(R u79 Z557 79),Z4128,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1514 32),Z2361,Z3635⟩,⟨(R Z799 u15 15),(R u40 (R u34 Z1811 34) 40),(R u123 Z2640 123),Z3849⟩,⟨Z1058,(R u40 Z2037 40),Z2912,Z3944⟩⟩,⟨⟨⟨Z353,Z4059,Z353,Z353⟩,(R u18 Z1306 18),Z2256,Z3428⟩,⟨⟨Z626,Z4146,Z626,Z626⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u63 Z2388 63),Z3706⟩,⟨(R u82 Z907 82),Z1874,Z2706,Z3880⟩,⟨(R u82 Z1114 82),Z2100,(R u123 Z2954 123),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
