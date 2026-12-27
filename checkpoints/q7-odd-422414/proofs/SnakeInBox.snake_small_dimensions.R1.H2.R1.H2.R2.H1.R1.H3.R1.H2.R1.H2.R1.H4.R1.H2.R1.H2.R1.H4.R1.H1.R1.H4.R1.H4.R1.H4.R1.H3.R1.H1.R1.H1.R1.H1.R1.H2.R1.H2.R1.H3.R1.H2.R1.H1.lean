import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2578003 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677728814) (lf 90119) (lf 90119)) (lf 25841409253391) (lf 114912656949392) (lf 3277077)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 31339772698647) (lf 66526963769429) (lf 3211591)) (node (lf 120409073901723) (lf 21475328056) (lf 8634112179769926238370) (lf 3424627)) (node (lf 819750800968704162) (lf 99739700883462732043010058) (lf 202317119488048) (lf 102265050841116))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 401455) (lf 981902380739748034) (lf 3260709)) (node (node (lf 17044108140563) (lf 983136) (lf 17044108140563) (lf 17044108140563)) (lf 3825655861) (lf 12765570287955625000986) (lf 3342675)) (node (lf 1288081172555022350) (lf 1679555) (lf 1612345848116297798) (lf 3441023)) (node (lf 15637815465) (lf 1679437) (lf 133605831098546) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 13825065027) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 14832836821) (lf 3522863)) (node (lf 100066162573463) (lf 33539064487979) (lf 53332555702301) (lf 3440993)) (node (lf 352291) (lf 98531217821732469624815622) (lf 8121032745) (lf 119856431841296)) (node (lf 129204361732267) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 12214255651))) (node (node (node (lf 87420906365067) (lf 16241942642) (lf 87420906365067) (lf 87420906365067)) (lf 7852171315) (lf 119311441649815) (lf 3522875)) (node (lf 32437673615379) (lf 103366643761306) (lf 6376087583) (lf 3441003)) (node (lf 1876141) (lf 14564270279) (lf 129758144315562) (lf 13087473688)) (node (lf 7315234859) (lf 1712209) (lf 3285391) (lf 1335397)))) (node (node (node (node (lf 1597579) (lf 128654538260526) (lf 1597579) (lf 1597579)) (lf 1360112928808026126) (lf 63228026200147) (lf 3391773)) (node (node (lf 1812127763) (lf 14630518874) (lf 1812127763) (lf 1812127763)) (lf 1396146674501730326) (lf 66526963769369) (lf 3195211)) (node (lf 981886983818403978) (lf 1597507) (lf 827491) (lf 3309941)) (node (lf 1384489) (lf 129206509478091) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 5033385995) (lf 12482797626) (lf 5033385995) (lf 5033385995)) (lf 3288670225) (lf 1744981) (lf 3211559)) (node (node (lf 47832447000599) (lf 15705350250) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 121510733439131) (lf 3473751)) (node (lf 10671546511) (lf 1745101) (lf 127008828350631) (lf 83572547584016)) (node (lf 32438747504683) (lf 6241787981) (lf 66528305913909) (lf 113260301500446))) (node (node (node (lf 25839664226315) (lf 14630469699) (lf 25839664226315) (lf 25839664226315)) (lf 92487031301390908245950482) (lf 1761367) (lf 3391797)) (node (lf 1253401) (lf 11584825526706189451290) (lf 14832853197) (lf 3539297)) (node (lf 1400995) (lf 127008023109831) (lf 1925227) (lf 126453501706256)) (node (lf 102816082649227) (lf 43435743043599) (lf 2007229) (lf 1597475))) (node (node (node (lf 113810124972175) (lf 119860592590926) (lf 113810124972175) (lf 113810124972175)) (lf 4094074901) (lf 118761685926038) (lf 3375425)) (node (lf 50031738740763) (lf 4094124085) (lf 53332555800657) (lf 3244397)) (node (lf 56628003282983) (lf 15638077641) (lf 7315742765) (lf 10201333784)) (node (lf 4094009357) (lf 5436465225) (lf 3350935) (lf 15704809578)))) (node (node (node (node (lf 2617368583) (lf 12214362166) (lf 2617368583) (lf 2617368583)) (lf 96768768688270) (lf 63228026183699) (lf 3408159)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 119311374647448) (lf 3359055)) (node (lf 10478164998020038606860) (lf 811075) (lf 1876195) (lf 3424633)) (node (lf 3288670217) (lf 129206375243915) (lf 1666395090623021106) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 119859250413626) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 6241853525) (lf 3195179)) (node (node (lf 30238650327047) (lf 1876088) (lf 30238650327047) (lf 30238650327047)) (lf 3825541145) (lf 120960977617050) (lf 3391835)) (node (lf 10671595665) (lf 47834058006599) (lf 127008761233574) (lf 10939924496)) (node (lf 58827831894059) (lf 14027432139) (lf 16443662517) (lf 10604027934))) (node (node (node (lf 43433863553039) (lf 1876035) (lf 43433863553039) (lf 43433863553039)) (lf 133603213615283) (lf 48934106488855) (lf 3473719)) (node (lf 10330573028832560988168) (lf 1414162721943142426) (lf 14832738461) (lf 3359079)) (node (lf 10773348927599370633250) (lf 1646665) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 6862972516324592599178) (lf 12322848423038629232654) (lf 16443482301) (lf 13825761358))) (node (node (node (lf 113811198697611) (lf 126457662455886) (lf 113811198697611) (lf 113811198697611)) (lf 12685058227) (lf 1777753) (lf 3522881)) (node (lf 87421711769739) (lf 4094009373) (lf 1585320401457315920) (lf 3375473)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 1067481769849749676) (lf 128653061865496)) (node (lf 15906218155) (lf 6510223437) (lf 3547567) (lf 1335416)))) (node (node (node (node (lf 4765048839) (lf 119858981978166) (lf 4765048839) (lf 4765048839)) (lf 3288719405) (lf 120410953392339) (lf 3522847)) (node (node (lf 117108525703317) (lf 1876064) (lf 117108525703317) (lf 117108525703317)) (lf 828762948696850582) (lf 51133398278219) (lf 3490127)) (node (lf 1302559) (lf 1859779) (lf 1892455) (lf 3416479)) (node (lf 11879653543) (lf 129207314768011) (lf 133605898215603) (lf 10469965852))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 14564368595) (lf 3408175)) (node (node (lf 100615985504407) (lf 133056611369066) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 53332555817045) (lf 3293533)) (node (lf 10604445840) (lf 56630151012359) (lf 7047274537) (lf 9664225296)) (node (lf 90068884478223274941366282) (lf 15906513101) (lf 66528305946681) (lf 133051511095326))) (node (node (node (lf 43432789794823) (lf 15436636262) (lf 43432789794823) (lf 43432789794823)) (lf 1089973376486105250) (lf 12617996333166656798742) (lf 3359035)) (node (lf 17044376608787) (lf 102816351084699) (lf 6510338127) (lf 3309929)) (node (lf 1417385) (lf 5973352521) (lf 130307900334283) (lf 95667712540696)) (node (lf 8633913991695749628042) (lf 936862535504150670) (lf 3187075) (lf 14631067738))) (node (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 16443220149) (lf 66526963769431) (lf 3227973)) (node (lf 120407060603019) (lf 12685107357) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 100617059377319) (lf 58829979639883) (lf 7047094321) (lf 10469269532)) (node (lf 12684992653) (lf 114912858316945) (lf 3244303) (lf 13087653934))))) (node (node (node (node (node (lf 155655) (lf 11677769774) (lf 155655) (lf 155655)) (lf 1360113478899417126) (lf 1728595) (lf 3211543)) (node (node (lf 7674638247921714299016) (lf 128657222615126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 30239992635415) (lf 53332287332377) (lf 3293511)) (node (lf 120409073868939) (lf 21475328048) (lf 8929260084949279064226) (lf 3539315)) (node (lf 1035923583082487970) (lf 99740291179273090748661770) (lf 1990771) (lf 10469531676))) (node (node (node (lf 2885804043) (lf 128655075131446) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 1089988771796639938) (lf 3309861)) (node (node (lf 17044108140551) (lf 15435874405) (lf 17044108140551) (lf 17044108140551)) (lf 3825655849) (lf 12765570287955624935450) (lf 3359063)) (node (lf 10551960965571011592206) (lf 1745091) (lf 1612345848116297766) (lf 3473791)) (node (lf 15637881001) (lf 5436448843) (lf 2007157) (lf 102265185058846))) (node (node (node (lf 918828892453732493) (lf 13826023502) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225610002451) (lf 16443449557) (lf 3162419)) (node (lf 117658348617879) (lf 33539064487963) (lf 12839352759550854397980) (lf 3473761)) (node (lf 417827) (lf 118211393167559) (lf 108807751456828358694338600) (lf 9664462864)) (node (lf 102815948431499) (lf 1695823) (lf 1693419987324829752) (lf 12215148598))) (node (node (node (lf 96216999387275) (lf 983107) (lf 96216999387275) (lf 96216999387275)) (lf 4094107701) (lf 118211661586583) (lf 3277117)) (node (lf 50029859659795) (lf 846779546229620890) (lf 6376054863) (lf 3457387)) (node (lf 1876149) (lf 15638012103) (lf 129207784521898) (lf 113259898847256)) (node (lf 4094042157) (lf 53331750412365) (lf 3293443) (lf 15435874339)))) (node (node (node (node (lf 13020446858) (lf 133052584837166) (lf 13020446858) (lf 13020446858)) (lf 792729753094504590) (lf 63228026216531) (lf 3490077)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 103972048106303450790821912) (lf 3244363)) (node (lf 1286173) (lf 581699) (lf 860261) (lf 3342709)) (node (lf 3288670247) (lf 113813212455051) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 10403029131) (lf 13087752250) (lf 10403029131) (lf 10403029131)) (lf 401449) (lf 5973385299) (lf 3309863)) (node (node (lf 30238650327059) (lf 16241279077) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136281) (lf 120410684874907) (lf 3490135)) (node (lf 87421577519247) (lf 1876181) (lf 127558852821190) (lf 85771570872336)) (node (lf 58827026571307) (lf 7315529805) (lf 13724904574675183108148) (lf 117658348077086))) (node (node (node (lf 25839664226311) (lf 14631329882) (lf 25839664226311) (lf 25839664226311)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 3359031)) (node (lf 48932092846103) (lf 1414163272303001642) (lf 121510733389981) (lf 3162467)) (node (lf 1466531) (lf 963883583378350274) (lf 59930565173323) (lf 128652524994576)) (node (lf 129205167055019) (lf 12322848423588720623686) (lf 1941725) (lf 1335363))) (node (node (node (lf 113811198713999) (lf 13825212494) (lf 113811198713999) (lf 113811198713999)) (lf 7852236853) (lf 972895731106496662) (lf 3440961)) (node (lf 50031738707987) (lf 4094124077) (lf 12986944728738600517712) (lf 3309933)) (node (lf 56628540153895) (lf 14027399305) (lf 13429720636300764741676) (lf 10201374744)) (node (lf 7315365933) (lf 6510223439) (lf 3449251) (lf 16241279011)))) (node (node (node (node (lf 4764852231) (lf 13087719478) (lf 4764852231) (lf 4764852231)) (lf 96768768655502) (lf 102157552558725185994768402) (lf 3440927)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 828762948696850582) (lf 119311374549144) (lf 3408207)) (node (lf 12684861595) (lf 1630403) (lf 1908965) (lf 3449251)) (node (lf 7046832169) (lf 129207314800843) (lf 134706483716307) (lf 126454307012636))) (node (node (node (lf 11476787339) (lf 12483035194) (lf 11476787339) (lf 11476787339)) (lf 97318323159184) (lf 7852466261) (lf 3244331)) (node (node (lf 47830836371463) (lf 128658296356966) (lf 47830836371463) (lf 47830836371463)) (lf 8120639529) (lf 120960977551514) (lf 3473755)) (node (lf 10671562897) (lf 56630151028807) (lf 1908841) (lf 95667175669776)) (node (lf 58827026554891) (lf 14832738507) (lf 1103514964915290292) (lf 15369224222))) (node (node (node (lf 25840603750411) (lf 1597541) (lf 25840603750411) (lf 25840603750411)) (lf 133603213631667) (lf 12617996333166656897094) (lf 3506487)) (node (lf 10268893333) (lf 103916399648939) (lf 995415378645057692) (lf 3424615)) (node (lf 1384611) (lf 5436416071) (lf 1630362445917470762) (lf 86871619387416)) (node (lf 8633913991695816810658) (lf 114912858300559) (lf 134156258083004) (lf 14362001443))) (node (node (node (lf 113811198828687) (lf 128656685744206) (lf 113811198828687) (lf 113811198828687)) (lf 12148170901) (lf 53332287348821) (lf 3547567)) (node (lf 102815008792731) (lf 11658617006051033448476) (lf 1585320401323098192) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 7315726417) (lf 133051108442136)) (node (lf 12685025453) (lf 6510223433) (lf 3383707) (lf 100067235512366)))) (node (node (node (node (lf 92919001391241) (lf 12214599734) (lf 92919001391241) (lf 92919001391241)) (lf 3288719401) (lf 133605092925651) (lf 3178789)) (node (node (lf 116560313385109) (lf 15435874400) (lf 116560313385109) (lf 116560313385109)) (lf 101167352037526) (lf 51133398212635) (lf 3539279)) (node (lf 17044242358287) (lf 630857) (lf 57731273482311) (lf 3359103)) (node (lf 12416524455) (lf 8043708269824413548682) (lf 134156727894226) (lf 10603487262))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 32439150206995) (lf 14832804051) (lf 3440943)) (node (node (lf 118208171548823) (lf 15704457322) (lf 118208171548823) (lf 118208171548823)) (lf 101717107875993) (lf 53332555817037) (lf 3342685)) (node (lf 10470228112) (lf 56630687883271) (lf 66527500755017) (lf 13087408144)) (node (lf 90068884532266470469812234) (lf 14027432077) (lf 66527500640313) (lf 10604183582))) (node (node (node (lf 43433863667727) (lf 15704342595) (lf 43433863667727) (lf 43433863667727)) (lf 1482805) (lf 12617996332616565440534) (lf 3391803)) (node (lf 32437673631771) (lf 846779546229620890) (lf 6510338079) (lf 3342697)) (node (lf 1482921) (lf 7047094345) (lf 129207851638955) (lf 100065759117336)) (node (lf 1417261) (lf 114363102478478) (lf 3195139) (lf 786467))) (node (node (node (lf 44533509398543) (lf 14362083414) (lf 44533509398543) (lf 44533509398543)) (lf 16443154581) (lf 53332287348761) (lf 3293509)) (node (lf 120409073885339) (lf 12685058205) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 127005338443943) (lf 50033081278475) (lf 202317388120144) (lf 10940022812)) (node (lf 1433647) (lf 114912858284177) (lf 3326223) (lf 113261375242286))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417102) (lf 50033618231379) (lf 3490073)) (node (node (lf 1812111379) (lf 133055269191766) (lf 1812111379) (lf 1812111379)) (lf 1396146674501828646) (lf 66526963769417) (lf 3342663)) (node (lf 837756402579759242) (lf 21475295280) (lf 8929278099347788546210) (lf 3178869)) (node (lf 1035927981128999074) (lf 99740291233316286277107722) (lf 64329148555315) (lf 13087506460))) (node (node (node (lf 5033287691) (lf 133053121708086) (lf 5033287691) (lf 5033287691)) (lf 3288702993) (lf 1089990970819895490) (lf 3326245)) (node (node (lf 30238650343447) (lf 15436914790) (lf 30238650343447) (lf 30238650343447)) (lf 3825655833) (lf 12765570287405265141786) (lf 3408215)) (node (lf 10671579287) (lf 1679561) (lf 1612345848116068390) (lf 3506559)) (node (lf 15637749897) (lf 6241755211) (lf 66528306159701) (lf 10603749406))) (node (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 63225878437907) (lf 16443482325) (lf 3277107)) (node (lf 117659959230615) (lf 33539064422427) (lf 14832853205) (lf 3490145)) (node (lf 811043) (lf 127007486189767) (lf 128108541542568) (lf 9664503824)) (node (lf 129205167038635) (lf 44535523139599) (lf 2007277) (lf 12482723875))) (node (node (node (lf 113809185431691) (lf 1597560) (lf 113809185431691) (lf 113809185431691)) (lf 3825639445) (lf 118761685926086) (lf 3309885)) (node (lf 32437673615371) (lf 102816283967642) (lf 6376054815) (lf 3539307)) (node (lf 1026919682631073954) (lf 13490512009) (lf 1941613) (lf 117657945423896)) (node (lf 3288702989) (lf 5436465229) (lf 3318163) (lf 15436374118)))) (node (node (node (node (lf 1006706695) (lf 11677925422) (lf 1006706695) (lf 1006706695)) (lf 96768768688294) (lf 50033618214931) (lf 3522845)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 101717107957911) (lf 119311441764505) (lf 3293515)) (node (lf 33537051025421) (lf 614467) (lf 893029) (lf 3252619)) (node (lf 3825541159) (lf 129207314784459) (lf 1666395641519816754) (lf 10469769244))) (node (node (node (lf 11476770955) (lf 113262180548666) (lf 11476770955) (lf 11476770955)) (lf 401425) (lf 6241820755) (lf 3326247)) (node (node (lf 47830836371475) (lf 16242221170) (lf 47830836371475) (lf 47830836371475)) (lf 3825639449) (lf 120960977617098) (lf 3211609)) (node (lf 87421510402190) (lf 1026937276964864194) (lf 127558852821158) (lf 86871082516496)) (node (lf 58827831877675) (lf 5436448781) (lf 13724918087123332661300) (lf 119857371365406))) (node (node (node (lf 25840603766799) (lf 786499) (lf 25840603766799) (lf 25840603766799)) (lf 102816619602099) (lf 52232775721031) (lf 3408183)) (node (lf 48932092846101) (lf 1414163272303001626) (lf 14832853149) (lf 3309923)) (node (lf 1859747) (lf 1035941177416278210) (lf 59930564976683) (lf 133050571571216)) (node (lf 129204361715851) (lf 12322848423588720623630) (lf 1941693) (lf 1597603))) (node (node (node (lf 96217938911371) (lf 13825253454) (lf 96217938911371) (lf 96217938911371)) (lf 93091568025198314593337364) (lf 118761685827734) (lf 3473729)) (node (lf 50031738707979) (lf 4094124061) (lf 1585320401457348696) (lf 3342701)) (node (lf 56628540203047) (lf 15638143177) (lf 15906726093) (lf 15369175064)) (node (lf 11879686315) (lf 53331750412305) (lf 3482023) (lf 16241680498)))) (node (node (node (node (lf 2617434119) (lf 113261912113206) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 102158438002440724053245970) (lf 3473695)) (node (node (lf 46732801122323) (lf 14630715482) (lf 46732801122323) (lf 46732801122323)) (lf 101167352135846) (lf 119311240331416) (lf 3440975)) (node (lf 14832345243) (lf 1663171) (lf 1941733) (lf 3187075)) (node (lf 7046897705) (lf 120410416439435) (lf 134706483716275) (lf 128653330300956))) (node (node (node (lf 13624270987) (lf 12483076154) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 5973385237) (lf 3309867)) (node (node (lf 47832447049751) (lf 133056342933606) (lf 47832447049751) (lf 47832447049751)) (lf 8120639513) (lf 120410617757850) (lf 3490139)) (node (lf 10537345169) (lf 56630687899719) (lf 8121032807) (lf 100065222246416)) (node (lf 58827831861259) (lf 15906480331) (lf 66528306077785) (lf 126454441230366))) (node (node (node (lf 43432789794827) (lf 1876163) (lf 43432789794827) (lf 43432789794827)) (lf 837769598330101922) (lf 12617996333166656897046) (lf 3522871)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 6510338139) (lf 3457383)) (node (lf 1417379) (lf 5973286983) (lf 1630362445917274154) (lf 10200834072)) (node (lf 8633859947400709554314) (lf 113813078204559) (lf 3129438) (lf 14362632278))) (node (node (node (lf 783713206245908618) (lf 133054732320846) (lf 783713206245908618) (lf 783713206245908618)) (lf 16443154611) (lf 66526426882133) (lf 3178821)) (node (lf 120407194837147) (lf 12685107381) (lf 1859683) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 50033081294923) (lf 7315726385) (lf 10201530392)) (node (lf 11879686285) (lf 53331750363153) (lf 3162383) (lf 102266258800686)))) (node (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 3288719401) (lf 133605361361107) (lf 3195173)) (node (node (lf 116560313417877) (lf 15704342624) (lf 116560313417877) (lf 116560313417877)) (lf 100617260679318) (lf 50033349713947) (lf 3162451)) (node (lf 1288081172555055126) (lf 11953940565911115726914) (lf 57731273482279) (lf 3383707)) (node (lf 15637749927) (lf 8634004080183119200394) (lf 134156727894194) (lf 10940039198))) (node (node (node (lf 7453250302387237781643) (lf 133053390143546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878454323) (lf 16443416787) (lf 3457327)) (node (node (lf 118209782161559) (lf 16241328242) (lf 118209782161559) (lf 118209782161559)) (lf 101716906541208) (lf 53332555816989) (lf 3318163)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 66527500754985) (lf 113259361976336)) (node (lf 102816082665643) (lf 15906611405) (lf 1693419988130267224) (lf 11677319203))) (node (node (node (lf 81605370651179753903570950) (lf 15705071722) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3825639475) (lf 119311441748167) (lf 3473723)) (node (lf 50029859676187) (lf 103366643826858) (lf 6376087639) (lf 3359083)) (node (lf 1876137) (lf 7047159881) (lf 129758144512202) (lf 102264782405656)) (node (lf 3288703019) (lf 114363102445710) (lf 3227907) (lf 1335392))) (node (node (node (lf 10035389090457605750796) (lf 14362124374) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1499191) (lf 66526426882121) (lf 3342661)) (node (lf 102815008776331) (lf 12684992669) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 127005875314855) (lf 58829174300683) (lf 202317388120112) (lf 95667980976156)) (node (lf 26941189349391) (lf 114912791199888) (lf 3457297) (lf 117659421818926))))) (node (node (node (node (node (lf 1335435) (lf 126455514972206) (lf 1335435) (lf 1335435)) (lf 1360113478899384334) (lf 63227757764691) (lf 3277083)) (node (node (lf 5570207763) (lf 14362280022) (lf 5570207763) (lf 5570207763)) (lf 1396146674501828630) (lf 53332287234073) (lf 3162443)) (node (lf 981871590655615114) (lf 175925887434800) (lf 1876069) (lf 3277173)) (node (lf 1035927981531652258) (lf 120410416455883) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 2885902347) (lf 12214796342) (lf 2885902347) (lf 2885902347)) (lf 401453) (lf 1089990970954113218) (lf 3162407)) (node (node (lf 47830836387863) (lf 15704342629) (lf 47830836387863) (lf 47830836387863)) (lf 8120639543) (lf 121510733439179) (lf 3424599)) (node (lf 10671579279) (lf 1745097) (lf 1612345298024710182) (lf 3539327)) (node (lf 1400875) (lf 7315497035) (lf 66528306159669) (lf 13087522846))) (node (node (node (lf 17043571204107) (lf 14362894422) (lf 17043571204107) (lf 17043571204107)) (lf 92484965266054652776169490) (lf 9003002018649834406036) (lf 3309875)) (node (lf 117659959279767) (lf 32439015923739) (lf 121510733455517) (lf 3514795)) (node (lf 1368227) (lf 127008023060679) (lf 128108407095464) (lf 15369109520)) (node (lf 129204227498123) (lf 44535523106831) (lf 2007261) (lf 12483584058))) (node (node (node (lf 96217938927759) (lf 117661569302606) (lf 96217938927759) (lf 96217938927759)) (lf 7852204085) (lf 972895731106496662) (lf 3350935)) (node (lf 50029859659787) (lf 1548349) (lf 6375989279) (lf 3178861)) (node (lf 1368103) (lf 14564335817) (lf 7315742797) (lf 119856968712216)) (node (lf 7315267629) (lf 53331750412361) (lf 3326211) (lf 15704342563)))) (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 63227757748243) (lf 3359007)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 101717107859607) (lf 119311441666201) (lf 3342667)) (node (lf 10478164998020038606868) (lf 680003) (lf 958565) (lf 3375481)) (node (lf 3825606697) (lf 120410282221707) (lf 1666395641519685682) (lf 10469810204))) (node (node (node (lf 13624254603) (lf 117660227125306) (lf 13624254603) (lf 13624254603)) (lf 97318524526737) (lf 7852433491) (lf 3162411)) (node (node (lf 47832446984211) (lf 983141) (lf 47832446984211) (lf 47832446984211)) (lf 8120639541) (lf 990912328639266970) (lf 3359067)) (node (lf 10671595673) (lf 1630279) (lf 127558852591782) (lf 9663963152)) (node (lf 32438747488267) (lf 7315628109) (lf 16443662549) (lf 10603986974))) (node (node (node (lf 43432789811215) (lf 1597536) (lf 43432789811215) (lf 43432789811215)) (lf 133602945179827) (lf 52232775720983) (lf 3424567)) (node (lf 10330573028832560988180) (lf 1414163272302936090) (lf 14832803997) (lf 3342691)) (node (lf 368681) (lf 1035945575462789314) (lf 58830516477995) (lf 9664659472)) (node (lf 129205167022219) (lf 12322848423588720590862) (lf 1810621) (lf 13825064995))) (node (node (node (lf 113810124955787) (lf 15369617486) (lf 113810124955787) (lf 113810124955787)) (lf 12416622771) (lf 118211594469526) (lf 3506497)) (node (lf 85232590831888008332066826) (lf 4094074909) (lf 1585320401457348688) (lf 3285391)) (node (lf 56628003266567) (lf 15638012041) (lf 15906726061) (lf 126454038577176)) (node (lf 12684992683) (lf 5436465169) (lf 3514795) (lf 983075)))) (node (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 102158438020455122562727954) (lf 3490079)) (node (node (lf 10182981059645284720658) (lf 827488) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101167352135830) (lf 1794139) (lf 3457359)) (node (lf 8117414155484147122316) (lf 1728707) (lf 2007269) (lf 3219847)) (node (lf 7046766601) (lf 129206509461643) (lf 134706483585203) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 15369453626) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 7852499029) (lf 3359023)) (node (node (lf 84023517546404981246148614) (lf 15436021862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 94300641405253634983526424) (lf 1810525) (lf 3244381)) (node (lf 10604478608) (lf 56630687948871) (lf 7047274569) (lf 102264245534736)) (node (lf 90067113590792198824411146) (lf 14832771277) (lf 66528306077753) (lf 128653464518686))) (node (node (node (lf 25840603750407) (lf 15435874371) (lf 25840603750407) (lf 25840603750407)) (lf 1089971177462849698) (lf 12617969311018801217558) (lf 3211577)) (node (lf 1269787) (lf 103916399583387) (lf 6510338135) (lf 3539303)) (node (lf 1482915) (lf 7047028807) (lf 1630361895557480490) (lf 10939990040)) (node (lf 8633913990596238000266) (lf 114363102478534) (lf 3162371) (lf 14630469667))) (node (node (node (lf 927828394321764490) (lf 13825409102) (lf 927828394321764490) (lf 927828394321764490)) (lf 12685090997) (lf 53332287348809) (lf 3195205)) (node (lf 102814874558603) (lf 12685107373) (lf 63229100089443) (lf 3482023)) (node (lf 88859811120682653817520134) (lf 58829174317131) (lf 7315529777) (lf 86871887822876)) (node (lf 15906250925) (lf 6510223377) (lf 3211535) (lf 11677491246)))) (node (node (node (node (lf 1138699) (lf 15369420854) (lf 1138699) (lf 1138699)) (lf 3288719377) (lf 133605361377491) (lf 3227941)) (node (node (lf 1237015) (lf 16241279072) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 12765570287955625001034) (lf 3293523)) (node (lf 1288081172555055118) (lf 1646787) (lf 56631493189671) (lf 3408255)) (node (lf 12416589993) (lf 8634058123378647646346) (lf 134156727763122) (lf 95668115193886))) (node (node (node (lf 1155085) (lf 12483231802) (lf 1155085) (lf 1155085)) (lf 32439284424723) (lf 14295916693) (lf 3506479)) (node (lf 118209782210711) (lf 1531963) (lf 53332555767837) (lf 3375457)) (node (lf 319523) (lf 98531217785703672605851654) (lf 8121032777) (lf 117657408552976)) (node (lf 96218878664843) (lf 14832738445) (lf 1693419988130267192) (lf 11678277678))) (node (node (node (lf 81605370723237347941498886) (lf 16241279043) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094074931) (lf 119311441748119) (lf 3506491)) (node (lf 50031738724379) (lf 103366643826842) (lf 6376087631) (lf 3391851)) (node (lf 1482925) (lf 14027399367) (lf 129758144512170) (lf 10201096216)) (node (lf 4094009387) (lf 113813011087502) (lf 3260675) (lf 1876003))) (node (node (node (lf 10035389090457605750792) (lf 15369683030) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 31339772796951) (lf 66526426882073) (lf 3162439)) (node (lf 120407194820747) (lf 4094107697) (lf 133606435250403) (lf 3391859)) (node (lf 127005875364007) (lf 58829979607051) (lf 202317387923504) (lf 100066027552796)) (node (lf 26941189316623) (lf 114912791167120) (lf 3490065) (lf 119858445107246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200245fc41f08c9 0x15aa460c7430446 0x88439948c38a1a 0x79c2b548c5845a) (w 0xf2a463c57b0b02 0x231a464c3eb09b2 0x1482463c57b0a1a 0x11a2465c30b0622)) (q (w 0x148a466c2970b2e 0xcb2467c13f028a 0xf741c488d186ce 0xf841ed48d387be) (w 0xf7c1af83da91ab 0x23661cb800a91af 0x81246dc8c50b01 0x201c3a488dd809a))) (q (q (w 0x18dc36885210f6a 0x23142c086f10be6 0x238638e86d091bf 0x19a4471c71d0c1d) (w 0x3a4182811d11cb 0x223c3da883909aa 0x18ea473c5bb0a6a 0x149c10186d30e26)) (q (w 0x22dc413880d02da 0x14d4473889a91d3 0xfe446f88c511d2 0x7340e783db07c2) (w 0x2f405d800b0066 0x15840d38349065e 0x27c2e384ad09ea 0xe242ae859308d2)))) (q (q (q (w 0x145c2d78343065a 0x4ea46fc4710b8a 0x26c1ed811707f2 0x2c0198037005a) (w 0x23a629a88a091cf 0x12243b748eb9136 0x19a2477c53511db 0x239c2b048f18e3a)) (q (w 0x3a408e48f38712 0x1eec41f84d511eb 0xcc03a48f7912a 0x23ee1fc83da91f3) (w 0xc1447ec5f10ce1 0x22dc476889a91ff 0xc142f7866e91db 0x73400549018c2e))) (q (q (w 0xcb446f88f29207 0x171c2e285170686 0x237e2d885af0b92 0x19ac479c7130e21) (w 0x164c46c855c920b 0x11c446f8465120f 0x8b418248df8b8a 0x242e07488329213)) (q (w 0x164c23283670929 0x16bc2e2855d07ae 0x243e27f852a921b 0x1582486c8d91219) (w 0xcb400583890066 0x234e232848f11a6 0x234a488c48f0659 0x16bc2e28517120e))))) (q (q (q (q (w 0x241e38e863691a7 0x244e38887130d81 0x136c278491589e2 0x14d41168580922f) (w 0x1bcc48b87b50e5a 0x14d42de49198d82 0x234e469890c9237 0x484486c8e30d7d)) (q (w 0x1e7a48fc917123b 0x245c2c0806b0442 0x17ac36086f31232 0x246629a891b0e22) (w 0x17bc490c7250ba9 0x484492c6171247 0x17cc38d85d4924f 0x1c3a495c70f1253))) (q (q (w 0xad42e0492d8e3a 0x24c638e86be925f 0x1c6a499c90d122d 0x24d62ea86bf0e3a) (w 0x2384387493789e2 0x14d448d85211273 0x24f638e86589277 0x1cb249fc3f70e91)) (q (w 0x240c406494187ee 0x17ac369852702da 0x209c26a85d50e42 0x188a481c93b112a) (w 0x250e0a8867b0d7a 0x24ac2e04945863a 0x252626a82a7128f 0x2082481c5a31205)))) (q (q (q (w 0x240c45b888f1292 0x15841a4832f0b46 0x12b42e2855d09ea 0xd0c19683890b8e) (w 0x17b436a49038a2e 0xa5a4a5c5271293 0x7040c1494d8336 0xa7414b819b02ca)) (q (w 0x24ce499811c929f 0x240c4a780bd11cd 0x17142b083490b92 0xd0c19683890b8e) (w 0x24ec44d48e78a2e 0x164c2ca88e71142 0xcb41c4855d09ea 0x234c19783490686))) (q (q (w 0x17142d1851711be 0x157a469c5b10b5e 0x246a46fc149029a 0x237c46c48e79256) (w 0x18da481c5c50aba 0x24b432548f191e2 0x474074882e925b 0x17ac2b08613039e)) (q (w 0x1eac00586d3072e 0x59c04f80b90a46 0xa7c3b28295052e 0x237c48d85bf0912) (w 0x24ee27a892b0a6a 0x16fa4a7c3930959 0x205a4a8c2a71256 0x21e426a89511276)))))) (q (q (q (q (q (w 0x16544408535129e 0x21ec48184ff0b26 0x171c2d188d3110e 0x15722cac5c511be) (w 0x1654469c3150632 0x122448b45958b8a 0xf5c3b887b707c2 0x240e23180bd017e)) (q (w 0x2c0c1806d1231 0xf5c23683e108e2 0x66c292832f07be 0x146414e829702ce) (w 0x114090493b8a6a 0x118c05f83df0f6e 0x183c368893b013e 0xa5a307c85d0fd2))) (q (q (w 0x240c2df893b853e 0x183c2f986bf0e1e 0xda42a3460f8a6a 0x14c429583d702fa) (w 0x145c30788b30692 0x183e44e88bb0b46 0xda4481c19d0a8d 0xd24298852b07ae)) (q (w 0x183c4a8882292a7 0x22ec29a85a30b42 0x145c44189531166 0x183e2ca889d09aa) (w 0x125405d83e11231 0xf7c1eb847106ce 0x208a48cc46508de 0xa9c2348771017a)))) (q (q (q (w 0x246c2df84710912 0x12e427649518a6a 0x231c1f9831d0902 0x1b2c2ec86750dce) (w 0x1b04379852109fa 0x1c442f985eb0da2 0xcb41d089510e1e 0x165c48c832f0686)) (q (w 0x160c2d184d50c1e 0x217442d87e70b5e 0x22ec29a889d114e 0x145c44189531166) (w 0x107c256460f8b2a 0x171c30788910de7 0x2a307c5951106 0xd400548c7872a))) (q (q (w 0x254e1d888d09233 0x119448c895587ba 0x22cc49589509233 0x224426a89190692) (w 0x16bc2d18517118e 0x227445d885d0fd2 0x254630785951106 0xcb44abc38b0015)) (q (w 0x1fa44ab49598686 0x1c74378495790ba 0x17542c0871b12b7 0x8b4459895d8a6a) (w 0xfec1b4874b0a56 0xcb401a83dd07c2 0x13544ac8957073e 0x183c4a8841f1122))))) (q (q (q (q (w 0x21743f485af0a2e 0x1654441889d1176 0x2ec48f87b68c1f 0xf841b384d5092a) (w 0xf7c1eb8891008a 0x11c404f8919095a 0x164c1a4846508de 0x2274441860f0a02)) (q (w 0x145c2ca87e910ba 0x20222cac5af0b8e 0x14bc0b3817f040e 0x22cc15385331046) (w 0x1c4448d85c10b7a 0x1b042f985eb0c6e 0x183e11684f10d7e 0x18de1fc83fb0659))) (q (q (w 0x1141f0860f0e96 0x168c28b83df07ae 0x76c0a8460f90ba 0x17940be862302ca) (w 0xc74411867b0536 0xa7c15382af0a7e 0x101404f88b3032a 0x116448d85c10b7a)) (q (w 0x17ac351871108a6 0x13c435f86c10be6 0xf841af832d0742 0x1fa43f385a30a2e) (w 0x11e4453885d10b6 0xcb22f2c32f09ae 0x22cc01f83450782 0x1c442fe891b00fa)))) (q (q (q (w 0x1b0436185eb0bda 0x168c28b822d09e2 0x24d448b45fd90ba 0x17f43a580690f6e) (w 0x17f602284d708f2 0xfdc3a580650015 0x183c2f283db0bfa 0x171c2e284ad1122)) (q (w 0x21743f485b10b5e 0x227426b88bb08f2 0x4d43b845e58b2a 0x12f415a874b0f2a) (w 0x13c427685c107ee 0x24a42d186bf0e1e 0x227426b88bb08f2 0x1fa446388910b2a))) (q (q (w 0x24da2f2c5e510ba 0x1afc27845fd87c2 0xf6c35183e10be6 0xcbc01884530e23) (w 0x2c1ca860f0966 0x135c2f284030842 0x217445d889d08f2 0x11242d785c70fd2)) (q (w 0x235c1a745e58b2a 0x157401984ff07be 0x112400583970ac2 0x18662f886188c1f) (w 0x187c463c70d0dd1 0x19e248cc1510ad6 0x15ae18e856b118e 0x8522ffc6c70bfd))))))) (q (q (q (q (q (q (w 0x5b410148c78396 0x25461708832923f 0xb724abc9070de1 0x183c2ca495984a6) (w 0x16562f285c511be 0xf7a307c2210609 0xcbc1ee48df865e 0xc04176878a92bf)) (q (w 0x1794469859492c3 0xfdc27845958b8a 0x135426b88788bcb 0x21ec26e888892c7) (w 0x3a408f496392c6 0x25564aa83de92cb 0xf7c4b3c0310965 0x68c14a4969872a))) (q (q (w 0x236a4b5c17d0a5e 0x136c3d648db8a6a 0x13843d7496d89aa 0x8124b6c96d1112) (w 0x1e7c3d1896f8362 0x20fc23c893692e3 0x16024b9c82f1066 0xc1427889758b76)) (q (w 0x25de33486bf0de2 0x223a4bcc14b0015 0x190a4bdc8790692 0x92430d86438e2a) (w 0x2fc096497d82a2 0x2606153828492ff 0x260e1af836708d9 0x15ec368c95b0da1)))) (q (q (q (w 0x261e49e8668930b 0x26262f6863d040d 0x14b24c5c1210c2a 0x2394090498d82fe) (w 0x1f5400548e58606 0x1cc40a498f908e 0x1b400549918fe6 0x264e3f988130f86)) (q (w 0x19bc4cac6c70d89 0x266637b8696932f 0x18fc34cc6c70d31 0x17ae2f5864e9337) (w 0x1eb2327c90d09dd 0x1c74357499d89ba 0x197a4cfc6bf0d5f 0x1c6432d49a18bde))) (q (q (w 0x26864d086b49347 0x1f6642587d90015 0x26963ee884f0015 0x1f1e41587c70015) (w 0x54430086ef0c41 0x17a433e4097812e 0xf5a300c625063a 0x1c842ea49a78692)) (q (w 0x13241c384b28e43 0x244624689109353 0x19b24d5c5ed0c79 0x1bc43549899312) (w 0x1bc00549ad934a 0x211c3ea8867135f 0x21ea4d8c9ad09ae 0x26c44d9c4d909c6))))) (q (q (q (q (w 0x26941ca803c9363 0x135c40049b590d6 0x139443349b78ffa 0x2408249b98f52) (w 0x139c27187aa9377 0xc5c25649b99372 0x1c7432549bd862a 0x270648285c0937f)) (q (w 0x19a24e1c8fd0605 0x271e14489c5937e 0xa244e4c5ef0ca5 0x1c4c35349cb8c2e) (w 0x1a8a4e6c6130d4f 0x17ac30946a38e3a 0x16042f886fa939f 0x272414546718ce2))) (q (q (w 0x24a433449c98c2e 0x2a4e9c30313a3 0x1c8a4eac8130f86 0x175431e89d78dee) (w 0x19024ecc2070c7b 0x1a9c34a46418be2 0x205c15388868d2b 0x27760bf829c93b7)) (q (w 0x209a4efc4c90659 0x278640d881708f2 0x185a4f1c6a30d7d 0x196416645ef8bde) (w 0xc0c30bc6690be6 0x279615388a08cb3 0x1c5c30e49e79036 0x84232bc1510cae)))) (q (q (q (w 0x178432249e980e6 0x5922f0c6210496 0xc723eac87f0faa 0x17a431249eb8cea) (w 0x9944a145e982a2 0x135c3d74625863a 0x145c2ce494389ca 0xf7a4f7c51113db)) (q (w 0xb724f8c4b508c6 0x13ba4f9c2df006e 0xcc17249f5926a 0x269426a87d893ef) (w 0x81c48386be93f3 0x27f64cb830293f7 0x27fe41984d7105d 0x280640081c91349))) (q (q (w 0x280e0a3814b0539 0x281608080fd0fb1 0x4b2503c1cb0419 0x282e07e8a0980da) (w 0x2836189831708dd 0xc1a507c1cb0ac1 0x4b2183c81b138e 0xdc0054a1180e6)) (q (w 0x285627f855e9427 0x1afc50bc71d0d21 0x286e38c86b09433 0xd0c1ee46a58d4a) (w 0x287e4cc8614943b 0xf741eb803500e9 0x288e189834e9443 0x28963fd84e70f3d)))))) (q (q (q (q (q (w 0x21e24cec99d0f55 0x26764ce84e509c2 0x14ba513c3950959 0x5fc10a4a2982fe) (w 0xf6c1a7803b1457 0x1e4a516c07107ba 0x20f2517c83905da 0x14c2518c79705da)) (q (w 0x1492519c3130632 0x28de3da8a358a6a 0x160251cc9010241 0x1ed429a8a370da2) (w 0x22bc32b82b6946f 0x1efc3fc800a856f 0x2834501800a8caf 0x210c3e8800a9407))) (q (q (w 0x21ec26d87aa8fa3 0x136c3da49439286 0x13dc3db4a3b9136 0x227251fc7b9147b) (w 0x136c44f8a4189ee 0x9cc04e4a3f947e 0x1ecc26d8898813b 0x1f7426d879c84e7)) (q (w 0x28de51b87ba8fbb 0x290e28885170b35 0x1c4522c1c90421 0x60e0a38182948f) (w 0x1bd2392c6c70e49 0x11e44064a498bda 0xca42004a4b8ffa 0x1c7436e4a4d864e)))) (q (q (q (w 0x293e10f83048dbb 0x262610f89890609 0x1bf2380c7130e01 0x17c438146fd8e3a) (w 0xc4c18b84668e07 0x29460b6898888cf 0x294e37f87190c99 0xb7a52ac3e107b9)) (q (w 0xc0252bc26f04ee 0x185c1804a598cd2 0xb940f781d48c2f 0x137c4444a5b85be) (w 0x1c542eb4a5d90d6 0x544002861b14bf 0x298e0d581b314c3 0x1702532c5330b7d))) (q (q (w 0x1c6437f4a678b4a 0x24b649682848dff 0x149a534c1b10411 0x19a41814a6b82ce) (w 0x29be15388ba94db 0x814538c8f10605 0x17642eb800494e7 0xf6c1af8a228baf)) (q (w 0x17cc52c45d987be 0x75a52cc2890c96 0x1c6431c4a7583da 0xa9c3ba4a778cb6) (w 0x261c1674a79854a 0x20fc0d8880c94f7 0x29fe15387f294fb 0x2a0644f84d910e9))))) (q (q (q (q (w 0x2a0e40d84d91029 0x2a1645084d910ed 0x297426a84d910d1 0x2a1e12082d094bb) (w 0x4b22f8c5f10cc1 0x14442814661813e 0x17b43284503829a 0xdc01c85629513)) (q (w 0x2a361c983de9517 0x2a3e01980350ac5 0x2a4643584d710cd 0x2a4e4d989630726) (w 0x160254ac2a70609 0x170a54bc3f70446 0x256c3484a998a6a 0x17b62f6866c8d23))) (q (q (w 0x256e26c84db0f51 0x256c43584e70f5d 0x2a6e4b6839312b7 0x84230bc2ed0c2d) (w 0x17b437a4a9d8396 0x1da254fc3050bdb 0x1e82550c75309b6 0x2192551c81b09b6)) (q (w 0x9042c84aa5854e 0x277e26289de954f 0x13644214aa9895a 0x26cc5484aab909e) (w 0x269426d87a69523 0xa1a3eec7dd0016 0x1e7a556c301138a 0x277a557c80109b6)))) (q (q (q (w 0x136c3db4ab18686 0x1bdc3714ab3913a 0x7bc0f982108dc7 0x2ade0cc8210956b) (w 0xb32544ca890da9 0x1c6436f4ab98482 0x269426c87d08dbf 0x2af62f882ca9577)) (q (w 0x12ca4abc9570409 0x26bc5414abf93be 0x20ca3e1c8130f86 0xb924d7c82d09b2) (w 0x13544194ac18202 0x13544474ac39062 0x13544484ac59136 0xc5c25a4ac7913a))) (q (q (w 0x13644384ac9862a 0xa9c5424acb9136 0x1a7638a869c959b 0x1c543434acf8cea) (w 0x2b4603986568d0f 0x296a569c3930969 0xa2252dc2e50292 0x1a8c3784ad582ce)) (q (w 0x2b661a1846c95af 0x1b4a56dc41f0969 0x25340c146d38e26 0x25361a483de8e27) (w 0xcb256ec03107b5 0x260c2348adf8882 0x1cc1ed4ae1876e 0x1954381859095c7)))))))) (q (q (q (q (q (q (q (w 0x11a2381c28b09ee 0xecc2584ae586c2 0x2ba60af823295cf 0xaf2575c2350539) (w 0x26fc3784aed82b2 0x1604368852495df 0x2bce0e6821495e3 0x15fa57ac6e30aa9)) (q (w 0x1cc1ef495792ae 0x2be60cd818295ef 0x2a57dc7130539 0x19d23abc7610eae) (w 0x19d618e800514be 0x297e11b823f14c1 0x16720a9c1530015 0x94c14e4afd89ea))) (q (q (w 0x2c0612982e495ff 0x90445a816d1015 0x17cc32582870512 0x1ffa2f9c3050cd2) (w 0x1402581c7fd09ba 0x136444e45018a22 0x13644004b0590e6 0x27f42764b078ff6)) (q (w 0x1be636386f893fb 0x166a584c41f08d1 0xbb432c4b0b888a 0x2c361c983d68cb3) (w 0xc12572cae508dd 0x1cd2587c287138a 0x542588c7f3009a 0x243427645e18bc2)))) (q (q (q (w 0x2b9c25a490d823a 0x1394053811c95cf 0x2c5612985a09627 0x184258bc5290a05) (w 0x24d42764b198e32 0x2c7650d871e9637 0x19d258fc5d5093e 0x14ba1bac37506f6)) (q (w 0x166a1bdc36906be 0xe41ce4b2189fe 0x16ca591c4b1095a 0xc022cbc2750b2e) (w 0x40416f45b39382 0x155c16385909383 0x1ac658c86b0964b 0x101620684050ce9))) (q (q (w 0x2c661bc80dd0945 0x472491c9230d69 0x24542e14b2781b6 0x12ca48ac5350912) (w 0xf6c01b8b29876e 0x2cae1ca80710422 0xc5419684190735 0x2cbe1a4846e965b)) (q (w 0x2b7255bcab70429 0x267c2764add8072 0x199c347499f8942 0x2cc600283830bce) (w 0x170a599c2530fe9 0x15b42ae4b35856a 0xf7259cc389166f 0x24ac2e14b3b80d2))))) (q (q (q (q (w 0x2cfe29a82b5167b 0x23ea362c6f90d89 0x94c2ce46f9870e 0x54421986009683) (w 0x2d0e11a859e8c03 0x2d162788a190795 0x1fd25a1c5a31685 0x249408e4b4785be)) (q (w 0x2d260278926924b 0x15ea4e7c9cf050d 0x12f458d4b4b87d6 0x2d3e0e78b00969b) (w 0x13b25a8c3e709e1 0xfac2784b538912 0x1c6c38e86bf16ab 0x3a4492471b8baa))) (q (q (w 0x175439286aa8e3b 0x17525abc4590e4b 0x1c743fa471f8e3e 0xbe43be4b598f3e) (w 0x19f633e831c96b7 0x2d663cf84e116b1 0x12ec59889230949 0x199c3508415133e)) (q (w 0x28c05080050bce 0x11a4246875916b2 0x10a42a487bd0fee 0x1e7c07484d50892) (w 0x27c5ac4b5d8fea 0xad448a4b5996ba 0x11a41f0848d0eb2 0x2d6403780bf07b6)))) (q (q (q (w 0x7c40383c309aa 0x17544eb86d496b3 0x1d6236ac5350a42 0x122423489d7817a) (w 0x2c4008b5908e2 0x20342d7859f04a6 0x2d662c187f90f7e 0x14d429089390b85)) (q (w 0x24c43254939900e 0x24c6037812c8c97 0xaac237832f1271 0x30403783de9273) (w 0x1d6449c84610016 0x1fe43df8471091a 0x16bc2cd84f50fe6 0x1c8e39185d49273))) (q (q (w 0x1b544034b5d8dee 0x119419784d50dab 0x2d861f084ee96bf 0x166c27a893916bd) (w 0x1ffc5ac880d0b5e 0x26164c285209273 0x24e44004b598a6a 0x2d7e05a81209273)) (q (w 0x14d42bd8b5d0de9 0xd3c1eb83e1101a 0x15943fc89391606 0x137c38d4939900e) (w 0x2c0e23284711002 0x2612368c6d10a41 0x1aaa5b1c53507d6 0x2d45ab46ab8d8e)))))) (q (q (q (q (q (w 0x166c27a8b6296af 0x2d8e2b283370b5e 0x1ff25b2c1cf12f1 0x2c0c400880d16c6) (w 0x24e43fd87f9069a 0x1c9a49cc8070ffe 0x2c0e2ea82d10be2 0x24e649c84c50959)) (q (w 0x1c7a5b1c8e7100d 0x16bc2cd4b678e32 0x24e649c855916d3 0x1c9c32ac6730ca9) (w 0x13aa5b5c5d5050e 0x13fc5b44b6d926a 0xd3423249399272 0x2dc61f584ee96df))) (q (q (w 0x15fa1a7c34f07ad 0x2d940e84b7387d6 0x15b41964b758066 0x1fe4402893916ef) (w 0x2de61fb84ee9273 0x1bd437b86c309dd 0x2b5c2294b7b8af6 0x2b5e1f583370af6)) (q (w 0x1bd437b86c309e1 0xd3c1f08b7d8af6 0x1ff45258ad70ff6 0x14d42b6832d0836) (w 0x15943fc8805101a 0x135440389390806 0x23643fd4b7f9002 0x2034525853515ae)))) (q (q (q (w 0x135420185650f7e 0xed4196841b0ffa 0x201c49c88050ff2 0x4725bfc80116fe) (w 0xd3c3fd4b81816a 0x2034525853515ae 0xcb426b83b50772 0x1ffc20f841d0ffa)) (q (w 0x1fe4402880116fe 0x201c49c84030aca 0x2b5e29a8b7a869f 0xa6a5bdc5350a41) (w 0x1a9c22a4b7f833e 0x5f42964b838d82 0x284e50984b2970b 0x27d233cc6790639))) (q (q (w 0x284c2b14b8787d6 0x107419683b5077a 0x2e2635f84ec9427 0x2e2e0be8b6504a9) (w 0x2e363fc880516ed 0x14ac00583970695 0x5640f885470ac6 0x14b41278180971f)) (q (w 0x14b25c8c54702ca 0x2e2e0ad84ff1716 0x1c425c9c34b0a55 0x14c4197845316ea) (w 0x13fc2b18b8b033a 0x1c4627f8b9111b2 0xcbc37b86a908a5 0x6742bd85310dea))))) (q (q (q (q (w 0xfac5c985330a8e 0x16745c787110ff6 0x106c21e87fd1496 0x1fe440287bf171a) (w 0x13fc49c84030aca 0x14c2354c4d5069e 0x284a37ac52b1206 0x1efc35487ff09fe)) (q (w 0x20141a789390ff2 0x196e5b3865a869f 0x9e416f46a9859e 0xd3e1a7880084f3) (w 0x11aa37bc0e905a1 0x11c458d4711865e 0x236607484a28f7f 0x119423780bd0929))) (q (q (w 0x19ee33d831c9207 0xc0249cc38d0959 0x79c2b54a13856a 0x2d9e48985bc83cf) (w 0x3a406e8b5b0fe9 0x2b3e567831c96b7 0x12d235ac6c70d69 0x2d7434b4b758206)) (q (w 0x2d7605a82868d2f 0xb3204cc099088d 0x1a420044478cb6 0x2e2e58d88008cb7) (w 0x157c2ae803b0735 0x29fc15a89d6971b 0x2e3e25b89f493af 0x2c762ea8b1d0941)))) (q (q (q (w 0xcdc1e54b9181be 0x2e5619b88c89727 0x11925cbc5330b79 0x13c08f4b998692) (w 0x2e7619783ce9737 0x140a5cfc2a50609 0xc4c58b45038632 0x14060a68500962f)) (q (w 0x60212cc14b04b1 0x51c0c34181828e 0x108618b8420830f 0xd2a282c14d0a09) (w 0x52c12b434b8626 0x109618b842484af 0x74a0e8c14903a1 0x5240eb41d38292))) (q (q (w 0x7560a481d483af 0x108a1cdc3150735 0xc5c2134423862e 0x6160a38184884f) (w 0x9521a6c3130699 0x5240ec414b8296 0x95618a839e83b3 0xe721cfc5150ae1)) (q (w 0xc544a9439d862a 0x151628985448ae3 0x2b422a3c5130a8d 0x52453a495380de) (w 0x165e28b859694eb 0x16aa0dcc1410371 0xc2c1a045ab8a1e 0xe1618683848683))))))) (q (q (q (q (q (q (w 0xe021c1c30d0705 0x5040dd4381861a 0x150e28585428377 0x92a2d6c50f0b59) (w 0x50c124424b8286 0x91e0a182468493 0x105a0b9c13f02e5 0xc3c2094417861e)) (q (w 0x105618784148827 0x5da0dbc141036d 0x4fc0ba4177827e 0xcfe185833e82eb) (w 0x13ea19ec30b0679 0x51427c44fb828a 0x13f60a284fc89f3 0x2a8a568c9b11285))) (q (q (w 0x138447a47c38f86 0x2bce0368af291eb 0x25f25d0c4db12c9 0x1fbc15b497d8286) (w 0x2b865068ae0856f 0x28b2598c30d1661 0x5045314a2d8012 0xdd6186837494c7)) (q (w 0x10125a2c4d91689 0x136c4994405861e 0x267e26a899e9267 0x122f1c5e30009) (w 0x176c00245e78bce 0x17762ee80048bb7 0x542002c5df0009 0x18740a845df8c36)))) (q (q (q (w 0x187630f81508c37 0x54230fc62102a1 0x192413641518c46 0xc7633b831c84db) (w 0x18222eac7270ba9 0x1c6413646098e32 0x1816363860484db 0x1832305c6c70c15)) (q (w 0x1c54365460d8ce6 0x188e38a867e8c43 0x189a2fac7150be9 0x1c5431746278e2a) (w 0x18c638b86308c5f 0x176a324c7170d11 0x1c5c30d45db8e2e 0xc7638b831c8c37))) (q (q (w 0x18722eec70d0bb9 0x1c3433c461d8e1a 0x1637780048ce7 0x1a0a30fc6ef0c3d) (w 0x1af434646778d7a 0x19fe35e869e8cf3 0x178a341c6bd0d71 0x1af433d45e38d7a)) (q (w 0x17ee33385fa8cf7 0x179a316c6670c59 0x51c00545e78cce 0x55e0ab800a828f) (w 0x2a0a6c14d0015 0x524005413d827a 0x5560aa800a8293 0x2a333c7cb0015))))) (q (q (q (q (w 0x1e7400546898fc2 0x1a7e3f2800a8d1b 0x2a35cc7ed0015 0x1fc400546bd8ef6) (w 0x1b2e3f4800a8d8f 0x592005c7310015 0x1f340b24007800e 0x13ee18884fa82cb)) (q (w 0x13f227cc31109f1 0x142427d44fd8622 0x13e628484f889f7 0x140227ec50909f9) (w 0x144428246ef8632 0x165e21e85968a0b 0x4f20a6c3190299 0xc24333413d8f92))) (q (q (w 0x1a2642986888ccf 0xe7a0b2c85502c9 0x1e9c346470d8772 0x1a7e42c869e8d1b) (w 0x1af235cc8610d71 0x219436346bd8f0a 0x1b2e42e86ca8d8f 0x2e02005c73b0015)) (q (w 0x13945ab471589ca 0x1c664ff89728e2f 0x129422d811b07a1 0x1c8c50d86a71332) (w 0x2e4a393c71f0e42 0x1c4bc473186f2 0x1e1617683008ef7 0x7523cec379163d)))) (q (q (q (w 0x17b42bf47cb806e 0x1f362f186468bdb 0x2c2a3f0c1670535 0x10f42d047e58876) (w 0x47c3cf47e98b3a 0x1fc601a82548fdb 0xc1242ac3dd07ae 0x248c58c497393a2)) (q (w 0x2c7e2f386ce9617 0xc0a34bc6970799 0x64c2f44b578bda 0xc1448285c29703) (w 0x1a862f386a0920b 0x25f25c9c0070cad 0x8d457e4ba38566 0x24ee11a893a95fb))) (q (q (w 0x35c5d2c4030961 0x2ea64e88300974f 0x1b625d5c11d0f3d 0x2b41ba4bad8cf6) (w 0x2ec601a8656975f 0x195a5d9c1010965 0x2ed625684b10072 0x2b7432b4bb78832)) (q (w 0x2eee1768ba89773 0x195a5dec3950cad 0x1a1419f4bbf81fe 0x35c2594bc18bce) (w 0x2f1620184689787 0x2e4a338c6710609 0x2b3c20a4b93900a 0x2b3e0098340882b)))))) (q (q (q (q (q (w 0xcb25e3c0bb08d1 0x2625e4c4cf09a2 0x2b3a04cc5af0836 0xc741e683cb0d02) (w 0x25da5e5c48509d2 0x1df43ac8135118a 0x13bc27884bd0912 0x2f3e2018464979b)) (q (w 0x2f46464849f065e 0x2f325e9c18b02a1 0xfac4908929132a 0x10942324bcd901a) (w 0x2f5e05d846c97ab 0x2b3e1e68acf0795 0x16aa5ecc4ff0ab9 0x166a133c5c304ce))) (q (q (w 0x16f25edc5af0836 0x2f4236426784ce 0x2f7e1a3852e97bb 0xa6a5f0c5b10b39) (w 0x2e4c14f89d702fa 0xb9c17e82fb0602 0x2f962c9890297c7 0x2f9e1d483a50795)) (q (w 0xf2c012800f0bcd 0xacc0a84be9879e 0x91e13f824697d7 0x1ade33986b70985) (w 0x104a5f6ca4b0e35 0x2fbe2c6858b0126 0x195a5f8c3990cad 0xe125f9c4b301f2)))) (q (q (q (w 0x2fd61e783cb004a 0xe145fa80010681 0x19cc5e586810d16 0x13a42408485063a) (w 0x13045f9877c8003 0x200c2a48bf10002 0x12dc3ff84490fee 0x27c05d8baa8003)) (q (w 0x16442a78b02870b 0x1fd44928be9048a 0x195c5df81030f3e 0x35c1c2846d065e) (w 0xdcc25684b30806 0x1fdc401867d1796 0x11c422484b70f7a 0x1d642748481090a))) (q (q (w 0x1c042ea86190912 0x153e49086990e42 0x18c40a8823d036d 0x19dc01181dd0b1e) (w 0x100c2da85410d02 0x15fc1e68acf0aaa 0xebc1d28b230af6 0x4404854f0742)) (q (w 0xf0c3de88030ff2 0x1c0427484850892 0x1a6438f86df0e42 0x1c6c3918a491242) (w 0x1ffc25b8bed101a 0xebc0f34001979a 0x79e29a857b0b02 0x20343fb88030a92))))) (q (q (q (q (w 0x153e197846c847b 0x18c61d783a50aa1 0x15ec2c0856917a5 0x2fbc2d385b50a46) (w 0x18c433d89eb0d3a 0x411e880909ee 0x1b4c38086df1492 0x200c390871f0e46)) (q (w 0x2fb422487bd0fee 0x13a42408485179a 0x2ed2000c80d0e36 0x440547f5883e) (w 0x1ffc25b8bed0fea 0x17a436d4001979a 0x2eae1a384648db7 0x2ed6180899709d9))) (q (q (w 0x12ca000c001170d 0x2f360818bcb8732 0x14b204ec09d01a9 0x13b25e9c53106c6) (w 0xbb44fe4b839706 0x2f641d98b8c97d3 0x15945be4b8d89fe 0xb84138825697db)) (q (w 0x193c08e4bf185ca 0x16c4128859c97e7 0x2fe607b82e097ef 0xcdc2294bfb839e) (w 0xc9c1a38bd497fb 0x300604f8bc497ff 0x2002601c3730965 0xe7425940018002)))) (q (q (q (w 0x301e1298294980b 0xcb2604c5e90e15 0x6e2263c4cb098e 0x27aa265c61d0c66) (w 0x163a319cbf50d0e 0x2eb42a14bf5848a 0xa6c1378258975b 0xa7c1824c0b853a)) (q (w 0x11b40228b9c981b 0x10e42b84b9d825a 0x103c056845a8ae3 0x11041db88d0981f) (w 0x2cde1c68b3691a3 0x162a608c25705b9 0x14aa609c7210e02 0x100c5e34c158a66))) (q (q (w 0x26864d084a0982f 0xbee17d82fd1725 0x2e4e392840b17f9 0x2f425fec2c50aad) (w 0x4725e8ca170d5e 0xedc1964c19814a 0x2f0e25b8bc29837 0xb8260ec25305bd)) (q (w 0x10842cd4c1f8202 0x308e1a4852a9843 0x1fb2612c439129d 0xcb23f6c04512a6) (w 0x7c40e84c278712 0x30ae03283de9853 0x195a616c3e113e9 0x254c47c4c2f80ca))))))))) (q (q (q (q (q (q (q (q (w 0x27ac34383829863 0x164413085ac9867 0x2ac42564c358b16 0x269c5d883dc986f) (w 0x35c3f64bb18692 0x30ee362857e9873 0x195a61ec4c70965 0x5c19f4c3f872e)) (q (w 0x2db200bc45508a6 0x292c58d4b6d88e2 0x158c01983da9883 0x11046124c43872e) (w 0x45d887fa984b 0x2f546178a4c988b 0x1fec5b68c478692 0x200462283e10002))) (q (q (w 0x2db461f894c96db 0x195a5b6c0010ff6 0x43fd8c459886 0x24844ca8b610a06) (w 0x12ca5b0c80116da 0x15825b6c3931872 0x277c2e583fb1862 0x13bc364861916da)) (q (w 0xf844a688050ff2 0x43fd8393134e 0x201a5b6cb611002 0x31141f0856515ae) (w 0xe4c5b685030aba 0x1fec406880116c2 0x2ee42594ad78002 0x1fb446f4b618726)))) (q (q (q (w 0x12cc20180d708a6 0x31023f6c393129e 0x1bd246fc80115ae 0xd246118bb106d2) (w 0x244c2764ad7900a 0x1fec56b8c4096db 0x1fe428288010002 0x100c2374ad791be)) (q (w 0x1a041f8831c9863 0x15f40ee85529873 0x19ec0c681510ad2 0x16942d385c30a46) (w 0x2d8c29a83f307e2 0x13dc3de87f71006 0x1b4c494870f0de2 0x201c38f86df0e42))) (q (q (w 0x310618e868096c7 0x642778c390679 0x200c36a85350a46 0x1afc40380010fee) (w 0x121439086d31252 0x30e62248b1b0902 0x24a461c8a4b1711 0x202456b880709ee)) (q (w 0x202c406880111be 0x2b5e19384d291bf 0x2e26113822b0bd1 0x14f629e816b0a45) (w 0x311261cc37307b5 0x13fc48786f506d2 0x167a622c349100a 0x1e7c2d788f51666))))) (q (q (q (q (w 0xd9c04f80bf1206 0x2cce1a48b99165e 0x2d3a624c5330a5d 0xe5c1ed4c4b8206) (w 0x313e6178657189b 0x1fec5258c2d1761 0xe2447d4c2d8002 0x4840b8805e91f7)) (q (w 0x1e7c3f9801f0a4a 0x27c05e8657065e 0x31462348465178e 0x100c24f8c2f1871) (w 0x1ccc33e85fb18a2 0x27d41f083f707e2 0x201c29a87f71006 0x1ad42f784850902))) (q (q (w 0x1d6439086d31242 0x1fec2388a4b0912 0x1fd22fdcc2d0002 0x20143fc88bf1562) (w 0x1fd42fd87fe8feb 0x2e2c238880d1496 0x237c40080010ff6 0x1fd61c483d68bf7)) (q (w 0x164e5cc85931845 0xf7246fc8ff0d91 0x1fc61a489a70fe2 0x215247fc0b511e9) (w 0x9c40a54ab18686 0x2db65b685c29717 0x1c22616c2350b21 0x3a45a34c398cf6)))) (q (q (q (w 0x1fb25a3c0d716b6 0x1b2435f86190d46 0x2d841f0880109e2 0x43fd85fb096e) (w 0x2d6e0da85568fdb 0x1092628c3fb1189 0x30fc1ef4c538872 0x31561738302987f)) (q (w 0x315e27883e11761 0x315a62cc36d0de9 0x1fec40089290d7e 0x1fea62bc7fd0002) (w 0x13c41f08001189e 0x24a435f85e50e66 0x2d8c4064c4f9002 0x313c4044c5b9002))) (q (q (w 0x24a435f84f118b6 0x313e4058c571002 0xd245d88c47187d 0x12140f34c3f88e2) (w 0x24a4378880d09d2 0x200c2a48c3f100e 0x20043ff84b90fee 0x30fe00087fb0bf6)) (q (w 0x20141a48bff0de9 0x1b544064c4788e2 0x30d262bc80709ee 0x642918535179e) (w 0x19ec3118709067a 0x315c197835513d6 0x12e425d87f71006 0x43fe88010bf6)))))) (q (q (q (q (q (w 0x1c7c37f84f708e2 0x311c40387210da6 0x313c61f88090a0a 0x43fd87f90ffa) (w 0x14aa5e7c7ff1016 0x2d9c2784c3598b2 0x27ac311801696cf 0xcbc61783dc987f)) (q (w 0x179422983e10e66 0x248435f86ab09e2 0x200400087fb1252 0x1ffc4058bcf0816) (w 0x13c41f98c3e988f 0x24a449086bf0d56 0x30fe00087f71006 0x2f3c2248a4b188d))) (q (q (w 0xc432b4bcf9002 0xe4c2598c4787be 0x1fec1a485fb096e 0x311c4d44c4f8002) (w 0xda45db832d070e 0x313c2828c231762 0x12dc40287f90692 0x43fd8bcf0bf6)) (q (w 0x200452587ec9763 0x1fb65d887fd179e 0x195a623c2ed059d 0x12dc2018c4f944e) (w 0x43fd8bcf0bf6 0x14ac2d28b9698af 0x114c1d4832f187e 0x1afc38786ab09e2)))) (q (q (q (w 0x315c40689291242 0x1ff428c85fb1002 0x1fb43fc85051762 0x20045d88a4b1016) (w 0xf845f6855c8fdb 0x24da5cbcb610726 0x14d45cb880916c6 0x200400087fb101a)) (q (w 0x140c5e785fb096e 0x2d8e40587ed100e 0xe125cbc3b90659 0x1bec06b89830c32) (w 0x2cdc11e84b3065a 0x20143fc8b610726 0x8f600087fb096e 0x1b5419789690cad))) (q (q (w 0x1d6411e880909ee 0x292c2428489176e 0x1fec40584b7101a 0x140c4038bcf0002) (w 0x10c440084e90fda 0x17a211ec5fb16c6 0xed44d34385855e 0x25ac17d85d30772)) (q (w 0xca437a89030b32 0xbee1a48805064a 0x15941968c510afd 0x2f8c59985d30836) (w 0x1b0c47e86191492 0x1fc41f084f10d92 0x12dc40287f905f6 0x17ec3ff84bd0efa))))) (q (q (q (q (w 0x8f4622880d1002 0x1bd217dc0010ff6 0xda42c946d597ca 0x1b5419287f106ce) (w 0xd2440282fb0b5e 0x43fd823d188a 0x170c2bc830485f7 0x2654479866909e2)) (q (w 0x164e49087211252 0x203440082fb14fe 0x2dac11a8b4685f7 0x2f43cf87f3124a) (w 0x1d6404f80bb13ae 0xbec238848908da 0x200400087fb0692 0x2f6217dc80d0ffe))) (q (q (w 0xc9c32b834f072e 0x152427f85951842 0x99c2b98550869f 0x19ec310870909f6) (w 0x1b7c27883f313d6 0x1c7c24c899511e6 0x202461f89210e42 0xbec3fe8a4b069e)) (q (w 0x1fec3fb88030a32 0x12ec11e85830002 0x20042fd87ff0972 0x24ac13342fb901a) (w 0x13c41f9867b0e12 0x9ac2df434f926a 0x17a415783010dab 0x19a44bb82270456)))) (q (q (q (w 0x19f4390892911e6 0x12e425d84e9090a 0x201c29a834f0a6a 0x12ec25c880d05f6) (w 0x1ef43fb88030ffe 0x8f42c185fb1002 0x12dc20f8c4e85f7 0x1fec17d823d0bf6)) (q (w 0x2ee44d4434f8002 0x179461787328eb3 0xcb41a283dd126a 0x200440287f90eb2) (w 0x1d6600087fb05f6 0x12dc3ac841d189d 0x1fec17d823d0bf6 0x292c40085fd0002))) (q (q (w 0x16022fec34f1002 0xfdc2f287598d8a 0x1cce39988c50f7b 0x1be41968bbd11ad) (w 0x20143fc841d185e 0x203429a8733189e 0x8f42fd84b71002 0x201c00087fb05f6)) (q (w 0x20041a78a4b0bfa 0x8f620584548003 0xd2417dc91117ad 0x17ee2058452869f) (w 0x11922fec97905bd 0x92a37cc41f0686 0x30ec2f246438c86 0x1d64278473387ee))))))) (q (q (q (q (q (q (w 0x1fe60d385528fdb 0x16023fdc0df0941 0x279c2df48038a66 0x2062404c8a1100b) (w 0x3c407f877f169a 0xe5438d88149257 0x24ae49584b70966 0x2c6a4b4c5cf05c1)) (q (w 0x1dfa495c9d51256 0x1cd24ebc4bd05f2 0x17943bf8a4b8262 0x24a458d86bf097a) (w 0x4b2495c92b1032 0x205c07f839513e2 0x2a0c26a84d71032 0x27544958a7f8f86))) (q (q (w 0x99404380969257 0x63c0f280cd086a 0xc0c088810f0942 0x23f430686af0602) (w 0x25e17686c90d7e 0x2052066cc170941 0xf8456e860d87d6 0x12f4495809709de)) (q (w 0x3fc3bf880f1032 0x1f0406b80f101fa 0x29fe4ea8a7f103a 0x7941d684350c49) (w 0x446088810f031e 0x25da0f2c1a70409 0x209c1fb83ad9252 0x10d640d84d7043e)))) (q (q (q (w 0x2752312c2ed13a5 0x10d621a873500c2 0x206c27183ed126d 0x1cd44c8844913c2) (w 0x10d621a87f300ce 0x1d6a3f9c2b5104d 0x12245ce89918176 0x25dc4958a1708e2)) (q (w 0x1f0c21a8817104e 0x20541f6821f0062 0x18439a881b00de 0x72c172443593aa) (w 0x10d621a89928f87 0x26424c9c2ed0605 0x264641389e10912 0xf7a599c4ff0ac5))) (q (q (w 0x29fc40d4b478956 0x2d360e782e494ff 0x10d409689911255 0x2c6a21aca7f1036) (w 0xad45da492b8912 0x3942f349918912 0x86c2ef4a7f81c2 0x39c2f14b618432)) (q (w 0x12f45f44b6381c6 0xba41568300973b 0x86410d8150855b 0x2ed608084b49763) (w 0xb845dbc27105c9 0x207c00389d49773 0x2f3e15985e8977b 0x267a07dc0fb05c1))))) (q (q (q (q (w 0x10e42cd499f897a 0xbe41704bd78886 0x2f960e582e097c7 0xf7a5ebc4ff17ad) (w 0xee42b04bed80e2 0x61410a4c17865a 0x945984c21956e 0x2c5e2c18b16985f)) (q (w 0x29d61098a750429 0xf7261dc17b0a59 0xec412a4c3f80e6 0x12943528452988b) (w 0x313e07e89d48d4b 0x158c2af83b50735 0x314650c83cc8737 0x124624883270925))) (q (q (w 0x84a249cc3904cd 0x14d44824c5780d6 0x1944ea49058442 0x316e0bd820c98b3) (w 0x47a62ecadd13a9 0xcb262fc0dd09c2 0xc43ee4c61868a 0x12cc263813698c7)) (q (w 0x9cc3ee80650062 0xf541a1831312da 0x1f72263c94312b6 0x318c1ef4c65872a) (w 0x318e4ad89430692 0x1eec29a86d111b5 0x1f7401883df065e 0x260c20083b70966)))) (q (q (q (w 0x7ec4b6895b1286 0x1b463d783f700f2 0x131e1eb84c707b5 0x1002368c95b0da2) (w 0x269c63189831652 0x2ca64b6895b1286 0x2b8456e807507b5 0x1002570c4ad096a)) (q (w 0x310c2ae89830772 0x1f7428186d1147e 0x2ca451d8ae1083e 0x256c4a1827300f2) (w 0x2aa2368c1fb12da 0x25b43d3832d0832 0x256c63282731286 0x256c1fc83fb12da))) (q (q (w 0x256c03283da95c3 0x12c2570c7dd15c2 0x31945704b2993be 0x12ba570c95b12da) (w 0xf5c1ef88d10062 0xedc2004c67872a 0x31ae03887dc98d3 0x1f7419683b91885)) (q (w 0x15744a182730686 0x11921dcca9b12b6 0x30dc4a78b0d11a2 0xf7c01987dc929f) (w 0x106428185630772 0x9cc54d894f083e 0x253e4b6895b1286 0x1644173823513e5)))))) (q (q (q (q (q (w 0x1bc447e86fd0606 0x236c3dd4c378df6 0x236e3dc83e1186e 0x15a413081970c01) (w 0x1fc2798a970ace 0x1bc42a9858b0b22 0x1b7c37f85ff132a 0x6c431c863f120e)) (q (w 0x88c46d87a312e2 0x12cc19684b706a2 0x1c40188aaf1352 0xf7c1f080450fba) (w 0x1e6c4ad827307ae 0x1cb43d787b10f4a 0x10642018ab315c2 0x25b420f8a3f0f72))) (q (q (w 0x1e9c28c894f1286 0x65e30e868a80ff 0x159c2b4838104c2 0x155c2c5859102d2) (w 0x1b7437e82030aa6 0x98637d86f10c82 0x1cb2279c5650afd 0x1fc2318ae10da2)) (q (w 0x59c51b46019286 0xf845958215042e 0xc43008aaf15ba 0x277c19684b3006e) (w 0x1fc19783430fba 0x14643d3895b04e6 0x31944b689430832 0x1f7203fc96d12b6)))) (q (q (q (w 0x18064b6895b144e 0x11bc0b3832f15e1 0x2a8455180bd0536 0x242414f82b5054e) (w 0x8b42c086fb11fa 0x250c3dd83f70a6a 0x1fc570872d0f5e 0xdb40a68c2280ff)) (q (w 0x2e64633860113be 0x1ed41a487a704e6 0x25b44a1895b00fe 0x158437884f28c03) (w 0x81c28284f3920e 0x2abc0b38c230446 0xcc038837b06d2 0x1144d487dd065a))) (q (q (w 0x269c1ef8c6307c2 0x2b8439687a704e6 0x256c03f87b50692 0x250c3008419083e) (w 0x51c5e9468b92da 0xe1c1ca8505065a 0x107c20c868b1536 0x1e9c4b682730c02)) (q (w 0x250c4ad807f0f6a 0x13ce279820680ff 0x250c2328c670fb9 0x25b403f84db109e) (w 0x149a300c27312b6 0xe54554468b9512 0x213c4b682730fba 0x250c4ad86010686))))) (q (q (q (q (w 0x1f72300c07f09b6 0x1bf61ef86d192ce 0x1b5a46dc95b12da 0x1484176822d1386) (w 0x3e4419878d11d6 0xee451f84b30206 0xd2451d85030fba 0xfe43a188db065e)) (q (w 0x1064196841f12b6 0x9cc4b689430c02 0xee603f84db109e 0x256c1dc86d107b5) (w 0xd0c37e43b992da 0x25b44a1895b0772 0xee64b6895b18ca 0xee425384c712b5))) (q (q (w 0x28ea1fcc96d0c02 0x131e03f84db11d2 0x9840d885cf12a1 0x253c55984c70b02) (w 0x225c24b83c31476 0x107c44f84030fb6 0x230455783e10952 0x1f7400f83fb11f2)) (q (w 0xcb44ad84a711ae 0x9cc20c83b9076e 0xfe403f84db109e 0x9864a1896d0c02) (w 0xdec282816709e5 0x131e1b483e10a56 0x28ec4a78a3f04c1 0x107c46b88f9098e)))) (q (q (q (w 0x1344608343094e 0xcb41fd8743155e 0x180420c83b9076e 0x213c139896d1286) (w 0x1fc26d895b07f2 0x98463583de84c3 0xfe41db832d0686 0x180420c83b9094e)) (q (w 0x25b403f84db109e 0x1fe139894312b6 0x1fc03680731575 0x9ce53d830284c3) (w 0x85c32c43b985da 0x297407f8aba87f3 0xa9455644c780fe 0x27c3c682ed09e7))) (q (q (w 0x2ec3b480bf1506 0x2a4413084c7025a 0x19a4484460180fe 0xa941438659937e) (w 0x27c30081310e86 0x2ec3b480bf1506 0x2a4413084c7025a 0x171c258460180fe)) (q (w 0x90444f841f0b3e 0x2fc5418601046a 0x984263812d14ba 0x13ca300c07f1522) (w 0xb9417386d1846a 0x20cc50086fd85c2 0x2ec54187690c02 0x131c096809f017e)))))))) (q (q (q (q (q (q (q (w 0x98403f81fb1522 0x235c1dd84008c03 0x28041ca89b515c6 0xf0c0fd8133134a) (w 0x280417243bb8202 0x27c0fd84f3046a 0x40409683bb0ed2 0x1fc13086011066)) (q (w 0x85414882e48777 0x4b41dd84351402 0x20cc13081fb0202 0x1b4417243bb80fe) (w 0x2ec40d8a010ed2 0x7ec04f8125017e 0x3f44d244f380fe 0x13cc3eec12d0da3))) (q (q (w 0x20cc13083bb12c6 0x1f7403f43bb80fe 0x280417044f39066 0x9840fd84f3024a) (w 0x2c3a279c07f1066 0x7244bc47dd854a 0x13ca46dc2e105be 0xc121ddc3bb05ce)) (q (w 0x10ec60d44f3938e 0xd7c474c4b50966 0x3fc57b8ae31213 0x226403f89a5072a) (w 0x75a4a1c601109e 0x30840c2894f82b2 0x9d40a5495194ea 0x26924adc5a10b36)))) (q (q (q (w 0xdc4a8496781fe 0x23ac57849519842 0x2bdc108832f042e 0x2b7401c803707c2) (w 0x984300807f025a 0x4224b6c943158a 0x4224b8c94d0072 0xeec15f897112da)) (q (w 0x258c0b3807f025a 0x42613086011286 0x4b408480f11349 0xf72084c26100fe) (w 0x26d657b8971988a 0x271e10a803714e9 0x4b41dd82bf0212 0x25b2084c26100fe))) (q (q (w 0x2bcc57b81670692 0x250c4b186010072 0x424130807f025a 0x15c62b8846c8213) (w 0x4244d2496d87ba 0x9042d0889e8213 0x19a44df8287046a 0x118c28082a5060a)) (q (w 0x85c01d8af70692 0x213c109821515e6 0x206c05d8769013e 0x258c03f89a5017e) (w 0x18041dd81091286 0x1964144426184c2 0x27c0988743054a 0x2fc40d80bb0ed2))))) (q (q (q (q (w 0x4244a1896300fe 0x2962300c26102ce 0x27c32cc2ed054a 0x2fc40d80bb0ed2) (w 0x59c4b1807f0212 0x250c300878d04c2 0xd841a641098776 0x1682130c46f08d2)) (q (w 0x9d42d043bb883e 0x298213ac41f0b36 0x52c2d0460183be 0x2fc213ac41f04ea) (w 0x1f743b149438392 0xdc096809f0176 0x84c10a87d1042e 0x135c26c886700fe))) (q (q (w 0x2aac5944a018212 0x1b455d4a3794ba 0x2a0403f82411402 0x4044a187d09403) (w 0x136403f8a01105a 0x280613e8a5d0212 0x2aec01a803b0429 0x219c52e8a0115b6)) (q (w 0x280608484d709b2 0x131c5008aab028d 0x4c432c87869477 0xc1410b82108cb3) (w 0x12cc4df803b0cd2 0x4ec15284cd0512 0x1d8c04f8a0102ce 0x28ec036812d0176)))) (q (q (q (w 0x1fc26b8867098e 0x196452e810909b2 0x219c05d8763105a 0x1b4096809f09ae) (w 0x131c50081671476 0x196608484d900fe 0x1d8c32c81c90df9 0x1b4096809f0176)) (q (w 0x219c03f84c71476 0x196608484d709b2 0x131c4bf806d1405 0x1fc32c8a83017e) (w 0x42426b84d910ce 0x28060bf829a8cb3 0x296251dc87f11d1 0x118c25a4a3f94f2))) (q (q (w 0xe5457b8073025a 0x2bdc571835f1476 0x42426b8009072a 0x85251dc07f0cb2) (w 0x2bda52cc149028e 0x296253dc313062a 0x196453d80731476 0x3fc52c4a3b80fe)) (q (w 0x196453d80731476 0xe43ec4a3b80fe 0x1fc32c8073025a 0x2a2608484d51476) (w 0x42426a8a3b0fb1 0x35c11a83f89537 0x3c43c58a051062 0x4b454d80370422)))))) (q (q (q (q (q (w 0x28ec03f865900e6 0x28d21fcc10909aa 0x2254182866911c2 0x85c1fc8297053e) (w 0x854610821102ce 0x25ec1a48a9b006e 0x4b45448af7065e 0x28ec26b887900e6)) (q (w 0x1fc32c810909aa 0xd2401d8c2087f3 0x224a544c3dd07b6 0x1f7411a82410b42) (w 0x206405d8767013e 0x73428081c91062 0xec57b846314f6 0x1f6403980bf1842))) (q (q (w 0x21e41fc807f0cb2 0x42426b84d51476 0xa942794a9b842e 0xec10a816709e7) (w 0x85c54d834915ee 0x2ec3b3809f00e6 0xfe43ec80bf1032 0x135451d84d710f2)) (q (w 0x2a6e03f86590212 0x90427b868b0515 0x56c0a585a11126 0xd2423181850a02) (w 0x224457b832f12f6 0x20c40b381cd0076 0x2a6c52382130422 0x206404f8a7b00e6)))) (q (q (q (w 0x21e41fc87d9017e 0x42426a8a3b09ae 0x602084c07f0cb2 0xfe62958531033a) (w 0x22c1208b1f09f9 0x149c0d881af001e 0x80c1038289050a 0x19a448389bf11c2)) (q (w 0xb3a32cc16d060a 0x30a42ae468b94ee 0xdb42974a3b8ac6 0x2a6e1a4853094ef) (w 0x2c0a38a510d3e 0x1144a98ad1029a 0x294603f806900de 0x29cc17684cd0f11))) (q (q (w 0x12c41c988830362 0xf6a550c21f096a 0xcb2484c3df1212 0xd241fc4aa3868e) (w 0x2abe1c98562955b 0x252429384f70d96 0x53417682cd0cba 0x1642559c16d0482)) (q (w 0x2d1c2374ae18806 0xd24559869e95c7 0x9d435c8ae3065e 0x1f1c0a48a0313aa) (w 0x3fc5df86bd029a 0x283406b810101ea 0x66c12c82969567 0x2b8e605818302b6))))) (q (q (q (q (w 0x26ac578c2210405 0x135408487ff0cba 0x35c44881b1188e 0x197608484d50ffe) (w 0x15944c285351129 0x26162b1856109ea 0xcbc4bd816d0cba 0x112456e83df07c2)) (q (w 0x1e2c3ff8039006e 0x2acc26a883101e2 0x1fc07e8109024a 0x26161f0898495ef) (w 0xa6c11a829f0c2d 0x261432e8167053a 0x2b741ef832f12f6 0xe401b80d70892))) (q (q (w 0x3f441880f10f16 0x4945598af71032 0x27e426a807f0212 0x1fc08481251566) (w 0x19a411089928c2f 0x2bec11a82d1127a 0x1464078878d01ae 0x185c41988010362)) (q (w 0x49455989f901fa 0x200232ec07f0212 0x16fa4bdc1090442 0x168c45089e511d6) (w 0x8d4543889f0b3a 0x18ec4d188f305a2 0x206c0b682030c72 0x15240d885010cba)))) (q (q (q (w 0x20cc4008a0d01ae 0x49455989f901fa 0x185c4bd807f0212 0x2d6445045018a32) (w 0x158c2b084f50aca 0x2b741ef83e1065e 0xe401b8501113a 0x4240928ab313f2)) (q (w 0x2982280c61700fe 0x2b1230bc16f02d2 0x27e401c894d0a02 0x1fc08481251566) (w 0x197615a89048a03 0x177a4c2c5650ac1 0x310419e4a878c5e 0x42c09d4ab38616))) (q (q (w 0x13ce11084f295ef 0x25fc21a4b0f82da 0x163a58fc07f0a02 0xe544f84b2b8dfe) (w 0x190410149f18a02 0x5b404f84f2968f 0x13543b344f3963e 0x13543ff4b598ed2)) (q (w 0x2d6427988019002 0x1fc05d810913e2 0x195c587875689e7 0x42404f80bb09e6) (w 0xa12279cb1f00fe 0x13cc09646578482 0x2292279c50100fe 0x27c628885131846))))))) (q (q (q (q (q (q (w 0xfe458fc3950299 0x17ca5dfc349129a 0x2dd441c8221054a 0x208404f83df08c6) (w 0x2b6c05d876f100e 0x25fc5df869f072a 0x1fc279812d0212 0x8845cf45f38a02)) (q (w 0x155c37288fd100f 0xdcc37e8ac30362 0xf741d8834f16b2 0x13d401d809f13e2) (w 0xfe44fc8397158e 0xd2403f850112fe 0x2b144a683150212 0x20621a7c4f30be6))) (q (q (w 0x20024fcc81b09aa 0x15c459748018212 0xf744fc8801069e 0x17cc5628349129a) (w 0x14044bf84f313e2 0x25b4597434f80fe 0x2552279c349129a 0x80a22ec43908ba)) (q (w 0x1424530450191e2 0x136444c45718622 0xd8c23645f390de 0x8dc530436386da) (w 0x23c609987689003 0x884139496d8e86 0x2a624fcc1b105da 0x24b65428acd125a)))) (q (q (q (w 0xd3c03f84c70259 0x11c41a388be898f 0x168c22285c1065a 0x2b3414382350b3e) (w 0x27c2f98aab150a 0x2b9c25880bf1506 0x131c092834f14ba 0x1b8432a88f300fe)) (q (w 0x13d437785570dca 0xafc1b980bf04ea 0x2c140848b070362 0x2aec09284b50732) (w 0xd3c52e807f098e 0x1d8c26c87688dc3 0x28de2f98a368dcb 0x2b2c51b834707f1))) (q (q (w 0x1944371855709ee 0x14141208acd050e 0x2aac0d886e11502 0x2a0c04f8109160e) (w 0xe645828373017e 0x131c55d8125096a 0x1b861a78a5d00fe 0xec37086fd135d)) (q (w 0x49404f8a5d096a 0x1b9455d80bf1506 0xd3c03f84c70176 0x1b960b687028dc3) (w 0x141437283f91595 0xb840e786e5960a 0x2aac11a825704e2 0x49404f8109160e))))) (q (q (q (q (w 0x1fc55d80bf1506 0x2a0426384630806 0xd3c52e86e1083e 0xec2e784b284e3) (w 0x49413882e505be 0x2974263807f1576 0xe643724271869e 0x4245838aab0966)) (q (w 0x100c55d8125013e 0x9c44d7824108c6 0x2974370841f1502 0x1fc26380bf1506) (w 0x13dc5824125869e 0x172c1fc855d1596 0x193437f859109ea 0x27c0848acd050e))) (q (q (w 0x26bc12084630806 0x2a0c20f8a8104e2 0x129c03f84c7017e 0xd3c52e86e1024a) (w 0x1494238854e824b 0x19444a48535125a 0x5b45428acd050a 0x2a0c1208b071596)) (q (w 0x107c540810915c6 0x49403f812904c2 0x12ca138c9af14ba 0x2aec01a803312d2) (w 0x2974092807f024e 0xd1c236427184e2 0xd1c17d813a869f 0x28344ef84c9099a)))) (q (q (q (w 0x18413885f30252 0x297403f81270966 0x49e55d8125006a 0x9c60d382e714e5) (w 0x131e1a4814d0a61 0x1b1c4ea82a714a1 0x1bc0948a0d1406 0x49603f8125024e)) (q (w 0x2ac2093c49508d1 0xb7a2a7c3251306 0x26da2f9c2e504e2 0x15fa328c1250212) (w 0x97c4a246e1930a 0x10f413d809a8dcb 0xfc55085d3022e 0x3d409784cd0aca))) (q (q (w 0x17fc3c4855500fa 0x18fc17382ed0dbe 0x6c41028a730c72 0xfe1b983931106) (w 0x3d413dc4cd0965 0x29243708882887b 0x29cc33681a70362 0x10f43c482ed1326)) (q (w 0x2a4403f89ff007e 0x88c26b812512c6 0x2a4201fc3f70ca2 0x404423887f1212) (w 0x18e6092896300fe 0x2a4431c8395131d 0xb9231cc12512c6 0x18e401f46e192f2)))))) (q (q (q (w 0xfe0928ad109ae 0xf6c2b283e10afd 0x29244418a930ac2 0x29cc33681a70362) (w 0x49454882ed0606 0x242231cc6510442 0xb9237eca911526 0x19a411a890703ca)) (q (w 0x79611088070fba 0x10ec21182530be5 0x263c1ca8b750966 0x4b404f81e5102e) (w 0x88431c882f0202 0x4cc09887650f12 0x1fc01f873f00d2 0x194409289631522))) (q (q (w 0xe54484403f89ae 0x12ca2f9c98f03cb 0x18e65ba84230876 0x3fc4c74703872a) (w 0x49403f84d712c6 0x49437e8962900f 0x258c2f98a908dfb 0x211c01f8045100e)) (w 0xfe09284d710fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(2,14794586003383372562438),(3,1026919682631073931),(5,9664806928),(11,6937391252185562137352696987500616),(31,794719),(63,1294431),(75,58654213787730314096133783631901728794),(76,73450361081876885873598617),(78,534854176828931903333271257224),(102,7018248577946078808968689353449498),(125,986391685037899933),(132,1433695),(136,25942769225122153660684405521167855167062856146970),(146,1761375),(147,7933054830278253674646),(158,1130531),(163,13020487818),(164,13020520586),(165,102266796671155),(166,1859722),(168,14905419600110310195234),(169,13020504202),(170,13020536970),(171,13020602506),(178,107214464712872),(185,10846928735012546469894),(186,10847144907794660253702),(187,10847144912192706764806),(192,100067236446375),(193,126455515512999),(194,126456052383911),(195,126456052433063),(203,12212194965348715659298),(219,10994520702001000833034),(220,10994736874783114616842),(221,10994736881380184383498),(232,837765199746654346),(233,1053944579064430763),(234,1053937981860438154),(235,1053944578930204810),(236,1053944579064422538),(242,68916852324289933571375243),(243,61146942240142593863819813062277922882),(286,103367400751576146292432918),(291,92484965279565451658190866),(292,11289920813158069854226),(293,11289920815357093109778),(298,1053962173263995018),(299,133053122248883),(300,133053390684339),(304,1035946125889749142),(307,113652751966364216383438932),(310,126034796609696959604080660),(312,851274341038809102),(313,270248416456818714),(314,8966135553749580988598),(316,1103484725191131290),(317,120410080518298),(342,175925820301337),(347,36269877760486248263516184),(381,68916704736828746720600217),(387,55009666837574546872385558),(398,14499591248083033849922),(414,12027664488512367419398),(415,12027736546106405347334),(416,12027736550504451858438),(421,117661570236615),(422,126457663258823),(423,1040450275608436886),(433,128107534688406),(442,2028466290842674116885172300431366),(445,127007620407462),(448,12175256455500821782538),(449,12175328513094859710474),(450,123617129618052972596756514),(461,8670987648019868237962),(462,1053955576194228362),(463,130307833036972),(470,544988887534665776),(476,265738769112735770),(477,1094498968963571890),(508,1040455772025569454),(514,2028466291749516060052333485178886),(521,12470404365078758055954),(522,2312442308819152052944432278290450),(523,12470512453668838203410),(528,119861130461395),(529,133055269994707),(530,133055538430163),(531,133055538446547),(538,12215115830),(542,120410080534685),(547,423371354281492506),(558,68916778573351785158164622),(563,118761685803158),(584,14564376728),(585,62476170255734852596722090179832643650),(611,1040449725315465354),(613,2150183021712667094620374800023562),(633,8523422700980246069390),(636,194620672491619),(637,194621209362531),(638,194621209395299),(640,1445681871819456550),(641,16242229475),(642,133056612294850),(670,13208413748962376736809),(673,13282196222757367775272),(674,15638249640),(675,15638003880),(679,8634058129426230091926),(693,269902968788159846498022473772),(696,245127845437653925773738852358),(713,544988887534731320),(714,134706483552362),(715,16443400371),(725,1675403390463148084),(726,1675405039931916340),(729,544999332492312632),(746,3539038),(747,14351864145614343323654),(748,1035945575932575886),(749,14499438098204019736582),(750,14647012050793696149510),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,14942159955973048975366),(754,1585320401457315857),(755,15089733908562725388294),(756,15089887040847405711394),(757,3449143),(758,176478864670768),(759,3514655),(760,3547451),(762,3186959),(765,103367400751576146292432966),(766,873801694353506442),(767,3514641),(768,16616688737389691836617105506075492358),(770,3514649),(772,3416349),(773,3514653),(774,927841585306673206),(775,21475295279),(779,17115838850114959986196219847254360074),(780,3547423),(781,14499591230488700059682),(782,14647165183078376472610),(783,14794739135668052885538),(784,3187043),(785,3187015),(786,51681006321693),(787,3186983),(790,3350823),(791,3186987),(792,1630361895557636173),(793,3724368744495445259213762556098501381221564482),(795,8412670175645416308881),(796,73148092724470733335642251),(798,2482270),(800,3547439),(801,14352080331592878678034),(804,3219787),(805,2892087),(807,1292586425678266448),(808,778286),(810,3547447),(811,11437499272096421175334),(812,2089261520731074998578950793715746),(813,7711671380097067376783),(814,544992185666625561),(816,87421510336535),(819,1130563),(824,57179973812272),(825,14647165200672710262850),(826,2028448957264014187361744988487686),(827,3318087),(828,3318091),(829,14942313105852063088706),(830,15052993570294320398402),(831,3318099),(833,3318109),(835,3187019),(836,1130597),(837,1364623676401860634),(838,10604331038),(840,3023183),(842,2810191),(843,423382350740144142),(844,3514703),(846,3187027),(847,15436169318),(848,12507189738243388162054),(849,3383639),(850,232760233695066539720165605402),(851,3449175),(852,423371354281426970),(853,3514711),(855,3383643),(856,2842911),(858,3514715),(859,247616118703174372530829410332),(860,16241475698),(862,10470113308),(866,3023201),(867,1130616),(869,15704604778),(872,102815008776288),(873,3449191),(874,13872496536163193389109),(877,13318999609771288756258),(878,3383659),(879,3416427),(880,873801143456841866),(881,3481963),(882,16617053857906804222989030279853965346),(887,15705358563),(889,1094495670428688586),(890,1040456873416392902),(891,11584965138294637936671),(892,8966104026902922125513),(894,8670996642021493555295),(895,3416435),(896,3449203),(897,73148092724473482114711691),(902,130307833077932),(904,972895731106103367),(905,8486326530506415726742),(906,1288077325875011610),(907,396364600662482975),(908,117660227076154),(909,53332622901327),(910,423388396711567382),(911,3407966),(912,3440734),(913,3473502),(914,2809950),(915,232760233658150531925342208031),(920,826976288808761382545797021775),(921,3984933620768070565905),(939,10201677848),(940,194070782279728),(957,8412589094907325808808),(962,175925820325917),(974,3948026620722459328591),(990,3837359668178394152977),(991,119303521943644),(993,1058448728716075162),(995,12483379258),(997,1053937981860438171),(998,11326598117525976858630),(1000,13825556558),(1002,963869287847886934),(1004,14630862938),(1006,247725470517501974),(1008,101167351906343),(1010,133605831188693),(1012,133605831123122),(1014,3837359668178394415152),(1016,70730683825120790760251596),(1017,100059383775257),(1018,1058460275534569670),(1020,1630397080600928354),(1021,104575551798932480008347677),(1024,136123914096138966376498939951767745544198),(1025,202325776531504),(1026,13872771265090003206240),(1028,1693453523234914400),(1066,8634058125577939419334),(1119,1094495120471548102),(1120,95667176079409),(1121,1639370194860736556),(1122,11678122033),(1123,1058448728514674830),(1124,1504255607157899334),(1125,196819561537603),(1126,74055672541911589154381974),(1127,196819561537571),(1128,1026942225639678146),(1129,15839617219),(1130,113813010628689),(1131,113813011112078),(1132,104575551798932479471476767),(1133,873801694353678490),(1134,11142049619144025038865),(1135,23689887792),(1136,3383655),(1137,3383583),(1138,3468258128225397555214),(1139,544999333499224152),(1140,68916852333301533960061082),(1141,15435898976),(1142,126454038577241),(1143,8486186887577254764633),(1144,87420905979928),(1145,3449209),(1146,1288079525166702614),(1147,86446239720618523519361046),(1148,783720354011021455),(1149,1058459725644046478),(1150,3547457),(1151,10551947485560669921311),(1152,19260702768),(1153,7933054830278254051511),(1154,544992185666699311),(1155,3383599),(1156,68916852324294334302339214),(1157,837722313356206107),(1158,29319919527920161192624150),(1159,1094503917638443206),(1160,8412692696941886718105),(1161,3088737),(1162,36573806509522562973106201),(1163,1585320401054597151),(1164,269902968788123804504984715298),(1165,1693419988130259032),(1166,1589822347588845582),(1167,11142297321521979711530),(1168,3506270),(1169,2842718),(1170,51679127093270),(1171,51679127060494),(1172,3383390),(1173,544988887534764057),(1175,1693419988130136089),(1176,932332544376094859),(1177,3579064711049407315990),(1178,2891870),(1179,53332622901328),(1180,1058466873409683661),(1181,100615380738099),(1182,3383611),(1183,1035907085978312785),(1184,711647912471961630),(1185,8929066404873044705419),(1186,2028448957264014187371642338213922),(1187,544999332895195192),(1188,3481959),(1189,1914086473058533414),(1190,1040449725315760270),(1191,1053944578863079562),(1192,70730646787499311108415630),(1193,113810124955694),(1194,68916778559838786648817806),(1195,3984857034282886316046),(1196,1094478076094898346),(1197,1094498968359354550),(1198,544992186069549104),(1199,114363101986887),(1200,11806898077660827050040),(1201,14631485535),(1202,10551960998558575091726),(1203,120407194820704),(1205,1040440377856114857),(1206,87417617055760),(1207,11142315338119512449038),(1208,70730204160228680669446282),(1209,6308692016),(1210,13577348622738778431536),(1211,15200662105624205197360),(1212,13020586122),(1213,6443229233),(1214,282280554095039643588122443794),(1215,968374535870169230),(1216,1396182408629731366),(1217,118211527385238),(1219,2629947),(1220,252227420206276622),(1221,28411527860064937010446350),(1222,1044962122311065775),(1223,14362427478),(1224,4464548966684787441689),(1226,3514721),(1227,2892097),(1228,3481935),(1229,2744623),(1230,119861130018911),(1231,3579078226249758515226),(1232,11621872155385632800794),(1233,3416379),(1234,1130592),(1235,1040449725382910154),(1236,120410416455834),(1237,3481903),(1238,87420771762254),(1240,117658415652959),(1241,14362075215),(1242,579421832480570821402724253834),(1244,117661569892447),(1245,878304192523108507),(1246,14765744323),(1247,3383607),(1248,986391685037965471),(1249,29058629680),(1250,2629943),(1251,8633913992245169840270),(1252,1292563332980850710),(1253,1292563883072208918),(1254,2810143),(1255,1292563883072307222),(1256,2629726),(1257,6308724784),(1258,12214943798),(1259,57128644878783260614418486),(1260,423364756406321166),(1261,117659958689849),(1262,1040432131183337622),(1263,1026942225773822146),(1264,117659958714422),(1265,2892119),(1266,6442917943),(1267,12214599737),(1268,932341891634380959),(1269,14315123807345938333762),(1270,133606032556210),(1271,16309330098),(1272,125908511481958),(1273,103366643826827),(1274,53332622934096),(1275,842270997189091467),(1276,481917598876016666),(1277,1589797059895279630),(1278,3579091739248066789424),(1279,117660227199034),(1280,1040432681274695830),(1281,118209782136970),(1282,102815008776282),(1283,1058448728581857446),(1284,788217356300238987),(1285,842269348257251467),(1286,14430003350),(1287,1062978718233223343),(1288,932341340804694166),(1289,175929981108249),(1290,1094504467595583658),(1291,3383631),(1292,2892111),(1293,3416411),(1294,968388282987126926),(1295,2744607),(1296,7674777888649368551568),(1297,126458200129735),(1298,927837191353917486),(1299,990912328639307915),(1300,1044962120432017583),(1301,1040432130981970062),(1302,64685206127272410331078795),(1303,1035930179346415677),(1304,1089973374874959933),(1305,15503745190),(1306,1612355193964904486),(1308,3468240113826888073230),(1309,8670987639222433071242),(1310,8633787858466026315806),(1311,684580132400447510),(1312,1053905541636317280),(1313,16309330130),(1314,842269899086741643),(1315,932347939015483531),(1316,3481969),(1317,819742553892372496),(1318,14295900304),(1319,175925618925585),(1321,3039543),(1322,113812742193233),(1323,102816753819802),(1324,106664373108874),(1325,8633918497494601515146),(1327,16616688732438838669006218255830958086),(1328,2028404384168011861222355525255174),(1329,2170465435547780508135207559380998),(1330,1693481561117065272),(1331,13872496542212319518776),(1332,11142315338119445266446),(1333,1612380482732572742),(1334,27649343536),(1335,128649974456375),(1336,20334477360),(1337,270242369075757070),(1338,8633913992245169733770),(1339,1040450824424702118),(1340,10201014327),(1341,113812541137055),(1342,837765196256469035),(1343,123615100291544634567647238),(1347,11031603344631304355874),(1348,64987437582166171482964107),(1349,129207784136843),(1350,1058466322848465038),(1351,129207784038539),(1352,14362984543),(1353,129206979223647),(1354,175929981067312),(1355,1657381843986931729),(1357,1040455773166624934),(1358,1058448728581857422),(1359,24763629616),(1361,69823878766432928203858114),(1362,13086695479),(1363,13651108582383788974135),(1364,8412701701392228221122),(1366,8523413693780991590574),(1367,1058470171944542378),(1369,247614002861602096447494873094),(1370,103915594293390),(1371,96218677321870),(1372,11585073225236054728730),(1374,1950091627960090666),(1375,8412701696994047443098),(1376,986391134678106271),(1380,14698438810),(1383,6775131975356348764950071230414920),(1384,14362468447),(1385,1058466323049865370),(1386,1396207697464320022),(1387,995415378108162204),(1388,972895730905194646),(1389,1094495120404332698),(1390,114363102093451),(1391,8412710712439907877058),(1392,1666447868322136114),(1393,8929260061856581927062),(1394,118211594494102),(1395,120410617782426),(1396,99517681959056),(1397,100616455241779),(1398,101716906582168),(1399,3023159),(1400,166029410254886),(1401,1058442130840871051),(1402,1914089222441615402),(1403,10201727005),(1404,126456253759655),(1405,1035928531555958934),(1406,134156726853683),(1407,1094477526070509718),(1408,1094477526070542490),(1409,423370803921633306),(1412,1094495120471548054),(1413,32342234076958386618097693),(1414,1058466322915647686),(1415,463901001343246358),(1416,6715398548333900587023),(1417,1288077324264357913),(1418,1094498968359362743),(1419,124807925784691),(1420,856686849419560108616812060701),(1421,53332622934104),(1422,423388948615282714),(1423,124809268289739),(1424,1099011915513651410),(1425,70730278001252019864174786),(1426,7505387856700126030729720984199195),(1427,10551960980964509982742),(1428,8412701701392093954202),(1429,1878064824006098994),(1430,564565645462391544464620978314),(1431,1040449725517127830),(1432,262466865186225991416331452422),(1433,1094503917571096746),(1434,1693419987324829721),(1435,129207784661197),(1436,129207784562893),(1437,936862535235395729),(1438,544992735825428536),(1439,544992186069614617),(1440,1099011914909311159),(1441,133604756594739),(1442,3579064711052628934726),(1443,1950085030084952102),(1444,423381797762678801),(1445,1657384043480358991),(1446,1058448728715903115),(1447,8966176068551893532811),(1448,12986944728738332008521),(1449,12987052816779059101721),(1450,1585320401457315919),(1451,59378997100592),(1453,13355924648406880313355),(1454,11437373169657520209951),(1455,10551960996359283400718),(1456,14315123789751940145186),(1457,122407096840658888262115334),(1458,1058452577610784939),(1459,36574286156395327020269648),(1460,133605831123154),(1461,423369154989801494),(1462,36573843403010711197777976),(1463,69521204589670402503540930),(1464,1585320401457348687),(1465,1657384043010449456),(1466,986403780672577675),(1467,8744815162209313816770),(1468,1585320401457348625),(1469,1612355193965133894),(1470,3984965147615132581968),(1471,824256049930616982),(1472,123616539322239865447612450),(1473,29319919527920164951179286),(1474,1044962122311065769),(1475,53332622934095),(1476,1842027226665984034),(1477,103916332564659),(1478,601710194387062244390360170690),(1479,121502545199184),(1480,3468402267056396263453),(1481,34760417766588171598618703),(1482,12322888965331752706122),(1483,8744783628215627874498),(1484,1040450275608510671),(1485,10551960991959626235921),(1486,29319919523416563444482077),(1488,10551974509357457203214),(1489,2454453842596057850413397265711122),(1490,120960977158227),(1491,120960976576539),(1492,6308724792),(1493,1040450275608510665),(1494,2434149150677748508063339809095720),(1495,136128068501605072126751667825461470355462),(1496,14905419600110645796898),(1497,990912328102273183),(1498,986403780672577695),(1499,851283146058317978),(1500,102816485294234),(1501,51681006387229),(1502,819754099772031030),(1504,2068998919981883390543564107759622),(1505,120410079993883),(1506,118761685434451),(1507,972895731106177177),(1508,1026942224498704541),(1509,1058466873409224843),(1510,1058466873409495179),(1511,123617129618052973133660194),(1512,8377170021388453065394537611518026),(1513,127008761258150),(1514,8929206035155875692742),(1515,1094503917571219669),(1516,1094504467595583690),(1517,133605831139541),(1518,972895730301067417),(1519,1044962121573015718),(1520,133605830860978),(1521,102815746990234),(1522,1058449279075868826),(1523,12322848430735546228806),(1524,29319919527920163071852573),(1525,122105972343534686665277474),(1526,932356186829086859),(1527,916177787583101432530488442964),(1528,1089973926376063130),(1529,29319919527915763146113046),(1530,13651113095329265180691),(1531,133605830910133),(1532,846779545692643467),(1533,1058449279075721355),(1534,109411734719749163661615131),(1535,8929264583050610270409),(1536,118761684885527),(1537,120960977158219),(1538,70730278001249820706291850),(1539,1094477526137757862),(1540,13761721467540317995042),(1541,1089973376687325334),(1542,21476352048),(1543,103367400751573946060759059),(1544,8929070911221921120426),(1545,522480785271013458),(1546,127008761233513),(1547,581900735058207613704614723754),(1548,10551960978765486702617),(1550,1094478076094898330),(1551,986391685037899935),(1552,1035927981598785678),(1553,1044962122311327951),(1554,1058466323519676623),(1555,71032804572534009650282690),(1557,932356186828841099),(1558,1666430276136091730),(1559,262466865186225991416331493382),(1560,118210788769875),(1561,2150183031385254387290908018622474),(1562,1040456873416532166),(1564,13761721485134651785282),(1565,1044962122311000233),(1566,68916852301775236653883546),(1567,936862535235526815),(1569,1058470171206344843),(1571,1414162721406165018),(1572,127006881923177),(1573,8966176086144348250251),(1574,1058460275534053515),(1575,842273196547989558),(1576,13023824698389683585038),(1577,133055538471123),(1578,21476384816),(1579,932341891634348177),(1580,932345188155777078),(1581,1040428282691272873),(1582,936862534161621046),(1583,1288079523287638030),(1584,69823878752919380542677186),(1587,564566854609590104025751634059),(1588,121510062260368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2578003,get4 s2578003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2578003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174077807915ed 0x1405c85f70c0e 0xad445040ef8bb6 0x17ce01f897b060a) (w 0x22842d1847f125d 0x23cc2aa85650ba6 0x17cc334866b0dba 0xdcc1c9889d0362)) (q (w 0x4bc266843d0ed2 0x2a4403f82ed0f1a 0xfc43d865112c6 0x115a21ec2e7024a) (w 0x14bc197859f0806 0x226c2d18533113e 0x170c0b382350482 0x28fc3ee89050b66))) (q (q (w 0x194406480a908fe 0x19a4351812510f6 0x25ec181866b11e6 0xfc4f288a1087a) (w 0x6c4601855688af 0xd1444e89df12ce 0x14b429784f509fe 0x213c44c865100fe)) (q (w 0x16ce09289631522 0x6bc02580af1001 0x262414482850352 0x2a4c55f404b8406) (w 0x4944b181b1113a 0xfc42788990ca2 0x1140f289a4815f 0xd144b380af040a)))) (q (q (q (w 0x150402581670a5e 0x24142e1889b0a66 0x213432889631522 0x1f6c44b884f1132) (w 0x26fc483812510f6 0xc0c33588f30cd2 0x2794450843d12f6 0x115c3b481330e86)) (q (w 0x30e2025c03f00fe 0x15f42c085ab0756 0x227c2d985331012 0x226c0b38241046e) (w 0x113c32c8307050e 0x12c23a847d089a 0x213432888a113ca 0x49443d87db112e))) (q (q (w 0x23cc33486dd137e 0xc0c3368a490cd6 0x10f401f897b1036 0x23c077812c8097) (w 0x114010801101ae 0x8141658203059e 0x258c24b89b30232 0x1f6c4268651024a)) (q (w 0x24f4483807f0096 0xfc4bd83030cd2 0x2b441ed404b887a 0x15842b2857f07c2) (w 0x69c0d8889d1526 0xc0c3368a490096 0x25ec32881251522 0xa52025c43d007e))))) (q (q (q (q (w 0xe544d240af92f2 0x40401f8a910966 0x258c02589ff00fe 0xa4409640ef824a) (w 0x81c0d3804505ca 0x108a0d7c1670406 0xe545ba83078876 0x10f614a80af04a6)) (q (w 0x3bc21e8a71035d 0x258c0808a91109e 0x25ec092804b13fe 0x6be03f8651007e) (w 0xb7c14889ad0259 0x3bc21e81af05ce 0xfc4278a911366 0x12c4ff807f0202))) (q (q (w 0x4b2077c12512c6 0x1fc080828d1362 0x7520d7c12512c6 0x11437e81d583ca) (w 0xb9c0d381ef14e6 0x3bc0d782df05ca 0x22643288a910212 0x40401f897b109e)) (q (w 0x258c02589ff00fe 0x26b403f40ef824a 0x6be01f81251366 0x40417281ef03a9) (w 0xefc0fc804283ab 0xf4259812f0266 0xb4c4bc8395018a 0x3bc548810903aa)))) (q (q (q (w 0xfc44c884f0dfa 0x27fc08081af025a 0x4944b1807f0096 0x24241ca89788087) (w 0x4040d7804305be 0x2264427804b13fe 0x258c548807f007e 0x59c575403f824a)) (q (w 0x176c31481768087 0x1fe27b88928097 0x3be2af83b50ac5 0x426028805b0e59) (w 0x4243d4804d0e79 0x49651280008213 0x1cf20d7c337079d 0xfbc2c041d587d6))) (q (q (w 0xa3631e820883f3 0x249a169c3eb16f9 0x5b44ec43b580b6 0xfac62884f0877f) (w 0x113605a8454887b 0x20b43d480db0f0d 0x115e1f583cc889f 0x18d2297cabd0ba9)) (q (w 0x1ae20dbc1b70bc6 0x51a2d9c8ad000e 0x17ce108820d0062 0xb82303c0fd05c1) (w 0x19660de86518be6 0x12a6254843b0849 0x1bf63d980070d19 0xd2a3eec06d02ad)))))) (q (q (q (q (q (w 0x13fc296480197a6 0x202613b82dc900f 0x24b60cf819b0419 0x1082497c2f71821) (w 0x15bc2af49638876 0xb824b4c1c112cf 0x20224bdc1bd156a 0x66c105480984de)) (q (w 0x1b444194985833e 0x1e6424487508da3 0x225424487669313 0x267e06f899e9327) (w 0x26b641984bd0f01 0xf2a4d7c6cf09f5 0x1b400549b186f2 0x2b9c1ce49b380ce))) (q (q (w 0x2b240a4439d896a 0x280a4dbc1c90202 0x109409349d9817e 0x2082093c3250652) (w 0xbd416e49e589ee 0xe6e0e5839a93ff 0x522512c1cb0ac5 0x3e42594a378392)) (q (w 0xec2ae4a3f8732 0xc941ff4a518abe 0x19434643fd87fa 0x297629a857c87ff) (w 0x1a541e54a718442 0xbe407d469588a6 0x974045824681f7 0x2a0631185de848f)))) (q (q (q (w 0x1a5e26f83790d2d 0x1642541c0390209 0xfc58d4a858e02 0x2a4e15a8bba9523) (w 0x128a54cc3790f59 0x6c42a94aa186f2 0xdb41b0890e9557 0xe242b68bd89563)) (q (w 0x1ddc17381169577 0x2c0c4d180df0596 0xdc01687a30e3e 0xe5c2b181a716ca) (w 0x10fc3d6899d0d1a 0x8d43f287a7083a 0xcb45b484ff0fd2 0x1e9c1a483451576))) (q (q (w 0x1a323f2c4ff0f66 0xe64346499d8076 0x166a55ec4211577 0xc9c1a38abd0b8a) (w 0x2af627f899d0abe 0x2af41968bdb0695 0x1ecc3d3899d01de 0x2f6a4cec7e509fe)) (q (w 0x1e9c1a58b7709fe 0x26745ec87e50f66 0x42410b80828f67 0x1e7c31e82090406) (w 0x69c54781cd005a 0xd941af899d0ac6 0x59c1a387e51372 0x1a3427f87b317a6))))) (q (q (q (q (w 0xd7e1278be08213 0x7340e383f90dfa 0x243c27f8531033a 0x16aa0e3c68d0212) (w 0x7ec1fc479f8e16 0xfbc041872c8f67 0x1bc42be857b042e 0x1eb43d484df1252)) (q (w 0x2aec5478397005e 0x151c1b4836f0d1a 0x243c298819d0a66 0x157c2b285630212) (w 0xf6a084c4ff038e 0x252c39141c78726 0xda42a3436f89ee 0x11e423f87688fcb))) (q (q (w 0x1dd423d88a09297 0x12243b2499d9296 0x12243a9476590f6 0x26743b288869373) (w 0x2af6501898e9577 0x2afe3b9847b113d 0xa52561c0330419 0x1141054ac584b2)) (q (w 0x2f43d54ac7834e 0x2a260388a889597 0x1ee2561cac30425 0x6741094acd8212) (w 0x3f455e4ad18342 0x235a575c0bf12fe 0x291257bc32504aa 0x29ec3e84b0580da)))) (q (q (q (w 0xcc45d64b07828e 0x2052198c50b0616 0x14c2f34b5980b6 0xc642824b698cfa) (w 0x1c360fb870c8a0b 0x263a5bbc317028d 0x252c3b24b7d817e 0xffe03483fe8ecb)) (q (w 0x113246cc4e111b1 0x137411e444d89ca 0x252e26f8b18847b 0x1cc204cc48d0131) (w 0x139c5cd473189be 0x259627089649633 0x2d7a5cdc4e5181d 0x136c49044e589ca))) (q (q (w 0xb4e26c82d296bf 0x2c8a2b8c1450ae1 0xc3c20a4b23937a 0x2e7e1868c32882b) (w 0x23a25c9c4df1725 0x5040db48e99592 0x117618b845c836f 0x1a92198c3370661)) (q (w 0x2463346a589ba 0x185e09f8616975b 0x1c9a34ac4e30d29 0x13645aa472789ce) (w 0x1dee0b2877a96ab 0x17ea04cc4cf0131 0x136422b44dd89ba 0x17ee26c8b7088af))))))) (q (q (q (q (q (q (w 0x10f25b8c4d51739 0x137c3ce443d89b2 0x26d603989b48f3b 0xe7a04bc0df012d) (w 0x17e402f41f183e2 0x12dc258439f8bba 0x2eee0f58944973b 0x25125dfc4f70a45)) (q (w 0x640b94c0f8ace 0x30a61a6846c9837 0x26d4619caf71445 0x30de01d85d8936b) (w 0xf6c19783730d49 0x310601b85f29873 0x31162968bd30a8d 0xf72149c09f0525))) (q (q (w 0xec0e84c5180d6 0x150a0e8c55f0aba 0x51c05746db8db6 0x1d0c1f7886a98c7) (w 0x319e038868c98cb 0x31ae45a85351179 0x31b645985351175 0x31be45880070d8d)) (q (w 0x1762400c8010a61 0x2df45064c71872e 0x8f443d4c73931e 0x31de44f8c759112) (w 0x31e620183790949 0x1da63dc3790aad 0x1f2c16f4c7d8062 0x31fe05e82968f97)))) (q (q (q (w 0x162a565cacb0ea5 0xdc5bb4c818816 0x532641c2dd05be 0x1dea642c511000e) (w 0x1c0a34c87849a 0x187c3314c8982ca 0xb8401c81068cc7 0x323629a85be9917)) (q (w 0x166a647c1cb0ca1 0x28c2f34c91883e 0x2b741724c938cfa 0x325e1cc8b74992b) (w 0x19f264cc0c90579 0xd8456f4c9b9712 0x2b7e234846f141a 0xb7417280311569))) (q (q (w 0x327e54788c6993b 0x1cb2650c0bd0ea5 0x6846224ca38446 0x329e0bf8294994b) (w 0xf6a5cec4031739 0x321a654c0330076 0x32ae14b829b02fa 0x1eb4392c7250479)) (q (w 0x32be19b87a8995b 0x4263dc81090f6d 0xa1a658c0bf1401 0x24b46424cb38482) (w 0x68c05748099012 0x24b60be852d1466 0x2d0265ac2f505bd 0x1a641e8427984f2))))) (q (q (q (q (w 0xec56d4cb79242 0x1c3ab4cb9806e 0x1c3e84cbb8eda 0x5b440a4cbd90de) (w 0x36c3c54cbf90e2 0x330e27b888e9983 0x331643583791111 0x208a660c0e91981)) (q (w 0x11a2663c80f0362 0x24ac3b94cc9813e 0x1f62495c03f113e 0x332e35e89a5097a) (w 0x1dda666c0071349 0x1e02667c0df01d2 0x1c0054cd181ba 0x333644c8ccc99a7))) (q (q (w 0x335645280070d3d 0x335e102899b0799 0x175266cc3730aa9 0x5b445b4b47968e) (w 0x2b7c2584cdb904e 0x2472573c41f15ce 0xa2248ec5fb00b6 0x8c3004cdd816a)) (q (w 0x29c266fc2070406 0x2bf254fc221153e 0x16fc4c085230b46 0x2bf647985eb0da6) (w 0x33863b48abb0cb9 0xc0a4b3c1c512cd 0x16c4354ce38442 0x339e02d898a99cb)))) (q (q (q (w 0x31da674c05b0241 0x13451c4c778d56 0xa9c4b94ceb843e 0x33b6129859e92e7) (w 0x24a2576c15f15d9 0x15744414cef807e 0xdcc27a85650a96 0x33ce32a898099e3)) (q (w 0x13f267ac03f13a5 0x19cc25c849f0812 0x1b9c37488790c42 0x219c2ae88c30726) (w 0xfac2b28cf103d6 0x16042be83f307e2 0x1c8c4908a490d6a 0x220c27a887d108a))) (q (q (w 0x2eea339c87b007e 0x1ba62c0857d07e2 0x221c29a867319e9 0x33de677866899e3) (w 0x13ba67cc03f1751 0x121433e83f103ce 0xfc433e4cfb8902 0x246c49b85a507e6)) (q (w 0x29244ca88f319f6 0x21ec39189210e42 0x2e2436784fd007e 0x21f44228cf9055e) (w 0x33f667888870fa6 0x16fc67d826b0bd1 0x29244ca88f30b86 0x21ec39189210e42)))))) (q (q (q (q (q (w 0x211467e82ff007e 0x221c29a87d310fa 0x33c6678822b044e 0x72c2af85cd0ca1) (w 0x1204242867a99f7 0xf6c0d38cd899fb 0x2c6a66cc06b0422 0x1ba4240891b086e)) (q (w 0x274c18282630566 0x23f43e9887d108a 0xfcc39088f30baa 0x292444385350b02) (w 0x33fe01f887b0e46 0x16ac680cb890e15 0x170c2df848104d6 0x159c67e4d038602))) (q (q (w 0x1c8c524857b126e 0xfac66c886699fb 0x54467e83e10aee 0x1ff439f8d03055e) (w 0x88411682270456 0x23f44798cff042e 0x1c8c2ea87210dc6 0x13dc3e9887d108a)) (q (w 0xfc443853519e2 0x17246414cf190f6 0x301c5a08253162a 0x6ea641c29f13b6) (w 0xf8466c4d058046 0xe642b14cd990ce 0x80c68282069a0f 0x2d462428b509a0b)))) (q (q (q (w 0x5fc057cac3015d 0x342e2c18ac49a13 0x31141068ac3129d 0x3114561892c929f) (w 0x2b0c4c7492d82fe 0x33642774d0d82fe 0x5fc6524cd98bf6 0x5da496c92d131a)) (q (w 0x329610182050022 0x5fc62281a11a19 0x33c444084f5131a 0x344667b83049a1f) (w 0x34566878d1393b6 0xa1c68bc01502e9 0xc0433489bf1302 0x8ac5c482e9046e))) (q (q (w 0x13e4367862d1a2a 0x221c67887d310fa 0x343c4ed881703f6 0x2e2432b89ae846f) (w 0xc044a782e902ce 0x25cc2f58669042e 0x8dc2a487211252 0x21f4687881713b6)) (q (w 0x33c444084f50fa6 0x8de4178887007e 0x1ff4316c22119e9 0x1504339494f846e) (w 0x253c17582e90bd2 0x1f4c43e84f90d9e 0x884417888719e2 0x25e2339c2370ffa))))) (q (q (q (q (w 0xf6c0418295005e 0xc14433873f13b6 0x16041f083eb07ee 0x14cc0d081a50346) (w 0x1140b3852d188a 0x1bc4320896f0406 0x6c449485d50cd2 0x8dc3fe82210ce6)) (q (w 0x220427a8847105e 0x69643d803f19e2 0xfac4338c43131d 0x33bc11bc97707c2) (w 0x21ec443803f09ea 0x33ec3fe46739106 0x220c33982170442 0x19ce0d284f5108e))) (q (q (w 0x1ba424085a50b79 0x69c56e82e08dd3 0x14b40b38203131e 0x175432086e90a66) (w 0xacc1738867110a 0xfcc1f58c83055e 0x25dc182830307c2 0x33bc33486f10e1e)) (q (w 0x21f44228d150ffa 0x33c444084f50fa6 0x21ec0d28887007e 0xa1c3138d16929f) (w 0x9ac2c285df1302 0x8841138d030b7e 0x1b944c045858456 0x24dc0b383a50902)))) (q (q (q (w 0x15e42968cd90aaa 0x1614299853f0aea 0x175439186550dc6 0xfc3e9887d108a) (w 0x205c11582270ce6 0x19440d3870f0d7e 0x33bc334830105ce 0x220449689db110e)) (q (w 0x8b439f84f519e2 0x1ff40d2821710f6 0x696423894f0442 0x161617582e9179d) (w 0x19ce11083030c1e 0x1b962968ad11889 0x3272496c4810cf5 0x68c057494f8392))) (q (q (w 0x26340bf8c450342 0x26be2568878815f 0x211c0578cff1101 0x2f3e01f897295a3) (w 0x71a568cad11a25 0xfc11b4c43808a 0x220c677888710f6 0x177c3138ca4846f)) (q (w 0x329421b891a993b 0x190424086271636 0xbac2ea867d0bbe 0xabc18181b10ce6) (w 0x26ba339c60f0566 0x12dc201849906e6 0x1bfc58d858b0aa2 0x16ec2db85730dc6)))))))) (q (q (q (q (q (q (q (w 0x221437487230e3e 0x2114339882f1906 0xfc0d287d310fa 0x183c15982af0606) (w 0x21ec1f983f1110e 0x221c43d803f12ee 0x2a5438786f10cd2 0x221c11b8cef0cd2)) (q (w 0xf6a11bcad10ffa 0x1cfc0358a2b0ab6 0x1cfa24cc3e107ee 0xf841fb83dd00d6) (w 0x1ba603581c68b17 0x12661f5849910cd 0x29d24d7c04507b9 0x162c0358345145a))) (q (q (w 0xfac43383e102fe 0x31322c5c3f70e7e 0x1cfc0a68ad180ca 0xf841f583f710ce) (w 0xfc43d888712ee 0x320e4418cef046e 0x276c339858b0ff9 0xc144b983f107e6)) (q (w 0x21f4422882f12ee 0x33bc38786690fa6 0x221c11b85490dde 0x162e43d803f1906) (w 0xb9c12989f30299 0x162c182830313b6 0x15242828cef0cd2 0x148a11bc2371906)))) (q (q (q (w 0x162e29a8b7b1836 0xccc0b38c5710cd 0x14d40d28b7b0a46 0x177c31381748ce7) (w 0x195c17480151837 0x2dac47e86550602 0x219a62bc2410baa 0x8d45f3859d0b2a)) (q (w 0x59c24089810cfa 0x14b449b89f5065e 0x15e429f8b890a56 0xc0468182e90a66) (w 0x23f432a899911e6 0x21142ea87230e42 0x276c62b8885110e 0x146442380af102e))) (q (q (w 0x8ac01f87fd10f6 0x1f4c11b82270442 0xebc2b54c8390fa 0x32960e682108ad7) (w 0x12042b54cf1951e 0x2d2c2fd893719f7 0x84c035886707d6 0x2524291867302ce)) (q (w 0x24a439186bf0de2 0x85c0d2887d108a 0xfc116873f044e 0x8dc11087fd10f6) (w 0x13ba67fc8870a6a 0x19cc2e1857b19f6 0x23844798a49132a 0x19a4335866d0cde))))) (q (q (q (q (w 0x33ee29a887d108a 0x320c67fccff1101 0x19f41d284569907 0x1ac240848510ce) (w 0x84c49b89f5008a 0xba40bf84991712 0x211462b8301102e 0x89c10b87d310fa)) (q (w 0x1ff4116873f0456 0x23f428c82370442 0x221439189990baa 0x34344ed449989fe) (w 0x1ff410b84991a1b 0x126644382370442 0x33fa687c3eb0679 0xfc43d8c830932))) (q (q (w 0x33ec18044999106 0x5e41f5888113b6 0x1ac3ea886702f6 0x84417382f705ea) (w 0x20bc0e58651041a 0x221c01f887b0932 0x1ff41138217108e 0x8dc116873f0442)) (q (w 0x1ac1a544999106 0xd2e1098bd30a62 0x18ac33b8d0f19f9 0x19cc2c585230032) (w 0x21ec391894916f6 0x69443e8845007e 0x8b439f822b042e 0x220429a827d0932)))) (q (q (q (w 0x8dc11087fd015e 0x154a2c5c887108e 0x260468182c10aea 0x1b8c4798c570602) (w 0x1c8c39088fd0caa 0x59c01f887b0baa 0x1f4c43e88810696 0x8ac1138217034a)) (q (w 0x8b439f82210ffa 0x276c40b8887046e 0x33f25e9c4990b16 0x2e240a8867d07e2) (w 0x16fc1748c578b4a 0x23cc18086731a06 0x1c8c39088fd1292 0x14d401f887b0baa))) (q (q (w 0x1f4c43e884517a6 0x1ff41158227042e 0x8dc116873f0442 0x162c4ed88870932) (w 0x320e25e89f497a7 0xb9c11a89f3131d 0x23f432a83011302 0x276c40b88870baa)) (q (w 0x59c5e9882f0b16 0x85c116873f0696 0x8dc11087fd007e 0x16fc2d38c568697) (w 0x252447986731a06 0x1754391872111fa 0x85c3e9887d108a 0x8b439f822b044e)))))) (q (q (q (q (q (w 0x14d42c589db0932 0xfc443834b1102 0x8dc11087fd10f6 0x24dc318892c8697) (w 0x15e429f815119b2 0xc0468182e90aea 0x6943e9887d108a 0x1cfc1158227042e)) (q (w 0x14142c18887045a 0x1ff443d85490696 0x175447e82370442 0x1c8447987230dc6) (w 0x126401f8921132a 0x8843fe82171a1a 0x15241a586ef046e 0x1fe4328453f8932))) (q (q (w 0xc0468182e70aea 0x69442387d310fa 0x14142c18887042e 0x14fc41785490696) (w 0x8dc11087fd10f6 0x1c8c37185d511fa 0xfc24c872111e6 0x276c0bf8c06834b)) (q (w 0x18c522458b853e 0x20bc2c581a48ce7 0xd2c28286ef0a7e 0x152411b82210ffa) (w 0x1b8c2a941a58932 0xd2e0388210846f 0x175a24cc39516ed 0x136c5d4453f81ca)))) (q (q (q (w 0x1fe61c485608b17 0x7e23fec0d71421 0x1fa42104817845a 0x11410948478b42) (w 0x24b635f85fa9103 0x83a4edc0b10bad 0x1642eb420f834e 0x1282522c0e101ca)) (q (w 0x168c5324bd3882a 0x315e1f88c9a94cb 0x16b266cc4bd0ff5 0x189c2ef4cfb885e) (w 0x33fe120844699fb 0x31a646b8c6907b5 0x177c29fc0e10a7d 0x276e05589da9a07))) (q (q (w 0x14ba275c48509d5 0x19fc209452f8362 0x163467d85908827 0x188438584f919f7) (w 0x1632686c5df0bd2 0x1b340a884f90b4e 0x15c02985e29a1f 0x34560d482029a27)) (q (w 0x15fc2be835b0a85 0x1e7a68cc1e303d6 0x20023cfc5e90866 0xdc4844d1b89fe) (w 0x122a68ec563151e 0x1582245c31d0d5a 0x1642356c1ed03ee 0xacc48c4d1f89ee))))) (q (q (q (q (w 0x2e160d18b849a43 0xd7a4e8c9d10c1d 0x10cc2d54d2389fe 0xf622d5c5bf0b86) (w 0x16c4b24d2586e6 0x2ec66898bb09a4f 0x300a694c1791589 0x1a2c4b74d2b896e)) (q (w 0xd4356468b8362 0x34be153877e9a5b 0x2a52125c7cd0495 0xb9c4e147cd843e) (w 0x270e27882e10d92 0x116a5fcc1c917f1 0x2698c30b061e 0x1140b381ff0426))) (q (q (w 0x23c1254d33842e 0x8a4182424b8286 0x1c5269bc2a31a6b 0xbca69cc0b5139e) (w 0x34ee12f86638cc6 0x239269ec071156d 0x6c06a4d3f809a 0x35615085de8037)) (q (w 0x34fa6a0c04d124d 0x1343954d3f843e 0x7561fb81d49a87 0x293a486c0dd1219) (w 0x8426a2c9290cd2 0x35260de8d47845e 0x1d6a5accb590f41 0x84a3f9ca790fe6)))) (q (q (q (w 0x274a6a5c23102f2 0x1c0a44d4d8442 0x15b43fc4d4f82ca 0x1ad422584a08ff3) (w 0x354e00381069aa3 0x309e2ae8315184d 0x3332598c3a51661 0x2da26aac2f705ea)) (q (w 0x104421583a300ae 0x186425084a318be 0x175458d8a1b06b2 0x37425e871f13ea) (w 0x17a25b4c8850823 0x35444924d5785e2 0x24326a8cb1b1242 0x290c456490d897a))) (q (q (w 0x356e1f886749ab3 0x1cd23e5c7cb05b9 0x2ea26aec74f054e 0x8845b94ba9854e) (w 0x357e1cc856096e7 0x1b162fd86c51695 0x35861f587590bf5 0x183a083c031020d)) (q (w 0x35962fd8d63932e 0x19f26b3c88b0d6d 0xc026b4c4c1097e 0xbbc2f44d6b85de) (w 0x1eea6b6c3010cfa 0x35425d4c7a11752 0x37c3c34d6f81d2 0x5f45624d7190d2))))))) (q (q (q (q (q (q (w 0x143c28585bc958b 0x35d614f829a9ae7 0x35de103830502ce 0x197c18181fd059d) (w 0x13a42504d798cde 0x21e405a88189af7 0x35fe07186749afb 0x14aa6c0c5ef18bd)) (q (w 0x33726c1c3190626 0x38c6ad49c5938a 0x11cc23b8d5113ea 0x356e1aa833e9aa3) (w 0x128a4e2c9c50609 0x1c7c4fa8a1b0746 0x2da43c443a38976 0x211443e87d310f2))) (q (q (w 0x1c6438cb496d3 0x361e08187d09b0b 0x1f426c4c0e9101d 0x12ec4a24d8b81f2) (w 0x29f653e88ba9b1b 0x31fa6c7c603016d 0xada6c8c2b9049e 0x8844b94d9384ba)) (q (w 0x2d8431381769b2b 0x366607b89a49b2f 0x178a275c3e709d5 0x265c2fd4d9b8046) (w 0x34be69787989b3b 0x367e40a82a710ed 0x2ef65de82a718dd 0x368623b83e7126d)))) (q (q (q (w 0x222c3eb88491289 0x369625c867c9b47 0x3b607580ed0bc5 0x30561978c151695) (w 0x309e196856d184d 0x19f26a8cd511635 0x15c08d85e70746 0x14ec1334da780a6)) (q (w 0x1bde0d886f684cf 0x12924a5c4bd1295 0x353a1bfc0e706fe 0x252c3c041ed83da) (w 0x5b45df4da99076 0x20e4646883e9b57 0x20fc0d888ba9b5b 0x12f43278c5e9b5f))) (q (q (w 0x36c63bd88468c9f 0x31fa235c47108d5 0x1e8a04ec0bd013a 0x193a6d9c82d00b6) (w 0x15944ab4db587d6 0x27c5934957834e 0x36c66428db09b6f 0x21da6dcc0070fb1)) (q (w 0x36d26ddc7630912 0x4fc0254db580b6 0x88c2c082070a82 0x15064468db88097) (w 0x1ca26dcc489107d 0x1d1c6694dbd8912 0x334e02687368e8f 0x36ea6dccdb90eb9))))) (q (q (q (q (w 0x36fe27684ef07d6 0xe4c51d4935926a 0x23cc21b84929b83 0x14d447383f30752) (w 0x370e49b8b1b0e42 0x48408e805b089d 0x36e459389889b8b 0x372661a846c9b8f)) (q (w 0x1343a080e90e6d 0x12526e5c121023a 0x16c21e4dcd8652 0xd244f88dc8887b) (w 0x30ae1cb8c2a9b93 0x2e645ff8499134d 0x308c61a86f50fca 0x311428c834913e2))) (q (q (w 0x1f9628c8dc88933 0x30c2562c15b1589 0x144c2954bff865e 0x37261a4846c9863) (w 0x1e1a6e7c1cf0ac5 0x37461f58869121a 0x374e43484bd0f0d 0x21dc44a8db50f31)) (q (w 0x11bc1b084949b6b 0x14d459e4dd588d2 0x255618a89549baf 0x20c26ecc349129a) (w 0xdc419649ad935a 0x25564aa83de9bb7 0x2a5a025c0150095 0x3840254a978a6a)))) (q (q (q (w 0x249c08f820701ca 0x17bc026822307ee 0x1bc43208a971242 0x1ef2025c9290baa) (w 0x23d43c547bd8446 0x6842964ddd964e 0x5242b14ddf82fa 0xc541ca8c629bc3)) (q (w 0x37961fb872a9bc7 0x379e3a7805110ed 0x1d5a633c07318cd 0x2e43ab4de98176) (w 0x31ce0048c729bd7 0x6ba575c44915d5 0x137c4d841af89c6 0x26c626a8cd889c7))) (q (q (w 0xdfa66cc4db164d 0x139c673437f89c2 0x936126827889c3 0x1a3213cc4d916a1) (w 0x142c36d4b51817e 0x15ae286856a8db7 0x30f2673c8491acd 0x136c5f94c3d9592)) (q (w 0x247626c891c89b7 0x297a0a7c14f1a31 0x13544864a5f8286 0xed627383b4921b) (w 0x193a26bc4d716f1 0x137c65b44e789aa 0x124e6b984928c9f 0x13aa208c4d50821)))))) (q (q (q (q (q (w 0x137c55044d589b2 0x137e1f683cc89b3 0x3012275c0350c71 0xe74211843b0652) (w 0x1d0425e872a873b 0x2a866f184b28847 0x6ba5bcc5350f79 0x1ed2348c5810d22)) (q (w 0xc5c2cd4bf3995e 0x32be6988844980b 0x3112503c179140d 0x11e44194cb782fe) (w 0x28cc684482f905e 0x1c46384d1982fe 0x20fc5b688329a63 0x148c00c8ab296db))) (q (q (w 0xc4c19189029acf 0x240e342833c8647 0x378e29c85371289 0x1ca24c4c9890f19) (w 0x34a26f6c48907ee 0x67424c4d2982b6 0xb320cecc231536 0x2eac196449981b6)) (q (w 0x37be2388bc49757 0x25f4314800302ed 0x3332001c1430c36 0x33363ea8c6f08f2) (w 0x22526f8c82f107d 0x59c51a4df3897a 0x164402185269beb 0x11a42368403065e)))) (q (q (q (w 0x37de06f84d88087 0xc8a0dec1bd1a9d 0x842191c31f062e 0x18c6524df98076) (w 0xe5407f84b29bf7 0x358e6b184f09bfb 0x1c4e129871315fd 0x2cfe4478b3f0ecd)) (q (w 0x2af26ffc12f0d79 0x4cc0ea4e01817a 0x211c2e884b29c07 0xb94377803b1682) (w 0x3612702cb4f05be 0x2962703c2e105ee 0x26146034e0994f6 0x40c0188d5302f2))) (q (q (w 0x256417282f505ee 0x3812705c2530392 0xfec1ec4e0584a6 0x12d4259846313be) (w 0x35fa706c065072a 0x169425d83f300ae 0x2c6c49b8927124a 0xaec00d4d7f91ce)) (q (w 0x381c0e18d848037 0x1ef415a87288387 0x358a6c2c535120a 0x36143b7893f056a) (w 0x381e1ca88709ac7 0x1d243da82b519d5 0x38326c2cd850ede 0x238c0904e0d8012))))) (q (q (q (q (w 0xfac02d89771c1f 0x35fc3b94e118442 0x1d9c3af87550ed6 0x29c42b285d29aff) (w 0x168c25b82e71c27 0x239c58d89d30de2 0x385e1108e159252 0x385c3b782b513a1)) (q (w 0x10443b94e198002 0x1d7c3a987510ece 0x22d23a8c76b0eaa 0x1ed43c9888f0822) (w 0x1d563f188571146 0x13dc1f88ab30a41 0x1dc44bb86d300ae 0x2fec4948721124e))) (q (q (w 0x8843a8877305f2 0x1d9e3a98e110ed6 0xb7c70dc2e71a99 0x122423c876704a6) (w 0x2fc04f84850902 0x13470747679576 0x8846f6872912ee 0x38343b34ded8912)) (q (w 0x37b47088dbb0eda 0x122455d80bf0ea6 0xb9c5364767813e 0x4743a8895911c6) (w 0x35c07b8103006e 0x27c05f87530ece 0x1d9e55d84890442 0x1840198be30275)))) (q (q (q (w 0x7c42e94a6d825a 0xbe45fd843b05c2 0x49e0938751084a 0x7c61a189a90659) (w 0x16c1e78a1712ed 0x10640f88dbb07d6 0x8845368753024e 0x11a4244876d0ec2)) (q (w 0x11c455d846d065e 0x3dc0818750824f 0x2bec2cb812701fa 0x1d5c3b3871308d2) (w 0x122455d88ed11de 0x49e0008e1908e2 0x1bc01981d51385 0x1a7c5bc800a8ea3))) (q (q (w 0x2e409681330ea2 0x1d023a8c0010442 0x1cfe3a6873f0e4a 0x1d9e3dc8cad0f55) (w 0xcc49b85d91ba1 0x1d9c70d82e10076 0x49c3a880bd1c0a 0x1cfc09a8001013e)) (q (w 0x49c05e8e05013e 0xec70d82e08e7f 0x14d43de873f0c72 0x49c05e8e050002) (w 0x46a0873e8f7b 0x1ef43a887b5013e 0x38444388703024e 0x2f470287bd0f6a))))))))) (q (q (q (q (q (q (q (q (w 0x49c3a88001013e 0x198c0f58a708e07 0x2c6c4e986f1097a 0x1ec43cd87ad1252) (w 0x241415782b30442 0x69c3f08b468e7f 0x1f8670d87bd85c2 0x23be1108905053e)) (q (w 0x22940e182bb0fc1 0x1c0c000822111de 0x1c944304703824e 0xb8416f814904a6) (w 0x1c9648686bd05f2 0x1f6456481490dc1 0x2f44c7868d0e4a 0x369c10246e1813e))) (q (q (w 0x1904056843707e6 0x1c944738b1b126e 0x4f433387d90baa 0xb840d38abd0d12) (w 0xbe466589fc8e4b 0xafc39f872505ce 0x1a7c37080010442 0x1c9614f8c628dc3)) (q (w 0x1b84564869f120a 0x49c00087510e06 0x1c0e49287668dc3 0x13c439fc3eb0f51) (w 0x19bc4718995023a 0x1bbc1818c710cd2 0x94c4ac884705ce 0x88404f80bd0e06)))) (q (q (q (w 0x168c25b8e128e07 0x24a44738b1b0de2 0x1c4c3aa8e1b0002 0x40c01880370e06) (w 0x49c00080fd01ee 0x1a7a370c6e101ae 0x411086e11c2a 0x1c0e05e81a48dc3)) (q (w 0x8843de829f13a1 0x49c00087031c36 0x4da381c6e108f2 0x2f44c7401b8036) (w 0x2f449287aa8ea3 0x2da43d54767813e 0x60c6ba8a9e8f7b 0x10fc2e9801b0aca))) (q (q (w 0xb5421284a90b2e 0x1d543de8afb08d2 0x3dc08187670e26 0x6e06b800101fa) (w 0x1c0c00d87511579 0x49c370847108f2 0x3f407b87768037 0xb562808302824f)) (q (w 0xad43b5875f1b85 0x28bc6a64501920a 0x358c0988e170dc3 0x6c00080bf1576) (w 0x160c6bf87528e07 0x14064828501056a 0x20e43da871d111d 0x264c38e87528eab))))) (q (q (q (q (w 0x1d5428084891b72 0x383470887628a03 0x241415a876d0ea6 0x36ea3b3c09f1b0a) (w 0x1d4c6f68e111c1a 0x1dae04f84890eda 0x1ed47068e1110e1 0x1dac6c28767114a)) (q (w 0x438180c30a02 0x1c0e04f801f0036 0x1d9e23c8e170ea9 0x12cc20184b71705) (w 0x11e470b476b896a 0x1db438d88708edb 0x11e43b3876b072a 0x1c0c05c80bd034a))) (q (q (w 0x1c0e00d8001013e 0x1bc0ea88c50759 0x36923b3c12d00c2 0x13c427685e707e6) (w 0x23b6c4890142 0x1ad46bd47bd9c2e 0x24a4490840312ee 0x264c3a9846901d2)) (q (w 0x11c42448db91576 0x1ef600082210f7a 0x265448b83f10ed9 0xad4051860f0cde) (w 0x23b43b787b5111e 0x1ef43f188571146 0x28e00f80010a02 0xacc157850d1775)))) (q (q (q (w 0x29c41f888cb119e 0x1bc44bb86d30c1e 0x24a43908d4d0cd2 0x120424285350442) (w 0x4d43a445019c2e 0x12e42b80010096 0x1e4a3b6c135127d 0x41108b710096)) (q (w 0x1ad46bc868a8097 0x2b442508a2f1166 0xf84274893f0eda 0x8841d6468b9072) (w 0xfac3458870875b 0x6942348403075a 0x3a4025847108f2 0x140441c87b5111e))) (q (q (w 0x413e82210146 0x12e00d87030ece 0x27f2051c5010001 0x1a2e25b84cd145e) (w 0xdcc1ca843d10e1 0x10f6110868b0966 0x7c443883eb0759 0x694234846d0832)) (q (w 0x1ed421e847108f2 0x1d9c02580a3114a 0x2400d80010e06 0x10f609a876e8097) (w 0x12c051c0a30d3d 0x15ec2a581e68097 0x14d425284a109d2 0x692345c4850902)))))) (q (q (q (q (q (w 0x1c0e238847908d2 0xfcc33d8beb0c1d 0x19a417582e90972 0x353458d89370746) (w 0x1f8c06b888f1252 0x140441c88a310ae 0x1d9e00d80010096 0x14043b380f90dc1)) (q (w 0x1b86000801b0096 0x324416889a1111d 0x2b8c0d882350b2e 0x2b4437788b315f6) (w 0x13a423488710806 0x2f41f083eb127e 0x11e447683ad034a 0x140441c86e108e2))) (q (q (w 0x6c02580d70002 0x2df4501401b8146 0x370c61f88708097 0x32bc22c823d065e) (w 0x1c3c35583e11ae6 0x24a449089370e36 0x2cfc5d284548147 0x2c6c05186ab096e)) (q (w 0x2e455d81a51242 0x1b4096897f013e 0x374c58d40a38036 0x249c39643ad8e36) (w 0xa44105804500c6 0x12f42fd4501813e 0x1b8643388790f12 0xfcc3b3cb891ad1)))) (q (q (q (w 0x35cc3e788410f0e 0x1c3c38d89371636 0x1d9c2fd476d9252 0x1e243e9884510fa) (w 0x28d466a476790ce 0xa6c197816702f2 0x11e4242876708da 0xa7c157876d08e2)) (q (w 0x1b4c52385010602 0x85c11686690d7e 0x7244e989290e42 0xb9c17c82f505ee) (w 0x14060e482e105ca 0x12e43b3c5f513d5 0x2c6c2f2805f07e6 0x24a435f871b126e))) (q (q (w 0x28d431287928edb 0x8541088167042e 0xf6c1ee803b065e 0x1b4c1d689ad00e2) (w 0x24dc1f08b1b0e42 0x274c0f58a5c875b 0x10dc33e8b890bd2 0x375c47382b3055e)) (q (w 0x1bc429a88cb119e 0x1c3c6b987210da6 0x3c3aa47bd9252 0x1ed444789650eda) (w 0xfcc3de88571072 0x24dc58d8d7307e2 0x24842f789290e1e 0x2f46e387528edb))))) (q (q (q (q (w 0x23d44c947d3813e 0x27c05e87531b72 0x21e668085aa8fc3 0x16fc180830504d6) (w 0x302c14d8583053e 0x28d45bd81670a12 0xb32477c535119e 0x25dc0458b8905d2)) (q (w 0x27ac33e84e90bae 0x3a400783a30942 0x1ed4447875512ca 0x1f8c42b88a31072) (w 0x11b4201832f11de 0x12140d287e10e06 0x11c423c84890902 0x1c3c334801f0eda))) (q (q (w 0x248435a85ef1252 0x1c8436985d50be2 0x1ef470384b28eab 0x2c6c1f883f3096e) (w 0x2c923b6c71b126e 0x107c3b8877309ee 0x12c41b983990806 0x36e426689250966)) (q (w 0x27c05e87d30ea6 0x1bfc36f89210bde 0xcbc47747d38e3e 0x1c3c33487d308da) (w 0x11c439086d31252 0x1f4e23c81a50912 0x21c42fd8d2b1191 0x11b420c832f03e2)))) (q (q (q (w 0x229447680bd0e06 0x11c423c81a50fa6 0x1afc34c87550eda 0x1c0e00489291242) (w 0x17a3b6c0c91ba9 0x1c0a3b3c3f30ece 0x341a280c50103f6 0x28c2804703839a)) (q (w 0x1b4c47740a38036 0x24a439086690e1e 0x24fc04b84ee8a03 0x1e4c4478133097a) (w 0x1f8c451883911da 0x2fc236832f0a02 0xeb42388479034a 0xeb607e80f101fe))) (q (q (w 0x2c6c1f883f30f79 0x249456547bd926e 0x176437047d3813e 0x2bfc03f88908dc3) (w 0x13d4284868b193e 0xcbc51a8b7b02ce 0x1b84234846d0806 0x11c423c84890fa6)) (q (w 0x1ad436988cb0f7a 0x248439086bf0de2 0x21c203fc5351252 0x1a2e1f083eb15ba) (w 0x1e4c44784bd13ea 0x35c07b810300fe 0x140203fc0310072 0x6943e9846d065e))))))) (q (q (q (q (q (q (w 0x1ef423884790912 0x35a41c2858a8a03 0x8ac1138793145e 0x1d544fa897701f2) (w 0x228c42b87e31252 0x121406b85010f6a 0x1fc280868b126e 0x35c00d81fb075a)) (q (w 0x106c2cf401b8146 0x28e700875680ff 0x1ef423c8489034a 0x326200dc01b0d3e) (w 0x28c631815302ae 0x12c2051c4490646 0xfd402f4323899a 0x177433e85f91b42))) (q (q (w 0xe1600780ad0bce 0x366a1d6c08b0bad 0x77408f8151001e 0x1aa42f782af0566) (w 0x248449286250b16 0x15a460443f585da 0x22ec27b855319f6 0x94c0d381cf117a)) (q (w 0xb7c1708263046a 0x1b7c37f82e70c1e 0x24a438f8d4d0cd2 0x70c0c488af0fde) (w 0x140640688b71162 0x14046a682e70bf9 0x3632280c80d10ca 0x27d421885390a6e)))) (q (q (q (w 0x1afc1fb85e50b02 0x337a345c9290de2 0x1dd405082b10c2e 0x23dc4b28057026a) (w 0x22bc43187ef0f76 0xbac00f880d0442 0x4c444a883f05d2 0x1fbc44a868b0e9e)) (q (w 0x24842f788af10c6 0xba417585d50c82 0x20fc31287991a9a 0x24a4334860f0442) (w 0x147c5a3468b901a 0x22ec53e88c90aae 0xdcc1ca839910ee 0x1e6434584cd0966))) (q (q (w 0x1c7c31286990dbe 0x20fc40682211242 0x1b1c00d8501116e 0x5e40e145018036) (w 0x8b43a780630416 0xb8417389d3042e 0x14040e4801b1162 0x326a105c01b0d8e)) (q (w 0x111c1f9842b04ba 0x26c41808b1b0746 0x12f431280df1906 0x1ad4494866905da) (w 0x2aec2f2451f9242 0x1a2e098812f0e9e 0x12e42258385126d 0x25946b783a3094a))))) (q (q (q (q (w 0x1a2c3dd88f701d2 0x7ec44385d906e6 0x17bc49486bf003e 0x147c3cc89210d6a) (w 0x218c457883f112a 0xada1c2c0710fde 0x17942c080cb0a72 0x1a2e37886bf07ee)) (q (w 0x17741b9808d0949 0x17c02085f9007a 0x2c0c0d3868b0e9e 0x27c0078297046a) (w 0x1eec47b80e912ca 0xf0c038838512fe 0x7c28081fb04fa 0x1e6449086b50bde))) (q (q (w 0x218c45788950a3e 0x274c17482eb0fde 0x24a43348305053e 0x6c105883f116e) (w 0x12ec25c8de2807b 0x21dc1f585fb0b02 0x274c17582e9007a 0x1afc45788630fde)) (q (w 0x20fc45b89290de2 0xf600d88950416 0x6fc30e825b18dd 0x17c6a582110bf2) (w 0x7ec45787ef0786 0xe163a78063003e 0x1a646d08baf1729 0x1afc2fd84b91242)))) (q (q (q (w 0xd9404145dd9252 0x694236834d1306 0x21dc38d84710bba 0x259404f800f070a) (w 0x4c402087bb11ee 0x89c115874f00c6 0x1e6401e8217045a 0x218c3f788950a3e)) (q (w 0x24842f78501115e 0x6c45b820b107e 0x22c403881e4807b 0xf400d850110ca) (w 0x11b46db87ba8083 0xf2c0d2832f12fe 0x12cc1b98035172a 0x12dc1f5883f0f32))) (q (q (w 0xebc29b86b6869b 0x12ca1c2c57f0b02 0x8b43a780631bf2 0xd340858385042e) (w 0x17ec23884b70862 0x10443b83eb0e36 0x17bc34c803d092e 0x24a449086bf0de2)) (q (w 0x140445b88af10c6 0x105201ec01b0416 0xfdc3b34041811a 0xbac1748de28417) (w 0xd3652483030b02 0x13c436486c311fa 0x140617585e8870b 0x18522eec06d12fd)))))) (q (q (q (q (q (w 0xd364718669069a 0xab624382ad1935 0x1d3c15681350ee9 0x238c334834d045a) (w 0x22dc45788630fde 0x1e62156c87707d6 0x4d43a745f9899a 0x2c6c6f784a08c2b)) (q (w 0x1b1a30ec9210d6a 0x354201ec01b007a 0x1fbc44389250166 0x1872345c8af10c6) (w 0x1a2c370c925013e 0x1eec3cc8895097a 0x6c07e80f70206 0x1a2e01e801f01ae))) (q (q (w 0x1d561f98477126d 0x2cc05684b90ce9 0x3c43dd88f71ade 0x225428f83a30f32) (w 0x35c45788630fde 0x1d5449085ef003e 0x8ac6c94755907e 0x1894223858b044e)) (q (w 0x1eec3cc8b1305da 0x17bc3aa80ff01f2 0x20fc06b88871242 0x187405f87ba8eab) (w 0x1a2c3aa80d70dc2 0x6c44a827d007a 0xba404586168c3b 0x353437b8b4705d6)))) (q (q (q (w 0x218c4068a7d0442 0x17542f8871d115e 0x2aca3b3c8bb107e 0x149c38d893706a6) (w 0x302c021816708e2 0x112445788bb09ee 0x1b4c38f86ff117a 0x2594007809f0e42)) (q (w 0x20fc38e89210bde 0xe445b85030ac6 0x9f43458755006e 0x3c43dd84bb0972) (w 0x225430e84bd0f32 0x2332021c01b007a 0x11c418285d3053e 0x24dc10b870d05fa))) (q (q (w 0x82c1088add18de 0x22bc43183c31a7a 0x19a401b8031003e 0x982105c1fb1252) (w 0x3c105887718f2 0x17bc35a809f12ca 0x22dc490871d0ece 0x1d5441f801f01ae)) (q (w 0x12e425b827d0d16 0x1e6407887bb0976 0xd7c45d803d097a 0x225430e80430dde) (w 0xab4499420b8036 0xfac3dd883f11ee 0x11c466442ad90ee 0xd341c2841b11ee))))) (q (q (q (q (w 0x235c2b683e1065a 0x218c3f7856115ba 0xe443288b1115e 0xbf641f80370062) (w 0x21dc1f5834d1a4d 0x218c3f7822105fa 0x1eec44a883f115e 0x121c0508c92869b)) (q (w 0x36441f58775070a 0xbf46428877055a 0x85410b86ad02f2 0xd3440685630422) (w 0x3c43dd80430416 0x12e425e84bb0f32 0x218c3f788950c3a 0x7c06b88b7115e))) (q (q (w 0x20fc01b80310072 0x6c01e868b0eaa 0x27c49d404384fa 0x1eec492858b088e) (w 0x3e441f879905da 0x6c345804301fe 0x6c363803d01ae 0x10e07e86c6807b)) (q (w 0x109419384391851 0x50c0a285908417 0xbf62058d1e855b 0xb942b1831512f1) (w 0x82c130434d8396 0xe161598d348417 0x18e2212c1350e81 0x2b2460f85fd0076)))) (q (q (q (w 0x18764de8de08873 0x1762345c2170be5 0x12a356c0390062 0x31ea025c44901fe) (w 0xcc4bf470d89ee 0xb3221cc439183e 0x19bc32f83011276 0x1d561c989088cbf)) (q (w 0x84c10a819f0379 0x1d9e07f8930837b 0xb923dec0731c11 0x16bc03f47e18392) (w 0x18e6081863880ff 0xf5a406c38f0959 0x1192465c313062a 0xaf2466c3170626))) (q (q (w 0x25e4631829d0172 0x23b60ab8153028e 0x30d2477c221040d 0x51c263490d9862) (w 0x20364068b22898f 0x27da48bc2210af9 0x24ee575825301fa 0x18e24c1cb851589)) (q (w 0x8b43384639872a 0x25162b489448ce3 0x51c4d0c1531889 0x3fc5e549a9829a) (w 0x22fc4668aa29387 0x27f60e48c2093ef 0x280e18c831712b5 0x2ea2517ca7b1475)))))))) (q (q (q (q (q (q (q (w 0x1e743db4a6d807e 0x128254fc7ad0f52 0x30a255ec03f01d2 0xfc2774ac5817e) (w 0x1b8607486e09597 0xa32568c08b12f9 0x2eaa146c03f02da 0x2af454f4a439486)) (q (w 0xfc6df886a953f 0x2c4e09a876295d7 0xfac591c03f171d 0x2da601f89f4967f) (w 0x24b45b8c03f17a1 0x2de6028800a925b 0x2a425bec3eb10d1 0x1e525c1c471096e))) (q (q (w 0x2e1601f879d0ff6 0x2e3e23480bf12b5 0xfc38f8a1b1709 0x1e1c5498762970b) (w 0x3772549c03f10ee 0x100c3db8469013e 0x286c6678b8509b2 0xfc49085ef0e3e)) (q (w 0x22ec5a98770974b 0x24843ce8995113a 0x264c58d4771807e 0x2c6a5a9c03f1112) (w 0x12dc3b84bab9b76 0x1dc609784b716a6 0x21a45d7c51f0f0d 0x21ac43688410f9e)))) (q (q (q (w 0x37dc3c64bbb807e 0x26546df889d1797 0xfc38f89211436 0x2f1c2018b8497a3) (w 0x22225c2cbbb17a2 0x2eec5c28bc7970e 0x2eaa5c2c4b7007e 0x21bc5e4834705f6)) (q (w 0xfc26884b710d6 0x26542fd889c9757 0xfc25b89210f3a 0x13442678a430806) (w 0xbec5a94bab9756 0x2eac4468bc9068e 0xbee5c284d1096e 0x265401f812f1b7d))) (q (q (w 0x12dc4358bab9242 0x100c5c28771007e 0xafc17d86ef171e 0x21043e78bae85f7) (w 0x2e9401f886b10da 0x2e165e388688ee3 0xfc17d84b70ee2 0x331446c87ae8ee3)) (q (w 0xfb42124b8f913a 0x12dc58d89f51326 0x1bbc4ad4ba5807e 0x100c2348a43017a) (w 0x26545c78dbf153e 0xafc38f89211436 0x133c26884b7007e 0x12dc5c2877105f6))))) (q (q (q (q (w 0x272c08e42fb807e 0x248c5c74771807e 0x22c2234923807e 0xfc17683f5124a) (w 0x172c5c643f59982 0x35c40668a929397 0xa9c5d140cd807e 0x1fec1808265010e)) (q (w 0x286c47e81dd021e 0x111c35489d30c12 0x37c176871f0baa 0x12dc44b88a10f1a) (w 0x1f4a043c03f0b06 0xbb45d48301056a 0x27c38e87770f76 0x23f4250840308d2))) (q (q (w 0x112438f85d51436 0x16aa087c03f199e 0x23ac43c42658e16 0x225c180830505d2) (w 0x1da2250c8a10fb6 0x1284304c2b5025e 0x175449488fd0e1e 0x228417d85831396)) (q (w 0x2f1455e44a1807e 0x1c7c4928a1b013e 0x21c25087af01d2 0x134a043c03f096e) (w 0x2e3427f83bd17b6 0x21e04388888943 0x286c4ca85fb0199 0xfc25b871f1242)))) (q (q (q (w 0x1f4e1928ad6819b 0xbb41538d9d0601 0x21a444a878b1032 0x1f4c25b8ac5019a) (w 0x33604382fb0942 0x22543c583f50f59 0x43c424888b0fae 0x33604384b7019a)) (q (w 0x21c01f84b71755 0xfc370410f819a 0xbee01f89f50e7e 0x21a21fac2af0bbd) (w 0x43c25b82fb174a 0x1e32043c087019a 0x1ed2066c03f1722 0x24445a9410f96f6))) (q (q (w 0x2f2c43542fb911a 0x12dc38f8a1b113a 0x11c425b8a91007e 0x2d0c22346e1810e) (w 0x37c176840311ce 0x22843c680cd1136 0x1b842508a91007e 0x3360438471096e)) (q (w 0x206405e8a010035 0x23f4180829f054e 0x13b411086c90002 0x22243c582ed17d2) (w 0x1f4c24a80cd112a 0x21c2208471096e 0x2dac40d401b807e 0x167c04f80bf046a)))))) (q (q (q (q (q (w 0x251c20185a315be 0x226425b89230f3a 0xad401f889d10d6 0x226a066c8a10ed2) (w 0xad40668ab11bae 0x22845e489110ed2 0x134404384711132 0x1efa066c03f0036)) (q (w 0x2e0c04346e1807e 0x6c26882fb019a 0x200dc087096e 0x1fcc18240879452) (w 0xbee01f84ec819b 0xc6418b85c70b35 0x5b439a401b8036 0x36ec54844d18e92))) (q (q (w 0xfc31e47bf90d6 0x239e4bc8a5a8c7b 0x1052388c4030e21 0x52416e49238902) (w 0x1f424e5cbf912f2 0x8846b049d381ee 0x1b1629986c49453 0x28ea521c03f170d)) (q (w 0x11045b74a5b89ea 0xb9c3284a938876 0x25cc54fc301042e 0x283a4b9c03f054e) (w 0x2bf21d9c3bd0766 0x19ac30743bd854e 0xfc4e84a0f877a 0x10ec2228cec93a3)))) (q (q (q (w 0x2af61108204888b 0x7340a64ac5808a 0x9962f4826495af 0x13bc27683e31245) (w 0x1ad426a84d90122 0x1e7449489210d7e 0x20d425b8449107e 0xfc416883b1066)) (q (w 0x135600d88310b06 0x120424288fd1ad9 0x2db436482270456 0xe8429a85fb1ac2) (w 0x20d441687c5096e 0x20cc3c0883f1052 0xfc00d84a11072 0x13b454984d289db))) (q (q (w 0xa9c26a87d30942 0x13b600d883f101e 0xd1c2b286c5121d 0x2f2441684b7171a) (w 0x198a362c01b106e 0xc046d6892384d6 0x89c11588fd11e6 0x17ec6b086c90d82)) (q (w 0x20d441687c50a6a 0x42c41f880f054e 0x13b436284b71072 0x135600d883309aa) (w 0x2f4a276c03f0e41 0xd642408a1b0156 0x2c6c38f89250746 0x1ea406e803f13ea))))) (q (q (q (q (w 0x21b443488770f0e 0x380c4fa46c190d6 0x1c8601f886b0f7e 0x31ea3dfc03f1b29) (w 0x1b8c27a8973034e 0x1754391859b11fa 0x1e7601f879d0806 0xc1410b8b050d95)) (q (w 0x22742fd86c911fa 0x1efc00085c70f3a 0x1e7601f82a7096e 0x24a601f8b871141) (w 0x8b458289b314b1 0x1ffc47e8305042e 0xfac2778d650d92 0x24a4153879d1112))) (q (q (w 0x2ffa277c03f096e 0x13bc390479d8176 0x1eba277c4d5096e 0xfc3c6889d1616) (w 0x28dc32847219486 0xc14180821705ce 0x17ec3ff86c911fa 0x225444482a71aca)) (q (w 0x112427786c10e42 0x13be26a8583096e 0x1b0640a8b871035 0x13be01f84b709de) (w 0x138c24f879d0929 0x1afc50b86af16e2 0xfc1bc83eb0bf6 0x205465f8a0e892b)))) (q (q (q (w 0x21dc6cf88710a6a 0x19ac0b683bc8d5f 0x3594307889b11d6 0x36d43dd4721854e) (w 0x19041038de70266 0x35942fd8a790d92 0x88439088a119b6 0x1c8601f86af096e)) (q (w 0x206c41085351451 0x1abe3578721104e 0x1aba390ca9f0609 0x134c1d98001096e) (w 0x13bc25087d31526 0x2282277c03f09aa 0x21da357c03f1b2a 0x435787bf170e))) (q (q (w 0xfc17c84b71396 0x13bc26a84b70d82 0xfc49a44d5807e 0x1b0667786be89df) (w 0x1eda3cec03f1639 0x2c2c3d147ff9532 0xfc3c0882d1076 0x1afc2208b709253)) (q (w 0x1f4c49485fb092a 0x20b41bc84b71066 0x110600d883b1062 0x24546b280871071) (w 0xdb41b0875d056a 0x20cc1f5892d091e 0x20ec1bc84411792 0x20dc418882d107e))))))) (q (q (w 0xfc26a801b096e 0x88415a88de810f 0xdb643b876315d6 0x110660e803712b1) (w 0x171c4f9814d1681 0x135404382530b9e 0x20cc250803c810f 0xfc00d808709aa)) (q (w 0x20cc362803c892b 0x6c04384d5092a 0x2fc3894495807e 0x16c17388e48b8f) (w 0x28c3d784410442 0xdb4389809f007a 0x28e01f85c7024a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,2312447264809442618846977190068263),(2,14794586003383372562438),(3,1026919682631073931),(5,9664806928),(11,6937391252185562137352696987500616),(13,8966113035201688485947),(30,126456118911070),(31,95),(32,282280555275775397087943393303),(33,102815008776312),(37,986406528176349339),(63,133605092925618),(67,73450877613230597279957186),(75,7159938206510048107438206009753629),(76,1094492921246490777),(78,534855084556336815274632355976),(81,4929195051092790893064069445779548),(87,1040455771757142191),(102,175934075502640),(106,117269494108169190139822114),(118,122407096840672632358789126),(119,129207784546474),(125,120409073991837),(131,981871590655615119),(132,1040418382992457758),(135,108207347069418485685207070),(136,25942769225122153660684405521167855167062856146970),(147,842258351797813276),(158,1130531),(163,13020487818),(164,13020520586),(165,102266796671155),(166,1859722),(167,13578425000093626638381),(168,14905419600110310195234),(169,13020504202),(170,13020536970),(171,13020602506),(178,107214464712872),(185,10846928735012546469894),(186,10847144907794660253702),(187,10847144912192706764806),(192,100067236446375),(193,126455515512999),(194,126456052383911),(195,126456052433063),(203,12212194965348715659298),(206,1089998118585032911),(210,1753174),(215,12322888959833724805134),(219,163425616307353245215308726278),(220,10994736874783114616842),(221,10994736881380184383498),(222,68915671633582329186009230),(225,8412557571358463312011),(227,1058466322915647630),(232,8707921672960638042284),(233,1053944579064430763),(234,113259362132049),(235,1053944578930204810),(236,1053944579064422538),(242,68916852324289933571375243),(243,61146942240142593863819813062277922882),(246,1026919682966642856),(248,564566854535812134930235277466),(252,1657381842778980369),(261,8929260079450915717270),(263,792729752825872427),(283,1914089222441812010),(286,12618090910408166268950),(291,1378133375638200343),(292,11289920813158069854226),(293,282270278373146871828672757766),(294,8966135536155247419546),(298,1053962173263995018),(299,133053122248883),(300,133053390684339),(304,1035946125889749142),(306,62476170255734852596577957397422997538),(307,931043344108455660063375917129),(310,126034796609696959604080660),(312,851274341038809102),(313,270248416456818714),(314,8966135553749580988598),(316,1585333595798102089),(317,120410080518298),(326,463901001343385614),(329,828762948696850455),(342,203417369329699),(347,36269877760486248263516184),(361,486445940870938703),(362,270242369075757094),(381,193520556802136),(382,111829881547431942942285874),(387,133055739773139),(398,14499591248083033849922),(401,120410617389210),(408,297137346941367964621597106216),(414,12027664488512367419398),(415,12027736546106405347334),(416,12027736550504451858438),(421,932341891634380939),(422,8670987630975357501578),(423,1040450275608436886),(431,133605830877365),(433,128107534688406),(439,4243233078744483151910),(442,2028466290842674116885172300431366),(445,127007620407462),(447,12765628834200420605963),(448,12175256455500821782538),(449,12175328513094859710474),(450,175929980952593),(461,71032730812578761746538634),(462,73148646149317541103878282),(463,1582191371073917348503010435743750),(465,436900847008981018),(470,117570471157442691138142214),(473,1058467422225785007),(474,43433863667734),(476,265738769112735770),(477,1094498968963571890),(478,127248408177052279909048358),(479,3800452647788931833870),(506,117270269065076169429549090),(508,1040455772025569454),(510,14027440272),(511,113809185431582),(514,2028466291749516060052333485178886),(520,2332724721747607905148502559416349),(521,14942268070955837972498),(522,282280555275775397087943393298),(523,12470512453668838203410),(528,119861130461395),(529,8043483056850581823504),(530,981871040697942032),(531,133055538446547),(538,12215115830),(540,599229174639565999459586490507),(542,1035914235689615384),(544,1094478076094898315),(546,1094496219781619895),(547,423371354281492506),(550,12617969311018801094687),(551,7600896314770914394139),(555,1504255607157899278),(558,8412692696942356586638),(563,118761685803158),(565,968389381894357081),(581,2434136767347830231678982132613144),(584,14564376728),(585,7626485626920758319577906935300162),(586,73450397984372232077983930),(588,11584825526706189361181),(592,4929207435329440567276729204752540),(596,133055739748507),(611,1040449725315694730),(613,2150183021712667094620374800023562),(616,8486322008206566809616),(618,73450397984372232077983926),(619,1585320401323089937),(620,12765628834750780792858),(621,3579082725447916797974),(622,12618090910408166268998),(623,100948885029553636389298190),(624,2914801762269296582678),(625,12322906976431257542726),(626,1288077325875011598),(627,3579078221848289452046),(629,73148092724462484783751307),(630,420),(631,113259899002972),(633,8523422700980246069390),(636,194620672491619),(637,194621209362531),(638,194621209395299),(640,123616354679162591376637986),(641,16242229475),(642,16242262243),(655,247617327776599459448641306653),(663,3948026603128125538351),(670,13208413748962376736809),(671,117570471193471488694116358),(672,981883686357368922),(673,13282196222757367775272),(674,15638249640),(675,15638003880),(679,8634058129426230091926),(693,32947139713123221101887532),(696,29922832695026112912244742),(706,123617129618055172626784290),(709,53330340937759),(713,544988887534731320),(714,134706483552362),(715,16443400371),(725,113652751966364216383176756),(726,1675405039931916340),(729,1089970077414260850),(746,3539038),(747,14351864145614343323654),(748,1035945575932575886),(749,14499438098204019736582),(750,7932924206644854997131),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,14942159955973048975366),(754,1585320401457315857),(755,15089733908562725388294),(756,15089887040847405711394),(757,3449143),(758,176478864670768),(759,3514655),(760,3547451),(761,873795096478564507),(762,3186959),(764,121510732693532),(765,193520556802127),(766,873801694353506442),(767,3514641),(768,16616688737389691836617105506075492358),(770,3514649),(771,846779545692659851),(772,716158660535648313),(773,3514653),(774,927841585306673206),(775,21475295279),(778,86321931419664),(779,2089335797133173826439968242941962),(780,3547423),(781,14499591230488700059682),(782,8670987649120252543114),(783,14794739135668052885538),(784,3187043),(785,3187015),(786,51681006321693),(787,3186983),(790,491567),(791,3186987),(792,1630361895557636173),(793,3724368744495445259213762556098501381221564482),(795,8412670175645416308881),(796,8929210537655454359691),(798,303),(800,3547439),(801,14352080331592878678034),(804,3219787),(805,2892087),(807,409871001766641678),(808,7158183480145401471146),(810,3547447),(811,11437499272096421175334),(812,7158183480145401471149),(813,7711671380097067376783),(814,544992185666625561),(815,15791237168294584082458),(816,87421510336535),(817,247606446115881701997610811420),(819,1130563),(824,57179973812241),(825,842269899086766219),(826,2028448957264014187361744988487686),(827,3318087),(828,3318091),(829,14942313105852063088706),(830,15052993570294320398402),(831,3318099),(833,3318109),(835,3187019),(836,1130597),(837,873794546387083313),(838,10604331038),(840,31435871731116696058331150),(842,26599578134329822517215302),(843,481935193277063182),(844,3514703),(846,3187027),(847,15436169318),(848,12507189738243388162054),(849,3383639),(850,27506309415048039130251290),(851,3449175),(852,423371354281426970),(853,3514711),(854,1035945575932190859),(855,6442901551),(856,2842911),(858,3514715),(859,247616118703174372530829410332),(860,16241475698),(862,10470113308),(864,353),(867,1130616),(869,15704604778),(872,87421577068602),(873,3449191),(874,13872496536163193389109),(877,297137347494716228791800496162),(878,3383659),(879,3416427),(880,14563418204),(881,3481963),(882,1040455770481934478),(884,8670956117324985655441),(887,15705358563),(889,1094495670428688586),(890,1040456873416392902),(891,94904624852840169098043423),(892,8966104026902922125513),(894,810742502202261534),(895,3416435),(896,3449203),(897,1058470171944280203),(902,109412029908202684592807978),(904,972895727079022663),(905,8966153550553756844182),(906,1288077325875011610),(907,396364600662482975),(908,117660227076154),(909,53332622901327),(910,423388396711567382),(911,3407966),(912,11806790008317905551416),(913,3473502),(914,106664909946937),(915,27506272499040244306853919),(920,100949254004974105169363023),(921,3984933620768070565905),(927,927828391167139870),(931,810742502202146832),(936,824242854582894678),(938,71032804604059206437519502),(939,10201677848),(940,194070782279728),(946,117657945710681),(947,986402128519151755),(949,542278793642921174728488706070),(950,968390482211291161),(952,2066283055127776673814),(957,1026919683100868776),(962,175925820325917),(974,50583642456090),(975,289712427268387664956875931682),(985,1040455772025569327),(990,113811198828682),(991,8120623151),(993,1058448728716075162),(995,12483379258),(997,8633923006042299809964),(998,1441218404903411729),(1000,13825556558),(1002,963869287847886934),(1004,14630862938),(1006,873797845257543823),(1008,842270998598467723),(1010,1040455773166624918),(1012,133605831123122),(1014,3837359668178394415152),(1016,70730683825120790760251596),(1017,12215058489),(1018,1058460275534569670),(1020,129206509478058),(1021,104575551798932480008347677),(1022,932341340804661275),(1023,8634058098081557733406),(1024,1040455773099507878),(1025,202325776531504),(1026,13872771265090003206240),(1027,1094503917638443174),(1028,8375664084311025746090),(1030,8634067138824709456011),(1035,202317119479825),(1047,963872582959571002),(1059,1094498968896454834),(1066,8634058125577939419334),(1084,7626485626920758373605707690156066),(1088,96768768655375),(1119,1094495120471548102),(1120,95667176079409),(1121,1639370194860736556),(1122,11678122033),(1123,1058448728514674830),(1124,1504255607157899334),(1125,13960339651),(1126,14497276099),(1127,196819561537571),(1128,1026942225639678146),(1129,15839617219),(1130,113813010628689),(1131,113813011112078),(1132,12765561280205473407007),(1133,873801694353678490),(1134,11142049619144025038865),(1135,23689887792),(1136,3383655),(1137,3383583),(1138,3468258128225397555214),(1139,8633950027639795433610),(1140,8412701700842472407194),(1141,15435898976),(1142,106664910119050),(1143,166029410222094),(1144,87420905979928),(1145,3449209),(1146,1288079525166702614),(1147,86446239720618523519361046),(1148,783720354011021455),(1149,1058459725644046478),(1150,3547457),(1151,10551947485560669921311),(1152,19260702768),(1153,15052930516600733884422),(1154,544992185666699311),(1155,3383599),(1156,68916852324294334302339214),(1157,837722313356206107),(1158,127008761389254),(1159,1094503917638443206),(1160,8412692696941886718105),(1161,3088737),(1163,202317388120111),(1164,269902968788123804504984715298),(1165,1693419988130259032),(1166,3579082724899234766870),(1167,11142297321521979711530),(1168,3506270),(1169,289708194589033360018655952924),(1170,51679127093270),(1171,51679127060494),(1173,1089954680828477532),(1175,8929066404873380405418),(1176,932332544376094859),(1177,3579064711049407315990),(1179,53332622901328),(1180,1058466873409683661),(1181,8966085996559346163851),(1182,3383611),(1183,1035907085978312785),(1184,711647912471961630),(1185,8929066404873044705419),(1186,18112901908010467600567090409097199650),(1187,544999332895195192),(1188,3481959),(1189,104576031436796394391986205),(1190,1040449725315760270),(1191,842270998598623371),(1192,70730646787499311108415630),(1193,113810124955694),(1194,8412692695292820635790),(1195,8744526850458294542350),(1196,1094478076094898346),(1197,1094498968359354550),(1198,544992186069549104),(1199,114363101986887),(1200,11806898077660827050040),(1201,121510666354899),(1202,1288079525166702606),(1203,129207784399021),(1204,129207784300717),(1205,1040440377856114857),(1206,87417617055760),(1207,11142315338119512449038),(1208,70730204160228680669446282),(1210,13577348622738778431536),(1211,15200662105624205197360),(1212,13020586122),(1213,842269349196808334),(1214,282280554095039643588122443794),(1215,968374535870169230),(1216,1396182408629731366),(1217,8929264587446643253417),(1218,833262149740863630),(1219,2629947),(1220,85772108242972),(1221,28411527860064937010446350),(1222,1044962122311065775),(1223,14362427478),(1224,4464548966684787441689),(1225,981868288160776281),(1226,3514721),(1227,2892097),(1228,3481935),(1229,2744623),(1230,10201276503),(1231,3579078226249758760989),(1232,1040455771757002890),(1233,3416379),(1234,1130592),(1235,1040449725382910154),(1236,15503736970),(1237,3481903),(1238,981886983817895994),(1239,114363102445583),(1240,12765583798204147130397),(1241,96217938911248),(1242,4746653365566915461932288912244874),(1243,986391134476787871),(1244,5829855740962542395422),(1245,878304192523108507),(1246,14765744323),(1247,3383607),(1248,986391685037965471),(1249,1058466873409265803),(1250,3209985700644386029599),(1251,8633913992245169840270),(1252,1292563332980850710),(1253,873801694353678493),(1254,2810143),(1255,1292563883072307222),(1256,458799),(1257,927844338112880718),(1258,12214943798),(1259,57128644878783260614418486),(1260,118209782210698),(1261,117570471175457090184601610),(1262,1040432131183337622),(1263,1026942225773822146),(1264,117659958714422),(1265,2892119),(1266,8486321992267675230262),(1267,12214599737),(1268,932341891634380959),(1269,14315123807345938333762),(1270,133606032556210),(1271,16309330098),(1272,125908511481958),(1273,103366643826827),(1275,601708682971479263127449272524),(1276,481917598876016666),(1277,1589797059895279630),(1278,8486344547104015368331),(1279,102816485359786),(1280,1040432681274695830),(1281,133603750527158),(1282,102815008776282),(1283,8670811988390934077609),(1284,788217356300238987),(1285,842269348257251467),(1286,14430003350),(1288,932341340804694166),(1289,175929981108249),(1290,1094504467595583658),(1292,2892111),(1293,3416411),(1294,968388282987126926),(1295,2744607),(1296,7674777888649368551568),(1297,126458200129735),(1298,1058470170803527855),(1299,990912328639307915),(1301,1040432130981970062),(1302,64685206127272410331078795),(1303,581900130410798836606309752970),(1304,1089973374874959933),(1305,15503745190),(1306,1612355193964904486),(1307,106665178685611),(1308,3468240113826888073230),(1309,8670987639222433071242),(1310,8633787858466026315806),(1311,1058466873409249419),(1312,1053905541636317280),(1313,6510313551),(1314,963141229284199191599173033999),(1315,932347939015483531),(1316,3481969),(1317,819742553892372496),(1318,14295900304),(1319,175925618925585),(1320,129758144512139),(1321,3039543),(1322,113812742193233),(1323,102816753819802),(1324,106664373108874),(1325,8670879544034477555811),(1326,1657391190574424112),(1327,2028404386284037923462673126735878),(1328,2028404384168011861222355525255174),(1329,2170465435547780508135207559380998),(1330,1693488165703065656),(1331,13872496542212319518776),(1332,11142315338119445266446),(1333,1612380482732572742),(1334,100066161819678),(1335,128649974456375),(1336,1657391190574424111),(1337,270242369075757070),(1338,8633913992245169733770),(1339,1040450824424702118),(1340,10201014327),(1341,113812541137055),(1342,1053944579064004651),(1343,123615100291544634567647238),(1344,12064621012759039246370),(1345,914332989542072475),(1346,1896078671618916402),(1347,11031603344631304355874),(1348,7933036814229268979851),(1349,129207784136843),(1350,1058466322848465038),(1351,129207784038539),(1352,6510313560),(1354,175929981067312),(1355,13577348630436500594705),(1357,1040455773166624934),(1358,1058448728581857422),(1360,8117553794562399854746),(1361,69823878766432928203858114),(1362,13086695479),(1363,13651108582383788974135),(1364,8412701701392228221122),(1365,13355929156955920621615),(1366,8523413693780991590574),(1367,1058470171944542378),(1368,1094503917571219657),(1369,247614002861602096447494873094),(1370,103915594293390),(1371,96218677321870),(1372,11585073225236054728730),(1373,14362542169),(1374,166029410254862),(1375,1089954680358510679),(1376,986391134678106271),(1377,96768768655499),(1378,166035852746794),(1379,792729752825061391),(1380,14698438810),(1381,193520556802128),(1382,1058472916629209118),(1383,6775131975356348764950071230414920),(1384,282280554095039643588122443799),(1385,1058466323049865370),(1386,1396207697464320022),(1387,129207851409579),(1388,972895730905194646),(1389,1094495120404332698),(1390,114363102093451),(1392,1666447868322136114),(1393,8929260061856581927062),(1394,118211594494102),(1395,8966144560948835467414),(1396,99517681959056),(1398,12416557208),(1399,3023159),(1400,166029410254886),(1401,1058442130840871051),(1402,1914089222441615402),(1403,8634058125027780444298),(1404,126456253759655),(1405,1035928531555958934),(1407,1094477526070509718),(1408,1094477526070542490),(1409,423370803921633306),(1411,788221754682196046),(1412,1094495120471548054),(1414,1058466322915647686),(1415,463901001343246358),(1416,6715398548333900587023),(1417,927827844632526872),(1418,1094498968359362743),(1419,124807925784691),(1420,1288072926217846801),(1423,124809268289739),(1424,1099011915513651410),(1425,14831853648),(1426,7505387856700126030729720984199195),(1427,10551960980964509982742),(1428,8412701701392093954202),(1429,1878064824006098994),(1430,564565645462391544464620978314),(1431,1040449725517127830),(1432,262471398731836522570574807046),(1433,1094503917571096746),(1434,1693419987324829721),(1435,129207784661197),(1436,129207784562893),(1437,936862535235395729),(1438,544992735825428536),(1439,14831853647),(1440,1099011914909311159),(1442,3579064711052628934726),(1443,423364756406353958),(1444,423381797762678801),(1445,1657384043480358991),(1446,1058448728715903115),(1447,8966176068551893532811),(1448,968374535333167134),(1450,193520556769359),(1451,59378997100592),(1452,7600878300365559554063),(1453,13355924648406880313355),(1454,11437373169657520209951),(1455,28723388447),(1456,14315123789751940145186),(1457,122407096840658888262115334),(1458,1058452577610784939),(1459,36574286156395327020269648),(1460,6510313552),(1461,423369154989801494),(1465,1657384043010449455),(1466,986403780672577675),(1467,14161338506),(1468,648594217945653263),(1469,1612355193965133894),(1470,981897974974726225),(1471,824256049930616982),(1472,123616539322239865447612450),(1476,1842027226665984034),(1477,103916332564659),(1481,4243215057748501389391),(1482,12322888965331752706122),(1483,8744783628215627874498),(1484,1040450275608510671),(1485,12618090908207934595091),(1486,120406858768467),(1487,262473514573395310948597170186),(1488,10551974509357457203214),(1489,2454453842596057850413397265711122),(1491,120960976576539),(1494,68916852369334729495330955),(1496,2028404384168196360188290884845583),(1497,990912328102273183),(1498,986403780672577695),(1499,851283146058317978),(1500,102816485294234),(1502,819754099772031033),(1503,13208386729564038815782),(1504,2068998919981883390543564107759622),(1505,120410079993883),(1510,1058466873409495179),(1511,8120623152),(1514,8929206035155875692742),(1515,1094503917571219669),(1516,1094504467595583690),(1517,133605831139541),(1518,972895730301067417),(1519,1044962121573015718),(1520,133605830860978),(1522,1058449279075868826),(1523,12322848430735546228806),(1526,932356186829086859),(1527,916177787583101432530488442964),(1528,1089973926376063130),(1529,8486430102296889712670),(1530,13651113095329265180691),(1531,133605830910133),(1532,846779546028187787),(1533,1058449279075721355),(1534,109411734719749163661615131),(1536,118761684885527),(1537,120960977158219),(1538,134156727894211),(1539,1094477526137757862),(1541,1089973376687325334),(1542,21476352048),(1543,18112901908010467452966108524538298402),(1544,8929070911221921120426),(1545,522480785271013458),(1546,111229698818180833809653831),(1547,581900735058207613704614723754),(1548,10551960978765486702617),(1549,2069053383298060412922936460328966),(1550,1094478076094898330),(1552,1035927981598785678),(1553,1044962122311327951),(1554,1058466323519676623),(1555,71032804635587153480974530),(1557,1058459725174284427),(1558,1666430276136091730),(1559,262466865186225991416331493382),(1561,579425459663930110100766834826),(1563,8486466158037581283467),(1564,4219253764885110406635521900691482),(1565,1044962122311000233),(1566,8412701696994047139994),(1568,873795096478441611),(1569,1058466322915647503),(1570,127008760987814),(1571,1414162721406165018),(1572,127006881923177),(1573,8966176086144348250251),(1574,1058460275534053515),(1575,842273196547989558),(1576,936862535235526801),(1577,133055538471123),(1578,21476384816),(1579,2028481146123219314910669719347234),(1580,932345188155777078),(1581,1040428282691272873),(1582,936862534161621046),(1583,1288079523287638030),(1584,69823878752919380542677186),(1585,106664977424522),(1586,113259362123857),(1587,113811198697502),(1588,995409330659524750),(1589,133056342933609),(1590,128658296356969),(1591,98967590600824),(1592,8671005660219421343883),(1593,107214665932886),(1594,103371201321300480420937750),(1595,129666223359703027364331542),(1597,13355924648408021327914),(1598,927828395059970191),(1599,968375087236792473),(1600,13651113095330339184727),(1601,436900847009005597),(1602,124806650757288),(1603,8412557571359201657000),(1604,1026919682631073959),(1605,65893947393870761792094364),(1606,1693419988130259000),(1607,8670843516337842946223),(1608,1099011914909573335),(1610,7674777882602323132555),(1611,1058466323049701515),(1614,411078048925814595148352666896638757109794),(1616,7932924197298468274200),(1617,711647909250457630),(1618,1058442681200525451),(1619,1040432681274720431),(1620,114363102224523),(1621,69823878640316744065187990),(1624,8523364137141049614495),(1625,11437499272096421175318),(1626,102816485359770),(1627,1040455771018879144),(1628,1094495120404078731),(1629,810742502202212376),(1630,927840490828922958),(1631,8486430115490425069607),(1632,981870484633411611),(1633,8486484121854260568154),(1634,981897975645864011),(1635,8633913996085943459883),(1637,119857237540957),(1638,963869287847886937),(1639,711654509138894875),(1640,6862891406993494630427),(1641,6862837345655286128655),(1642,1035926881885814886),(1643,232756908816962640674497576974),(1644,10551974491763392094230),(1645,1035927977906790439),(1646,11437373169657520111647),(1647,3367548648892260790728930442054176270729756678),(1648,7895891077218414886959),(1649,21475328047),(1650,927794302950825999),(1651,65889888668765151050661916),(1652,10551960991960700018710),(1653,3468240113277132259345),(1655,413),(1656,1058470169058599051),(1657,1950125162796302374),(1658,491568),(1659,321),(1660,491576),(1661,112443752355270242096021554),(1662,10884029392041627942946),(1663,4243174508307478405146),(1665,16616688732437931716369072554770653190),(1666,747805852612901954708832616486),(1668,8523269561548874842287),(1669,6863017558368784269427),(1670,503637843795665278203456558679590902759458),(1671,549957784193497929607120731413282958934050),(1672,458800),(1673,122406174417886809864421391),(1674,11142099159290017587238),(1675,10847144907794660253719),(1676,1040432681274704047),(1677,8966176092743230144678),(1678,581900735574761486513669161099),(1680,2454441465010640245104871706296354),(1681,1094503917570941109),(1682,936862535235256395),(1684,8929061902373466005673),(1686,1058443230822129803),(1687,100066027577372),(1688,8671005660219421614219),(1689,51680335159311),(1691,175925551767569),(1692,3209985700644520189978),(1693,247606446115877198397983440924),(1694,932341341543014539),(1695,3468258127675641741329),(1697,5756032695184325312527),(1698,51680804986897),(1699,788225053955334286),(1700,842269349196734606),(1701,824254950418817166),(1703,1026919682631098536),(1705,564566551012904980684949651611),(1706,103916399558752),(1707,123616354679158742280585245),(1708,15369650290),(1709,12027736552154121953286),(1710,100065222270992),(1711,1062978719373934731),(1715,487301631484064890391735115939970007236679),(1716,123314123386407213708361757),(1717,175925618974749),(1719,29319919527921814218432543),(1720,8043708243427744768027),(1721,206716307021912),(1723,96725208226832052948164622),(1726,8043744286519219970071),(1728,1932094270001618958),(1729,15571148995),(1731,986401580642426958),(1732,6863008500583537827867),(1733,986401578629161038),(1735,118477903405421912725274630),(1739,16949685320931284633034605010952142854),(1740,102814874558560),(1743,113261912113209),(1745,539769061058762446553242501160),(1748,7018293135022669957784852675117087),(1749,108203104088588605979025455),(1750,13872987473606244515896),(1751,1053944575439527979),(1752,73450656238788712510881960),(1753,7600896314764337471503),(1756,837753100084912186),(1757,927825092632322126),(1758,5608458783281008812048),(1760,71032730817082911062605962),(1761,299615947693400735936594772034),(1762,5801279234161443803742943219802134),(1764,1040450275608486038),(1765,708167595791243879978815971350),(1766,119310770569368),(1767,1058470170803527819),(1771,544992186069614648),(1772,69823878775441777262977166),(1773,4706083593994918287299230551261320),(1774,86446239585475346231975958),(1775,1040455771018895529),(1778,702640713217220636),(1780,968361341193633816),(1781,824246153117777944),(1784,117660227149882),(1785,981850695974756381),(1786,1612380483940573254),(1789,1058442681200550027),(1790,990912328437588107),(1791,87421443194908),(1797,601707774764319385980985639051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2578003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc05180bd0e25 0x111425b84a109a6 0x21e26a8495010e 0x21c17c81151839) (w 0x11aa043c4d5092a 0xfc5b58947013e 0x2c544ea8313154a 0x168c2d082350012)) (q (w 0x219418c83170b36 0x6e00d80871056 0x482043c03f0239 0xfc22940a3807e) (w 0x47601f84f0822b 0x48a08fc03f023d 0xfc2f24121807e 0x49601f84a28247))) (q (q (w 0x11621b6c03f093d 0xfc22d43b3807e 0x114e01f8454888b 0x25da22ac03f0949) (w 0xfc1e64459807e 0xf3e01f83ce879b 0xf421e5c03f0795 0xfc47243d1807e)) (q (w 0x11ae01f892688b7 0x28e224ac03f1315 0xfc593449f807e 0x128e01f8b6a8943) (w 0x1752252c03f128d 0xfc38f44d5807e 0x171e01f892089e3 0x2b3a2e7c03f0e45)))) (q (q (q (w 0xfc58145d5807e 0x1b1601f89248bcb 0x18ca389c03f17cd 0xfc04b4633807e) (w 0x1c7e01f8990812f 0x1cca000c03f0001 0xfc00b4723807e 0x1cce01f8936802f)) (q (w 0xdba3e9c03f0ff5 0xfc609436f807e 0x239601f8b668ff7 0x335a48ac03f1831) (w 0xfc2234921807e 0x14be01f852e888f 0x2d1a492c03f1905 0xfc6b74927807e))) (q (q (w 0xefe01f83be9253 0xe8a496c03f1a65 0xfc35443a3807e 0x24d601f8d3e8d53) (w 0x2d2249bc03f19d5 0xfc3124947807e 0x25ce01f8cfe8c4b 0x375a4bbc03f1b85)) (q (w 0xfc26f498b807e 0x264601f8ddc89bf 0x2cf24fac03f1b95 0xfc6e24a0f807e) (w 0x1fb601f87ec942f 0x351201ec03f0079 0xfc38d4a29807e 0x164e01f85928e37))))) (q (q (q (q (w 0x1c724aec03f12b9 0xfc674471d807e 0x1dae01f876a9473 0x171a01fc03f0a3d) (w 0x1ad42e3451f9b02 0x2a6610880009527 0xeca54fc3191809 0x84c0004aa58d56)) (q (w 0x27364e68444959f 0x33424ddc9bb1591 0x28a56fc08711ea 0x322c2b14aeb809e) (w 0x7ac36d4afd8396 0x19f2581c5810afe 0x2241c483090e 0xc0414f82171a12))) (q (q (w 0xf72243c30319c6 0x4d43cb4b0580ca 0x2b2c1d7857e9617 0x2c6e1f886bf0de2) (w 0x2c761f184bb1595 0x179a593c0db023d 0x1afc08e4b3d8142 0x6341014b4391c6)) (q (w 0x540c68600968f 0x81c1028089004e 0x186432080a3023e 0x2864565460184c6) (w 0x2d260d888c29433 0x327236dc1950db5 0x18041814b53968e 0x21a300c8fd060a)))) (q (q (q (w 0x2140434b678bde 0x35da042c0a1019e 0x1352050c8fd0c82 0x2db60908b6b8c32) (w 0x20925a6c0fd1699 0xae42d94b6f854e 0x2dc610b8cf48b67 0x33d25c1c1b10bc9)) (q (w 0x18b44054b8585ce 0xd9c1b08b0c970f 0x237611188dc971b 0xf7a5c7c07112f1) (w 0x34b410a497192e2 0x7241488c87041a 0x2e960a3829a9723 0x1a5d4c1cb1841))) (q (q (w 0x2eae0e48ab712f6 0x10025d7c17f0a61 0x102c3ce4bbb8102 0xae615c82968f3b) (w 0x13725e2c0db1a71 0x102c22a4bc78d56 0x2f2e27b88ba9793 0x47a358c6b108a9)) (q (w 0x29625e8c69b0c32 0x1c461b4bd3800e 0xb3a0e9c1d303ae 0x24820ebc1eb03c2) (w 0x2f441e6492180a2 0x2f8e600858e97a3 0x2f9e07486b112c9 0x47a5f4c0fd0385)))))) (q (q (q (q (q (w 0x1142354beb809a 0x3006205844497ff 0x1b12602c0b508d5 0xa7c6884c0981ae) (w 0x20cc3c2878c9827 0x264456f88309833 0x2b7e23d87329323 0x2b2a60fc70109d9)) (q (w 0x276c0434c29896e 0xad43b14c3180a6 0x30de0e58720986b 0x148261fca490b9d) (w 0x1aac2e34335866a 0x320e116857e98f3 0x173c6888a4912e9 0x194e5b3865292eb))) (q (q (w 0x11120e0c1c11a8d 0x2d43624b6798f2 0x171c2f7811e9927 0x13c264dc05b1933) (w 0xf242224b2b9656 0x173a090c4550242 0x2bd42e74c9f9332 0x32b637185ce95eb)) (q (w 0x148c657c9490b9d 0xf741c38c609993 0x2b2a630c63707b6 0x22c2f04cd187ee) (w 0xc04142828904be 0x8ac11388fd0caa 0x2bd266bcd1109aa 0xb9c67c4af586f2)))) (q (q (q (w 0x33ae1bc845499d3 0x206440a88230816 0x10ac012867499db 0xe8c3e988d9011a) (w 0x17bc08f800f0d6a 0xd6406d86c50b8e 0x29823e9cb691522 0xb3c011800f035a)) (q (w 0x171c2f786c5023e 0x19f267fc4f11346 0x1cc2680c47308ee 0xf9433e4731993e) (w 0x11464c43e587d2 0x341e17686a887d3 0x8b467a4d0981be 0x2a9655285c69a3f))) (q (q (w 0x9a45304d27866e 0x33c0c8800d03c6 0x28c0688305010a 0x89411483f4801b) (w 0x452042c3030602 0x2a0c25840cf880a 0x3418040d1895a 0x261401882e4801b)) (q (w 0x18c11941918392 0x2c52114cac3042a 0x301c0bf8b770dde 0x155a134c1c90396) (w 0x35f43d643f5995a 0x20fa4c2c4dd0766 0x25844184a61854e 0x59c31e820692c3))))) (q (q (q (q (w 0x34ae3168000995b 0x1002696c2410bc9 0xba45c4440186ce 0x111421584169a67) (w 0x6c44934d358766 0x2afa69fc83d1172 0xba40a84abf826a 0x35165b589649a83)) (q (w 0xa8c1758d03023d 0x33d430c80b10542 0x340e26a846b1a22 0x276c16682e90bbd) (w 0x14fc06a4d478236 0x297c6a386c50946 0x158a6a3c4d50be2 0x351a6a6c397039a))) (q (q (w 0xbac151805500b2 0x19a418183051a06 0xe4c68e4d0399de 0x3546052871c9a3b) (w 0x2d526b0c39311ad 0x6644634d639b72 0xb826b2c1cb0422 0x16026b6c2f901e6)) (q (w 0x73c3034d6f98d6 0x35d602d83d08c0f 0x2f0a6bbc04d0929 0x8845674bc386e6) (w 0x14542e94d79842e 0x24743e84d7b8a2e 0x2906520889a923b 0x114a6bfc2e70c59)))) (q (q (q (w 0x13b43538a91173a 0x300619b8c00973b 0x35d261fcc3f0b01 0xb8250fca39143e) (w 0x7546324d7f9afe 0x25341cb850483ab 0x40c5504c659536 0x36060e5855e9543)) (q (w 0x210a15cc24f0571 0xd6c36d4d859196 0x364611082d49b1b 0x353e0cd8a571a9d) (w 0x1b126c9c17f1001 0xeca522c46b148a 0x7345154d958152 0x29ec05f8a591a62))) (q (q (w 0x28ac3564d3180e6 0x20456e4d9b806e 0xc541ef4d9d9882 0xec41ee4da18626) (w 0x12543d743b187be 0xc9412a4da59182 0x369e201811484ab 0x1f2a64acca91929)) (q (w 0x16c42e48aed037a 0x21aa0dec2530b3a 0x274400045b1807a 0x16c412989dd15db) (w 0x22d8c29f051e 0x19a467183030d16 0x3f43d4808711c6 0x94c17287d101ae))))))) (q (q (q (q (q (q (w 0x2345c09f1086 0x1a2c0d382691b22 0x16c414b816705ce 0x27cc3e8426984a6) (w 0x9a612982690b63 0x21c65c8b6310d1 0x1f3c42087a90186 0x11fc1d94d91813e)) (q (w 0x18ac6c880bf10ce 0x238c3518177065e 0x29cc008851912d6 0x88416a86ef0cd2) (w 0xcc00081bd19c6 0x21dc3e88191039e 0x32f40c482bb0ec6 0x9dc34581a703de))) (q (q (w 0x301c04f85b105ce 0x9f4437826915fe 0xa7c674419184a6 0x20decc070882) (w 0xc0c10b8c410442 0xb56334800904d3 0x26543d784bd1595 0x49c3d682690cde)) (q (w 0x2416a88e3010e 0x35c1f0844105ce 0x94c64a810301fa 0x118c58a4127813e) (w 0x9a61ef85d90dde 0x167412685171911 0xf7c134817d0a52 0x2d3c0f780330076)))) (q (q (q (w 0x94c0de81271602 0x32144f641278882 0x94c58081ef1a9e 0x16720dec2770336) (w 0x2be20f7c2530b92 0x7bc2948c85129e 0x6f401c803107be 0xa7414b819b04ee)) (q (w 0x49e1298441024e 0x5240a683171629 0x7ba134c959049b 0x6440938269029a) (w 0xa740de8c1c824f 0x17ca0c8c253052e 0x57c49741bd85ae 0x9de23c82fa83df))) (q (q (w 0x318a16ac4790239 0x106459445b19542 0x1104134468b864e 0x1a8e5828a2084d3) (w 0x51a497c0091881 0x289c406494f919a 0xcae195868a901b 0x7c2345c119142d)) (q (w 0x5945e941f18626 0x132e0a084ca82cb 0x36724b5c0311b35 0x1cc4da49ed8012) (w 0x10e607e8438936b 0x261250bc0fd1755 0x7845a449858892 0x29ce0048d1c944f))))) (q (q (q (q (w 0x285a275c10309d5 0x30c408f4a1780da 0x2be602d80009543 0x258ac1330e6d) (w 0xc14307821713d2 0xbdc17a8c849693 0x1f8608187e09757 0x92a5e9c2a70f41)) (q (w 0x2d7417780210022 0xc04272871519ba 0x307647e86190caa 0x2202618c92d19b9) (w 0x2e5c1ed4881842e 0x37c3c64b9791ae 0x11542c48c7a9883 0x227c5208cc8990b))) (q (q (w 0xd44744c959136 0xa9467c48e98062 0x1d7415a883e997b 0x272e17c89ca9993) (w 0x68661d81a118b5 0x20b261dcd490001 0x33763d4886901d2 0x1c7a674c0e919d5)) (q (w 0x6645bf471f897a 0x34761f68b6896ff 0xa2c144825d0495 0x4e605e81389a93) (w 0x20126a7c22d12e9 0x1eea402c8a111d6 0x29844074d9197a6 0x1ed464687ba94c3)))) (q (q (q (w 0x1f4e25e87d29b37 0x1cb26cec29f19f1 0x2d0c08f4db5845a 0x281c0cf8c069687) (w 0x33943d74db782f2 0x21dc6dd865c99cb 0x344232ec8710ec6 0xcdc08a4dbf856a)) (q (w 0x2e3e5c782149b87 0x12d26e2c065026d 0x2e3a183c4b3060e 0x329c0bf8979039a) (w 0x13b436985269b8f 0x2c1e58388c69b97 0x374641080b50f69 0xe644bc814d0b41))) (q (q (w 0x18ca6e9c6f3083e 0x37561e583a5061a 0x8a26ebc0b50941 0x231467a4229839a) (w 0x9c0ee84ca9bbb 0x1eea166c2cd0596 0x2fc6f0c753056a 0x31fe14f829718fe)) (q (w 0x442650c0bf1941 0x8c437e411186b2 0x14d43484359845e 0x208c54a88ba8d23) (w 0x218c60788ba952b 0x14d429c85370fde 0x303e2c0857f0a16 0xf326f1ca9309b1)))))) (q (q (q (q (q (w 0x13dc5bd4de786f2 0x41c1704ded866e 0x3746678780820f 0x1e1a660ccc11062) (w 0x6c44394ccf85da 0x37de10f86249bdf 0x20626fcc1b10d51 0x2fcc0874d899b12)) (q (w 0xfbc641410f8f76 0x3806110857e97e7 0x131a701ccc10d89 0x38164d383dd006a) (w 0x22826b3cd670a41 0x1d3a703c8770e36 0x158a704c7990262 0x38360e58319062a))) (q (q (w 0x159c707c3550cf9 0x13dc2bd843316f6 0x5d44c58535191a 0x545c485df0c4e) (w 0x195432b8cb305d2 0x13b436988f309aa 0x8ac1138cef0de2 0x2d8468a85de8867)) (q (w 0x148a68ac2a10546 0x15aa708c195031a 0x12342344e1386ba 0x29e41804e158836) (w 0x20ec27b88389c2f 0x27964f288229c33 0x308270dc4790e65 0x6c448f4e1d80e6)))) (q (q (q (w 0x30945c6832c9c3f 0x388634c83d0984b 0x1f0a711c6350375 0x255c2b14e2592f2) (w 0xe5c5f649578aba 0x38a626383491c4f 0x2ac65eb8ab10659 0x2f5e06b82351705)) (q (w 0x102c715c0e908a9 0x38be60f85909c5b 0x65c1c04e31846a 0x65e28683a703d6) (w 0xe9e10f804d0c01 0x21f2719c29f13a1 0x142444588ab1902 0x11e408a487d8a1e))) (q (q (w 0x1eb417e87b69903 0x1ccc63b4e358f6a 0x23146884c778b8e 0x38de15a8592918b) (w 0x135271cc1eb1c01 0x8b431243a7874e 0x38f611087ec9c77 0x158a423c253108d)) (q (w 0x1c44fe4e3f829a 0x3906036800093fb 0x390e10b82211531 0x33e2722c22d1a21) (w 0x56c5744e479a5e 0x39265b88ac295d3 0x1e34723803d02fe 0x173401c82e09c8f))))) (q (q (q (q (w 0x34aa725ca151666 0x25d43994d2b9c8e 0x1e34726c2211c8f 0xfac3c64e4f8f32) (w 0x2f3c3cc4e4f9c9e 0x12ec3c54e518efe 0x12dc33e81a50de6 0x1e5c2408479090a)) (q (w 0x10cc3998b691712 0x1e043ca803b05d2 0x18c3398dfb1c86 0x394410b822d0e56) (w 0x1dfc697878d07d6 0x1e643c187790f1e 0x10ce727877d1a56 0x5fc56182171c8d))) (q (q (w 0x1e643c683eb007a 0x10ce2198e4f0efa 0x1940008de51c99 0x10cc3c3879900e2) (w 0x37d46bc472b8f1a 0x34bc2e78d111292 0x1e343cc8793007a 0x10cc3c383df065e)) (q (w 0x253470d87888efb 0x1e641ed83e10efa 0x1cac3c684330f0e 0x1df672185808e57) (w 0x5b43bf803d0f19 0x28d40b382150002 0x1df41f083dd065e 0x33bc2e786f11292)))) (q (q (q (w 0x1df63cc87930a6a 0x27c05989310eed 0xfcc23c83b3019e 0x1e643bc878f07e2) (w 0x1a9c3c58039003e 0x1e241ee832f09da 0x1df41ca83e10fe2 0xe2c01d8035072e)) (q (w 0x1e3421987870e56 0x390c22c878c8867 0xec3cc8cef0866 0x3112219c72b006a) (w 0x262a0d1c52d0346 0x11e42c9472b88e2 0xc1461884e48ef3 0x1df647e86190caa))) (q (q (w 0x2d52219c4330d79 0xb823c4c60f132e 0x12c44ad8c910ba2 0x7245db47f1883e) (w 0xcb24cbc8db142e 0x1bc0a64bb78762 0x2eda618c5111bb2 0x106c5dbc34913e2)) (q (w 0x31ec3f34d2b9732 0x21aa6ecc141028a 0x2b2a6f1c89d1bc6 0x1b436347598eb2) (w 0x69c10b82111beb 0xb1467a8a7d0f76 0x5142a94e47907e 0xaac4e741458282)))))))) (q (q (q (q (q (q (q (w 0x334248ac0a5122a 0x37024e7c22313f6 0x274440549fb94e6 0x370645e8773056a) (w 0x19f2727c4891179 0x2a4439984b907ce 0x171c4ca8b1d0906 0x86c1588d109ca3)) (q (w 0x2a8406c85d68563 0x1ae206cc2a30bbe 0x74238809d0c72 0x12dc4ef84c51522) (w 0x227c4e8829f026a 0x202c45688611b82 0x16c643085b0813b 0x2a861f08e4d1179))) (q (q (w 0x364412809d0b61 0x370409a879705e2 0x98c14f85c70bde 0x15c02989d10c5a) (w 0x1354300805b10ea 0x22ac3f5822110be 0x2a8444f409d9016 0xeb45c140d99016)) (q (w 0x6342ef853f0d8a 0x3640e388b91a7e 0x98c04e883d05d6 0x14c02289d10c5a) (w 0x180402d887500ae 0x1fac110885f09aa 0x2b4204ec80b1156 0x34fc37b818d0502)))) (q (q (q (w 0x1c7440588ab1172 0xfcc70040d9907a 0x175c37589eb1186 0x115425c808d1a26) (w 0x15241ed837311b2 0xbac38e80e901b2 0x29242e386b5107a 0x2c6c27889a30b9e)) (q (w 0x18b4131889f19de 0x15c029804513a2 0x1354300805b10ea 0x22ac3f5822110be) (w 0x63468240d99016 0x11521d6c63502a2 0x178c2d8c6c5011a 0xf6c1b983ad16c6))) (q (q (w 0x26ac2e386b50a92 0x13cc01e43ad8b9e 0x2ac0568825110a 0x22b407186c5013e) (w 0x492375c893113e 0x374101857d0a9a 0xbcc0c68195097a 0x227c1d688b902a2)) (q (w 0x26ac52485c70d6a 0x274431682630b9e 0x21d402b8053008a 0x217c26a860100b6) (w 0x202c45587eb0442 0x36606c82bf0cca 0x18b46e082f11615 0x344c44980d91016))))) (q (q (q (q (w 0x16c43a809d0dd6 0x217c26a8601008a 0x1fac40588ab0442 0x10a41ae89ea81b3) (w 0xf8431b8c3f0e66 0x27437585d701b2 0x16c029805710ea 0x135458d8601008a)) (q (w 0x217c3f5822119de 0x202c43088ad1156 0x38c2d8409d913e 0xeca06cc5c70d6a) (w 0xf32092c33708f2 0x12c41b984b71432 0x30a4256418d896a 0x2f4447183730d7e))) (q (q (w 0x6360c680d7023e 0x22ac42f87eb074d 0x276405809d0e9a 0x38041ae81951289) (w 0x80e2e78a49187e 0x2743dc81331b81 0x10c40f58e12813b 0x33440918e010b02)) (q (w 0xfdc10f86c90df6 0x293c2dd88bc85e7 0x2e1c2a482f311fa 0x1d34405885f113e) (w 0xebc48c43ad813a 0x1fac1d6872303d6 0x654131821f1156 0x152417988fd149e)))) (q (q (q (w 0x202c42f889f170e 0xfdc5b4809d0e9a 0xbce04e874d113e 0x30fa1d6c4851179) (w 0x87c44f83f705e6 0xbce405809d0e9a 0x334409184310405 0x28a410f83f71636)) (q (w 0x28a41318cef0d7e 0x1d3417988b9170e 0x22ac405889f013a 0x22f204ec7eb10be) (w 0x80e1fb87331a9e 0xb9c09886071461 0x1d34101889e85e7 0x80c3a642f385e6))) (q (q (w 0xbce17986b88767 0x38da2d8c4890b25 0x38a444246658912 0x1bae04e886108f2) (w 0x31dc06b83930ed5 0x1bee44f84491266 0x1ac1ee832f0e2d 0x1bec1f083f70e9a)) (q (w 0x27445e889f0dd6 0x11e438d46eb816a 0x1bac43a889f0df7 0xa7c2c946eb917a) (w 0x11e437d88751b8e 0x21843758825113e 0x27445e82f30f72 0x22144308e2885e7)))))) (q (q (q (q (q (w 0x28c2179c09d05e6 0x25d410b8c8f026a 0xfac101871b0e9a 0x218444f82f310ea) (w 0x80e04e88bd05ce 0x80c3b98665113d 0x21e45e74203917a 0x22ac3f58535054e)) (q (w 0x21e2179ccef0e1e 0x199645587eb05fe 0x21d2375c3ab1231 0x22b44cb47238e36) (w 0x1ae407e809d10c2 0x11410b845a8ed7 0xb9c5c88d65140e 0x22b45f287c317e2))) (q (q (w 0x302404e81c9013e 0x116e3b587b9013e 0x2a2461183e11005 0x85c28280c713fa) (w 0x7241a58cef0de2 0x116e22d876b013a 0x116c1488c5505b5 0x85c10a8cef0cd2)) (q (w 0x2740e4834b00e2 0x27c3b587b91812 0xfac4ba88bc8523 0x1c8c3a68673042e) (w 0x27c1488875128e 0x1ae404e876b0f72 0x64c2d54291913e 0x23cc0f182e90bbe)))) (q (q (q (w 0x1fac2768bcf19f2 0x365216dc7051156 0x12244bb445b88fe 0x227c45e88ab10be) (w 0xacc688447f916a 0x31ac179866512fa 0x1ee4043808b117a 0x17bc23f8773025e)) (q (w 0xbac1748a3111e6 0x1aa427685e50b8e 0xbce45a82bf1156 0x48620680ad0241) (w 0x277215dc2bb0b65 0x393c399426f84de 0x16406c85e6881b 0x26641bc8de700aa))) (q (q (w 0x26642718e0f0b9e 0xec4b8447f8b9e 0xd7424545ab87be 0xd2445a8525146a) (w 0x13b43698885081a 0x10c425d847f10ea 0x217c455873316d2 0x2bda206c32f0fd6)) (q (w 0x149651185d90076 0x59c2d58abf0819 0x11fc43a84970426 0x1e5c09887b91172) (w 0x2da421884bb097a 0x1fac42f88ab0e66 0x21d40358211013a 0x217c3f588b908fe))))) (q (q (q (q (w 0x12ec218809d1156 0x12f43cb81310f72 0xbca206c73316d2 0x20f407486a90406) (w 0x84454e81a705e7 0xbca23fc09d00d6 0xbce04e81a70396 0x11408f849b08ad)) (q (w 0x11fc43a82f30422 0x27409887b9081a 0x171c2f785cf1332 0xecc5b484bd0f2e) (w 0xbce59e84828423 0x1c4c318851b1695 0x2b0c35c43b38ace 0x2742a5852302ce))) (q (q (w 0x20f452287b8881b 0x11b404f82910176 0x27ac20688c9065e 0x22d463583b31696) (w 0x1b4c455885f0fd6 0x266467786f109da 0x10c423885cf0dc6 0x11e4442848516d2)) (q (w 0x1ccc45e84890ee6 0x24b416d8cd68767 0x1fac2ea84570c46 0x11e42e789991156) (w 0x33bc22c8733090a 0x24bc35c42db854e 0x209416d83730966 0x21841d98519015e)))) (q (q (q (w 0x14145b484b7013a 0x22f410888931172 0x5441578d6a85b7 0x8ac2b3867b0d6e) (w 0x35bc635857b044e 0x221416d8875033a 0x1fac45e8479090a 0x1bc433488ab10be)) (q (w 0x1ccc5b4843119de 0x84645c85050422 0x80c67c848716dd 0x217c45e81e7116a) (w 0x1bc433488611156 0x8441d6854919de 0x80e3998b690862 0x2f4108ca010079))) (q (q (w 0x2f3c6888825053e 0x22141018217013a 0x1ccc244877308f2 0x2e944124203917a) (w 0x21845fc88bd179e 0xa7c67a82e7013a 0x22d216dc2911a22 0x280433d870b04ce)) (q (w 0xacc41281510bd2 0x22ac42f87eb179e 0x98c27688f3013a 0x22f4688829f19ea) (w 0xb6c3cb84bf05e2 0x2a441d48cf50522 0x10b422942678406 0x2f438e88850986))))))) (q (q (q (q (q (q (w 0x1ee401e8a01013e 0x1dcc0a8812f0d06 0x2f3c15a82b3104a 0x28c417682eb117a) (w 0x2a441d48267107a 0x1a9c04e88ab0fd6 0x33d4131820309da 0x2212133cd11053e)) (q (w 0x13a44958479017a 0x99c45e82918406 0x344414f809d0422 0x20945e788bc84cf) (w 0x346401e426784ce 0xeb617b865885b7 0xeb415d85b10ee5 0x27443082db053e))) (q (q (w 0xaee45e8267042e 0x302a1d6c4710b25 0x164a1d9c03d02fe 0xa4604e83b30522) (w 0xaec148829f05b5 0x22f41338217013a 0x1b542bc8664813b 0x209415383010af2)) (q (w 0x19a427688f3013a 0x22f4133820319de 0x80e0bf803c813b 0x202204ec09d113d) (w 0xb0c251426783e6 0x2002148c6c519f2 0x16dc67c42bb80e6 0x329c13382dc85b7)))) (q (q (q (w 0x25ba133c17f041a 0xdcc59243b38442 0xc8c26684030966 0x2efc2ba8926881b) (w 0x3812216c5cf1292 0x327c271447f8692 0x12e425d89ea8907 0xcb41a18b3a8a37)) (q (w 0xeec04e45b38c6e 0x34b45d38b2a8777 0x13c43b46598482 0x331449046658e9e) (w 0x22743a1886b1182 0x334a341c00103aa 0x350c362846b01b6 0x168404e46b988d6))) (q (q (w 0x1b566c188588b43 0x272382c7011a19 0xe45f6459d8b3a 0x1782385c3490d8e) (w 0xa84205809305e2 0xa2c22283030546 0x238c2f586a70cd2 0x2d438a87710c26)) (q (w 0xf7c4138167065e 0x221c44a8799042a 0x3dc038803912d6 0x1b1c38587bb0206) (w 0x35c3f788af0086 0x21942f98217057e 0xdbc51288ba8127 0x59c197809d0a06))))) (q (q (q (q (w 0x27f410a8bed024e 0x22dc1e180710072 0x1b1a049c0930d8e 0xd2c0aa45e19a7a) (w 0x2ee41708c6f03e6 0x24e04985e110ca 0xb841738b710419 0x33e411280d48bc3)) (q (w 0x22bc43189db19ea 0x3560c4801f0fde 0x21dc06a89c915d5 0xb8417382e5046a) (w 0x22c45dc8a170f76 0x19cc3a78167104e 0x178458081850332 0x1a5c44a40d58126))) (q (q (w 0x3544bc41899176 0x392206ac86505ca 0xb9c45881c302f2 0x354363894305c2) (w 0xb8417b8c6e81ab 0x2dc462d41799772 0x66617082e701aa 0x72c0cc81cb02f1)) (q (w 0x66606b8c9882f3 0x10c3dd80d707d1 0xfbc0c4404382f2 0x626097879882f3) (w 0x2dd2112c0630d8d 0xfa620f8077006a 0x219403b80af1285 0x17bc58c80d70a0a)))) (q (q (q (w 0x21dc02183e90b8e 0x8943a78df50f76 0x1dc51b80d480ef 0x171c2f78b1901ae) (w 0x1d3c43b87bb10ca 0xe7203bcdf5044a 0x17bc58c80d709d6 0x10c43b87bb0b8e)) (q (w 0x1dc6fa82250e9e 0x2d40c88826873b 0xe740cc8947013e 0x8943a78077110e) (w 0x21dc6fa87bb008a 0x21dc022817880ef 0x1d3a021c0770086 0x1b1a021c043044a))) (q (q (w 0x3442021c04300e2 0x5e66c880779b6a 0x329c68c824f06b1 0x4860718120844b) (w 0xb321accb7b1071 0xb360c782410542 0x128a1cecb790fa1 0x285404e43e9813e)) (q (w 0x1e9c02d884289d7 0x1a5e4dc87ba8bc3 0x96220fc41f0139 0x93c04e42598b06) (w 0x946128809c849f 0x2722cdc59b0139 0x13fc04e459f8b3e 0x14162c1850489ff)))))) (q (q (q (q (q (w 0x95a2ccc5990139 0x16bc04e42578b06 0x16562ca809c8b5f 0x27220dc41b0139) (w 0x160c213441d883a 0x94e129809c884f 0x140a385cadb0139 0x2d3c04e45038b06)) (q (w 0x1d3657f809c8e47 0x2723b5c58317a9 0x243c04e477397b6 0x26604c809c8f2f) (w 0x2723dcc7e90139 0x22fc04e47e997b2 0x1be637c809c8fd7 0x2b8a13ac2750139))) (q (q (w 0x160c60548038b06 0x20962c189429017 0x272254c5830951 0x2d0404e483d9922) (w 0x21864ac809c90bf 0x27243acc070139 0x256c04e487997c2 0x221e65c809c910b)) (q (w 0x272449cb090139 0x2fdc04e489f95ce 0x22b6691809c9157 0x2721afc35f0139) (w 0x160c60848b59666 0x6762c1819c9173 0x34a245ecb210139 0x1fc04e48bf8b06)))) (q (q (q (w 0x82e2c1820a80ff 0x10e2460ce0b0139 0x160c4c144398b06 0x243e49d809c9187) (w 0x27231cc5830c71 0x1bcc04e401b8036 0x1106220809c8de7 0x272490c9f70139)) (q (w 0x280c04e43bd877a 0x24ee580809c9257 0x2724a1cdb10139 0x201c04e4945953e) (w 0x49e093809c900f 0x272126c24d0139 0x9a404e41918322 0x251e2c18bf084d3))) (q (q (w 0x32524acc58318a5 0x160c632495b8b06 0x26e64f7809c9307 0xc1a0f7c58303dd) (w 0x374c04e43078b06 0x27be6db809c9393 0x2724fbce4b0139 0x160c43e4a039562)) (q (w 0x21f6695809c8b07 0x272503cc4b0139 0x211c04e4a159c2a 0x1fc63f8809c908f) (w 0x27250ccd1b0139 0x89404e42b98572 0x150c0f0891e813b 0xd7433d86d902a2))))) (q (q (q (q (w 0x26ac7008581075e 0x22bc43187ef1492 0x77418142258442 0x9fc2ef82eb0592) (w 0x17c447e82a30542 0x22440d88af08593 0x23ac40b45439062 0x28a67228742902f)) (q (w 0x17265d585c90b39 0x3212518cdf31141 0x2a4c22a4a4586f2 0xde406b85a10806) (w 0xe6c3658a050fa2 0x25e40a681010f7a 0x32f46274a4f81fa 0x4641058b511bd2))) (q (q (w 0xb9c52781010f7a 0x54c0a68c4501fa 0x25e416e80fd028e 0x2832527c0fd146e) (w 0x2434466412b8256 0x3f40a6812b1842 0x3f44ec8a4f0626 0x37a415284a28257)) (q (w 0x1b8c52248cd813e 0x171c2e784a30d6a 0x168404f8de9054a 0x4ac0d382d9141a) (w 0x1b2c50287d101ae 0x53408087bd0736 0x27646278a4f062e 0x2b54298412b81fa)))) (q (q (q (w 0x27c6f4869f054a 0xfd41898a0d09ee 0xde44a381a70292 0x17ac0a6827d0256) (w 0xb663de87d109da 0xb643ec89b7128d 0x283216cc27d0256 0x233611a8979119a)) (q (w 0xb942d083170291 0x53409582d9119a 0x1b2c7068e2485b3 0x275216cc12b05b2) (w 0xb6616c88cd93b2 0x2420f8d59132d 0x4ac16c85dd104a 0x150438f8cba936f))) (q (q (w 0x2adc4cb88b11aaa 0xb9c4e582f70866 0x241708bb9136e 0x2ec095806d0392) (w 0x1a095c2d91416 0x308216cc231045e 0x2822036c06d039a 0x28240a3454181e2)) (q (w 0xec4f4471f941a 0x265e039894d0f7a 0x8da4dbc7f31a21 0x21cc11bc5cf09ee) (w 0x330c2a94a0590e2 0x282e2e786e315ea 0x2b2a522c167124d 0x1e6425e899f012e))))))))) (q (q (q (q (q (q (q (q (w 0x20fc45787ef1142 0x9dc4f184dc812f 0x20e24cfc4bd08f2 0x15fa4f1c83b06de) (w 0x2efa527c7af1282 0x150c0004a898a6a 0x15f22a1c16702fe 0x295254ec57f1b1a)) (q (w 0x36ac4074a9f808a 0x315a550c83b1072 0xba425c8ab187e6 0x344467c87331522) (w 0x1c1e3838cfa957f 0x20b256ac3eb1689 0x2e0a56dc8330e36 0x31641ee4ae38482))) (q (q (w 0xfdc40a87350692 0x3732573c3e10e36 0xbc467a4325864a 0xacc1578ab10bd2) (w 0xfcc6b488270b26 0x20443e0881d023a 0x1b043bf84bf08e2 0x8f2370c81b0dc2)) (q (w 0x945e4423d98f2 0x175c073811f15ef 0x1ccc54883530a36 0x17bc11e80ad0166) (w 0x261457fc5c70d6a 0xbac5c08d10930b 0x169c16d85b70cfa 0x8d42cf42db8b4a)))) (q (q (q (w 0x166e201859a8b3f 0xb2a580c1a71c85 0xa9c1804b099c8e 0x20fc70f88b69617) (w 0x2c8602683be9633 0x30620dfc1bf0695 0x3104444434b93ce 0xa1c68b8284964b)) (q (w 0x20646a287a09657 0x2a8c1fc4b33901e 0xd8453b4aa38012 0x6043ee8ca486c3) (w 0x30fa0c0c15702b6 0x40c4ea47dd9892 0x221c3f84a7784ea 0x27523f8ca7713aa))) (q (q (w 0x107c37984b10072 0x167e2d1859e94ef 0x2cee40a871b1035 0x2c7c3f84b3d88e2) (w 0x2b740a64b1f967a 0x23443f88b1f0e16 0x2cf453b8813103e 0xf8426d87a08e17)) (q (w 0x35c4ea8c5d01fe 0x2e64377881b15a6 0x29dc25b87f1083e 0x136e3858893013e) (w 0x136c40a8b3f14ed 0x1c4c31944db9036 0x11dc2e38b690d32 0x204440e873308e6))))) (q (q (q (q (w 0xfac26d81a5092e 0x174a319c81b0a92 0x22f42ce84a71716 0x23942b285a30fd2) (w 0x209c40d83eb05a6 0x1e5c29984ff08a2 0x136c0d283371042 0x1fea169c633065e)) (q (w 0xcd2253c407086e 0x279425386b706b6 0x42c408881d1042 0x1ccc54883a90dc2) (w 0x13b4369881b08e2 0x5e2058016866b 0xfdc39a81350921 0x11c440d86e10e66))) (q (q (w 0x206c238873315ce 0xd6c16d8922894f 0x283c252819303c6 0x1d6c3f980cd1426) (w 0x1e844c281a51222 0x1a9c3348827086a 0x13b467787330976 0x207423888191522)) (q (w 0x207c40988110f82 0xb6e40d86e10216 0x299c507835b0d6d 0x42c408881d0fe6) (w 0xea427688f30dc2 0x11c440d8a910e66 0x207c4098911104e 0xcd21adc2db092e)))) (q (q (q (w 0xfb440a84a7184a 0x69424881350e6a 0x1b8440f881306b6 0x11c439982db092e) (w 0x98c33142db9036 0x338c71e81eb032a 0x23f41f58b730c1e 0x2d543618a490d92)) (q (w 0x111c13585ac866b 0xd6e12280eb0b1e 0xb6c19281350dc1 0x11c439983f70e6a) (w 0x151c36a42db9036 0x3f44124325863e 0x12460a6880087db 0x2802253c09f0141))) (q (q (w 0x20246314547981a 0x2bc28281cb15e6 0x12422d6c17f1466 0x2682248c8c712a6) (w 0x124651984910a0a 0x124215dc2bb0dc9 0x124600085ad07da 0x12440bd8325028d)) (q (w 0x42d683ed0a32 0xfb66c08000864b 0x26e2248c1e10375 0x14b20a5c1630296) (w 0x8842898511148a 0x544076888c8b5b 0x5a40b785d3099a 0xb9c17482eb0f22)))))) (q (q (q (q (q (w 0x14bc3128b83124e 0x22a40d885ad19aa 0x141c28b851103a2 0x20dc42887df0a2a) (w 0x411089b9046a 0x3b60b0816302ba 0x144c4c6803d1131 0x3b40a5816f8a22)) (q (w 0x52e153877881db 0x2f3c2d6cab116d1 0xb9c17485d3096e 0x145c2c98cf90902) (w 0x21443ef85150a0e 0x58c5de88b11132 0x141e0b0827d02ba 0x20dc283816f103d))) (q (q (w 0xbf4161879c82df 0x12dc2668cd5111a 0x1c040b385d30a5a 0x13b4493879105ce) (w 0x145c288862519ea 0x57411085150a26 0x40d8816102c6 0x5b401e881e8a0f)) (q (w 0x88444c8519124e 0x138a319c0010362 0xcbc1f58af11336 0x14b4295886f02ce) (w 0x223431988a513e2 0x6c444c85130a22 0x141e283887f0002 0x1e4417384cd0ba5)))) (q (q (q (w 0x22a4283862519ea 0x5bc00081d10442 0x58428a85170a22 0x2f3a076c0ed106e) (w 0xf40c2881f1af2 0x21bc3a38c2300d6 0x22c428985fb19a2 0x4ac37e8b5f132a)) (q (w 0x14440b0816302ba 0xf2076c89901da 0x33e45de816f931a 0x3b425b8d7b05ce) (w 0x5840b1815d0a26 0x2ef2076c5111132 0x17ec4378c23007a 0x274444c85130a22))) (q (q (w 0x1afc0b0816302ba 0x616076800119de 0x6140e8c4b70ba5 0x3b4000862d05ce) (w 0x2076c5150a2e 0x52c316881f02de 0x14442e982e71162 0x226428a85130a2e)) (q (w 0x58c0b080ed0faa 0xfdc641416f82ba 0x5be25b816e830b 0x5840ae81631999) (w 0x5bc44c8a9101da 0x5761118b2081db 0xf0c0938639084d 0x58e01e87ae82c3))))) (q (q (q (q (w 0x1eec23c8c7908a5 0x1ebc201809f0f56 0x1eec6f085b082df 0x5bc05e87af1942) (w 0x88e31b8b0482df 0xf62283ce4d0f75 0x11aa288c0650c6e 0x144e022816f013e)) (q (w 0xf7a28ac04d08d5 0x3a435845138a26 0x1d0439b89f50a2f 0x260c1bd887c8a57) (w 0x145c47a452d8a32 0xa7c52c8aec8a2f 0x5bc04f8bff062e 0xa7c10a8aec8c67))) (q (q (w 0x18cc09c8065051e 0xa3e28986330076 0x1c042c8803d1481 0x14b414a823509da) (w 0x106c22f8403062e 0x226c29a895a852b 0x6740b3803d1142 0x18dc20d8505052a)) (q (w 0x194147831707ba 0x3b428983970272 0xa564d7846a8273 0xc5c147813918c5) (w 0x114a147c0c30273 0x100c27686a7199a 0xc5c0ab815502a6 0x4e404f828f0ea2)))) (q (q (q (w 0x222428b8832851f 0x100c04f8a2b007a 0xdcc09c816102de 0xd614780350076) (w 0x20c43c581b1188d 0x268c50d84551122 0x18464c88cc10c22 0x4d417389350a55)) (q (w 0xd40008611022e 0xdcc1cb802f0072 0x5bc0618403013e 0x584210843f12c6) (w 0x27d201ac139051e 0x2fb421fc00116d6 0x58401a8e03026a 0x4e414780c3013e))) (q (q (w 0x3b4288403582de 0xd41ca85128187 0x100c5b34035851e 0x118c04f81a5065e) (w 0x257201ac0350273 0x353c3a1416f87c2 0xd4063428f88f2 0x742a28370818f)) (q (w 0x1fd40608153065a 0xc5c31b847f160a 0x106c231845f006a 0x376a00ec0ed018e) (w 0x158c077854507a6 0x3b40a48153029a 0x15fc2358ca286e3 0x15842b28cef0de2))))))) (q (q (q (q (q (q (w 0xcc1eb800107c2 0xc5c1b8839700e2 0xfe21b8c0450836 0x305a1e9ce2909fe) (w 0x288447c839706d6 0x16721b5c0ed00ea 0x5344bc855f0b8a 0xfe618b80710292)) (q (w 0x27c1fc836b06e1 0x118c1e9801d0836 0xc5c01a80c708be 0x25e42ca859c803b) (w 0x741ef8397029a 0x31c2a48463062e 0x1142358c66803b 0x27c52683dd1442))) (q (q (w 0x117c231801d0ed6 0x29542bd401d818e 0x159429a86f1008a 0x157c3638cef08d6) (w 0x55c2638cd5029a 0x524346815302aa 0x31c2318317013e 0xdc63f989d086d7)) (q (w 0x118c00e8c2b06d5 0x328c527401d818e 0x1b0c30c8a490146 0x59c6d28acb0d92) (w 0x15841bd84b70aca 0x23a428180010966 0x29cc71380310066 0xf8454680450726)))) (q (q (q (w 0x38fa019c0ed161a 0x2c3431b80330292 0x7420f84190726 0x31c2318317013e) (w 0x28c346401d81da 0xf7c019c09f008a 0x31c23185c70bde 0x1ed454b87ba86d7)) (q (w 0x1d3a1bdc72d0f5e 0x1b4c0ae874b1512 0x1d220aec16d09da 0x2c4423543d38a2a) (w 0xdec0aec3d302ba 0x45568cef0de2 0x27c1b580c317da 0x10642318035062e))) (q (q (w 0x74063841f0a0a 0x27c0ae800086d7 0x5740a4821482bb 0xc5c2e385ef0066) (w 0xdac1ca8b771536 0x107c01a801d0a0a 0xcc1ee415d818e 0x57431b85c70bde)) (q (w 0xe5418b841908c6 0xce07680c706d6 0x9040d389470f45 0x1c0436f85910aae) (w 0x1ed427684f1147a 0x2a6c01987a10f6e 0xdcc255839516ee 0x100c20f850506d6))))) (q (q (q (q (w 0xce00e80c7006a 0x1c3c3dd8bd31b35 0x16ac10a415d99de 0x5b41bdc00106d7) (w 0xf4e11a828b02ce 0x16720aec03502b9 0x168c3d0809f07a6 0x1954377846302ba)) (q (w 0xcc01a87b509aa 0xefa0aec0c7003a 0x1c41ff80011946 0x2a243dd43d3808a) (w 0x1e8c4fe800102da 0x57451e85910482 0x1edc201868d07a6 0x1ed427687010da6))) (q (q (w 0x57600e80350f42 0x190a1e9c317098d 0x23c28d825d058e 0x11541b682890516) (w 0x13541fa86b50caa 0xda461184f50b8e 0x2edc0b3837306a2 0x1ec4201852d129a)) (q (w 0x14643d687af0f4a 0x2047c3170836 0x465187dd195a 0xf4c047804518ce) (w 0xcc04f841b0c6e 0x743db80350f42 0x118c22f8e0507c2 0x3b4063831702ba)))) (q (q (q (w 0x23c282819c811f 0x23e00e80c702ba 0x57640c8517101d 0x61a1a8c5ab1841) (w 0x4d47018825155a 0x293403283df0072 0x27c4a780c110aa 0x74282808f006a)) (q (w 0x117c231876b0652 0xdaa0c3c033018e 0x4d44c8436b80e2 0x42e385ef13ea) (w 0x23c04f80c106d6 0x31c0c3803308c6 0x2a121b5c035003a 0x1f1c27b84ed0482))) (q (q (w 0xdac4ea86cb0d3e 0x31c0c38a9b0806 0x61e01a801d0a0a 0x52436280d7128d) (w 0xd40478317013e 0xec4a3436b830e 0x1141ef86c501ae 0x27c0c3836b08d6)) (q (w 0x23c0638463006a 0x1ce42688d48830f 0x4588804d00ae 0x13615f801f13fa) (w 0x253401782f9022d 0x11ac32a8045009a 0x4d407b84d50d8a 0x304063808f013e)))))) (q (q (q (q (q (w 0x1321b5c187006a 0x1354362846b0caa 0x3b418b8222809b 0x61c20d836b026e) (w 0x3772111c0c708c6 0x34c111436b85ce 0xb82069c0350182 0xf644fe803b06d6)) (q (w 0xb8a111c0f708fe 0x2534551803b0b32 0xedc17c89cb009a 0x3dc18b841b0446) (w 0x88e09a8bff01da 0xedc061847f0099 0x34c11184d30716 0x106c0478033013e))) (q (q (w 0xc5c0638463030e 0xa52026c0350182 0xd4400040d3813e 0x11ac2f7804513ea) (w 0xb1c1fa42238b8e 0xa2c1448a6114de 0x13d436284d50caa 0xda40b3815d1846)) (q (w 0x2fb45db852d06e6 0x88c28c840300e2 0x3b420d83170c6e 0x1340698637087e) (w 0x74019845f013e 0x118c0c3841b011e 0x3b401a8317018e 0x11ac0228970806b)))) (q (q (q (w 0x740198463013e 0x760638035011e 0x692019cd9113a1 0x74a01ac01d017e) (w 0x27a410981bf02fe 0x794210404d80e6 0x28b2047c0ed062e 0x23c19383291776)) (q (w 0x34c40b0896b009a 0x2fc18b807314b2 0x884312404d803a 0x25c44a40739066) (w 0x100c21980731c36 0x5841f08001006a 0x13400e8131017e 0x3b418b8637083a))) (q (q (w 0x1cc6fe842680e7 0xc5c31b843b017e 0x23a039c0ed003a 0x1cc526842101fe) (w 0x2692039c01d017e 0xd400e8deb15be 0x23c0378072811f 0x2d9a039c01d07c2)) (q (w 0x100c04f83dd065e 0x74039806f006a 0xd47198c62806b 0xd618b804d0002) (w 0x269401d8cf71691 0x7440d8769054a 0x2c3c000404d806a 0x37a43de89d50d3e))))) (q (q (q (q (w 0xd418b809f098e 0x30840004073803a 0x1cc037803506e2 0x2eec4cb408f803a) (w 0x25e6118aad06d2 0x12dc144864b1595 0x26c55a811714f2 0x2ba4119813b086a)) (q (w 0xf840378997156e 0xdc400040c78836 0x141420d85b3018e 0x11fc2968167012e) (w 0xd418b809f011e 0x74039806f08be 0xe2c017803b01da 0x13403983970072))) (q (q (w 0xca41c38420805f 0xd401780c4809b 0x1dfc25e8cd0805f 0x1ce40d87351032) (w 0x5540a981571285 0xc5c1c98397084e 0x3b400e802f0176 0xcbc5268854811f)) (q (w 0x27c099840316ce 0x2ec0268421034a 0x136047801d005e 0x1f1c0998df70015) (w 0x1ef400081491582 0x1341ca831712f2 0xe546ff801d005e 0x2e00e802f009a)))) (q (q (q (w 0x2c09c812907bd 0x12344aa400b803a 0xcb200ec0ed08c2 0x3b4488402f81da) (w 0x23e07689de809b 0x1bd204bc0ed1659 0x3b400340c781da 0x34e07688d0800f)) (q (w 0x13ca094c0ed1759 0x3b4484413981da 0x556076877a82a7 0x2ca20aec0ed1551) (w 0x3b422e416181da 0x6fe0768c86830f 0x227a0e9c0ed1955 0x3b46a941e581da))) (q (q (w 0xa560768c3c8447 0x7c20e1c0ed0385 0x3b449041f181da 0x5960768164864f) (w 0x285a194c0ed1285 0x3b45f4432d81da 0x7b607681ec86a3 0x29ca1b4c0ed0c6d)) (q (w 0x3b4613436b81da 0xe2e0768c88870f 0x31821dbc0ed172d 0x3b43aa43d381da) (w 0xfe60768a0287b3 0x23021ffc0ed13f5 0x3b416c442181da 0x244350841681db)))))))) (q (q (q (q (q (q (q (w 0xcdc6938b670856 0x11ac362802100b2 0xb661408d108123 0x25bc41481991afd) (w 0x66631e8205034e 0xfd220bcc9f1ae9 0xc4418680010362 0x2c6e444279052)) (q (w 0xc44553442b9732 0xc34715443b861e 0xc2c20b443f861e 0x11764208417861a) (w 0x2d9a21dcc1f0875 0x10fa22fc30f0616 0x1ff43d244619526 0x20a223fc43f08aa))) (q (q (w 0xc3423f443b8876 0x1efc431447f861e 0x2324426448d8fee 0xc2c2e789990957) (w 0x11e442644d3861a 0x2114187830b022a 0x144627f83fe89e7 0x144e187830b1901)) (q (w 0xe4c0ae8b8d0df1 0x11844244515883e 0x1b4c5bd88628a2f 0x215c188830b09da) (w 0x6841c58c448a57 0x13fc0e588ab12ce 0xd2409486668a5b 0x213446488410856)))) (q (q (q (w 0x107c295830d0616 0x1a64355886309e6 0x40c42441298b8e 0x1f0c06b866708aa) (w 0x1a279c30f061a 0x199c69e81ef13fe 0x13cc42d83f5034e 0x1ad413e8311061a)) (q (w 0xc44718848d0b8e 0x2102003c43b061e 0xc2c003843b8956 0x1e2e38699061a) (w 0x13fc2468d4d0ccd 0xc2c21d852b000e 0x10ee2e38699061a 0xb1c23f82a707d1))) (q (q (w 0x21043c189cb1052 0x218c42688c9097a 0x4a4424845506da 0x1c21d885b07ea) (w 0xc2c2e386990d6a 0xc3c1888309061a 0x14b413a4007891a 0x11e443142c789fe)) (q (w 0xc3418583eb0d2a 0x218a1f4c845061e 0x10ee27686a70a26 0x2d12246c845109a) (w 0xc2c42683eb08f6 0x1fda255c75f061a 0x1e9417c8421143e 0xc2c05f82690cce))))) (q (q (q (q (w 0x27c0038811061a 0x13cc1f4884c89e7 0x1c093881087d3 0x11040a643e987d2) (w 0x94c14b819b1756 0xbdc22044f38e9a 0x13cc1af86670716 0x1d3412982970336)) (q (w 0xbde003881107d2 0x1140378be70f49 0x1e0c176865e87d3 0x11fc2a080d70d6a) (w 0xbdc41480bf0bba 0x123442081291092 0x16aa23fc0071022 0x215c1a48a2b1c4e))) (q (q (w 0x10fc359894916f6 0xc2c038847f0f4a 0x212400388110622 0x210417b88290252) (w 0x109a23fc863091a 0x5bc42b442785ee 0x216c1cb894d07b6 0x218c2468841084e)) (q (w 0xfa423f87f70442 0x4a4424830f061a 0x199c42082f71052 0x20a4094851682df) (w 0x4bc25543e985ee 0x35c3c1897f108a 0x1a4c50d84551362 0xc34185884d1192)))) (q (q (q (w 0x212417b8829061e 0xfa43d2816f0252 0x218a1f4c0071022 0x4bc3af8ad50912) (w 0x37c3d28783109a 0x1a4c50d8455087e 0x5bc1f4804507a2 0x4a442482f71052)) (q (w 0x4a6187830d0616 0x4a418783111c5d 0x372a17bc23502df 0x1fda188c3110616) (w 0xc4442b89dd13a2 0xa5c14e829f02ce 0x211405f82f785ee 0x213400388110876))) (q (q (w 0xfa617684988623 0x1e92213cb671089 0xa6221fc31108c2 0x1145468b171c66) (w 0xa6600388110252 0xa6408f82c3090d 0x13542f7823511fa 0x1e941848b5f02de)) (q (w 0x213400388110622 0x5be21f88490a56 0x27c01a8c0915a5 0x204418887a502de) (w 0xffc21f8849000e 0x20a40fd843f1092 0xe3404b84b0806b 0x1e9401a845c812f)))))) (q (q (q (q (q (w 0x105c3d240358622 0x34c4d3416f8622 0x12cc18380d38856 0xa661c981290612) (w 0x210414c81030ccd 0x5be01a852b02de 0x4a42158959165d 0x16c32742998a56)) (q (w 0xc443d2830d0616 0x17f220bc16f1092 0xbe406b843f97f6 0x267c23c87830d4a) (w 0xc24186830b10c6 0x2114424884d061e 0x5bc20b88410532 0x10020b7c129006a))) (q (q (w 0x1fe41ef86a300ca 0xc442158349072e 0x287a032c1cf0a56 0xc443d2830d0616) (w 0x109c03286668533 0xd40fd830f0616 0x5bc04f82991082 0x14cc1f08e3c806b)) (q (w 0x308c33384710d46 0x117c422842b0692 0x7ec4268311013e 0x4a401a85050a56) (w 0x1e94110819880cb 0x216c09c80450622 0x10ec422416f8a56 0xd4426806502de)))) (q (q (q (w 0xd618887a508ba 0x186418288810145 0xbdc408406591fa 0x260c0a6416f800e) (w 0x28c42280451536 0x21040b7809f08be 0x5fc26a861909a6 0x1e9409480350fee)) (q (w 0x14ac00388110622 0x1c0c7068146800f 0xd141c4802e806b 0x39c08f41298626) (w 0x174a0ccc05502df 0x218214cc443099e 0x1c442c841138226 0x240408f42f78a42))) (q (q (w 0x23f46bc85468613 0x24cc3648045013e 0xfac0bf8b551686 0xc361f18aca8617) (w 0x12ca187c419005d 0x296457c4105820a 0xc4602287d10d1a 0x35944bd8bb902c9)) (q (w 0x1dcc01744018396 0x1e9c2728812882f 0x109e46f8cd08833 0x12f421dc0070b59) (w 0x110e113822b0cc6 0xcbc1a487170349 0x117e532859c88bb 0x283401783f9069d))))) (q (q (q (q (w 0x11865068148869f 0x2a4439984bd16f9 0x1fa41c8846088ff 0x1dcc1a780ef0ada) (w 0x367c4e8434f89fe 0xb6440e86008723 0xed402d8207027e 0x1c2e789ab09aa)) (q (w 0x25741f5881a88c3 0x123611088271042 0xfac2fd84310449 0x1efc15189e71c0e) (w 0x173c4e88263091a 0xe4431685c7132a 0x123604f8138844b 0x8407180131781))) (q (q (w 0x11ac3628b6708ee 0x1266003840b047a 0x14ec29083550b79 0xdb427483ca8957) (w 0x134e09981d4899f 0x120c1e8807b0609 0x23f42e7899906f2 0x1c4c33a407b89aa)) (q (w 0x193c1b684550042 0x102c23e847506ea 0x386c43b436d800e 0x13ce23d811c87a3) (w 0xf9c0cc89db0a35 0x171c3998a910bde 0xd5424143e7800e 0x144e00384e90a36)))) (q (q (q (w 0x1c5402280d70801 0x194c143451789ca 0xd8e1b18bde8a57 0x1cca296c3491219) (w 0x83229dcaa5078e 0xa0c22245458ab6 0xf5453a454786de 0x249a1eacbaf02fe)) (q (w 0x173c4d58a691762 0x21e415e456d800e 0x1c1d38000857b 0x16b60038a62874f) (w 0x178a002c0070009 0x1c2f345b3800e 0x79e00381e68b7b 0x19ea2e2c0070d6d))) (q (q (w 0x1c4f545dd800e 0x179e003867c8bc7 0x175a18ec0070639 0x1c2ed45d7800e) (w 0x18460038b628bb7 0x6da319c00714fd 0x1c24941b7800e 0x185e00386168927)) (q (w 0x344a31bc00719bd 0x1c4ed4643800e 0x194e0038a5e8c97 0x15aa29fc0070a7d) (w 0x1c6b4456b800e 0x104600384108cbf 0x25da125c0070495 0x1c01f4667800e))))))) (q (q (q (q (q (w 0x18060038600807f 0x351a33ac00719fd 0x1c006467b800e 0x19f60038d02801b) (w 0x3402245c0070915 0x1c1f24693800e 0x1a5600387d287cb 0x30721cfc007073d)) (q (w 0x1c55846a1800e 0x44600381108d4b 0x146a358c0071ca1 0x1c179451b800e) (w 0x1ace0038afe85e7 0x24235bc007157d 0x44c49d4007800e 0x410b82128123))) (q (q (w 0x12942cf84a28227 0x1b5608c8cc08b3f 0x1102370c1cf13ed 0x4ac19244398872) (w 0x1d9c00584b4864b 0xada220c39501fe 0x98c065819503d6 0x15fc4e8862d051e)) (q (w 0x8842228115187e 0xf6c1e9832f07c2 0x9f41ca800907be 0x1bc401881a50806) (w 0x107427686a719de 0x1ab420f896b0002 0xb1410240cb883e 0x190408f828f8606)))) (q (q (q (w 0x171c26a85ef11fa 0xe5400481528d5b 0x9ee1ca827a8dcb 0x110413d8dc50dc9) (w 0xc41ca88d684f7 0xe540ae46e584f6 0x9ec06586e50012 0x1b9606d86a88197)) (q (w 0x12d437ac00b1005 0xe9a25ac0cb072a 0x1d0c3d787db112e 0x34c52380c3007a) (w 0x12cc0058b7f03e2 0x40c5ba81c30656 0x32c1ca80090c72 0x34c25a43a78882))) (q (q (w 0xe5400483070966 0x1192183c3a70196 0x23c1a183dd06ce 0x1bd425643678952) (w 0xe54004894d06ce 0xc1c01883a70196 0x4542dd8a7c86cf 0x1aac4e88c3f124e)) (q (w 0x14a42e383ff1c86 0x41f0880b02ce 0xcbc20181a5006e 0x12b4005880307be) (w 0xe5406583a706ce 0xc1c56e83070062 0xd9c46b808e86cf 0xe5400483070062))))) (q (q (q (w 0x278c3128432860f 0x85c281816706d6 0x3e44978a2b042a 0x2fb40a9832f006e) (w 0x32c1d3830700e2 0x3572065c3950012 0x23f467a8301045a 0xda409b430789aa)) (q (w 0x3fc07c83db0012 0x29321b3c39500e2 0x1c41ed836713da 0x273438a4367872a) (w 0xd9c0a943a7816a 0x54e1ca800900e2 0x1bca1b3c9e10229 0x31c428183b7098a))) (q (q (w 0xe54004836b0ac2 0xede13d8031006e 0x2c443a58ae30e6d 0x171c2f7811f17d6) (w 0x2c4408f44418002 0x171c35c85ef016a 0x32c2208275034a 0x9ec08180f901ae)) (w 0x54c00083b70dde 0x883 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,2312447264809442618846977190068263),(2,1805962143481282566),(3,282281462117727569246540783638),(5,14161666199),(6,435608955238972847604334823372807269957642),(11,6937391256114866212516770131591240),(13,995415378846400626),(14,8006855315719552426126),(23,116561924391106),(25,100066161713182),(26,8670987648568349024423),(30,15436537953),(31,3689785713937504026653),(32,282280555275775397087943393303),(33,102816082419832),(37,986406528176349339),(38,977399330331181209),(50,15975668589030484992022),(54,8671005642625087955083),(57,12987489712676319395894),(59,86871082729502),(61,3948013102775342137361),(63,118211795632242),(66,117277610963816738579562513),(67,157232243359766),(71,121510733349058),(72,842273747042017394),(73,932347938948333688),(75,4766911016672049768654339180806282),(76,968391028410359922),(78,571983915489844507729067917342),(80,15975704609030874193934),(81,157232243326990),(87,1040455771757142191),(97,64080706301457851414093963),(99,127008761249990),(101,120410416275595),(102,175934075502640),(103,465522895143708307142464802077541291606022),(104,8117553796211801309340),(105,8523391175782854901954),(106,8486344543255389225080),(108,50032745373715),(118,810745251450986635),(119,129207784546474),(125,120409073991837),(130,66499000662538279307149450),(131,65893393987035604224016527),(132,1040418382992457758),(135,108207347285611608764243998),(136,386577386038335467288713041540026365878298),(137,91268994965550),(138,1540279456911474758),(142,193520556769360),(143,157232243359758),(144,856757880895007686586643243027),(145,193520556769297),(146,103367622153040725921095702),(147,102816619053134),(148,8671010162719537586375),(149,118210050777247),(156,1040449725315334286),(158,1130531),(162,199018853261347),(163,13020487818),(164,13020520586),(165,66526963753015),(166,1859722),(167,13578425000093626638381),(168,14905419600110310195234),(169,120410416210059),(170,98968060395688),(171,13020602506),(174,986403780672684226),(176,986403780538417306),(177,126456119410718),(178,810744151738220686),(183,1288079523287515147),(185,10846928735012546469894),(186,10847144907794660253702),(187,10847144912192706764806),(188,100066162507806),(192,71031550058814713116287135),(193,126455515512999),(194,202317388062737),(195,977399330801049742),(196,87421443047452),(198,66196436693305054948745230),(200,842273745968218226),(203,2211005499581924213504224828604426),(204,1288079526508879883),(206,1040455773166624883),(208,1040455770481967273),(209,127008761127078),(210,1753174),(215,12322888959833724805134),(219,17531121683048928624328710),(220,10994736874783114616842),(221,10994736881380184383498),(222,7158187983745028841627),(223,842273747646120104),(224,1058442131310518414),(225,842273746907775115),(227,1058466322915647630),(232,134156257820765),(233,8523238036351483216022),(234,13825605713),(235,1414190210337841178),(236,1053944579064422538),(242,986406526230118514),(243,7464226347673656477517067024203848),(246,98967926169768),(247,842273197487636595),(248,8080642294766793973914),(252,1657381842778980369),(257,100617059360865),(261,8486484176836486152307),(263,792729752825872427),(264,828762948495392865),(273,65893098771575330949005467),(274,126457663111215),(276,8670757939147554734219),(283,517973337956999210),(286,517963990832963606),(291,1378133375638200343),(292,11289920813158069854226),(293,34456525915544701768908806),(294,842273747108970610),(295,100617462112370),(296,102816485367922),(297,102816619585650),(298,1053962173196869770),(299,100067639189619),(300,102266662445171),(304,1035946125889749142),(306,62476170255734852596577957397422997538),(307,69823841746828046554751146),(308,103366643867762),(310,126034796609696959604080660),(311,8523229028602338467990),(312,851274341038809102),(313,270248416456818714),(314,8338914727845095194738),(315,1585333595798208599),(316,1585333595798102089),(317,120410416038027),(326,463901001343385614),(327,96725207668329623993933838),(328,265743168031678486),(329,828762948696850455),(330,986399382491603098),(332,1062968823366779037),(342,203417369329699),(344,3154452505),(347,36269877760486248263516184),(348,824258247879999602),(349,8523413693229088161951),(350,8338761585115591278706),(355,71032915284528045936205938),(356,8783244030076981211564326233784343),(358,52174531574135881641439197620817240110),(361,581898014015761143379503005719),(362,1585333595798167632),(364,30239791308823),(365,119309226369078),(377,16617317561419300461217300369379508230),(379,61484056442545548688442607980019204146),(381,193520556802136),(382,111829881547431942942285874),(387,12214992956),(388,252227969492402190),(389,571983612962890379634149679130),(390,1585320401323024461),(391,8080642294216836841666),(392,927848186470547471),(398,1769969634775760968),(401,120410617389210),(402,69822365953252905672663086),(403,69823546729544850863652978),(404,8043744285425212391538),(405,986406530189901978),(406,842272098110136459),(408,297137346941367964621597106216),(410,247617327555184482969746423836),(414,12027664488512367419398),(415,12027736546106405347334),(416,12027736550504451858438),(421,1441254147555033184),(422,8670987630975357501578),(423,1058472920454709362),(424,842273746907816075),(428,108207347195519275251580986),(429,7545972484459510328561382350872595),(431,124257096343666),(432,127008157278374),(433,1040449724912812182),(435,103371053603217308566208566),(436,954878033860771985),(437,1058470171944542347),(438,31608697296444705490859237808514012121835503763462),(439,517972787932479526),(440,12215058479),(442,2028466290842674116885172300431366),(445,70730204160225929742893102),(447,12765628834200420605963),(448,12175256455500821782538),(449,12175328513094859710474),(450,175929980952593),(451,8670987644721400709314),(453,98967590600871),(456,113261912113199),(461,71032730812578761746538634),(462,927820697336930319),(463,193132550029904561722414415878),(465,53332421484570),(467,3210102802481504575514),(470,119305132580920),(472,113813212414094),(473,1360145915297783822),(474,43433863667734),(475,1058472370967797899),(476,265738769112735770),(477,1017933926738837618),(478,127243907139973097386860582),(479,463901001410535438),(485,1504246261309063238),(486,1504246261309063182),(487,1504246261309030414),(488,927794855391395918),(489,69823546711526053099217038),(490,4746655843864587399496715541536906),(492,8670956116774357254286),(498,1837523629186359375),(499,2028481148239097785172451578339351),(500,1414162721943052317),(502,1062978719843835950),(506,58830449360938),(508,8671010165468115255410),(510,14027440272),(511,8670987648569691291822),(512,1058448728514576526),(514,2028466291749516060052333485178886),(518,61484137579594074254026127533993844763),(520,284756435760206032662715162653),(521,14942268070955837972498),(522,282280555275775397087943393298),(523,8338896707400211382386),(524,10552415912155362811918),(525,118211795902578),(526,120410819158130),(527,120410953375858),(528,56524034363531698291957874),(529,8043483056850581823504),(530,981871040697942032),(531,436899745148305425),(533,127008090284239),(534,34760639186070445586989094),(537,1277980),(538,12215115830),(540,8080520683831348682891),(541,30226724573093377717182498),(542,1035914235689615384),(543,8670843516337842790554),(544,8486488676033906171935),(545,2028481148238950130156719084806178),(546,1540278906820018198),(547,32989308665882),(550,12617969311018801094687),(551,7600896314770914394139),(553,1540279456911474710),(554,1558295504352788506),(555,1504255607157899278),(556,1855549573440340016),(557,12618117929805699014681),(558,8523328116583991533599),(559,113647624244424871515144248),(560,819698566112337951),(563,118761685803158),(565,2080555022),(575,981897974974709789),(577,481935193277063238),(579,1441278887372185660),(581,297135835857889432578000748568),(582,1040449725315268631),(584,10994750418568285085706),(585,930967483754975380807849967688),(586,1771099121151404851214),(588,2332729673507765141262236760924182),(591,252227969492369422),(592,1288061931101593622),(593,30790016974870),(594,66528238829624),(595,15975704552955713871886),(597,113652235457531251960594505),(611,1040449725315694730),(613,262473513392659557448776220682),(615,7018540696129529434651006299881542),(616,8486322008206566809616),(617,113260369223761),(618,432),(619,1585320401323089937),(620,12765628834750780792858),(621,986406528108871734),(622,12618090910408166268998),(623,12322861933837510909966),(624,2914801762269296582678),(625,12322906976431257542726),(626,1288077325875011598),(627,3579078221848289452046),(629,1062978720179241074),(630,420),(631,113259899002972),(632,416),(633,1585320400987488281),(636,194620672491619),(637,194621209362531),(638,194621209395299),(639,129208120270962),(640,123616354679162591376637986),(641,15436898419),(642,15705333875),(643,711622072807579678),(648,71032915284523648158122098),(649,960673812940915499691307376719),(650,8670956121173276508274),(651,86446866914429972905386015),(653,14315123814493904920648),(655,50029859676174),(658,579425459663930110100767072398),(661,2066283061724846440470),(662,1040455773300908239),(663,481918149437308975),(669,3579064714900919205903),(670,13208413748962376736809),(671,14351832620417824284678),(672,788217356501565579),(673,747786514412194790885234630746),(674,8670992143371145175206),(675,6936868843000473018281953585455155),(679,8634058129426230091926),(693,4021867640762111950892),(694,17780452830676257372643791779796344850),(696,29922832695026112912244742),(705,1666451723256750181),(706,123617129618055172626784290),(709,53330340937759),(713,66526963761208),(714,134704066871402),(715,16443400371),(716,124808731189362),(717,134155586125907),(718,134155586650226),(719,63473070155292609173970966),(720,124258908258418),(725,8634058125027579355278),(726,264949393471234821048244518918),(727,16443416690),(728,66526963499033),(729,1823976541990764550),(734,1841990940500246534),(738,30226576990133590396829724),(739,428),(740,851283145856974962),(743,424),(746,827042477460455760500823244872),(747,1751918947952836614),(748,1035945575932575886),(749,1769933346462318598),(750,1824012830304206920),(751,14315123789751604543522),(752,927848736225615887),(753,1747451636638908488),(754,32438948806682),(755,1837523629186318408),(756,15089887040847405711394),(757,3449143),(758,176478864670768),(759,3514655),(760,3547451),(761,873795096478564507),(762,3186959),(764,121510732693532),(765,193520556802127),(766,873801694353506442),(767,3514641),(768,130869909538296972991258638),(770,3514649),(771,1058449279075737739),(772,716158660535648313),(773,3514653),(774,927841585306673206),(775,21475295279),(776,14942272545964605792262),(778,86321931419664),(779,255045873156951779398740230154),(780,3547423),(781,14499591230488700059682),(782,8670987649120252543114),(783,14794739135668052885538),(784,3187043),(785,3187015),(786,3959816221),(787,3186983),(790,491567),(791,3186987),(792,1630361895557636173),(793,15089702383366206349318),(795,411077715827796721407849408258558233034758),(798,303),(800,3547439),(801,14942074387581001416719),(804,3219787),(805,14351814606019314769930),(807,409871001766641678),(808,7158183480145401471146),(809,247605841542286926641138581510),(810,3547447),(811,11437499272096421175334),(812,66499000275189672045895722),(813,7711671380097067376783),(814,8486430098999025975343),(815,15052993577442286829597),(816,87421510336535),(817,247606446115881701997610811420),(818,927820696128839695),(819,4464625532826792239192),(824,57179973812241),(825,842269899086766219),(826,17780452833154253255857309269266481170),(827,3318087),(828,3318091),(829,16616546745664767841152857628687286278),(830,30226060341671993282936863),(831,3318099),(833,70730204155709134499217450),(835,3187019),(836,1130597),(837,86445796998759650079006742),(838,10604331038),(840,36573806464478870050832398),(841,15052993577442018517068),(842,30226724568576032986357789),(843,711652310518538270),(844,3514703),(846,3187027),(847,15436169318),(848,1072090531616993043387986993181),(849,7674777888649368551563),(850,30226724537062931430776866),(851,3449175),(852,32989308600346),(853,3514711),(854,265738769448296462),(855,6442901551),(856,15052993577442152669209),(857,2332724721747608004249687077175327),(858,3514715),(859,30226724568591977582886946),(862,10470113308),(864,353),(866,2080587798),(867,1130616),(869,15704604778),(872,87421577068602),(873,3449191),(874,981886983817388059),(877,297137347494716231541116469282),(878,3383659),(879,3416427),(880,1058472918575571058),(881,3481963),(882,270248416054075421),(884,8670956117324985655441),(885,269902968788146322503121567778),(887,15705358563),(889,990912328974811250),(891,94904624852840169098043423),(892,8080646800015688802418),(893,66526963753039),(895,3416435),(896,3449203),(897,1058470171944280203),(898,573055446647536724749984978595671617896482),(899,120906233092572646318964786),(902,109412029908202684592807978),(905,1504253408134668358),(906,1288077325875011610),(908,117660227076154),(909,6510280783),(910,50031738740758),(911,7932888173449789522070),(912,11806790008317905551416),(913,8670811988389457387634),(914,106664909946937),(915,27506272499040244306853919),(917,119305132630072),(920,3948067152569081397327),(921,6510280784),(927,927828391167139870),(934,842273746773524594),(939,10201677848),(940,468427693735149616),(946,117657945710681),(950,968390482211291161),(952,2066283055127776673814),(953,124259244089458),(958,1950106471165779999),(962,175925820325917),(964,436897547668619311),(971,1058473471284658290),(974,517964540790104090),(975,289712427268387664956875931682),(985,1040455772025569327),(988,124259109585010),(990,113811198828682),(991,8120623151),(993,1058448728716075162),(995,12483379258),(997,8633923006042299809964),(998,1441218404903411729),(1000,13825556558),(1004,14630862938),(1008,986391134678147211),(1010,1040455773166624918),(1013,986407080079966322),(1014,468427693466714160),(1017,12215058489),(1020,129206509478058),(1021,63779392733266),(1023,8634058098081557733406),(1024,1040455773099507878),(1026,1693479915943264352),(1027,1058473471284396146),(1029,837770147146154099),(1030,1053963273782313099),(1035,1657451113152634897),(1042,6899902034917157068915),(1047,963872582959571002),(1054,1099002568590942322),(1059,8338910223695779127410),(1071,1099002566443196530),(1072,846779546565165170),(1082,842274297670320242),(1084,124256962101362),(1090,1017928976990388338),(1091,986406527370879090),(1097,986407080079573106),(1110,1058472918307479666),(1114,1058472919582457970),(1116,6936818044912748806259),(1118,1099007517198532722),(1119,6863017558368448749683),(1121,8523413677836462268531),(1122,11678122040),(1123,1058448728514674830),(1124,1504255607157899334),(1125,13960339651),(1126,118208171425846),(1127,196819561537571),(1129,15839617219),(1130,113813010628689),(1131,113813011112078),(1132,12765561280205473407007),(1133,873801694353678490),(1134,1360112928807968785),(1136,3383655),(1137,3383583),(1139,8633950027639795433610),(1141,15435898976),(1142,106664910119050),(1143,166029410222094),(1144,87420905979928),(1145,3449209),(1147,86446239720618523519361046),(1149,1058459725644046478),(1150,3547457),(1151,10551947485560669921311),(1153,15052930516600733884422),(1154,544992185666699311),(1155,3383599),(1157,837722313356206107),(1159,7932942225441410867314),(1161,3088737),(1162,4464359791307088150553),(1163,202317388120111),(1164,269902968788123804504984715298),(1165,1693419988130259032),(1166,62264771448417490877800470),(1167,11142297321521979711530),(1170,53332421509149),(1171,26391433527334),(1172,3579082731498989117471),(1173,107214867447922),(1174,3288653839),(1176,932332544376094859),(1179,252227419736555537),(1180,1058466873409683661),(1181,842273747041992818),(1182,3383611),(1183,1035907085978312785),(1184,711647912471961630),(1186,16376160370),(1187,842273197286178931),(1188,3481959),(1189,104576031436796394391986205),(1190,1040449725315760270),(1192,70730646787499311108415630),(1193,113810124955694),(1195,71032730740451889146880014),(1196,119861331779699),(1198,66527366348848),(1199,114363101986887),(1200,11806898094157930905656),(1202,1288079525166702606),(1204,129207784300717),(1206,87417617055760),(1207,11142315338119512449038),(1208,8634058125027579117706),(1209,517946946456313882),(1210,66526426824752),(1212,13020586122),(1213,842269349196808334),(1214,282280554095039643588122443794),(1215,968374535870169230),(1216,1396182408629731366),(1219,2629947),(1220,85772108242972),(1221,66527366414392),(1223,14362427478),(1225,981868288160776281),(1226,3514721),(1228,3481935),(1230,10201276503),(1234,1130592),(1236,15503736970),(1237,3481903),(1238,981886983817895994),(1241,96217938911248),(1242,579425459663930110099156361354),(1243,12215058480),(1245,986395533261389980),(1246,14765744323),(1247,3383607),(1248,986391685037965471),(1249,1058466873409265803),(1250,3209985700644386029599),(1251,8633913992245169840270),(1252,8670960626972464005234),(1255,3579082707306444627982),(1256,458799),(1257,927844338112880718),(1258,12214943798),(1259,57128644878783260614418486),(1260,118209782210698),(1262,1040432131183337622),(1264,117659958714422),(1266,8634112154473641828406),(1267,12214599737),(1271,8670811988390866919538),(1273,103366643826827),(1276,481917598876016666),(1278,8486434621845811880075),(1280,1040432681274695830),(1282,70730646877534465519370282),(1283,8670956105778502656114),(1284,788217356300238987),(1285,69521277926230652866912298),(1286,14430003350),(1287,66527433523256),(1288,932341340804694166),(1290,968391028141899890),(1292,8671010163818981802098),(1294,968388282987126926),(1297,126458200129735),(1298,1058470170803527855),(1299,13429720619805338624043),(1300,9664462904),(1301,1040432130981970062),(1303,581900130410798836606309752970),(1304,119854821253149),(1305,15503745190),(1306,1612355193964904486),(1307,106665178685611),(1308,1288072927291629590),(1309,8670987639222433071242),(1310,8633787858466026315806),(1311,1058466873409249419),(1312,1053968764360220768),(1313,6510313551),(1316,3481969),(1317,819742553892372496),(1318,14295900304),(1320,129758144512139),(1321,3039543),(1323,102816753819802),(1324,106664373108874),(1325,8670879544034477555811),(1326,1657391190574424112),(1328,102266795671609),(1333,1612380482732572742),(1334,100066161819678),(1336,1657391190574424111),(1338,8633913992245169733770),(1340,10201014327),(1341,113812541137055),(1342,1053944579064004651),(1344,12064621012759039246370),(1345,914332989542072475),(1347,11031603344631304355874),(1348,13208413755560050876454),(1349,129207784136843),(1351,129207784038539),(1352,6510313560),(1354,1441280535833690160),(1356,96768432914478),(1357,1040455773166624934),(1358,7464223872398003729398358012690466),(1359,113812741693455),(1360,7261682063565781206096727329161263),(1365,13355929156955920621615),(1366,8523413693780991590574),(1367,1058470171944542378),(1369,247614002861602096447494873094),(1370,103915594293390),(1371,96218677321870),(1372,11585073225236054728730),(1373,14362542169),(1374,166029410254862),(1376,986391134678106271),(1377,96768768655499),(1378,166035852746794),(1379,792729752825061391),(1380,14698438810),(1381,193520556802128),(1382,1058472916629209118),(1383,96768164479022),(1384,282280554095039643588122443799),(1387,129207851409579),(1388,972895730905194646),(1389,113262180630586),(1390,114363102093451),(1392,1666447868322136114),(1393,4243233054552609906714),(1394,118211594494102),(1396,12148154512),(1397,1288072926217814033),(1399,3023159),(1400,166029410254886),(1401,1058442130840871051),(1402,486447589735653418),(1403,104576326557677773400432651),(1405,1035928531555958934),(1406,581900130816564151434351984796),(1408,9529860139),(1409,61146921947822517541241761887934545954),(1411,71031291772860386881126478),(1412,6369256027704488171994453201109019),(1413,175929981108279),(1417,927827844632526872),(1418,837756952133451792),(1419,124807925784691),(1420,747785303825726813419417763887),(1421,226505905512496),(1422,1585320401255915597),(1425,14831853648),(1426,981870487116668955),(1427,1288061931101593614),(1429,767611684168065468537604784168),(1431,1040449725517127830),(1432,262471398731836522570574807046),(1433,8043618185734217187342),(1434,1693419987324829721),(1435,129207784661197),(1436,129207784562893),(1437,113261912195126),(1443,11142090152090762821673),(1445,1657384043480358991),(1446,1058448728715944075),(1449,411078048925822023393198867443441444667426),(1450,193520556769359),(1451,59378997100592),(1452,7600878300365559554063),(1453,13355924648406880313355),(1454,11437373169657520209951),(1455,28723388447),(1456,14315123789751940145186),(1458,1058452577610784939),(1459,47834259308566),(1460,6510313552),(1461,287),(1462,17044175241230),(1464,1450044),(1465,1657384043010449455),(1469,1612355193965133894),(1470,981897974974726225),(1473,481917599077490714),(1474,1548336),(1476,1842027226665984034),(1479,7637825843261500375206),(1481,4243215057748501389391),(1482,12322888965331752706122),(1485,12618090908207934595091),(1486,8080367511959618904086),(1487,262473514573395310948597170186),(1488,10551974509357457203214),(1489,2454453842596057850413397265711122),(1492,8671005645374336917646),(1493,124807254859944),(1495,1040455772025577647),(1497,990912328102273183),(1498,986403780672577695),(1500,102816485294234),(1503,13208386729564038815782),(1505,120402764980251),(1506,26296313544650701335158813),(1507,15827824379233628250182),(1508,12765664862997775466522),(1509,1053908291220725859),(1510,1058466873409495179),(1511,8120623152),(1513,819742001720664094),(1515,806229552631603247),(1518,972895730301067417),(1521,111833608276130740463616023),(1522,1058449279075868826),(1527,916177787583101432530488442964),(1529,202317387915281),(1530,13651113095329265180691),(1534,109411734719749163661615131),(1536,103367400792108542871592982),(1537,120960977158219),(1538,47832447049742),(1543,911194594874894963669297659948),(1545,1515568),(1546,111229698818180833809653831),(1549,2069053383298060412922936460328966),(1551,371),(1558,1666430276136091730),(1559,262466865186225991416331493382),(1560,69823841881953629843873951),(1561,579425459663930110100766834826),(1562,927825094242844729),(1563,11806974659751723786296),(1564,4219253764885110406635521900691482),(1565,842268247806033966),(1567,6979977264),(1569,1058466322915647503),(1571,1414162721406165018),(1574,1058460275534053515),(1576,936862535235526801),(1580,932345188155777078),(1581,1040428282691272873),(1583,1288079523287638030),(1585,106664977424522),(1588,995409330659524750),(1590,128658296356969),(1592,8671005660219421343883),(1593,107214665932886),(1594,103371201321300480420937750),(1597,13355924648408021327914),(1598,927828395059970191),(1599,968374537144442910),(1605,65893947393870761792094364),(1606,1693419988130259000),(1607,8670843516337842946223),(1609,47832447049754),(1611,1058466323049701515),(1613,43433863667738),(1614,411078048925814595148352666896638757109794),(1616,968374535332282392),(1619,1040432681274720431),(1620,114363102224523),(1623,359),(1624,8523364137141049614495),(1625,11437499272096421175318),(1626,102816485359770),(1627,1040455771018879144),(1631,8486430115490425069607),(1634,981897975645864011),(1635,8633913996085943459883),(1636,102264782405689),(1637,119857237540957),(1639,927827290380279867),(1643,34458075469071241793814562),(1644,10551974491763392094230),(1645,1035927977906790439),(1646,8043708259925788049435),(1648,7895891077218414886959),(1649,21475328047),(1650,927828391099752463),(1651,65889888668765151050661916),(1652,104576031409769848825667615),(1653,12765628834200420999194),(1654,7018293144695921571928420030791706),(1655,413),(1656,1058470169058599051),(1657,1950125162796302374),(1658,491568),(1660,491576),(1661,112443752355270242096021554),(1662,10884029392041627942946),(1666,747805852612901954708832616486),(1667,32438411829274),(1668,50031738830877),(1669,6863017558368784269427),(1670,503637843795665278203456558679590902759458),(1671,549957784193497929607120731413282958934050),(1672,458800),(1674,7870322672225898957079418149060642),(1676,1040432681274704047),(1678,53332488609809),(1679,491537),(1680,2454441465010640245104871706296354),(1682,936862535235256395),(1686,517946396431958042),(1687,100066027577372),(1688,8670902060383414247575),(1689,15089887045796214743074),(1690,846853145309220564801958363154),(1691,175925551767569),(1692,3209985700644520189978),(1693,247606446115877198397983440924),(1696,122105197404644304371384354),(1698,50031738740750),(1701,824254950418817166),(1702,1058470171138973835),(1703,66526426824721),(1704,409860005374976025),(1706,103916399558752),(1707,123616354679158742280585245),(1709,12027736552154121953286),(1710,100065222270992),(1711,1062978719373934731),(1712,1058466322848489614),(1713,12987345580991609167930),(1714,1058448728514699406),(1715,59485062437019639940397353020015870024),(1718,102815747006621),(1720,8043708243427744768027),(1721,206716307021912),(1722,12322780866295170981919),(1723,1771099121151404851217),(1724,11141234737),(1726,8043744286519219970071),(1730,13960241230),(1731,986401580642426958),(1732,8043618185727237677083),(1733,986401578629161038),(1735,118477903405421912725274630),(1736,100066161795102),(1737,8523413693231168676015),(1739,16949685320931284633034605010952142854),(1740,102814874558560),(1742,1515580),(1743,113261912113209),(1744,13893132430),(1745,539769061058762446553242501160),(1747,1540347076943732806),(1748,7018293135022669957784852675117087),(1749,108203104088588605979025455),(1750,13872987473606244515896),(1751,1053944575439527979),(1753,7600896314764337471503),(1756,837753100084912186),(1757,927825092632322126),(1758,5608458783281008812048),(1759,8120565785),(1761,12618036865563303231567),(1763,71032915230473305669951663),(1767,1058470170803527819),(1768,8486322015906839584791),(1770,55497419007054343473973257905663180870),(1771,10551929455768729018397),(1772,1630431714076123171),(1775,1040455771018895529),(1776,86871619608606),(1777,8634004020802041372698),(1778,702640713217220636),(1779,12322906976431257542670),(1782,108203325485547936780312655),(1783,8634004010904221769771),(1784,117660227149882),(1788,481918149437284378),(1789,1058442681200550027),(1792,202317387923503),(1795,13825409112),(1796,87419227701264),(1798,129205704024239),(1800,1612345298024603689),(1803,175932061483063),(1804,8634112156672665083962),(1805,66526963753040),(1806,8486434619096563007647),(1807,91277847448039477437923375),(1808,1932087675817869326),(1809,14905446625006609326090),(1810,8670843515787281645706),(1811,1058459725174530187),(1814,104576326557677776622018591),(1818,7505070978810781734718419558088734),(1820,1657368647431479341),(1821,3959660561),(1822,468427693466714159),(1823,129206173646986),(1824,87420772114478),(1825,11409670193),(1826,458769),(1830,66526963695663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2578003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc40782170c49 0x288c1b280b50106 0x10741b480c30d8a 0x2413a81a5110a) (w 0xc407c80d7072a 0xedc37784410056 0xae065827b0206 0xfd434785670701)) (q (w 0x331c40785bd1556 0x2b43e089e51046 0x20e27886df016a 0x331c3bf8c47101d) (w 0x13542f880f901ae 0xedc065827b0206 0xdba061c1530002 0x5b42de85371206))) (q (q (w 0x2b8c41c87c51542 0x1e54176897286cb 0x30c05583651076 0x1b4c08f800f0106) (w 0x171c27686c50bde 0x7c24b83c30056 0x54c00080f901ae 0x32c13d8103076e)) (q (w 0xcec0078d348057 0x6942ef86530d3a 0x8fc0f186ab043a 0xa34493827504be) (w 0x2b8c2f28df90b8e 0x1ed43d181b102da 0x1e843d8879b0f6e 0xedc01586ef092e)))) (q (q (q (w 0x54c00080cb003e 0x9ec07f810301ae 0x1644201815c8057 0x1edc1b584f5183e) (w 0x40048ae30482 0x1e8446b80d702a6 0x1e8c01883950196 0x20e13d810301fe)) (q (w 0x1e8c04189f90211 0x35c0a980010eee 0xac07f810301f2 0x10740ae408384f6) (w 0x171c35583668187 0x240ae8403074e 0xf7c19788d701ae 0xac4a681a50106))) (q (q (w 0x9ec0658031072a 0xac0a6861d0057 0x20e20f84b08063 0x31ec2a881e1036d) (w 0x14410240cb86f2 0x32bc5df40ff843e 0x54e30084d48213 0xa9c2e08587050d)) (q (w 0x87e609829a843b 0x73427a8a6b0429 0x8fe02283110e06 0x246c6e185a30b35) (w 0xcee1be8b5a84f7 0x16a404a823b04d9 0xc7430d82e9055e 0x2560b986290bb6))))) (q (q (q (q (w 0x5ce223827f0d89 0x132a11dc1390349 0x175c2ef426d8046 0xd961c9803084ff) (w 0x7621b3c4ff1109 0x88449341d99476 0x41bec1a706d7 0xc4c5d7853102ce)) (q (w 0x31a1c0c149029a 0x52418f8313029a 0xe9e1f5818c872b 0x211bc42d046d) (w 0xdae000816d06d6 0x27521dbc04507bd 0xe5434f81a706d6 0x26ac5628da086d7))) (q (q (w 0x2af220ec0010b9e 0x69c00085cf1356 0x35c665879c885b 0x2d9c04f812d0262) (w 0x1f644c783370816 0x17841ce8bb5119a 0x10743e8842d008a 0x69c0ec836b04fa)) (q (w 0x52418a8317029a 0xdae1ca869f0002 0x9344ea816d06f9 0x5340a4831503b2) (w 0x41ca869f06d6 0x12dc5b489a483b3 0x1a346a2884b137a 0x5246d0804514f6)))) (q (q (q (w 0x263a1b5c7c703b2 0x11ac20c809f141a 0x93434685c70bde 0xf84022836b049b) (w 0x210c53d8d851b42 0x2b221b5c1d90292 0x1a341bec11f01ae 0x30b21cec5c70bde)) (q (w 0xbe41fa82df093a 0x47c35e84f701ae 0x1c047068c5f0d96 0x171c276882b0bde) (w 0x1a340d387d91a8a 0xe5434f836b14f6 0xe740a481d91086 0x7640a4884314f6))) (q (q (w 0xc541898843076e 0x11cc1ba436b8292 0x102c090872708ee 0x1aac2f783371726) (w 0x2da090c5c70d6a 0x180c42781210d62 0x179412285db0b7a 0x1f1c074871d1a5a)) (q (w 0x1b8c386885d0396 0x1a2409e81a70b9e 0x1a7c1b581d90292 0x1d8205bc7d9072a) (w 0x1af42de86b1026a 0x1b2c1bc894b01b2 0x1ad4344813d1c1a 0xdac0a481d90b8e)))))) (q (q (q (q (q (w 0x11c423341218fb2 0x92447f83e7131e 0x22c12f80050c8a 0x1c742f286a9013e) (w 0x17bc09087c701d2 0x1a2409e81a70b8e 0x26940a487d906d6 0x16402a873b016e)) (q (w 0x160a4836b009e 0xc5c0a689d91109 0x9e400780ce816f 0x84432812508f2) (w 0x2c742d082350bca 0xcdc2e386ab132a 0x69c3e380b7131e 0xc5c0a68689027a))) (q (q (w 0x1f641ca869f06d6 0x2de0a480050f4e 0x171c1bc86991729 0x4ac365898f0243) (w 0x1a7c1b580b71c1a 0x143d387d9072a 0x52442781d90292 0xdd4384835a816f)) (q (w 0x11dc23984cf0bba 0x3c4d28b1d08f2 0xcdc5c9840b1802 0x1a2409e89d9131e) (w 0x171c35a86ab0d32 0x1d5a092c4ed0e02 0x5c409785bd0d62 0x1af44d286610516)))) (q (q (q (w 0x35c01080eb01be 0x4944ea8d2d0482 0x1c3442e81cb0f8e 0x13b435f86e30bd6) (w 0x1e9c05b8cef0b9e 0x1a2409e81a7000a 0x1141ca869f06d6 0x160a481d90fb2)) (q (w 0x26544de84b70bf5 0xdac00289a50b8e 0x13344dd40058292 0x341c35e40b7937a) (w 0x69c56480d701ea 0xc5418b8bb50f8e 0x35c08f40df8292 0x171c2f7837c81d7))) (q (q (w 0x52406f868d000a 0xcdc71085c681bf 0xfd427b824c824b 0x4944c7812b034e) (w 0xdac1ca869f06f2 0x52470686cb000a 0x4f606f87d903b2 0x1e9c63983eb035d)) (q (w 0x1a642f780051742 0x1f6409e87c70b8e 0x1a7c1b5814901be 0xc5c0a68885072a) (w 0x1a320d7c149027a 0x4c439d41d992ca 0x1af4469856517e6 0x1c3442e81d91a12))))) (q (q (q (q (w 0x17bc37886e3035e 0x1f1c2e38cef0b9e 0x1a7c1b581a7027a 0x37c3ec8005072a) (w 0x160a4884f0292 0x270c2e581cd1abd 0x6be05e8de0827b 0x2d54131835d0db5)) (q (w 0x19a435f8303060a 0x9261378a0083b3 0x2c2a126c2411229 0x146a137cab9130e) (w 0x182c088435b8c96 0x2a445b4858b19ea 0x37606e811196be 0xf8c1e683a516d1))) (q (q (w 0x7621bec5c70d32 0xe562c0857f03d6 0x146a1cecd190001 0xf3400983550bae) (w 0x664071849b0796 0xd562ed8d8e81c7 0x192c1f384810bc5 0xf2e2e385ef0332)) (q (w 0x1a021f1cc9b0001 0x23c06844198bb6 0x107620f87eb068e 0x7609c801d0855) (w 0x11ba1c7c38f0529 0x2216c46d12b2 0x67c0f6444194ea 0xf6a0cfc213042a)))) (q (q (q (w 0x11c421541ed86d2 0x2834572802e88cf 0x5fc0768ac28937 0x106c232449d8492) (w 0x12a611585de8837 0x2256c00b08c9 0x17a42f344b580d6 0x54e1108152899f)) (q (w 0x61e236818708dd 0x1afc38e8b1d0795 0xf2c362453199de 0x17bc34c84bb01c6) (w 0xfac2e3848516d2 0x229c3f388730e36 0x166e05a871c8aa3 0x18ca2d4c0d71739))) (q (q (w 0x15ac2bd45c180b2 0x121467786f10b6a 0x13e2274c4e90902 0x198c5f786570a3a) (w 0x1774367865f0976 0x14760a885e90cfe 0x147411c8be3050d 0x1f9c27485bf0326)) (q (w 0x1bfc677870f114e 0x11c426a865509e2 0x11e44418481090a 0x15e42df44e983c6) (w 0x15e42d3843a8af3 0x2a5467c84e916d2 0x9f445387e70902 0x13a6677870f0cd2))))))) (q (q (q (q (q (q (w 0x15e6008801306dd 0x180e013802907e9 0x2d1a305c2410515 0x40c0e1418f831e) (w 0x18764bd80008387 0x11aa31ccd650001 0xbac5a9453b8a76 0x194e17583028c8b)) (q (w 0x228bc5170001 0x100400046618e42 0x1a9c10e84528803 0x2f1a10ec8f30bd6) (w 0x146a229cb5f0d66 0x13741a980170c46 0x171c54887330d56 0x13766c98000802f))) (q (q (w 0x222233fca250001 0x30bc08f46899216 0x1ad42f783a31792 0xbfc166468f8b8e) (w 0x1540728b6c859b 0xaa40ba86290bb6 0x19541208cb30516 0x230c65b40e589aa)) (q (w 0xaa605a860a82eb 0x176e18a80050ac5 0x182e3dd8d910b25 0x1a4c05680b30b79) (w 0x18a600b84990746 0x1b1c0e4810301a9 0x1a7e1f987328d3b 0x8260a0813f0411)))) (q (q (q (w 0x36243148af71a89 0x171c35a881b101e 0x102c27886ff055a 0x1c5424c86888d53) (w 0x160c15686a9016a 0x171c27885ef0dfe 0x2cea354c1a50816 0x1c5467646b393c2)) (q (w 0x1af60cf8a008d73 0xa42365c4790ccd 0x199c41346db854e 0x386a37ac821103a) (w 0x48445d46fd9282 0x48643b8895116e 0x1eec43b8aeb0e9d 0x1c2e2e38e1b0bde))) (q (q (w 0x1eec43b8665079d 0x1ccc70d869908a2 0x2052228c5c70e16 0x21da169c0b505a6) (w 0x14ea332c5fb04ee 0x1c43b453b88f2 0x2caa003c7ef116e 0x16f4367470b99fa)) (q (w 0x35cc457471189fa 0x5fc12486bc8e2f 0x1dfc34a88188493 0x1a5640e87c1101e) (w 0x206a35ec2b50f09 0x11412446958d2a 0x17bc362811f013e 0x9e41e547218b8e))))) (q (q (q (q (w 0x2c7441a883f101e 0x144a1e5c5c7132a 0x22ec1f387278c96 0x17bc0cc88af104e) (w 0xf2c41947398b8e 0x1d1e06c85d68797 0x207441185e306f2 0x1d2e2e385ef0332)) (q (w 0x6923a8c0bd1015 0x1d5604f80b5069e 0x2cc2246c0450919 0x1e740568bc9055a) (w 0x15c09c81a50816 0x1bfc04f804500a6 0x13c438e8d450d6a 0x19ea3abc0e90b8e))) (q (q (w 0x2c4175818b036a 0x9bc5e78d2d0cae 0x20546cf871d1a8a 0x20b466e887710e6) (w 0x195408c886d0f9e 0x119c0d2475f89aa 0x1c742468d4488cf 0x1d463a88dba891b)) (q (w 0x35023b0cc3907b9 0x16cc042838505d6 0x51c54d40858bae 0x108e2118742870b) (w 0x1d9e03885ab1455 0x85c4ee8ac312f1 0x23f40328305013e 0x1d9c0a6406582fe)))) (q (q (q (w 0x1c823b3c349175e 0x17bc34c800101c6 0x1c6c2e38e4d16d2 0x1dae41f883307d6) (w 0x20c441a87c5105a 0x1dee07487208ef3 0x27721f1c0e907c6 0x2b5c5154783813e)) (q (w 0x1e44031814c8f23 0x18e0bf8a33015e 0x1e560d8838301b1 0x177c5a983550d0e) (w 0xacc17586410c52 0x14c02b82b5055e 0x18b438e84d50746 0x4110815313a2))) (q (q (w 0x21b43e788770ef6 0x3a413e851907c6 0x1dee15786448d0f 0x1e9664d87210001) (w 0x1a1e074868710d6 0x69405e817f1015 0x393470d89930002 0x225444483eb0e36)) (q (w 0x1a1e3bc868710d2 0x33e425182390885 0x20cc2408bcf0796 0x20b441f880f14c2) (w 0x1de641a87c515b6 0x8ac3e9c64b0bbd 0x1c7417582e90046 0x111c2f2867d1a8a)))))) (q (q (q (q (q (w 0x22bc3f788270482 0x12141f3444781d2 0x2fd41ba43e78a62 0x15ac5a5850b0b6a) (w 0x100c24188c9055a 0x89c2368469065e 0x1bfc02c809f034a 0x12044ba86990de2)) (q (w 0x2da470d8471090a 0x33bc2788d450e3a 0x111c1f5871b0b8e 0x109c023835a86eb) (w 0x4d439e822d0612 0x14ac3b18ccf090a 0x904126826f0b26 0x1f3c43b88151b3e))) (q (q (w 0x1de4074837510da 0x8ac33d424d8d0e 0x2c46a28bcf00aa 0x904137852b05d6) (w 0x279c3ed88971142 0x3a4126886b1036 0x2582126c6870ef2 0x23f41168993084a)) (q (w 0x13545e7871b054e 0x21a444a88891032 0x1162126c687049a 0x32137c22d07ee) (w 0x743ae8cc91b72 0x11ac24c8045034a 0x1f1441a83c30a32 0x23f42e385ef0c0a)))) (q (q (q (w 0x1ac124400d89aa 0x27c08d81530002 0x1f1441a80e7001a 0x20fc677826f0e6e) (w 0x4e431481a4801b 0x404f804500a6 0x1c84362811f0613 0x14642e385ef001a)) (q (w 0x363e288350786 0xd6e238842b1be1 0x28aa006c00d1065 0x3441843758ab6) (w 0x1c84184400d849a 0xf0c28c8d450e3a 0x22bc3f788a101d2 0x6c40a18b528613))) (q (q (w 0xabc17585831706 0x338c09c82210eae 0x11404f80010c1e 0x1c8447e86410dfe) (w 0x13542788d450e3a 0x3a413e83c30a32 0x11e421581a48287 0x12662c9842588e2)) (q (w 0x3412681430611 0x1ac3c885048287 0x10a4094430982ea 0xf6c6d188910253) (w 0xf841f981b107ba 0x1141598b531636 0x54c4e882211c9a 0xbac17483090002))))) (q (q (q (q (w 0x190413784870e82 0x146426a8cef11fa 0x1f5c006827d049a 0x222444a884b1116) (w 0x164c419400d8286 0x12340a1c83f14c2 0x1464354842b08e2 0xc26006824d0786)) (q (w 0x164a246c35b0285 0x20640a582a708ce 0x93418488951112 0x11400e400d801a) (w 0xf9c38e424d9a8a 0xfac0ec85808613 0xf9e124800083b3 0x14ae0a884b90bb9))) (q (q (w 0x2ba298cd330bcd 0xf8c41f455b89fe 0x1f143b5460590ee 0x190a1f1c3e3106a) (w 0x54464e86790f2a 0x14c15782b305d6 0x19044e8862d0442 0x1c8426a83a30002)) (q (w 0x20b466e886b1a8a 0x18141f1886d0f9e 0xf8e13e85190232 0x2f43a0849d0fb1) (w 0x264c6a781a50002 0x21a438d8e1b1c9a 0xf8c4448b7d112a 0x120412f844287c7)))) (q (q (q (w 0xf2c5e78cf90946 0x20fc3e288350e36 0x12765308833101e 0x1fbc41387550e71) (w 0x1d2c67485508c0b 0xd3c2348dd90806 0x181413c8e1b034a 0xe8c2fd84710862)) (q (w 0x16407483eb0e36 0x1afc38e809f1a8a 0x15462e386b519de 0x192c17582e90951) (w 0x279c40d8cf91a22 0x1b7c2a887db112e 0x351438e84f100aa 0x127600683e3093a))) (q (q (w 0x1ad4439837f073d 0x3c3aa80ab082a 0x1c741d185c71c8a 0x20b43e7886d1a8a) (w 0x52c2c984850902 0x21ac40a83911b3e 0x46424e8cdd10ee 0x1c4a20ac00d07c6)) (q (w 0xbb42368ce7065e 0x121424081a5013e 0xa4467c869908e2 0x171c38d814b16d2) (w 0x2df424ec2a71062 0x21a444a88891032 0x10aa1f1c3e3082a 0x92453e44158a5a)))))))) (q (q (q (q (q (q (q (w 0x9261678045013e 0x12e428d8b9f0e8d 0x15c02983f107e6 0x40a98e4d1522) (w 0x20fc419835b0ab6 0xf0c41588350f8a 0x28cc2ad42cf8a92 0x1b9c51344a982fe)) (q (w 0x2a745a985d70746 0x88445787ef1142 0x18b417589d104c6 0x33bc37884d50c82) (w 0x10140a082d08a37 0xfcc38b876112fa 0xe8c16a847907c2 0x1c3c35f84d50be2))) (q (q (w 0x225c13f42d199de 0xacc168c2d10fb6 0xd3c0d280ad0a36 0x11402b8053013e) (w 0x351438e826305d6 0x12a400089d10c5a 0x9f428c82cf01d2 0x13ec0ef8552859f)) (q (w 0x121c31085e90ae6 0x1b7c2f185e70926 0xfcc25c88fd0e1e 0x13c415782b307e2) (w 0x1ccc54884d519de 0x20cc1ad883b0b26 0x20ac41a87c5107e 0xba400144058a32)))) (q (q (q (w 0x884493818f05d6 0x29f4243860f0dee 0x23f432085f10002 0x219445d84d50e42) (w 0x3a413e8519115e 0x69405682d08007 0xbac022809f0272 0x14c38e82af0566)) (q (w 0x18b411086ad00ae 0xc390800113a2 0x34167840501d2 0x15f2001c3e304fa) (w 0x368a0c7c50b0a1a 0xfcc1ee83db0252 0xbac02283e107e2 0x1ab472682af0566))) (q (q (w 0x44e8862d0442 0x329a094c8950952 0x29d414f80ed049e 0x19603580650426) (w 0x884076c1b116a5 0x194109c00113a2 0x150c3a082eb05d2 0x23f4320826f090e)) (q (w 0x4a444884d519de 0xf8c13e800d0a32 0x20c4425888b0fae 0xc4448003112a) (w 0x4e400e80c08007 0x12341f1406580d6 0x1d5438e41298006 0x4a40068003104e))))) (q (q (q (q (w 0x9bc09a8d5c859f 0x1fcc1538cef0d2a 0xb46167800313ce 0x101640d89e10b25) (w 0x8d440388f308bd 0x23fc69c81670c26 0x13fc20287550ee2 0x105416881a501d2)) (q (w 0x3427f8129059e 0x8ea006c00307c6 0x1c74022809f016a 0x1fca11dc8271a8a) (w 0x194514424d849a 0x9344e885930002 0x19608c842b08e2 0x2b42f385010ce9))) (q (q (w 0x1c741d184b907e6 0x1f0441189291c36 0x279c15782b3103a 0x1012126c0e9054e) (w 0x1940d2824d0b36 0x3400183e30476 0x52c0d2400d8252 0x1d04035813880cb)) (q (w 0x3914000809f1afa 0x206415387bf0522 0xc0068831112a 0x15bc275400387c6) (w 0x5f4578838b034e 0x137a006c8ad02ce 0x1e940278d1d1786 0x1a6441688330e6e)))) (q (q (q (w 0x294c595404f8b8e 0xa52094c62b1a1e 0x204bca3f012e 0x13c726806380c6) (w 0x20b441983eb107e 0x4a40468412809f 0x147412f858f050e 0x8ac2b58b4b0b6a)) (q (w 0x1bc432a86ff044e 0x2f3c67c84850902 0x13542788b691c36 0x20d43df814319de) (w 0x20cc1f5883f0f8a 0x14640278a61101e 0x20b42a48003092e 0x41ba8174809f))) (q (q (w 0x762094c04500b6 0xbac67781d98de2 0x75a11dc7ef0a32 0xebc2b585c501b6) (w 0x17ec5aa835d0862 0x24f452489950b02 0x2d5c334866d0cde 0x152424b823b090e)) (q (w 0xfac4578119016e 0x1d3c6fd86c683af 0x85c110822d0002 0x151425941d783ae) (w 0x35c10b817502fe 0x1e944ba8001096e 0xfac38d8e4d16d2 0x75e027800303ae)))))) (q (q (q (q (q (w 0xb3468682e919f1 0x89c11585f10dfe 0x19f426a84f10442 0x22bc3f788270482) (w 0x19643e0861a8477 0x1641a084cb0d02 0x17141be871300aa 0x16d467c878505d2)) (q (w 0x15ac5a5850b0b76 0x1bc434c82270456 0x12044ba84b70cd2 0x33bc2e38e1b090a) (w 0xfac38d8e4d16d2 0x125c28c81d70476 0x75e02780030a92 0x21dc23c87510349))) (q (q (w 0x22fc0af82288477 0x164c14f87251a16 0x8a643b817f0476 0x1b1404685a517e9) (w 0x17a429f85d70bce 0x14c17586ff0bbe 0xacc1f883f300ae 0x54c31684f1055e)) (q (w 0x25a11dc9d11c9a 0x1e1c1b184cd1b16 0x32cc1f48167013e 0x9044df893d0cae) (w 0x100c6c584b0812f 0x2cac32686ff0b22 0x1334310862709f2 0x8ac1748ccf0bbe)))) (q (q (q (w 0x19a41828b0b044e 0x9040a581a5012e 0x411488151b3e 0x21b43e788770476) (w 0x146408c80b703ae 0x25e02780030a92 0x20ebc3eb1c99 0x13d40a9825f82ea)) (q (w 0x100c25985910252 0xb0c3c68323099a 0x121c3d282ed01ae 0x19a444b87db109e) (w 0x8ac385412999de 0x19f414ac2eb05d2 0x279c12087bf1616 0x195437f81291036))) (q (q (w 0x33bc26a84f10cd2 0x1f6c44b88a110d6 0xc28c804f012e 0xdcc34d8456809f) (w 0x25e11089570c02 0x1f1441a81191b66 0x37c4399412987d6 0x4a4000855b058e)) (q (w 0xc415883307d6 0x25a094c04f09fe 0x16c45787ef07d6 0xb1e3b98326812f) (w 0xfe416386fb0349 0x13fc08c80b7166e 0x12a400080970006 0x19ea04bc04f09fe))))) (q (q (q (q (w 0x89c115805500b2 0x762163c67d08d6 0x209a0ecc6690ca6 0x14ec45787ef058e) (w 0x25c13a81a505a6 0x4a402784ff0006 0xb3e4f38cf8812f 0x4168c05b02a5)) (q (w 0xb4e44b87db0952 0xb4c40d8755058d 0x4a404b87db112e 0x35c1394097809e) (w 0xad45898cce8253 0x39340ea8d1119ea 0x4110886b10ee 0x13c04b882d0952))) (q (q (w 0x205413a806485a7 0x25c43b886b05a6 0x13e001804f09fe 0xc032c02b0d8d) (w 0x5340ba4097809e 0x11446a42d38056 0x20d43e281531c9a 0x1ab41f08c428683)) (q (w 0xe4c1a082211c9a 0x13c1698001012e 0x13c01589a50006 0xc6406940978006) (w 0x2d410e42d3833a 0x6943608276843b 0xd941c984b705a6 0x2f14266878c8683)))) (q (q (q (w 0x90401882d3034a 0xd04419881b13ce 0x13c1c9809700ca 0xdac45a40978006) (w 0xf0c1c9802b012e 0x1ab2027c003009e 0x2d436d40978442 0x38402c80e485a7)) (q (w 0xd141fd83d681c3 0x20b4521883281cb 0x36c2fd878c8683 0x333c088435d8f4a) (w 0x1f3c4358787089e 0x33bc35f835d10da 0x44625b83410232 0x9dc4f08dd70f31))) (q (q (w 0x1afc2f7834b1522 0x69467785c70cd2 0x1e1c070877e86bb 0x11ac34582ad0f32) (w 0x27c2018cd90d8a 0x171c2f7846d08ca 0x23a070c4ed0e02 0xbec23880e1068e)) (q (w 0xd7433486bf0696 0x26ec088834119de 0x12dc00185190232 0xc3a088c003099a) (w 0x3e607c84b1071e 0xab6515803b14e9 0x209c3cc824107d1 0x924250430f907e))))))) (q (q (q (q (q (q (w 0x19a4471893d164e 0x20fc06d82ed090e 0x76448382048493 0x228453e805b0442) (w 0x43f78877107e 0x20b40eb883286bb 0x25e02d809683af 0x25c43687cf0475)) (q (w 0x8ee6728152812f 0x25c1b1c7db112e 0x5d4000835d03ae 0x13c28285190232) (w 0xd1c07c86c686eb 0x27c05a81a508da 0x381c18782c708e2 0x219443b883f104e))) (q (q (w 0x13542f888af0fde 0x197c1778b8881f3 0xdf409a878086fb 0x9bc5e78b0b0e6e) (w 0x203c1a082791ac6 0x20d43e2882d1066 0xdf667786bf0cd2 0x41425980371c85)) (q (w 0x23241e78373008a 0x146408c80e1065e 0x11c41f585c70d32 0x305438940378e36) (w 0x14345a540e1875e 0x42c2e241058a16 0x17ec2188497006e 0x1bc4082871b0d7e)))) (q (q (q (w 0x11640d280e119de 0x17ec38d83eb08f2 0x1afc282800304f2 0x171c34c8cef0de2) (w 0x90414a4037809e 0x20541c8858b060a 0xdc43687cf1b3e 0x13b42f58cef0cd2)) (q (w 0xa5458540378a32 0x1efc5e7824101c3 0x1f6c44b881b13ce 0x17ac07c837d006e) (w 0xdd467784ed0cd2 0xde08880030a32 0x190c31b862b02ed 0xac1c240f980ae))) (q (q (w 0x1ab407c8cf48223 0x35c6d384ae81f3 0x2ebc39083d5065e 0x5de2e386ab0056) (w 0xabc07c8d970ad9 0x191214ac1b10566 0x22bc3f7883f14fa 0x1f1a1bac2630002)) (q (w 0xdc001837d8056 0xcbc2038114870b 0xfcc38b83dd0b8a 0x9dc23c8b1b07c2) (w 0x33bc38786bf1c36 0x3b21c7c5c70d56 0xe3c44e87db112e 0x1ab417582ed008a))))) (q (q (q (q (w 0x18b41318375070a 0x5d400089d10442 0xc24b851904fa 0x67426a8641034a) (w 0x3b60278505006e 0x100c23b833f0889 0x18cc1918b9d0d0a 0x1c54272801101ae)) (q (w 0x209c18780b50552 0x1aac2f787ef1142 0x17c427685eb0b8e 0x18941c7401189aa) (w 0x125c1e984290d4a 0x33bc38784790e2e 0x5d670d83e11196 0x11403581530001))) (q (q (w 0x9bc157873502ea 0x1c5c10e87c1080a 0x33bc38784ed08f2 0x279c1208b5c82eb) (w 0x123400881751036 0x69427685eb01da 0x14140018519033a 0x4601b83c3009e)) (q (w 0xde20f880d0d8d 0x12cc243837317f9 0x1afc06b88fd0dba 0x3b65aa830b0d92) (w 0x2da436f86310b89 0x3b423b847309e2 0x133427a8037034a 0x9241f58799015e)))) (q (q (q (w 0x125c28c887706ba 0x219445780110006 0x13c45d88a1107e 0xac0a68110806f) (w 0xc032803681db 0xbb40b98784806f 0x446677866901b6 0x27c05a88930349)) (q (w 0x21dc70382c708e2 0x1fbc45780110006 0xde01b8827107e 0x1b1425b80d70105) (w 0x11c4597809f1522 0xda0b9c42b083e 0x29d201bc00300ca 0x40bf8a2b110e))) (q (q (w 0x107c0c680451b66 0xfac38c882d0232 0x44027882d1066 0xd8419341758006) (w 0x2034264808f098a 0x1e0a0c6c41f029a 0x35c2588b9d0b32 0x8765488721096e)) (q (w 0x2bc0c681a508f2 0x63608c80b702fe 0x37e2124c05b074d 0x924439844f199e) (w 0x5341dd42498232 0x107c266880d12f2 0x2dc20f82490553 0x1dec4e842498232)))))) (q (q (q (q (q (w 0x19040d882210c5a 0x135443687cf10e6 0x412481a50df6 0x13c0018519031a) (w 0x5d401b801104fa 0x133460183f4831b 0x36c243878d058a 0x33bc390866901ae)) (q (w 0x213c44e80af09ea 0x1f6c08c823a8493 0x924000423b912e 0xc0ba818d0476) (w 0xaa420e4175809e 0x1c64495814308e2 0xc08c882d07d6 0x6360ba8011009e))) (q (q (w 0xa4404f83ad1125 0x1aca162c4db054e 0x63416281a505a6 0x5d401b80110006) (w 0xb160a586b2831b 0x9d42d984f50675 0x69436f82e902a2 0x89c11580b10156)) (q (w 0xb1c16984f119f2 0x21ac40d89e70cfa 0x227441987db112e 0x440278003031a) (w 0x1b120bac175006e 0x8740bb418d8b52 0x3e20bbca91096e 0x164c11082b3055e)))) (q (q (q (w 0x3e626a86410fce 0x135432082950b25 0xa5609f8af0843b 0x407c81b1043a) (w 0x2cc38b837d02ee 0x6343878641015a 0x69423c8cef09aa 0xc027851901da)) (q (w 0x5d408c80b704fa 0x3e601b80030022 0xbac17482490425 0x13543348641090e) (w 0x20cc3ed889719de 0x13c28c80f9113a 0xc08c80b704fa 0x2cbc04f859e81f3))) (q (q (w 0x136c20f8471054e 0xb4c0d241778856 0x5de419881b02ee 0x84e015814d04e9) (w 0x3e410ec02b13a9 0x632124c00302ea 0x92405a818d88f2 0x3e40ba8213034a)) (q (w 0x5dc0018011006e 0x4401b80f902ea 0x170436240038006 0x2ac2de401188d6) (w 0x21da01bc0110162 0x3e645787ef05a2 0xa3c104853f16c1 0x36a44194175823e))))) (q (q (q (q (w 0x22220bbc831105a 0x282c50242139bc6 0xa3e17686e48493 0x5043c5878f0611) (w 0x2ae46968111199e 0x1b540bb834b061e 0x1ad4677866904fa 0x5de26a85f10b8e)) (q (w 0x14f425181dd1a75 0xf2c5e78b0b0e1a 0x20ec53088391c32 0x20d43e2882d107e) (w 0x33bc334827d1062 0x13c436f84ed0da6 0x5de0bb810b0006 0xc32169c75f10d1))) (q (q (w 0x5442f485dd0cbe 0x83c00042ef85de 0x36c2fc84b28617 0x9141aa430d81ae) (w 0x36c206878c861f 0x169c221432781ae 0x2f3c5858dad0902 0xcfe4078a610286)) (q (w 0x33bc334870f007a 0x1f1441f88331062 0x209a1aec003106a 0xfac0f34361807a) (w 0x2cec2fd82790902 0xf44108815103a 0x33bc37886bf06c2 0x111c43b43758006)))) (q (q (q (w 0x4142ef437d912a 0xe1608c8cdd0a7e 0xe1408f8ac71a59 0x59c09f80150316) (w 0x85c14882e905d6 0x2f3c1538b0b1302 0x904112800106fa 0x1bc4334837504fa)) (q (w 0x17ac2e385ef19de 0xdb21bac00309da 0x2b42058dc3066e 0xdb410581a486db) (w 0x351438e8059013e 0x225c450889b10d6 0x1a641ba88890fb6 0xc2e386b50d56))) (q (q (w 0xdd6056868e86db 0x18d4164860f0371 0x8c17585b30bae 0x209c69689730156) (w 0x3a46a2800f007a 0x22bc3f7889511ee 0x33bc33484d50232 0x359a0dcc5c70bde)) (q (w 0x12e42c485870956 0x8c46c84550bca 0x1ad4677870f004a 0xe1627686d30b8e) (w 0x3642fb86490705 0x34821c1c39f00be 0x274453882e905d6 0xdd41c283830c5a))))))))) (q (q (q (q (q (q (q (q (w 0x1c741d1826f001e 0x20646c485351a8a 0x1bc4410881d0f82 0x177a1bac00319de) (w 0xe0e074853f1116 0x34b402281ff0615 0x540c58383023e 0xba41758167027e)) (q (w 0x2c2c4c082170522 0xdd41208bcf054e 0x33bc33481b9007a 0x13b42f585c70bde) (w 0x87a00ac3c30006 0xcbc51a8167125a 0x11427686d3030e 0x2b41d28c2e8373))) (q (q (w 0x87e007879d1c5a 0x169c113822b04d9 0x20145e78d2d0f7e 0x87c0d281b91036) (w 0x226c6a2871d013e 0x1a243ed88971142 0xdb41e180151112 0x33bc2e3870f0d6a)) (q (w 0x561ae85490006 0x192c29f8055023d 0x2c467c82e90bbe 0xb1c16682270456) (w 0x3e401e88270cfa 0x20fc3f788af10ee 0x13542f885c70bde 0x69c6968360843f)))) (q (q (q (w 0x87c1c98563061a 0x1524281883f1142 0x120424281e6843f 0xd0438d826d8de2) (w 0x20b41f5883519de 0x20e400a821f0a92 0xf84374430b8006 0x1bc4137857b0e6e)) (q (w 0xd86116842686bb 0x15742b28cef06b9 0x14d418583ff0726 0x5410f85031072) (w 0xba460d430b8006 0x2604113822b0162 0x9045e782c71616 0x21c445187e31042))) (q (q (w 0x13b42f58cef0cd2 0x9e424081e6858f 0x4141f5871b0bf6 0x10ec35281e686bb) (w 0x164c1748481090a 0x20546cf8bcf1616 0x14d4467835d10da 0x152404b803d058e)) (q (w 0x1afc3348015043e 0x13b43698cef0de2 0xf6204bc0030616 0x1d24696806b01ae) (w 0x13346f243759042 0xf840e3836500d6 0xf41ba85350af6 0x15940d3828f04de))))) (q (q (q (q (w 0xffc1c9855d0ac6 0xc2c67786f1012e 0x87c08c80b70a06 0x49204bc003002a) (w 0x100c1b98b670236 0x1e3426683230966 0x49619b80d701b6 0x428187031349)) (q (w 0xc04b80150476 0x1e342668364838f 0xe4c2b181a7051e 0x140c04b8833038e) (w 0xf200ac0150006 0xdf441f40978006 0x540bb880e838f 0x254325801082ef))) (q (q (w 0x18c419c85e30bce 0x89c115833b0a42 0x120429a84f7027e 0x17ec1638a8912ea) (w 0xdb408283eb0e36 0xb4c0e3827902ee 0x1bc435f8097044a 0x1b7c27686d319de)) (q (w 0x46001801509e2 0x1f1441f833f1061 0x33bc3878669106a 0xe7c69b867a82ef) (w 0x2b8c69681ad036a 0x3a46a280b10156 0x225445d88f7104e 0x19a408c88af0fde)))) (q (q (q (w 0x6b62e385ef19de 0x7c1b980d9073d 0xf0c0fd897107be 0xad418741c7808a) (w 0x274437b8053049a 0x15e419781c70002 0x2794599871d16f6 0x208c41087c11032)) (q (w 0x17c427686d30232 0x5dc0d6826f09aa 0x33bc00883c3012e 0xe7a10fc003002a) (w 0xe0c696811f036a 0x4fc05880ab09d2 0x89c115859305d2 0x1efc5858981050e))) (q (q (w 0x87c1208bcf054e 0x25c0bb81ad04de 0x33bc33480110786 0x13b42f585c70bde) (w 0x178a008c003002a 0x18c406c85d70812 0x331419d8ce90666 0x171c35a886b0426)) (q (w 0x225c3ed889d1112 0xba41228616835b 0x18b437b80530ad2 0x59c0d6837b14e2) (w 0x2a241978019008a 0x228444d8b7b1a8a 0x1a2444e8833112e 0x1bc40088a411112)))))) (q (q (q (q (q (w 0x17c427686d319de 0x5427886df09aa 0xbbc2e240118006 0x2c2c29e8481044e) (w 0x2b6c13c8631179e 0x38644168341101e 0x1f1441f883b1072 0x33bc35f8669106a)) (q (w 0x1aea0d6c4ed0da6 0xcec31884c3006e 0x13dc2fd84310222 0x22ec43b8e07104e) (w 0x33bc35f87ef116e 0x8ac00c8094806f 0x2dec19d8631044e 0x9e41f585fb187e))) (q (q (w 0x205440e89e51512 0x1b7c67786bf1046 0x13b43698535119e 0x13a427b82f6812b) (w 0x164c0d2809f08e2 0xa9c0a58287036b 0xb1c29a80950482 0x25c11281ad006e)) (q (w 0x13b438086d30bd6 0xc00a84f10dbe 0xcf201bc011092e 0x89c13580959502) (w 0x52c6d684850032 0x2a2429e8bcf1616 0x203c530814306b2 0x20fc41d88391c32)))) (q (q (q (w 0x1c3c33488350f8a 0x6b627686d319de 0x2f3c15387bf01c1 0x228c3f188210482) (w 0x13b42f58cef0cd2 0x12143188ab281c3 0x1ccc70d8b690852 0x84e1e183e106d2)) (q (w 0xfd41748053032d 0x54c538816982d2 0x31440008cc70c5a 0x2dec19780190426) (w 0x207439a89e51512 0x13c436f86f11046 0x233c677826f0786 0x13b436980e10a6a))) (q (q (w 0x6d414841978006 0x65c12082a70296 0x6b403280e10a6a 0x1b4c01b83c3012e) (w 0xc00a84ed0e02 0x46400880b7092e 0x155c10b820e806f 0xf1c1e480010b02)) (q (w 0x33bc378886b0476 0x5a43164197808a 0x33bc3788a710362 0x65c1e1802b0882) (w 0x23ac08f8167008a 0x226c1938b7b1512 0x227441987db1142 0x4424b80371482))))) (q (q (q (q (w 0x17bc36987010dbe 0x542e384ed09e2 0x185c2b640118006 0x16040f586ea802b) (w 0xabc15982ff14ba 0x159c2bd40378a6a 0xfac07185fa82d3 0x36b41358442835b)) (q (w 0x203c5308bcf1616 0x20d43338481007a 0x20c441c883f0f8a 0x44677870f0cd2) (w 0x26020dac8330006 0xb0c058838302d6 0x2c2c14881e305d2 0x3a43eb8bcf054e))) (q (q (w 0x13b42f58cef0cd2 0x5ac01e8d8882d7 0x3a60748895111e 0x5ae316803713a1) (w 0x3a4344420f8002 0x20b2074c003036a 0xcac25b81f10bf6 0x11c46f880830fd6)) (q (w 0x20fc41a8ac90cce 0x20e467786bf1066 0x21da0dac0110006 0x1a641b98b9500ca) (w 0x20c0d288a10b8e 0x22dc1868799099a 0x1e32032c0db01ae 0x2d414841f18646)))) (q (q (q (w 0x1e1a109c9e71036 0x2a442fd84710df2 0x20c1918161096e 0x33bc35f8ac9083e) (w 0x410886f482c3 0x129414f82af02ea 0x4541a985c5086e 0x2d405984b10806)) (q (w 0x12dc1d4809f0236 0x386c13b8717173a 0x125c0b081a508f2 0x1c3c35f866901b6) (w 0x171c35585ef19de 0x6d403284d50c82 0xc00880e901ae 0x45601589a480cb))) (q (q (w 0xc44d812510d6 0x7c4008841f034a 0x6d403280d701b6 0xb52032c0e901ae) (w 0xf441940db8c1a 0x89c135879e81d3 0x33e44c58dad0456 0x3a44078a61179e)) (q (w 0x20d40088cef0e1e 0xc41c883f0f8a 0x4961fb867081d3 0x5861b48a1d005d) (w 0x19ea0bac03d1141 0x19f402a822b044e 0x11c32582c8836b 0x7c636284d51c8a))))))) (q (q (q (q (q (q (w 0x35443cc87750c2a 0x5d44138d450222 0xc45787ef112a 0x5210fc0e900ca) (w 0x14c17482eb0116 0x47c0d88df91706 0x21c4439886d0f9e 0x171c3628c9b0bde)) (q (w 0x208c6758814802b 0x11c04242459032 0x390c1e28c3e808f 0x23ac20181cd08aa) (w 0x984188888910d6 0x2165068045007a 0x21c443687cf006d 0x19a464d8ce30c1e))) (q (q (w 0x20e6ccef0de2 0x171c35a81cd010a 0x2dac043811f013e 0x67a042c1190a92) (w 0xd52108c2110406 0x66406c84030eda 0x22243ed837919d2 0x9f4108889d10d6)) (q (w 0x171c35a85ef0892 0x1dcc1af800f013e 0x17bc08f80450dde 0x5400086c50b8e) (w 0xc04280030022 0x21603280e9043e 0x80c108824f0539 0x1543888b7a8407)))) (q (q (q (w 0x226c43587db066e 0x15240e680010406 0x2cc04f84ed0da6 0x47c02286c5015a) (w 0x9ea059c5c70bde 0x21ac4448ce90896 0x80c377889d1136 0x11405980150002)) (q (w 0x1aac35a809f023e 0x171c362870f0bde 0xc04281a519de 0x194074821f0022) (w 0x2084184888e802b 0x1afc1ae81050fc6 0x14c2042ccef0de2 0x33e46888481090a))) (q (q (w 0x21b43e786670746 0x21443888691b3e 0x233c44b81b4810b 0x13b4369889b0a6a) (w 0x171c2f7811f001e 0x6d640d886b0d8a 0x1ad467483eb0939 0xdfc33d41cd8b8e)) (q (w 0x21a443687cf0456 0x2f3c58581e3039a 0x19a44428403048a 0x47c00786b519de) (w 0x1bbc36285c70bde 0x540da80850a92 0x3a410f80110006 0x6e444d401580ca))))) (q (q (q (q (w 0x6d61598ad0810b 0xca2042c09f0109 0xae410781c11a96 0x225c3b480470e86) (w 0x1bc4334889b0fb6 0x27c2a4804519de 0x69405680a7001e 0x171c2f7811f010a)) (q (w 0x7c12a40a78d8a 0x71c1cf85d91446 0x6e602283c303f6 0x2e0c17482eb1745) (w 0x6e4000862d13a2 0x22243ed8897008e 0x33bc334827d113a 0x171c2f7811f001e))) (q (q (w 0x29c36281a5015a 0x17bc08f8097010a 0x4400185c70d8a 0x5403280e9043e) (w 0x1dbc50a8160808f 0x20843a480a511f6 0x105a042c09f141a 0x2145bd84f51672)) (q (w 0x61c197834304de 0x11427686d319de 0x28342e385ef023e 0x1e4a042c6c5013e) (w 0x1d2408880a5087a 0xdfc3ec40979042 0x17dc27e805f003e 0x177418e84030d9a)))) (q (q (q (w 0x11c4240848508d2 0x25c5bd85090cce 0x61c017832f0742 0x1ad41e181fb0a9e) (w 0x11427686d30b8e 0x9bc04f8a0d001e 0x6d42f2405f99de 0x274440e82e905d6)) (q (w 0x43df862d198e 0x214377877300be 0x54074821f0022 0x171c2f7811f0d8a) (w 0x17e0328003008e 0x1c54042c4790de9 0x87c008805f034a 0x11c2e385ef00ca))) (q (q (w 0x8c2f2405f8006 0x2ac0f88283073e 0x28d45bd85091036 0xf0c0fd8187065e) (w 0x233c0078045013e 0x171c2f7811f0a6a 0x25e27686d30d8a 0x4053c7bf1035)) (q (w 0x69204bc89b012e 0x11c02f80970426 0x3a40328003002a 0x107c1304015843e) (w 0xac4bc83ba808f 0x1b1404f804680bf 0x11c0a6805e808f 0x794572815d0072)))))) (q (q (q (q (q (w 0x11e362809f083e 0x21dc0008337047d 0x2dc05988b701f2 0x47c27686d30232) (w 0x2e5204bc5c70bde 0x2284703869306ee 0x21dc45d80550b7a 0x2ce45787ef116e)) (q (w 0x11d41f281690bcd 0x7c13d85bd08fa 0x226c47587db113a 0x1bbc4d2889710d6) (w 0x16844068978803f 0x2cc01e801e81d3 0x33bc38786f1012e 0x47c00786ab0d32))) (q (q (w 0x69405685c70bde 0x1b1408c80b7008e 0x11e01e89a4803f 0xc00f80978056) (w 0x7e00a80650022 0x2d40d2872b1125 0x20fc41c880f14c2 0x2b604f80110006)) (q (w 0x1bcc24d838d0ddd 0x133404c841f04ea 0x2943cc81a50eea 0x27c4138111016a) (w 0x156414c849a8133 0x57417380d1071a 0x2b9458586ef011e 0x107c26d82751126)))) (q (q (q (w 0x1b2c40d40a5816e 0x69438a8dd1103a 0x4640568099014a 0x33bc3348011002a) (w 0x1b142e385ef013e 0x460328003003e 0x562fd84b71391 0x7e13b84b706c9)) (q (w 0xba032cc930349 0x2da204cc04d15b2 0x296677871b04da 0x2b618d83a903cd) (w 0xcbc5bd806b14b5 0x1802035c3d707b6 0xc12059c6410412 0xfac41640b78456))) (q (q (w 0x2de15180b681a3 0x3a207cc3391ae9 0x17ec00a84b70dde 0xe5467a40e9883e) (w 0x1cca088ccef0de2 0x57622e846b153e 0x58600589790b41 0xc6418f8313018d)) (q (w 0x11ac0098a34818f 0x13b436980b102e2 0xfc40568b688027 0x5a6242869e815b) (w 0x1ac1b483fb0185 0xe4c00f86bf11c2 0xbcc1aa406b8056 0x2ac20c833c8187))))) (q (q (q (q (w 0x16b20c3c0b50162 0xa2c02b82430472 0x6d627685eb08d6 0xa2c144825d0495) (w 0x86010816d00ae 0x9c0ee85b31c45 0x2c408d828d077e 0x1bc405640278156)) (q (w 0xa422b40ad99de 0x262014c055023e 0xbc1a1804d095a 0x46e59c87730133) (w 0x195404380210145 0xaac2e140a38c32 0x70600485da8373 0x2654548827708cd))) (q (q (w 0x2c44241c78b8e 0x13bc2698b68839b 0xcdc0828dd483bb 0x11dc23983eb0bf6) (w 0x79e6dc8ada83c7 0x12ec25c81691acd 0x21a443b84f70a6a 0x13b4369887110da)) (q (w 0x144c31185d483e3 0x171c34c87ad0ffe 0x78c0d242038f62 0x24945188015802a) (w 0x33bc37886990a92 0x171c4ca85fb07d6 0x1bcc1548a8283c7 0x386c25b81a50106)))) (q (q (q (w 0x3682041c7bb16d2 0xc8418f88cb0cb6 0x1d740dc883e8413 0x32cc04f82f68373) (w 0x135432a8a3d0482 0x83e27687010da6 0xc640048315145d 0x72e0e580008423)) (q (w 0x203ac1fb00e9 0x854000420d841a 0x7260e480008427 0x20bfc17f0001) (w 0x1c4000406780ce 0x5ee0bd800080e3 0x210ac2310001 0x2ad4000421f845e))) (q (q (w 0x8c65798000845f 0x2bea11fcab70001 0x2964000424b83f6 0x93e4a88000849b) (w 0x2ab212ac8250001 0x316c000425d83f6 0x9b6328800084c3 0x213cc5f30001)) (q (w 0x231c000427b8736 0xa364d980008507 0x2147cac30001 0x28ac00042919422) (w 0xaa64da80008533 0x2155ccb10001 0x33c400040af815e 0xb0e33980008573)))))))) (q (q (q (q (q (w 0x2163ccb70001 0xd3400042c99412 0xbbe0fd88e685a7 0x20c1c1fb0305) (w 0x2bf4000416582ca 0xbde5f2800085e7 0x2184c7c30001 0xcb4000430b92d2)) (q (w 0xc3e0fd87ca861b 0x218dc9dd0001 0x323c000431d9a9a 0xc8661b8000863f) (w 0x2191c7e10001 0x329c00041bd837a 0xca60fd86a2864f 0x2195cd310001))) (q (q (w 0x2e3c000432d9b8e 0xcfe5838000867b 0x20d0c1a10001 0x7ec462434193de) (w 0xd3670e80008687 0x21a9ce250001 0x7ec341435993fa 0x99e133800086bf)) (q (w 0x206ac0d50001 0x383400040438086 0xda6210800086cb 0x2049c0930001) (w 0xaec000409d813a 0xdb651b80008577 0x21bac71f0001 0x389c000437d91b6)))) (q (q (q (w 0x1b6036800086ff 0x21c1c7bd0001 0xc94000412b8256 0xe162a08000864b) (w 0x21c6c9c70001 0x2ea40004035806a 0x4f609e8000872b 0x20cfc19f0001)) (q (w 0x7ec288439b8d3a 0xab6156800083f7 0x21d2c7670001 0x12a400042298452) (w 0x1be0378c708003 0x5420e0c3190381 0x2b42ee822704d6 0xc1405b85bf1616))) (q (q (w 0x19a43878481090a 0x1ec43cd8cef1316 0x1ed413e8d910a6a 0x152400887af0f76) (w 0x7e00f81a4815b 0xe4c2ae85cb0061 0x5dc41943198a06 0x5b44a98ace82ef)) (q (w 0x195410b898102ce 0x9f426a8bcf01c2 0x2b413e81770482 0x59c08941778632) (w 0x135432a86571a22 0x44c0978a788227 0x15940c243ad92a6 0x69c2fa855f00ba))))) (q (q (q (w 0xa2c68a800f0046 0x183c0b683bf123e 0x9041e183ad0442 0x190467786f10cd2) (w 0xfc3cc84d50caa 0x1fbc4578895116e 0xc640bb883f1142 0x17628180ad0022)) (q (w 0x20e406880a51059 0x1cf20bbc8351066 0x8b42878743014a 0x44c03381d5191a) (w 0x9f41128bcf01c2 0x33bc38782a70a92 0x174056854902ee 0x8b4033874e814b))) (q (w 0x15aa0bbcd110226 0x30fc2bf82eb0a6e 0x10c40bb82cd19ea 0x9f41128e0716d2) (w 0xfac45b88af0a92 0x33bc37888a110ee 0x29441f84d50be2 0x2ec0ad00ba))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1058472918306930734),(1,15503671327),(2,1400970),(3,569514682178717117387769110550),(5,14161666199),(6,91282570391051276624216111),(8,1523743),(9,544992183451901959),(10,33618463044422001229435688922981103500710336208975),(11,284757040333823350210204196942),(13,995415378846400626),(14,1040449725315358862),(15,106394143082207990894239841),(16,51509897286393485911977136659542229007),(19,2150190451166623591223145204506647),(20,12323713124063024242699),(21,14698537099),(23,116561924391106),(24,1058466873409659082),(25,100066161713182),(26,8670987648568348958766),(27,911160442831256894226009890850),(30,15436537953),(31,3689785713937504026653),(32,282280555275775397087943393303),(33,102813934747694),(35,15436537994),(37,986406528176349339),(38,977399330331181209),(39,129208119935007),(46,1058472368752451639),(47,8338914727846504579186),(49,1058472918307184686),(50,117651435413530),(51,87420906364974),(53,319901816721005932639132090867745551032407),(54,8671005642624014049326),(55,8671005660219421483147),(56,113809051181102),(57,12987489712676319395894),(58,711647915559436335),(59,86871082729502),(61,3948013102775342137361),(63,118211795632242),(65,4746626123631463027500417341325342),(66,69519949787682241407279158),(67,157232243359766),(71,121510733349058),(72,842273747042017394),(73,932347938612379694),(74,16617094427677771867898303765843034118),(75,126458535731383),(76,7933054828629255012505),(78,571983915489767939386496106526),(80,15975704609030874193934),(81,1072090532207288853196399960086),(83,100063679086639),(86,1058472368752803895),(87,1040455771757142062),(89,15975330754186642186254),(91,21475287081),(97,1115169304274302409716920557152235135409668102),(99,1892547),(101,60149737269758787654810196241998233606),(102,175934075502640),(103,465522895143708307142464802077541291606022),(104,927843784329928762),(105,8523391175782854901954),(106,8486344540505536135214),(108,50032745373715),(109,106393073004367394854592566),(110,247617327702812479853590470685),(111,14698242186),(112,8486321995566747009083),(113,3724613747799689189566023328769629919654436891),(114,1040445326933696657),(116,871579308972177839571476422735),(117,157240564899854),(118,1040451924875927746),(119,129207784546474),(124,100949106322925775902466055),(125,120409073991837),(127,1360130521329647633),(130,202316918300751),(131,65893393987035604224016527),(132,517972787999858726),(135,108207347285611608764243998),(136,36271538161123061611757602),(137,5239393263330011832366),(138,14698537056),(141,71032730799068513089822834),(142,193520556769360),(143,157232243359758),(144,70730646931627689632342103),(145,193520556769297),(146,57181114662929),(147,102816619053134),(148,698090931551076394),(149,118210050646062),(156,1040449725315334286),(158,1058466319626756142),(161,102266795917370),(162,199018853261347),(163,13020487818),(164,13020520586),(165,66526963753015),(166,1859722),(167,13578425000093626638381),(168,14905419600110310195234),(169,450385803542257678),(170,98968060395688),(171,13020602506),(174,69823103471688896651452438),(176,8338860673102345486450),(177,126456119410718),(178,810742502202130478),(180,8120967241),(181,111225639994049913845833762),(183,1288079523287515147),(185,69823546725036846612226079),(186,15436537976),(187,48059229066205596486131758),(188,100066162507806),(189,127004935774254),(191,127005875298350),(192,71031550058814713116287135),(193,126455112851503),(194,202317388062737),(195,193140409412957761349448032266),(196,87421443047452),(198,8080218893171848110102),(199,24696889392),(200,842273745968218226),(203,60151745396674231138789718084775305231),(204,1288079526508879883),(206,1040455773166624883),(207,833264898251276334),(208,1040455770146414638),(209,127008761127078),(210,1753174),(214,479173073694522140766168832452562491007003),(215,7932924197298468495390),(218,19109822904840388723010964683852341270),(219,17531121683048928624328710),(220,113645889917174886246596663),(221,10994736881380184383498),(222,7158187983745028677678),(223,842273747646120104),(224,1925315),(225,986391135013634187),(227,1040445321497026652),(228,102815813951534),(229,129205167022126),(230,8338860668706379456626),(232,134156257820765),(233,8523238036351483216022),(234,13825605713),(235,927843785940353071),(236,1020098863909314469027392127010),(238,113260368765020),(241,4766846613865366187186039837810717),(242,986406526230118514),(243,927843788021047354),(246,7822351843439410290830),(247,842273197487636595),(248,4665494012960935566536572192604238),(252,1657381842778980369),(253,71032915284523648157630511),(257,21376892442267331404174018281321159004933319098398),(260,13893132447),(261,8486484176836486152307),(262,96768433111086),(263,318540188954993883128265057253411095240734),(264,1058459724973293727),(265,93469629595694),(266,97318121644078),(270,120410416267318),(271,97318390079534),(273,65893098771575330949005467),(274,126457663111215),(276,39050758122890283253258264364385419310),(279,103915459821614),(280,1058437182568620078),(283,4243233078741328805926),(285,113256140496927),(286,517963990832963606),(287,93469830922286),(290,856725237389638863758578597914),(291,1378133375638200343),(292,579425459663894030720105799722),(293,1035928531555762223),(294,106662158483502),(295,70730646787499309766131758),(296,102816485367922),(297,102816619585650),(298,6899902023371278147630),(299,100067639189619),(300,102266662445171),(302,8523413693780991590447),(303,8523413677836461826094),(304,1040428282355720238),(306,62476170255734852596577957397422997538),(307,69823841746828046554710062),(308,103366643867762),(310,7158183480145401430062),(311,226507516289041),(312,851274341038809102),(313,270248416456818714),(314,8338914727845095194738),(315,1585333595798208599),(316,873795096142897198),(317,71032730812578761746235438),(319,247603725516224686323537100806),(321,1058448727910498350),(326,87420771352592),(327,96768164454446),(328,932332544376094766),(329,828762948696850455),(330,166029410254883),(332,1040432130646196270),(340,579425459663930110098082447406),(341,8523364137141049483310),(342,579425761341856577560853463086),(344,3154452505),(347,36269877760486248263516184),(348,1058470169058304046),(349,8523413693228484124718),(350,8338761585115591278706),(353,842269897073451054),(354,7896134305134605508695),(355,1040455771018821678),(356,716157013214715950),(358,6368961373795883984928796530057262),(359,12214599740),(360,450403396600741919),(361,8670987630973948084270),(362,1585333595798167632),(364,30239791308823),(365,119309226369078),(375,8633950027638453125167),(377,581900130816564151433211117614),(379,1058449279075696686),(381,193520556802136),(382,111829881547431942942285874),(387,12214992956),(388,1058448728715903022),(389,129207784284206),(390,842272097036230702),(391,8633923006042299793455),(392,927848186470547471),(397,1040432131183132718),(398,1058470171138678830),(399,8670843516337842946094),(400,11806974659751722811438),(401,986391134677852206),(402,8523238029752802369582),(403,1040432681274720302),(404,7674777888648294653999),(405,8670902060382340440110),(406,71032915230473305669951534),(408,297137346941367964621597106216),(410,247617327555184482969746423836),(413,13355924648407215857675),(414,7637825843261164797998),(415,71031291700793446725435438),(416,8670811988390463815726),(417,9664135215),(421,1441254147555033184),(422,8486434619096227373102),(423,1058472920454709362),(424,842273746907816075),(425,8670843515785872228398),(426,212942008510136900825406062598),(428,8486434621845811585070),(429,1040445325859037242),(430,111234162457367611538415695),(431,70730204155692638603173930),(432,53332488421393),(433,927828391099752479),(434,129205704024110),(435,8671010161618616500338),(436,56524034286969403973976110),(437,11476746318),(438,106665178652718),(439,517972787932479526),(440,12215058479),(442,7932852140254388469806),(445,70730204160225929742893102),(446,873801694353506350),(447,1058459725174235182),(448,127005875331210),(449,113810124914734),(450,716158662482157614),(451,8670987644721400709314),(453,98967590600871),(454,8633913987296629211182),(455,4198810399501302057133285816270876),(456,113261912113199),(458,8671005645374336647214),(461,1035948323368796206),(462,1040432681274703918),(463,193132550029904561722414415878),(465,53332421484570),(466,70730683825120790692945966),(467,8080619713538147213326),(470,62567777936800866804097070),(472,113813212414094),(473,1360145915297783822),(474,43433863667734),(475,113813011087375),(476,265738769112735770),(477,1017933926738837618),(478,127243907139973097386860582),(479,463901001410535438),(486,1504246261309063182),(488,927794855391395918),(492,8670956116774357254286),(499,1040432129304018990),(502,1062978719843835950),(506,58830449360938),(510,14027440272),(512,1058448727105191982),(520,284756435760206032662715162653),(525,972895731307823218),(527,120410953375858),(529,981870490338172944),(530,1040445321497026649),(533,127008090284239),(534,981902929555538035),(537,1277980),(538,12215115830),(540,8080520683831348682891),(541,30226724573093377717182498),(543,8670843516337842790554),(544,8633913987295756763182),(550,12617969311018801094687),(552,7600770206280807276624),(553,284756435760206055206260326431),(556,1855549573440340016),(557,12618117929805699014681),(560,819698566112337951),(565,2080555022),(575,981897974974709789),(577,481935193277063238),(581,297135835857889432578000748568),(582,1040445325859799098),(584,10994750418568285085706),(586,1771099121151404851214),(588,1040445321497026616),(589,968390482211733654),(591,252227969492369422),(595,15975704552955713871886),(602,113809185431598),(611,1040449725315694730),(615,247613398103517349159771635746),(616,8486322008206566809616),(617,113260369223761),(618,432),(619,1585320401323089937),(620,12765628834750780792858),(621,986406528108871734),(622,8523413693231168675886),(624,2914801762269296582678),(625,12322906976431257542726),(626,1288077325875011598),(627,3579078221848289452046),(629,1062978720179241074),(630,420),(632,416),(633,1585320400987488281),(636,194620672491619),(639,129208120270962),(641,15436898419),(642,15705333875),(643,711622072807579678),(649,960673812940915499691307376719),(650,8670956121173276508274),(651,86446866914381592246206495),(655,50029859676174),(658,579425459663930110100767072398),(661,16617317571327355797035062049118683170),(663,481918149437308975),(675,6936868843000473018281953585455155),(693,4021867640762111950892),(696,29922832695026112912244742),(700,517972787932028935),(705,1666451723256750181),(706,123617129618055172626784290),(713,66526963761208),(714,134704066871402),(715,16443400371),(718,134155586650226),(725,8634058125027579355278),(726,264949393471234821048244518918),(727,16443416690),(728,66526963499033),(734,1841990940500246534),(739,428),(740,851283145856974962),(743,424),(750,1824012830304206920),(751,14315123789751604543522),(752,927848736225615887),(753,1747451636638908488),(755,1837523629186318408),(756,15089887040847405711394),(757,3449143),(758,176478864670768),(759,3514655),(760,3547451),(765,193520556802127),(766,873801694353506442),(767,3514641),(769,58830448975883),(771,1058449279075737739),(772,716158660535648313),(773,819742000110305310),(774,927841585306673206),(775,21475295279),(776,14942272545964605792262),(780,3547423),(782,842268248410013742),(783,14794739135668052885538),(786,3959816221),(788,156546838469059099109592730127791410069514),(790,491567),(791,3186987),(792,1630361895557636173),(795,411077715827796721407849408258558233034758),(796,1058448728111824942),(798,303),(800,3547439),(801,14942074387581001416719),(802,3367551376800415157656411500290138221190660130),(805,14351814606019314769930),(807,409871001766641678),(810,3547447),(811,11437499272096421175334),(814,8486430098999025975343),(815,15052993577442286829597),(816,11806790008317569073198),(817,247606446115881701997610811420),(818,1585380325042389079),(819,4464625532826792239192),(827,3318087),(831,1058470170803527726),(838,10604331038),(840,36573806464478870050832398),(843,711652310518538270),(844,3514703),(848,1072090531616993043387986993181),(851,3449175),(853,3514711),(855,6442901551),(856,15052993577442152669209),(857,117661570089014),(858,3514715),(859,30226724568591977582886946),(860,57494912166266088324436146942078345242),(862,1441218405171699737),(866,2080587798),(869,4464625532826792239191),(872,87421577068602),(873,3449191),(879,3416427),(880,1058472918575571058),(881,3481963),(887,15705358563),(890,8486321991717248237622),(894,5829819712165523415070),(895,3416435),(896,3449203),(898,573055446647536724749984978595671617896482),(899,120906233092572646318964786),(901,421967084667289578646179748031015021772834),(902,109412029908202684592807978),(906,1288077325875011610),(907,25233760344),(909,6510280783),(913,8670811988389457387634),(915,1193225997186932651774779505996663598293901322),(917,119305132630072),(920,3948067152569081397327),(921,6510280784),(927,927828391167139870),(934,842273746773524594),(940,468427693735149616),(946,117657945710681),(953,124259244089458),(958,1950106471165779999),(962,175925820325917),(964,436897547668619311),(971,1058473471284658290),(985,1040455772025569327),(988,124259109585010),(991,8120623151),(998,1441218404903411729),(1000,13825556558),(1001,2028377149487147582856308617043978),(1010,1040455773166624918),(1014,468427693466714160),(1017,12215058489),(1020,129206509478058),(1021,63779392733266),(1024,1040455773099507878),(1026,1693479915943264352),(1029,837770147146154099),(1035,1657451113152634897),(1047,963872582959571002),(1054,1099002568590942322),(1059,8338910223695779127410),(1071,1099002566443196530),(1072,846779546565165170),(1082,842274297670320242),(1084,124256962101362),(1097,986407080079573106),(1116,6936818044912748806259),(1118,1099007517198532722),(1124,1504255607157899334),(1134,1360112928807968785),(1137,3383583),(1141,15435898976),(1142,106664910119050),(1143,166029410222094),(1144,87420905979928),(1149,1058459725644046478),(1150,3547457),(1154,544992185666699311),(1155,3383599),(1159,7932942225441410867314),(1161,3088737),(1163,202317388120111),(1164,269902968788123804504984715298),(1166,62264771448417490877800470),(1167,11142297321521979711530),(1173,107214867447922),(1174,3288653839),(1176,932332544376094859),(1179,252227419736555537),(1180,1058466873409683661),(1181,842273747041992818),(1182,3383611),(1183,1035907085978312785),(1184,711647912471961630),(1186,16376160370),(1187,842273197286178931),(1188,3481959),(1189,104576031436796394391986205),(1193,113810124955694),(1198,66527366348848),(1199,114363101986887),(1206,87417617055760),(1207,11142315338119512449038),(1208,8634058125027579117706),(1209,517946946456313882),(1210,66526426824752),(1212,13020586122),(1215,968374535870169230),(1220,85772108242972),(1221,66527366414392),(1226,3514721),(1228,3481935),(1230,10201276503),(1234,1130592),(1236,15503736970),(1237,3481903),(1238,981886983817895994),(1243,12215058480),(1246,14765744323),(1247,3383607),(1248,986391685037965471),(1250,3209985700644386029599),(1252,8670960626972464005234),(1255,3579082707306444627982),(1256,458799),(1257,927844338112880718),(1258,12214943798),(1259,57128644878783260614418486),(1260,118209782210698),(1264,117659958714422),(1266,8634112154473641828406),(1267,12214599737),(1273,103366643826827),(1283,8670956105778502656114),(1287,66527433523256),(1290,968391028141899890),(1292,8671010163818981802098),(1299,13429720619805338624043),(1300,9664462904),(1304,119854821253149),(1306,1612355193964904486),(1308,1288072927291629590),(1310,8633787858466026315806),(1312,1053968764360220768),(1316,3481969),(1317,819742553892372496),(1318,14295900304),(1320,129758144512139),(1323,102816753819802),(1328,102266795671609),(1334,100066161819678),(1336,1657391190574424111),(1340,10201014327),(1347,11031603344631304355874),(1348,13208413755560050876454),(1349,129207784136843),(1351,129207784038539),(1354,1441280535833690160),(1356,96768432914478),(1358,7464223872398003729398358012690466),(1367,1058470171944542378),(1373,14362542169),(1376,986391134678106271),(1381,193520556802128),(1382,1058472916629209118),(1383,96768164479022),(1390,114363102093451),(1392,1666447868322136114),(1396,12148154512),(1399,3023159),(1400,166029410254886),(1402,486447589735653418),(1408,9529860139),(1409,61146921947822517541241761887934545954),(1412,6369256027704488171994453201109019),(1413,175929981108279),(1418,837756952133451792),(1419,124807925784691),(1420,747785303825726813419417763887),(1421,226505905512496),(1422,1585320401255915597),(1425,14831853648),(1426,981870487116668955),(1431,1040449725517127830),(1434,1693419987324829721),(1437,113261912195126),(1445,1657384043480358991),(1446,1058448728715944075),(1449,411078048925822023393198867443441444667426),(1450,193520556769359),(1452,7600878300365559554063),(1456,14315123789751940145186),(1458,1058452577610784939),(1460,6510313552),(1461,287),(1464,1450044),(1465,1657384043010449455),(1469,1612355193965133894),(1470,981897974974726225),(1474,1548336),(1476,1842027226665984034),(1481,4243215057748501389391),(1485,12618090908207934595091),(1493,124807254859944),(1497,990912328102273183),(1498,986403780672577695),(1500,102816485294234),(1508,12765664862997775466522),(1509,1053908291220725859),(1510,1058466873409495179),(1511,8120623152),(1513,819742001720664094),(1515,806229552631603247),(1518,972895730301067417),(1529,202317387915281),(1538,47832447049742),(1543,911194594874894963669297659948),(1558,1666430276136091730),(1560,69823841881953629843873951),(1561,579425459663930110100766834826),(1562,927825094242844729),(1565,842268247806033966),(1567,6979977264),(1571,1414162721406165018),(1574,1058460275534053515),(1580,932345188155777078),(1585,106664977424522),(1588,995409330659524750),(1590,128658296356969),(1593,107214665932886),(1594,103371201321300480420937750),(1598,927828395059970191),(1599,968374537144442910),(1605,65893947393870761792094364),(1606,1693419988130259000),(1609,47832447049754),(1611,1058466323049701515),(1613,43433863667738),(1614,411078048925814595148352666896638757109794),(1616,968374535332282392),(1620,114363102224523),(1625,11437499272096421175318),(1626,102816485359770),(1631,8486430115490425069607),(1634,981897975645864011),(1636,102264782405689),(1637,119857237540957),(1639,927827290380279867),(1643,34458075469071241793814562),(1645,1035927977906790439),(1648,7895891077218414886959),(1649,21475328047),(1655,413),(1657,1950125162796302374),(1658,491568),(1660,491576),(1661,112443752355270242096021554),(1666,747805852612901954708832616486),(1668,50031738830877),(1670,503637843795665278203456558679590902759458),(1672,458800),(1679,491537),(1682,936862535235256395),(1686,517946396431958042),(1687,100066027577372),(1703,66526426824721),(1706,103916399558752),(1707,123616354679158742280585245),(1709,12027736552154121953286),(1710,100065222270992),(1712,1058466322848489614),(1718,102815747006621),(1720,8043708243427744768027),(1723,1771099121151404851217),(1724,11141234737),(1731,986401580642426958),(1736,100066161795102),(1740,102814874558560),(1742,1515580),(1743,113261912113209),(1745,539769061058762446553242501160),(1749,108203104088588605979025455),(1751,1053944575439527979),(1756,837753100084912186),(1758,5608458783281008812048),(1759,8120565785),(1767,1058470170803527819),(1772,1630431714076123171),(1775,1040455771018895529),(1776,86871619608606),(1779,12322906976431257542670),(1782,108203325485547936780312655),(1783,8634004010904221769771),(1784,117660227149882),(1792,202317387923503),(1795,13825409112),(1796,87419227701264),(1800,1612345298024603689),(1803,175932061483063),(1805,66526963753040),(1807,91277847448039477437923375),(1818,7505070978810781734718419558088734),(1820,1657368647431479341),(1821,3959660561),(1822,468427693466714159),(1823,129206173646986),(1824,87420772114478),(1825,11409670193),(1826,458769),(1830,66526963695663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2578003 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2961378b151b71 0x20e44198cef1316 0xc6613e8a61107e 0x1ae28a806b0349) (w 0x36e40dc891305f5 0x20cc0988133135a 0x174092873700d6 0x9f453088330422)) (q (w 0x2b441c883f0a6a 0x496036838280d7 0x9920dcc0ad04fa 0x1c3c115822705d2) (w 0xa9c6778bcf19f2 0x1f6c44b88eb0423 0x6e63df81b88457 0x34443c2822d1c11))) (q (q (w 0xc1a132ccef0cd2 0x4bc3cc82ed0266 0x2b413e826514f2 0x932035c1b900d6) (w 0x6e6677826f051a 0x6e2132c2ed0865 0x2b413e806d0382 0x6e411588328373)) (q (w 0x7ac2b541b980ba 0x2fcc183853703d7 0x382403c822d03f2 0x2da437881e30862) (w 0xfac2a48cef1c0e 0x9f402e88a110ee 0x1ac45b81c1015a 0x9f4112405d8372)))) (q (q (q (w 0x26202ec05d00d6 0x59c109406b942a 0x2a4099875c80f3 0x2b3c39b81670512) (w 0x19546888217045a 0x14242c640a989aa 0x19c39b40ad8a1e 0x2a668880a9045a)) (q (w 0x182a0dcc2a51c89 0x78e3dd87af08f2 0xc406981a50706 0x34e01583930382) (w 0x9320fcc60b0f5d 0x11c41bf81f912a6 0x5a115c42b0692 0x1894697424d88f2))) (q (q (w 0x160c1d68113059a 0x135427685f10e02 0x78c4a9827d0a92 0x13c24680d3034a) (w 0x8aa069c27d00ba 0x13c13e80d3018e 0x353c58a40d380ba 0x34441f814303ce)) (q (w 0x13c3d180d19066 0x1a5c09a877683cf 0x29b40fc807705da 0x9f43dd8bd30f5e) (w 0x26a203bc05d009e 0x8b46de413d827a 0x4bc3f989b702ee 0x5de098827d0e66))))) (q (q (q (q (w 0x7540bb89e71451 0x10ca0bbc27d0262 0x7545b484231c76 0x4cc3f981128457) (w 0x5dc1a5822b00ce 0x1dc09e8cef0cd2 0x174069827d03ce 0x1c2a033c05d018e)) (q (w 0xbac174818b027e 0x195467c8d110cae 0x13b438080ad09aa 0x1efc41f40778482) (w 0x19a089c06701a7 0xbac382413d8f7e 0x18b427682a30542 0x4f43f788af13a2))) (q (q (w 0x19c02e85190a92 0x15f2033c1130482 0x1594299828915de 0x29443cb8167042e) (w 0x1fcc23182310572 0x27c05d83671352 0x13fc13e892b069e 0x1740278067159a)) (q (w 0xb2409980c48227 0x25e40c08a8b0466 0xaec0bd838b10f2 0x2b3408984ff0616) (w 0x9f402e892b009e 0x19e3df804f80ce 0x2a72089c9d1009d 0x1bc458d82eb1232)))) (q (q (q (w 0x22bc3f78cef0c5a 0x44c15182a10442 0x1524033883f1142 0x13e02e804f0a32) (w 0x83a02ec7891059 0x7e40d284710a6a 0x1ed43d18d9103c6 0x13c13e80110f76)) (q (w 0x25ca089c31900cf 0x3d606b80f504ca 0x59c145809f0522 0x135432a802b0882) (w 0x4f64a98241009e 0x32cc29280bb0fe5 0x34b406b8291013e 0x4f41a681a70b56))) (q (q (w 0x135432a827d12a6 0xd74459413d809e 0x1afc44e88bb10e6 0x12c20bbccef0de2) (w 0x1c042c8840301ea 0x22da07ac24109da 0x7741a540e181c2 0x13dc07a84b7099a)) (q (w 0x19a413e817701c2 0x19c089813d19de 0xba413f40f5809e 0x4fc0b8808d044e) (w 0x195c6598d1119f2 0x90405684d50caa 0x19a405b84ed0e02 0xccc241413f99de)))))) (q (q (q (q (q (w 0x16e415288950916 0x2d541f5833b027e 0x2b467786bf03e2 0x1c042c68591085e) (w 0x1b7c318824109da 0x9f407084f709e2 0x2b40a58120815b 0xcec09f40ad83ba)) (q (w 0x164405689e710d6 0x9f40bb80e109ee 0x13c436f84ed0e02 0x13c09e80f50482) (w 0x25ca033c11300ce 0x33bc3348b0b1612 0x90402784d50be2 0x187c1218706815b))) (q (q (w 0x1efc45d40f58b5a 0x195a09ec04f00ce 0x14bc0b68e1f05fe 0x44c09e80e10482) (w 0x135432a864104fa 0x674068406780ce 0x29843d180a9034a 0x13c282827d0006)) (q (w 0xbb40c440a980ce 0xc0568a791b22 0x146403b82a704fa 0xca03bc0670152) (w 0x9f403380770006 0x19e0a082948007 0x2a52054c0d300ed 0x4bc69740ad8442)))) (q (q (q (w 0x19a4110860f019a 0x9f431682ed19de 0xe054800300ee 0x20fc0a180a50f45) (w 0x9f467788330022 0x296618842a80ef 0x1441f7854d0799 0x842054c0ff17e6)) (q (w 0x1e6c3d880d18a6a 0x22ea069c7b50f76 0x229c3f38c6d0422 0x93c0e6829081c3) (w 0x13c377827d12a6 0x1d1439780d08227 0x3465e7822d0e92 0x1e344c4878f0ccd))) (q (q (w 0x34409981310f26 0x33bc33482a70f0a 0x1d3c0dc848a827b 0x1e6424181310666) (w 0xfc1f58b1d0972 0x381c44a887703ba 0x22bc45b87ef1142 0x69413a8113027a)) (q (w 0x34c0708cef0d7e 0x1dc008827d0dde 0xd2a01fc04f0006 0x9f40a580d10262) (w 0x440698cef0cd2 0x332068c00300ee 0x42c0978e09045a 0xc1c0998e16819b))))) (q (q (q (q (w 0x336066879905da 0x33bc334827d01a2 0xc03b801101a6 0x88458c403f807e) (w 0x1dc00187bf01c2 0xfc02784d50c82 0x10ec0418202807f 0xba468887a90e7e)) (q (w 0x1ec40b484250902 0x29b46c887bb0f36 0x1ebc0f187b703f2 0x14640088077009e) (w 0xc13e803f1256 0x1d0c2d887288007 0x8b4219812f0262 0x19a41538bcf0f0a))) (q (q (w 0x33bc33480cd19de 0xe001807704fa 0x247a01fc02b0705 0x1e82027c1ab0432) (w 0x1de008800302c6 0x33d2041c3850705 0x10cc1768d091602 0x3460018434819b)) (q (w 0x2fc15a8765141d 0x20e09780830ed2 0x20c08a80cd1111 0xf441988a111d6) (w 0x1de03b895301a2 0x1ebc24c829f0659 0xc3d087bb0f4e 0xf9a041c0770022)))) (q (q (q (w 0x20c4a980d10656 0xfc40c408380ee 0x1e840d289e1002e 0x97c0ce881d1036) (w 0xf0c00180830a0a 0x20e03b85190022 0x600084351599 0x11040d284b50df9)) (q (w 0x1e840bf802b01da 0xa7c04e40cd8006 0x69470d84991282 0x1eec3d780cd074a) (w 0x20c00080c70f42 0x276001801100ee 0x47441940cd81a2 0x19bc49e89950596))) (q (q (w 0x8d417383030cd2 0x67c04d8327022e 0x4ec6348ae9149a 0x85c55d83e10102) (w 0x2e40d3802d1952 0xe341568acf017e 0x5fc1f382990882 0x404e8953019a)) (q (w 0xc00880770106 0x1cdc6648e448003 0x1de6198970805b 0xda040c50504bd) (w 0x18b44e88cef0de2 0x1f0440e88271042 0x152400080030107 0x225c0b5889a8137))))))) (q (q (q (q (q (q (w 0x19040338cef0de2 0x26c2a4803d09aa 0x26e04d81750002 0x1dfc40d826f1495) (w 0x1e843168cef05da 0x44001880f104e 0x4d44a0409d8002 0x18946f087770f5e)) (q (w 0x1ed411089d112ba 0x400887bb0f46 0x229c0b588b2819b 0x19040338cef0de2) (w 0x2f5c12540d389aa 0x3b605f897f01c3 0xeca070c0e10259 0x34c45d410b808a))) (q (q (w 0x44e670889a81a7 0x20cc07080b901da 0x404d80d3007a 0xf4450809d019a) (w 0x2e405040e1813a 0x1a40858221005a 0x135432080e1008a 0x26c04e80d3019a)) (q (w 0x4cc3ad402d8002 0x30fc1d58a2680d3 0x13e42c685b7122e 0x17a416086cf0dda) (w 0x1bc43208701193a 0x13b417482eb0566 0x18b44e88cef09aa 0x1524566809b8442)))) (q (q (q (w 0x1eec01685190002 0xc3d8879b0f46 0xba4322409d8022 0x135431689d10c82) (w 0xca426340cd8442 0xd243d38e4d07c2 0x1e6c28c80cc81a7 0x2743db81b10f62)) (q (w 0xb400180010f46 0x26c407409d8022 0x386001881d0f82 0xba415983a90a55) (w 0x5a472681c70352 0x2064066862d13a2 0x152428c80e103f6 0xc40e87c1101e))) (q (q (w 0xc413881b0002 0xfdc58a40e1805a 0x20cc4e887331992 0x274016800106b6) (w 0x1c5c033809a81db 0x33bc26a870f0c82 0x400184250a92 0x26a085c02d0a32)) (q (w 0xc08588970fb6 0x152401685190002 0x2a2c498410b81da 0x165445e800b11da) (w 0xb4104854909fe 0xac43ba400b813a 0x1c041608d0d025e 0x33417482eb0f32))))) (q (q (q (q (w 0x884316862509da 0x3b408588af0fde 0x152428c80010006 0x38404e802d0016) (w 0xb406389a88017 0x6c4066409d8056 0x225c3ed889d01c3 0x36bc066410b8006)) (q (w 0x179a08ac8af0fde 0x1adc31684b90b0a 0x1ccc1d4889102d2 0x38426a864100ce) (w 0x1c3c320871700ce 0x3b467784d5038e 0x2c28c80010006 0x2760168425013a))) (q (q (w 0x20fa070c10b1065 0xc070809d022a 0x2c01685190002 0x358407280748003) (w 0xac1c98031011e 0x25e42ce400b8382 0x1cb2016c945029a 0xfac6a7803d00c6)) (q (w 0x1e843d487af0e36 0x400180110f76 0xc00887a08063 0x1ea41f5850680c7) (w 0x401880110f5e 0x1ebc12f803c8063 0xc428280630022 0x1ea43d783eb0a0e)))) (q (q (q (w 0x1eb203ac0010022 0x2f74449832f09c6 0x11c424486971942 0xfac2e3871b0d32) (w 0x386c0d2808f8f76 0x1edc03a80630f76 0x43d483eb0062 0x1cd2008c0110f5e)) (q (w 0x2cec137848900d2 0x4001882719de 0x5fc40540318022 0x30d2031c03d017e) (w 0x21c40ea898b0266 0x210c11483d108f2 0x18c0d2800110ee 0x33d2034c0110062))) (q (q (w 0x1d3c116818503d6 0x2aec23984770266 0x1a41f5871b1c36 0x33bc35f86f10cca) (w 0xc403181a50002 0xf2034c5490022 0x1a4000850509ba 0x18e008803100c6)) (q (w 0xdd2034c0d10021 0x5fc10580bf0096 0x206c00080bf1016 0x2cd43b440758006) (w 0x23ac3a18133133a 0x269204ec8a1102e 0x2740bf80810462 0x1bc443580031036)))))) (q (q (q (q (q (w 0x1d40d28cef0e1e 0x18e03180010022 0x274414f81830535 0xfac6674075817e) (w 0x158c6d78e4d03ae 0xe4078842d0a52 0x56c03a8c630096 0x25fc57881a704b2)) (q (w 0x28414d804502ce 0x135414f8c7f0c82 0x408c89d10c5a 0x1a42248c73017e) (w 0xe603182210022 0x1d60008def1059 0x35c403a8ccf04e5 0x1972040c001105a))) (q (q (w 0x403183d109a6 0x34601c81a50022 0x37c423d82eb056d 0x393461f819504c6) (w 0xfac4e8862d0e36 0xe40d2800301a2 0x26a01cc0630442 0x1f3c43680cd0362)) (q (w 0x4001882d10ee 0x39343f781108137 0x26c068c3eb0442 0xe603180390a32) (w 0x2fc02282210141 0x1e3430489d08137 0x20cc450862d05da 0xe600880630072)))) (q (q (q (w 0xf9c0d18e410299 0x2fc01e817f0556 0x1a2031c01100d2 0x1c6c61a40e5807a) (w 0x2e44ce8d111c0e 0x53472083e71af2 0x5fc03181a5015e 0x39403480c70022)) (q (w 0x39044bc40638002 0x2be1f3831b00d3 0x209a025c04b03c9 0x4001860d1c9a) (w 0x333c09481e481db 0x39340ea81310102 0x4416887700ea 0x3b405f834f0442))) (q (q (w 0x39401c801100c6 0x39428c806301a2 0x12e05f804a8103 0x20b400180750199) (w 0x1d6000886d0f9e 0x450c863d0019 0x146401c8075019b 0x2840288b1480eb)) (q (w 0x17466482d50d92 0x694000883f105e 0x1d41f580110442 0x18c07280810062) (w 0x382406b8c4680a3 0x25bc07f8045025a 0x22ec0ec8907127a 0x88470d87ef1b5e))))) (q (q (q (q (w 0x1fbc0ec405d87d6 0x2862076c3eb08b2 0x241c02e8001001a 0x146401c805101da) (w 0x1d40088221034a 0x18c07280810062 0x13ac70d88ba801b 0x15945a981a70362)) (q (w 0x19c5b9826305d6 0x23f43208a4919c6 0x332436486c30a16 0x26743c48b551c7a) (w 0x1d41f5800d0172 0xe400880030062 0x2040d280e50a32 0x1da2006c0630442))) (q (q (w 0x4c4099878d0d7a 0x292447e88170e86 0x20cc45085cf09aa 0x44006800110d6) (w 0x1da46df88a08063 0x2e44d2828f042e 0x44427817f015e 0xc4001800d1036)) (q (w 0x1e3459283b880a3 0x22740d8835f0262 0x88405f804b069e 0x146400680e08097) (w 0x206a02ec0510062 0x12c02e8003019a 0x206c419803100a2 0x4401c800d0006)))) (q (q (q (w 0xf8470040018002 0x13d461640038aca 0x4615f8000801b 0x44a380eb0d19) (w 0x16ec198848a8063 0x12fc2bf83570326 0x17ec06481050982 0xfac5a588c90e36)) (q (w 0x367c3f989e71a5e 0x1afc37889990642 0x467785cf0cd2 0x159407d83730726) (w 0x72c28183ed0ac6 0x7c04940398002 0x7e00081cb0a2a 0x7c6cf80150e35))) (q (q (w 0x152424b832113ce 0x33bc37886bf0cd2 0x5600085cf1332 0xb941738b710379) (w 0x7e00081cb05ba 0x208445b82a70641 0x33bc3348039002a 0x8540ea40158002)) (q (w 0x7c37881bf0afe 0xe4c000821719de 0x158c1858565041a 0x72c28183ed006a) (w 0x172200fc001002a 0x7c430834104a6 0x5600081cb002a 0x83200fc3530001)))))))) (q (q (q (q (q (q (q (w 0x201ac2e716e2 0x72406f403986da 0x12d403c404b8002 0x208441187351512) (w 0x19844f382a704de 0x252467786690126 0x2e22028c0010b9e 0xabc22c865f0f82)) (q (w 0x1766778169054e 0x33d41788c0f116d 0x10c4138e430542 0x4141f5843100ba) (w 0x279c6cf871b0bf6 0x3ec02884330cc2 0x1bc435f86690096 0x18e000801519de))) (q (q (w 0x203ac2510001 0x714000407985ea 0x2be0e780008103 0x2064c1cb0001) (w 0x40400040cd8206 0x39607e800081c3 0x2075c0f70001 0xb7400040ed81e6)) (q (w 0x3ce170800081e3 0x207bc2e30001 0xbe400040fd85be 0x406172800081ff) (w 0x2081c0110375 0x724000410b84a6 0x45e16b8000822b 0x208cca570001)))) (q (q (q (w 0x2d94000411d93e6 0x4c639180008253 0x209ac74d0001 0x275c000413b979a) (w 0x4fe12a8000827b 0x1b420a1c011036d 0x9b4000415b8022 0x5c613d800082d7)) (q (w 0x20bac011048d 0x187400041818506 0x3ee07d80008307 0x20c2c1bf0001) (w 0x217c0004189992e 0x64e64580008317 0x20cfc8610001 0x4468241a990ea))) (q (q (w 0x6de0e980008363 0x20dcccb50001 0x4433141bb8586 0x6fe6c38000837b) (w 0x20e0cd550001 0x366400041c59876 0x7261698000838f 0x20e5c5fd0001)) (q (w 0x198400041cd93a6 0x74e1778000839f 0x20ebcdcf0001 0x22e400041d99276) (w 0x796179800083bb 0x20f3c2f70001 0xc2400041eb969a 0x7e6186800083e3))))) (q (q (q (q (w 0x20fdcbb30001 0x35b4000420386a2 0x8461878000841f 0x210cc01119ad) (w 0xc7c000422987da 0x8c631c80008457 0x2119c3210001 0x2ed400042418c0e)) (q (w 0x49e0938000848f 0x2125c3230001 0x44350424f9756 0x6460c8800084a3) (w 0x2129c9470001 0x270400042558cfe 0x7be0f7800084b3 0x2083c1070001))) (q (q (w 0xd04000425f867e 0x9b6370800084cb 0x2139ca070001 0x211c000427586b2) (w 0x9fe487800084f7 0x2133c2670001 0x2ee400040d581aa 0x10e02180008507)) (q (w 0x2146c3650001 0x24c000428f86d2 0xa5656080008127 0xcd214cc4390001) (w 0x4424842ab8022 0xac61be8000855b 0x2095c12b0001 0x24400042b7864a)))) (q (q (q (w 0xae61ca80008123 0x215dc4010001 0x145c00042bf887e 0x32e00880ca8583) (w 0x2134c2690001 0x70c00042c38736 0x8600880208003 0x28a013c011004d)) (q (w 0x8fc0b240118022 0x59668f87348147 0x22c04689e50b21 0x60c051408b8156) (w 0x35c02281838506 0x50a0e1c71509ca 0x12d46bc40238046 0x20f40d2414382ce))) (q (q (w 0x20143c685a304a2 0x1a11fc81b13ce 0x1c3c05a823f031a 0x33bc26a86b303c6) (w 0x212003c1a5092e 0x24c0f1823f0386 0x33bc26a870f0c32 0x1bbc07d805f034a)) (q (w 0x17e0258063002a 0x21c443b8d9f1919 0x2140748804810b 0x168c67786bf0e1e) (w 0x1bbc00386ef107a 0x3ec02f8063002a 0xb9c58540078096 0x11b415a872a8097)))))) (q (q (q (q (q (w 0x224301809f06aa 0xcbc0cb811f08d6 0x2dec0b3801910f6 0x23ac5208a891bda) (w 0x226c3ed886b113a 0x1b8c01e87af1142 0x13542e786191292 0x92c023401984fa)) (q (w 0x1c04b80190216 0x2f2c45b4007802a 0x79c2e68228802b 0xe402840198a06) (w 0x17444a40198032 0x252c08283eb0bf6 0x29b41808d2f1b3e 0x23f417380ff059e))) (q (q (w 0x33bc37886bf09aa 0x3cc0bb85c70d6a 0x4fc00c81710072 0x37200cc503000e) (w 0x207440c877f027a 0x3fc5858a6d0f82 0x14626a88fd05ce 0x12f406e405d8562)) (q (w 0x22bc17380ff0f32 0x1eec44a82b10fde 0x50c3a1405f80ba 0x279c72282191a22) (w 0x17c40d88970fb6 0x17200cc019000e 0x1c9c362405d800e 0x225401481ad0bf6)))) (q (q (q (w 0x1eec4138e0710ee 0x1a6402e88af0fde 0x171c0bb86190d7e 0x6400384d519de) (w 0x9ac2b8405d8192 0x4c0cc80d9016e 0x226c450881b059e 0x17e26a861911fa)) (q (w 0x33bc2b4870f100a 0x22246628af507ea 0x1743d7886b113a 0x6400381a70192) (w 0x1c02880d48033 0xb9c167801901e6 0x21b200cc01901e6 0x25e4078405d820a))) (q (q (w 0x1c049827500a2 0x1c3440a40858072 0x742049c8211032 0x15dc2df8b690b46) (w 0x1594677870f0aea 0x225204bcbcf054e 0x25c45b88770e1a 0x45c0bb82490126)) (q (w 0x1b8c00c81a70192 0x24e04280070b9e 0x82a06eca8b02e1 0x1ae436281a5013e) (w 0x171c35a84d50c32 0x3ee5e787a081d3 0x1440b5821701d2 0xa404580ca81d3))))) (q (q (q (q (w 0x5444a86c50162 0x3a43dd882710ee 0x135430c80d702ee 0x173c37185c70d32) (w 0x37404984ed0e02 0x1c00c80850a06 0xa9c1ae8820802b 0x23f42a482331b3e)) (q (w 0x33bc37886bf09aa 0x24c02182b88127 0xddc2f14093810a 0x94240864b073e) (w 0x2ac0a285550b26 0x173c3718097054e 0x3c677826f02d2 0x941138022804b))) (q (q (w 0x8e0078bcf0156 0x1b2c24083a30081 0x208459d8819048a 0x1864362811f0046) (w 0x1742e386b509aa 0x8e0b48cef0de2 0x1cfc04b85350af5 0x14401187a10f6a)) (q (w 0x8e67786f102ee 0x1b142fd80290e4d 0x209c7038877112a 0x17401187ef0f76) (w 0x186435f86f10d32 0x135467785c702ee 0x35c0498015010a 0x28d200ac0070032)))) (q (q (q (w 0x279c1978d11125a 0x47c02282b912e2 0x13542e786191292 0x22843d780d7000e) (w 0x5400c82751136 0x89c02f80ca8047 0x1b8c1828199100a 0x36447e86190e1e)) (q (w 0x33bc2e7801313ce 0x206c44e8cc509aa 0x21ac444889b1142 0x1140b381808027) (w 0x18644a4811f0a46 0x37427a84d50b9e 0x23ac44d80d70026 0x6400a87af0046))) (q (q (w 0x4fc0b84013800e 0x3764071401581ba 0x18641f5871b0bf6 0x1a6467786bf09aa) (w 0x1742e786e30b8e 0x5200cccef0de2 0x11411840158a06 0x3c43c681c10a3e)) (q (w 0xc740e48979038e 0x22243d785030192 0x2a3c15d4023800e 0xf4011817101ba) (w 0x8e00980070a06 0x67c1e1824f01b9 0x8c09381d904ca 0x8e00980070192))))))) (q (q (q (q (q (q (w 0x3914235829f0525 0x12d4038874312f2 0xcbc0b3837b008a 0x173c4a48b7b1512) (w 0x2284520889d0f5e 0x1c011803d1136 0x11e422940258026 0x10601e80128053)) (q (w 0x32c02c83390c9d 0x331443580d90332 0x226c444889d1482 0x186437180410f5e) (w 0x8c01284d50b9e 0x2441474007800e 0x4c00380470072 0x4e25a81c4800f))) (q (q (w 0x541e1895304bd 0x9d403b401580da 0x4ac031801512a6 0xb140904023800e) (w 0x960958015034a 0xcdc17e840b0a8d 0x226c444889d10d6 0x1a9c38080251036)) (q (w 0x540d2802309da 0x56003812b00c6 0xa4200fc06d003d 0x7c377802b02c2) (w 0x56003801501c2 0x381a011c4790585 0x69435980230296 0x5600380150256)))) (q (q (q (w 0x5416782e70561 0x1a00ac00701c2 0x53406e4023824a 0x1c036801f0046) (w 0x4ac154401f802a 0x1c00a801f04ea 0x9609586b28047 0xe4158804b01a9)) (q (w 0x8c0128cef0cd2 0x12f426c4041800e 0x225445d88770f32 0x10406b80ed0296) (w 0x6942e386b5004a 0x7c01180150256 0x116c4784025800e 0x171c03d86ab0e86))) (q (q (w 0x227443589e7066e 0x206c44d88891142 0x1c09581a5004a 0x5600f8023002a) (w 0x21ec378870f0139 0xf44358cef0256 0x7e00a8007007e 0x27c05c8abb0479)) (q (w 0x222443d815b0522 0x4ac1e18127007a 0xaec03481f08047 0x14842da87fa804b) (w 0x13dc4a4840b1726 0x1bbc44e85cf04f6 0x21ec44d83371112 0xfc0ad8024807f))))) (q (q (q (q (w 0x8c01e88a110d6 0x54003812b003e 0x5603a81b8800f 0x61200fc0fb0f75) (w 0x1b12011c215043e 0x171c2f7811f001e 0x9607288ec801f 0x1df201fc0390201)) (q (w 0x1354359845113ce 0x1060ea81a502f2 0x12e01f811512f1 0x33cc0b2405184a6) (w 0xb9c01f823509aa 0x60c0dd81670086 0x3cc0f9820d028e 0xd407940438096))) (q (q (w 0x10c0aa817b006b 0x1c028803f00ea 0x278400b403f8096 0x324c40e88191036) (w 0x69428c81e3034a 0x3340a68254802f 0x3fc0ee40438726 0x4da025c0eb02ae)) (q (w 0x12c03c80a3096a 0x14601c803f03de 0x64c19e8b1707bd 0x1440f280f1020e) (w 0xe401f80430096 0x1464d480068087 0x17e01f805d819a 0x98410a8c7d0461)))) (q (q (q (w 0x1bfc570846e80c7 0x1a636284f1013e 0x1a40d282c10d65 0x2c5c2e385ef003e) (w 0x41c10b82350302 0x35c127822b01e2 0x12c02f80dd09ea 0xfc01c804300c6)) (q (w 0x194346401f800e 0x10e282819d13aa 0x171c2f783110061 0x35c00380cd0086) (w 0xc600f8039007e 0x14140ce83c3002d 0xfc06b801f0062 0x25d444a4017800e))) (q (q (w 0x279c4a5847f16fa 0x73c2e386b51b3e 0x3c44bc80eb0866 0xe2c10b8079152a) (w 0x1141098a990342 0x17bc28280d7023e 0x1c26a88fd0b8e 0x36440e7404383de)) (q (w 0xc401c803f0086 0x7c00b84d511fa 0x1c07589a8802f 0x1d403c80f0803f) (w 0x4e00984b50146 0xe4009801f026d 0x9e2009c03f002e 0x3c2018c03f0072)))))) (q (q (q (q (q (w 0x87c1118075170a 0xc410b801f042a 0x5c01f805d0072 0xd1c24784648087) (w 0x16bc24d802f0182 0x6c1e085d30b2e 0x7dc0fa804107fa 0xe2c117819301e2)) (q (w 0xc4574821302f6 0x7c009804318fa 0x5c01f800700ba 0x377c1ce40138072) (w 0x5e0bf82c70346 0x5c28280c90069 0x31f4003801302fe 0x8341338023067a))) (q (q (w 0x5fc28280c90302 0x6e0038013002e 0x42c13381150701 0x1c00980170036) (w 0x1c0fc89a88027 0xadc00a40178026 0x4c003801702be 0x1c0728050800f)) (q (w 0xb9c31680078026 0x4c12b80fc8027 0x11ac013811e8027 0x77c54381b0802b) (w 0x78454382ac802f 0x7e31781028037 0x8e11c82a10509 0x86c084850b0b59)))) (q (q (q (w 0xefc00a808b0162 0x1c042e385ef08d6 0x50427685eb0046 0x2d843258288802b) (w 0x21b43e78023179e 0x16c27685eb1b3e 0x4a40dc402780a6 0x18da018c0130506)) (q (w 0x177a01ac067115e 0x5c578401f803e 0x884316860f0546 0xde01b8826802f) (w 0x14e416881870369 0xd5c28581b30282 0xdbc2e789491b56 0x14c00f403982da))) (q (q (w 0x540c781df0072 0x183c03382a315e2 0x1bc433482210c5a 0x5b42e789ab19de) (w 0xa9c45b401584b6 0x33bc33480150c1e 0xa2c0468590802b 0xefc2bc85ad0486)) (q (w 0x36ac29c822115e2 0x1ed43db8a3d02da 0x26ac12d80150f62 0x1c042f585cf1292) (w 0x34941fa401589da 0x2574100832f07c2 0x173c4a48a8916f6 0x2d64413801f808a))))) (q (q (q (q (w 0x279441181530442 0x1f0440e88210f42 0x4c0038031002a 0xa8414086368027) (w 0x183c6718221016e 0xc63f188a3002b 0x1efc11080b70069 0xc40b6862d0046)) (q (w 0x26ac6778669001e 0x2ac27685eb0b9e 0x4c06b80070d8a 0xe60118016806b) (w 0x13b433489ab0bd6 0x1e6c2a48cef0b9e 0x6c2f6403f8f62 0x6e1108af1002e))) (q (q (w 0xd43da816d007d 0xdc3164035800e 0x152467786f113a2 0x1c410881d0f82) (w 0x14dc0c34035806a 0x1a01bcdab06de 0x5b401b40318062 0xdc4538038806f)) (q (w 0x14c018816d00ce 0x326c007811f0116 0x33bc33480d70d8a 0x135432a86190c82) (w 0x1c27687010da6 0x34440ca80f4801f 0x1c042bc81fd179e 0x6ac27686d31b56)))) (q (q (q (w 0x19540b68023046e 0x135432088ef09aa 0x1ec43db8a3d02da 0x4c00787b50f36) (w 0x33ea007c035000e 0x8840ba8263003e 0x33bc334860f0c5a 0x20844f284ed0e02)) (q (w 0x191c64d88151046 0x1b1404586430e12 0x35c08f84ed0e02 0x1c26a86190026) (w 0x3c3d087c1006a 0x4e44368014801f 0x1c5404f80ab034a 0x16c02b80450d8a))) (q (q (w 0x19c30c8cef0cd2 0x542009c4d50c82 0x184400ac6d9029e 0x9c0ff8bce8047) (w 0x23ba013c05b10ee 0xc600384d50c82 0x19a401882810c1d 0xc6003846b19de)) (q (w 0x1a01ac2d9040d 0x1f040a940338066 0x1e8401bc007103a 0xe3c6ab865e8073) (w 0x393413b83f30052 0x1f0441382b31036 0x18b41318221103a 0xb52014c00713a2))))))))) (q (q (q (q (q (q (q (w 0x2bc2b0403f8e7e 0x88401a40418732 0xd626a846b0c82 0x692018c0310065) (w 0x9c0184043980a 0x1132013c0070066 0x190c2078b9b1ab6 0x19c0c780150cee)) (q (w 0xa8435586410de2 0x171c26a8cef0546 0x15c11089d10c5a 0x7453c89d08063) (w 0x3c0038035008a 0x10c01ac0270066 0x1efc01840438066 0x3c28c80070086))) (q (q (w 0x69401383c30066 0xed40034027806a 0x1c5ac80368063 0xe201ac0270f42) (w 0x26540144037804e 0x69401b80450b8e 0xb6c3d080350856 0x1182007c00f004e)) (q (w 0x172c02040278442 0x6fc0e540298276 0x18b411d82e701a2 0xa60148519000e) (w 0xafa01ac51901a1 0x10441738787039a 0x21b43e788690c5a 0x1c1b18007006a)))) (q (q (q (w 0x129c1da40298052 0xe2a01ac05b09aa 0x40408c817d0102 0xd201bc297053a) (w 0x3443d740358442 0x1c01487a90a32 0x16f435883548053 0x8ea01cc08901ce)) (q (w 0xa40038041807a 0x44c4504043801e 0x1ed44ae87ba8097 0x1cfc00382210052) (w 0xa602187af0086 0x21a2021c0b30d91 0x76c00081bd0822 0x63e7886d02b2))) (q (q (w 0x6dc0be80bd1001 0x1f440008211030a 0xabc14f82e70ec6 0x274431682b3056a) (w 0x141401a886b10ee 0xa4003800f0082 0x1cfc72681108003 0x8843d4879b0f5e)) (q (w 0xd628c80070002 0x1eac1e380bd0141 0x37840878b7b12ba 0x13b44e886d30f76) (w 0xd43da84f709aa 0x43d487b70442 0x600780070052 0xa6285850d122d))))) (q (q (q (q (w 0x1354320806702a5 0x33bc3788029006b 0x13d411a8ae08083 0xde3f28037165e) (w 0xd2005c00b000d 0x35c01b800b0b06 0x17bc380809f023e 0x1c2e384ed08d6)) (q (w 0x368a005c001001e 0x2c6c13b82f1097e 0x22241c782b302d2 0x171c4ca8cef112a) (w 0xc2b0403584c6 0x26a41cb80af189a 0x11467786f1000e 0x74a001c0010016))) (q (q (w 0xde003800b8056 0x35c01b858302a5 0x1c042e385ef023e 0x1354320806709da) (w 0xac4d44051800e 0x2d4c1f08e3880bb 0x98c11081a71952 0x22742a58e0080bf)) (q (w 0x2b743148bc907c2 0x164402f80f301ae 0x26a4205811d046a 0x18b411082e7006a) (w 0xf0c13e81a513a2 0x33bc37885c70d6a 0x11426a864100ce 0x13b4380858300a6)))) (q (q (q (w 0x674028800700ba 0x400185190a0a 0xe5c0eb4003801e 0xb9c0a480f0806b) (w 0x1464bc80070c5a 0x14202ec503006a 0x88400f405f8056 0x22744508a4102a6)) (q (w 0x33bc37880291136 0x1740038067007a 0x400184d50c82 0x37c71f4003801e) (w 0x1eba00fc3930056 0xc00087bb01a6 0x3401a4063800e 0x1eb4028811d0816))) (q (q (w 0x18b400f870105ce 0x1c03187ab09da 0x402e80010006 0x1eec12687ae801b) (w 0x18c3d5805f0f5a 0x146400187b10786 0xac346401f8002 0x6ac2bc809480bb)) (q (w 0x149c57882070a6e 0xa6a02fc2210a46 0x112402f8167035e 0x384414f87b10f36) (w 0x8d408e8c6280bf 0x17c3d5805d1c6a 0x18b414f826305ce 0x190451e83c313a2)))))) (q (q (q (q (q (w 0x13b438086d309aa 0x343db801f0f6a 0x3c00080070006 0xe0a482528003) (w 0x4cc03080c50259 0xa5413880fc801b 0x7e04d897e801f 0x114007405d89aa)) (q (w 0xdac4bc80f6801f 0x18605388a080bf 0xe444e880d113cd 0x1c031c2250a32) (w 0x24c405d837080cb 0x1c31682e700be 0x1a603283c30002 0x135a001c02b0005))) (q (q (w 0x279c6ae87bf1462 0x4bc68880731a5e 0x24c400680c50442 0x17c2e38995034a) (w 0x1a4001862d05ce 0x1941e18001000e 0x2b2c7268a308007 0x26544e889e71a5e)) (q (w 0xfdc6ae400d8b8e 0x26dc4f3813300bf 0x3b4006822113a2 0x4003800301c2) (w 0xb9c14c80508007 0xc00080070c5a 0x21a4126886680a3 0xf428c80d110ee)))) (q (q (q (w 0x1a667786f10052 0x227415a80a912d9 0x904034886b1142 0x190437882e70396) (w 0x33bc4e8862d0d32 0x1c02e85c709aa 0x14602880030002 0x25e41ec8221001d)) (q (w 0x3e003802b006e 0x1c31682e70395 0xf8465480f2806f 0x2e455d8c750e66) (w 0x7c01b8931013e 0x135431686ab05ce 0x14400780070b8e 0xc01280010006))) (q (q (w 0xd1c3d940018002 0xe000800709fe 0x3e000826d1351 0x7e3d786970f11) (w 0x47c04f80d70321 0x409380071472 0x4093800700b6 0x2052028cb6b006f)) (q (w 0xe4202ec763054a 0x456680070062 0x1a64e880068063 0x9e02e8027000d) (w 0x9c3a982a50f41 0x4426a402780d2 0x42c63f801e80bb 0x17bc01b8001024e))))) (q (q (q (q (w 0x7e01380070b8e 0x7c3d5873f09e5 0xdc3d78753132a 0x7e01385c70bde) (w 0x408581490529 0xde3f98068804f 0x80c0be8d9d0351 0x17440c586ef0002)) (q (w 0x4c401d82e703f6 0x384013829504b2 0x401b810b003e 0x42c0f589d8804f) (w 0xf4025403b8002 0x7c003800f0076 0x66c15e403b806e 0x2fc09a8297029a))) (q (q (w 0xdc085801f04fe 0x5f4127401f8002 0x274414f81a904d2 0xec00f827b0dde) (w 0x9c0008037000e 0xe1c1a287b2803f 0x49c00384ff0f72 0x25e2013c0010786)) (q (w 0x427f8027006a 0x5e1508016804f 0x2e00380e10015 0x7c1e18127006d) (w 0x524557401f8002 0x1740034035829a 0x247434640378002 0xee04f89a5096e)))) (q (q (q (w 0x271424f805b197d 0x224c01d89c8807b 0x420f8189000e 0xa9c66d84e08077) (w 0x2d4110803d1b3e 0x5a01ec1a5000e 0x11e448240178cd2 0x1ebc3da87bb0097)) (q (w 0x8438a405d9b22 0x1c47189bf0043 0x24e2034c0b50002 0x107c01d804d0992) (w 0x1a4201dc01f0002 0x20845ac82210c1a 0x1b640d8827102a 0x694036803d00b9))) (q (q (w 0xee003800f0076 0xb201ec0371135 0x401d802b0b2a 0x3c023402d8a92) (w 0xb6000802d04e6 0xa403385dd0029 0x2c6c4d5847708e6 0x57415182a10de2)) (q (w 0x27443168cef0b9e 0x5605a85190442 0x18fc2f585ef0041 0x2d400080070c76) (w 0xbc05780ee8043 0x13fc3b980031352 0x2d401840038002 0x6940138001159a))))))) (q (q (q (q (q (q (w 0x139c155402f8006 0x20645ac89e10c1a 0x1f0440e881b102a 0x2b340168007005e) (w 0xe00180270002 0x9e66d84e110ed 0x16c4df8cbf0511 0xa9c307849f0cd2)) (q (w 0x262013c221004e 0x23ec197804d0836 0x1b5c3a780450a4e 0x336c0088d77092a) (w 0x400f8007116e 0x23ec03f80988023 0xa2414384d1046a 0x127c3348045137e))) (q (q (w 0x44153860f126e 0x7c013811b09ea 0x4600080070442 0xec40c3804502dd) (w 0x149c291832f0a6e 0x18ec31f86d30bde 0x1fbc66d8895123e 0x1342013c3c3116e)) (q (w 0x81446e804503da 0x183c334890715e2 0xe240d38027054e 0x46c03584f50ff2) (w 0x4404f8a1500ca 0xc016801f0002 0x5a008c0070442 0x12544e280690042)))) (q (q (q (w 0x22bc45b87ef19b6 0x1efc05a80070442 0xc2a48011034a 0x1c2a48083000e) (w 0xef433540118006 0x1eec307816d0a6a 0x443d08d910f6a 0xe00380030002)) (q (w 0xc007805102c5 0x1c0b980628007 0x541c8400f8002 0x69405a818d076a) (w 0x1c3578007001e 0x15c0118012801f 0x54c05b88950542 0x18b428c87bf13a2))) (q (q (w 0x33bc37880290cd2 0x1c2e789ab00ce 0x10c06d400f801e 0x874110881d16b2) (w 0x1c00084db034a 0x4600788271036 0x4e00f8c590039 0x15c029895f019d)) (q (w 0x13b40a986a7008a 0x1cd400981a513c2 0x18341fb83f307e2 0x4440c8e4d07c2) (w 0x1f0440e881b104e 0x1a007c007001e 0x25e2008c00f044a 0x41dd80110056))))) (q (q (q (q (w 0x46001800f0dde 0x2d40c68037116d 0x440d280b5007a 0x27843334011801e) (w 0x206c41384db1042 0x3c0008011103a 0xdc02787d28023 0x2dc45b82a100a6)) (q (w 0x19c3df89d102a6 0x1bc433480ad0052 0x1c2e789ab19de 0xe2009c00f0006) (w 0x47c235837901f2 0x20743e08b59102a 0x133a00ac5cf1332 0x1bd453884810ad2))) (q (q (w 0xe8415982af02d2 0x1dcc00a809913a2 0x1bbc00f80010892 0x209c411881d0f82) (w 0x33bc37888211032 0x1b2c0d24015800e 0x20842e385ef002a 0x4c40e881b104e)) (q (w 0x4400780030002 0x46028800f8066 0x4e000808f024d 0x1afc009803f0f55) (w 0x409383c319de 0x443d787b70f76 0x972001c003001e 0x2ec50a8063014a)))) (q (q (q (w 0xc00f8001000e 0xc099801e801f 0x48c23b8b028023 0x2dc1508d5d07ee) (w 0x19a411089d10f7e 0x4467786f10d7e 0x26ac03384350d5e 0x3c0d285cf0c5a)) (q (w 0x3e00385190006 0x532009c12f003d 0x46c03587f9015e 0x5600f80010176) (w 0x65415086410035 0xd843ac80490d92 0x1d3c51889cf1596 0x22bc3f78cdb0f32))) (q (q (w 0x1f343a44017904e 0x1b2429a88fd1042 0x5c23c82d50fda 0x1d3c6ae804a802f) (w 0x88400b893f07ee 0xd40d2854900c2 0x44009801500de 0xc032800f000e)) (q (w 0x3402f89e6801f 0x44032800b0686 0x1c0018013001e 0x2e40128190800f) (w 0x7c0008003000e 0x2001c3170003 0x2400040078626 0x2e18a80008013)))))) (q (q (q (q (w 0x2006c7c90001 0x24002400f90a6 0xc1d3884e800b 0x31c00040118002) (w 0x1e9c2f080408027 0x83c66540158002 0x379c425401796d2 0x442783eb0022)) (q (w 0x213c59189bc8023 0x192c061401b8002 0x6404380d90a26 0x1cc438d8b69163a) (w 0x16400d884b06f2 0x1a644ca801100aa 0x213c1f585c70bde 0x1e9c00988591086))) (q (q (w 0x3400a828d10ba 0x5a008c001001e 0x4442783eb048e 0x400480051086) (w 0x1e9a001c00b0006 0x34007800102a6 0x2c0038003076e 0x41048002800b)) (q (w 0xa002c0050013 0x46005800707be 0x2c001800707ad 0x243d38000800f) (w 0x2e02280108013 0x4400180050969 0x161f080068007 0x6001873b0001)))) (q (q (w 0x2001c5ff0b8d 0x47c0044007845a 0x1f2004c00b16d6 0xc000800b000a) (w 0x160028c3e8007 0x2e007800d0379 0x2a000ce450001 0x65413181e9021a)) (w 0x467a80050006 0x9000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h67 h73 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2578003 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4025 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1141,(R (R Z2063 u112 112) u120 120),Z3417⟩,⟨⟨(R u80 Z399 80),Z4118,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1349,Z2235,Z3644⟩,⟨Z660,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2537,Z3837⟩,⟨(R Z964 u67 67),Z1874,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2112 u73 73),Z3493⟩,⟨⟨Z513,(R (R Z4139 u112 112) u124 124),Z513,Z513⟩,(R u32 Z1395 32),(R Z2299 u61 61),Z3706⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1731 98),(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨(R u82 Z1009 82),Z1905,(R (R Z2964 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z275,Z4079,Z275,Z275⟩,Z1248,(R u98 Z2154 98),Z3543⟩,⟨(R (R Z559 u67 67) u73 73),Z1452,Z2344,Z3760⟩,⟨(R u18 (R u1 Z836 1) 18),Z1770,(R u56 Z2665 56),Z3908⟩,⟨Z1053,Z1955,(R (R Z3094 u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨Z328,Z4098,Z328,Z328⟩,(R u18 Z1297 18),Z2205,Z3596⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),(R u63 Z2398 63),Z3805⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3927⟩,⟨(R u18 Z1083 18),Z2011,Z3324,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4029,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1155 u31 31) u55 55),Z2070,Z3452⟩,⟨⟨(R u1 Z417 1),(R Z4124 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3663⟩,⟨(R Z669 u73 73),Z1659,(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z970,Z1881,Z2932,Z3950⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4051,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1199 32),Z2117,Z3500⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,Z1403,Z2309,Z3721⟩,⟨(R u80 Z755 80),(R u98 Z1739 98),Z2636,Z3895⟩,⟨Z1025,(R u34 Z1916 34),Z2981,Z3969⟩⟩,⟨⟨⟨Z303,Z4083,Z303,Z303⟩,Z1259,Z2170,Z3564⟩,⟨Z565,(R Z1468 u31 31),(R u126 Z2363 126),Z3764⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,Z2700,Z3912⟩,⟨Z1063,Z1971,(R u128 (R u126 Z3216 126) 128),Z3990⟩⟩,⟨⟨⟨Z335,Z4104,Z335,Z335⟩,(R u18 Z1305 18),(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z634,(R u32 Z1501 32),Z2446,Z3813⟩,⟨Z924,(R u98 Z1837 98),(R u56 Z2757 56),(R Z3931 u112 112)⟩,⟨(R u18 Z1093 18),(R u56 Z2017 56),Z3328,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1179 u95 95) u119 119),Z2083,Z3462⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1381,(R (R Z2272 u112 112) u124 124),Z3680⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u18 Z982 18),Z1888,(R (R Z2938 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4055,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,(R u34 Z2128 34),Z3519⟩,⟨⟨Z529,(R Z4150 u124 124),Z529,Z529⟩,(R u32 Z1411 32),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨(R u80 Z805 80),Z1751,(R (R Z2646 u119 119) u123 123),Z3899⟩,⟨Z1038,(R u98 Z1932 98),(R u126 Z2998 126),Z3973⟩⟩,⟨⟨⟨Z310,Z4088,Z310,Z310⟩,Z1268,Z2179,Z3577⟩,⟨(R Z590 u16 16),(R (R Z1473 u31 31) u61 61),(R u126 Z2375 126),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨Z1070,(R Z1984 u55 55),(R u126 Z3222 126),Z3994⟩⟩,⟨⟨⟨Z342,Z4108,Z342,Z342⟩,(R u82 Z1319 82),Z2223,Z3619⟩,⟨Z646,(R u32 Z1514 32),(R (R Z2460 u16 16) u64 64),Z3826⟩,⟨Z937,Z1850,(R Z2802 u120 120),Z3935⟩,⟨(R u82 Z1109 82),(R u56 Z2025 56),Z3339,(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1184 32),Z2091,Z3467⟩,⟨⟨Z498,(R Z4134 u112 112),Z498,Z498⟩,(R Z1391 u123 123),Z2281,Z3686⟩,⟨Z724,(R u98 (R u65 Z1695 65) 98),Z2594,Z3875⟩,⟨(R u82 Z997 82),Z1898,Z2958,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,(R u98 Z2145 98),Z3538⟩,⟨⟨Z544,Z4159,Z544,Z544⟩,Z1423,Z2330,Z3747⟩,⟨(R (R (R u80 Z828 80) u96 96) u112 112),Z1765,(R u56 Z2654 56),Z3904⟩,⟨Z1046,(R u98 Z1943 98),Z3087,Z3978⟩⟩,⟨⟨⟨Z318,Z4092,Z318,Z318⟩,(R Z1286 u73 73),(R Z2195 u59 59),Z3589⟩,⟨Z619,Z1490,(R u63 Z2390 63),Z3799⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2732,Z3922⟩,⟨Z1075,(R Z2006 u111 111),Z3318,Z3998⟩⟩,⟨⟨⟨Z353,Z4114,Z353,Z353⟩,(R u82 Z1332 82),Z2229,Z3635⟩,⟨Z653,(R u126 Z1536 126),Z2511,Z3831⟩,⟨Z948,Z1866,(R u56 Z2878 56),Z3941⟩,⟨(R u82 Z1119 82),Z2041,Z3385,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3424⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,Z1355,Z2236,Z3649⟩,⟨Z664,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2538,Z3841⟩,⟨(R Z966 u67 67),Z1875,Z2912,Z3947⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4045,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1192 56),(R Z2114 u73 73),Z3495⟩,⟨⟨Z517,Z4141,Z517,Z517⟩,(R u32 Z1399 32),(R Z2300 u61 61),Z3716⟩,⟨(R Z750 u31 31),(R u98 Z1732 98),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),Z2965,Z3965⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4080,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1251,(R u98 Z2157 98),Z3553⟩,⟨(R (R Z560 u67 67) u73 73),Z1453,(R Z2354 u62 62),Z3761⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,Z2671,(R Z3909 u112 112)⟩,⟨Z1057,Z1958,(R (R Z3096 u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨Z329,(R Z4099 u124 124),Z329,Z329⟩,(R u18 Z1299 18),Z2211,Z3602⟩,⟨Z631,(R Z1498 u125 125),(R u63 Z2399 63),Z3806⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨(R u18 Z1087 18),Z2013,Z3325,Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4031,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,(R Z1176 u95 95),Z2076,Z3456⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),Z2247,Z3665⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨(R u18 Z971 18),Z1882,(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4052,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u56 (R u32 Z1200 32) 56),(R u34 Z2119 34),Z3505⟩,⟨⟨Z524,Z4147,Z524,Z524⟩,Z1404,Z2320,Z3722⟩,⟨Z761,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z1027,(R u34 Z1917 34),(R Z2990 u62 62),Z3970⟩⟩,⟨⟨⟨Z306,Z4084,Z306,Z306⟩,Z1260,Z2174,Z3572⟩,⟨Z575,(R (R Z1469 u31 31) u61 61),Z2364,Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1794 u67 67),Z2706,Z3913⟩,⟨Z1064,(R Z1979 u55 55),(R u128 (R u126 Z3217 126) 128),Z3991⟩⟩,⟨⟨⟨Z336,(R Z4105 u112 112),Z336,Z336⟩,(R u18 Z1306 18),(R Z2220 u123 123),Z3616⟩,⟨Z637,(R u32 Z1502 32),(R Z2456 u64 64),Z3816⟩,⟨Z926,(R u98 Z1838 98),(R Z2778 u62 62),Z3932⟩,⟨(R u18 Z1094 18),(R u56 Z2019 56),Z3333,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4037,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1180 u95 95) u119 119),Z2086,Z3463⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1388 u95 95),(R (R Z2274 u112 112) u124 124),Z3682⟩,⟨(R u80 Z700 80),(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u18 Z983 18),Z1892,Z2946,Z3955⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4056 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2131 34),Z3521⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,(R u32 Z1412 32),(R (R Z2326 u111 111) u125 125),Z3738⟩,⟨(R u80 Z808 80),Z1752,Z2647,Z3900⟩,⟨Z1039,(R u98 Z1936 98),(R Z3015 u124 124),Z3974⟩⟩,⟨⟨⟨Z314,Z4089,Z314,Z314⟩,Z1274,(R Z2191 u59 59),Z3578⟩,⟨(R u80 Z592 80),Z1478,(R Z2377 u112 112),Z3787⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3919⟩,⟨Z1071,Z1988,(R u126 (R Z3228 u125 125) 126),Z3995⟩⟩,⟨⟨⟨Z346,Z4109,Z346,Z346⟩,(R u82 Z1322 82),Z2224,Z3620⟩,⟨Z647,(R Z1525 u62 62),(R (R Z2461 u16 16) u64 64),Z3828⟩,⟨Z938,Z1852,(R u56 Z2871 56),Z3937⟩,⟨(R u82 Z1113 82),(R u56 Z2028 56),Z3341,Z4017⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4041 u112 112),Z184,Z184⟩,(R u32 Z1187 32),Z2093,Z3488⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4135 u112 112),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1392 u95 95) u123 123),Z2285,Z3688⟩,⟨Z735,(R u34 Z1719 34),Z2597,Z3880⟩,⟨(R u82 Z998 82),Z1900,(R (R Z2959 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1241,(R u98 Z2148 98),Z3539⟩,⟨⟨Z545,(R Z4160 u124 124),Z545,Z545⟩,Z1428,Z2331,Z3749⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1766,Z2655,Z3905⟩,⟨Z1048,(R u98 Z1944 98),Z3091,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z320,Z4093,Z320,Z320⟩,Z1288,(R Z2196 u59 59),Z3591⟩,⟨Z621,(R Z1494 u95 95),(R u63 Z2392 63),Z3800⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2745,Z3923⟩,⟨Z1076,(R (R Z2008 u111 111) u119 119),Z3319,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z363,(R Z4115 u112 112),Z363,Z363⟩,(R u82 Z1334 82),Z2230,Z3639⟩,⟨Z654,(R u126 Z1545 126),Z2512,Z3832⟩,⟨Z950,Z1867,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3942⟩,⟨Z1129,Z2044,Z3390,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1153 u31 31) u55 55),Z2065,Z3437⟩,⟨⟨(R u1 Z411 1),Z4121,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1363 u31 31) u59 59),Z2240,Z3651⟩,⟨(R Z665 u73 73),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2539,Z3842⟩,⟨(R Z967 u67 67),Z1877,Z2921,Z3948⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4047,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1196 32),(R Z2115 u73 73),Z3496⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,(R u32 Z1400 32),(R Z2302 u61 61),Z3718⟩,⟨(R u80 Z751 80),(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z2968,Z3967⟩⟩,⟨⟨⟨Z300,Z4081,Z300,Z300⟩,Z1254,(R u98 Z2160 98),Z3559⟩,⟨(R (R Z562 u67 67) u73 73),Z1455,(R u126 Z2361 126),Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R (R Z2695 u120 120) u124 124),Z3910⟩,⟨Z1058,Z1962,(R u128 (R u126 Z3214 126) 128),Z3985⟩⟩,⟨⟨⟨Z330,(R Z4100 u124 124),Z330,Z330⟩,(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),Z3603⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3809⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2753,Z3929⟩,⟨(R u18 Z1088 18),(R u56 Z2014 56),Z3326,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4032 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1177 u95 95) u119 119),Z2077,Z3458⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1370,Z2253,Z3668⟩,⟨Z679,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨(R u18 Z972 18),Z1886,(R (R Z2934 u59 59) u61 61),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4053,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u56 (R u32 Z1202 32) 56),(R u34 Z2122 34),Z3506⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,(R u32 Z1406 32),(R (R Z2323 u111 111) u125 125),Z3726⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨Z1032,(R u34 Z1918 34),(R Z2991 u62 62),Z3971⟩⟩,⟨⟨⟨Z308,(R Z4085 u112 112),Z308,Z308⟩,Z1262,Z2175,Z3574⟩,⟨Z581,(R (R Z1470 u31 31) u61 61),(R u126 Z2365 126),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1795 u67 67),Z2710,Z3915⟩,⟨Z1065,(R Z1982 u55 55),(R u128 (R u126 Z3218 126) 128),Z3992⟩⟩,⟨⟨⟨Z340,Z4106,Z340,Z340⟩,Z1311,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z638,(R u32 Z1503 32),(R (R Z2458 u16 16) u64 64),Z3817⟩,⟨Z935,(R u98 Z1839 98),(R u126 Z2787 126),Z3933⟩,⟨(R u82 Z1103 82),Z2020,Z3335,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),Z2088,Z3464⟩,⟨⟨Z469,(R Z4131 u124 124),Z469,Z469⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2275 u112 112) u124 124),Z3683⟩,⟨(R u80 Z701 80),(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u18 Z985 18),Z1893,Z2947,Z3956⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4057,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,(R u34 Z2132 34),Z3524⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,(R u32 Z1413 32),(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨(R u80 Z814 80),Z1754,(R u56 Z2652 56),Z3901⟩,⟨Z1043,(R u98 Z1937 98),Z3085,Z3975⟩⟩,⟨⟨⟨Z315,Z4090,Z315,Z315⟩,(R Z1282 u73 73),(R Z2193 u59 59),Z3579⟩,⟨Z615,Z1479,(R u63 Z2385 63),Z3789⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3920⟩,⟨Z1072,Z1997,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z3996⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4111,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u82 Z1323 82),Z2226,Z3632⟩,⟨Z648,(R u126 Z1533 126),Z2488,Z3829⟩,⟨Z940,Z1854,(R u56 Z2872 56),(R Z3938 u124 124)⟩,⟨(R u82 Z1114 82),Z2029,Z3382,Z4018⟩⟩⟩,⟨⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R u56 Z1189 56),Z2096,Z3489⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4136 u112 112),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1393 u95 95) u123 123),Z2294,Z3697⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R Z1729 u2 2) 34),Z2598,Z3881⟩,⟨(R u82 Z1000 82),Z1901,(R (R Z2960 u123 123) u125 125),Z3962⟩⟩,⟨⟨⟨Z244,Z4062,Z244,Z244⟩,Z1242,(R u98 Z2151 98),Z3540⟩,⟨⟨Z548,(R Z4165 u124 124),Z548,Z548⟩,(R (R Z1446 u96 96) u124 124),Z2333,Z3756⟩,⟨Z830,Z1768,Z2656,Z3906⟩,⟨Z1051,(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨Z322,Z4094,Z322,Z322⟩,(R u18 Z1290 18),Z2198,Z3594⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3801⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3924⟩,⟨(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),Z3321,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4116,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1341,Z2231,Z3641⟩,⟨Z658,(R u126 Z1546 126),Z2513,Z3833⟩,⟨Z952,Z1868,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3943⟩,⟨Z1132,(R (R Z2061 u112 112) u120 120),Z3395,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4028,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u31 31) u55 55),Z2067,Z3446⟩,⟨⟨(R u1 Z415 1),(R Z4122 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1364 u31 31) u59 59),Z2241,Z3661⟩,⟨(R Z666 u73 73),(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2541,Z3847⟩,⟨(R Z969 u67 67),Z1880,Z2922,Z3949⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4048 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 (R u32 Z1197 32) 56),(R Z2116 u73 73),Z3498⟩,⟨⟨Z519,Z4143,Z519,Z519⟩,(R u32 Z1401 32),Z2307,Z3719⟩,⟨(R u80 Z752 80),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨Z1023,(R u34 Z1911 34),Z2969,Z3968⟩⟩,⟨⟨⟨Z302,Z4082,Z302,Z302⟩,Z1256,Z2166,Z3560⟩,⟨(R (R Z564 u67 67) u73 73),Z1464,Z2362,Z3763⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R (R Z2699 u120 120) u124 124),Z3911⟩,⟨Z1059,Z1965,(R u128 (R u126 Z3215 126) 128),Z3986⟩⟩,⟨⟨⟨Z334,Z4103,Z334,Z334⟩,(R u18 Z1303 18),(R Z2218 u111 111),Z3613⟩,⟨Z633,Z1500,(R u63 Z2402 63),Z3810⟩,⟨Z917,(R u98 Z1836 98),(R u56 Z2756 56),Z3930⟩,⟨(R u18 Z1089 18),Z2016,Z3327,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1178 u119 119),Z2080,Z3460⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1375,Z2258,Z3670⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨(R u18 Z981 18),Z1887,(R (R Z2935 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1211,(R u34 Z2125 34),Z3517⟩,⟨⟨Z528,(R Z4149 u124 124),Z528,Z528⟩,(R u32 Z1407 32),(R Z2324 u111 111),Z3733⟩,⟨(R u80 Z804 80),Z1746,(R (R Z2645 u119 119) u123 123),Z3898⟩,⟨Z1037,(R u34 Z1922 34),(R u126 Z2997 126),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z309,(R Z4086 u112 112),Z309,Z309⟩,Z1265,Z2177,Z3575⟩,⟨(R Z588 u16 16),(R (R Z1471 u31 31) u61 61),(R u126 Z2374 126),Z3774⟩,⟨(R u18 Z890 18),(R Z1796 u67 67),Z2719,(R Z3916 u124 124)⟩,⟨Z1069,(R Z1983 u55 55),(R u128 (R u126 Z3219 126) 128),Z3993⟩⟩,⟨⟨⟨Z341,Z4107,Z341,Z341⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z640,(R u32 Z1512 32),(R (R Z2459 u16 16) u64 64),Z3823⟩,⟨Z936,(R u98 Z1841 98),(R u126 Z2788 126),Z3934⟩,⟨(R u82 Z1107 82),(R u56 Z2021 56),Z3337,(R Z4013 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4039,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2089,Z3465⟩,⟨⟨(R Z483 u2 2),(R Z4133 u112 112),(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1390 u95 95) u123 123),Z2276,Z3684⟩,⟨Z722,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u18 Z986 18),Z1894,Z2948,Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,(R u34 Z2134 34),Z3536⟩,⟨⟨Z536,(R Z4156 u124 124),Z536,Z536⟩,Z1418,Z2329,Z3745⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),Z1763,(R u56 Z2653 56),Z3902⟩,⟨Z1044,(R u98 Z1942 98),Z3086,Z3976⟩⟩,⟨⟨⟨Z317,Z4091,Z317,Z317⟩,(R Z1285 u73 73),(R Z2194 u59 59),Z3582⟩,⟨Z618,Z1481,(R u63 Z2388 63),Z3792⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3921⟩,⟨Z1074,(R (R Z2005 u111 111) u119 119),Z3317,Z3997⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z4112 u124 124),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u82 Z1325 82),Z2228,Z3633⟩,⟨Z652,(R u126 Z1535 126),Z2499,Z3830⟩,⟨Z941,Z1855,(R u56 Z2875 56),Z3940⟩,⟨(R u82 Z1115 82),(R u56 Z2031 56),Z3384,Z4020⟩⟩⟩,⟨⟨⟨⟨Z194,Z4043,Z194,Z194⟩,(R u32 Z1190 32),Z2102,Z3491⟩,⟨⟨Z512,(R Z4138 u112 112),Z512,Z512⟩,Z1394,(R Z2297 u61 61),Z3704⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1730 98),Z2610,Z3882⟩,⟨(R u82 Z1007 82),Z1903,(R (R Z2961 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨Z247,(R Z4063 u124 124),Z247,Z247⟩,Z1247,(R u98 Z2152 98),Z3542⟩,⟨Z557,Z1447,Z2342,Z3758⟩,⟨(R u18 (R u1 Z833 1) 18),Z1769,(R u56 Z2664 56),Z3907⟩,⟨Z1052,(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨Z323,Z4097,Z323,Z323⟩,(R u18 Z1293 18),Z2200,Z3595⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),(R u63 Z2396 63),Z3803⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3323,Z4002⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4117,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1344,Z2233,Z3642⟩,⟨Z659,(R u32 Z1617 32),Z2525,Z3835⟩,⟨Z961,Z1872,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3944⟩,⟨Z1135,(R (R Z2062 u112 112) u120 120),Z3397,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
