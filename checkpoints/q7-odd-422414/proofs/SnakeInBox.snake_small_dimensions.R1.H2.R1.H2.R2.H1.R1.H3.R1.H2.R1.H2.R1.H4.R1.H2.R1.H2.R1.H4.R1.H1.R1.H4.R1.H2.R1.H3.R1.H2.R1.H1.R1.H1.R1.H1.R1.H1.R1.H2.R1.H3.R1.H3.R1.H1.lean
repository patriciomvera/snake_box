import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2536570 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (lf 58827026554891) (lf 15906611405) (lf 129758144512170)) (node (node (lf 113809185431687) (lf 10469269532) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 102158438002440724053245970) (lf 8389566549)) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (lf 1414163272303001642) (lf 120960977617050) (lf 3490073)) (node (node (lf 123156108116112) (lf 16108003440) (lf 123156108116112) (lf 123156108116112)) (lf 47834057990151) (lf 1013430876934635680) (lf 3359055))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 936862535504150670) (lf 139104127639757)) (node (node (lf 7674638256168252850316) (lf 11677319203) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284424723) (lf 7852433429) (lf 7852597337)) (node (node (lf 120409073868939) (lf 704579) (lf 120409073868939) (lf 120409073868939)) (lf 4094124077) (lf 53332555702301) (lf 3162407)) (node (lf 1417385) (lf 7047028807) (lf 2007269) (lf 3490135))) (node (node (node (lf 1812062219) (lf 95667175669776) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 62128917192721) (lf 1657386792259289136)) (node (node (lf 12013756563) (lf 15435874339) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 12617996333166656897046) (lf 139104597410012)) (node (node (lf 2214780943) (lf 131955220676686) (lf 2214780943) (lf 2214780943)) (lf 103916399599773) (lf 123709890863261) (lf 3408183)) (node (lf 88859811084653856798556166) (lf 58829979623499) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 918828892453707914) (lf 1335320) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768688270) (lf 123709085524113) (lf 1666395090623021106)) (node (node (lf 47832446984211) (lf 123156980039726) (lf 47832446984211) (lf 47832446984211)) (lf 170427993702438) (lf 6510288921) (lf 3449251)) (node (node (lf 270361) (lf 128657491050586) (lf 270361) (lf 270361)) (lf 811075) (lf 1843297) (lf 3506497)) (node (lf 11879653543) (lf 1053955576194228362) (lf 1080992019110461608) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 44535523106831) (lf 68727060930667)) (node (node (lf 783705509597364358) (lf 102265050841116) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849681) (lf 133605361344659) (lf 139104664576213)) (node (node (lf 6107127827) (lf 138550679928886) (lf 6107127827) (lf 6107127827)) (lf 103916399648939) (lf 53332555817045) (lf 3359007)) (node (node (lf 352291) (lf 16913309820) (lf 352291) (lf 352291)) (lf 98531217785703672605851654) (lf 106994141352965631956762658) (lf 3178833))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 1712209) (lf 139104127393965)) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 14295916693) (lf 25233784920)) (node (node (lf 33537319477275) (lf 15435874371) (lf 33537319477275) (lf 33537319477275)) (lf 68723570860085) (lf 123709890978005) (lf 3359023)) (node (lf 1876141) (lf 7047159881) (lf 57731273252903) (lf 3440987))) (node (node (node (lf 5033385995) (lf 113259361976336) (lf 5033385995) (lf 5033385995)) (lf 26941189316623) (lf 132505178595533) (lf 132506789224625)) (node (node (lf 10182981059645553156114) (lf 16107044899) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852236853) (lf 53332287348821) (lf 1139544861982818492)) (node (node (lf 6375530511) (lf 15033172054) (lf 6375530511) (lf 6375530511)) (lf 139100905906333) (lf 8265136760400524181660) (lf 3522871)) (node (lf 127005338443943) (lf 58829979607051) (lf 7584161895) (lf 3342691))) (node (node (node (lf 3154255887) (lf 548888) (lf 3154255887) (lf 3154255887)) (lf 3288719405) (lf 8855378520966094717072) (lf 134706483716307)) (node (node (lf 47832446984199) (lf 128654538260526) (lf 47832446984199) (lf 47832446984199)) (lf 12416639155) (lf 51133398278219) (lf 3383707)) (node (node (lf 794657) (lf 15033213024) (lf 794657) (lf 794657)) (lf 1679561) (lf 12986944728738600517712) (lf 3195205)) (node (lf 12416589993) (lf 5436448843) (lf 59930565173323) (lf 3309933)))) (node (node (node (node (lf 89070240874630) (lf 3424633) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 12322848423588720590862) (lf 68727060930637)) (node (node (lf 82208726765350394861289480) (lf 123155772080156) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1080961229026328720) (lf 1744981) (lf 1135041812513980628)) (node (node (lf 50031738707979) (lf 123157785346106) (lf 50031738707979) (lf 50031738707979)) (lf 846779546229620890) (lf 68725718605909) (lf 3490079)) (node (node (lf 1400995) (lf 138553901154406) (lf 1400995) (lf 1400995)) (lf 127007083520135) (lf 1089999767986790562) (lf 3342673))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 62127843434569) (lf 1974385)) (node (node (lf 5570224147) (lf 13825761358) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 16443482325) (lf 1711436585663037532)) (node (node (lf 121508719730829) (lf 16912449603) (lf 121508719730829) (lf 121508719730829)) (lf 4094074909) (lf 139103053766869) (lf 3506479)) (node (lf 30239724216359) (lf 14564270279) (lf 1612345848116068390) (lf 3342685))) (node (node (node (lf 10403045515) (lf 9664503824) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 114912858284177) (lf 132506722107568)) (node (node (lf 1677910035) (lf 16912449571) (lf 1677910035) (lf 1677910035)) (lf 16443154611) (lf 53332287348761) (lf 3187075)) (node (node (lf 1288081172622131214) (lf 15704342614) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 175925887369248) (lf 6510338127) (lf 3506491)) (node (lf 127005338427527) (lf 120410416455883) (lf 7584161865) (lf 3506535))) (node (node (node (lf 5301723147) (lf 15033171992) (lf 5301723147) (lf 5301723147)) (lf 7583703087) (lf 63227757764691) (lf 16309182643)) (node (node (lf 12215050374) (lf 102266795671606) (lf 12215050374) (lf 12215050374)) (lf 12416630964) (lf 12765570287955625000986) (lf 3375377)) (node (node (lf 2214830097) (lf 131956428636256) (lf 2214830097) (lf 2214830097)) (lf 1876173) (lf 123709890961617) (lf 3342661)) (node (lf 15637749897) (lf 7315529805) (lf 1630362445917470762) (lf 3408241)))) (node (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (lf 129205167022219) (lf 114912858267791) (lf 110016824881924623227781164)) (node (node (lf 114910844690577) (lf 128653330300956) (lf 114910844690577) (lf 114910844690577)) (lf 32439284441139) (lf 6241853525) (lf 1990887)) (node (node (lf 102814874558603) (lf 128655343566906) (lf 102814874558603) (lf 102814874558603)) (lf 846779546229620890) (lf 68725718605853) (lf 3227941)) (node (node (lf 10773348927599370633250) (lf 133057014022256) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 126457260597382) (lf 958565) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 9663873040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 62128917192781) (lf 62129454063665)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 133603213631667) (lf 48934106587159) (lf 139104664527069)) (node (node (lf 8117414155484147122316) (lf 13825253454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389107741) (lf 139103053766813) (lf 3277107)) (node (lf 56628540203047) (lf 15638143177) (lf 15638257831) (lf 3440993))) (node (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 132506252353741) (lf 64329148424243)) (node (node (lf 5838675991) (lf 11677491246) (lf 5838675991) (lf 5838675991)) (lf 16443220149) (lf 53332287332377) (lf 3285391)) (node (node (lf 2214830097) (lf 123159932829786) (lf 2214830097) (lf 2214830097)) (lf 21475229728) (lf 778331) (lf 3375425)) (node (lf 1384489) (lf 120410416439435) (lf 132506789404841) (lf 3342697))) (node (node (node (lf 81605370723237347941498886) (lf 15704342552) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288670225) (lf 50033618214931) (lf 8389566579)) (node (node (lf 1946378259) (lf 119858981978166) (lf 1946378259) (lf 1946378259)) (lf 33539064487979) (lf 121510733439131) (lf 3277077)) (node (node (lf 53328528744465) (lf 15436914790) (lf 53328528744465) (lf 53328528744465)) (lf 47834058006599) (lf 1013430876934635680) (lf 3162443)) (node (lf 58827026571307) (lf 15906480331) (lf 130307900334251) (lf 3506545))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3473779) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 15906480269) (lf 129758144315562)) (node (node (lf 113811198713999) (lf 10940022812) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 102158438020455122562727954) (lf 8389566517)) (node (node (lf 32437539397643) (lf 128655075131446) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001626) (lf 120960977551514) (lf 3522841)) (node (node (lf 15033704604) (lf 16241279077) (lf 15033704604) (lf 15033704604)) (lf 56630151012359) (lf 1859683) (lf 3440975))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 114363102478478) (lf 139104127639725)) (node (node (lf 7674638256168252850312) (lf 11678277678) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878470707) (lf 14564368595) (lf 206715971502168)) (node (node (lf 837755303000948874) (lf 14630469699) (lf 837755303000948874) (lf 837755303000948874)) (lf 4094124061) (lf 68725987057693) (lf 3309863)) (node (lf 1482921) (lf 5973352521) (lf 1892455) (lf 3539287))) (node (node (node (lf 2885804043) (lf 100065222246416) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 101553310987325458780586000) (lf 132507057856721)) (node (node (lf 14161240211) (lf 15436374118) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 12617996333166656798742) (lf 139104597409980)) (node (node (lf 1812127759) (lf 133054732320846) (lf 1812127759) (lf 1812127759)) (lf 139100906021037) (lf 139103322218653) (lf 3424567)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 15503777959) (lf 3162467))) (node (node (node (lf 1171471) (lf 11677319192) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 132505178546321) (lf 16443662563)) (node (node (lf 3691175943) (lf 11677769774) (lf 3691175943) (lf 3691175943)) (lf 170427993702422) (lf 14564360392) (lf 3482023)) (node (node (lf 6509830169) (lf 131956025983066) (lf 6509830169) (lf 6509830169)) (lf 630857) (lf 53332555800657) (lf 3522881)) (node (lf 12416524455) (lf 1053962173263995018) (lf 1049465172316979368) (lf 3539307)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 43435743043599) (lf 62129722712109)) (node (node (lf 927820697673220230) (lf 113260167282716) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030833297) (lf 119860996235410) (lf 139104664576181)) (node (node (lf 3959644171) (lf 113262180548666) (lf 3959644171) (lf 3959644171)) (lf 103916399648923) (lf 53332555817037) (lf 3408159)) (node (node (lf 417827) (lf 128658296356966) (lf 417827) (lf 417827)) (lf 98531217821732469624815622) (lf 106994141370980030466244642) (lf 3211601))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 53331750412365) (lf 8855504637150434525356)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (lf 92487031301390908245950482) (lf 14832836821) (lf 2072701)) (node (node (lf 103914654638235) (lf 15704342595) (lf 103914654638235) (lf 103914654638235)) (lf 33539064438813) (lf 123709890977997) (lf 3408175)) (node (lf 1876149) (lf 5973286921) (lf 56631493189671) (lf 3490139))) (node (node (node (lf 5033517067) (lf 9664380944) (lf 5033517067) (lf 5033517067)) (lf 1360113478899417126) (lf 114912858316945) (lf 132506990739664)) (node (node (lf 117110136283283) (lf 16107462768) (lf 117110136283283) (lf 117110136283283)) (lf 12416622771) (lf 5973401685) (lf 1139544861982818492)) (node (node (lf 1288047087359016974) (lf 827478) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 851282596235411612) (lf 9298154428528259072156) (lf 3359035)) (node (lf 100616656707719) (lf 99739700883462732043010058) (lf 62129454243913) (lf 3359079))) (node (node (node (lf 5301739535) (lf 13825064984) (lf 5301739535) (lf 5301739535)) (lf 3288719401) (lf 8855446076609772716176) (lf 134706483585203)) (node (node (lf 84023517546404981246148614) (lf 131953073193006) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12416639143) (lf 51133398278171) (lf 3326217)) (node (node (lf 18143888220177) (lf 15369764960) (lf 18143888220177) (lf 18143888220177)) (lf 1745097) (lf 12986944728738600517664) (lf 3227973)) (node (lf 11879653513) (lf 6241755211) (lf 59930565173291) (lf 3342701)))) (node (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 12322848423038629232654) (lf 68727060930605)) (node (node (lf 82209907429036952849072136) (lf 10469810204) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1080961229026295952) (lf 5973385299) (lf 1135041812513980596)) (node (node (lf 85232590957988797898440714) (lf 12483076154) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 103366643826858) (lf 51133398294557) (lf 3522847)) (node (node (lf 1466531) (lf 131957099724906) (lf 1466531) (lf 1466531)) (lf 127007486173319) (lf 827491) (lf 3162451))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 62128917192783) (lf 62129722695761)) (node (node (lf 3422773267) (lf 704547) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 16443416725) (lf 1711436585663037500)) (node (node (lf 8117288054694580748428) (lf 13825130574) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8389107765) (lf 121510733455517) (lf 3522863)) (node (lf 56628003282983) (lf 15638012103) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 11476787339) (lf 15369109520) (lf 11476787339) (lf 11476787339)) (lf 97318524510375) (lf 132506252353743) (lf 1990771)) (node (node (lf 30238247673875) (lf 16912769148) (lf 30238247673875) (lf 30238247673875)) (lf 12685090997) (lf 5973401673) (lf 3195139)) (node (node (lf 1288081172219478030) (lf 16107044950) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 21475328048) (lf 794719) (lf 3522875)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 7584161833) (lf 3178857))) (node (node (node (lf 3154239495) (lf 827416) (lf 3154239495) (lf 3154239495)) (lf 62125695688721) (lf 63228026200147) (lf 133605898215603)) (node (node (lf 10330573015638421454868) (lf 12214362166) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12416630952) (lf 12765570287955624935450) (lf 3457297)) (node (node (lf 53328528777233) (lf 133055940280416) (lf 53328528777233) (lf 53328528777233)) (lf 1876181) (lf 123709890896033) (lf 3162439)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 1630362445917274154) (lf 3441009)))) (node (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 6862972516324592599178) (lf 113813078204559) (lf 139104396091627)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610018867) (lf 7852466261) (lf 1990839)) (node (node (lf 120407060603019) (lf 131953878499386) (lf 120407060603019) (lf 120407060603019)) (lf 102816283967642) (lf 68725987057749) (lf 3260709)) (node (node (lf 1384611) (lf 138554572243056) (lf 1384611) (lf 1384611)) (lf 1646665) (lf 1876195) (lf 3408215))) (node (node (node (lf 9740205152083657170950) (lf 85771570872336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906250925) (lf 53331750395921) (lf 1657386792527921232)) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (lf 133603213598867) (lf 48934106488855) (lf 139104664527037)) (node (node (lf 8117414157133615890572) (lf 15369617486) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3309875)) (node (lf 56628003266567) (lf 1663051) (lf 128108608413863) (lf 3473761))) (node (node (node (lf 13624500363) (lf 133050571571216) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 123709085556881) (lf 1666395641519816786)) (node (node (lf 47832447000599) (lf 113261375242286) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 5973385241) (lf 3293443)) (node (node (lf 270365) (lf 14630559834) (lf 270365) (lf 270365)) (lf 581699) (lf 6376054863) (lf 3408193)) (node (lf 3288670247) (lf 129206509461643) (lf 128108608430249) (lf 3359083))) (node (node (node (lf 96216999387275) (lf 16107044888) (lf 96216999387275) (lf 96216999387275)) (lf 7583703081) (lf 63227757748243) (lf 7852679253)) (node (node (lf 1946378251) (lf 123157516910646) (lf 1946378251) (lf 1946378251)) (lf 33539064487963) (lf 121510733373595) (lf 3162391)) (node (node (lf 6509830169) (lf 15704342629) (lf 6509830169) (lf 6509830169)) (lf 56630151028807) (lf 123709823844512) (lf 3244363)) (node (lf 58827831877675) (lf 13758980237) (lf 130307900137643) (lf 3539313))))) (node (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 1695823) (lf 129207784521898)) (node (node (lf 113811198697611) (lf 95667980976156) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 133605361361107) (lf 7852433461)) (node (node (lf 50031738724379) (lf 131953610063926) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272302936090) (lf 120410617757850) (lf 3244315)) (node (node (lf 1335331) (lf 16242221170) (lf 1335331) (lf 1335331)) (lf 56630687883271) (lf 63229100089443) (lf 3457359))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 114363102445710) (lf 139104396091597)) (node (node (lf 7674638256168252833928) (lf 12214255651) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610002451) (lf 14832804051) (lf 25233883240)) (node (node (lf 981870491076804746) (lf 15033172035) (lf 981870491076804746) (lf 981870491076804746)) (lf 8389107771) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 1876137) (lf 7047094345) (lf 57731273482311) (lf 3359067))) (node (node (node (lf 5033287691) (lf 102264245534736) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 101553901283135817486237712) (lf 132507057856689)) (node (node (lf 14161436819) (lf 15704342563) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 12617996332616565440534) (lf 139104597278908)) (node (node (lf 6375563287) (lf 138552290541646) (lf 6375563287) (lf 6375563287)) (lf 139100906021021) (lf 139103053717661) (lf 3473719)) (node (lf 100617059377319) (lf 50033081278475) (lf 1044962122311188646) (lf 3228003))) (node (node (node (lf 1140973579) (lf 12214255640) (lf 1140973579) (lf 1140973579)) (lf 96218677297294) (lf 132506252353681) (lf 16443662547)) (node (node (lf 5838659591) (lf 15369355310) (lf 5838659591) (lf 5838659591)) (lf 170427993604118) (lf 1794139) (lf 3514795)) (node (node (lf 270353) (lf 133055537627226) (lf 270353) (lf 270353)) (lf 696397) (lf 53332555800609) (lf 3547567)) (node (lf 11342766217) (lf 1053962173398212746) (lf 1080992018976014504) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 12322848423588720623686) (lf 68726792478797)) (node (node (lf 1187857) (lf 10469687324) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 133055135768722) (lf 134706483601589)) (node (node (lf 6107127819) (lf 12482953274) (lf 6107127819) (lf 6107127819)) (lf 103916399583387) (lf 68725987057755) (lf 3440927)) (node (node (lf 811043) (lf 131956831289446) (lf 811043) (lf 811043)) (lf 127007486189767) (lf 1053968771944571042) (lf 3244369))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 62127843434573) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 1335363) (lf 1812127763) (lf 1812127763)) (lf 92487031319405306755432466) (lf 16443449557) (lf 68727329366109)) (node (node (lf 121506840682651) (lf 16107044931) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860077) (lf 139103322218715) (lf 3440943)) (node (lf 1026919682631073954) (lf 7047028745) (lf 1612345848116297798) (lf 3539291))) (node (node (node (lf 10403029131) (lf 119856431841296) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 123709085573321) (lf 132506990739632)) (node (node (lf 116560313360530) (lf 16241279011) (lf 116560313360530) (lf 116560313360530)) (lf 12685058227) (lf 53332287348809) (lf 3129438)) (node (node (lf 1288081172622163990) (lf 1876054) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 1135011022027194524) (lf 6510338139) (lf 3391803)) (node (lf 100617059360903) (lf 99740291179273090748661770) (lf 7047274569) (lf 3424615))) (node (node (node (lf 43433863553039) (lf 704536) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688745) (lf 1728595) (lf 16309313747)) (node (node (lf 10134634630) (lf 133052584837166) (lf 10134634630) (lf 10134634630)) (lf 12282388647) (lf 51133398212635) (lf 3162383)) (node (node (lf 2214830105) (lf 126458870415456) (lf 2214830105) (lf 2214830105)) (lf 1876169) (lf 12986944728738600452128) (lf 3260741)) (node (lf 15637815465) (lf 7315497035) (lf 58830516477995) (lf 3285391)))) (node (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 114912858300615) (lf 110016382146554406048989228)) (node (node (lf 97317584773263) (lf 15369207836) (lf 97317584773263) (lf 97317584773263)) (lf 1080961228892078224) (lf 6241820755) (lf 1103514964915290292)) (node (node (lf 102814874558611) (lf 15369453626) (lf 102814874558611) (lf 102814874558611)) (lf 103366643826842) (lf 68725718605901) (lf 3178789)) (node (node (lf 1859747) (lf 133056611369066) (lf 1859747) (lf 1859747)) (lf 113263121064070) (lf 860261) (lf 3293523))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 53331750412305) (lf 62129722695729)) (node (node (lf 5570256915) (lf 1335382) (lf 5570256915) (lf 5570256915)) (lf 133602810945683) (lf 9003002018649834406036) (lf 1711436585662906428)) (node (node (lf 8117414157133615939732) (lf 119860592590926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094009373) (lf 139103053766861) (lf 3211569)) (node (lf 56628540153895) (lf 14564335817) (lf 128108608643239) (lf 3375457))) (node (node (node (lf 13624270987) (lf 126453501706256) (lf 13624270987) (lf 13624270987)) (lf 97318524510351) (lf 123709085573265) (lf 64329148555347)) (node (node (lf 1677910023) (lf 100067235512366) (lf 1677910023) (lf 1677910023)) (lf 16443187381) (lf 5973401625) (lf 3227907)) (node (node (lf 1318945) (lf 16241279062) (lf 1318945) (lf 1318945)) (lf 21475328032) (lf 6376087639) (lf 3277117)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 108807456308923179341512744) (lf 3211625))) (node (node (node (lf 5301723143) (lf 1875992) (lf 5301723143) (lf 5301723143)) (lf 3288702993) (lf 63227623530515) (lf 1099011914909499570)) (node (node (lf 10330573015638421454856) (lf 113261912113206) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12416614568) (lf 12765570287405265141786) (lf 3490065)) (node (node (lf 6509830173) (lf 138553498501216) (lf 6509830173) (lf 6509830173)) (lf 125358554317000) (lf 123709622460577) (lf 3211591)) (node (lf 1400875) (lf 14027432139) (lf 1630361895557480490) (lf 3457393)))) (node (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 8633859947400709554314) (lf 114363102478534) (lf 132507057873101)) (node (node (lf 7674566190327676371080) (lf 133051376877596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225878454323) (lf 7852499029) (lf 1892535)) (node (node (lf 120409073885339) (lf 133053390143546) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 53332555767837) (lf 3309861)) (node (node (lf 1417379) (lf 138554706460786) (lf 1417379) (lf 1417379)) (lf 5436416071) (lf 1908965) (lf 3424599))) (node (node (node (lf 1138699) (lf 9663963152) (lf 1138699) (lf 1138699)) (lf 12684992653) (lf 62128917192777) (lf 1657386792527921200)) (node (node (lf 10403111059) (lf 15033720928) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 47834326425623) (lf 139104664395965)) (node (node (lf 2214813719) (lf 126457662455886) (lf 2214813719) (lf 2214813719)) (lf 103916399665309) (lf 123709890928797) (lf 3326259)) (node (lf 56628540137479) (lf 50033081294923) (lf 15504007367) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 138548129792016) (lf 95118293082253) (lf 95118293082253)) (lf 96768768688294) (lf 132505178579089) (lf 1666395641519816754)) (node (node (lf 3691175955) (lf 11677646894) (lf 3691175955) (lf 3691175955)) (lf 1499191) (lf 6510288969) (lf 3326211)) (node (node (lf 6509830173) (lf 15369715802) (lf 6509830173) (lf 6509830173)) (lf 614467) (lf 778327) (lf 3440961)) (node (lf 3288670217) (lf 129207314768011) (lf 132506789159081) (lf 3391851))) (node (node (node (lf 113809185431691) (lf 16241279000) (lf 113809185431691) (lf 113809185431691)) (lf 7583703057) (lf 63228026183699) (lf 7852679221)) (node (node (lf 3959660571) (lf 12214640694) (lf 3959660571) (lf 3959660571)) (lf 33539064422427) (lf 120410684874907) (lf 3211543)) (node (node (lf 123705863938193) (lf 15705350250) (lf 123705863938193) (lf 123705863938193)) (lf 56630687899719) (lf 123709823778976) (lf 3293515)) (node (lf 32438747488267) (lf 14832771277) (lf 129207851638955) (lf 3359091))))) (node (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 44535523139599) (lf 1941613)) (node (node (lf 113811198697607) (lf 100066027552796) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 120410819158163) (lf 112434676543674628493180980)) (node (node (lf 3959644179) (lf 133053121708086) (lf 3959644179) (lf 3959644179)) (lf 1414162721943142426) (lf 1810525) (lf 3293467)) (node (node (lf 319523) (lf 16912449637) (lf 319523) (lf 319523)) (lf 98530627489893313900199942) (lf 106993846205060452603936802) (lf 3490127))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 113813011087502) (lf 139104396091565)) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (lf 63225878437907) (lf 16443416787) (lf 25233883224)) (node (node (lf 1286173) (lf 1876035) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 105181121517887267174711324) (lf 3309867)) (node (lf 1482925) (lf 5436416009) (lf 57731273482279) (lf 3391835))) (node (node (node (lf 2885902347) (lf 9664225296) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 123709085573325) (lf 132507057660081)) (node (node (lf 7748434236364146507923) (lf 15704809578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074901) (lf 1777753) (lf 139104060407996)) (node (node (lf 6375563279) (lf 14630469718) (lf 6375563279) (lf 6375563279)) (lf 139100905971869) (lf 139103053652125) (lf 3506487)) (node (lf 96218610196615) (lf 58829174300683) (lf 1908841) (lf 3309923))) (node (node (node (lf 1140973575) (lf 12482723864) (lf 1140973575) (lf 1140973575)) (lf 1450033) (lf 8265082710607389065360) (lf 16443662515)) (node (node (lf 5838921751) (lf 126455514972206) (lf 5838921751) (lf 5838921751)) (lf 1396146124410372118) (lf 52233044189267) (lf 3547567)) (node (node (lf 6509830161) (lf 138553095848026) (lf 6509830161) (lf 6509830161)) (lf 11953940565911115726914) (lf 53332555735073) (lf 3178821)) (node (lf 15637749927) (lf 1679437) (lf 1925227) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 12322848423588720623630) (lf 68726792478765)) (node (node (lf 44533509398543) (lf 119857237147676) (lf 44533509398543) (lf 44533509398543)) (lf 797232803100295312) (lf 133055538421906) (lf 139104664330421)) (node (node (lf 6107389979) (lf 119859250413626) (lf 6107389979) (lf 6107389979)) (lf 102816351084699) (lf 53332555816989) (lf 3473695)) (node (node (lf 1368227) (lf 133056342933606) (lf 1368227) (lf 1368227)) (lf 113812943986823) (lf 1089997568963535010) (lf 3260753))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 53331750412361) (lf 9298240007367613317292)) (node (node (lf 3422740499) (lf 13825064995) (lf 3422740499) (lf 3422740499)) (lf 102816619602099) (lf 14564368533) (lf 68727329366077)) (node (node (lf 121508719763613) (lf 16241279043) (lf 121508719763613) (lf 121508719763613)) (lf 68723570860061) (lf 123709890977949) (lf 3457327)) (node (lf 1368103) (lf 14027399367) (lf 1612345848116297766) (lf 3244381))) (node (node (node (lf 13624254603) (lf 123154966773776) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 132505178595529) (lf 132506990543024)) (node (node (lf 1237015) (lf 16241680498) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 6510288983) (lf 3162371)) (node (node (lf 1288081172622163982) (lf 15435874390) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 4094042145) (lf 6510338135) (lf 3440955)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 7047274537) (lf 3457383))) (node (node (node (lf 3154239499) (lf 14630469656) (lf 3154239499) (lf 3154239499)) (lf 3288719377) (lf 50033618231379) (lf 16309313715)) (node (node (lf 12215050386) (lf 138550143057966) (lf 12215050386) (lf 12215050386)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3244303)) (node (node (lf 53328528777241) (lf 128657893703776) (lf 53328528777241) (lf 53328528777241)) (lf 1745101) (lf 12986944728738332016672) (lf 3293509)) (node (lf 15637881001) (lf 6241787981) (lf 1630362445917470794) (lf 3375473)))) (node (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (lf 129204361715851) (lf 114912858300559) (lf 110016824868412175078228012)) (node (node (lf 114910844559501) (lf 126454307012636) (lf 114910844559501) (lf 114910844559501)) (lf 1466419) (lf 7852433491) (lf 1135041811574325428)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 51133398229021) (lf 3195173)) (node (node (lf 368681) (lf 138554169589866) (lf 368681) (lf 368681)) (lf 1035941177416278150) (lf 893029) (lf 3342675))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 62127843434513) (lf 62129722499121)) (node (node (lf 5570453523) (lf 14630469667) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 48934106587207) (lf 1711436585126035516)) (node (node (lf 8117414157133615939724) (lf 123159127523406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8389107757) (lf 121510733389981) (lf 3162419)) (node (lf 30239724199943) (lf 15638077641) (lf 15638257863) (lf 3408225))) (node (node (node (lf 11476885643) (lf 128652524994576) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 132505178595473) (lf 64329148555315)) (node (node (lf 3691192343) (lf 102266258800686) (lf 3691192343) (lf 3691192343)) (lf 12685058197) (lf 6510288981) (lf 3260675)) (node (node (lf 2214830105) (lf 16912449622) (lf 2214830105) (lf 2214830105)) (lf 175925887369248) (lf 6376087631) (lf 3350935)) (node (lf 8486322021408760414342) (lf 129207314800843) (lf 132506789404873) (lf 3309929))) (node (node (node (lf 5301985295) (lf 15435874328) (lf 5301985295) (lf 5301985295)) (lf 7583703085) (lf 63228026216531) (lf 2007157)) (node (node (lf 1269787) (lf 12214517814) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 121510733439179) (lf 3178773)) (node (node (lf 2214797329) (lf 15435874405) (lf 2214797329) (lf 2214797329)) (lf 1630279) (lf 123709823844560) (lf 3342663)) (node (lf 32438747504683) (lf 14832738507) (lf 130307900334283) (lf 3482023)))) (node (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (lf 8633913990596238000266) (lf 936862535504150670) (lf 132507057873069)) (node (node (lf 7674638247921714299016) (lf 138548935098396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225475784723) (lf 6241820693) (lf 16242229430)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 68725987057741) (lf 3326245)) (node (lf 1482915) (lf 5973286983) (lf 1941733) (lf 3473751))) (node (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (lf 15906349229) (lf 53331750363153) (lf 1657386792527724592)) (node (node (lf 14161207443) (lf 1876003) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 12617996333166656897094) (lf 139104127525053)) (node (node (lf 2214813711) (lf 128656685744206) (lf 2214813711) (lf 2214813711)) (lf 139100906021045) (lf 139103322218701) (lf 3359031)) (node (lf 88858040197222780681601030) (lf 58829174317131) (lf 15504007335) (lf 3514795))) (node (node (node (lf 918828891648401546) (lf 10469212184) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 132506252353737) (lf 1666395641519685682)) (node (node (lf 5838659603) (lf 119858445107246) (lf 5838659603) (lf 5838659603)) (lf 1396146124410372118) (lf 53332287234073) (lf 3350935)) (node (node (lf 2214797329) (lf 126458467762266) (lf 2214797329) (lf 2214797329)) (lf 680003) (lf 778319) (lf 3473729)) (node (lf 7046832169) (lf 981897982156300426) (lf 1080992019110461640) (lf 3441003))) (node (node (node (lf 96216999387271) (lf 16912449560) (lf 96216999387271) (lf 96216999387271)) (lf 91882494582086001678942224) (lf 102157552558725185994768402) (lf 68727329415253)) (node (node (lf 6107144219) (lf 15369420854) (lf 6107144219) (lf 6107144219)) (lf 32439015923739) (lf 120960977617098) (lf 3375385)) (node (node (lf 10805805200) (lf 16107044965) (lf 10805805200) (lf 10805805200)) (lf 56630687948871) (lf 123709555343520) (lf 3342667)) (node (lf 58827831894059) (lf 15906513101) (lf 129758144512202) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21024cfc5970c2d 0x10324d0c27d04e2 0x16b24d1c4330aa2 0x16ba4d2c35b06c2) (w 0xdd24d3c187031a 0xebc21149a9876a 0x268432049ab884e 0x26be41687ca935b)) (q (w 0x1d64384c82d0e11 0x26ce409872c9363 0x21da4dac5c912d9 0x20b43ac49b789c2) (w 0x25c4270887a9373 0x26f6087814c9377 0xd643b1c6e70ec5 0x26de4db896c937f))) (q (q (w 0x1c441ac86e50ec1 0x270e07b83149383 0x1d744e2c8131021 0x27261ac86a5138f) (w 0x20444e5c8130fe5 0x273e13e8358939b 0x1ca24e8c10f1221 0x204c3dc49d3905a)) (q (w 0x1a9c4eac56f1022 0x27662a9856e93af 0x172435149db82d2 0x277e38487b493bb) (w 0x2786374882b0d99 0x1a9a4f1c82d1019 0x20aa4f2c6e11022 0x27a63da89e7905a)))) (q (q (q (w 0x27b62b789eb8d9a 0x1d2a4f7c9af1019 0x110442a474b905a 0x1b8c3e749f1931a) (w 0x20324fac5b313e7 0x27de36689e793ce 0x203435249f993ba 0x1ca64dc872893f7)) (q (w 0x21b24fec9e30e7d 0xf5c27f49ff89c2 0x26a61fa89a89403 0x20b43f74a03884a) (w 0x1b34320882b140b 0x112c2288374940f 0x282e37387129413 0x185c3b5880b0fcd))) (q (q (w 0x1efc37a461786ce 0x283610a82648deb 0x21c2507c1f5062d 0xae41894a1189aa) (w 0x285613883589427 0x285e4b1850f1135 0x1b9450cc8350d99 0x1fdc3874a1b8e22)) (q (w 0xddc2134a1d8e5e 0x2886191889a943f 0x223a511c3770849 0x53a512c3550646) (w 0x28a60b48a27821e 0x26b2501ca03084d 0x7fc12649ad8b92 0x5a40b2884e9457))))) (q (q (q (q (w 0x28be3ac8358945b 0x28c60c982bb0021 0x1cda519c4550849 0xaac38a87379036) (w 0xc941a942ab8332 0x1a0c19486b2946b 0x18ec50287ca946f 0x1aa44e6863c8f97)) (q (w 0x28ee30485c91473 0xebc1cb844906e9 0x270e18e89c2872f 0x28f60b180d702a1) (w 0x28fe11882350d85 0x192a520c74b0eb1 0x128c4d44a438c36 0x140c280857b0afa))) (q (q (w 0x291e405876a948b 0x149629283670f5e 0x1eda524c61b0bfd 0x15fa3dbc8211046) (w 0xd1418a4a4b88a6 0x293e45a8010949b 0x1d84528c7bf0f79 0x29563fb878494a7)) (q (w 0x1e1a52bc45f0afd 0x1cc63988a598f7e 0x15b2370c6e10e85 0x208c3ad4a5b93be) (w 0x297e1ab8a5d9042 0x298608b811b0021 0x1ed4531c82d0f49 0x1d46372875094cb)))) (q (q (q (w 0x1c2c533c8230e99 0x1d463a887aa94d3 0x29ae4558a61121d 0x46445cc8b90021) (w 0x29ae535811d022a 0x42536c8d30021 0x22ac00848bd917a 0xd9c36f87709157)) (q (w 0x11341ba4a6f8e3e 0x15fc29f853b14e3 0x14ac5384a738af6 0x29d641886cc94e3) (w 0x29de29f853b06e9 0x29e629a83d10a05 0x1cba53dca5306ad 0x1d7c1278a7d8dc6))) (q (q (w 0x2a06223837494ff 0x24ca541c55d12ad 0x1cfa542c55f0aba 0x271c353473f905a) (w 0x2a2639f8758950f 0x1b943a34a8b85ca 0x2a3e38882e5151b 0x2a462cf85a10d81)) (q (w 0x1c34549c8130f39 0x1e6254bc4c3152b 0x2a6e4068a99905a 0x1c3254ec6a70986) (w 0x229c0084a9f8dc2 0x1cbc3fb8832914f 0x2a86127872f8d9a 0x93c399c6e70e65)))))) (q (q (q (q (q (w 0x130c54987829547 0x2a9e29a8374954b 0x23ec554c4cf11ed 0x2ab654c87b49557) (w 0x1c42557c8231041 0x1b6439c46e58dca 0x6b236cc71b055a 0xd9a388c94d116a)) (q (w 0x168436148b58ece 0x234c0d64ab18b3e 0x1b7c38f48d39312 0x15c18946df8332) (w 0x2ace10a825c8e3f 0x1d0255ac2150c05 0x20b43c04ab794ce 0x2aee41187a69573))) (q (q (w 0x26cc3a1479b8f36 0x26ce2eb8a768e87 0x22255ec55d11b9 0x2afe212841d00aa) (w 0x236a560c55d1299 0x15644a34ac38abe 0xf6427f4ac58aba 0x2b260e78264958f)) (q (w 0x263c565c47712bd 0xc94191889e959b 0xd5c4dc882a959f 0xc8c44b49b98d9a) (w 0xc8c48e4ad1922e 0xce44774ad3913a 0x17242d84ad5910a 0x2b664e0815095af)))) (q (q (q (w 0x4256dc8a30021 0x154c4a448b19162 0x16144b74add8aba 0x224407f895895bf) (w 0x214109826095c3 0xe5e1cb865095c7 0x178a0eac18f03a9 0x2b96327864d076e)) (q (w 0x2b9e48b80fd112d 0x54241ac7bf1069 0xabc1894ae99436 0xed41dc865095d7) (w 0x2bbe37187f495db 0x2562578c4cf11b9 0x2bce44889750a32 0x2bd6118823f0c05))) (q (q (w 0x203457bc82d0fb5 0x2bee4e686a895f3 0xe4c2124afd8c76 0xbcc0d182f095ff) (w 0xbce137835885e3 0x29fe1378a7f06b1 0x2002580c4150c95 0x1d3e3a788019026)) (q (w 0x109421383f507c5 0x1f6e50287da9607 0x1a92502c5f10c7a 0x20b43fe4b0595f2) (w 0x19341ff862c8ffb 0x2c1e0d281ef0ca2 0x140428283f707c1 0x2c2e0f4828e9613))))) (q (q (q (q (w 0x2c3635a8a5d06a9 0x1fba53fc1b914fd 0x208c3a04b0f8ffa 0x20343544b118ffe) (w 0x2c5621484249627 0x255258bc59f0c59 0x2c6e4a78b198d32 0x2bf630485c915f9)) (q (w 0x2c7616582d30629 0xc0a58fcaaf101d 0x2c8615183551482 0x942591c17b10d9) (w 0x8c410e4b258e86 0x1b3a593c3150636 0xc38a8b299036 0x7e41008b2b8332))) (q (q (w 0x80633d86a683f3 0x1ffa596c4e10d4d 0x2c4417147ff9046 0x7fc1284b118cba) (w 0x2cc634d8954965f 0x1ca41ab4b3391ee 0x1b3c0014b35849a 0xebc1cc46cf8da2)) (q (w 0x2cde01a84248da3 0x1aa259cc6790cbd 0x108a4fec2e513fa 0x87a368c4270da2) (w 0x2c042e24b3b845e 0x99459d82629603 0x63c0c882649677 0x29041824b3b9676)))) (q (q (q (w 0xb92520c32506aa 0x99c1ac4b3d8372 0x2d062278374967f 0x1d4a5a1c1b904a1) (w 0x19e435a46e78dce 0x2d160dc85b28ea7 0x2d1e0ca859b0b1d 0x2d2602b80590c09)) (q (w 0x18125a5c3d7084d 0x2c4a5a6c05300aa 0x17243544b4f8b92 0x2d4e30d860096a3) (w 0x1b02371c6e30ebd 0x7d41324b558cee 0x8541304b57835e 0x1b8e37187f496b3))) (q (q (w 0x2d7631f8b5b86b2 0x19dc5afc31d0d89 0x2d8e30d86c096c3 0x163a5b2c6bf0bfd) (w 0x196a2c7c69b0d3a 0x14c45534b678d42 0x1a525b4c4ff154f 0x2a241714b6b895a)) (q (w 0x2d525b7c35516db 0x2dc632d8b558c0e 0x14025b9c55311c1 0x2adc1804b75823e) (w 0x1f863fb87e0956f 0x2dde36382d90d81 0x2de611a823b04c1 0x2dee118823704c1))))))) (q (q (q (q (q (q (w 0x9825becb790d8e 0x15c1324b7f83c2 0x2e0e15183029703 0x13fa3eec8230fb9) (w 0x12325c2c531090a 0x113c2124b87894e 0x2e2e2c285f49713 0xc025c6c6070d8d)) (q (w 0x6bc2e24b8f8dce 0x2e4e13386509723 0x1e4a5cac4b10d8d 0x2e5e3b387939036) (w 0x1de25ccc36708fe 0x36c43847799036 0x2e7633c89449737 0x15fc538c52914e1))) (q (q (w 0x114c2bb4b9f8af6 0x2e8e1eb85049743 0x2c9e18d8191164d 0x2e96475826f10b1) (w 0x2e925d3c4d50d51 0x2e925d4c24304e2 0x182435b4ba59342 0x2eb6304863e9757)) (q (w 0xdd25d7c8130f99 0x14ac27f4bb18a56 0xbc01b841e9767 0x1a9c4f18780883f) (w 0x2ed61fb850093c7 0x178a5dbc1a70529 0x2ee6325864f03da 0x92a5ddc4ad06e9)))) (q (q (q (w 0x12941ba4bbd8e86 0x2f062948bb0977f 0x1a9a551caa31031 0x6841484bc389aa) (w 0xa5c18d42918526 0x2f165b885ee8527 0x1a925e3c73f0fdd 0x1f842f94bc98cee)) (q (w 0x2a062268a809797 0x2d425e6c4530839 0x42551c1b91546 0x207c35b486190c2) (w 0x2ca43b346e98dd2 0x2caa594c3670006 0x1a5a5e7c2990542 0x4235ec6bd05b2))) (q (q (w 0x117c1ba419b8336 0x15fc1fe857a97a3 0xda41b784e317a7 0x2f5e15c831a97ab) (w 0x15ea537ca6f0331 0x1b025ecc57d076a 0x6e44a74bdb895a 0x2f7e373830297bb)) (q (w 0x2f8646e855511bd 0x15aa2c6c59b0b19 0x11042b74a7b94f6 0x1fe63df87f897c7) (w 0x1b125f2c3d70839 0x2a241ac4be78a5a 0x1a44214be985c6 0x23ba5f6c8d517d7))))) (q (q (q (q (w 0x1b640cc4bef8d8a 0x2fc63ac83548db3 0x2fce0a689df0ad5 0x48a5dacbb50a09) (w 0x5325fac0c10616 0x2d1a5fbc55d01b2 0x208c38545c18b82 0x1b344f386a697f3)) (q (w 0x15aa5fec67917f7 0x2aec4174bff93d6 0x300e36684ef1803 0x2ca2602c54d0a1a) (w 0x2fc2603c3bd078a 0xf825f8c15b0672 0x302628084ff00b2 0x302e1718a9f02a1))) (q (q (w 0x1a52606c33906a9 0xd52607c2d10cd6 0x10043164a87950e 0x17d417f86608c5b) (w 0x13bc37487a49823 0x1e962fe831a8dd3 0x1e9a609c6090bdd 0x13cc4de8bf997f2)) (q (w 0x291c3c64c15821e 0x2ca2221c44306ce 0x1b323c6c47908de 0x305e3fb8a479066) (w 0x171c32847cf8f9e 0xd6435482671833 0x2f4622c8bd09837 0x30761e180ff09e5)))) (q (q (q (w 0x1944325823b0c59 0xb4416c8312983f 0x308e4ef856e9843 0x1aa2612c0fd0299) (w 0x27562e484e113aa 0x309e41c815910bd 0x992614c50d09e5 0xbc55f4b7f96fe)) (q (w 0x1442114c2b884a 0x29942b54c2d80b2 0x1d5c3bf4c2f89e2 0x1dfe00183cd0dba) (w 0x218a3fcc7f90f79 0x2a343d04c3182c6 0x30ce18a88d6951b 0xb8a61ac31d062d))) (q (q (w 0x30e60a68c37953e 0x218a61dc61b11dd 0x30ec4754c3d81b6 0x130454a81509877) (w 0x308e611814c987f 0x532620c4330c75 0x15ba54bc0e7152e 0x286c0a64c43885e)) (q (w 0x311e0f081d4988b 0x16b2624c15d1109 0x1b32625c7c70b16 0x313e4118c4d905e) (w 0x314e3598c519042 0x146418e81391109 0x1e8262ac6b10d66 0x130c41ac6cd106a)))))) (q (q (q (q (q (w 0x316650d89bc98af 0x86a62dc52317fd 0x235a62eca31046a 0xd144424c5f98b2) (w 0x143428788ef18c3 0x2fbe2868bef18c7 0x218a632c50d17fd 0x141c5f74c6781b2)) (q (w 0x31a66188bfe97df 0x31ae4108823105d 0x1434636cc510d61 0x1dc63b8836698df) (w 0x15bc28684331875 0x31242b54c3b8ad6 0x218a624c5070a66 0x160c3024c7189aa))) (q (q (w 0x17243e785ac98e7 0x2cb443147cf91d6 0x1ac44108823101e 0x31ca407c6070a1a) (w 0x10a42bb4821846a 0x16b44f786a898e7 0x27be47388eb0b92 0x16b252eca5d0d6d)) (q (w 0x1efc41347cb8f96 0x31d63db86b0904f 0x1a24477850d0ad2 0x14c62e4c778cee) (w 0x317a62ec66f0c0a 0x2240b380510636 0x13ac2b44c5f9082 0x1e7c3dd81530982)))) (q (q (q (w 0x18ec3fa87f70e1e 0x317c22b88eb0b92 0x18c473860701ce 0x317433a85f90852) (w 0x2bc463b869b11aa 0x109c46e86071146 0x1e7e1cc841d0852 0x198c31782350c09)) (q (w 0x1aa23ddc36f0d12 0x1fd43fb881518e2 0x23ac2e48c5d8c76 0x10a43cf88e1179a) (w 0x23745f08399083a 0x1e7e46f88e70c0e 0x1f2a62fc4d110c5 0x1e8263bc5c90866))) (q (q (w 0x39c62b4c798f7e 0x1b3463586b698af 0xdfc2ab8c5698d7 0xaf4005821a98f7) (w 0x29dc36282cd0612 0x19d430282350c5e 0x31f42c189ee98fb 0x31f61b788e51146)) (q (w 0x1e7c46d8c7b11b9 0x1a6c46a88e711be 0xc1c37388368f3f 0x31c43cf4c7b8d9a) (w 0x277c0a6479f91ba 0x235457880e71892 0x2dcc0ae88dd0d36 0x2984294888511c2))))) (q (q (q (q (w 0x1e7c28284ff01ee 0x19dc407479f9146 0x18ea407c68911de 0x23ac2e489dd139a) (w 0x209c62a49cd91ce 0x10345a4804f0f0e 0x114c46d83df06fe 0x23842bb8429139a)) (q (w 0x239c1b78607101e 0x237c46e85f70776 0x12cc256867717c2 0x31c434488ef0962) (w 0xdfc62b478791ba 0x1d224e6c8db104f 0xb8c41b87498eca 0x298606d89df8d9a))) (q (q (w 0x312646a8b7390c6 0x312262ac4290c75 0xa5c5f088dd0d36 0x17dc3c38c7f8cea) (w 0x31c462b4c818f3e 0xdfc56188dd1907 0x237464083d711b6 0x239c3cf869b11aa)) (q (w 0x32060bd8bfe8f3f 0x321621180310839 0x10a4643c9eb0ad1 0x1f2a645cc851913) (w 0x11ac040842706ee 0x11ae2e48c850852 0x11ac46d837f18ed 0x236a235c8e111d6)))) (q (q (q (w 0x203c46f47cb990a 0x135406d8a9c901f 0x2e8446d837f10c6 0x2f843dd880f11c2) (w 0x235447388e50f0e 0x12b433b88dd0d36 0x2bc462b47878962 0x1eee47388dd06fe)) (q (w 0x103426a80db1549 0x23842bb842910c6 0x236c561837f0f76 0x1e1c27f83bb07ae) (w 0x235447384ad0962 0x15a23c3c8dd0d36 0x1f2a3ddc63b0ff2 0x2fbc3dd84290866))) (q (q (w 0x160c30282350436 0x228c475846b0b92 0x238400288e70c0e 0x239c64589cc8f97) (w 0x23bc286869b11aa 0x2f8457887cb0c36 0xdbc3cf88dd0f0e 0x2dca3e5c8df11c2)) (q (w 0x203e33a87f9852e 0x1a6c46a87cb0bee 0x1f2e5f0878711ba 0x18ec3facc170fe9) (w 0x236c6428429153b 0x23ac63e85c906fe 0x237434d88e70c0e 0x1f2c5f0879f0f0e)))))))) (q (q (q (q (q (q (q (w 0x2dce2298c84954b 0x237434d882711a9 0x239c5528b7311b6 0x31c43e58be10f3e) (w 0x17dc63f47cb91ba 0x18ba3e5c7870f96 0x181c472846b1042 0xc3c10d446b91ce)) (q (w 0x235a410c66f0c0a 0x31ac18e832f0626 0x187c41086750bf2 0x23bc4428add08d6) (w 0x2e1428385330a52 0x181c451850509fe 0x1e1c46e800506de 0x15f2235c7cb0f3e))) (q (q (w 0x23723cfc42902aa 0x2b0c3fc48219892 0x11ac2fb83d70cea 0x235446e87870f96) (w 0xe62235c6990d36 0x1eea2fbc41d190a 0x1e1e2868af10866 0x23843ddc4e30aed)) (q (w 0x237c46d85c90f0e 0x239c27f8be10bee 0xffc20083f90c0e 0x1884477861d11d6) (w 0x1a64472846b06ea 0x4a409a888488d7 0x1e1e0aa831d01ee 0x1ea461d86b709e2)))) (q (q (q (w 0x20b440987b5103e 0xdfc25f87990f3a 0x39c0a647cb91b6 0x10041ff85768ff3) (w 0x2a964fb86a89147 0xd9c3e1881b0ecd 0x16b421886810b16 0x20343e8863b13ba)) (q (w 0x1e8441687bf0fde 0xdfc2e484bf0f32 0x1dbc3d988068ecf 0x16b23d0c3670d0e) (w 0x272c31d48078b92 0x1d9c25f842d0f3a 0x1d9e63885c906fe 0xd9a4e5c835097d))) (q (q (w 0x10cc643476b8ed6 0x1d36627874c970b 0xbc2124c17860a 0x236c56187669877) (w 0x18841ff85f711de 0x238c45088d907f2 0x237447386070bce 0x30f4260476791d6)) (q (w 0x2d3c4168799187b 0x23ac46e88d515e2 0x10a462e4c4991ce 0x2f8462488e10aee) (w 0xdd424284a3094a 0x239447585c90ece 0x11ac23686070ca6 0x237434d869911ce))))) (q (q (q (q (w 0x10a41dd85f68ecf 0x1ed43d4856909de 0x1e643ce882d1026 0x143446e88d5187a) (w 0x181c578850d0f96 0x320a3e5c8dd11ce 0x2e8446d8c4986fe 0x237c5f087cb11c2)) (q (w 0x121425484a3094a 0x186c30e88ef06ea 0x239c46a88dd0ece 0x11ac23686990d36) (w 0x43c183446b91ca 0x1f2e0ae8bfe8ecf 0xdd454083d30bed 0x2ece1ea8bb2989f))) (q (q (w 0x1b6c2e587b31895 0x11e400d80030f1a 0x104425f84c3078a 0x1f443c087991346) (w 0x1ef43da87bf105a 0x10cc1bf854f0ad2 0x312e08784f28b97 0x2ab62618aad0ad1)) (q (w 0x1b323b7c76f06cd 0x279c3544c5d8ab2 0x32242fb49e798ba 0x31f60b6835498ef) (w 0x185a4fbc9f70d45 0x27ac2b646178456 0x3fc63088d693d7 0x11bc6034c61821e)))) (q (q (q (w 0x12fc2e6802108f2 0x1e642d685b3081a 0x1efc41687d10f02 0x15a455687bd0f6a) (w 0x1c3c0a7478186fe 0xd9a3ccc7850fee 0x1f4624187bd972e 0x14123d5c7bf0f55)) (q (w 0x39c1714aad8242 0x31fe4fc88ea972f 0x239a3e7c7cf11cd 0x320e6388c7f98fe) (w 0x4343c64c879742 0x17dc1dd8c051852 0x1e9c2b484290872 0x20bc41688230f6a))) (q (q (w 0x1b341be83851056 0x228446c88eb0f9e 0x143446e88e711c6 0x322e2298bb89913) (w 0x2ffa646c5310d81 0xf7a647c50d02d2 0x324630085ff00b6 0x15ac61487870d69)) (q (w 0x14343dc87a9104a 0x1d363a683028f0f 0x1f423d4c9c706a9 0x103405885cd0856) (w 0x1e1426184bf0b5a 0x204c3fb879d0f9a 0x1e161bf88311066 0x153c500852911c1)))))) (q (q (q (q (q (w 0x1b023cec8dd17c2 0x1f4634487cd8a76 0x1434418c6c111dd 0x23643c088338a0e) (w 0x23523c0c8e31142 0x1f2c4424c9381ce 0x23bc36085070a8a 0x27a42b647cb991e)) (q (w 0x23524f4c50d18ba 0x237446d869b1892 0x31c446e4c4991ce 0x239c47585c913ce) (w 0x1b3460084f093cf 0x15f4255857e9803 0x323e2948a0098bb 0x323c46f8c8b13cd))) (q (q (w 0x279e23588e51892 0x279c4708af10f95 0x171c32647cb88d6 0x322e1bf87ce9893) (w 0x2082647c8e711ba 0x160c410c675052e 0x31da647c69b191e 0x236c50083d70a0e)) (q (w 0x279c4708af1191e 0x15a263bc7cb11be 0xeec3da84ff0a0e 0x1b344158785105a) (w 0x194c47188d90b06 0x237457888df0922 0x1e16473869b1042 0x1f043b287130ff1)))) (q (q (q (w 0x15a444280f702e6 0x141c29985051082 0x236c50083d708ae 0x31dc5dc84290f0a) (w 0x238457887cb11be 0x235423588e513ce 0x239a0b9c8dd0d36 0x29dc3604713904e)) (q (w 0x1c4e63887128f0b 0x1a6c62788db11aa 0x1f2e472817311ba 0x160c3608c8911dd) (w 0xf4c2fb85ff07fa 0x236441985cb11b6 0x23742f388e31142 0x172e47388eb07ce))) (q (q (w 0xff42fb8c8b11b5 0xf542ff84ff0b06 0x237447385cb11be 0x160c3c088de8b97) (w 0xff446d85ff09fe 0x2ee4214844907ea 0x1f2c4708af10b96 0x194c472817306ea)) (q (w 0x5ce46e88e708d6 0x2b74561879d189d 0xdfc20645cb91ca 0x1e0c64388db0f03) (w 0x10a435288111026 0x19dc25684b10aee 0x1e7647388eb0b92 0xdd41fb83f50f75))))) (q (q (q (q (w 0xeec46e88e50f3a 0x172c0b986630bfe 0x278c206479d88d6 0x114c46d837f18e2) (w 0x23943ce8bb90852 0xeec33b88dd11ce 0x172c0b986630bfe 0xdfc4d1479d88d6)) (q (w 0x12c43c388ee8f97 0xdd446f86890966 0x1f2c46d83d307ae 0x277440888130f06) (w 0x1e0e1dd867711ca 0xf5c46f89e50f0d 0x12cc25888ef139a 0x2ee41fa83750d12))) (q (q (w 0x2384578878311d6 0x198c2ff83bb0f3a 0x11ac47281730cee 0x237434d88d511ce) (w 0x8c410d41738b96 0x10a42b745cb8612 0x5ce34c81728cc7 0x208c3d380ff09e1)) (q (w 0x2ba23c1c6cd105e 0x141c3c1478780d6 0x1ac0a7479d910a 0x1f2e18288d68f4f) (w 0x74a2c6c1950b19 0x168434841d3831e 0x1a562d086948d23 0xafa2c8c1950b21)))) (q (q (q (w 0x64410d42bf8326 0x87e0c8821e8437 0x75a10ec1910439 0x168434941d7831e) (w 0xaf60c982bc8d27 0x18aa34bc5a10d2d 0x16742f0462b8b3e 0x177e2ce85de8bc3)) (q (w 0x18ba2f2c59d0bc9 0x16742f1462f8b3e 0x20462d08b6a8bc7 0x303a2c7c1950b1d) (w 0x12c435e48138b42 0x172e0c985ca8d7b 0x1752103c189040d 0x166434345d58b2a))) (q (q (w 0xe2e1ad838a8d0f 0xf321e7c35d079d 0xd741e543cd86ba 0x8260c482088797) (w 0xaa2156c18b0559 0x61c0df42a98316 0x18662cb8618837f 0x120a30ac5970c29)) (q (w 0xd7c23f448386be 0x12061af848088ff 0x70a102c1890409 0x61c0e041c3830e) (w 0xe261ad83888383 0x16221c3c35b070d 0x6342c34589831a 0x162e0c6858a8b0f))))))) (q (q (q (q (q (q (w 0x26f2410c5531479 0x153461448238ab2 0x20ae2a98a28904f 0x1dfa155c18b0555) (w 0x6240fc477f86ba 0x20b61ae8c0683f3 0x1e32417c54d18c9 0x154c611478d86be)) (q (w 0x26f62a68c2e9067 0xa4e6c55313d1 0x1b7400146db8db6 0x1b4e36980028dbb) (w 0xa36ac6d50005 0x1c540cc40038dae 0x1c5638b81988daf 0x66238bc7190331))) (q (q (w 0x1c740cc47198e36 0x1c6e3b483668333 0x1b321b3c76d06cd 0x1fdc37946cd906e) (w 0x1c063df87008de7 0x1f0a381c7650e05 0x206c3b9471d9036 0x1bb640d86ec8ecb)) (q (w 0x1c8237dc81b0df5 0x206c39247219036 0x1b4e40e86d28e4b 0x1c6a38ac81d0e29) (w 0x202c3e2471b903a 0x1b5640586d48ed3 0x1daa38bc80b0e2d 0x1fb43c7476b9016)))) (q (q (q (w 0xe3f680028edb 0xd9a38cc7ed0e31 0x1ecc38343678fda 0x1dce3d9877c8e0f) (w 0x1b6a3bec7b30f29 0x1ecc3b746db8f66 0x1bae3ab86ea8edf 0x1b7239ec7570e79)) (q (w 0x63c00846dd8eae 0x67e0cf8010831f 0x420cac1950021 0x6440084185830a) (w 0x64e0c980108323 0x420cec19d0021 0x230c0084757915a 0x1e5646780108f1f))) (q (q (w 0x423d9c8cb0021 0x231c00847bf9106 0x4641f80108f87 0x6b2004c0090359) (w 0x3c0d6400d801a 0x6b61b08588801f 0x162a2c3c3610b0d 0x164c0d6458986c2)) (q (w 0x161e2c98586835b 0x16422c4c5930b11 0x129c409458b8b36 0x1af62d086bc8b23) (w 0x30523e2c55d0ff1 0x157462b47ed8ab2 0x13bc356863a8fef 0x291c6418abb15de))))) (q (q (q (q (w 0x2e8447585c9189a 0x17fc64884290776 0x1e14477866d0aee 0x129c46f8be111ba) (w 0xdd424284a50946 0x5cc236846b11ca 0x132c3b747f991ce 0xddc20e480b89a6)) (q (w 0x13140a184129027 0x2aec5498a5509ea 0x206e6268a75148e 0x313c561871311b5) (w 0xdbc34d88d511ba 0x1c4e34c88e50ff2 0x236c3c0c3c30f01 0x18243c288ee8ff3))) (q (q (w 0x23942e4863b0c0e 0xc0a3c2c71311d2 0x114c3fc481d94ce 0x178c32848378852) (w 0x20fe58b823b0342 0x20dc64148839772 0x23745f08a4714aa 0x22b62bb88e711be)) (q (w 0x64a461c9e113f5 0x2fda463c00d0012 0x232e0aa8863021e 0x1164467c78511d5) (w 0xc8c1aa49e38852 0x10a422387f893cf 0x27a655d8c4c8ff3 0x29ba514c3c31805)))) (q (q (q (w 0x87251ec5cd0b9e 0x30c5934b6b80ae 0x27843ac4c078016 0x1ad44e184f0981f) (w 0x2784626881f1576 0x305617e85f29387 0x2fda611c6db0e75 0x218c50c8c298dca)) (q (w 0x1a9c54d84c0985f 0x315e06c84c09537 0xf442fb4c65906a 0x10a441b88ce98ef) (w 0x237c46e871311d2 0x12c4407483797c2 0x1a6c46a858d094a 0x2f84472837511ba))) (q (q (w 0x12b445648cf8e26 0x22b638988e90cee 0x20dc2bb84a3101d 0x291c3f78a55115a) (w 0x239c2c688cf13c2 0xdd446e869b11aa 0x203e3898be111ca 0x1aa240ec81d0e15)) (q (w 0x13543868837938a 0x17240aa886317ee 0x1fec3a482e2915b 0x19d43c280db052e) (w 0x22b45cf84ad10c6 0x2394214845311d6 0x2354389858d11ce 0x1e1624288dd0d36)))))) (q (q (q (q (q (w 0xa5c1718c290e8d 0x12b4431867501b6 0x1e1462e857702aa 0x1c4c60488dd0b1a) (w 0x14a4242850101ee 0x235440788e506ea 0x1043c647858d36 0x13cc27781bd0862)) (q (w 0x1eac2d8863b0826 0x28645d787ef14aa 0xdfc53a89e1148e 0x236c30485c90786) (w 0x2ee42fb88ef11d6 0x10041fb8a7707fa 0x228447188e50a0e 0x237434d88d511ce))) (q (q (w 0x237c5f0878507ce 0x1f12407c71311d2 0x1fe43dd48ad81fe 0x239c4078a4714aa) (w 0x2f843c2836f11ba 0x1c4e38988e911be 0x278a3fcc6251771 0x13fc56186650fea)) (q (w 0x1eec29583f5088e 0x1e141b787130a56 0x1e64209471391ce 0x28643d58c1c8f0b) (w 0x107402a83e28f77 0x8ec58b47f5884a 0x18aa407c64b0ca2 0x278e36288cf847e)))) (q (q (q (w 0x37c36e47cd8f9a 0x30a60a880e51587 0x2ca2641c3370dbd 0x3072643c38106f2) (w 0x1a643894c898a32 0x268421b8b5c8e27 0x2d760aa817d1082 0x1e1a647cc0f06b1)) (q (w 0xdbc2714c9581b2 0x32660be857c992f 0x87264dc54108b6 0x271c3544c9d80a6) (w 0x99c2e38c9f86b2 0x1e5a650c64f0c96 0x2456d4ca38dba 0x103a652c00d001e))) (q (q (w 0x1e6603584370f32 0x31aa653c063029d 0x31ae47488eb0c12 0x235a64bcc970aed) (w 0xd544428325023a 0x20b2654c161181a 0x1eec4744cab88fa 0x32be2698b28995b)) (q (w 0x364278879b0981 0x1e72658c47709aa 0x14a446f88dd08ee 0x23b447283750a7a) (w 0x36c54d479d8e26 0x1e0e23b87829537 0xdd42948be10f39 0x303c1aa479d91ca))))) (q (q (q (q (w 0x196c2f486b097c3 0x1092659caaf09de 0x32d602a80050732 0x26c41aa4cb787c6) (w 0x1ffc14b865e9973 0x12fa4e1cc4d1386 0x394205882d09a6 0x1b94622814f01be)) (q (w 0x2aec27a8a1918f2 0x129c3624cbb989a 0x30e61518c38997b 0x146419c8a5f0d69) (w 0xd143624a5f8cf2 0x330611a862e997f 0x3032661c5ff0c0a 0xce435a88290ec6))) (q (q (w 0x33160aa86790a32 0x13d2663c02f031d 0x3192664c40f0082 0x237423b8863098e) (w 0x2352665c71311da 0x2a6c63f8ccd8d3a 0x333e18e8be098ff 0xde44164cd18d8a)) (q (w 0x30fa66ac38119a7 0x335e26a80d902be 0x23ba66cc79d0af5 0x332c66c4cd199a2) (w 0x336630d8c909997 0x20341aa8b610d4d 0x315c3d18a990ec6 0x31c44318bfd11de)))) (q (q (q (w 0x1fa262bc15508ee 0x8b43f4c6150ede 0x1c543ea85d499b7 0x1e7462b88dc8fab) (w 0x334262bc71311da 0x315c6654cd197fa 0x332e1eb850298af 0x16144ee8af91825)) (q (w 0x18c5114af98cf2 0x303c6544cdd8986 0x140407b8c2e9953 0x31944314c2f82aa) (w 0x23746388c2f08da 0x2b6a617c79d0af6 0x319627e8c2d190a 0x30be62b8c2f11bd))) (q (q (w 0x335e431806b19ad 0x337e06c81571889 0x2f9c18e816117c1 0x218c2808ca911de) (w 0x237c61784a3095a 0x1e74472837518ae 0xc941aa479d957a 0x315e4f08759185f)) (q (w 0x32a6309861114dd 0x2ba2670c47711b9 0x1ddc1c44ce381b2 0x278c3604ce58dba) (w 0x339e07b850093c7 0x33a623683bb09fd 0x1f12661c3d71985 0x187c3264ceb81ee))))))))) (q (q (q (q (q (q (q (q (w 0x33be19289b899db 0x1b8e1ac86e30c81 0x33c607f851909e1 0x20c633b86791061) (w 0x26860aa89a106b1 0x2682679c2d90d8d 0x116447586cd0ec6 0x210267ac79d08b6)) (q (w 0x13c266bc17d19ae 0x313465d8abb0a26 0xb6434a451381fe 0x335c28988849977) (w 0x5f44d04cd788ee 0x1b3444287631343 0x99c52f4cc5998a 0x10042a0864f110a))) (q (q (w 0x331447584590aee 0x23b43ce8bd302aa 0x33d42bb4cc58e26 0x2f4c66288ef0a7e) (w 0xc525e9c8df0f3a 0x27da662c0f7052e 0x19e430e864b0b8e 0x19e42638bfa93ef)) (q (w 0x1b0465d86c699eb 0x33de1fb85fe9977 0x33e62f782270c31 0x23946524cfb8bea) (w 0x1ef63de8480994b 0x318e2838c630d8d 0x237467ec37f0fed 0x1a6c34c88d511ce)))) (q (q (q (w 0x1b7267fc8db11da 0x13d40238d01815a 0x1b72681c3c30be6 0x1dc2664c82d1992) (w 0xde41c0850b1a06 0x1f7425f84c109de 0x29d46268a931576 0xdd447484910786)) (q (w 0x239430386250c36 0x340e45088d911c6 0x340c283883117f5 0x20c647088db08ee) (w 0x268c1c5c01f0715 0xc12681c433081e 0x66446b831d0446 0x19dc33e8bef0d8a))) (q (q (w 0x341628388a111c6 0x161c68284e90cb5 0x1f1c68183c309da 0x174438d876f0eea) (w 0x18ec31f85c90ba6 0x142428588d911c6 0x200436686e70866 0x1fbc50c8a5914ea)) (q (w 0x19545fd4d0593c2 0x11cc3b587e719f6 0x31343ee83c31452 0x23540708cc899f7) (w 0xe0447387710d3a 0x12fc260837f06f2 0x238c21988dd08ee 0x142428588a111b2))))) (q (q (q (q (w 0x313455d8a751526 0x17ba070ca1914b2 0x2372664c3c30b0a 0x238407088eb1062) (w 0x171c35440e191b6 0x33ec474861b0c96 0x15a4214842f0856 0x29d450c89c514a2)) (q (w 0x23ac47788d911c6 0x238467f80e1170a 0x38647788df11b6 0x1b1c418c31d06a9) (w 0x16141c54cfb8a0e 0xf0c2f7840f081a 0x3414475861b11d2 0x1f7452c8cfb0c0e))) (q (q (w 0x1b346268a190ec6 0x15942b1871b0eea 0x137446c88e30a16 0xdd22b2c4d7099e) (w 0x18ea2a3c5450a8e 0x17bc68189a30b4a 0x27843ee8a590fde 0x3822d2cc4d1432)) (q (w 0x1faa070c8e115e2 0x12ac5ed4cfb8dbe 0x13d267fccbb17b7 0x1dd41c54d059822) (w 0x158c38d840f081a 0x5ec1aa4d0789ba 0x342e2e986a49a13 0x197435285c90b0d)))) (q (q (q (w 0x1f1c68581990586 0x1ad430986110ede 0x2abc26e84d70d62 0x31345c28801138a) (w 0x1ac2309c67914ea 0x19e43098d0b8c12 0x184e6268aaf0a1a 0x341a5c2caf11709)) (q (w 0x196c5fd847709d2 0x1f1c0cc85870cfa 0x174c2e882770ede 0x10cc31d863f0b92) (w 0x29d44008a1914b2 0x14242858a4715de 0x158420280e09a0f 0x2364450861309ca))) (q (q (w 0x159447740e191c6 0x238c46c88a10c26 0x181c6834565970a 0x3841b586531976) (w 0x184c4778b850a0e 0x184e47188d91142 0x19f4683c1db0331 0x16144ee85af0c82)) (q (w 0x1694681860b0b92 0x29d44e28baf0866 0x34022d2ca4715de 0x11dc26084f50082) (w 0x268c207801f0b4a 0x1dd42b286130786 0x142438d876f0ee2 0x3841cd8b850a16)))))) (q (q (q (q (q (w 0x286452c8c790f56 0x228446c88e30866 0x15963f3861481c3 0x5ec2b784291835) (w 0x271450c8a5110c6 0x23ac3668a750ec6 0x192a070caf101c2 0x19322d2c3b3075e)) (q (w 0x1032309c64f076e 0x31a21c5c40f0716 0x6c209477595e2 0x268a5c2c3810986) (w 0x239a4d1c4bf09d2 0x340e4768d018d32 0x2a4c52c89a306fe 0x23b24d1ca751432))) (q (q (w 0x3846814d0d8d32 0x186c2f988e89a1f 0xc743e54d118c0e 0x10c68886c718c6) (w 0x1034209842f0f1a 0x12fc27484eb170a 0x1b9c54987dd14b2 0x1b3453a8c4d1432)) (q (w 0x268c4758d0f06fe 0x141c45088e311ba 0x1dd428688ef0a16 0x15ba070caf101c2) (w 0xfac20647cb9862 0x6c36e49a387de 0x2e16208840d008a 0x271436687631835)))) (q (q (q (w 0x340a687c42914ea 0x159c6874d0397fa 0x11ec5c2456795e2 0x1dac1bc84bf0986) (w 0x1ec629387af0f62 0x1f2e50c8a510f95 0x2c42418b850f2d 0x1f2a5c2c4bf0986)) (q (w 0xf822b3caf10ace 0x1ab435147cb87f2 0x17246814d0f8c76 0x2bbc53a89c51a1e) (w 0x340e4758433148e 0x2364471815d0f61 0xb8c66647b19142 0x103c0a084c10cb2))) (q (q (w 0x1d245fd87b107d6 0x296453a8a930d9a 0x10cc50c8a510ade 0x159c68188eb1a1a) (w 0x1ec607088dd15e2 0x149e3b587af0a4d 0x2e123d7c7b111cd 0x27743e784bf0caa)) (q (w 0x23643d785a306fe 0x2bc446e80e11142 0x29d44e28a930866 0x159c4758a1914b2) (w 0x159e63384c081c3 0x29d454980e1092a 0x11fa070c8dd15e2 0x195632e865b016e))))) (q (q (q (q (w 0x18ec32083f30c2d 0xfac2f746178b92 0x38463447af87e6 0xd54529856a81c3) (w 0x1f3e33c8d0a8f63 0x140a070caf101c1 0x8725c2c12107ba 0xc52633c31b0686)) (q (w 0xc52634c6c50cd6 0xb3415f4ccd823a 0x1ee2681c31b062e 0x1ee62e48569106e) (w 0x290a41bca5b0299 0x185a52dc3b50772 0x17243dc850915f6 0x2bee08c83168f73))) (q (q (w 0x30c2464d0b8432 0xf545d98d0d8a06 0x15da1eac36f0a56 0x23844728bd119ea) (w 0x2fea5d9c36b01c2 0x23b433c88dd18e2 0x131c4fb4c7191de 0x23843ce845917a6)) (q (w 0x2f442be49f781c2 0x33d619286b297a7 0x203a687c10f09e9 0x5546174d138772) (w 0x345e13d8a349a2b 0x1b343b18d1517b1 0x346607088e10e26 0x99c2bf815506ad)))) (q (q (q (w 0x181c32586130772 0x31343b18aaf0d6e 0x23945e8832f0d9a 0x2214283871306d6) (w 0x23846388d190a5e 0x346e46b88ef01c2 0x1a64645cc8b11cd 0x1a043b787c70b12)) (q (w 0x2abc35b86b50c22 0x23ac63585e7189a 0x14bc442832f1a36 0x23644718d190a0e) (w 0x194c46b88dd11de 0x238463887130736 0x1a6c46a4d1981c2 0x347643180db1a37))) (q (q (w 0x232c2bf84c70986 0x1b3453a8a0b1526 0x237434c88e706fe 0x2f4468c88df11ae) (w 0x2384389836b11ca 0x1b7a465cc7101c2 0x28dc31e822103b6 0x1f2464886070c5e)) (q (w 0x17242c185890b62 0x1a644738c8b06fe 0x101445088e30bce 0x194c46b88dd11de) (w 0x2384638871306d2 0x29d45d78d1901c2 0x291c5778c4d155e 0x13ca68fc8cb11d6))))))) (q (q (q (q (q (q (w 0x31ac1e18609182a 0x235c4778d1f11d2 0x1f7455d8d1911be 0x232e46588eb189a) (w 0x3454465850717b1 0x31c438986cd0ec6 0x23bc07088e111ae 0x23b41ea89f69197)) (q (w 0x27de07088e10f3a 0x30563ce8459192d 0x14ac46f84771451 0x27dc4748c150a0e) (w 0x237407088e10f3a 0x2ecc47649f791da 0x2abc56a86b49767 0x2ecc283852f189a))) (q (q (w 0x23b433c80e111c2 0x33425d9c8ef13ee 0x2f4c2bb8155098e 0x238422f836b11ca) (w 0x141c4e14c1581c2 0x2ecc46f8477182a 0x1a44476867911ba 0x23bc46589f706d6)) (q (w 0x270e072882c9197 0x1fda4fbc37f097d 0x239c1bf886309aa 0x237434d88d50d32) (w 0x325443148cb9196 0x301a60ac8411767 0x1abc5ae4c07818a 0x2fec6068355110a)))) (q (q (q (w 0x1b343b180e111c2 0x30525aec4c702aa 0x5545ae857708c2 0x23ac46e88ef17b2) (w 0x238463887131196 0x2b5463e4b5d81c2 0x14bc4318ad5910a 0x1b343b180e111c2)) (q (w 0x17246804c1596ba 0x27142638c6b8d52 0x340263ec8eb14ea 0x15fc2148461135a) (w 0x23ac5238aef18fa 0x232c07088e10e26 0x30542a589a118e2 0x23ac366876316ba))) (q (q (w 0x1c4c1b583691196 0x232e07088e118e2 0xd4a4d6c2770331 0x1a0c3408ca904f6) (w 0x19d25aec6b70d6a 0x184431d45f98bf2 0x11643ce4611885a 0x203a60ac57708be)) (q (w 0x32ea638c3690bae 0x15f43ce83ff06de 0x296c52b4c9597b2 0x237c3c188dc99a3) (w 0x150c29688850f07 0x23844658c950a0e 0x26b264ac8ed01c2 0x2fec1ac876f0cfa))))) (q (q (q (q (w 0x2c4c2e985d10402 0x55445088d911c6 0x1d8c53a89c513c2 0x23ac2bb84c70d9a) (w 0x232c65d862507fe 0x325447680e111c2 0x32ea4d6c3e706de 0x26b43ce4b138c4a)) (q (w 0x2eca4d6c0e111c2 0x11845d9c84102aa 0x3844708c950aee 0xf8428149ad935a) (w 0x123400580c31a03 0xc745f34d159812 0x1d8c5fd83550cee 0x232c07088e10d9a))) (q (q (w 0x26b468cc4c702aa 0x237a4d6c8dd192a 0x238c46e89ad19ae 0x23b407088e11142) (w 0x2d1a4d6cc9502aa 0x186c5218c910bae 0x11f406a882c99af 0x13c4279814d08e6)) (q (w 0x2284471886301fe 0x286437287ab02aa 0x14b41cd888511be 0x26b42838a770a86) (w 0x238446588e5192a 0x32b24d6c8ed01c2 0x150c442850719a2 0x1c4c5ec852d11be)))) (q (q (q (w 0x232c07088e1135a 0xef43f2899e992b 0xdfc2c4840d0e3a 0x194c46586ab1916) (w 0x8ac46e88e7135a 0x239c2e4863b0c82 0x15fc21487bb0d32 0x237c2a188850a0e)) (q (w 0x26b43898bd90a5a 0x295446580e111c2 0x32544758a4715de 0x271463589ac8f77) (w 0x1eec26388eb14ea 0x2d841aa47bb992a 0x1b343b18bfb133f 0x232c3dd815516c3))) (q (q (w 0x3844708c15098e 0x11845d988dc982b 0x1eec4d687130aee 0x1eec68c80e111c2) (w 0x3fc66f88629767 0x26844428bb311be 0x305447586cd0ec6 0x237407088e10f76)) (q (w 0x31144e184f29767 0x144c07f846f08f2 0x22844718c4d1576 0x221428381550736) (w 0x2ecc29688df0a86 0x23844d687130f76 0x38646e88cb01c2 0x144e29b853306e9)))))) (q (q (q (q (q (w 0x17fc30284011981 0x11b41dd8bc48a6f 0x13123ddc5010a06 0x17fa465c47b01be) (w 0x187432549ad8c3a 0x2f1668684fe9767 0x2bd63118af50d8d 0xd5a60ac1170a01)) (q (w 0xd0c3634c6b864a 0x30415f4c8b8c46 0x81264ac313062e 0x196a656c6d70e4a) (w 0x1b1a660ca751002 0x337e3118cd18692 0x34361b5836f0f39 0x329268ccbd11485))) (q (q (w 0x1b72652c3470692 0x235c682820308fa 0x142c2848c630ee2 0x17d445088d911c6) (w 0x32aa682c5ef0c0e 0x337c4424cab88e6 0x1b5a66fc5070a1e 0x11dc4fb4d1f8642)) (q (w 0x2ece5e88bb293ef 0x29d24fbc83513ed 0x32944424d219002 0x348e283850f0d8a) (w 0x532692c23f0d89 0xff41ba4d2781ae 0x34ae31386c29a53 0x2f12696c15506b1)))) (q (q (q (w 0x34be661853706de 0x34c650084a31789 0x34ce20e83b10bed 0x2f1269ac4a31401) (w 0xd8c1c44d3787a2 0x2b436e877f0eee 0x13bc27880230092 0x53a1b1c4c1097e)) (q (w 0x12fc236850501ee 0x1074211837700c6 0x34e611a821a8eef 0x1cd2537c1db14dd) (w 0x2b6a13fc27f0e2a 0xf3238ac08100fa 0x28021e6c8b50ef2 0x34da39ac4b1094e))) (q (q (w 0xf5c697477986de 0x34ee07b8ca69a5f 0xe2269ec5130a05 0xe2626084bf0046) (w 0x18861ba86211975 0x108a1b1c47706c5 0xf6c3028d3f80a6 0x34d62558d349a83)) (q (w 0x1b226a1c38d0839 0xf4c4d64d458b22 0x31960618c64935b 0x351e1eb8a010a06) (w 0x3dc25f8ca7143d 0xf5c500850308da 0x9dc13d86de943f 0x173c0da85ae994f))))) (q (q (q (q (w 0x1dd63ba88e09a93 0x5426a5c65905c5 0xeec2114d4d81ce 0x272e1bb89ca9a9f) (w 0x14126a8c3db0845 0xe1a6a9c489023e 0x192a6aac5af004a 0x11245a04d5787f2)) (q (w 0x296c5ed83749683 0x39c4114d598c36 0x20fe1fc883e9ab7 0x203a15ec2cd0579) (w 0x20fc5dc4d579aae 0x357615d831a907f 0x1b042ff83f7177d 0x5cc23586650cda))) (q (q (w 0xc2c280446b91ca 0x12143628675177f 0x298c1b14d5f8d12 0xd8e2b587b51532) (w 0x30ca6b0c7390551 0x30ce07b8c61021e 0x2c52630c4cf0add 0x130c2b7806306ee)) (q (w 0x282c54c8a5102a2 0x1a9c40c880d102e 0x109a6b1c0e111b6 0x2a6450f4d658726) (w 0x15bc3e087b51416 0x141c6a3842911c2 0x287e07088db0eea 0x143446f88dd15e2)))) (q (q (q (w 0x1a9a6a3c8e10eea 0x324c6b14d67901a 0x237447086790d3a 0x22d2649c8ed11de) (w 0x10c2d686cf074a 0x31140a780e5097a 0x2dc236850101ee 0x17bc356865d0cb6)) (q (w 0x10a43bb83bb0bea 0x1f743ff8baf0ade 0x29d43da86e518f2 0x16144f08a19189a) (w 0x23644718c9311ce 0x147c28d85071142 0x23843ba850d11be 0x237447480e111b6))) (q (q (w 0x133c47688ef1a8e 0x17d23bbc8e111ba 0x122460a4c938406 0x347668e84c0982b) (w 0x140407b87c51a35 0x1b9463c8d1d08da 0x237c3bb88dd1432 0x141c47088ef0a1a)) (q (w 0x238446e8c5f0eea 0x235415b8c328eef 0x53c513882111ae 0x86a477c06310c6) (w 0x318c2ff860107b6 0x343a619c61b19be 0xe22631c7b514c6 0x238c45a8765106a)))))))) (q (q (q (q (q (q (q (w 0x20d623b80e111b2 0x318c41a843d0add 0x14242858bef11ae 0x20d623b88e10eea) (w 0x20d433b8c7f10c5 0x237423b841d0776 0x38446d88df11da 0x1c5241ac8eb0b46)) (q (w 0x1d941c4471591de 0x2a642b348ef916a 0x237423b85678f6a 0x10a42b788ed11be) (w 0xd5a41ac8e1106a 0x272c41a4bef863a 0x237c47688dd08ee 0x1d8c1338bee906b))) (q (q (w 0x196c2ec88050c9a 0x160c3638677194a 0x20d4619861b16c6 0x1dd428788850a0e) (w 0x23b446e847711c2 0x1ddc07088db11be 0x2b408686dc906b 0x1c5421083bb09ea)) (q (w 0x210401183770ee2 0x130425f8429087a 0x31e43d5856f17c6 0x278450c87b50dca) (w 0x20d45a38c3311d6 0x236c45088d911c6 0x1424285877701c2 0x237423b88e10eea)))) (q (q (q (w 0x23ba210c8df11da 0x1ed463c856f087a 0x238c47589e11432 0x2c4a41ac0e111b2) (w 0x17645c948ef86de 0x19dc3628d2317de 0x1e8c54c87631ace 0x23bc3fa8377097e)) (q (w 0x14242d188350a0e 0x11dc21087750a16 0x1ddc46e88ed11be 0x20d607088db11c2) (w 0x20d421485670add 0x23b446e847711c2 0xf2436e456791be 0xdf405787711a0a))) (q (q (w 0x130425f86610046 0x31e43d587dd0ffe 0x239c2c28a19189a 0x238c21088e90ace) (w 0x142c3bb88a111b2 0x11dc47087750a12 0x317c46f88ed11ba 0x27b2210c8e111ba)) (q (w 0x286c3e245678852 0x3dc46e869d11aa 0x1dd4283846d0a02 0x31e461e48358842) (w 0x7840e949cb9432 0x1a744e588d483a7 0x2384578883511ba 0x18cc32588ea906b))))) (q (q (q (q (w 0x181c1bb85ad0b8e 0x34ec2f78429084a 0x1b943ee8baf0ade 0x28646268a750f6a) (w 0xeec474858513c2 0x238427f85011402 0x38446d87750a0e 0x23b441a88e70842)) (q (w 0x1eec2148c649397 0x1ed43ee87ff0ade 0x23a42c289e1189a 0x108450f88dc9437) (w 0x141c47089cb1436 0x236c21087770eea 0x23b441a88e701c2 0xc345c386c49397))) (q (q (w 0x18145a480c30436 0x28041eb8af50a06 0x108407088db0a0e 0x1dd441a8b470eee) (w 0x2bd61ff83749437 0x19543508d550b59 0x137445a87650f26 0x1ebc62f88d911c6)) (q (w 0x29d43ee87ff175e 0x286c4748585189a 0x108407084e511c2 0x1264476883511ce) (w 0x233a210c7751396 0x195636286c107fe 0x5cc2ee844f1485 0x2d8c3638669194a)))) (q (q (q (w 0x22142838c330c36 0x1c5421241738a1e 0x20644f78a0b06ee 0x1c7442085890d52) (w 0x1ee445a84290882 0x11ac473839b0b92 0x179c0b988eb0d32 0x38446d88d911c6)) (q (w 0x1ddc21086530d56 0x1dd446f85090a16 0x1fe41ba417391c2 0x32d41b783e288d7) (w 0x24238ac5f708d6 0x1e3401d8043007e 0x3a413385cf1a22 0x1aa422284e901b6))) (q (q (w 0x1e2c25f84c30ca2 0xddc2d283b30dd6 0xe6c3fa87710e36 0x2d44475871506d2) (w 0x27143ee856f0852 0x313437a8c7914a2 0x239c46e8a1914ea 0x5cc34d869911aa)) (q (w 0x228446c88e311ca 0x10843bb80e111b6 0x1dd446f85090a16 0xfe4708af111c2) (w 0xd62048c36f0c55 0x1d642b786a90c72 0x29d44f08a51138a 0x319427f41739432)))))) (q (q (q (q (q (w 0x108231cc3d114f2 0xffc31c46f58d32 0x30418582bc8e2b 0x353215ec5010cea) (w 0x10940318a190dca 0x140c1ec8adb071e 0x12142448c6506ea 0x239434d88d5057a)) (q (w 0x1b1407088db0e2a 0x141c47085670d82 0x108450f858d0eea 0x1bd401f88dd0eee) (w 0xfc33b8bfa807f 0xaf61c78424807f 0x30c44708af1007d 0x11dc260403f91c2))) (q (q (w 0xeec67084f48843 0x11dc25f46f58846 0x1c6e67188dc8e2b 0x218c212806302c2) (w 0x15fc64d879d0762 0x38446d8d0d1502 0x1dd601f817d11ca 0x138a3bbca310629)) (q (w 0x343454084250762 0x38446d88e5007e 0x36423b8c3e8f17 0x1fe6031871a8f73) (w 0x15f40aa88630f16 0xfc6868a810aee 0x1e2e47280e111b6 0x218a41ac9e1169d)))) (q (q (q (w 0xec421280630e36 0x1e2c2a0879d0afe 0x236c01f8d0d1502 0x218c0af88e501c2) (w 0x131238dc7751082 0x323a420c4ef0f36 0x28c418c48a1974a 0x203c32583db0bf6)) (q (w 0x210423b88ed1142 0x237406c87ed11ae 0xeec1bb83b3071e 0x34345408423084a) (w 0x1e7447280e111b6 0x218c3fc8863007e 0x1c6c0aa812d025e 0x141c2a0852f11be))) (q (q (w 0x4b63ba803f0f16 0x34da18cc7510609 0x1d8c56a471b8a56 0x4b609688630d9a) (w 0x1ee2310ca770c41 0x218c263857d02aa 0xec4212806311ba 0x236c01f8d0d1502)) (q (w 0x300a3bac8e501c2 0x11dc1dd87750a0e 0x18841d888dd083a 0x38446d8d0d1502) (w 0x23b401f812d11ca 0x343454086f48c43 0x239407088db007e 0x221407f814f00c6))))) (q (q (q (q (w 0x29dc2be81551342 0x38446d8d0d1502 0x23ac01f812d11ca 0x1eac3668a0b0ec6) (w 0xec43fa46f59432 0x188437a83690eeb 0x236c01f8d0d1502 0x23b446f88e501c2)) (q (w 0x1e7453b88ee8c43 0x1bd601f812d11ca 0xda41d88a5b0fe9 0x2a0431086f50f17) (w 0x38446d803f1a1a 0x1dc2310c12d11ca 0x1e0a37ac2a90e7a 0x150c44288ed0a0e))) (q (q (w 0x343454086210aee 0xfc07088db11ca 0x1e0e63e8621825a 0x282c34d88ad11a9) (w 0x15fc0aa88df0d9a 0x4b42bb8543110a 0x2a04310878311ba 0x236c01f88e51a1a)) (q (w 0x30c2fc478381c2 0xc543618219024a 0x20c414b86770626 0x27143ac82e30d4a) (w 0x39c38687090dc2 0x235444288df115a 0xda46ac87748bf3 0x39c3f688d68f73)))) (q (q (q (w 0x1a6c46a88df0bf2 0x150c283857f02aa 0x1ee446e85c70aee 0xecc5e683bb1502) (w 0x1c4c4728d0d1a32 0x38446d86210f06 0x34b22fcc12d007e 0x194413386cd0ec6)) (q (w 0x15fc2fc87f50766 0x1c4c1b487830f72 0x236c6868a810c42 0xfc09688e501c2) (w 0x23740aa8ce28bf3 0xec4212806310c6 0x15f42bb86390f3a 0x2a0409685f90a5a))) (q (q (w 0x38446d88e51a1a 0x35c605403f807e 0x1a642c6867481c3 0x17e634586c2825b) (w 0x2f7a145c28b02fd 0x1232310c8050546 0x14b45d04639818a 0x1e0e11d86c28e27)) (q (w 0x1ee634186811951 0x13c21fdc3fb00bd 0x84c18b4105820a 0x218e26a88648ff3) (w 0x2192442c2150635 0x303c51a416f82de 0x233e3048a049143 0x98246ac32f0d6d))))))) (q (q (q (q (q (q (w 0x174c65448d783ea 0x297463545d38ba2 0x1ec627087b091b3 0x236e083810b0db9) (w 0x1b5a471c33306a9 0x1b6a472c26904d6 0xdd2473c109021a 0x18622a0c5410a7a)) (q (w 0xc7c1aa48e987e2 0x9a4135819891d7 0xc5c166831a9343 0x3c00688a69397) (w 0x47418b49ef91fe 0xbc12b81d2940b 0x27be00489ee83a7 0x98a50dc5b904b9))) (q (q (w 0x3644324a1f80fe 0x2b6e144826095ab 0x98a578c215062d 0x109a589c5b90c92) (w 0x128c2454b4f810a 0x2dfc0eb82649727 0x2fbe16686c497bf 0x992601c0450efd)) (q (w 0x194c2e04c0b806e 0x30c61eb8d308b83 0x13fa5d8c4ab1761 0x2192619c5030186) (w 0xa241314c3d82c2 0x12ac2518500987f 0x163433a869e98bf 0x15ac53284ee98c7)))) (q (q (q (w 0x13d43cd84be94cb 0x319625684e28f37 0x181430083f907bd 0xd14634850098fb) (w 0x27ba634c539023a 0x11542be49ef91fe 0x329615d831498ff 0x327a66fc08304c5)) (q (w 0x75a64fc2710b92 0x72412e4ce183ce 0xc5c060831299c7 0x343611b864e9a0b) (w 0x4cc09a823d00bd 0x8f641789088267 0x343e07f8559029d 0x29e4688c38d06e9))) (q (q (w 0x199425386949a37 0x348e55385009a3b 0x18ea696cd13107d 0x113c20e4b0f961e) (w 0x34ee30385f09a6f 0x1dea6a3c2d1057d 0xa0c5724d558e2e 0x35c4384d638342)) (q (w 0x16bc12285f09acf 0x2bbc4f987e10c7a 0x35ae166834c9ad3 0x34a26b6ca8b06b1) (w 0x34a62828503094a 0x2a2c1aa4d6f875e 0x1a926b8c3231517 0x84c6814d73938a))))) (q (q (q (q (w 0x35de0e68b3a9aeb 0x35e60c8818f04c9 0x21c26b8c16d1ae1 0x7f436d4d7b82da) (w 0x34e42ff4d7d9342 0x1d0c1734d398c0a 0x22323a1c1b91686 0x108a6bfc3230a72)) (q (w 0x18126b7c4271ade 0x26d43524d8187ae 0x6ec0d98b2a9b07 0x361e2c2865a9b0b) (w 0x197a3a7c74f0cbd 0x181c3014d898546 0x36363ff865e9b17 0xb826c7c7330495))) (q (q (w 0xb443614d918546 0x1ca6394824a9b27 0x36561b085931655 0x365e3ac873f05c1) (w 0x18ba6ccc32f1135 0x319c18a4d9b847e 0x362e0fa8d8a98cf 0x2ab424684a50a05)) (q (w 0x2c7e58f86b29b3b 0x25b26cfc4a50919 0xe3c5c44da18372 0x203c1d984249713) (w 0x32f46914da3889e 0x306265ec36b0a62 0xca41804c198852 0x14f454043298532)))) (q (q (q (w 0x18a43634da58afe 0x369e33c89668c53 0xe626d4c38d14ed 0xec41cc4dab8766) (w 0x36be2c2865c9b5b 0x36c630083f90c09 0x36ce03b80691091 0x9426dac37f0821)) (q (w 0x1dc574472f8e5e 0x2a860dc8aa09b6f 0x13026d0cda111f5 0xce44484db981ce) (w 0x242c07e888a9b77 0x246c07e889a9b7b 0x370607e88909b7f 0x18026e1c5230ad5))) (q (q (w 0x10cc2074dc58c3e 0x18046cd83169b8f 0x2e3c3664d9b9b62 0x81436d8726971f) (w 0x340048794840b 0x244554dc9930a 0x9726e5c915001a 0x340048191031e)) (q (w 0x9740288cc69b9b 0x3c6e54cc784c2 0x373e6828cc69b97 0xc5a6e6c00f1b99) (w 0x37461058dcf9b9e 0x374e36184b10d29 0x2c7c3524dd58d8e 0x35ce2e48d72963f)))))) (q (q (q (q (q (w 0x193432883ff162d 0x375e062850487ff 0x9726ecc2d30625 0x322a6edc1e903c6) (w 0x188e1a186231ba6 0x122a6e9c3431929 0x2e5434a448b894a 0x349669286c0972b)) (q (w 0x3776132820d1675 0xc5a6efc6271ac5 0x37626f0c20b16f6 0x2e5434942cb8596) (w 0x1434287889e8d27 0x6a430f8ae4972b 0x378e270885e9bb3 0x19426f2c4e110dd))) (q (q (w 0x143c4444de797a2 0x186c3264de99222 0x37b61e1840c9bd7 0x231a6f7c057043d) (w 0x37c64be88570502 0x26f26f9c2590635 0x148c4b34df58a1a 0x26425cacb95111e)) (q (w 0x19e433e88d1147a 0x19e44ca4df78b2a 0x37ee1bf88f49bf3 0x1e326fec5851201) (w 0x18aa6ffc3c5077a 0x64c18d4e018802 0x31f610a8c7c9c07 0x318a702c2150c09)))) (q (q (q (w 0x162c2e24e078d32 0x2e545794e098d32 0x85434c858c95e7 0x32940618d050cea) (w 0x1b0c70086c49c17 0x122a706c2d51c03 0x71c50f448b89f2 0x71c03f825a89f3)) (q (w 0x365c1a94e0f850a 0x116c23083749b2f 0x29dc553854888b7 0x1186258854707fa) (w 0x15b22a4c20d1b89 0x14c10f4e118866 0x6846ed8e1384c6 0x18f20f1c1e903c6))) (q (q (w 0x385e1388e158b92 0x31c2502c3451409 0x1b5a638c36b17a2 0x6401d4e198eca) (w 0x24c2b784110756 0x33cc5b14019886a 0x1184363403b8c36 0x2f442bb40938d86)) (q (w 0x60622b81808757 0xdd2230c3c309e5 0x114c0c0446388c6 0x47428041818c9e) (w 0x2a763048a9c8adf 0x1792679c3470d89 0x7fc2f84e1b8772 0x2a6e26a8a9a9c3b))))) (q (q (q (q (w 0x108a70fc3d70845 0x323a710c4550106 0x27d45234e2382f6 0x135443349f58b0a) (w 0x389e1db85e49c4b 0x38a60d4823f15c9 0x2522508c4cf1421 0xdbc23449ff93fe)) (q (w 0x28444ff4e2b86d6 0x38b61e1899693ff 0x1b2a717c05304b9 0x38c61b7853b0c56) (w 0x17a717ce2f04c5 0x4ec363804d0806 0x79c131404d826a 0xda46d1413583da))) (q (q (w 0xda41f189aa9b47 0x349e0ab8d269c67 0x23d271ac2b10629 0x291271bc9050866) (w 0x1dc47a4a458a5e 0x38ee56a88f69c73 0x38f63b8806f0db9 0x163a71fc68f06e9)) (q (w 0x13c1fd458f8b36 0x18b62cf862c87f7 0x312a646c6891919 0x3c4634c4b8ab2) (w 0x36e62ae8db8918f 0x377a210c5550841 0x155c60e4ddf8352 0x1e062ab8780983b)))) (q (q (q (w 0x1e9a678c55919e1 0x155c64447a78abe 0x39062ac8a269913 0x1e2a465c55d1195) (w 0x15746a6478b876a 0x390e2a98a189a9b 0x188a6cac18d1b29 0x15546584623834e)) (q (w 0x1ef61af87bc9963 0x27da1aec35d0799 0x62410243cd8aae 0x27de1b98cbc840b) (w 0x31da65ec1a11bb1 0x157c3cc4c7786d2 0x32a62cb8ca88f33 0x21023cdc5550f35))) (q (q (w 0x16542e948418aaa 0x14c62988d5e8ba7 0x36123dcc5970f71 0x165451e4d5f830e) (w 0x361633d8df6947b 0x206a614c55d1851 0x15341b1481b8abe 0x662a8801886c7)) (q (w 0x3be077800701e1 0x371a078c5550e29 0x154470847158aa2 0x376615d8e0a9b8f) (w 0x35d26b1c1a91ac5 0x155c5144d758016 0x335e1b48cd69453 0x26e23d8c17b0f61)))))))))) (q (q (w 0x8d43154df78646 0x1b5437780789c17 0x16427d83e28ddf 0x372e48a8dca9c23) (w 0x48e00280070245 0x3882722c0d710cd 0x141c2804e4787ae 0x392e2c285ae9c93)) (w 0x16ee01b85bb19c1 0x39364a2843510b9 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,3925385817382702699704222881551757502893400078),(29,1139543212648267957),(31,11677712430),(38,626464157735231702525732356240),(72,1080994218402029740),(73,9335115476167445512380),(112,3468235611326839463950),(119,1491095),(120,12618090910408166268998),(130,104575551798932480008347677),(145,102265051635847),(150,1099011915446370482),(153,544755278406032920444406988938),(154,128104850071694),(183,819708462119526429),(185,508960090515767328),(192,8892393606851329269916),(194,80273610948643),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,99515601338502),(214,194621209362531),(223,10846928735012546469894),(224,10847144907794660253702),(225,10847144912192706764806),(233,100067437764751),(234,1035923583082487942),(235,1035927981128999046),(241,1053944579802652841),(252,2170465435547780508135207559380998),(256,206715904262229),(258,163425616307353245215308726278),(259,10994736874783114616842),(260,10994736881380184383498),(269,837765199746654346),(270,1053937981860438154),(271,1053944578930204810),(286,76169041687463665823301664),(319,2271877479334687806636249575604240),(325,1085464828586500252),(328,131953275027600),(329,102815746965555),(340,11289668611578937106450),(341,282280554095039643588122443794),(342,11289920815357093109778),(350,936862535436583047),(351,1089971177462849682),(357,102816753819818),(376,1515702),(377,175925014822929),(396,1562782060006162458),(404,11585118260682304167978),(430,262473514573395310948597170186),(433,1282437145588709876344517400990511179273355296),(435,14794739153262386675778),(451,12027664488512367419398),(452,6937391252185562137352696987500616),(453,6775131975356348764950071230414920),(459,596757225119620152176533700742),(469,8892357587952868196564),(485,12175256455500821782538),(486,4243215057748501389391),(487,12175328519691929477130),(490,1090000317541212365),(509,111611974123661),(511,9298244509318241452204),(527,936862535503896711),(528,12618090910408166268950),(545,2028478670243140771177216585777168),(557,1026944424327389329),(560,104576031423286146071388186),(561,8892357580805304320145),(565,76473450457222096153608392),(575,12470404365078758055954),(576,12470512451469814947858),(577,12470512453668838203410),(581,121510196109458),(636,792729753027223687),(649,1026942225773822109),(658,2028478672963555933725056765018140),(659,2515266406971510306941989988876316),(664,9335147000265996673211),(667,9298240006267967611082),(672,1026944424931295389),(675,1139536064882999453),(676,1085496717980590253),(690,14610325769466728251436),(691,941305654743334944),(695,990912328639144093),(707,194620672491619),(708,194621209395299),(709,16242262243),(710,15705358563),(711,1859767),(712,16443400371),(722,132506990485703),(733,128106460790951),(736,124807925784691),(741,851278747542053002),(745,309519165997612314212440637474),(746,13282160193960348811304),(751,131957033582792),(752,131957033582760),(753,128108541313192),(754,131957033337000),(763,1035942277397692616),(764,1139544312226742453),(776,13577366650333038239821),(777,132506990485680),(778,13429734148749316948012),(779,500916249433730844048614312445708524388418),(780,13429788193594314162220),(784,13688002049638943612954),(785,1139543762403811501),(788,1139531665762648237),(789,1080994218401956012),(790,1135037413930541228),(791,1135039063399170220),(796,133055135768755),(810,9335151511563212128465),(817,12987449133546267672608),(835,13724936101522781667380),(840,138554908754132),(841,1103514965451964596),(842,134706416484532),(843,138554908508340),(862,16443482301),(870,3539038),(871,14351864145614343323654),(872,1035941727305842822),(873,14499438098204019736582),(874,14647012050793696149510),(875,14315123789751604543522),(876,2312442300355490579888528234397714),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,3449143),(881,508963937866612768),(882,3514655),(883,3547451),(884,309517654286876930768894509116),(885,3350793),(886,3186959),(887,1582191371073917348503010435743750),(889,3481873),(890,16617053857906804222975521130776256530),(893,3186967),(896,3514649),(897,3547417),(899,3318043),(900,3383583),(904,98967590600790),(905,9335137992516986142927),(906,12322934001327489499150),(907,14647165183078376472610),(908,14794739135668052885538),(909,8929237562002333360333),(910,3187043),(911,846779546229497995),(912,3186983),(914,3186987),(916,1445681871819456550),(919,423364206314962958),(920,2744623),(921,3547439),(922,1103511116020621519),(923,3186995),(926,3350835),(927,3383607),(929,31131869222130632009891854),(932,3547447),(933,3383611),(934,423371354281492506),(935,1418697662014308402),(936,2842939),(937,1711436585595797564),(939,80273610948675),(945,3547457),(946,3187015),(947,1414180314733232170),(948,3252579),(949,14647165200672710262850),(950,3285329),(951,14942313105852063088706),(952,15052993570294320398402),(953,3318091),(954,70730204205267426326708425),(955,8965964399367460831366),(956,1089992070801252557),(958,3318099),(959,262466865186225991416331452422),(960,100949254004974105169363023),(961,1139544858761240749),(962,28412671679812289194835982),(963,423381797829787665),(965,9335137988668561154249),(966,2028466291749516060052333485178886),(967,1035908187906162790),(969,3187027),(970,1089951383434608754),(972,4169319985712998858769),(973,27506309415048039130251290),(974,1013422079767593006),(975,123709822738465),(976,2515308503280075497729613917339700),(978,8670992143371883397274),(979,1288072926284955665),(980,25300533280),(981,3514715),(983,1630361895557636173),(984,436900847075950617),(985,1080944184179867760),(987,3121505),(988,309520375071023889232731373602),(989,7505387898412236316570225952514146),(990,282280555275775397087943393298),(991,702641815480746012),(993,1053922586415644778),(994,1288077325875019802),(997,1067481768373346442),(998,626471413208890032881827225804),(999,14020088509202183315548),(1000,1139544312227045589),(1002,2271889873848535090615370251567138),(1005,3023211),(1006,3416427),(1008,3481963),(1012,2271899778577775247328590166507564),(1014,3394610777814538125334),(1018,8634058125577939419334),(1019,48384350666807),(1020,846779546028163211),(1022,3383667),(1023,3416435),(1024,3449203),(1027,1612350795918622790),(1029,14942313108601580388418),(1031,9298244509318241714380),(1032,134706416525492),(1033,114363102478407),(1037,3357699279667998572614),(1038,1292566082363998234),(1040,1288082823433101326),(1041,1288079525166710806),(1043,12765709902292852490266),(1045,1288082825849298958),(1046,2028466290842674116885172300431366),(1047,563003285842886688),(1048,21476384800),(1049,3579064711049474424854),(1050,62129319952472),(1051,29319919527915763213221910),(1055,623994626214575619725585899720),(1056,27808651550416138681237526),(1072,80273610948632),(1073,100061531529270),(1089,623994626214575619725585907912),(1090,1058448728716075162),(1104,68725785452592),(1105,130307229155533),(1107,819735405792378934),(1109,837749804301860922),(1110,10551947485560401297437),(1112,927821796849270862),(1114,14315123807345938333762),(1116,981864992377716826),(1118,1008886590141939808),(1121,7785480286),(1123,1026919683100868776),(1125,1540294300318351379),(1127,37783101309060161378582570),(1129,1135006073687965820),(1130,14020088505352482938909),(1131,96768768458795),(1132,37782916774041237999452192),(1133,15089733922307694616582),(1137,175930249486368),(1138,14315123789751940145186),(1139,14942272563556993163270),(1140,13429788193594314203180),(1141,175925820301344),(1143,1139543762806735053),(1231,1441290983744380960),(1232,14905419600110645796898),(1233,12322848430735546228806),(1234,196819561537603),(1235,196819561537571),(1236,1026940026280878283),(1237,113813011112078),(1238,1085496717980852429),(1239,3383655),(1240,2629919),(1241,76473450470734545377042653),(1242,1035951067181686880),(1243,126458870415449),(1244,51681073430560),(1245,131956428636249),(1246,29319845736440270149648410),(1247,29058531360),(1248,19260637216),(1249,16617195862012337906097615701350211602),(1250,3449209),(1251,3088705),(1252,63778654126112),(1253,102816485294234),(1254,563003285842821152),(1255,175929444007953),(1256,1008908577555570715),(1257,3383599),(1258,34155954870293304623497241),(1259,4280081525947423653920),(1260,1585320401054597152),(1261,193520556769360),(1262,1693417239149863000),(1263,51680737902614),(1264,3383390),(1265,9335151511563212128460),(1266,28253782104),(1267,175925820129309),(1268,2842718),(1269,436900847076114464),(1270,436900846807679008),(1271,819754099772031030),(1272,8855473062466563088465),(1273,3481959),(1274,4243233078744483151910),(1275,1139531116543705242),(1276,522479686094930008),(1277,27649802344),(1278,468422743449452566),(1279,1835097),(1280,1058466873409683663),(1281,8412692695292820635790),(1282,1139531114798727325),(1283,508963938806399024),(1284,1026937277300465809),(1285,3547423),(1286,1058448728514674830),(1287,103366643630123),(1288,15033114711),(1289,1094478076094898346),(1290,175929444130848),(1291,8855419025868775497821),(1292,3506270),(1293,1049465718582927530),(1294,2482463),(1295,792729752825897095),(1296,1080949679992578107),(1297,114363101986887),(1298,11806898077660827050016),(1299,10551960998558575099918),(1300,481935743771099215),(1301,11142315338119512449038),(1302,15033565217),(1303,27649245216),(1304,1094477525801844870),(1305,1013423728900579470),(1306,175930249535536),(1307,1711436585125765173),(1308,508966138500808752),(1309,4612194984016065790000),(1310,259998541189180248672323338274),(1311,139104596893867),(1312,562982391833165850),(1313,1139543212648366288),(1314,8412728727934975844506),(1315,3473502),(1316,1139543212648317130),(1317,1085491219751624864),(1318,1139513522008596634),(1319,80273610948694),(1320,3514721),(1321,2892097),(1322,3481935),(1323,1085491219751575712),(1324,3514703),(1325,1139543212648243401),(1326,1445724207111176252),(1327,4612203982415536062493),(1328,423386197420032025),(1329,3383643),(1330,240188780772735502628699062304),(1331,3416379),(1332,2580767),(1333,707150362641645626),(1334,1134987379708313724),(1335,16617053857906804222948496783695994914),(1336,8412728729038447321295),(1337,9335079445721628926112),(1338,3440734),(1339,1139536065151606984),(1340,1139531116141191322),(1341,29319919527920163138961440),(1342,3481903),(1343,3800277003004343885838),(1344,1026944424327389391),(1345,16912449631),(1346,1687647),(1347,63777580482592),(1348,2629943),(1349,270246216762392598),(1350,2810167),(1351,157783609884694),(1352,16980418780),(1353,3449175),(1354,2810143),(1355,28413003779752412666134554),(1356,3383639),(1357,4280068011299847987225),(1358,4612194984016132948048),(1359,2547999),(1360,3800452647788931833870),(1361,34155954829739465353060366),(1362,6980091992),(1363,1139536064883155144),(1364,100062068416566),(1365,123157516853302),(1366,986403780672577675),(1367,3416445),(1368,16980418748),(1369,1058448728581857446),(1370,1062978718233223343),(1371,1400652473420890154),(1372,3383631),(1373,3416411),(1374,11677720622),(1375,7674777888649368436870),(1376,1876063),(1377,123615875086320927223398406),(1378,1785951),(1379,990912328639307915),(1380,1040432130981970062),(1381,8486484121853924925523),(1382,8929260079443331440723),(1383,138548934582331),(1384,1035930179346415677),(1385,1089973374874959933),(1386,100061397041175),(1387,1612350795918393382),(1388,423364755399557134),(1389,1085463728873414798),(1390,1835103),(1391,8634085096041432768608),(1392,1008926173768187931),(1393,932347939015483531),(1394,8892393619499202773160),(1395,1035930179346415643),(1396,51679194169358),(1397,846779546565255338),(1398,132505715417264),(1399,3481969),(1400,1058449279075868826),(1401,1135030266030686301),(1402,1067478470241165512),(1403,3383659),(1404,37783175123059703584325706),(1405,846779545692643467),(1406,4612194984016065790032),(1407,1040445877024571527),(1408,596758434119240261596547211430),(1409,8634058125027579117706),(1410,24361468008),(1411,76171219020309195453202601),(1412,8634062630277010899082),(1413,833263249520951440),(1414,563013731270230048),(1415,1670897591410032720),(1416,4280162592937524740118),(1417,8892380109248801398926),(1418,113812742193233),(1419,1135037413930401964),(1420,15503081558),(1421,7651246166),(1422,102816753819802),(1423,563013732344332348),(1424,4243021385370123370522),(1425,6510264353),(1426,1400645325454360590),(1427,8633918497494601515146),(1428,2028448957264014187361744988487686),(1429,2028404384168011861222355525255174),(1430,206715971444761),(1431,11142315338119445266446),(1432,12281856086),(1433,7651115062),(1434,2213825487468602064910),(1435,936862532081139847),(1436,1666400589322010674),(1437,8633913992245169733770),(1438,1396172513025056790),(1439,21476286496),(1440,1085492868750647503),(1441,11142297321521912561678),(1442,13208332681418425950255),(1443,16242229475),(1444,129207784136843),(1445,1058466322848465038),(1446,129207784038539),(1447,932356186829086859),(1448,206715770167384),(1449,1139543212648317098),(1450,139102985822317),(1451,96216797241383),(1452,1058448728581857422),(1453,24763564064),(1454,63144820480375838162978865977171083298),(1455,139104597278781),(1456,1139531658312744992),(1457,1139544862318485724),(1458,9335110971469111836861),(1459,13651108586233153658962),(1460,9335079442422691348680),(1461,1053937981860438171),(1462,176475307655190),(1463,270246217567698966),(1464,111834973357709642949214290),(1465,1085491219147604103),(1466,990912328639144083),(1467,139104060407989),(1468,130303873360014),(1469,103915594293390),(1470,1139531663749259406),(1471,96218677321870),(1472,788221204657979531),(1473,11585073225236054728730),(1474,1058466873409495179),(1475,134706416476306),(1476,1085481323139809415),(1477,13355960682153647882282),(1478,139102986403949),(1479,423371354281492522),(1480,1044962122311188519),(1481,119861331779730),(1482,1135026963334570077),(1483,170430141227058),(1484,2028463815567242959403672777801746),(1485,1008859098928046103),(1486,1135020363647705166),(1487,8412728727938734350496),(1488,1085491220020134095),(1489,1058466323049865370),(1490,131953073455153),(1491,206715166056473),(1492,131951059410991),(1493,14020088508102268911676),(1494,13577366650333239574576),(1495,3449191),(1496,8412728729038447386824),(1497,72846451646456524242059469),(1498,120410617782426),(1499,1080963428250878096),(1500,8892393619499203035336),(1501,1103507267595632840),(1502,1400645875545751590),(1503,8117553796212002873523),(1504,1026944424931451080),(1505,206715971362841),(1506,1089992070801293514),(1507,3023159),(1508,25234940008),(1509,1914089222441615402),(1510,1085491219147604166),(1511,16616688732438838669006218255830958086),(1512,1085492869623087313),(1513,8892357587952868163744),(1514,15101173920),(1515,1094477526070542490),(1516,123709823721632),(1517,139104060383445),(1518,1035875196986581031),(1519,8486322025257252274310),(1520,6308724768),(1521,106389641527148872540094481),(1522,1058466322915647686),(1523,1139544861244612796),(1524,247725470517559318),(1525,819734300642893839),(1526,819750799357165583),(1527,1139544860908757171),(1528,27649875997),(1529,29319919527920161259733014),(1530,851278746333962378),(1531,1288077324331466777),(1532,2842911),(1533,7785398360),(1534,68727195025496),(1535,436900847076180000),(1536,423388948615282714),(1537,262466865186225991416331493382),(1538,563003285842837578),(1539,1053958323832209555),(1540,8634067138824709456076),(1541,896312544523829383),(1542,175930249314333),(1543,2629726),(1544,7505387856700126030729720984199195),(1545,13356005721448725102666),(1546,1094495670428213395),(1547,423371354281426970),(1548,132502963167313),(1549,13873392827815451885600),(1550,12765628834750780792861),(1551,76171219020335037466517712),(1552,134702725243050),(1553,11326598117525976858630),(1554,10551960980964577091606),(1555,85771570913304),(1556,1012721393541574235948188811274),(1557,7674777888649368625296),(1558,114363102093451),(1559,175930249535520),(1560,8929282598548832723151),(1561,120960977551507),(1562,102815746965565),(1563,157783609982998),(1564,34760085567549062900826134),(1565,936862535235461255),(1566,12214255649),(1567,1085463728604979342),(1568,13577312604388730871887),(1569,106389051217824415813804064),(1570,51679194202134),(1571,1035925232752582790),(1572,132506990280809),(1573,1558296054712582203),(1574,3407966),(1575,71032878431577794735104200),(1576,3121246),(1577,563013732344250428),(1578,1657439569421631592),(1579,68725785452576),(1580,423388396711575574),(1581,4612122919274195189789),(1582,123709354016928),(1583,120411087610010),(1584,12986944728738264907808),(1585,9003065076740997431474),(1586,16443449544),(1587,76473192009122789901680778),(1588,1139544311085883549),(1589,1441220604195110944),(1590,563013732344250460),(1591,4612208495364301111387),(1592,76171219020334487710736585),(1593,123709823844433),(1594,1589839395724034140),(1595,1035948324778795213),(1596,3514711),(1597,423370803921633306),(1598,71032730812578761746538634),(1599,1013430876330262673),(1600,436900847076179993),(1601,123617277192007761833295906),(1602,114363102478471),(1603,16617114724944771795730637837180223498),(1604,12765709907790410670109),(1605,1139539913106481325),(1606,1139544312226996437),(1607,6308626464),(1608,8707921672962785788108),(1609,13355924648406880313355),(1610,8929070911221921120426),(1611,1013430876397740232),(1612,1013430876397346961),(1613,123708816728209),(1614,1053937981860438159),(1615,508963388647661600),(1616,1085497266527731744),(1617,12507189738243388162054),(1618,1094478076094660755),(1619,15089945614031377539106),(1620,2535581007851665260734022372622370),(1621,2332724719933924086383570313297926),(1622,2028384577127457100133599765872650),(1623,16617155297193130492035750076149219334),(1624,4243165518152532705305),(1625,567652471836953652352421959925243681923154),(1626,8486439136441965019275),(1627,579425459663903088503338655944),(1628,19260735520),(1629,1139543762471190740),(1630,1085496718249033901),(1631,1139544860908806301),(1632,522480785271013458),(1633,76171182131347190535807180),(1634,103366642786331),(1635,792729753094414482),(1636,109412029912708484048838735),(1637,1058466873409659034),(1638,986391685037965469),(1639,12684345376),(1640,1139540462862180509),(1641,16617195862012337906097615151594356742),(1642,2028466291749552967052931537059858),(1643,626470808782878213465190285513),(1644,76473450479738995181469900),(1645,2271899778577775247328590166507581),(1646,846813858651195502013163159567),(1647,932341891634348177),(1648,1049465169229701254),(1649,1040428282691272873),(1650,2068998919981883390543564107759622),(1651,120960977616923),(1652,120960976576587),(1653,1288114711418036256),(1654,1085496718383251629),(1655,563001634427633696),(1656,1558314196654506013),(1657,1139544860908757149),(1658,1711436585663037499),(1659,1062978719844114637),(1660,7383693401798483610300883088785451),(1661,13466573562360965169186),(1662,463919145969901623),(1663,1139543762471190745),(1664,70730278001249820706291850),(1665,8929066404872709161106),(1666,103366643761299),(1667,122105197364106410166902818),(1668,175928370495513),(1669,1058449279075721355),(1670,1085497266528559277),(1671,1288079523354746894),(1672,8523422699330979070151),(1673,76171219020326789786992841),(1674,73148646153823889913397452),(1675,1441220607819079721),(1676,76473450479742294387597524),(1677,626467483757186866425871523994),(1678,16443400372),(1679,117269494126185788209430562),(1680,3039326),(1681,9335079442422691332250),(1682,139104597278893),(1683,10551960978765352484889),(1684,8412701700842472407194),(1685,1139544862318100653),(1686,5111763977949803476796947828408523),(1687,76171255940846431783051471),(1688,73148683047312037668053194),(1689,1035947225267167434),(1690,1058466323519676623),(1691,1085481323207401670),(1692,8670987639222433071242),(1693,1630433364417462314),(1694,8412701696994047139994),(1695,936862535503929483),(1696,1058470171206344843),(1697,1040445877025063113),(1698,9335115471769533120691),(1699,1103514961828012178),(1700,1612345298024587305),(1701,11437508310083813433366),(1702,1288077325875019790),(1703,114363101986891),(1704,1058460275534053515),(1705,1094495119531794579),(1706,12212194965348715659298),(1707,9298244509318241714379),(1708,9335137998015148269772),(1709,10551947485560669921312),(1710,1094477525197996179),(1711,2089335797133173826439968242941962),(1712,14757656497436332810258),(1713,1085497268004839597),(1714,1040445326933213319),(1715,123151745212439),(1716,1052283189531956009201350492207),(1717,1135011021960085660),(1718,247724370334842902),(1719,8412701699742960402574),(1720,2176963519569899757590),(1721,231454983200871),(1722,8929066404873044705419),(1723,70729023460506175280332935),(1724,788210208669253766),(1725,123151745032221),(1726,16616688732437931900868043437261340678),(1727,9335047917216977100859),(1728,1058470171944542378),(1729,13872987494496965894240),(1730,623991297351515584661348171820),(1731,13651113095330943262802),(1732,13651113095329265180727),(1733,129206173147179),(1734,1878064824006098994),(1735,1950085030084952102),(1736,1396179110363324454),(1737,1139540460714762419),(1738,29922832695026112912244742),(1739,270246217567830054),(1740,8855139785649448001595),(1741,76171182131347188388020378),(1742,73148092670419289255329931),(1743,133055739748498),(1744,8486511180284925698087),(1745,9298244509316563935374),(1746,68917073748281311054004381),(1747,1135026960717471834),(1748,76473081513331774044364999),(1749,128108541304966),(1750,126458401448070),(1751,13651113095330943262770),(1752,129207784546474),(1753,113259361722383),(1754,100949106390486919353589774),(1755,423381798836502550),(1756,1540279456911474743),(1757,1008892086827352125),(1758,927843788289327131),(1759,1080966175620202523),(1760,1008892084880891931),(1761,106390084249006641569333277),(1762,1085496717980573866),(1763,12987016787981905813536),(1764,8929034874177625145458),(1765,837768498281513018),(1766,8412526042313250930856),(1767,846779546095444138),(1768,846779546095444141),(1769,76473487157030168680571050),(1770,1139543762470928564),(1771,986399381082292371),(1772,9003105586046356021395),(1773,101716571013289),(1774,6862977020473640075402),(1775,1139543212312354989),(1776,842269349196808334),(1777,85768417255452),(1778,119853277724761),(1779,8892375604000980631728),(1780,8264979100320718872634),(1781,1139543212648366256),(1782,100949253964441708053258310),(1783,1053944578930204827),(1784,4746529559774594979481672800354320),(1785,6899884020519520125071),(1786,37782510941183411468107802),(1787,423370803787333661),(1788,1089999761073676394),(1789,7600878270131204579382),(1790,8486321992267675230262),(1791,2028466291749516073564784185065478),(1792,9335151511563211866284),(1793,6899847980176219652230),(1794,1058470170803527855),(1795,9003105611336667021490),(1796,1053969871657287846),(1797,1080994218401956011),(1798,76473413581726355199271084),(1799,788223404620783751),(1800,1053963822531436699),(1801,70729023428980979902275750),(1802,1657386792527913008),(1803,1657386792527913007),(1804,12064621012759039246370),(1805,131957033476264),(1806,13355929156955920621615),(1807,1058466322915647630),(1808,1013423729169260689),(1809,53332622573593),(1810,102260554784826),(1811,131957033410728),(1812,8892366575357960495272),(1813,1080981022584717456),(1814,9298212923638247186507),(1815,96768768655499),(1816,626471413208890032881357258924),(1817,8634058125027780444298),(1818,846779546430816403),(1819,8855364996965891448886),(1820,927841582420713487),(1821,12214255639),(1822,16617053857906804222925970537476907014),(1823,9335156008563756302517),(1824,1288079525166710798),(1825,3506273),(1826,102258474147863),(1827,8670983144970063831185),(1828,120410617364573),(1829,13208386729564038815782),(1830,9298086833846011830353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536570,get4 s2536570 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536570 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x393e41d84351115 0x9747178235043d 0x394e1b48b169ca3 0x98a72ac37f0b61) (w 0x162272bc063035e 0x167c3264e598f92 0xdfc4c84e5b8b3a 0x1a740ea4e5d928a)) (q (w 0x7145724e5f8346 0x394c2f14e61839e 0x398e71983989ca7 0x1e6a732c05b0da1) (w 0x399e21183770776 0x15da734c5c91321 0xdac1b784a508d2 0x17fc02d821a88d3))) (q (q (w 0x12cc066421b8c02 0x12ce4d78806819b 0x2cda735c37d0f19 0x36c43174e6d810e) (w 0x17244c7462f8c02 0x39c62e4898a9cdf 0x1b42739c00f1af1 0x252273ac00507b6)) (q (w 0x39de4b989590842 0x255473cc67912ad 0x39f61e185f49cf7 0x49273fc2151b9d) (w 0x83412e4e81817a 0x100e2018060841b 0x193c741c4170bfd 0x3a1e5b583149d0b)))) (q (q (q (w 0x1c05e81d505dd 0x3a2e31386c69d13 0x34aa746c4770cb5 0x1b1a747c6270d26) (w 0x14646584e918a5a 0xd40764cb181fe 0x261433c89889d27 0x29b433c8dc89313)) (q (w 0x2624004800d001e 0x3400781949313 0x231a74ac59b0012 0x3c0c74e97855e) (w 0x266c33c89989d33 0x1c6638c87549d37 0x341418b80590249 0x218e43188f68eab))) (q (q (w 0x34ca74ec585100d 0x172435245758aea 0x47c6eb83149d3f 0x35960438d649baf) (w 0x181c3048ab51205 0x3ec07c86dc9d43 0x3ee08e850281f3 0x3a5a751c3dd1559)) (q (w 0x3a9618d83170682 0xc4619e82af0621 0x1dc2753c07f04c9 0x69c7064ea9994e) (w 0x3aae26a84209c1b 0x38046ea80910d29 0x3ab627d87548123 0xbba188c1190621))))) (q (q (q (q (w 0x8ec6ea4eaf805a 0x394c1ff4eb18122 0x39262368e489ca7 0x1d4a628cc510ea5) (w 0x19423dbc56b0f6e 0x47c6634eb388a6 0x3ade2678bfe9d6b 0x32a42e984d30d45)) (q (w 0x135406d89fc8ba7 0x32a615182e293fb 0x104a75cc33f0629 0x21b275dca1914b2) (w 0x3c4304ebd8aba 0x21d40048875001a 0x11b43a7830690c3 0x1d3e28184ff01ee))) (q (q (w 0x3c00680090f85 0x240c84ebf92fa 0x244584ec1801e 0x3b0e49d800f001a) (w 0x3b1649e81b911e9 0x3904763c0fd111d 0x39c56a4ec9829e 0x3b2e2c2895e95ab)) (q (w 0x3b3649b83c312b1 0x972763c10f1d8d 0x21b2767c1af03ea 0x240a768c0e701ae) (w 0x22f2769c8f103fe 0x3b56006800f0012 0x213c448816b10e1 0x3b5e07f888882d7)))) (q (q (q (w 0x3b6643380d91219 0x390271dced11c75 0x4250ec24d143a 0x25ac76a4edb801a) (w 0x3c004878e9dab 0x372276ec979001a 0x1cc42074dc9801e 0x1a450e4731849a)) (q (w 0x363e6c786cc943b 0x1e1276fc4570ca1 0x1dc20947858abe 0x39c1724ee186fe) (w 0x3b9607e8d269dc7 0x3b9e1388b5b1c2d 0x1e12394c72906a5 0x7d4125478586fe))) (q (q (w 0x3bae13883569dd3 0xd52776c16110e1 0x11c1034eef82c2 0x24da103c3010606) (w 0xea42ea4ef180ee 0x39da779c6a70d4a 0x1a456c4ef598f2 0x11dc6c44ef784de)) (q (w 0xdfc1e1898a9b13 0x28d277cc411081e 0x58443b4a5d94ba 0xc6618c84f29df7) (w 0x30e647b8e3b1871 0x171209bc507026d 0x71c1314efd83a2 0x43c034814e9dff)))))) (q (q (q (q (q (w 0x99c0aa8c6a9e03 0xecc1d886510afe 0x1c245134c6b979a 0x31ac4a38759158a) (w 0x55421180630a5e 0x289e5e683b10afe 0x289c446832f11b1 0x141c13385a50c0e)) (q (w 0xec42bf81550756 0x2f341ba83b30ca2 0x287246cc94d17a2 0x146c3b74a1d83fe) (w 0x31ae1998c82944f 0x320e5628d2f1509 0x1dba781c23f1b9d 0x17cc35483e90746))) (q (q (w 0x230c3f089c50d02 0x230e3048a4714ea 0x1dc2782c0430411 0x1812783c51f0a36) (w 0x3c141274f0987ba 0x13746214f058496 0x289e28f8a269887 0x8410381970381)) (q (w 0x1cfc65482a31b22 0x27fc5fd41978e96 0x81e08a8a4e8383 0x18f2665c11d1995) (w 0x21b2785c6a50d5e 0xcfc3884f0d82c2 0x20c70f4f0f8686 0x139c24a8b989e23)))) (q (q (q (w 0x2e662448b7489cf 0x353a789c08115fd 0xfbc31d4d4f80c6 0x329c3dc8b5d0ee2) (w 0x1aa43418681073e 0x2abc4e288070d4a 0x29d457789f30ec6 0x9ec52386cd189a)) (q (w 0x2a123dcc5c9064a 0x1f842f84f158106 0x3c661eb8c329e2f 0x21c78dc085149d) (w 0x3c7e4ff8bfe9e3b 0x21b2790c3d71909 0x1d2c791c7591dde 0x5a42a98c569e4b))) (q (q (w 0x3ca608586ce9e4f 0x22846538e590f71 0x26ac2428c4e8f73 0xc02795ca85158a) (w 0x3c964aa82a31e4a 0x3caa2b2c7170ac9 0x27847914717929a 0x2232796c3251e57)) (q (w 0x3dc07e85030a5e 0x388442581651482 0x3cb45428ac507ae 0x25440fa8f271292) (w 0xa1c14187109e5f 0x154c0b48be09e63 0xee427b8ba09e67 0x31dc1ba88d9101e))))) (q (q (q (q (w 0x2a145628453090a 0x2524355894d1e56 0x66279ac3251e66 0x2a7413d82771186) (w 0xc9458f86831142 0xfa43b848c38c12 0x2bbc46d85f30c76 0x1d643af81bd15ee)) (q (w 0x5847778a8b1482 0xdd41cd886d1c76 0x2b142428a8118ee 0x2c7c34088c3150a) (w 0x3cd44a986090b92 0x22cc4a6894b1242 0x3ccc4a485e711ee 0x69c10f4681864a))) (q (q (w 0xdac6d1869700a6 0x2b142298c771106 0x1aac4a68f2b150a 0x24341928f331292) (w 0x18242e48b1e80a7 0x19d433b805312a6 0x1a6458d858d0d02 0x179c0fa83250ca6)) (q (w 0x7d4792890d1e5e 0x14e486832511ee 0x114c2fb836b11b1 0x1a5e0438a4e8d03) (w 0xf5c2448f1d0e2d 0x180a38bca85158a 0x33821e9c61d07a6 0x9741308651010e)))) (q (q (q (w 0xf5c56288a104ce 0x25241e984530d02 0x19421e9c3251e66 0xbc4258ce108ca) (w 0xd5412e826102ca 0x2784450875904ce 0x3ccc4a483d3150a 0x1a0c35243d3864a)) (q (w 0x17244f087b9101a 0x212c13e8a5c8f73 0x180c71085070c0e 0x2b1438b83d71402) (w 0xf4c4a987b9150a 0x1a6458d8f331292 0xc94459894b1242 0x65a38bc65312a2))) (q (q (w 0x11c36d87230e4e 0xc04181802101ba 0x1cfc3a582e11952 0x22cc4908f230546) (w 0x5141814197864a 0x1cfc3a589e11952 0x5164aa82a3064a 0x1c8e54283d71589)) (q (w 0x277a3dcc4550afd 0x2552450c74d027a 0xd520cbc8f7032e 0xf4c3ac8c831142) (w 0xa8c19286ab028a 0x25445a388f712aa 0xf4c2d1819687a7 0x19d20cbc2430e2e))))))) (q (q (q (q (q (q (w 0x141c27b8b0d0cee 0xee452b8ba102aa 0x31dc4418681101e 0xc94355894d08a6) (w 0xf6434b43d38b1a 0xdd41d88d331406 0x212a340c94d18ee 0x13dc52e8e2104fa)) (q (w 0x2a0434085770a0e 0x19dc0968489090a 0x254c30485c9163e 0x179c192894d07a6) (w 0xf4e5428ac5129e 0x15fc2bd853d08b5 0x25241e98f2a8e2f 0x65c34c83251e66))) (q (q (w 0xc940a28f22832f 0x4f41aa414591ee 0x14c0cb814487a7 0x38ec1724053921a) (w 0xc1403188d6832f 0x18c13148a1829e 0x235e2238c769187 0xb9246cc1af04b9)) (q (w 0x299c37083051d9e 0x228246dc70b0e1a 0x22863668a0b0dce 0x96a38dc36f0e35) (w 0x251a520c063035e 0x2b7478f4a8b8a32 0x38ec5b68eee9907 0x14c14b88f710da)))) (q (q (q (w 0x1b3a029c90d064a 0x7d412f4b6d81c6 0x3c7671d82e29d9f 0xd261a383490e21) (w 0x323a78fc5d91bd5 0x10e47544f2384ce 0x3c963098aa69d53 0x3c8a670c02f19c1)) (q (w 0x2d5431e4f2395ba 0x253c5aac5c90d4a 0x254c4e28aef0d32 0xd44143875d0ebe) (w 0x150c133831d0692 0x18fc2638c728693 0x1d7c4e28aef0d4e 0xa1c4a983590eba))) (q (q (w 0x8ec33b868b0e22 0xd2436386c50c0e 0x99c4ab8f230a86 0x18c5ab83048693) (w 0x1c243a5814b1ada 0xc8c07e83510eb2 0x23dc1338349111a 0xd4656e8cce8693)) (q (w 0x70656e86770381 0x70436285071905 0x14c4ab894906a2 0x38bc34b82628383) (w 0xb940d789e1150a 0x1cfc4118947182a 0x38ec1aa87590e12 0xd2418e835191ee))))) (q (q (q (q (w 0x255c2a1890d1c76 0xbec4ef469780a6 0x1a042bb4b57988a 0x2b1434c8c151502) (w 0x1a241a88b57150a 0x7042a186970d8a 0xd2447b8957129a 0x70648680531c76)) (q (w 0x236c0a58e571ae1 0x704446832301fa 0x24344368e3b0692 0x15da0e0c05311ee) (w 0x143c08243499502 0x1a060d782e086a3 0x243415181c112a9 0x38ec5b7469791ee))) (q (q (w 0x99c5f448db91ee 0x97a5abc8f71c76 0x18c0fa894f03a2 0x52c1838a4f0b0a) (w 0xf5c07b811712a2 0x2a1428084ff07b2 0x30e20a5c823128e 0x197c236814b19ce)) (q (w 0x251c36286770cba 0x1b9453387ff1046 0x255465487470e82 0xc8c4468b570382) (w 0x243471d88db063a 0x1a5c029895711ee 0x124c1f48b288297 0x2b742968ac48383)))) (q (q (q (w 0x38c02181c084bf 0x13c42b5856d01ba 0x5340a783071896 0x1c243a58a6314a2) (w 0x70608787590ec2 0x15ac190849314dd 0xd641f484f105be 0x1b843da8eef11d6)) (q (w 0x1c240e088371576 0x208c3f6870b0e1a 0x251c1cd8949021e 0x248429c85470a86) (w 0x141c459894d1296 0x3f440e8ee48383 0x38ec0e0888d0646 0x1a5c0a5825f10da))) (q (q (w 0x14c4ab88f7121a 0x19dc5b140539e1a 0x7060888c7a8297 0x1b5a16fc4af0275) (w 0x37ac0f1432b8656 0x35f45a141e383de 0xa840718149049e 0x6e417082e50532)) (q (w 0x1d644a789d30e7e 0x3cb478683550d32 0x22cc4a58921028a 0x2374486832511ee) (w 0xdd20a2c95700a6 0x1a5e3278aed0802 0xb82385cab705c1 0x7fc4a8481d8362)))))) (q (q (q (q (q (w 0x236e34c894e906f 0x3ca2537c40f1265 0x2d5e36b8ab7820e 0x2e3a5b6c0dd16d9) (w 0x39646a44b6f83fe 0x2e3e1508bcf0dba 0x25225f4cdeb12a5 0x1bc5e74c399e66)) (q (w 0x944125801b04d6 0x1d2417082e505f2 0xc840dc86cd0e66 0x2b7461c88db18e7) (w 0x243447b805311ba 0x236e490894b1166 0x11fc36d81fd0381 0x1974330867b0162))) (q (q (w 0x7063be8c4d0ffe 0x161c0ff8ab718f5 0x66436b871d0382 0x1d246c8881d036e) (w 0x255415186cd13be 0x252c4908c7311b6 0x14c46e88f71166 0x30e418f832115ba)) (q (w 0x2f1c17041c1921a 0xb8246dc1b91c2e 0x14e45c64bbd977a 0x44402489470be6) (w 0x171c2e48be88223 0x8c12785b104ce 0x19f432e4b8d8036 0x2f1e3e381990b0e)))) (q (q (q (w 0x2fa6039806f0db5 0x1b1261cc04509e9 0x186c3274c738d12 0x254c42584651907) (w 0x339e133827104de 0x26bc5c78b8d05c9 0x7f40fb89d30e7e 0x339c1a987290eb2)) (q (w 0x22cc4a5892112a2 0x24845f44b8d8372 0xf4c1724b8f9166 0x299c3708759060a) (w 0x2d0c395872d13a6 0x7fc39489a1171e 0x252c14c82a1171a 0x20da14cc1b91166))) (q (q (w 0xa866cb870b19ce 0x6e415082a30531 0x212c0be8bd28533 0x2534138826f12a6) (w 0x254c0aa8bd287a7 0x1d643f78b5506b2 0x92c39689d3138a 0x2554362868907a6)) (q (w 0x6e44a682a305f2 0xc8c4468543063a 0x236c4a9470b8532 0x1ca636386070c36) (w 0x7fc18381471685 0x299c366872912a2 0x1d143a0874914fa 0x22342a1870b05c2))))) (q (q (q (q (w 0x6e414c831d0646 0xa641518b1a8533 0x14c46e81450382 0x2c6a385c90d11ee) (w 0x7f40fb86db178e 0xb8c1818301015a 0x1d6439f874b0ffa 0x24844a88ce706a6)) (q (w 0x6dc14c88b31296 0x15f20fbc2a10362 0x212c23286511366 0x9c4137815512a6) (w 0x1d641a9835504ce 0x7dc0ff83010e96 0xa644a7894d0e16 0x14c46e81450382))) (q (q (w 0x15ea0fbc90d11ee 0x1a9c1ac84c702aa 0x2c440a4824c8543 0x19744028d210e66) (w 0x1c742c3869912aa 0x252c5de81b10dae 0x52633b894f1166 0x1d6431f879f06b1)) (q (w 0x1ca63a2873f15de 0x66436d80d310d9 0xb8440e82e3036e 0x254c0a481fd0e52) (w 0x1b1c36286070c36 0x252c490895119ce 0x34e2a182991166 0x212c0a4c4651931)))) (q (q (q (w 0x2ef4138826f12a6 0x2b408886da83fb 0x31344ef8c7b0fba 0xa82088c8b31242) (w 0x1f8c3ef8763138a 0x1b1430386771c3a 0xa8632981ad0d8e 0x17cc3ef89c51de5)) (q (w 0x19dc303874f0776 0x150c5628be70d8e 0x1cb62a186c68e57 0x1cb430387291e39) (w 0xa6415089550e56 0x150c0ff81fd0362 0x1a245f342a191ee 0x9c43958ac512aa))) (q (q (w 0x1f6408882a107a6 0x66436b86df0e3a 0x7fc0fe81b70362 0x22342a1870b01a6) (w 0xc741908323063e 0x22cc4a5829903ee 0x14c46e88f7121a 0x65a029c1c1028a)) (q (w 0x12ac34b40d38e92 0x51653b857a8223 0x18145a680571add 0x7de22e84628383) (w 0xbba0fec1ff0601 0xc64067831d1b26 0x1c4401d85070fda 0x186c029828704a6)))))))) (q (q (q (q (q (q (q (w 0xa66486810f03ea 0x306a0f1c28703c5 0x1d644ff82a18ace 0x2b744a489e1101a) (w 0x11762c2866087a7 0x26e401d8d7f128d 0x24341338f310532 0x18c20b8a6e8533)) (q (w 0x37ac5728429026a 0x17fc1dd82991906 0x377c4a6861b16a6 0x254a14cca1914b2) (w 0x184c04943d387a6 0x27fc35444638c9e 0x253c2e489e1101a 0xf4c0298add0d3a))) (q (q (w 0x12ae6078a1487a7 0x1a94354849b0d0d 0x159e67d86188937 0x1862343c2711371) (w 0x17d436f83ed0fd6 0x172450346979c3a 0x31343ee85f48e17 0x2c8c1e9471d8b0a)) (q (w 0x315c48643d39292 0x1c8c2ff472992ae 0x14c34d8b470e57 0x1d6c55786b30c0e) (w 0xc941aa890d064a 0x255c34d8e7b121a 0x1a8a396c72900a6 0x139c3a0c5ad073e)))) (q (q (q (w 0xa743d7860f147a 0x1d4c3598495016e 0x2abc4e28d871b5e 0x1d744d78af70ffa) (w 0xd542c287590eb6 0x248434d89551cf6 0x255c19288b31296 0x253c3948053121a)) (q (w 0x14c34e872d12a2 0x183e2978c9889cf 0x86c300822f1979 0x1cb603b8e408e53) (w 0x186c33b8e9f12a5 0x22342a186c70d8a 0x99c450831d0646 0x27843ac880d06b2))) (q (q (w 0x139c1e9869d129e 0x14c4868947021e 0xf0c36889328e8b 0x7340fa871d0776) (w 0xd64133826304c2 0x28643728e4100c6 0x1a6c4aa890d129e 0x27843ac869d00a6)) (q (w 0x251c029874512a2 0xa640f18ae48e8b 0x2f9a0f1c94d0c36 0x17245f0831d1792) (w 0x20344a781e312a6 0x99c1e984e713c2 0x1d144f0875906b2 0x78e029869d0b1e))))) (q (q (q (q (w 0x18c1308b7d1bdd 0x3dc1ac814f04ce 0x1b943ee87ff0f76 0x16143ac8a19189a) (w 0x14b434e894f13c2 0x25540f189510e8a 0x139c1e980530d36 0xf4c6738c8e83c7)) (q (w 0xa660f188dd09ce 0xd643a2cbe91341 0x1b9414e82a71c82 0x252c4908a1918f6) (w 0x1d3e08781ff1166 0x2cc23a9c5dd06e9 0x1d6448680530e9e 0x237414c895113c2))) (q (q (w 0x279c446429983c6 0x212c232857d02fa 0xd64138826f12a6 0xa644a3852d181e) (w 0xf4c48681e311ba 0x163c39541e389ce 0x129c604429980a6 0x1b044778cbb1742)) (q (w 0xa64562852d19fe 0xa66029869b07a6 0x38aa395cac503c5 0xd2c5be8f15082e) (w 0x129c28084ff0256 0x32ec2bb857b05b2 0x14b467f86c70d82 0x14c34d82990e56)))) (q (q (q (w 0xa660f184e707a6 0x34745d087291811 0x1a7467f88ef0b1e 0x1b0416c80530d36) (w 0x32ea16cc52d0d8e 0x1cd450085ff0cd2 0x19a654286c10e46 0x7fc51581470609)) (q (w 0x1b1c18e866912a2 0xd5c3ac89d30e96 0xc7416c895304e2 0x2374395852d0d8e) (w 0x139c1e9890d0532 0x271460d414783c6 0x17bc3f187df0ec6 0x131c69983bb0533))) (q (q (w 0x161454284531742 0x51c303861b12a2 0x1a6c4aa83d30a5a 0x1cac0f1869d129e) (w 0x385216cc05309ce 0x391c425827d16b6 0x30cc20b85768cd3 0x21c5f38a4f1022)) (q (w 0x69c5bc823f010a 0x181c38d86690c56 0xb6454289530a5a 0x14c34d869d129e) (w 0x1cac0a381e307a6 0x353c2f941e389ce 0x1a74773894e87a7 0x78c46e82d912a6)))))) (q (q (q (q (q (w 0x3c3402981470c0e 0x78e23b8b38828f 0x27ba16ccc230559 0xffa273c33d0682) (w 0x84c57d46698416 0x1cae267856a8e53 0xd323a7ccc505c5 0x1e7e18a831b0462)) (q (w 0x1c1636a87050225 0x98a3ddc6db1341 0xd7c26247df810e 0x98c01f47e386b6) (w 0x99c03181af0492 0x62c05982d88fdb 0x207613c835885b3 0x20de0738c370f89))) (q (q (w 0xb0c19dc7190675 0x22861bf8b448e33 0x26ce03880750e09 0xd324e9c2151d4d) (w 0x21c13249ef855e 0x29be0438b7e940f 0x318257dc0631a99 0x39346304b119c9e)) (q (w 0x1cae3958b110a46 0x2fca588c47719e1 0xa041304b2381fe 0x8446e24b318416) (w 0x2d1603b81509687 0x7141314b5581b2 0x347604b5b850a 0x3c006812496fb)))) (q (q (q (w 0x2e3e0348858971b 0x2ef61a1833f1da9 0x124c1f480731c79 0x13c42798d0f08fa) (w 0x2ffc55d83a31416 0x143c62689eb0d9a 0x24ac4628bf381fe 0x308e4ca889912f6)) (q (w 0x2c8a61bc37701e1 0x13ac2604b238a1e 0x28645ff8c4518f2 0x3266743831298c3) (w 0x2cd265ec9851b91 0x3a2a673c26f00da 0x17ec3e54cf18686 0xf7430147cb80b6))) (q (q (w 0x226c19c899a99f7 0x353e02881249a43 0x35b644d80ff12c5 0xc6a6b8c6cf0fc9) (w 0x1dc26becb7d171a 0x3142290c5210a3a 0x16543514d7f8672 0xbf41264d938b32)) (q (w 0x251c07388f885fb 0x37260848b289b2f 0x336a6f5c6e51a1d 0x336e35886b507e2) (w 0x2aec6f7c3e909e5 0x38f62858c4d13d6 0x492103c119040d 0x2552723c005000e))))) (q (q (q (q (w 0x22cc4a3888d17e6 0x3ae272bc9211296 0x35f2743c00d1d2e 0x31ac7834d7d918e) (w 0x240078eda9d17 0x3b0616888c69d4f 0x287276dc10f11e1 0x2cc5f44a1d84de)) (q (w 0x25fc49687ba9dcb 0x1bf407547bb84e2 0x3bce191883a8dfb 0x3c8e14685dd1dbd) (w 0x3ca608c81151179 0x3952592cb2505cd 0x133c3544e558372 0x283e50785f29e57))) (q (q (w 0x2502796c37f0b65 0x1c42797c93f0c12 0x3c3df4f35867a 0x1b1a79bc00d0012) (w 0x3c3d94f398a72 0x37da79dc00d0012 0x8fc1ff4df782ea 0x14344b04f3d8c9a)) (q (w 0x11c45944f3f932e 0xefc21781bb08e3 0x232c4fa84bf078e 0xdfc2678ee11b6a) (w 0x29d45498a4714aa 0x1b7471e87709197 0x1bc03981410286 0x130473584c29e83)))) (q (q (q (w 0x3d0e2e686a89cd7 0x2ffc36e85090ee2 0x1bc735814101be 0x278440684cf00e6) (w 0x37ba735ca751526 0x142c5ff8569027e 0x31343da8abb1cd6 0x1d9a6f7c4cf13c2)) (q (w 0x143c60e476783fe 0x108409e84f09cd7 0xf2427a4f4588ee 0x8bc5be4f47821a) (w 0x39ac4444f4983da 0x6e47254e6b9232 0xf0c07f87989e97 0x245c74f891a8f33))) (q (q (w 0x5740b3883a9e9b 0x246c0ff89929e9f 0x3d4e720891e9ea3 0x30927aac0771215) (w 0x1bac00c4f5782ba 0xf740cd4f598a42 0x3d760bd887a9eb7 0x318626880d918c1)) (q (w 0x3c00680091171 0x58c0ae885e9ebf 0x3cee4c08f3a9ec3 0x27b27b1c4e110d5) (w 0x1cb44b14f658866 0x25747af4f679236 0x10d427088389ebf 0x3da62b5856d1ec6))))))) (q (q (q (q (q (q (w 0x21fa753c8531d4d 0x2bcc5ff4f6b89c2 0x2d5443f4f6d8ac2 0x21ac6de8bf69edf) (w 0x255c7b789449ee3 0x3dce79789449edf 0x3dd64ab8e7b0d69 0x29d45748a9319b9)) (q (w 0x34e61eb8d3899bb 0x33764f6842919b9 0x208a10dc61b0435 0x39d27bbc421152a) (w 0x27dc31c4e75969a 0x47429c856f062a 0x27de7a989668c73 0x3d4e48f810f12cd))) (q (q (w 0x3de64cd8bfd1331 0x3dee48f81ff132d 0x3a627bec2190c09 0x24d274cc00d0012) (w 0x53403b8f55021e 0x1e0c7004f5582a2 0x37a66f4890e8f07 0x243a7bfc5d907fd)) (q (w 0x7527c0c88901fe 0x3a6c6d74f83806e 0x37e27c2c9991326 0x357c6c74df98c12) (w 0x3094411888e9f0f 0x226c5f989629f13 0x24b4464897f1332 0x3e3629187ce9f17)))) (q (q (q (w 0x3cda7c7c1910c09 0xba41894f37912a 0x39342918e4e9f23 0x393e5ff89ed1c9b) (w 0x110641d84411135 0x100a708c3f71c21 0xb7456a42418482 0x2b561b68c708807)) (q (w 0x3832638c55b1b69 0x155c6f64db585a6 0xd462a683509bdb 0x3d1a2a9c5531ead) (w 0xdc45d94e0d8ab2 0x3b862ad8ee09767 0x2b922a8c5511885 0x14ec3e64ae59cb6))) (q (q (w 0x310e0d38e8e8f9b 0x32b2234c4a308d1 0x3047444cad8312 0x1fa62cb87e89d13) (w 0x2d522b2c5970ac9 0x157454b455b8ab6 0x2d560b28ef6952f 0x159a0acc1590f31)) (q (w 0x396c1cb45678b2e 0x1e662aa8ef8872f 0x2c8a5e7c18b179d 0x157c6db4b238a9a) (w 0x18e61a286388abf 0x3aea6dbcead062d 0x153c3954e8f8aae 0x15562aa8f448a9f))))) (q (q (q (q (w 0x11822a6c54d17e5 0x1a243e644618aae 0x1cae1928a5c8aaf 0x4422acc5591e01) (w 0x57459141119cb6 0x15360ae854c8f9b 0x340252ecf851319 0x2c2424684a506de)) (q (w 0x24bc07889209647 0x3a6c5e14bf386b6 0x258a680c87b12a6 0x8d45be4ead9c2a) (w 0x1b144778e3e9d77 0x87277bc1ab154e 0x18244b74ef9845e 0x2aec3ff8cb29e03))) (q (q (w 0x39de0678e769967 0x38aa7a2c4d51071 0x204434a85770e6a 0x138a715c52d17ce) (w 0x24327a3c57f18ba 0x397c1774f579c4a 0x2ff47344e5f859a 0xb7c2bd4f85954a)) (q (w 0x57c41d42df8a7a 0x25d45798c508a7b 0x55c44d4f9392e6 0x15f44d48bc49f2b) (w 0x309c0ab853c9353 0x15fc3ba8f4682af 0x1f8c490453d97aa 0x1f8e11f862e8eeb)))) (q (q (q (w 0x64a5eac52d0af9 0x133c4884c27856e 0xc6b04f97921a 0x2a947c28e6e9ac3) (w 0x21ec6df8bf69f0b 0x394c5724f9992a6 0x5ae7a7816a9ca7 0x22227a7cf851ef1)) (q (w 0x3e1648f891118b6 0x21ea7cdcf6b12e9 0x38a47294f959f2a 0x12e0258cac9c53) (w 0xc12656cde31121 0x108a6f1c26103ea 0x3f41814f9d84aa 0x3ab44af4f9f865e))) (q (q (w 0x3e860fa83009d5b 0x714709ce1304b9 0x1c442678ed49f47 0x3e9e33e8a3c9f4b) (w 0x2df27d4c1af1675 0x36443d4fab8416 0x3ebe0c8862e9f5b 0x3d3a125c2710495)) (q (w 0x39ba7d8c56113fe 0x5ec4334fb38842 0x3ec634d8fb09f6b 0x3ede18b83431d0d) (w 0x83e7db820f1d0d 0xfa743c3d91279 0x15344c74fb78956 0x24a44bb889712be)))))) (q (q (q (q (q (w 0x5a47db454d9182 0xc5415b81909f6f 0x13b45c54fb9862e 0x320462289990fba) (w 0x264c0fa82b9189a 0xd146858317062a 0x1f364b187cd1136 0x142c28485cd0ee1)) (q (w 0x3546408aa50dba 0x23244b187cd01a2 0x1f3601e897f125a 0x16c28185071901) (w 0x320618e8f329717 0x21ec3e68b8b062e 0x26347d885611376 0x1dc46547cd9f6e))) (q (q (w 0x140c2fd86c09197 0x2a1c2838a170cee 0xc741a2887b0f62 0x3ee4633831b1376) (w 0x15843e687b3056e 0x3e2a3d8cfb71f62 0x46409087cd8d36 0x4543e64a87807e)) (q (w 0x1ec454387b3023e 0x3edc7ae8fb7007e 0x245c62c895e8f63 0x2a1e03e8d508f9b) (w 0x3e1a5c5c4cf028d 0xb0c05783210f76 0x264c7a88767060a 0x1b9c4bf892d1192)))) (q (q (q (w 0x1eee48d810f0d9a 0x2a1c21489bb13b5 0x250403988590f76 0x3d9c62c882b0ab2) (w 0x246c01f856112c6 0x1b944f087b5007a 0x16ac2094d519432 0x25042fa807704a2)) (q (w 0xf741ec89931ea2 0x91c60b43dd8776 0x226c0a783231bee 0x140c29c8dbf0b57) (w 0x1ccc3ee8d5107ba 0x1b3462686e514b2 0x3ec448d803f1432 0xf767db898d0f62))) (q (q (w 0x2a1c2148b8b13b5 0x1cc4a088590f76 0x31140a78f670ab2 0xf448d803f12c6) (w 0x1b944f087b501ee 0x16aa2acc98d1432 0x286437285590236 0xf7407b891b007e)) (q (w 0x3d0a1eec7b11f6e 0x312c2848f411716 0x38f43dd85e70efe 0x20ac087807300de) (w 0x23244b18f6718b2 0x29c48d897f125a 0x1eac37289e1101a 0x3d4438e45599432))))) (q (q (q (q (w 0xddc4a08be51326 0x51c4cc84bf1dc2 0x14041dd846d0912 0x2ffc21485070a06) (w 0x286463c8a5913da 0x1ecc2b085591376 0x11142e68aa48ab3 0x1cc03786cf0f12)) (q (w 0xfbc0a7806900ee 0x28644f68bff0dca 0x3dc053892d1192 0xf743d985591716) (w 0x3edc4c687b1007e 0x143c6e3407382d2 0xf764998947111a 0x15661098ccf062d))) (q (q (w 0x10f428486ed1169 0x27b45ff8be300f2 0x1e64f087b51eca 0x390403c801b0f99) (w 0x20d4494891712be 0x20344f68d930872 0x2e2c50c86e513c2 0x3a1c2814079807a)) (q (w 0x3d945ff8507106a 0x156412180791716 0x156610b8f0880f3 0xf7203cc07900e5) (w 0x1ed441a84cf0da2 0x30b449e43dd93c2 0x27ac2d5c4290866 0xf7444b895f0a1e)))) (q (q (q (w 0x14402c81190242 0x1bb65c5883487bb 0x1bb42d589b713d9 0x1e603c856107ba) (w 0x21da1eecccf1f71 0x10941bb84c301b2 0x10a44f8893d0106 0x28644f68f6518f2)) (q (w 0xf7437689b7028e 0x16ae03c80730ac2 0x1dfe10a82b70635 0x298c21287b50cc5) (w 0xeec3cd84f506ee 0x133c52746638da2 0x3aa3c4c78f106a 0x311445a801b0df6))) (q (q (w 0x252c4468e3d1a1e 0x3ae50c86e5128e 0x133c27084d709ba 0x29d45d789a5106a) (w 0x253a37dc2dd0b92 0x257c44b850f1d6e 0x3dc08f81150df6 0x16ac03c8789014e)) (q (w 0x198c34d8acc8df7 0x3d944f8893d0106 0x2e2c07b895f13da 0x1bec376894f0b56) (w 0x2b445f0466380e6 0x16ac3c48663022e 0x1e637d80790dda 0x3ee22d5c5390a01))))))))) (q (q (q (q (q (q (q (q (w 0x5a403c4663868a 0x15844dd8bfe80f3 0x1bee3738de28ddb 0x7144dc82671c5d) (w 0x84c18b820f063a 0x149c24e8bfa8f13 0x2a941908a3c8f37 0x27843ac8d0911d6)) (q (w 0x2ffc3d8c50910f6 0x2e2c49688c90f77 0x258c08787cd9c7a 0x26de4c087891236) (w 0x22d400d80af0d9d 0x154c28e814f0e9a 0x232444d8dbf0646 0x2864372897f125a))) (q (q (w 0x49c3cd451d9236 0xf644a085510a3a 0x27b428383ef0a06 0xf44bf892d17fe) (w 0x26ec27289e10f6a 0x1aac2b08789136e 0x3ee228ec98d1302 0x1ec44b145539902)) (q (w 0x27b41f7892d1192 0x30440a7474d97fe 0x10944c980630b0a 0xddc1bf894107ae) (w 0x12244a98999097e 0x30cc28083bb08da 0x27b428384290e9a 0x286463c86e517fe)))) (q (q (q (w 0x26ec62687ff0fba 0x154c48d87b30ac2 0x1cc03c898d0a3a 0x285c37640739f62) (w 0x1cc03c81190242 0x258c3e6891a8a3b 0xc8c799455381ee 0x154c08d86ed9136)) (q (w 0x1e44c6851d1236 0x285c5ff451d80e6 0x1eea2a9c115023e 0x24b446489631c7a) (w 0x26ec2a9891b01ee 0x1cc28e87b30ac2 0x1bb23a6c079131a 0x154c48d874d022e))) (q (q (w 0x158428e87b31376 0x1e47ae807300f2 0x1e605887bc80e7 0xbca28ec3d70da1) (w 0xddc3fa4553981e 0x232c07888ef1116 0x364c2148881113a 0x141c2878b9517e6)) (q (w 0x2ffc63c89c513da 0x29d42a68c23099e 0x27ba2a6ce571432 0x2d4c18d83171b8a) (w 0x153401f46ed8432 0x2e5444a87888a9b 0x1e247cd474d8a1e 0x133c4a6888d17e2))))) (q (q (q (q (w 0x15844f0874d17fe 0x1a6c5a386ed0a9a 0x62c0c686608a9b 0xdf43b886dd0e9b) (w 0x108407880e501be 0x181c2f9479b88ee 0xc5c36384ed03ea 0x26546f78345029e)) (q (w 0x1b943cd899d119a 0x31343ee880118f2 0x29d44e28d93105e 0x15ac28585090a0e) (w 0x2ca23d8ca1914a2 0x3c407280df073a 0x1ec4460898f0842 0x27146c989ed18f2))) (q (q (w 0x15ac285850914ea 0x34ea3d8ca1914a2 0xc5c36387bb83ea 0x25444ab8585068a) (w 0x141c3d8894f12aa 0x31e42b5882f17e6 0x31343ee8a1914a2 0x11f41f886f48f63)) (q (w 0xccc6598c6d0cba 0x31347ba8f9b1cf6 0x278440f8a751002 0x1f364aa894b1242) (w 0xc5c0d187bb1ba9 0x2732107c20f068a 0x83c7cd850d0f9a 0x25344aa89510b0a)))) (q (q (q (w 0x133c26b84dd129e 0xfc62687dd0f62 0xf417b856105ba 0x26744c28788841f) (w 0x26444bc87888f63 0x25343c489568f77 0x142c3d887bb0f36 0x20bc5f98d930a12)) (q (w 0x286463c803d17fe 0x1ec653a8801138a 0x3e6c73d860718dd 0x3cc43c48e2f1cc2) (w 0x15843d884cf129a 0x1cc10782130622 0x20bc7b7420f8d36 0x3dd23d8ca190dca))) (q (q (w 0x1ec42678f9b0a1a 0xfc2b089e1103e 0x1ec414382608f63 0xc442cf831d001a) (w 0x2d4c5a68e751b8a 0x83c10c86011a16 0x1a6c5a380730a9a 0x1b741cd8520841f)) (q (w 0x1fd407280df0732 0xfc465893519ba 0x141c214878911de 0x316c5ff89ed12ce) (w 0x1cc376888f12c2 0x256c4918b47007a 0x25944af895d116e 0x83c4a384cf0d36)))))) (q (q (q (q (q (w 0x11141cd8cb48623 0x53c03180690846 0x37c36e87050f22 0x232c49a8cdd01ca) (w 0x256c491803d0c62 0x1ebc50c86e5116e 0x25844af858517fe 0x27b42148c4d0fba)) (q (w 0x1bd201ec947099e 0x197432d85cd016e 0x238c28d86790d46 0xf446f878912ce) (w 0x203440087dd0f5e 0x29d46268bff0eb2 0xb744b089e10b0a 0x25744ad892305ee))) (q (q (w 0xf64a384cf12be 0xc744b3867918a5 0x18046858b530c0e 0xc44093803d0432) (w 0x1a6c5a3820f12ca 0x16c69f403d80e6 0x86603d8ada841f 0x259c4478af31afd)) (q (w 0x153658e8e5e8623 0x253c4a885850f99 0x27ac26784d709ba 0x1bb62b08af317fe) (w 0x19841ce867d0de9 0x11dc25f80a71982 0x26744c88a6d0b0a 0x14242858f3f12ae)))) (q (q (q (w 0x27b44178bf31b26 0x271450c8c7917fe 0x27aa37aca751002 0x254428685850f9a) (w 0x13747cd894f12aa 0x1bd637a84cf09ae 0x27aa22ec47708b9 0xf723c4c50d19b6)) (q (w 0x854701403d807a 0x158437a43dd8efe 0x1dfe3b183548deb 0x36141ac822906a9) (w 0x1d64285899d1262 0x2ffc4178aa517f6 0x2714150479193c2 0xa864f0875914ea))) (q (q (w 0xa823d8c7591835 0xf40a382a1899e 0x31ec454403d80e6 0x310a3ddc1890316) (w 0x86e10d8b530462 0x2ee23d8c80d0f61 0x10741b4837107f2 0xa8403947cd8fea)) (q (w 0x112423542a1828e 0x207c3c4444986de 0x8ac51e478993c2 0x33bc47186a30d66) (w 0x1d6428d8679064a 0xfbc4f0881f101a 0x972465c9ed17fe 0x367246fc287038a))))) (q (q (q (q (w 0x3ee2498c05b0016 0x397425f47f98ff2 0x3ee44988316936f 0x2d82498c03d199e) (w 0x3c924f7cbff0a0e 0x285e72d89f18d7e 0x2a1e1b9836b107d 0x2b465fe8c571239)) (q (w 0x19842fa82f906a9 0x1404281846d0776 0x1d6440087dd0a0e 0x29d46268bff0b0a) (w 0x267448f899713c2 0x21f2568cad11322 0xc944f087591a12 0x51a5f0cbfd123a))) (q (q (w 0x140c23683d7136e 0x2ffc63c85070a02 0x24c45688be11432 0xf64988b8b007a) (w 0xf2168c2d117dd 0xf64988b8b13de 0xf2498c3470271 0x133c72b403d8d36)) (q (w 0x4645ca803f17fe 0x22e44178a6c936f 0x2f8608a8f6c95a3 0x1bb44aa4ad195a2) (w 0x2b442678207128e 0x26dc17b803d05ba 0x2ff44b34207807a 0x81c5c5879112ca)))) (q (q (q (w 0xf408c8f6c840f 0x259453583108ddb 0xc4617b85610dea 0x1bb601e82dd0dda) (w 0x3dac43e8a5f1959 0x464663826710de 0xf42b0800b00ae 0xc4437684e1040e)) (q (w 0x81e150803d05ba 0x29b419c852318a1 0x47c09087bf0f2a 0x316c44c4311823a) (w 0x2b3c60b81ff1ef6 0x30b2376c5611f0a 0x8644f68e4f0852 0x15c08d86ed007e))) (q (q (w 0x61446546ed81ee 0x1e5453687570f1e 0x2b3c1aa41859156 0x15844f08f850eb2) (w 0x1bb40c2c185022e 0x81c1888b8b0622 0x37d2103c03d00e6 0x1e545368a4f08ee)) (q (w 0x2d2407b8be11172 0x252c3c44311968e 0x13744a38e7b1242 0xc447cd84cf09ae) (w 0x1cc2f386310ac2 0x1eda188c03d040e 0x293c19c8523099e 0x47c3df879514da))))))) (q (q (q (q (q (q (w 0xf45a48311023a 0x30e2188c207168e 0x26444ce879b08ee 0x1bb6417850917e6) (w 0x25944b388cb14d5 0x53c376892312be 0x200457983ef1b26 0x20343728c790f56)) (q (w 0x286453a8bff13da 0x3dc2b087bb13c2 0x2e2c01e8311028e 0x2d240c246ed8622) (w 0xc443768b8b168e 0x27bc0c2c03d040e 0x1eac05884f0840f 0x2864075850f188a))) (q (q (w 0x3ae4a38921111a 0x3dc16e8a4f0232 0x135c27084cf007a 0x3aa188c20709ba) (w 0x3dc16e8311022a 0x135c27084cf007a 0x27ba075c20709ba 0x47c0908a4f099e)) (q (w 0xa840c2803d01d6 0x79c6238650807b 0x2f40608e8905de 0x16402886d081d7) (w 0xf634d803c830b 0xf2103c41707bd 0x161473e403d82d2 0xc460418ada8543)))) (q (q (q (w 0x357a238c47b08e1 0x214368447b853a 0x121454046ed87b2 0x1d5e2ae89508deb) (w 0xbba3c4c1e90529 0xf5c6b7478f85a6 0x1e56251848c8f23 0x327a3cdc55d028d)) (q (w 0x10a437147bb898e 0x3c3413887bb0aee 0x172455e8add04be 0x15744a9869d129e) (w 0x35a440a86a48dc7 0x1b8c5418e7b0c12 0x253c4a985850b92 0x1d5c16e855d1666))) (q (q (w 0x1b8e55e869d0d36 0x33fc0aa86070531 0x97c5d0857d098e 0x2a145b983bb08a6) (w 0x14bc0bf429995ba 0xee40408b9f0756 0x220c6ab8a871712 0x2ccc4a785850532)) (q (w 0x1b8c5b984530aba 0x1a6c3ab8ac105ba 0x2b74542869d11ae 0x34741b58d228533) (w 0x1b0465d830d067e 0x1b8e560825f0d8e 0x254c2c285c9119d 0x2a0c2ae8b33129e))))) (q (q (q (q (w 0x1d5c16e8e0b0dc6 0x2b7434e88d70d36 0x98c1338a0703ea 0xa64043879b039a) (w 0xcfc77b47bb950a 0x2e2414388830012 0x98c10587bb08a6 0xa640e68087140e)) (q (w 0x2b7434d869d11ae 0xa663cd8a851582 0x1814661830d17cd 0x34a439a858f07ae) (w 0x321422684471502 0x1e6c14c83d716e6 0xa6656e8ac1150a 0x11360e680871675))) (q (q (w 0x3eaa3ddc16110d5 0x7a6131826503d2 0x220e56e8a811909 0x255214cc2991589) (w 0x157452748ab95f2 0x232e2ae894e9173 0x319a467c55d12a5 0x382c3714923856e)) (q (w 0x1c6c08f82b70636 0x1e6c5628add150a 0x1b8e14c88b90d36 0x16142e48b051825) (w 0x207c1bb84b2936f 0x141c53887cf083a 0x12ce2c28add1866 0x39ec25983bb136d)))) (q (q (q (w 0x1b8c541855d12aa 0x1a6c5428ac10eae 0x22e446788cb158a 0x97c61944b38532) (w 0x22e425983d71a5e 0x2b1434d8b470532 0x4846ce425f950a 0x14a424644b38016)) (q (w 0x1b8e56e85050a06 0x2b1400583d9030a 0x2a1414c825f0d36 0x34cc5778c5484bf) (w 0x2be44ee83bb102a 0x1f3e2e48609098e 0x1f6e2f787db0c75 0x20563048b0f1b0d))) (q (q (w 0x69c11f881117cd 0x18aa4dbc52d19fe 0x14b467f89b71862 0x2f124f7cadd0e36) (w 0x1b8a52fc36f07f2 0x22e41ec8c2d0d36 0x97c56e84530532 0x7bc07546e3958a)) (q (w 0x2bb423585e318be 0x109455f80951dbe 0x2ec498800e81d7 0x45c10f85ab11be) (w 0x3c5402f817f0c72 0x26dc6d6842501d6 0x2e842be8d590d36 0x31dc56082990a5a)))))) (q (q (q (q (q (w 0x2b1412f8add08a6 0x34b2075c6e30016 0x31dc56085750e46 0x15d65628add08a6) (w 0x34cc5d887231a25 0x31dc5608a4b0afa 0x24c65628add08a6 0x8fc11a8db70f35)) (q (w 0x34dc04a81811ca6 0x368c6d585dd0112 0x14a41ba852f101e 0x31dc49885751742) (w 0x2b045628add08a6 0x36ac04a8de68303 0x60428e8be50112 0x2c56084530532))) (q (q (w 0x15d45d085290dc6 0x2b1412f80eb1262 0x3c540bf418195ba 0x14a41ba852f1b46) (w 0x3ac49885751742 0x604560845318ee 0x1b8e12f8add158a 0x18146d582551bcd)) (q (w 0x1b8c391851d17ca 0x2e8429481810b1e 0xa6407589310aea 0x2b1412f8add08a6) (w 0x16746ab40eb9582 0xee46ab4181907e 0x97e69983d70302 0x192a14cc215051d)))) (q (q (q (w 0x2a1228ec59d0b3e 0x140a075c69d01d6 0x212a371c3d9185a 0x233c139883f8aba) (w 0x24362ae890c84e7 0x18ec3fd8763139d 0x157447b49cf8b92 0x157458d4a6d81d6)) (q (w 0x15d4789817e950f 0x171c51c45759172 0xbc55e85c504e6 0x2bfc7898393010e) (w 0x1d5c46786090b16 0x22ae2ae88aa9473 0x15d44678a391196 0x131c45c879b0ade))) (q (q (w 0x2b742be87571506 0x13fc1dd8a85158e 0x28e62ae80528aeb 0x15d63cd8b750ae9) (w 0x17142128df3180d 0xec41dc80c3018a 0x97c45588ce957f 0x138c1dd8abf1196)) (q (w 0x15d4251848d178a 0x2a0c54284c70f36 0x34c22bac7570b16 0x48a455ca850e46) (w 0x2477b8347067e 0xbc2e285d70bb2 0x3ac34f8aff0726 0x15d44f789b70b16))))) (q (q (q (q (w 0x2a145608add1156 0x2dd451c41238a02 0x1b8c07581231172 0x171434f4123950a) (w 0xec4576842503a6 0x48c25184e30772 0x22ac2c5857513de 0x2b742bb8a8501d6)) (q (w 0x18242c287da8247 0xee64f287f283a7 0x9cc2e38efd1579 0x233c3048bad0c76) (w 0x1f6e2ae8e7a8aeb 0xee626383b90ae9 0x232c2ae87cf12a9 0x1e6c5ba88b90772))) (q (q (w 0x128c56384ff082a 0x114c46784550852 0x2b740918ac11502 0x162c3ed8a83150a) (w 0xb3c25a43b98eae 0xc7418982bf1842 0x2abc2f986b303ea 0x15d43f787f115ee)) (q (w 0x2dd41dd84151172 0x10a40758ac709fe 0x162c5608a8108aa 0x114c46787570c12) (w 0x12d65428add0246 0xe4c20a84b31171 0x12ce1ec84b2882b 0x389c18981a3057d)))) (q (q (q (w 0x9cc12685c503ea 0x109c55e8063005e 0x114c22a80eb1aca 0x13f450747cf95ba) (w 0x1acc18e87cf0776 0x1fc43998af7155e 0x22e42ba87fb0fde 0x10a425a8487082a)) (q (w 0x162c5608a8108aa 0x114c46787570c12 0x2a142598add0246 0x74c67488148967) (w 0x10a42ae85c912aa 0x2b740918453119e 0x1d5c3ed8a83150a 0xee4259879a83a7))) (q (q (w 0x1f6c54181d31196 0x9346c5863e83a7 0x2014401873315de 0xee432d8a868773) (w 0x18c0438abd04e6 0x2e1420a81951696 0x233c22a84290f36 0x30cc56e812308a6)) (q (w 0x2a14500846d0e46 0x34bc5a385a30b06 0x48c22987db03a6 0x5fa0e9ca8515ba) (w 0x29cc22a879b0c72 0x114c0e98ac113de 0x2b145428add0246 0x233c0aa8ee68247)))))))) (q (q (q (q (q (q (q (w 0x30cc64288b883a7 0x14a1dcca850dc6 0x22e41728b990806 0x98412e8087035e) (w 0x1d2457b85f303ea 0x74c40c880d157a 0x182451d8b5104ce 0x232c12f83bb119e)) (q (w 0x1a642be86e30772 0x2a1409180eb15ba 0x131c541875714da 0x1a6457e88ca84bf) (w 0x97c2148453119e 0x2a140918add098e 0x232a12fca830eae 0x55441f8699139e))) (q (q (w 0x15dc2bd842908aa 0x2e8446786090246 0x2a0c56e8a8504be 0x29fc55e425f8eae) (w 0x100e41f815514da 0x21c0bf8c151171 0x280c04a80630806 0x15f423583b115da)) (q (w 0x2a1434c88cb0dc6 0x97c2bb81231522 0x4ac5fa440395ba 0x1a2462f86c518c6) (w 0x2a8a095c699090a 0x9ce4678a6d04e6 0x21c45c8b991471 0x48c0758273157a)))) (q (q (q (w 0x2af2139c063150a 0x280c1398083193e 0xdd420183b1119e 0x1b8c46588d70256) (w 0x15f426381550d32 0x48c54880eb0aee 0x4ae5428add04be 0x9ce22385571501)) (q (w 0x2a14095840388a6 0x48c56e825f1522 0x280437a83b88257 0x4ac5428ac10e46) (w 0x48e562812315ba 0x2b74297855d1119 0xa5c340412b8246 0x1e6c2e3831b0b8a))) (q (q (w 0x27142f981f50d4a 0x207c412874915ee 0x233c30486b11052 0x1d5c56a83bb09f6) (w 0xe345f2841d0b16 0x141c075869f0fb6 0x29c42968a8314da 0x14ac5608375150a)) (q (w 0x97e56e81230a52 0x3c721dcc2550111 0x74c2bf4415852e 0xe3c45c86ed157a) (w 0x2b041ba8a8514e2 0x2b7409185290a56 0x354c48641d39196 0x2a0c28381d311aa))))) (q (q (q (q (w 0x4ac0918add0a5a 0xce435b444784be 0x14b40958a830a0e 0x19d2259cadd0246) (w 0x27143528677082a 0x3ac41488250e92 0x2a0a20ac25f14da 0x48c56e852d0672)) (q (w 0xad446344b58256 0x2af404382831172 0x1ad433b867514fe 0x193c04a883f096a) (w 0xf6420a84b30c0e 0x17740318bcd09ee 0x368c0aa85c70766 0x29b42838931183e))) (q (q (w 0x2a14538852d1506 0x14a42958ac106ea 0x16344658add0246 0x243215ac25f0d32) (w 0x235418e84fb194a 0x122420a8bab088e 0xdd428383b103a6 0x4ac294852b1582)) (q (w 0x1a6446585c90b1a 0xad4467860904be 0x2b742968a830eae 0x1d0c55e41d38246) (w 0x28c40fa8e3b010e 0x243433a8317052e 0x1ac446a831d0cee 0xf6403184151756)))) (q (q (q (w 0x107421284f709f6 0x233c2e4860903a6 0x3ac3ab858d056a 0x14b45418a6d0a0e) (w 0x2a140918ac114e2 0x1a64465812b15ba 0xee4302412b84be 0x1cac48641d39a82)) (q (w 0x141461688b91aa6 0x99c04a81d30cda 0x141c2d283970c0e 0x220c70f852d1506) (w 0x14ac1ba8be50766 0xf5c6998b9f0a52 0x29c412f86990256 0x2b745608a850246))) (q (q (w 0x14c5d38ebc83a7 0x30b440688b91aa6 0x19b42d68505135e 0x233c66185c90b06) (w 0x2f94441837703a6 0x1a64465812b07ae 0x14b4294852b01d6 0x2a140918ac114e2)) (q (w 0x1812075c25f15ba 0x150c0bf41238eaa 0x3ae0758ac48257 0x21ea0e9c1b905c1) (w 0x3eba12fc85902ee 0xc6a0cec195033a 0x8e403042b58ce2 0x2eaa04ec09d0146)))))) (q (q (q (q (q (w 0x18242f940a38672 0x7b411782988473 0xa6632786010c96 0x25444a980a312ad) (w 0x84c5ef4397911a 0x105607589e08773 0x21fa223c9e908c1 0x43c27844b381ae)) (q (w 0x3ac50c44b581d6 0x24da295ca5109fb 0x5a44b7455d82d2 0x1a060758cee8aeb) (w 0x223a376c0eb13d1 0x58442f46f582b6 0x1cae0758bfe8e47 0x1cbe07581b90e5d))) (q (q (w 0x25ba3a1c16912b1 0x111e0758937088e 0xff61fe84011771 0x1d5e0b281611071) (w 0x215a3cdc1b505c9 0x3ac4f547cf88c2 0x1c8e0ad87228fb7 0x258a3f8cf0112e1)) (q (w 0x304a3f9c9350866 0x1cb44ac47fb8786 0x200e0b288488e5b 0x224240ac2671cb5) (w 0x3bb240ccf611af6 0x186c309482582d2 0x20fe2198f5c9053 0x210a441c15b113d)))) (q (q (q (w 0x231a455c8550372 0x3dfa45cc2b30416 0x1ca43bb48cb8342 0xc5c45c83148eef) (w 0x233e0e88a1e9173 0x24423dec4d70f79 0xa1c77f48d59f6a 0x24c608a8194921b)) (q (w 0x251449f8f2f0be1 0x4540c88312935f 0x1ca639487771462 0x25d23bbc1191261) (w 0x45445849318fe2 0x84c0c849b78232 0x99c18e8dce939f 0x35c43d49e186aa))) (q (q (w 0x27ae1338ee893d3 0x27be4c681b91209 0x2d12501c0eb14e9 0x323a507c0eb151e) (w 0x27841ac4a1981d6 0x1da63b487e693c3 0x2ee250fc0eb1801 0x28e6558861b0126)) (q (w 0x54417282671481 0x1d8c505874906b2 0x3ac0a64a3b81d6 0x5460758150829b) (w 0x15aa25fc0eb097d 0x3ac0a7456b81d6 0x54e0758152829f 0x13c2279c0eb09e5))))) (q (q (q (q (w 0x3ac27744f181d6 0x15b6075856c89df 0x130a2b4c0eb0ad1 0x3ac26244c381d6) (w 0x130607584c0898b 0x103a27ac0eb09e9 0x3ac208440f81d6 0x1036075840c8823)) (q (w 0x2ba2209c0eb0825 0x3ac56c4a4181d6 0x1ba607586e894db 0x2ff253ac0eb14f5) (w 0x3ac6124a7b81d6 0x275607589d494ff 0x29824efc0eb13bd 0x3ac5fd4a6181d6))) (q (q (w 0x1b3607586cc9507 0x291a542c0eb1899 0x3ac1c54a4781d6 0x2a1e0758a9a8717) (w 0x3112547c0eb18f5 0x3ac4d14a9b81d6 0xfe075803e9347 0x27b21c4c0eb0711)) (q (w 0x3ac08249ed81d6 0x2a760758a9c820b 0x33024fac0eb13e9 0x3ac4eb4aa381d6) (w 0x2af60758e2293af 0x349a4fcc0eb13f1 0x3ac3984abf81d6 0x2b060758c6c8e63)))) (q (q (q (w 0x3142562c0eb1d91 0x3ac18c4ac781d6 0x2b460758b6e8633 0x1c724dcc0eb1371) (w 0x3ac6c7471d81d6 0x2a860758aa095b3 0x38f23f6c0eb0fd9 0x3ac60b4add81d6)) (q (w 0x2bde0758b5495d3 0x3da23c3c0eb0f0d 0x3ac6304af981d6 0x12ae07584aa95fb) (w 0x1a1a070c0eb01c1 0x3ac41a468781d6 0x2c160758f4e906b 0x3e4a587c0eb1ef1))) (q (q (w 0x3ac7c44b5181d6 0x2dbe0758dc296ab 0x3d52552c0eb1549 0x3ac62d4b8581d6) (w 0x1dd60758774973f 0x1eda5d3c0eb1965 0x3ac01e47b781d6 0x154e0758552807b)) (q (w 0x3d92039c0eb00e5 0x3ac0b94bab81d6 0x1c2e075870a82e7 0x2d125d6c0eb18b1) (w 0x3ac5b04b4581d6 0x3ae0758a6496c3 0x3222532cdeb09f9 0xfe465b46ed8dda))))))) (q (q (q (q (q (w 0x2ec6229864f0bee 0xfa5f0ca0b0299 0x18c0368be384c2 0x2fc663c84c297df) (w 0xfa5f9c59b17a1 0x2fee0d78bf584c6 0x75a54aca950989 0x32420ebc261005e)) (q (w 0x9825fec4590c86 0x25425ffc25d19c2 0x251a3ccc3c30f32 0x3b5a600c95f18e2) (w 0x212a607c14d1046 0x1ac0a84c1380d2 0x48e10a8122982b 0x1dc260bc06902a1))) (q (q (w 0x276226cc4d909be 0x15fa26fc35914a6 0x138443e4c1b8222 0x308e03b8410983f) (w 0x3096215850b0ad9 0x53a616c27d10b5 0x4747524c3181fa 0x31163da89d89873)) (q (w 0x2d45944c478e12 0x2a45944c4d892a 0x189c686449f893e 0x3cc054814c98a3) (w 0x14ac2b440a981a2 0x25c09d4c53899e 0x446088857c812f 0x1b3209dc0f702a5)))) (q (q (q (w 0x315e0a98c559416 0x10543b1881f16b9 0x2a125aec3250d9a 0x1d8c3664c59955e) (w 0x317e0b0887c98b7 0xfc630c21516fd 0x31b60ff8a8e98c7 0x3baa637c31d1371)) (q (w 0xfd41034c7b8672 0x323e3708ee2840f 0xec45f24cb38e1a 0x73450643b5876a) (w 0x330658e82f4996b 0x64a661c1cd140d 0x2c22667ca07010a 0x228a66ec11f017e))) (q (q (w 0x3a5c18d4ce189c6 0x33be23b8a1e99d3 0x11645d985d908d5 0x3462235c36906de) (w 0x31e40784bb38ea6 0x3436214840c9a17 0x1b12689c47709e9 0x18846c44d1985a6)) (q (w 0x3476143803e8c43 0x18625fccbf909e9 0x282c0a74d279ae2 0x340048e729a53) (w 0x27c0278240801b 0x3e7410e404f8846 0x34b6117820f07c6 0x87464e80051cc9))))) (w 0x34c66d487f4993b 0xebc1d704b9 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(12,3925385817382702699704222881551757502893400078),(29,1139543212648267957),(30,126456119214177),(31,1425454),(37,247610677356250354299502420008),(38,626464157735231702525732356240),(39,586846450401634976841080094856),(41,12483739734),(57,1080990366688133217),(60,282280555275775397087943393303),(72,76473487395749536770457772),(73,9335115476167445512380),(75,544756790596415182150296567953),(78,515044717463179285298995609736),(81,14020088508102268911645),(84,10552798666438186573843),(102,134702255218834),(105,238056481677350),(112,247725469443760142),(117,29319845736440270149992480),(119,1491095),(120,12618090910408166268998),(124,15089733908563463725062),(125,990912328102273181),(130,12765561280206010277917),(136,8892344072755133939872),(145,71032730812568866141888668),(149,1139534415615238288),(150,1099011915446370482),(153,544755278406032920444406988938),(154,128104850071694),(155,6936696433977169379421),(157,157240564826126),(162,9335079445721628868768),(163,1523798),(164,1085491220019650705),(165,1139543212648267893),(166,157232310468630),(167,157232310468622),(168,157232310435854),(169,157231907782670),(171,10470162465),(172,4169446095851568209937),(181,123155772473377),(183,819708462119526429),(185,62128917250080),(192,76171219020333936612565192),(194,1035941724151701638),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,170436516569126),(204,14905419600110310195234),(205,92918531571846),(206,9298240006262598221958),(207,99515601338502),(214,194621209362531),(223,10846928735012546469894),(224,71032804635591001771688075),(225,10847144912192706764806),(233,1396172513025081391),(234,1035923583082487942),(235,8486322025807343861928),(241,13651153627726515724338),(244,68915671633582329186009230),(251,1085492868750647441),(252,2170465435547780508135207559380998),(254,11585037196439035723823),(256,206715904262229),(258,163425616307353245215308726278),(259,981899631356141706),(260,10994736881380184383498),(262,1058442681200779430),(263,114363102224523),(268,1085463728873414795),(269,76473487400253688703828142),(270,1053937981860438154),(271,1053944578930204810),(284,13356005721448724906026),(286,76169041687463665823301664),(288,130302598029450),(293,1360149213027319846),(303,131951059927073),(313,626471110977435130874136502479),(319,2271877479334687806636249575604240),(325,1085464828586500252),(328,131953275027600),(329,102815746965555),(332,72846488553454369890590864),(336,109412029908202684592807978),(340,11289668611578937106450),(341,282280554095039643588122443794),(342,11289920815357093109778),(346,1094490720478511258),(350,936862535436583047),(351,1089971177462849682),(357,102816753819818),(360,139102986346675),(364,282270278373146871828672757766),(367,8301994203254759858316),(376,1515702),(377,175925014822929),(382,91276150149420264703877134),(392,1085481321395208337),(396,27808651491857247890653210),(404,11585118260682304167978),(405,960671695881713977011655163933),(413,2515266397298923014271456770277404),(420,8412728728488490205391),(424,12765583798204147130397),(430,262473514573395310948597170186),(433,1282437145588709876344517400990511179273355296),(435,14794739153262386675778),(451,12027664488512367419398),(452,846849518089030855946956030024),(453,827042477460455760500823244872),(459,114857251103395485110206550),(469,8892357587952868196564),(474,1058466323519627465),(476,69520134529876093897367686),(485,12175256455500821782538),(486,4243215057748501389391),(487,12175328519691929477130),(489,109415461452963107158966287),(490,1090000317541212365),(494,71031291808897980798419078),(509,111611974123661),(510,8892366596801457397960),(511,9298244509318241452204),(513,76473524262212790373720271),(518,1504246261309063238),(519,1504246261309063182),(520,1504246261309030414),(521,1504245711217672206),(522,413),(527,936862535503896711),(528,12618090910408166268950),(544,8855139796093801996316),(545,2028478670243140771177216585777168),(547,70730425516595134570651674),(548,76473450457222095818039496),(550,70729798237272470224715911),(557,1026944424327389329),(558,111829881547431942942285874),(560,12765628834750780792858),(561,9335137998564903846064),(564,8855450582408893153424),(565,76473450479740095162851497),(568,19109680895795185690677187267669344262),(573,156547004622481810268906287430199360503818),(575,12470404365078758055954),(576,12470512451469814947858),(577,12470512453668838203410),(581,121510196109458),(589,13873626950668336824372),(591,16617236399593237087901235419493253126),(597,7583686688),(601,138546787049495),(602,1558296054712647739),(607,1540279456911474758),(608,1540279456911474710),(609,1540279456911376406),(610,1540278906820018198),(620,123314123386405014953541657),(623,436897547735662624),(627,6973711533059362496566),(631,1558296054712647754),(632,1558296054712647706),(633,1558296054712582170),(634,1558295504352788506),(636,792729753027223687),(638,428),(649,1026942225773822109),(654,16175112400),(656,123314123386407213708361757),(658,2028478672963555933725056765018140),(659,2515266406971510306941989988876316),(661,353),(664,9335147000265996673211),(667,9298240006267967611082),(670,8634089656272956285088),(672,1026944424931295389),(675,1139536064882999453),(676,1085496717980590253),(678,467997858884264306003884032134),(679,871585957584304634248542478368),(680,1585320400450560032),(681,3154378769),(682,856757874586225719177231654945),(683,76473524289237686672859340),(684,1058470171944280203),(685,10551929466763308433433),(686,123159127375905),(687,43433863675926),(690,277331515939561726010775109666),(691,307042983687456028022492430370),(692,1585320401323098192),(693,1585320401323098144),(694,1585320401323032608),(695,990912328639144093),(698,128657893703713),(707,194620672491619),(708,194621209395299),(709,16242262243),(710,15705358563),(711,1859767),(712,16443400371),(722,132506990485703),(725,1139531116342124698),(733,128106460790951),(736,124807925784691),(741,851278747542053002),(745,511805451389564909778340492988831167217698),(746,13282160193960348811304),(751,131957033582792),(752,131957033582760),(753,128108541313192),(754,131957033337000),(763,1035942277397692616),(764,1139544312226742453),(775,1013430326641533073),(776,13577366650333038239821),(777,132506990485680),(778,13429734148749316948012),(779,500916249433730844048614312445708524388418),(780,13429788193594314162220),(784,287236849089221411937397956634),(785,1139543762403811501),(788,1139531665762648237),(789,1080994218401956012),(790,1135037413930541228),(791,9298240006267967209642),(796,1139543761330069661),(810,9335151511563212128465),(817,76471457997153916479946886),(820,623994626214584604382704558251),(832,68723436552224),(835,62126433886240),(840,138554908754132),(841,1103514965451964596),(842,134706416484532),(843,33067857343278268256500813882572209388418291269666),(862,16443482301),(870,432),(871,14351864145614343323654),(872,1035941727305842822),(873,14499438098204019736582),(874,14647012050793696149510),(875,14315123789751604543522),(876,2312442300355490579888528234397714),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,3449143),(881,990912328505090187),(882,3514655),(883,3547451),(884,37782916774058281973399612),(885,3350793),(886,563008783400951837),(887,1582191371073917348503010435743750),(889,3481873),(890,119857237147681),(893,130872714015405558066536474),(894,118477903405421912725274630),(896,3514649),(897,3547417),(898,1825580289944514897476308764278790),(899,3318043),(900,3383583),(901,62129319837744),(904,98967590600790),(905,9335137992516986142927),(906,12322934001327489499150),(907,8412728726285708402833),(908,2515266397298923009767857142906908),(909,1089994819580321997),(910,517972787932512298),(911,846779546229497995),(912,3186983),(913,1277985),(914,3186987),(916,8965964399368870273158),(917,53332488683552),(918,708169410360348741612343779360),(919,463901001343385614),(920,24181431311148993462222862),(921,3547439),(922,1103511116020621519),(923,3186995),(926,3350835),(927,3383607),(928,113652235435006656753975369),(929,123159932780577),(930,247607957051781782249547120655),(932,3547447),(933,3383611),(934,203417369329699),(935,11437828105237896060950),(936,2842939),(937,8892380107599735521449),(938,8043694750228364476572),(939,1179681),(945,3547457),(946,3187015),(947,11585037213481465954351),(948,2990435),(949,14647165200672710262850),(950,3285329),(951,14942313105852063088706),(952,15052993570294320398402),(953,3318091),(954,22951780374),(955,1022419930287661190),(956,1089992070801252557),(958,3318099),(959,29058629664),(960,100949254004974105169363023),(961,9335151511563211866289),(962,31133049944370581350858766),(963,43432856961041),(964,1080965627274166416),(965,9335137988668561154249),(966,2028466291749516060052333485178886),(967,6973693518111768363158),(968,8670996655768945770638),(969,3187027),(970,133055471313042),(972,827014676888993624897587077134),(973,1396172513025007638),(974,1013422079767593006),(975,9298001285247925452954),(976,2515308503280075497729613917339700),(978,8670992143371883397274),(979,1288072926284955665),(980,25300533280),(981,3514715),(983,1630361895557636173),(984,1855615551587156000),(985,1080944184179867760),(987,37783175050993862202327072),(988,1013428677307007121),(989,13825064993),(990,2312442312143882537840047045541906),(991,702641815480746012),(993,1053922586415644778),(994,1288077325875019802),(997,130305953980587),(998,72846414743955678869184710),(999,856725234659007280464064102416),(1000,1139544312227045589),(1002,2271889873848535090615370251567138),(1005,53332488618016),(1006,3416427),(1007,932341891634348167),(1008,3481963),(1009,76171182140359338062487722),(1012,277331515939597768003812868140),(1014,3288653839),(1016,8855491120847081283680),(1017,8855419053355559501905),(1018,8634058125577939419334),(1019,48384350666807),(1020,6936818045462168944774),(1021,109412398870107956041179215),(1022,3383667),(1023,3416435),(1024,3449203),(1025,113259361976353),(1027,1612350795918622790),(1029,14942313108601580388418),(1031,9298244509318241714380),(1032,134706416525492),(1033,114363102478407),(1034,16175112241),(1036,15033663521),(1037,3357699279667998572614),(1038,175924612169745),(1040,1288082823433101326),(1041,1288079525166710806),(1042,1835041),(1043,12765709902292852490266),(1044,1139543212648112304),(1045,1288082825849298958),(1046,2028466290842674116885172300431366),(1047,563003285842886688),(1048,21476384800),(1049,3579064711049474424854),(1050,7584145496),(1051,391843407506702362),(1055,1080917242319331361),(1056,27808651550416138681237526),(1072,98967590600728),(1073,12214542390),(1089,138548935098401),(1090,1058448728716075162),(1104,108202661326189092844003375),(1105,130307229155533),(1107,819735405792378934),(1109,8486322008206566809616),(1110,10551947485560401297437),(1112,927821796849270862),(1114,14315123807345938333762),(1116,73450656103665879947215002),(1118,1008886590141939808),(1121,96768768655375),(1123,1026919683100868776),(1125,9298244509318174343337),(1127,1040428282691068039),(1129,1135006073687965820),(1130,123157785034785),(1131,1035951624051876045),(1132,96768768688167),(1133,4169450606046654906415),(1135,1085468127255675049),(1137,175930249486368),(1138,14315123789751940145186),(1139,14942272563556993163270),(1140,13429788193594314203180),(1141,175925820301344),(1143,1139543762806735053),(1158,1085463728806281351),(1169,626468388938756412872705859722),(1176,9298240005718076661856),(1220,9298248983227028275317),(1231,1441290983744380960),(1232,14905419600110645796898),(1233,1504253408134668358),(1234,196819561537603),(1235,196819561537571),(1236,599231896087867832412541714592),(1237,113813011112078),(1238,1085496717980852429),(1239,896344759624742151614636867626),(1240,2629919),(1241,1825612478804273427330400673480719),(1242,1035951067181686880),(1243,7600900817820719300686),(1244,4026925088),(1245,131956428636249),(1246,29319845736440270149648410),(1247,29058531360),(1248,19260637216),(1249,16617195862012337906097615701350211602),(1250,3449209),(1251,3088705),(1252,63778654126112),(1253,102816485294234),(1254,563003285842821152),(1255,842269349062525062),(1256,1008908577555570715),(1257,8670811983992216232071),(1258,4169428084751660744729),(1259,522470888995160096),(1260,1585320401054597152),(1261,193520556769360),(1262,1693417239149863000),(1263,3691397142),(1264,1441254696841199648),(1265,9335151511563212128460),(1266,28253782104),(1267,175925820129309),(1268,131948911976471),(1269,1360184405720948774),(1270,53332220182560),(1271,8855473083357954695207),(1272,76473450448211049077776560),(1273,3481959),(1274,517972787932479526),(1275,86447494243346117275418638),(1276,63779258556504),(1277,27649802344),(1278,468422193693638681),(1279,1835097),(1280,1058466873409683663),(1281,420),(1282,1139531114798727325),(1283,932341341542989959),(1284,1026937277300465809),(1285,3547423),(1286,1058448728514674830),(1287,2914833287466688184342),(1288,15033114711),(1289,1094478076094898346),(1290,175929444130848),(1291,9335137990317962666160),(1292,393248),(1293,1049465718582927530),(1294,3948013091778682159121),(1295,50583642456090),(1296,1080949679992578107),(1297,114363101986887),(1298,11806898077660827050016),(1299,122408351372412926619615298),(1300,481935743771099215),(1301,11142315338119512449038),(1302,15033565217),(1303,27649245216),(1304,1094477525801844870),(1305,1013423728900579470),(1306,175930249535536),(1307,1711436585125765173),(1308,9335137998015282348220),(1309,15975668591229441146902),(1310,259998541189180248672323338274),(1311,139104596893867),(1312,2147663886),(1313,1139543212648366288),(1314,8412728727934975844506),(1315,424),(1316,1139543212648317130),(1317,1085491219751624864),(1318,1139513522008596634),(1319,80273610948694),(1320,3514721),(1321,2892097),(1322,3481935),(1323,1085491219751575712),(1324,3514703),(1325,1139543212648243401),(1326,916151800327122249307646722098),(1327,1090001416717295821),(1328,47832447205401),(1329,3383643),(1330,50029926785038),(1331,3416379),(1332,2580767),(1333,707150362641645626),(1334,26390426730510),(1335,932341341543014535),(1336,8412728729038447321295),(1337,9335079445721628926112),(1338,3579082729847909646368),(1339,1139536065151606984),(1340,1139531116141191322),(1341,8389550168),(1342,3481903),(1343,1288061931168702486),(1344,1026944424327389391),(1345,950360),(1346,416),(1347,522465391034163225),(1348,2629943),(1349,981853444485333021),(1350,2810167),(1351,32438948806682),(1352,16980418780),(1353,3449175),(1354,1292580927314640918),(1355,3247018808627060539418),(1356,3383639),(1357,2147696662),(1358,563012083009781840),(1359,2547999),(1360,463901001410535438),(1361,63779392733266),(1362,852056),(1363,1139536064883155144),(1364,100062068416566),(1365,123157516853302),(1366,986403780672577675),(1367,3416445),(1368,16980418748),(1369,1058448728581857446),(1370,1062978718233223343),(1371,14351864159359312551942),(1372,3383631),(1373,3416411),(1374,6509953049),(1375,1288059731944095769),(1376,68727262249052),(1377,123615875086320927223398406),(1378,10552519480646496944142),(1379,68727195009084),(1380,1040432130981970062),(1381,8486484121853924925523),(1382,8929260079443331440723),(1383,138548934582331),(1384,481918149437308975),(1385,1089973374874959933),(1386,9298244509318174744777),(1387,1612350795918393382),(1388,26391433527334),(1389,1085463728873414798),(1390,436899196801646618),(1391,8634085096041432768608),(1392,1008926173768187931),(1393,932347939015483531),(1394,1085497268004847784),(1395,1035930179346415643),(1396,32989308600346),(1397,846779546565255338),(1398,132505715417264),(1399,3481969),(1400,1058449279075868826),(1401,1135030266030686301),(1402,1067478470241165512),(1403,3154296849),(1404,12987435648586110173216),(1405,1288108114348269600),(1406,436899197472735257),(1407,1040445877024571527),(1408,596758434119240261596547211430),(1409,8634058125027579117706),(1410,1135040163112337496),(1411,76171219020309195453202601),(1412,8634062630277010899082),(1413,833263249520951440),(1414,563013731270230048),(1415,1135040163111370840),(1416,12765709912188457246749),(1417,8892380109248801398926),(1418,113812742193233),(1419,1135037413930401964),(1420,15503081558),(1421,7651246166),(1422,102816753819802),(1423,563013732344332348),(1424,4243021385370123370522),(1425,73148646149313139567640714),(1426,16624574905800796888285198),(1427,8633918497494601515146),(1428,2028448957264014187361744988487686),(1429,2028404384168011861222355525255174),(1430,206715971444761),(1431,11142315338119445266446),(1432,842269349196734606),(1433,7651115062),(1434,2213825487468602064910),(1435,936862532081139847),(1436,1666400589322010674),(1437,8633913992245169733770),(1438,1396172513025056790),(1439,21476286496),(1440,1085492868750647503),(1441,1085496717980688557),(1442,1288072927291637782),(1443,16242229475),(1444,129207784136843),(1445,1058466322848465038),(1446,129207784038539),(1447,932356186829086859),(1448,76171255868779487197659196),(1449,1139543212648317098),(1450,10552519480646496944150),(1451,2028404386283927211470834052063238),(1452,1058448728581857422),(1453,824254950418817166),(1454,309519165665512367493443182626),(1455,139104597278781),(1456,139102985584672),(1457,1139544862318485724),(1458,9335110971469111836861),(1459,13651108586233153658962),(1460,9335079442422691348680),(1461,1053937981860438171),(1462,14351864157160289263626),(1463,12987070831177165439005),(1464,111834973357709642949214290),(1465,1085491219147604103),(1466,990912328639144083),(1467,139104060407989),(1468,130303873360014),(1469,103915594293390),(1470,1026919682631098536),(1471,96218677321870),(1472,788221204657979531),(1473,11585073225236054728730),(1474,86446239810705904330080278),(1475,134706416476306),(1476,1085481323139809415),(1477,12483043417),(1478,68916815309192502525001883),(1479,1080943082922696719),(1480,1044962122311188519),(1481,119861331779730),(1482,1135026963334570077),(1483,170430141227058),(1484,1094495670428459155),(1485,1008859098928046103),(1486,1135020363647705166),(1487,563003285641101341),(1488,1085491220020134095),(1489,1058466323049865370),(1490,131953073455153),(1491,1032479775976032704315389599826),(1492,131951059410991),(1493,508960090113040416),(1494,50031738748950),(1495,3449191),(1496,596757829582516451991310893232),(1497,626470506330030859574549512361),(1498,120410617782426),(1499,1080963428250878096),(1500,8892393619499203035336),(1501,1103507267595632840),(1502,9335061411529963667552),(1503,8117553796212002873523),(1504,1026944424931451080),(1505,206715971362841),(1506,1089992070801293514),(1507,67133518563449852033142546417290903586),(1508,25234940008),(1509,1914089222441615402),(1510,1085491219147604166),(1511,2028404386284037923462673126735878),(1512,1085492869623087313),(1513,8892357587952868163744),(1514,1139534415481405600),(1515,1094477526070542490),(1516,123709823721632),(1517,139104060383445),(1518,1035875196986581031),(1519,8486322025257252274310),(1520,238046415110166),(1521,96768432914478),(1522,1058466322915647686),(1523,1139544861244612796),(1524,14942159963120948363279),(1525,819734300642893839),(1526,819750799357165583),(1527,792726998207307791),(1528,1932092624492609558),(1529,1085492319867273425),(1530,96768164479022),(1531,1288077324331466777),(1532,1292583126337929242),(1533,96766553079847),(1534,596758131924656327539518218446),(1535,8597218666330316988586),(1536,100953792421929644641083406),(1537,262466865186225991416331493382),(1538,563003285842837578),(1539,1053958323832209555),(1540,8634067138824709456076),(1541,896312544523829383),(1542,175930249314333),(1543,10552375365460568571926),(1544,7505387856700126030729720984199195),(1545,79170608947215),(1546,1288072926284922897),(1547,1288055334098878481),(1548,132502963167313),(1549,8892344074954157195424),(1550,12765628834750780792861),(1551,133048558166105),(1552,134702725243050),(1553,1504246261309030447),(1554,12986944727088460570656),(1555,842273747645841542),(1556,1012721393541574235948188811274),(1557,7674777888649368625296),(1558,1089950282312196145),(1559,175930249535520),(1560,1288061931168702478),(1561,120960977551507),(1562,102815746965565),(1563,12618469225971206258775),(1564,68916852234211894783967389),(1565,936862535235461255),(1566,12214255649),(1567,1085463728604979342),(1568,13577312604388730871887),(1569,1139543762806472877),(1570,1855536378696826912),(1571,1292586425275514912),(1572,132506990280809),(1573,1558296054712582203),(1574,16617236416925606785221221818539524102),(1575,71032878431577794735104200),(1576,1139543210836074669),(1577,53332488675408),(1578,287),(1579,1745010702),(1580,381),(1581,321),(1582,123709354016928),(1583,16241279009),(1584,1058448728514699406),(1585,1058448728111824942),(1586,16443449544),(1587,76473192009122789901680778),(1588,1139544311085883549),(1589,15089999657227509891106),(1590,481917599077490714),(1591,12683968544),(1592,12322888959833724805134),(1593,1139544311153205436),(1594,1589839395724034140),(1595,1035948324778795213),(1596,3514711),(1597,11806479219253095694365),(1598,71032730812578761746538634),(1599,1013430876330262673),(1600,1548385),(1601,1139543212648169648),(1602,114363102478471),(1603,16617114724944771795730637837180223498),(1604,12765709907790410670109),(1605,1139539913106481325),(1606,1139544312226996437),(1607,231453036568614),(1608,8707921672962785788108),(1609,13355924648406880313355),(1610,8929070911221921120426),(1611,1013430876397740232),(1612,8633923006042299809964),(1613,123708816728209),(1614,8634112168221497196715),(1615,508963388647661600),(1616,1085497266527731744),(1617,12507189738243388162054),(1618,1094478076094660755),(1619,15089945614031377539106),(1620,1396179110363324438),(1621,2332724719933924086383570313297926),(1622,123155772022812),(1623,16617155297193130492035750076149219334),(1624,4612203982418153283609),(1625,157785757507622),(1626,8670811988390866698375),(1627,579425459663903088503338655944),(1628,19260735520),(1629,1139543762471190740),(1630,1089970077414260850),(1631,1139544860908806301),(1632,102816753713306),(1633,932345739925078151),(1634,103366642786331),(1635,792729753094414482),(1636,109412029912708484048838735),(1637,8670960626971927077021),(1638,986391685037965469),(1639,62568515887658852229988495),(1640,1139540462862180509),(1641,16617195862012337906097615151594356742),(1642,2028466291749552967052931537059858),(1643,626470808782878213465190285513),(1644,76473450479738995181469900),(1645,517249969260297448407461202620828797698114),(1646,70730241049204429214081162),(1647,932341891634348177),(1648,1067476820973691080),(1649,1040428282691272873),(1650,2068998919981883390543564107759622),(1651,2914855805465093472273),(1652,68915671624570731549229210),(1653,1288114711418036256),(1654,1085496718383251629),(1655,517964540790104090),(1656,1139543211641364653),(1657,1139544860908757149),(1658,1711436585663037499),(1659,1062978719844114637),(1660,7383693401798483610300883088785451),(1661,1062978719373934731),(1662,463919145969901623),(1663,1139543762471190745),(1664,1693492014598717552),(1665,8929066404872709161106),(1666,103366643761299),(1667,122105197364106410166902818),(1668,175928370495513),(1669,15827824379233628250182),(1670,1504317179809054790),(1671,1288079523354746894),(1672,8523422699330979070151),(1673,12765664862997775466522),(1674,73148646153823889913397452),(1675,1441220607819079721),(1676,1139544860908789941),(1677,626467483757186866425871523994),(1678,132503030800430),(1679,117269494126185788209430562),(1680,1135039057962598461),(1681,9335079442422691332250),(1682,139104597278893),(1683,20605305834435705607050464214988701702),(1684,238046415110158),(1685,1139544862318100653),(1686,70730204164734479723012267),(1687,76171255940846431783051471),(1688,42041582022542434195056071352195342540),(1689,1035947225267167434),(1690,1058466323519676623),(1691,1085481323207401670),(1692,71032730817082911062605962),(1694,8412701696994047139994),(1697,1040445877025063113),(1698,9335115471769533120691),(1699,1103514961828012178),(1700,1612345298024587305),(1701,11437508310083813433366),(1702,1288077325875019790),(1703,981870491076804751),(1705,1094495119531794579),(1706,12212194965348715659298),(1707,9298244509318241714379),(1708,9335137998015148269772),(1709,10551947485560669921312),(1710,1094477525197996179),(1711,2089335797133173826439968242941962),(1712,1338782651207984607975840436797446),(1713,1085497268004839597),(1715,123151745212439),(1717,1135011021960085660),(1718,1080983767806246939),(1719,8412701699742960402574),(1721,231454983200871),(1722,8929066404873044705419),(1723,70729023460506175280332935),(1724,788210208669253766),(1726,68916815340722098231640220),(1728,1058470171944542378),(1729,13872987494496965894240),(1734,1878064824006098994),(1736,1396179110363324454),(1737,25233760344),(1738,29922832695026112912244742),(1739,119858981978135),(1740,8855139785649448001595),(1741,76171182131347188388020378),(1743,133055739748498),(1744,8486511180284925698087),(1746,68917073748281311054004381),(1747,1135026960717471834),(1749,128108541304966),(1750,126458401448070),(1751,13651113095330943262770),(1752,129207784546474),(1753,113259361722383),(1754,1139542662825058485),(1755,8154375214670621786268),(1756,1540279456911474743),(1757,1008892086827352125),(1758,927843788289327131),(1759,1080966175620202523),(1760,1008892084880891931),(1763,12987016787981905813536),(1764,16617195854582279560451134473835200518),(1765,837768498281513018),(1766,8412526042313250930856),(1767,846779546095444138),(1768,846779546095444141),(1769,76473487157030168680571050),(1770,1139543762470928564),(1771,986399381686542483),(1772,9003105586046356021395),(1773,101716571013289),(1774,6862977020473640075402),(1775,1139543212312354989),(1776,842269349196808334),(1778,119853277724761),(1779,8892375604000980631728),(1780,8265123232005697019962),(1782,12322906976431257542726),(1784,4746529559774594979481672800354320),(1788,8929278042715557077101),(1789,7600878270131204579382),(1790,8486321992267675230262),(1791,2028466291749516073564784185065478),(1792,9335151511563211866284),(1794,1058470170803527855),(1795,9003105611336667021490),(1796,1053969871657287846),(1797,1080994218401956011),(1798,1558304301049856011),(1799,788223404620783751),(1800,128657693171867),(1801,8633913992795529773222),(1802,1657386792527913008),(1803,1657386792527913007),(1804,12064621012759039246370),(1805,131957033476264),(1806,13355929156955920621615),(1807,1058466322915647630),(1808,1013423729169260689),(1810,102260554784826),(1811,131957033410728),(1812,76171219020333935337275560),(1813,5132048865247106901334425022660752),(1814,9298212923638247186507),(1816,626471413208890032881357258924),(1817,8634058125027780444298),(1818,846779546430816403),(1819,8855364996965891448886),(1820,927841582420713487),(1821,1490967),(1823,9335156008563756302517),(1824,1288079525166710798),(1825,3506273),(1826,102258474147863),(1827,119857237680263),(1828,120406858768467),(1829,13208386729564038815782),(1830,76169927396920719559073873),(1832,8744810635517526139046),(1833,76171219020333934464827560),(1834,108202698242195238399959087),(1836,224308023345251),(1837,16175112368),(1838,9298194954321929101383),(1840,72846488521905530851418279),(1841,579425459663898580501503492230),(1843,4219253764885110406635521900691482),(1844,1135033558256984169),(1845,856725236208822016331158773818),(1846,936862533691826311),(1847,1089997561312190569),(1848,1053968764226060393),(1851,103372086810108643293003864),(1852,138546317779030),(1853,138554706403414),(1854,13355924648408021327914),(1855,1058449279075877039),(1856,981870491076845706),(1857,8707921672962181816463),(1858,72846488553454369823391887),(1861,2535548817784198423396314847182882),(1862,13651113095330339184727),(1863,409871001766641678),(1864,1139540463198101692),(1865,13355901074),(1866,124806650757288),(1867,8412557571359201657000),(1868,1026919682631073959),(1869,1135040163111411824),(1870,13208386732862775025734),(1871,206715971575911),(1872,500184299868763656465291255862),(1873,1058466323049701515),(1874,68915671624569631903293594),(1875,810742502202146832),(1876,18777373921608059924081185396179214370),(1877,12618090910408098652182),(1878,111230030877649032968880176),(1879,6789226075724599910535),(1880,76473487395749536770457777),(1881,1085495068646301872),(1882,8080516174183870578843),(1884,1139513522210095258),(1885,1067478468093370536),(1887,1053941280395296874),(1888,1103507265045233832),(1889,927840490828922958),(1890,8486430115490425069607),(1891,119857236893723),(1893,8486484121854260568154),(1894,8265123242997524987979),(1895,792729752825872427),(1896,450583),(1897,8633913996085943459883),(1898,1008905284121591904),(1900,12482723863),(1901,837769592356388891),(1902,1035926881885814886),(1904,12322888959833657655343),(1905,170430141227046),(1906,122406174435908355400884239),(1911,21475328025),(1912,1008919572671488015),(1913,702640710801121296),(1914,129666223386726824151810070),(1916,1053939631262097546),(1917,15435874337),(1919,792729753027199111),(1921,8744598960837414461610),(1922,747805852612901954708832616486),(1923,123315045737123898500644930),(1925,113652604410425475460472880),(1926,704545),(1927,1139514622124294230),(1928,8670956117324985655441),(1929,1040445877024596103),(1931,1914089222441812010),(1932,1058466873409659027),(1933,7637740256724490698838),(1934,170436516569138),(1935,9335137998015349260457),(1936,1058466322915647623),(1937,1085481323140030609),(1939,8389402683),(1940,8264983604474263158880),(1941,206715166138455),(1942,13208332681419566997542),(1944,1085466478122491990),(1946,6973711527561804357718),(1947,810742502202245148),(1948,1139540462795194525),(1949,1080962878159519856),(1950,9298244509318241558704),(1951,9298212975316300472413),(1954,79170810601488),(1955,123709018407072),(1956,1049464069583937707),(1957,108203104088588605979025455),(1958,13873032533796472127546),(1960,8855491099955487432747),(1961,1135026965348057115),(1963,12482977850),(1964,17678366104435189346673272208154565777410110947572537050144782),(1965,8670956114573656211590),(1966,131948912320545),(1967,981883686357368922),(1969,113256207949902),(1973,138546787393625),(1976,86445796998759652763746336),(1977,9298240005716868702286),(1979,34759975017706603835293718),(1981,9298212957725321977899),(1982,1058470170803527819),(1984,981886983817609243),(1985,1035937327380496551),(1990,114852565067384285721010205),(1991,8670987639219748421766),(1992,846779546699489450),(1994,131951865233441),(1995,123157785288762),(1996,10552618576337483726880),(1997,138553498501209),(1999,1414199006430904349),(2000,1414224295265525810),(2001,70729023460506727251017897),(2002,1008905284121591897),(2003,2373326681574384249572409773228066),(2004,8633913992243559088167),(2006,131948912238615),(2009,6937183316945289473972841579470870),(2012,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536570 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa69dc58512e5 0xac2124d3f84ca 0x169404a84249a83 0xecc3fa4d518c9e) (w 0x35a63f286189acb 0x7ee10181fb1a4d 0x349e11682270609 0x23ba6b8c52d1a29)) (q (w 0x5842ad4d7b8a7e 0x150c0be857a9aff 0x361e506803e9b0b 0x30220a2ca570289) (w 0x11ea52bc6250c36 0x335a23dc0b30092 0x15ce2968a770ae6 0x104a66bc0f7029d))) (q (q (w 0x189c6684d898776 0x43c5fc8e4099a3 0x15dc214840e97f3 0x363e034814e9b17) (w 0x1312278c47709e1 0x316c1aa4d9d88ee 0x36a6529856c9b47 0x370e48889e71121)) (q (w 0x243a6e2c31d1b45 0x24a5aacb55181e 0x13444f64c0f8c36 0x17fc1fa8c909bc7) (w 0x37be1418dd09bd7 0x1fba6f9c297172d 0x16b26fac641082a 0x7b42f04df786fa)))) (q (q (q (w 0x388e06c886a9c07 0x38be26a80d90981 0x21ac71ec16117ed 0x31e42624e4f9266) (w 0x397e62c86b29caf 0x2a6a314c3430c51 0x1e642074e6581ce 0x36366c68a848f33)) (q (w 0x144427a8e0d1b91 0xe041bc8abb0a2a 0xf0c40d8a851452 0x16642c98aa286f3) (w 0x6240c685f49b93 0x37241ad83789ce7 0x1f7473984771036 0x13121bcc3c3150a))) (q (q (w 0x206e27a81530816 0xc740ad8cb91a1d 0x372610a826100c6 0x193a739ca55148d) (w 0x9bc4dc4e7588ae 0x15941de840e9d0f 0x9d447186b717de 0x1d8c40f826704f2)) (q (w 0x1b3420a89b914b2 0x3a1c01f821509fa 0x5c419c86ed12a2 0x24cc28384291166) (w 0x29dc4ab89470c62 0x25345e08541111a 0x39fa376c4651096 0x99c138803f1b92))))) (q (q (q (q (w 0x1d8c1a94bef92a6 0xce45f78dc98d9a 0x31641cb4bef92ae 0x1504446850717de) (w 0x253453b8bc1128e 0x114c376439786d6 0x53a1cbc36b072e 0x33b438845419826)) (q (w 0x3cc412e8ce30b6a 0x2f2c5234bef842a 0x33b6286856a9797 0x3cd2743ca1512a5) (w 0x17643284e898682 0xe5601883949d6f 0x397a75ec7e1148d 0x38ec5204e5f8c12))) (q (q (w 0x3b5e3f682e49d93 0x3b7e11f823b1cfd 0x277a773cf0d1431 0x27cc5234ee99c76) (w 0x10941e88d109dd7 0xafa688ca090846 0x34c3664eed818a 0xb0c05786d881a7)) (q (w 0x1d241aa82e105ca 0x1b3413d82770ec6 0xb0c36c4ef79432 0x3bf610a89e08db3) (w 0x23da780c43313b1 0x74450340d381a6 0x3c5662d8efc9e13 0x20c2694c0631a51)))) (q (q (q (w 0x3ba2792c7591e1a 0x44a797c33b0586 0x7405988e70082 0x38ec0a882e31536) (w 0x303419981990e0e 0x2484459894b06aa 0x14c17b88f71e1a 0x1d2427e86e501a6)) (q (w 0xd6413b827b0d9a 0x34e4ab87591e1a 0x23dc71d874f157d 0x9dc797886d00a6) (w 0x1aac50c835504f6 0x1b943a48f2501a6 0x22cc4a584fd0d9a 0x14c17b88f71e1a))) (q (q (w 0x335a069c4150eb2 0x10642e241139e1a 0x72420cc2630ca2 0x1c1e3888f310bb2) (w 0x293c14b82130625 0x1d3e0d781d105c2 0x335e1328a071e35 0x308619f8c210d85)) (q (w 0x2a9278dc21516a5 0x27fc60cc9ed1832 0x3aca792cf0d1292 0xb6a797ca770bae) (w 0xcfc158868f0196 0x19345a086270e0e 0x7442dc8a4f0ca2 0x2792065cae3129a)))))) (q (q (q (q (q (w 0xb6c386867713fe 0xac418a80b90226 0x21c3838a4f067e 0x974131820b00c6) (w 0x254c57182f10196 0x2f9a065c05301a6 0xdd43fa84ad067e 0x286c2db8ba11d76)) (q (w 0x3cbc3278eb70bae 0x32c6bd84531d66 0x34c4a98f1b129a 0x32e773826700a6) (w 0x29dc29d85d71bcd 0x131c34783aa8227 0xc740898b610d8a 0xbc620a875906aa))) (q (q (w 0xb82383c1df0fa9 0x10ac32b876f1a0e 0x141c30387db0be2 0x135c33b86c50d86) (w 0x15443838aa50d4a 0x252c16082f11292 0x254c4a689211166 0x20343da85a304ce)) (q (w 0x291c3f086cd0e92 0x1d641aa8229063a 0xe52178cf0d082a 0x3adc13185c5075e) (w 0x1c421cac5d90392 0x7d4105839505e2 0x24cc20a875913c2 0x255447b8f0d0196)))) (q (q (q (w 0x34c4a98f1b12a2 0x32e773826700a6 0x7d42f8860708c5 0x1f841aa89e1063a) (w 0x161420a8a470eb2 0x3b9c13380cb129e 0x25444aa894d1e1a 0x14c06989531e36)) (q (w 0x373c18e8b1e8197 0x254c02985c70c8a 0x2dd2178c60701a6 0xf7c44280c309f6) (w 0x2d3420b82cd149e 0x2d645598dcf005e 0x18046d886050c8e 0x335c63e40c3842a))) (q (q (w 0x22345a4874f023a 0xc7419c8af11a0a 0x1d6c39f8aaf0d66 0x3c3413383590eb2) (w 0x854300860711ee 0x30c32843af80a6 0xebc671871105e2 0x14c2a482150c02)) (q (w 0xffa061c0d312a6 0x2862178c64d1e06 0xf7e78683af84ce 0x171c35289c713c1) (w 0x14c78683df05e2 0x255c06180d312a6 0x195e20a89fa8c8f 0x1f561ff874f8b8e))))) (q (q (q (q (w 0x30c323820b07be 0x34c4a980531cf6 0x1f52061c0cb12ae 0x254c02982150416) (w 0x3c541ff464781a6 0x191c0eb8bff0342 0x34c4a980531e1a 0x19e406180cb07be)) (q (w 0x30e4aa80cb12ae 0x22145868eb51515 0xc7474482cd111a 0x255c73d83df1b9e) (w 0x2d1c5f781a31e1a 0x162c10a80d312a6 0x3082065c0530186 0x2fbc10a80cb0c36))) (q (q (w 0x14c061858b168e 0x13ca061c0d312a6 0x11fc3b780f70a2e 0xa5c15284930636) (w 0x1f5c3c9865d0cb6 0x1a941d485d50fa6 0xeec490894b0d4e 0x25241cb8bf28197)) (q (w 0x19dc5b185070ada 0x1ff44e28a510196 0x1d643ae876114c6 0x99c446842906ae) (w 0x3c7c18e83451486 0x1c4464a81d90bb2 0x23dc7868c211ba6 0x2d1c2d1858312aa)))) (q (q (q (w 0x162c30d80530c06 0x20a2065c0d312a6 0xb3604981f7051e 0x192c13385c71391) (w 0x3c3416683978c9e 0x1b1c2588677129a 0x34c4a9861b0d86 0x68c30d8dd4859b)) (q (w 0x1cd44a343a98b16 0x15b4283850f16c6 0x29442298b411292 0x339c44687611266) (w 0xea418e834506ae 0xa34521884b0852 0x162c4a68f0d0bb2 0xb321d4c267168e))) (q (q (w 0xb360298711067e 0x237416683a91e3d 0x2d1c06989530186 0x14c065821103ea) (w 0x3dc2a040cb8b16 0x145e4ff89d68753 0x32c73d8f0d1292 0x1f4e2a9884a8f27)) (q (w 0x10a43c98f0d08ca 0x30c46e80d312a6 0x1f561ef86508f27 0x254c73d87930e9e) (w 0x27fa065c0cb01a6 0x27b4069895308ca 0x34c4a984651292 0x140a3a7c4291e1a))))))) (q (q (q (q (q (q (w 0x253a1d4cf0d0752 0x7d439782511722 0xf0c4a8860517fa 0x117c37683a9128e) (w 0xeec499884b00da 0x207455e80188753 0xe7c3b886eb04de 0x1f6c4f6849907d6)) (q (w 0x10441bb83a91292 0x1d3c425806d081e 0x1ed43998a0b14b2 0x1b3427e87590de2) (w 0x252c0298933082a 0x254c47b8f0d1242 0x32c06188dd01a6 0x3c342a940198852))) (q (q (w 0x115c42580c311ba 0x6606989530032 0x195a1d4c5131995 0x1f544a946eb9cf6) (w 0x1b0a376c01901a6 0xe5c33b8e7b1e1e 0x44c79246f19e1a 0x1c4419f868f0d8a)) (q (w 0x1914375894d0c4e 0x171c00c80530de2 0x34c4a986ed0bb2 0x1bc431286ea8227) (w 0x17642eb811306ea 0x34c4a9894d00a6 0x44e37685c70032 0x25544a88eeb1e95)))) (q (q (q (w 0x320c4f58b528de3 0x1bc436687330dd6 0x23dc0dc86ed0b8e 0x32c00c8113129e) (w 0x34c4a980c311ba 0x1f0450588208033 0x3c344a489ff13b2 0x4b2061c06310da)) (q (w 0x68c15988b90916 0xf0c5e540cb9bb2 0x252421a80c28227 0x24cc089894717ce) (w 0x3bfc03f80871096 0x373c0fa8213149e 0x254406587111e62 0x1b0c6ec86070c36))) (q (q (w 0x145a061c94d0d8a 0xeac32889490852 0x1ae41ba8aed0bba 0x19dc4a68f0d0c4a) (w 0x118c3458f310d12 0x30c34587111e62 0x14c00c894d11ee 0x3e2061c0d312a6)) (q (w 0x32e0a7815101c6 0x30c07ccf0d1b89 0x15b45968f588187 0x2524036855104de) (w 0x1bcc52889331096 0x7dc5e88ab9138a 0x1d7c3b084291682 0x22341cb87590eba))))) (q (q (q (q (w 0xc741a286bb06aa 0x253478689211296 0x36a417944638cee 0x7dc5e8884b1292) (w 0x1b1c1cb85070852 0x19421cbc94d1e1a 0xd64425826703ee 0x177462d82f385e6)) (q (w 0x118c1cb862506ea 0x253478686770d12 0x14c00c80d312a6 0x118e0ec80c311ba) (w 0x316c4a68f0d05e5 0x10044a683750bba 0xbce46e86c30d8a 0x99c1708eb717b9))) (q (q (w 0x1f6c50c87490852 0x252409682970d9a 0x3c34179853b094a 0x1b0c30d86c50a0e) (w 0x254c00c8dc511ba 0x118c78688f701a6 0xc4a179c0c30e22 0xcfc1668eb916d6)) (q (w 0x6417981a30566 0x2372061c0c300a6 0x37bc33b8689072e 0x30c1a186271a56) (w 0x14c00c80d312a6 0xb367868da28187 0x277a179cc5b1819 0x268454d8a411dca)))) (q (q (q (w 0xb621cbc8e306b2 0x1a94020801d0d06 0x5340a882e305ca 0x1d74384873f138a) (w 0x252c71d83970eb2 0x23dc78689211166 0x255c00c865305ee 0xe5e2e380530186)) (q (w 0x394a231cc55029d 0x37bc6e782150d32 0x30c00c8397007e 0x3e402980d312a6) (w 0x1e1c1e38b6c872f 0x21c03f89331096 0x1f8452786d70be6 0x291c6ec83370d5e))) (q (q (w 0x254433b8683059a 0x85409a81f50c8e 0x22cc4a58dcf0426 0x6447b8f0d1242) (w 0x3e402980c312ae 0x65a07cc39703b2 0x1b343a488f70372 0x253c07c88dd032f)) (q (w 0xe5c06989530bb2 0xe5e0dc8ad881f3 0x3e678683af01f1 0x6432981971635) (w 0x65e33482f08033 0x9840318f0d1d91 0x254c07c8197042a 0x6446e83df01a6)))))) (q (q (q (q (q (w 0x373200cc0c300a6 0x13d2029c341067a 0x34e23b80c38786 0x3e647c88f51206) (w 0x1d240cbc0e71951 0x316435b42f18f5a 0x122e1b48d6487bf 0x12962fb83f7196d)) (q (w 0x291a28bc063029d 0x11459445dd94fa 0x41462580b10926 0x53c00d87ab15ba) (w 0x3f454d84fd0dca 0x4163ed872b0746 0x191e26484cd0ee1 0x1dc2334ce730f01))) (q (q (w 0x389a216c431085a 0x1a262e28649026a 0x26e235dc5230fb5 0xc8c4dc46eb84fa) (w 0x1bc65f884fc8ddb 0xb1c59546f386fe 0x3cc0ee80150452 0x54407a83590152)) (q (w 0x77619283de8153 0x2ad21efc6791581 0x16144c6474f8c36 0x1d860ad89e68ebf) (w 0x197433b87831b9d 0x264c50185851002 0x26645a380590c0a 0xc4c50987b3052e)))) (q (q (q (w 0x1fe40e7898d1a0a 0x13545414781839a 0x21ec700867712a6 0x1e063c082150416) (w 0x1e0419f83431e75 0x11b45514781838a 0x264c3d98585018e 0x263418d88850426)) (q (w 0x2a6c25e8aa2818f 0x18bc4c9858513ea 0x56c06380f7061a 0x163c4a989991d36) (w 0xcf416b889b0d36 0x6bc4c08e971e76 0x26343c081cd038a 0x29944b140c7839e))) (q (q (w 0x8dc5bd8eb500c6 0xd0444d815b0462 0xbb418d42d7818e 0x31c11882d7097b) (w 0x31c0e687f8818f 0x45408c87b285af 0x82c17683128f07 0x33bc4cc4793818e)) (q (w 0x258c28c869b12a6 0x3a5c38f87b3023e 0x266c0e289810f26 0x226c07b80c70f02) (w 0x31e0e682d70f06 0x1fe416bc16518dd 0x1ec028826710b2 0x14063826504ba))))) (q (q (q (q (w 0x8dc79d471f8426 0xb4e169825d1bb6 0x29723c0cf9105dd 0x280c04887839002) (w 0xa5c559825d0612 0x3ac43c18a028f27 0x25040b287848f07 0x18c04380f70776)) (q (w 0x283410a8af10c0a 0xb5c5a3898d0f06 0x1e4c133828510b2 0x1e0a16bc2970342) (w 0x97411b823b0c02 0x254c16b8f3b0416 0x31c34d869d168e 0xadc3d982af052e))) (q (q (w 0xb4c3c042d78e3e 0xb4e06382d705de 0xd5468083451f29 0xc7420a8759101a) (w 0x36d4048471f8d36 0x21ec26a8b0f0f03 0xb4c10a820b0e3e 0x1a6c16b82ef12a6)) (q (w 0x2a41aa40c7818e 0x1c0437287590153 0x13f420a8a9b0082 0x232449681611482) (w 0x58443d42d392fe 0x21ec26a82d285af 0x31e06380cf12a6 0x11dc3868a931c5d)))) (q (q (q (w 0x1c7e75e85f485a7 0x1e0e0788d970985 0x1e164478c4b1111 0x1e4e48786f51449) (w 0x1e4c3c280ff09e5 0x1b3454287631576 0x241c62f8d4c8f0b 0x258c087891a8f27)) (q (w 0x18e663486388fab 0x181c3f886130a25 0x7d433885f30a02 0x99c18e8317062a) (w 0x4744b58a1906aa 0x291c3f086cd0ec6 0x39d451647d792de 0x15ba3fec6070fe2))) (q (q (w 0x17cc28381f5056a 0x99c1a787fd0d6e 0x1f8420a881f023a 0xeec3eb896f148e) (w 0xc746f98314856b 0x1d8c3a482b506a6 0x252434d88fb0d9a 0x298443842b5823a)) (q (w 0x11b40a084c48ffb 0x16c1498b9691bb 0xdfc20988dd1612 0x24dc52c8c790e92) (w 0x1f5c15a84fd0d9a 0x1a6c47d83bb023a 0xa4e34c896d1292 0xa5c1a987ed05c1)))))))) (q (q (q (q (q (q (q (w 0x104c18b831b063a 0x24dc1f2837f00b6 0x74c47042b58776 0x15418d8bdf052e) (w 0x1a644b6800500b6 0x110a0e9c69b11f6 0x18ec26584d304fa 0x1fc44da88351c2a)) (q (w 0xf9c1fa818112e2 0x10140e983e306d2 0x1aac4b48925056a 0x13f452c894911f6) (w 0x1fbc36687490ec6 0x1a644b6869b082a 0x3dc71e887087cf 0x252427e86e507ce))) (q (q (w 0x19dc6c142938526 0xfe422486c112e2 0x74c1f1836907ee 0x25ac1f382b512ea) (w 0x13f452c894911f6 0x203436687490ec6 0x1a644b6869b082a 0x277c14b8e0683a7)) (q (w 0x20d435284b90cee 0xfe45dc8971136a 0xf8c236836907ea 0x74c07b805909ea) (w 0x13f420a87ab101a 0x23ec1dd896b12b2 0x1a644b689490d36 0x47440c8e6480b3)))) (q (q (q (w 0x1644a488fb01ee 0x1af428041d38d36 0xad63338665062a 0xf9e11f86bf0c59) (w 0xa4e4ba82931ad5 0xfd61f08a6f0325 0xfd61fa805516fd 0x99c13889f112e1)) (q (w 0xb8439f875906a6 0xa4c1fa88e10372 0x1a644b6896b1daa 0xaec14b869b11f6) (w 0x19c45da85010566 0xc2418e805903a6 0x25c449888da8527 0xd0c0eb8ae511c2))) (q (q (w 0xf9c14981a1046e 0x23ec34c896d0612 0x19c428082970d36 0x2f2a149c1d300b2) (w 0x8d451f8ae51262 0x1a640d081f5045e 0x74c18b43f592de 0xfd61dd866707ea)) (q (w 0xfd61fa81d30629 0xfde4988bc90d85 0x291c40687e10be6 0x2b944b889b5082a) (w 0x7d4118822f046a 0x18b64b786990342 0x25c44da83f71c29 0xe5a1fbc69912da))))) (q (q (q (q (w 0xfdc6b188e103fe 0x1a6c47d82670476 0x25b420a880d0fde 0xb921cbc96f0d32) (w 0x75c47081b91736 0x6843668749072e 0x24441dd862d11f6 0x1a6c4a4869912da)) (q (w 0x9b40208bce87ef 0x2b5c56c8ae9070a 0x7fc0dc872f15a2 0x75c57288e112e2) (w 0x2ebc18e8237047e 0x24443168a0307ee 0x25a449282210342 0x252434d88fb0776))) (q (q (w 0x9b64b7869912da 0xd041a181d30f3d 0x69c13683f50526 0x1d6440c835483a7) (w 0x9b618e8341082a 0x7fc2d788d9007d 0x26d4501871f175e 0x25b42c28ae512e2)) (q (w 0xfd615187fc8527 0x1a744a483f791f6 0x9b448882930ccb 0x68411b823f0462) (w 0x74c4b983bb12de 0xfd61fa89488ccf 0x69c3338c951222 0x74c4b9869d11f6)))) (q (q (q (w 0x19342e386a48d7b 0x20343f085f30fe2 0x7d44b78415148e 0x28fc4ba86790d83) (w 0x69c35e82350d26 0x199c0e989730776 0x16140fa871e8d7b 0x25cc1dd86bd12da)) (q (w 0x24c23cfc96f03a6 0x181c73086930d86 0xfc2f781d704ba 0x1c7c54281ff0fba) (w 0x16140d481a1034e 0x199c35e879f12da 0x74c4b783bb12e6 0x19e46ea89748faf))) (q (q (w 0x1ffc2f7865d0c0e 0xc4c14b8a850fba 0x16143cf87d71222 0xeec0d386bd12da) (w 0x199c4b781d312e6 0x1e7e3ff8a848d7b 0xa5c4b685850cba 0x25cc64a83130d3a)) (q (w 0x1fc6141803e8faf 0x1c7c2f781ff1262 0x1ff654287dd12de 0x29ec4ef84b91671) (w 0x252447d82a311b3 0x1ff42c2896d0d3a 0x24441dd8a850ffe 0x1b0c4ba86790fae)))))) (q (q (q (q (q (w 0x8bc4b9823b0d26 0x25bc0e986670d7a 0x19e432e41d3834e 0x2a144ba87ff0ccf) (w 0x69c18982971baa 0x28d44ba46bd8ca6 0x1a4c20a86c30eb2 0x8bc35e8911034e)) (q (w 0x99c32982370476 0xddc21389368faf 0x27cc03185b31142 0x25245238aa10372) (w 0x1a6434d896d11f6 0x99c0e987d712e6 0x1a6c69d896c8faf 0x23644ba47fd8d3a))) (q (q (w 0xa8c34989490d86 0x69c3298c951222 0x2a143ff87fd11f6 0xc4c14b82e091b3) (w 0x25b448881b911b7 0x23644b98699072e 0x8ec11b86cd0e92 0x1f5c3fe88fb045e)) (q (w 0x2862117c96f11c2 0x8bc1408267145a 0x19e41928e5e845f 0x25cc34986c312ea) (w 0x1a4e70e88e0872f 0x28fc361825d0c0e 0x197433b867912ea 0x25c23ebc7ff0fba)))) (q (q (q (w 0x25d42d78c430b92 0x19743eb8679035e 0x291c4f98a850ffe 0x80c2f847d78ca6) (w 0x1b5c57286cf0c0e 0xe142e485cf12e2 0x8840d089f50b5e 0x1f744b488bb124a)) (q (w 0x25b452389f3150a 0x236633c8cf4870b 0x310c57289750c0e 0x1a4a46ec6530342) (w 0x25c41cb86071ca2 0xa9c1c281af11ba 0x25244b687d7053a 0xfd447d869d0ffa))) (q (q (w 0x105440f82f7034e 0x25bc1178a850fba 0x11ec18243858ca6 0x97447081ff15a2) (w 0x299c4f985af035e 0x25c45428a47136a 0x25b457282930b0a 0x249411081a10cca)) (q (w 0xc74117896f12d2 0xa4e1c28231047e 0x2b944b889311c2d 0x8bc0d0823f0686) (w 0x310c4ba438592da 0x197470b867912e2 0xc4c35e82970c0e 0x291c3ff8aef070a))))) (q (q (q (q (w 0xa4c48888e1150a 0x25bc4b685850ca6 0x12f475a8b50870b 0x75c18e83410686) (w 0x6841c28dcf04ba 0x8bc14989110ca6 0x1a741368c94870b 0x244432981a7070a)) (q (w 0x13fc4ac426d8526 0x17a4551846d08ee 0x19e456386b30a0e 0x36e21c2ca85155e) (w 0xc547948013195e 0x2bcc2888297054a 0xf041e48ba71672 0x22ec492895908ee))) (q (q (w 0x1ffc4ba867912d2 0xc5408e8dba872f 0xe141cb8dd7057e 0x1a744a488fb0d82) (w 0x25d433c8a8512de 0x13f463c86531baa 0x161449885f0870b 0x1f741c2896d15ca)) (q (w 0x8c411a8dd5150a 0xa4c488826d03ea 0x25bc0d081a70ca6 0x21c2118c22f03a6) (w 0x23840dc826d93fa 0x1e6c25d8ad68527 0x202c1948199036a 0x27cc41a8a670e92)))) (q (q (q (w 0x2a143668a9d07d2 0x82c488862d148e 0x249411081f50526 0x1a6c47d89691176) (w 0x26d44b7896d1292 0xa4e11889730d32 0x395456b8813126d 0x291c54e89f30852)) (q (w 0xa4c0eb88e10372 0x23ec11781d30342 0x25bc4b689490d36 0x8c44b98699136a) (w 0x18ec2f582508527 0x1074213842900c6 0x16bc56b893706ee 0x2bbc53e89f31caa))) (q (q (w 0xca647081b9148e 0x75c51f86770cad 0x26d414989750652 0x23ec11781d30342) (w 0x1a644b689490d36 0xa4e4b7823112e6 0x18c427826f049d 0xddc20e842708ae)) (q (w 0x6e472a85b1126e 0x3a402286ce849f 0x1cbc2f986d7015e 0x7fc51b82e505c2) (w 0x93c2e788db1222 0x1f7453e89f30e92 0x2a1452386cd103e 0x75c47081b9082a))))))) (q (q (q (q (q (q (w 0x181c11f823512ea 0xa4c4b88ae50c4e 0x1a6c4b688fb1292 0x68411889730d32) (w 0x25a445d89250442 0x3a611781d312de 0x17120e9c2a3151d 0x29a47cf42218722)) (q (w 0x8c61438ce2845f 0x36c2618a8d1951 0x2214096424f89aa 0x4b608f8489056a) (w 0xa4e6548a89185d 0x1b5a194c31f0331 0x50c5b68303063e 0x1b343738bcf13be))) (q (q (w 0xf6c10b8604870b 0x2a9c39a8b628723 0x2821cbc44f1682 0xf5c0e040a18306) (w 0xfd606b8bac8383 0x11ee64181ed1485 0x3ce225dc3d71355 0x3046a745b1868a)) (q (w 0x81e02a82068183 0x104a04bc099012d 0x59460b409980ee 0x39c54a8d4c8bd3) (w 0x18b614188c68bd7 0x199615788df04ba 0x24fc49e845d1265 0x25b2349c9351286)))) (q (q (q (w 0x2b7c4b646bd82d2 0x1cac72484c08d83 0x36723ebca031526 0x8cc10e47fd86fe) (w 0x14fc314421d813e 0x204e6d789608c53 0x236e32f847712ca 0x97c46ecba51371)) (q (w 0x23de690835691c3 0x28b2492c16912d5 0x1c8a04dc1550136 0x3642af49c7868a) (w 0x275e10a86009393 0x3902254c4a90919 0xa0401f49e598aa 0x279e06d84c28503))) (q (q (w 0x27ae54082bd189d 0x2dca4fdc0371605 0x140c249fd8302 0x15c56481849427) (w 0x6167d18dcc80af 0x30ea117c22f14fd 0x304a0eac1d51f06 0x29da512c0691e8a)) (q (w 0x29cc5ea857d0f16 0x1b123c5c4530a3a 0x20c2124a3598ca 0x28fe229851c946f) (w 0x2662527c46d097d 0x14d43bc4a698956 0x29ce1868eb494df 0x379a544c1a71ba5))))) (q (q (q (q (w 0x2bb41d547538ea6 0x133c2b54a8b86ea 0x2a3e1bf8a4e951b 0x12b62bd84ad1351) (w 0x3aea4d4c0811711 0x16ac40c4aa18b3e 0x2ad61a28ccc9567 0x23ba2abc36f0aad)) (q (w 0xedc24545358a6a 0x10062008a5e8917 0x248a477c00b19b9 0x3b7c4eb49238016) (w 0x2af628e8bb894bf 0x3e62049cab10125 0xda41fe4ac19f2a 0x2b260d28bb287fb))) (q (q (w 0x1c1a235c37108d5 0x3c342a047078b2a 0x15e02880568a83 0x354256fc16315f9) (w 0x18943634ae388ae 0x2bf61af8c4c95db 0x11c21cac2870729 0x6240fd447186be)) (q (w 0xff61b883fc83f7 0x15a096c2bb0259 0x1dc01f4057800a 0x2c5e11f8b16961b) (w 0x17aa15ac2b50ce9 0x3bfa58dc37f00d6 0xcfc74a4b1f810e 0x9cc2bb4b2b8686)))) (q (q (q (w 0x7416c42739742 0x2e5c1988b518082 0xd546a687c51dc6 0x2d663b18a0b0e92) (w 0x108a461c2671185 0x343257ac9ab15ea 0x35646044b6b8776 0x2a445e984590946)) (q (w 0x1fb456b445997aa 0x1e663cc8c0096f7 0x4da5c8c06b1d4d 0x4de27a84ef01ee) (w 0x1e620e2c1c5007d 0xdfc6c44b9b9ce6 0x213c6f18838974f 0x2ece51689b904de))) (q (q (w 0x2ed64f68e4d0e55 0x36343ff88db1599 0x3dac286886e91b7 0x13464ec856d09a2) (w 0x192a168c2d1118d 0x18746f5864f1e92 0xd14394461d9b62 0x24d4087890a959b)) (q (w 0x2f2608780c29773 0x2b165628f81029d 0x22e003800b0115 0x259a5e5c0ff110d) (w 0x24c40894bcf9c5a 0x2f464ac893712de 0x59e0b384350fb5 0x4125e9cd8312e1)))))) (q (q (q (q (q (w 0x187466c41058a1e 0x2f76623814e8c3b 0x24f44a08f63193d 0x2fc6286894497df) (w 0x247a5f9c0771281 0x2b3e56788890672 0x24d25fec68b19e5 0x28f43834bf197e2)) (q (w 0x18b6143862c9803 0x99260bc37f097d 0x9bc4264c3b999e 0x140c6cf8504988f) (w 0x17fc5508604989b 0x83e229820e9543 0xa8c27a8751060d 0x5e44f6475188ee))) (q (q (w 0x194c34e8b4682f3 0x315606d8876989f 0xc1c19282a31339 0x94c3444305860a) (w 0x315448045fd8bfa 0x15ac41f85688d13 0x36e46fd86888ad3 0x3c1a344c4c1097e)) (q (w 0x20fe2b589d9085e 0x2bb62a38aed06e9 0x1b1a62ac11d1489 0x2f645dd4c598482) (w 0x2a1a5ddc5431b0a 0x150c0ab4a8788ee 0x31960358ef298b7 0x221c42181591205)))) (q (q (q (w 0x17243204159920a 0x32be1e1840e98d3 0xc4a65bc37f1d39 0x29da060c3170182) (w 0x3e02665c543112a 0xc8c4454ccd9d8e 0x335e26a87b0999f 0xfa66ec1ff15d1)) (q (w 0x2d6c01f4ce399c6 0x33ce2c38aa299cf 0x2b2630d87d11591 0x23e267ac1651099) (w 0x4d401f4d079db6 0x348673f803e9a1b 0x26fa695c2871e3d 0x34ee5d4885902ca))) (q (q (w 0x353e03b815b14c9 0x278a6a8c9631136 0x1a561b4836b0d2a 0x2f0e4a38bc310dd) (w 0x2bbc0a7863f171d 0x2e9427e8a470dca 0x302422a8eb5007e 0x8ec3038c8b0c52)) (q (w 0x164418b80f70c4e 0xd0c36382350626 0x15ec0aa85770852 0x16460d38d251022) (w 0x258c4c9845d1319 0x18fa6b1c9531332 0x2bbc6b18d6584e2 0x1e745018a471002))))) (q (q (q (q (w 0x181c3148dd10d3a 0x8d418982970476 0x1b1c3138c8b0d2a 0x20442bb84290686) (w 0x16462c881a71a4a 0xc5c314ca130249 0x1a7411a83431a0a 0x37542c885430a5a)) (q (w 0x375234ac343034e 0x4920d3c343034e 0x2262092c3171a0a 0x118403b87231a1e) (w 0x13f43728a851576 0x2bbc6a882711d5a 0x141c5bc8a47007e 0x49418b805101ee))) (q (q (w 0x188c0d38607046a 0xd0c2c885430a5a 0x251c65b895e824b 0x33bc499462392c2) (w 0x3dc09289351286 0xd0c0d38235062e 0x1a542c8852d0a0e 0x33bc6628d8c824b)) (q (w 0x1a7409241a788ee 0x49634d83431886 0x15fa11ac1f515b1 0x34621a1ce1b1c4e) (w 0x133429042d585aa 0x277a2c8c56d13b6 0x17ba3ceca9b198a 0x28b24edc3e907e2)))) (q (q (q (w 0x31ca577c1550afa 0x161448b45458a8a 0x37f44814b799232 0x322e26789ec98e7) (w 0xdd2662c83711f5 0x127a1dacd35076a 0x29642094d19874e 0x320c23d828e9a4b)) (q (w 0x17b45d788a09a6b 0x39cc209872f1406 0x28c444248a186fe 0x186c67b8cd89aa3) (w 0x11c1c18b2899b3 0xe7423e84731cfa 0x1614230841313b6 0x29541e18caf1452))) (q (q (w 0x13f43d58a470fc2 0x186c7418d3499ef 0x11dc17884b49ac7 0x360e730826285e3) (w 0x13d20bcc43502f1 0x32d26c4c477021e 0x55c50c4cb5810e 0x7a458e8d9d823a)) (q (w 0x25b20f4c26304ce 0x137c4b74d9f89be 0x28b45088d9f0e3a 0x109c21484530776) (w 0xa5417780351cda 0x82c0fa81a3055e 0x21c1318267140e 0x137e0e68cb50d3a))))))))) (q (q (q (q (q (q (q (q (w 0x109c187803505dd 0x281c043869b189a 0x18244c84a11839a 0x174a6cfc5f30e3a) (w 0x38540b28df911c6 0x23144c58857132e 0xdd42488d9f1256 0xe4184838f1d62)) (q (w 0x1a7413381f505de 0x1c7477d8a188ba7 0x39b421486411ce2 0x1fbc40687e10ba6) (w 0x1b3420a8a470ec6 0x76414381eb018e 0x82c0fa84df001a 0x21c1318267140e))) (q (q (w 0x73434d8cb50d3a 0x137e62f8a1883d7 0x28441dd83d103d6 0x734131826703d2) (w 0x28620f4c69b010e 0x99c42981eb82ca 0x174e04381cd04c6 0x99c2e981e91dcd)) (q (w 0x7a604381cd04c6 0xfb41168d550795 0x12a4099422d8b2e 0x28b40ab852f0a02) (w 0x31341e88a1902aa 0x2b0a1e5c69b1b3a 0x164454d814f00de 0x213c21481571076)))) (q (q (q (w 0x2dcc64280f7023a 0x211c4288013189a 0x16ba254c84b107a 0x17bc12286071892) (w 0x161425483bb0e3a 0x2ea4137885b10aa 0x294437283cb04ce 0x291c3f089f309fa)) (q (w 0x1a6c0f4803f0d3a 0x164613789be8797 0x1b341e5885702ca 0x3c121e5c1e9007e) (w 0x1c9c42a83311abe 0xe4c46e8ba9066a 0x20f4254883b0db6 0x1bc5a58851108e))) (q (q (w 0x53c06f806300d2 0x1b9452887330a82 0xbdc27e86cd1536 0x3dc2f3803f0026) (w 0xf5c626811d02ae 0x1a634d81e90796 0xc3455387350d89 0x1814697859f15ea)) (q (w 0x31345a384570bfe 0xf5c34e8e1f0976 0x27b20f4c0810d36 0x278a19ac9711376) (w 0x25b21e5c4570896 0x105440689ed13ba 0x15bc40c833513fe 0x10a41e58677170e))))) (q (q (q (q (w 0x2a9c34d869d08aa 0xf2e22881e908ae 0x5a43ed85071521 0x115421483cb12d6) (w 0x29444ff89d88797 0x112e214845509fa 0x17c401f81f51985 0x25c44b786c11aca)) (q (w 0x12a634e893112e6 0x1f8425488250895 0x115420a87ef148e 0xf2c34d842908ae) (w 0x1e5428043cb83d2 0x2094225c52f0af2 0x1c8c34d8155023a 0x3502254c0690796))) (q (q (w 0x18cc2d645798102 0x16be2c28c690bde 0x174e4a78e3d10ed 0x27cc20a87ef0b5d) (w 0x21e22d7ca470fc2 0x21f2319c9511c7a 0x18cc2d789551c7a 0x1b9418b80f70ba6)) (q (w 0x16be13883bb09fa 0x16ba10ecef90439 0x1a6c34e8c851446 0x5422d7c687063a) (w 0x21ec38e80d9048e 0x26644c689531326 0x32141dd85af11ee 0x1d8c27e86e50102)))) (q (q (q (w 0x87434d869d0d9a 0x16be0408579007e 0x7342e9c3af04c5 0x16be04085af0c67) (w 0x112a393c9a913f9 0x1c9c2d7811d02fa 0xf2c34d81e90d3a 0x1a1a225c4a900d2)) (q (w 0x16be01f821d186a 0x7d46f88d9f1979 0x281c1318b31050a 0xa5c1578a5d0b5e) (w 0x291c3f08081011a 0x16be34e8a850ffe 0xbbc13182851981 0xac01a85af164e))) (q (q (w 0x1a6c0408425006e 0x16bc4d481808b5f 0x1a7408e8c4d0776 0x1a41e5869b03d2) (w 0x60c04e41818952 0x15e434e808118ee 0x264419c88968307 0xb4654882d08953)) (q (w 0xf2c22581810305 0x1d120c0c007000a 0x226c06f814f0662 0x24b44bf88c912a6) (w 0xfc07b8a1517c2 0x1841198a07062e 0x368c133831d0142 0xf2c04088191432)))))) (q (q (q (q (q (w 0x1b940c08a6f000a 0x1c366876309fa 0x382c2d840618d36 0x1c0f48061140a) (w 0x18634d818114de 0x90440c83af0141 0x1844d48abd0c72 0x1434e83cb0102)) (q (w 0x28d2030c181000e 0x33fc31589a91b8a 0x2f54092857702aa 0x7a41e580610a5a) (w 0x1a6c0c08a6f000e 0x27c6db8c5880c3 0xd641aa8267063a 0x1b3404e876302aa))) (q (q (w 0xa420f821d140a 0x6045378061039a 0x1c04081e90796 0x14034869b000a) (w 0x11dc6d34029800e 0xb2a030c6610cba 0x2d0c14c80090bf6 0xe3c2278d3707c6)) (q (w 0xa42f1800506d2 0x7bc2ce869b168e 0x1a740f785e10d3a 0x181c31e8d3a80d3) (w 0x1fbc12681f50c02 0x1b3420a80630e66 0xfc5d284250fea 0x2c7c1b4838f076e)))) (q (q (q (w 0x2d1c2f085df1c06 0x215204ec5c70d36 0x3a344a5409f8b22 0x16642c9895b1306) (w 0xb140578d608143 0x1614706865b0982 0x215c23b845d099e 0x212c42d884d109e)) (q (w 0x27c4d289a70b22 0x1eac63c8a2d05ba 0x291c4f986cd09fa 0xfc04fca850ffe) (w 0x178c0f681351762 0x1a6c17b80131c66 0x1434e809d0b8e 0x114c04f41358052))) (q (q (w 0x21c018803f0f9a 0x1a6c17b8013026a 0xa434e809d0b8e 0x21340f1885c813f) (w 0x16440c0c85b026b 0x60e3668a850ffe 0x31740aa81e38fa6 0xbbc14b8e970ea6)) (q (w 0xa64016802f0c8a 0x16742298d35084a 0x1a404e8b43135a 0x1a6c34e8b470052) (w 0x7a604f8cb5007e 0x10a4607831d1765 0x16746b18d351712 0x134473b41ef807e))))) (q (q (q (q (w 0x79c0f8803913fe 0xedc3248e850bc6 0x2d1c01484290c86 0x10946158eae8073) (w 0x7bc0c182970072 0x2d0c27e8c7914a2 0x2d1c0148069013a 0x32d401f869b0d3a)) (q (w 0x1f4c0f48a2d013e 0x27c65a803f145a 0x172c51c403983d2 0x31720c1c00516a6) (w 0x78c0aa809b08a6 0xbbc0f682970306 0xac01a85e306ea 0xe41c78031006e))) (q (q (w 0x26b45a1803f00be 0x1404e809f196a 0x1a6c34e8b470052 0x3c2a01cc0690b3a) (w 0x59442a885d0b92 0x1342578a8080bf 0x4945588aef0af6 0x97c0ab805f18b6)) (q (w 0x5545168353063a 0x28643b187ef101a 0x1a745d486cd082a 0x98c1058788809b) (w 0xfc04381cd140e 0x17c1a9404d809a 0x1fbc36687631432 0x2a1202fc415101a)))) (q (q (q (w 0x3ac402f406991b6 0xd40d182ef0612 0x82c5818267052a 0x281c65a80c704c6) (w 0x1a6c0028087039a 0x17e026869d0052 0xfc4258f0d0b21 0x215a04dc05f0d9a)) (q (w 0x33d40b2885508ba 0x1b345d2809b137e 0x1a7402f8a850ffe 0x317c4df409b8052) (w 0x17c3668ba50136 0x8d4189409b8d36 0x2c0a04ec2ef035e 0x27e002802d006a))) (q (q (w 0x27c177802f13f5 0xa4002809b052e 0x359412f409b809a 0x26e40fa86010c0e) (w 0x75418e8ad90852 0xbbc04e81af0396 0x2e9401f869b168e 0x366a04ec4150fde)) (q (w 0x172c18589b9138e 0x27e5d28005063a 0xc5c1dd80f71a25 0xfec09b41838c0a) (w 0xac0f941378776 0x18c09b8aa1084e 0x60c0fa8211049a 0x317c0ab8cf508ee))))))) (q (q (q (q (q (q (w 0x13401c81551e1a 0x1eac1488ba5007e 0xabc366873309fa 0x17c04d809f05da) (w 0xa434d869d168e 0x17c3668ba5137e 0xc4c18e88e0813f 0x4de30385fb0c7e)) (q (w 0x17a45128fb31099 0x9346098b8f1bea 0x10a409b860103ea 0xb401a8425084e) (w 0x26c04f809d019e 0x1b9463c87330fde 0x2e9427e86cd082a 0xa4026805f007e))) (q (q (w 0x13634d869d168e 0x27fc27e89ed1de9 0x10942148453145a 0xa4067802d006a) (w 0x213a01ac04d0d36 0x1b3421489ed0b22 0x17e0268453145a 0x17c2678553109d)) (q (w 0x17e0268453145a 0x1b3402f85911095 0x17e0268453145a 0x3dc2a08d8f0301) (w 0x1b943ff831d062e 0x1a6c27e8a851372 0x17ec17782970eae 0xa3c1f181e108f6)))) (q (q (q (w 0x99c11d83f91616 0x17c64286510c96 0xa4002803f006a 0x355a01ac04d0072) (w 0x28b45b984530f16 0x21c319405f82aa 0x13401a8cb500be 0x327c4b840358072)) (q (w 0xcd464f896c8073 0x115441289ff13da 0xfc01a842908ae 0x8a424e8fa6809b) (w 0x1a9c4cc892d1192 0x1aa464f8d091432 0x105440686cd0ec6 0x17e4f6872b07de))) (q (q (w 0xe402f817310f5 0x25b201cc9ff104a 0x27fc01c898d02e6 0x28544c64039904a) (w 0x380429d89ea80bf 0xc7434a867716c2 0x368c68086a71302 0x203401a8081193e)) (q (w 0x1d8c02f8039082a 0x19ec221409b8d9a 0x385c4ee837d07e2 0x27607882710e16) (w 0x1c2c70b83f10885 0x21ec26984cb04e2 0x3a1a04fc86d10d2 0x17c04d809f09aa))))) (q (q (q (q (w 0x1fbc3668763011a 0x2a143ff80a1082a 0xe42b08029080a 0x27c04e405f806a) (w 0x584437886910f6 0x17c7868c5f1df6 0x1ffc05080390ac2 0x2a1463c87ef101a)) (q (w 0xd404684fd082a 0xa434d8405007e 0x27fc20a87b08073 0xa34674405f904a) (w 0x391c0278b430bf6 0xac1fc817d07c6 0x109428e8abd1e8e 0xa40028b731712))) (q (q (w 0xe402f80350102 0x1a7434d8b47009a 0x99c4128a188057 0x20401581cd04c6) (w 0x129464b4039806a 0x38cc01c84551a5a 0x1a741318a07000a 0x20401581cd13a6)) (q (w 0x21ea014c029006a 0x2fda015c7d51c7a 0x2cda01ac87f1ea6 0x142264039805a) (w 0x1404283b8809b 0x82c141825c809f 0x56c3df405f839a 0x22146b58af0811b)))) (q (q (q (w 0x2760d18bb68137 0x27e1bb80630bd5 0x4de1a986350d65 0x60650a8a531e01) (w 0x29ec42f84d51119 0x72e3f186008307 0x215a0eaca5f0c5d 0x19fc67941e184fa)) (q (w 0xf0c36d882d0f8e 0x39f446241e3878a 0x23ea0f4c189031a 0x19c55b41ef84da) (w 0x17c2033c151029a 0x38c20f8c189031a 0x116c5dd82df00ba 0x1762a1857d1936))) (q (q (w 0x28a2108c25d007d 0x30b210ec51108de 0x23ac5ab423382fa 0x90606c86f2846b) (w 0x2dba0eac21503a9 0x70469c424d899e 0x29043f083d284db 0x12ac476428f948e)) (q (w 0xe94600429182f6 0x2a941648229093a 0xfbc6d18a191506 0x2334295856b13b2) (w 0xa44270817b125e 0x14e407d417b90fa 0x1424217877081f7 0x309426c872b13da)))))) (q (q (q (q (q (w 0x23b2148c4fd14a2 0x21f442d81770aa6 0x5f4179889c82ef 0x320c4ce887d02c2) (w 0x25cc23284df04ce 0x292a14ac17702f6 0x5dc23282950222 0x137c133817b12e6)) (q (w 0x5844e488ec8223 0x306c2be417790fa 0x5de0bb8954852b 0x23b453481111286) (w 0xa3a088c87d02c2 0x2cca147ca41048e 0x181c14780d701b2 0x28644cc82671cea))) (q (q (w 0x5dc4a184550956 0x2654366859110b6 0x5ec4b981610222 0x13d2088c8ed10fa) (w 0x1eac0848a9b0162 0x3144621417789fa 0xbec16c417b9a6a 0x13840b9428f802a)) (q (w 0x104163828e8533 0x1f1407980f505c6 0x282c38187490f26 0x241c0738c5f125e) (w 0xb1e2638b60851f 0xa644b985431b0a 0x3bf413e8ad310b6 0x1d6462f811106b2)))) (q (q (q (w 0x13541474299882a 0x266414c887c851f 0x72414384188533 0xb450642df8bb2) (w 0x2d440a640338066 0xd5a179c92f02a2 0x10cc35d433584ce 0xee626a89e6871f)) (q (w 0x303a1e5c9f116c5 0x24c32743d39052 0x39bc32040938c26 0x2614119805c87e3) (w 0x494544405d8c62 0x3a7c4c742338416 0x19dc50189c50d3a 0xb8a20cc6311c02))) (q (q (w 0x241c77b80d705e6 0xc8c19882330832 0x17443e889d15a6 0x9f437086e510b6) (w 0xa6450c8a0309fa 0x18c40888983119a 0x37c40d405d863a 0x141c5b0423388f2)) (q (w 0x109c02d8b028533 0x1b4402d8e3285e7 0x307c4f6405b8732 0x30bc48e441998be) (w 0x112e1d28706883f 0x5cc2e386511331 0x271462f8c1f0d52 0x99c20c84291406))))) (q (q (q (q (w 0x135c395441989be 0x10ec0cc8a270ede 0x238c40e8275087e 0xf221dc4150eb2) (w 0x10920e7c1cd039e 0x320a21fc2630b76 0x10fc32843d387a6 0x11361c68d36887f)) (q (w 0x1802227c1d113a5 0x277a237c64d0b6a 0x129654d8da305f6 0x1e4c0738ed71431) (w 0x282c58c8c5f120e 0x12be34e86cd0e92 0x131c2578e6f1549 0x1ec2295c99909a3))) (q (q (w 0xa3c4aa4541898e 0xb7462f887d1b46 0x10942b9428f8d9a 0x296c12a83b30756) (w 0xdac6418b531486 0x15ce5a3861b157a 0x2ddc55e852d0915 0xa0c65e84530c96)) (q (w 0x1e2c2b9864f050e 0x44420c897308a6 0x1502245c4af130a 0x2bac569454198be) (w 0xa1c19a8d2d197a 0x150c3fa83b31bce 0x1c4c53b853b0d7e 0x189431385410aee)))) (q (q (q (w 0x15cc20a87590916 0x317c4c284530f16 0x44420c8973095e 0x382a19ac28f120e) (w 0x20c71082610bf6 0x3854133827d10b6 0x44420c89730a7e 0xcd44cc84150fde)) (q (w 0xece30384af131e 0xecc245c4d10aed 0xcd44cc841912e6 0x106424589728767) (w 0x1dfa245c3351332 0x13463668c5f15a6 0x343a2b9c05b04c9 0x12f22bccc5f00c6))) (q (q (w 0x109402d85731c22 0x15e44eb80290846 0x14b444e896509a2 0x2d1c1d9848b0a86) (w 0x282c088841912e6 0xa3c48384af0d9a 0x216c13e83f080b7 0x1fbc02d842908aa)) (q (w 0x25cc19a8999082a 0x368a02dc4af0832 0x13545b0405d80ba 0x2ccc62f887d066b) (w 0x261422f8a77051e 0x31c21d9c41912e6 0x29645d783f116f6 0x105427e8a030fde)))))))) (q (q (q (q (q (q (w 0x2ccc1bf83b31332 0x16c4a1828f0852 0x172147c4af131e 0x17620c897318be) (w 0xece1b486251579 0x2d1c66c8c1d1329 0x1eac257805b1286 0x25942a1889d0a0e)) (q (w 0x16e20c89730a5a 0x15dc02d805d1331 0x13f4147841912e6 0x1054147854080b7) (w 0x16e02e899900b6 0x17620a85410a55 0x250c4aa824110f9 0x131c02e852b08a6))) (q (q (w 0x12bc4c7841912e6 0x305406c895480bb 0x1b345058c5f10fa 0x119442d84531286) (w 0x21f2120c41912e6 0x1054120895519ae 0x28c44e424198be 0x15dc2bf850702fa)) (q (w 0x26547378a9d0852 0x10644b9811103aa 0x17402d899d168e 0x216c2578415103e) (w 0x9044cc84df04fa 0x16c4ce8c5f083e 0x54a02dc4150eb2 0x1354378405d821e)))) (q (q (q (w 0x140c1dd8c108147 0x4462d5853908da 0x1dac14f84750cc1 0x159c3f287e70d9e) (w 0x8ac0ef86350c32 0x2b641d08045003e 0x1b343998e4b04a2 0x2a143ff8a4713e6)) (q (w 0x77e2c2871f07da 0x397a120c69900b5 0x131c552428f8cf2 0x13b4207429f8b92) (w 0xfc67398dec8743 0x1c8c20cc5430af5 0x16143fd441f82aa 0x296c5ed84e288bf))) (q (q (w 0x142c45a44758c36 0x17240f7448b8a12 0x7be6d0896d12e2 0x12be43d80db1209) (w 0x512268c52d1a61 0x1166296878b08b2 0x140226fc5a11d81 0x194c6ea44ed8a5a)) (q (w 0x17603b805c8a57 0x16a1fcc3f91799 0x14fc26845419aba 0x28847ca89b889a3) (w 0x1744552453f9236 0x1dc465383528ae7 0x118e03b84628af3 0x6240c581871649))))) (q (q (q (q (w 0x16be73889928b23 0x2a8a2d8c69b0031 0xc0a2dac4770cf2 0x13d2181c10f064a) (w 0x8ca2ddc10d078a 0x201c48b42338212 0x335420745cb9236 0x1766717887a8ba3)) (q (w 0x16a106c2830419 0xacc02d45df8d36 0x1786346805a8567 0x16a2f1c68b00b5) (w 0x194c34845e98cea 0x17ee518805a8bd7 0x16a2c5c6530b15 0x19b402d46138ce6))) (q (q (w 0x18ce337805a8c5f 0x16a15fc653057d 0x194c2464485890a 0x123e329848e891b) (w 0x16a244c48900b5 0x19ac02d46398ce2 0x18fe329869e8c7b 0x16a15cc2b900b5)) (q (w 0x194c5c342bb8576 0x19ae3298b468c8b 0x16a336c6531021 0x155c02d466f8fa2) (w 0x19c63298cba8aaf 0x3452339cc8d00b5 0x194c5e246758ca6 0x1a2e6a9805a8cff)))) (q (q (q (w 0x34ba1eac65307a9 0x14c402d468d8ca6 0x1a463298d748a63 0x3a6a34acca500b5) (w 0x194c4c446998ca6 0x24632980908d37 0x16a34fc6530e35 0x194c64a46bf9732)) (q (w 0x1c6e3298b048e17 0x38aa393c653161d 0x194c52e47358ca6 0x86e329821a8e8b) (w 0x14d2200c6530801 0x1ca402d45358ca6 0x1dae45c805a8e53 0x16a3bfc6531af5))) (q (q (w 0x194c591478997ae 0x1e563298d708f27 0x16a3d8c6531a8d 0x16402d412d825a) (w 0x1de6329877880b3 0x1a4a139c27300b5 0x194c68146938ca6 0x12b632984ac8f7f)) (q (w 0x2a2215ac2b500b5 0x194c62647d18ca6 0x1f8e566805a8fa7 0x16a3f3cac900b5) (w 0x194c18247fb97fa 0x15162a2805a860b 0x1a20bdc65302f5 0x194c05040698ca6)))))) (q (q (q (q (q (w 0x20466a8805a8143 0x16a40dc6531dd9 0x194c3c044038806 0x17e62fc805a8ca7) (w 0x246a02dc5b100b5 0x68458345b19442 0x1a544e783168f03 0x216e33c86a4908f)) (q (w 0x15ac13386fb0f81 0xa8c4ef46fb94ea 0x1b143128e3e90d3 0x23d2436c1ab0d8e) (w 0x161478b487d8226 0x24f449f888d948e 0x44c76585f0913b 0x256245cca470fc2))) (q (q (w 0x44c48748cd899e 0x21f448148db9216 0x7f41648d8c90fb 0x7f636686e7053a) (w 0x2c5214ec5c91c95 0x10f475448dd80c6 0x24445d5890a91c3 0xa8c63648ed9236)) (q (w 0xb4e1698bf691ef 0xfa483c16f0e55 0x131c53d491d9dfa 0x24b6287872a9257) (w 0x2a6a497cbab1209 0x141c16349319c76 0x241a0b7c88702de 0x5be0b78887098e)))) (q (q (q (w 0x13f463c8e3b0841 0xb1e47c8019098e 0x14b400c833510c9 0x5b4163816f11f6) (w 0x24220b6c865110e 0x5b6263816d14f6 0x23e428080f71c79 0x31e4717842108da)) (q (w 0x6471d84fd0dca 0x24244328543098e 0x280a0b7c16d1256 0x108621089079526) (w 0x53c4a1c0451a25 0xe7424586cf021a 0x37c07289ed0e56 0x13f43d586e50842))) (q (q (w 0x1bcc120890092ab 0x23d40b784c71c76 0x38ba4b2c01908aa 0x2a24b9c4fd18f2) (w 0x36426a8bf7021a 0x30f447988a511fa 0x1d6437f86e510ca 0x1c5a054c41509fa)) (q (w 0x23fc4b2871782fa 0x260e0318ec892cb 0x2eb2054c0a90031 0x23e24c2cc3d1c76) (w 0x25942be852f0152 0x13c58140a982fa 0x2fb4261824106ee 0x10845208c7900c6))))) (q (q (q (w 0x25962728c3d09fa 0x3dc63084e715e1 0x290454d806317da 0x26144788965187a) (w 0x218c00c80a91c76 0x259661e8c2e89cf 0x644328c3d0669 0x261627388f90a5e)) (q (w 0x242420a875912c9 0x25ca4b2c8f1130a 0x14bc4b2856f08da 0x219400c84e711f2) (w 0x25961928da289cf 0x30524b9cda50af5 0x30f405488431c76 0x139c27e86e511ea))) (q (w 0x1d6c55786b28153 0x68410581d689cf 0x75e3d486a48343 0x23e23d4c2671371) (w 0x20d24c2c8f113ca 0x150c4124989899e 0x98f8e46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(12,1491030),(20,113812004331655),(21,10552618593931683037271),(25,1058448728514551943),(26,86447494243346117275869216),(28,114363102060679),(29,1139543212648267957),(30,126456119214177),(31,1425454),(37,247610677356250354299502420008),(38,8634008573885799587975),(39,8486434621845811880075),(41,68915745429563624255717533),(43,932345739924955275),(44,70730425570697160346714208),(45,933974),(46,10551947481162623344662),(47,8892172917275381571719),(48,111834936455214295537082418),(51,963203791195364248659031146513),(52,70730646931578211273465906),(57,1080990366688133217),(60,282280555275775397087943393303),(69,113259563843727),(70,702641815480746017),(72,76473413581726354863652979),(73,1139543212715114672),(75,66498631664601462463430801),(76,1504245711217672239),(77,76170997447705630625464474),(78,131953543487632),(79,7342448203917374709792),(80,203424281813093),(81,47833453633558),(84,123707273224246),(96,8043627195683057139855),(97,12765628834200420999194),(99,1080966727188471920),(101,1012721392766761445256486690830),(102,134702255218834),(105,104576326629737570555781146),(112,247725469443760142),(116,128657894252640),(117,29319845736440270149992480),(119,1491095),(120,12618090910408166268998),(124,7018293144695921571928420030791706),(125,1139531115805499549),(130,247617327665806401165731299357),(136,503678055741790088286143465109240276279323),(137,486447589735653418),(145,71032730812568866141888668),(146,1139534413333717165),(149,1139534415615238288),(150,986391134476591218),(153,544755278406032920444406988938),(154,916151799441246122774821748752),(155,114859759342610678390005820),(157,157240564826126),(162,9335137994166656237728),(163,1523798),(164,1085491220019650705),(165,1139543212648267893),(166,157232310468630),(167,157232310468622),(168,157232310435854),(169,157231907782670),(171,10470162465),(172,594281947732747471301391278134),(179,53332488609809),(181,123155772473377),(182,977381185167450166),(183,1013429225384730678),(185,62128917250080),(187,50032745381907),(188,436897547668365329),(189,76473450479729096623521907),(192,4169401058206027210784),(193,85770296516636),(194,579424854020289055635369484460),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(203,1396179112242405431),(204,14905419600110310195234),(205,92918531571846),(206,9298240006262598221958),(207,99515601338502),(208,8486344547104082747565),(211,56826413126651923451830359),(214,194621209362531),(223,10846928735012546469894),(224,8670996659618042208395),(225,10847144912192706764806),(226,100616656707630),(229,9298240006267967348906),(231,100617059360865),(233,517946396431958042),(234,9298240006267967332527),(235,63778654224416),(238,68726725247035),(239,1382802750310584181911351040286974821047517218),(240,1053921485226065969),(241,11419263973348417458889450578661860031988794277894),(244,1630431714076123171),(245,393233),(247,72544035688058035408396335),(248,199018853261347),(251,1085492868750647441),(252,2170465435547780508135207559380998),(253,20605305834445075151186452002658992134),(254,4243233067197262110767),(256,206715904262229),(258,163425616307353245215308726278),(259,119860794843279),(260,10994736881380184383498),(262,1085496714558021798),(263,1085491219147350155),(264,96768433111086),(268,1085463728873414795),(269,76473450479738993033724019),(270,4612167953621134778447),(271,1053944578930204810),(272,8560329705973458714759),(278,2211005499581924213504224828604426),(279,4611951758295341178902),(280,1085494515534741673),(281,104584702257691367991533587),(282,53171148235782918548197830368734437382),(284,13356005721448724906026),(286,76169041687463665823301664),(288,1892466),(293,1360149213027319846),(294,12987070831177098330141),(295,4243142988607644950553),(303,131951059927073),(310,71032804635591001771557038),(313,626468390451578603394167332978),(319,2271877479334687806636249575604240),(320,97318390079534),(325,1085464828586500252),(327,563013182924087356),(328,1010189298781438891347935494169),(329,4612203964823819780118),(330,1085491219214500000),(332,139094462758944),(334,13208386732862775025702),(335,14563549287),(336,109412029908202684592807978),(340,11289668611578937106450),(341,282280554095039643588122443794),(342,11289920815357093109778),(345,102816485367922),(346,68312389427989571186147442),(348,102816619585650),(349,102816350888050),(350,936862535436583047),(351,819754100241612915),(355,981904027993137206),(357,102816753819818),(358,704572),(360,1139531664017686696),(361,4243161012350191091737),(362,139102986379445),(363,16107044897),(364,282270278373146871828672757766),(367,8892371099300633370793),(376,4243165518152532975671),(377,8634058125027579355278),(382,91276150149420264703877134),(385,1414199008578461746),(386,94909974516707936260407322),(392,1085481321395208337),(396,27808651491857247890653210),(404,122105197404644304371384354),(405,960671695881713977011655163933),(410,1139531657842524185),(413,2515266397298923014271456770277404),(417,1080992018774425760),(420,8412728728488490205391),(424,12765583798204147130397),(430,262473514573395310948597170186),(433,1282437145588709876344517400990511179273355296),(435,14794739153262386675778),(444,4612203991214515216463),(450,16616688732438838410733783525577801734),(451,12027664488512367419398),(452,846849518089030855946956030024),(453,827042477460455760500823244872),(455,4612194978516896579613),(456,1058470171138973835),(458,8892371099300566261929),(459,76473450479740094760231119),(464,100948737442090797922213902),(468,71032804604059206840443037),(469,8892357587952868196564),(471,1450016),(473,1139543212312625357),(474,8670996655769617293516),(476,1540278906014588953),(485,626471413245788026278073835696),(486,4243215057748501389391),(487,12175328519691929477130),(489,9335137998015148032176),(490,1058469622188712051),(494,71031291808897980798419078),(495,68727195140188),(499,130307833176253),(504,481935193277063238),(506,409860005374984217),(507,8264961063382422315067),(508,8892398120348642025670),(509,111611974123661),(510,132506587996365),(511,9298244509318241452204),(512,130306826412147),(513,76473192193796215496368242),(518,1504246261309063238),(519,1504246261309063182),(520,1504246261309030414),(521,1504245711217672206),(522,413),(524,1139534415279685789),(527,139103322177569),(528,517963990832963606),(534,123314603015258981840576578),(541,2535548817783755674507600392880145),(543,72845455409661261185933454),(544,8855139796093801996316),(545,2028478670243140771177216585777168),(547,70730425516595134570651674),(548,76473450457222095818039496),(549,277330306866190676790396420130),(550,1085494517682487497),(551,8671010148973494280327),(556,9335137994166656262304),(557,1026944424327389329),(558,111829881547431942942285874),(559,896306371617738378730550288463),(560,12765628834750780792858),(561,43433863675930),(564,8855450582408893153424),(565,9335137998014946844841),(567,72846488553457116522037415),(568,2332724718724998253256490438705158),(570,139104396075225),(573,1139543212648169641),(575,12470404365078758055954),(576,12470512451469814947858),(577,12470512453668838203410),(578,120410819158130),(580,120410684416114),(581,117269494288334069109948482),(582,116562393710707),(583,119860928594035),(589,13873626950668336824372),(591,16617236399593237087901235419493253126),(594,32439284269078),(596,1135033560404377661),(597,7583686688),(598,74055119180124525641859187),(599,1080963973643952151),(601,138546787049495),(602,1558296054712647739),(605,1058466322848489614),(606,842273747042099354),(607,1540279456911474758),(608,1540279456911474710),(609,1540279456911376406),(610,1540278906820018198),(616,626468390562272581384421376207),(620,123314123386405014953541657),(623,134702188298408),(627,1445724207648178236),(630,1139534415481421978),(631,1558296054712647754),(632,12765664863547799822362),(633,1558296054712582170),(634,1558295504352788506),(636,792729753027223687),(638,428),(649,1026942225773822109),(651,157239759601690),(654,16175112400),(656,123314123386407213708361757),(658,2028478672963555933725056765018140),(659,2515266406971510306941989988876316),(661,1139540460714754163),(664,9335070435223637811314),(666,1139543211574403187),(667,9298240006267967611082),(670,8634089656272956285088),(671,1080966175620202544),(672,842266599142613106),(674,1139527816330846322),(675,1139536064882999453),(676,1085496717980590253),(678,467997858884264306003884032134),(679,871585957584304634248542478368),(680,1585320400450560032),(681,3154378769),(682,856757874586225719177231654945),(683,9335133493865563725938),(684,1058470171944280203),(685,10551929466763308433433),(686,123159127375905),(687,43433863675926),(690,277331515939561726010775109666),(691,307042983687456028022492430370),(692,12987588745134581940303),(693,1585320401323098144),(694,1585320401323032608),(695,990912328639144093),(697,7584022601),(698,128657893703713),(700,53171411991295245658427545308035973154),(707,194620672491619),(708,194621209395299),(709,15705333875),(710,15705358563),(711,1859767),(712,247723820377620494),(722,132506990485703),(725,1139531116342124698),(727,1080992568865276009),(728,1080966175620202557),(730,563013181917323351),(733,1558295504352829451),(736,124807925784691),(741,108207716328594867174817850),(744,454633859402235799525011484646539853447182),(745,96218408665120),(746,13282160193960348811304),(748,1540363021472948306),(750,303),(751,1499250),(752,134704470073458),(753,139104664068210),(754,131957033337000),(756,1099002567986659442),(757,138554908508275),(763,1035942277397692616),(764,1139540460714762354),(765,842271545871089778),(766,4766938248330156740082952647827598),(775,1013430326641533073),(776,13577366650333038239821),(777,124808731189362),(778,13429734148749316948012),(779,500916249433730844048614312445708524388418),(780,13429788193594314162220),(782,626470506330030860124707995828),(784,287236849089221411937397956634),(785,886435798775263854489156403279),(788,8486484172435084238994),(789,1080994218401956012),(790,8892357563211104788655),(791,15235440754),(793,15235178610),(796,14161436786),(798,134704335839346),(799,15436529779),(802,134704335569011),(803,123314123386405015691821122),(809,76473413581726355199197299),(810,9335151511563212128465),(811,950376),(817,76471457997153916479946886),(818,596756014607177867081553363110),(819,1666400589322141746),(820,3948067152569081397327),(821,15436898419),(822,134704738500723),(823,1139540463198052466),(824,1139540462862499955),(825,1139540462795399282),(826,70730278001253119375802483),(831,990912328773484659),(832,68723436552224),(835,62126433886240),(836,103371644007166285533864018),(837,986399381619105906),(838,76171182131347190535807091),(840,6899902034917157068915),(841,916146359718113031114648567858),(842,846779544618819698),(843,33067857343278268256500813882572209388418291269666),(844,1135039055345377392),(845,9297969755651815940211),(847,1013430326574817395),(861,563003285104230429),(862,126458870415393),(863,990912327095312498),(864,8634112177563386011744),(870,432),(871,14351864145614343323654),(872,1035941727305842822),(873,14499438098204019736582),(874,14647012050793696149510),(875,14315123789751604543522),(876,2312442301262406305528384630046738),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,3449143),(881,990912328505090187),(882,3514655),(883,3547451),(884,37782916774058281973399612),(885,62126433763345),(886,32438814507037),(887,1582191371073917348503010435743750),(888,48384350666774),(889,463919145969901590),(890,119857237147681),(893,3549773284930045095102916887576602),(894,118477903405421912725274630),(896,3514649),(897,3547417),(898,1825580289944514897476308764278790),(899,277330306866150144393750085666),(900,3383583),(901,6936818044912748806259),(904,98967590600790),(905,9335137992516986142927),(906,12322934001327489499150),(907,1026944424595398801),(908,2515266397298923009767857142906908),(909,1135039062928679000),(910,517972787932512298),(911,58830449360938),(912,3186983),(913,1277985),(914,3186987),(915,1135039055211135064),(916,6936818041062914310258),(917,53332488683552),(918,708169410360348741612343779360),(919,463901001343385614),(920,24181431311148993462222862),(921,3547439),(922,5132043911975423523374924035129459),(923,3186995),(926,3350835),(927,3383607),(928,113652235435006656753975369),(929,123159932780577),(930,916151800253308249208303517746),(932,3547447),(933,3383611),(934,203417369329699),(935,9335137998013403193519),(936,284753715308100463677694885914),(937,72846193360505497414140073),(938,8043694750228364476572),(939,1179681),(943,8855473046524315656291),(944,21475319837),(945,3547457),(946,3187015),(947,11585037213481465954351),(948,2990435),(949,68915708536074926610923634),(950,3285329),(951,14942313105852063088706),(952,15052993570294320398402),(953,3318091),(954,22951780374),(955,1022419930287661190),(956,990912328437964915),(958,3318099),(959,1139543211977056371),(960,9298244509315087335593),(961,103371201177185291808202822),(962,981886983817887818),(963,43432856961041),(964,842273747041992818),(965,1139543211977072800),(966,2028466291749516060052333485178886),(967,6973693518111768363158),(968,8670996655768945770638),(969,70730241049186286936604787),(970,626468390340871112955428175987),(972,100953940049995798590119950),(973,1396172513025007638),(974,846779537974099990),(975,371),(976,2515308503280075497729613917339700),(978,8670992143371883397274),(979,1288072926284955665),(980,11878760480),(981,3514715),(983,1630361895557636173),(984,1103481976277581939),(985,1080944184179867760),(987,37783175050993862202327072),(988,1013428677307007121),(989,13825064993),(990,2312442312143882537840047045541906),(991,6899902032168378056819),(993,1053922586415644778),(994,1288077325875019802),(997,130305953980587),(998,72846414743955678869184710),(999,856725234659007280464064102416),(1000,9334894774494520754291),(1001,986399379404505203),(1002,1080983769819512859),(1003,66194370657973198062354454),(1005,53332488618016),(1006,3416427),(1007,932341891634348167),(1008,3481963),(1009,9334894770645156020338),(1011,76473450479738444485828722),(1012,277331515939597768003812868140),(1014,3288653839),(1016,132503030833198),(1017,8855419053355559501905),(1018,8634058125577939419334),(1019,48384350666807),(1020,6936818045462168944774),(1021,1139531664151781490),(1022,103367400792108542871592982),(1023,3416435),(1024,3449203),(1025,113259361976353),(1027,1612350795918622790),(1029,14942313108601580388418),(1031,9298244509318241714380),(1032,71031291772857637833588850),(1033,916146359274931756155043266610),(1034,16175112241),(1036,15033663521),(1037,950359589014364275),(1038,175924612169745),(1040,1288082823433101326),(1041,1288079525166710806),(1042,1835041),(1043,12765709902292852490266),(1044,1139543212648112304),(1045,1288082825849298958),(1046,2028466290842674116885172300431366),(1047,563003285842886688),(1048,21476384800),(1049,3579064711049474424854),(1050,7584145496),(1051,391843407506702362),(1055,8276094665860160089353458796740640),(1056,27808651550416138681237526),(1059,6936818041062712983666),(1069,206716575572072),(1072,98967590600728),(1073,12214542390),(1076,63225878470678),(1078,9335137989766931775669),(1086,70729761325728686972256298),(1089,138548935098401),(1090,1058448728716075162),(1094,517973337956999210),(1102,70730646877534465519370282),(1104,32342566095827116572925966),(1105,130307229155533),(1107,819735405792378934),(1109,8486322008206566809616),(1110,10551947485560401297437),(1112,927821796849270862),(1114,14315123807345938333762),(1116,69521277926230652866912298),(1118,1008886590141939808),(1121,96218407903247),(1123,1026919683100868776),(1125,9298244509318174343337),(1126,1008926169338945623),(1127,1040428282691068039),(1129,1135006073687965820),(1130,123157785034785),(1131,1035951624051876045),(1132,1711436585595928635),(1133,65894058065284569856688170),(1134,113812741693455),(1135,1085468127255675049),(1136,2292159902540046377448017102250018),(1137,175930249486368),(1138,14315123789751940145186),(1139,14942272563556993163270),(1140,13429788193594314203180),(1141,175925820301344),(1142,72543814246066556087255072),(1143,8634062628076712550547),(1147,4243233054552609906714),(1155,343),(1158,1085463728806281351),(1166,1441281085924556832),(1169,76473192009125538680750227),(1170,15369764897),(1173,14563647603),(1174,436899197539844125),(1175,72542264228618128427761696),(1176,12214075418),(1185,104576326557677773400432651),(1194,19109680920556404770813436538367787040),(1202,8389091360),(1209,8412728726288862544029),(1217,12214984736),(1218,8043618185727237685262),(1220,62129319977047),(1223,16980353057),(1231,1441290983744380960),(1232,14905419600110645796898),(1233,1504253408134668358),(1234,196819561537603),(1235,196819561537571),(1237,113813011112078),(1239,896344759624742151614636867626),(1240,2629919),(1241,1825612478804273427330400673480719),(1242,1035951067181686880),(1243,7600900817820719300686),(1244,4026925088),(1245,131956428636249),(1246,29319845736440270149648410),(1247,29058531360),(1248,19260637216),(1249,16617195862012337906097615701350211602),(1250,3449209),(1251,139100906020897),(1253,102816485294234),(1254,563003285842821152),(1255,842269349062525062),(1256,1008908577555570715),(1258,4169428084751660744729),(1259,1062978719843836079),(1260,1585320401054597152),(1261,1630361895557537869),(1263,3691397142),(1264,1441254696841199648),(1266,50031738748942),(1268,131948911976471),(1270,53332220182560),(1271,8855473083357954695207),(1273,3481959),(1274,517972787932479526),(1275,86447494243346117275418638),(1276,63779258556504),(1277,70730204160208885702017159),(1279,1835097),(1280,1058466873409683663),(1281,420),(1282,1139531114798727325),(1284,1026937277300465809),(1285,3547423),(1286,1058448728514674830),(1287,2914833287466688184342),(1289,126457729998987),(1290,175929444130848),(1291,9335137990317962666160),(1292,393248),(1293,1049465718582927530),(1294,3948013091778682159121),(1295,50583642456090),(1298,79170810273807),(1299,122408351372412926619615298),(1300,481935743771099215),(1301,11142315338119512449038),(1302,15033565217),(1303,27649245216),(1305,1013423728900579470),(1306,1139531666568052924),(1307,936862535235526801),(1308,9335137998015282348220),(1309,15975668591229441146902),(1310,259998541189180248672323338274),(1311,132506520920271),(1312,2147663886),(1314,8412728727934975844506),(1315,424),(1316,1139543212648317130),(1317,1085491219751624864),(1318,1139513522008596634),(1319,1540347076943732806),(1320,3514721),(1321,2892097),(1322,3481935),(1323,76473450488742895968469198),(1324,3514703),(1328,47832447205401),(1329,3383643),(1330,50029926785038),(1331,3416379),(1333,707150362641645626),(1334,26390426730510),(1336,8412728729038447321295),(1337,8080525187430506422427),(1339,1139536065151606984),(1340,1139531116141191322),(1341,8389550168),(1342,3481903),(1343,1288061931168702486),(1344,1026944424327389391),(1345,950360),(1346,416),(1347,4280162589091381567513),(1349,72846193360509895997751472),(1350,1585320401323089952),(1351,12618523262569463603279),(1352,16980418780),(1353,3449175),(1354,1292580927314640918),(1355,3247018808627060539418),(1356,3383639),(1357,2147696662),(1358,563012083009781840),(1359,2547999),(1360,1058470170803470504),(1361,63779392733266),(1362,852056),(1363,1139536064883155144),(1364,100062068416566),(1365,123157516853302),(1366,986403780672577675),(1367,3416445),(1369,9335061428024181473313),(1370,1139531114798792861),(1371,14351864159359312551942),(1372,3383631),(1373,3416411),(1374,1085497268005109960),(1375,1288059731944095769),(1376,1288161447306821744),(1378,10552519497145680920590),(1379,68727195009084),(1381,8486484121853924925523),(1383,138550948626493),(1384,481918149437308975),(1386,9298244509318174744777),(1387,1612350795918393382),(1389,1085463728873414798),(1390,436899196801646618),(1391,53332421566489),(1392,1008926173768187931),(1393,8892393606853006991505),(1394,1085497268004847784),(1395,1035930179346415643),(1396,32989308600346),(1398,76473450448206100000374941),(1400,1058449279075868826),(1401,1135030266030686301),(1403,3154296849),(1404,12987435648586110173216),(1405,1288108114348269600),(1406,2028471242300489109506482273075206),(1407,1040445877024571527),(1408,596758434119240261596547211430),(1409,8634058125027579117706),(1412,8634062630277010899082),(1414,11677589519),(1416,12765709912188457246749),(1417,8892380109248801398926),(1419,1135037413930401981),(1421,31133049957884130555592721),(1422,102816753819802),(1423,932341891634372743),(1424,4243021385370123370522),(1427,8633918497494601515146),(1428,2028448957264014187361744988487686),(1429,1139535512979595432),(1430,206715971444761),(1431,11142315338119445266446),(1434,2213825487468602064910),(1436,1666400589322010674),(1437,8633913992245169733770),(1438,1396172513025056790),(1439,21476286496),(1440,1085492868750647503),(1441,1085496717980688557),(1442,1288072927291637782),(1444,129207784136843),(1445,1058466322848465038),(1446,129207784038539),(1447,932356186829086859),(1449,1139543212648317098),(1450,10552519497145680920598),(1452,1072090531617029073284517593117),(1453,824254950418817166),(1454,309519165665512367493443182626),(1455,139104597278781),(1456,139102985584672),(1457,1139544862318485724),(1458,9335110971469111836861),(1459,13651108586233153658962),(1460,9335079442422691348680),(1461,1504317188130594886),(1462,14351864157160289263626),(1464,111834973357709642949214290),(1466,990912328639144083),(1467,139104060407989),(1468,8634112156672665083962),(1470,1026919682631098536),(1471,96218677321870),(1472,788221204657979531),(1473,11585073225236054728730),(1474,86446239810705904330080278),(1476,1085481323139809415),(1477,12483043417),(1478,68916815309192502525001883),(1479,1080943082922696719),(1480,6641602578039987363855),(1481,119861331779730),(1482,1135026963334570077),(1483,170430141227058),(1485,8634112174262502154254),(1486,1135020363647705166),(1487,563003285641101341),(1488,1085491220020134095),(1489,1058466323049865370),(1491,12323339328593024638990),(1492,131951059410991),(1493,508960090113040416),(1494,50031738748950),(1495,3449191),(1498,76169927396920719559032864),(1500,981897980947316763),(1502,9335061411529963667552),(1503,8117553796212002873523),(1504,1026944424931451080),(1505,206722816704602),(1507,67133518563449852033142546417290903586),(1508,12765628834200420999227),(1509,819740900195745819),(1511,9298212975317508284491),(1512,623994323983093688972834766890),(1513,13873032533799022264416),(1514,1139534415481405600),(1516,123709823721632),(1518,3579064711049474424846),(1519,8486322025257252274310),(1521,96768432914478),(1522,1058466322915647686),(1523,1139544861244612796),(1524,14942159963120948363279),(1525,819734300642893839),(1527,72544035606946511663259680),(1528,9298140911124588765262),(1529,1080977167783157775),(1530,96768164479022),(1531,1288077324331466777),(1532,3357676757270472687630),(1533,96766553079847),(1535,8597218666330316988586),(1537,262466865186225991416331493382),(1538,563003285842837578),(1539,1053958323832209555),(1540,8634067138824709456076),(1541,896312544523829383),(1542,175930249314333),(1547,12618036865563303231567),(1548,1085464273729814560),(1552,1139540460647653546),(1553,1504246261309030447),(1554,12986944727088460570656),(1555,842273747645841542),(1556,1012721393541574235948188811274),(1559,175930249535520),(1560,1288061931168702478),(1561,120960977551507),(1563,12618469225971206258775),(1564,68916852234211894783967389),(1565,7637758287067730985106),(1566,12214255649),(1567,1085463728604979342),(1568,13577312604388730871887),(1570,1855536378696826912),(1571,981863889644167215),(1573,1558296054712582203),(1575,15235211379),(1577,53332488675408),(1578,8412728727936787808413),(1579,1745010702),(1582,123709354016928),(1584,1058448728514699406),(1585,1058448728111824942),(1586,5756032712778524876815),(1587,76473192009122789901680778),(1589,15089999657227509891106),(1591,12683968544),(1592,12322888959833724805134),(1593,8634112154473641828406),(1594,1589839395724034140),(1595,1035948324778795213),(1596,3514711),(1597,11806479219253095694365),(1598,71032730812578761746538634),(1599,1013430876330262673),(1600,1548385),(1601,1139543212648169648),(1602,114363102478471),(1603,16617114724944771795730637837180223498),(1604,12765709907790410670109),(1605,53332153073696),(1607,231453036568614),(1608,8707921672962785788108),(1609,13355924648406880313355),(1612,8633923006042299809964),(1614,8634112168221497196715),(1616,1085497266527731744),(1617,12507189738243388162054),(1619,15089945614031377539106),(1620,1396179110363324438),(1621,2332724719933924086383570313297926),(1622,123155772022812),(1623,12322906976431257542670),(1624,4612203982418153283609),(1625,157785757507622),(1627,108203104115611853010952271),(1628,19260735520),(1631,1139544860908806301),(1634,67706560945655460399415322),(1635,792729753094414482),(1636,109412029912708484048838735),(1637,1139534415615557660),(1638,119859250954267),(1639,927827290380279867),(1640,1139543211641249949),(1641,16617195862012337906097615151594356742),(1643,15201202598601914843161),(1644,76473450479738995382894798),(1645,517249969260297448407461202620828797698114),(1646,481918149437284378),(1647,932341891634348177),(1648,1067476820973691080),(1649,1040428282355720238),(1650,2068998919981883390543564107759622),(1651,824251650273296430),(1653,1288114711418036256),(1654,12987070831177367224352),(1655,517964540790104090),(1656,1139543211641364653),(1658,119856431841313),(1659,19109822912281631034617071769791774734),(1660,7383693401798483610300883088785451),(1661,1062978719373934731),(1662,463919145969901623),(1666,103366643761299),(1667,981886985562406939),(1669,15827824379233628250182),(1670,128104447197230),(1672,69823878784447326914224270),(1673,12765664862997775466522),(1675,1441220607819079721),(1676,136128400686889749762659555718424179056646),(1677,626467483757186866425871523994),(1678,132503030800430),(1679,117269494126185788209430562),(1680,1058449279075876910),(1681,9335079442422691332250),(1682,1932087675817869326),(1683,1414190210337841178),(1684,238053864243226),(1685,9335137998015349252265),(1689,1035947225267167434),(1691,1085481323207401670),(1692,71032730817082911062605962),(1694,8412701696994047139994),(1695,93469629595694),(1697,1040445877025063113),(1698,9335115471769533120691),(1700,1612345298024587305),(1701,11437508310083813433366),(1702,1288077325875019790),(1703,50033081049117),(1707,9298244509318241714379),(1708,9335137998015148269772),(1709,10551947485560669921312),(1711,2089335797133173826439968242941962),(1712,1338782651207984607975840436797446),(1715,123151745212439),(1716,14315231909132372639788),(1718,1080983767806246939),(1719,8412701699742960402574),(1721,231454983200871),(1723,70729023460506175280332935),(1724,788210208669253766),(1726,68916815340722098231640220),(1727,1288077327485755417),(1728,1058470171944542378),(1729,72846488521905530851418254),(1730,1139534415279661201),(1731,1058448727910498350),(1732,12765664862997775466555),(1733,100953607963565375965708302),(1734,63779392602162),(1736,1396179110363324454),(1737,25233760344),(1738,29922832695026112912244742),(1739,119858981978135),(1740,8855139785649448001595),(1744,8486511180284925698087),(1745,491552),(1749,128108541304966),(1750,126458401448070),(1751,13651113095330943262770),(1753,113259361722383),(1756,1540279456911474743),(1757,1008892086827352125),(1758,927843788289327131),(1759,1080966175620202523),(1760,1008892084880891931),(1761,11806925115755695177760),(1762,1548320),(1763,12987016787981905813536),(1764,491568),(1765,837768498281513018),(1767,846779546095444138),(1771,986399381686542483),(1773,101716571013289),(1774,6862977020473640075402),(1775,1139543212312354989),(1776,842269349196808334),(1778,119853277724761),(1780,8265123232005697019962),(1787,13208337187768711700553),(1791,2028466291749516073564784185065478),(1792,9335151511563211866284),(1794,1058470170803527855),(1796,1053969871657287846),(1797,1080994218401956011),(1798,1558304301049856011),(1799,788223404620783751),(1801,8633913992795529773222),(1803,1657386792527913007),(1804,12064621012759039246370),(1806,13355929156955920621615),(1807,1058466322915647630),(1808,1013423729169260689),(1809,113255536771095),(1810,102260554784826),(1811,131957033410728),(1812,76171219020333935337275560),(1815,188022327492633),(1817,8634058125027780444298),(1818,846779546430816403),(1819,8855364996965891448886),(1820,927841582420713487),(1821,1490967),(1824,1288079525166710798),(1825,3506273),(1826,102258474147863),(1829,13208386729564038815782),(1831,157243987836954),(1833,76171219020333934464827560),(1835,1932092074401251350),(1836,224308023345251),(1837,16175112368),(1838,9298194954321929101383),(1840,72846488521905530851418279),(1841,579425459663898580501503492230),(1842,47832447057946),(1843,4219253764885110406635521900691482),(1844,1135033558256984169),(1845,856725236208822016331158773818),(1849,335),(1850,1085497266461343889),(1852,138546317779030),(1854,13355924648408021327914),(1856,981870491076845706),(1860,851283145185796182),(1861,2535548817784198423396314847182882),(1863,409871001766641678),(1864,1139540463198101692),(1865,13355901074),(1866,124806650757288),(1867,8412557571359201657000),(1868,1026919682631073959),(1871,206715971575911),(1872,500184299868763656465291255862),(1873,1058466323049701515),(1874,68915671624569631903293594),(1875,810742502202146832),(1877,12618090910408098652182),(1878,111230030877649032968880176),(1881,1085495068646301872),(1882,8080516174183870578843),(1883,1085494517749383337),(1884,1139513522210095258),(1887,1053941280395296874),(1889,927840490828922958),(1890,8486430115490425069607),(1892,12214075406),(1894,8265123242997524987979),(1895,792729752825872427),(1896,450583),(1897,8633913996085943459883),(1900,12482723863),(1902,1035926881885814886),(1904,12322888959833657655343),(1905,170430141227046),(1908,12214263858),(1909,359),(1911,21475328025),(1912,1008919572671488015),(1915,282284484801080869710603763744),(1917,15435874337),(1918,1441281085925613600),(1919,792729753027199111),(1923,123315045737123898500644930),(1924,1040445325121503367),(1926,704545),(1928,8670956117324985655441),(1929,1040445877024596103),(1932,1058466873409659027),(1933,9335137998015013806255),(1934,170436516569138),(1936,1058466322915647623),(1937,1085481323140030609),(1939,8389402683),(1940,8264983604474263158880),(1941,206715166138455),(1942,13208332681419566997542),(1947,810742502202245148),(1949,1080962878159519856),(1950,9298244509318241558704),(1951,9298212975316300472413),(1955,123709018407072),(1958,13873032533796472127546),(1960,8855491099955487432747),(1961,1135026965348057115),(1963,12482977850),(1965,8670956114573656211590),(1966,131948912320545),(1967,981883686357368922),(1973,138546787393625),(1976,86445796998759652763746336),(1977,9298240005716868702286),(1979,34759975017706603835293718),(1981,9298212957725321977899),(1982,1058470170803527819),(1990,114852565067384285721010205),(1991,8670987639219748421766),(1994,131951865233441),(1995,123157785288762),(1997,138553498501209),(2000,1414224295265525810),(2002,1008905284121591897),(2004,8633913992243559088167),(2006,131948912238615),(2012,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536570 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c675381711e6d 0x23ea4cac4ed1565 0xe946fb499995be 0xe2623b8388933b) (w 0x149a4d4c6790d4d 0x24ac1008aa5074a 0x5b409388f311fa 0x27b41f78a03138a)) (q (w 0x131c0b788fb0e56 0x5b616384e5187a 0x30f447a892f11f5 0x8f611e88fa858f) (w 0x113e227819518f9 0x1852495ce5709f9 0x13c230ac5870ed2 0x19a44be47698a32))) (q (q (w 0xdc42cd893b1922 0x2a42497c95d0b3e 0x135443a49ad8a5a 0x22524e9ca831393) (w 0x141c563852f0672 0x2ce417d891493bb 0x257423b8cef034e 0x280c18e880113ba)) (q (w 0x694469869b158e 0x69e28381ab0352 0x11943ab80e70f39 0x245441a8981157a) (w 0x3b742cf836d03ba 0x23fc0d581a50352 0x274c35789c9063a 0x6a4120850711a6)))) (q (q (q (w 0x69c2ef81ab034a 0xd4c40a898083bb 0x6a41208edd106a 0x1d8c1a9c1ab034a) (w 0x69c0ee89c90d9a 0x2a1c43a41a7929a 0x6ac34d89d283bb 0x1e764a681a9034a)) (q (w 0x20d240acd731405 0x90476e80191392 0x6a40d282dd0f3a 0x205476e479d8356) (w 0x23fc2ef869d0d36 0x6ac0d481a50f3a 0x19fc1dd840c8f3b 0x291c497837f14aa))) (q (q (w 0x6ac2ef869d1dba 0x69c1b981a9034a 0x167c2ce864b0852 0x1e744c08a3f1276) (w 0x6ac5c88c709393 0x192c21481a9034a 0x295449d859f0b3a 0x17f401f49d3948e)) (q (w 0x1034031806d06ee 0x19d41dd8601081e 0xdcc1b8859b0cfe 0x90449d84290b3e) (w 0x1b40ee895c80db 0x274c4bc82410d36 0x6a40d28a4714aa 0x214c72d81a70356))))) (q (q (q (q (w 0x167c2ce864b08ca 0x23fc3ce8981147e 0x33ba036c94d1392 0x6940d5871101fe) (w 0x141c1b68ccb0352 0x1b44d6895d1522 0x1ee4214892e834f 0x131c0aa81710afe)) (q (w 0x2a442a1835306aa 0x167c2d086c3063a 0x6ac0d487111dba 0x26b43668763034a) (w 0x1b60d3824100da 0xeec0fa810f0631 0x166c0d58aa10c02 0x1684361831d034a))) (q (q (w 0x245454885070b3e 0x23c377417192ba 0x20ac00d80b10792 0x1f6c41184b51896) (w 0x22fc20289251372 0xc74036896b124e 0x2a1455d86cd1416 0x24544ae817112fa)) (q (w 0x6ac1a585390a0e 0x167c2d086c30352 0x312a047c2431522 0x2aec047893b0786) (w 0x25740b8897d150a 0xd2c29c8507122a 0x168436181a90356 0x3372047ca910b3e)))) (q (q (q (w 0x25f4047803f021e 0xd2c29c895d02e2 0xc740d481ab122a 0x2a442cf85a10d86) (w 0xd545298a8c811f 0x22540ba8dc482e3 0x167c2d086c3068a 0x23e047806d12d6)) (q (w 0x1c420bac6091119 0x6a40d28edd1312 0x10a428e89810356 0x21d20d3c06d12d6) (w 0x1b44b589ed09c2 0x23c53d88d283bb 0x6940d481ab1f4a 0x9040d3408f80da))) (q (q (w 0x2492047c1dd011e 0x1b2a036c08f00da 0x275c01f408f8a0e 0x69e297856e834b) (w 0x5ca0d4c04d0079 0x23843ed41ab899e 0x18c067813a83bb 0xc6648384c08277)) (q (w 0x27fa1a5c4ab1235 0x2a4c2608a2508aa 0x13401f8a411406 0xb401c81471696) (w 0x11b406780ed0052 0x123c2ef4039817e 0x2e4a01cc039017e 0x1d5c38b84550c1e)))))) (q (q (q (q (q (w 0x1b405f88250e46 0xe605f8e930072 0x3b60aa813302d5 0x1cba01cc03901dd) (w 0x19e47cd40ef83fe 0xdd20b5c6a50d52 0x1b453b435380da 0xdc60368aa686db)) (q (w 0x3a1b9c06d1501 0x1b4004400f80da 0xdd60368d588013 0x151a1e4c06d0a25) (w 0x1b46b7440d80da 0x144e03688c6891f 0x348a28ec06d16d1 0x1b468d454780da))) (q (q (w 0x116e036845a8adf 0x29c21d5c06d0755 0x1b45a0459b80da 0x167e0368e968b3b) (w 0x39822d0c06d1d49 0x1b45c645fd80da 0x1a6e0368b7c8cff 0x1122388c06d1a79)) (q (w 0x1b43b5444980da 0x1dae0368bc08e5f 0x320fbc06d03ed 0x1b46be400d80da) (w 0x51603681448f3b 0x14a3dcc06d1871 0x1b41d4405380da 0x20ae0368a448753)))) (q (q (q (w 0xe5a429c06d1411 0x1b40e0439780da 0x1d4e03687528383 0x3a620c2c06d0309) (w 0x1b4139487580da 0x1996036866484e7 0x2bb2256c06d0959 0x1b462a489580da)) (q (w 0x18b6036862c917f 0x1e42463c06d1a21 0x1b430e479180da 0xd2603683488c3b) (w 0x100a470c06d1b05 0x1b4136440380da 0xf2e03683ca84db 0x2a2a1dac06d0769))) (q (q (w 0x1b422c48ff80da 0xf4e03683d288b3 0x1c5a268c06d09a1 0x1b44b9471780da) (w 0x1b3c193832a80db 0xa8c081810115a2 0x4060d881b711ee 0x394a06dc0db05c9)) (q (w 0x328c24141038f02 0x1bcc4958493016a 0x2a6c020807506fe 0x346407a43279482) (w 0xd52195c3ef01e6 0x1744208448398d6 0x248407387748823 0x24aa249c4fd18f2))))) (q (q (q (q (w 0xc741e945d181ce 0xd643bac35504ce 0x10340a581d68f03 0xf4c41485c7063a) (w 0x140248ac61b0c9a 0x1982492c52d0c72 0x177c479479f8f3e 0x13442bb49278926)) (q (w 0x124c34e88f289a3 0x53407b8ba28927 0x54201cc0cf0072 0x1d8c50583591186) (w 0x23ce3b58ba09187 0x2ebc25f86a11349 0x13f45518a0318f2 0xd6c24989291242))) (q (q (w 0xd6e493835f06c2 0x15641ee811f031d 0x33409c435f839a 0x4e635c8576819b) (w 0xd86038810d029d 0x2a6a249c33d1c69 0x5322bbc87101ae 0x9f40f546a19972)) (q (w 0x24864e0814e83d7 0xc4a493c0c71235 0x19f4383478f8f1e 0x1602494c6a90d4e) (w 0x10ac2b6492f8a5e 0x103c55c8c449277 0x22c46bc8b0c929b 0x272c00648b180c6)))) (q (q (q (w 0x257610a8c611bc2 0xfa27dc4fb0d8d 0x1d2477148c39186 0x25ce3798efa92d7) (w 0xc744ba87291b75 0x241425782e492f3 0x280c25586e113de 0x143463a8cec895f)) (q (w 0x26067b589ec92fb 0x143c1ad834f03b9 0x77613b827b0676 0xd6c28585090f41) (w 0xddc3fb8018869f 0x1c7c1dd8c328f43 0x9ac2b349a58b0a 0x29022b3c22b04e2))) (q (q (w 0x1b5a4d6c90513d2 0xb941708b6d0586 0x9ac4d6824900de 0x368c50c86e104d2) (w 0x2414464897f1406 0x9244b549ad86b6 0x39c52086cd1432 0x42400f8ce49383)) (q (w 0x2a6c49584cd0082 0xd6c23b84211482 0x1d062e68740899b 0x2ca24e4ccd90075) (w 0x13bc27a80411346 0x134c265882d1d1e 0x2302416c35b08ee 0x274e0c3818d1e5a))))))) (q (q (q (q (q (q (w 0x122a4ebc4cf13b1 0x1b94217836116da 0xd6c27e89ed0e56 0x122c1cf83f093bb) (w 0x26421cfc35b0ac6 0x272430e43f186f2 0x18761ad8c868ac7 0x25724e4c2870ca1)) (q (w 0x35343e2806301ee 0xb8c54f814c93c7 0x14b4546897093cf 0x39cc61149e98a0e) (w 0x226c606899a93d7 0x27c60a787090eb2 0x246c36687630ec1 0x91c61849fd9136))) (q (q (w 0x13f429f8ae90dca 0x3e542d8889b1236 0x45c08f89fc8a7f 0x28260638b26940f) (w 0x3e540b1852f12e1 0x284643d80e70fae 0x254c2448a070a02 0x2a6a510c9bb12e2)) (q (w 0x39c2978f951b7e 0x122450385011442 0x28862ef890512a6 0x1c2fd87a50569) (w 0x281c24485051442 0x9042c647a58016 0x1c2fd87a5056a 0x2c50384891442)))) (q (q (q (w 0x1bc420489ec8f4b 0x226c7ca822e8de3 0x28862768970845f 0x15a64b889bb0ad1) (w 0x141c2b4852f1581 0x13f43da86e50a02 0x25040628a07082a 0x18fc01e8a208ad3)) (q (w 0x2a143ff82970e8a 0x3143d280071746 0x16ac2d84a21940e 0x25c44dd8a109447) (w 0x246c11789530a5e 0x1a7448280e70a02 0x36fc350422f92a6 0x266c2d58a23132a))) (q (q (w 0x1a7448280e7045e 0x281c2b482971442 0x25c2117c953018a 0x15a67ca8169034e) (w 0x2e5a4caceef10f5 0x254c508ca030dc2 0x8bc15b8905052e 0x28863ac891c845f)) (q (w 0x18c4b88f5d1a99 0xddc20e848f06e6 0x14142368487098a 0x39c63c86e5140e) (w 0x131c1a489ba9447 0x11b424384f71b72 0x2bec212434992a6 0x28960d3859b1f2a))))) (q (q (q (q (w 0x3d742b688dd1a99 0x29443728a2512e2 0x1dac4dd48dd8a0e 0x23741bb838d0986) (w 0x39c511834916ea 0x237663c890512a6 0x14e44f481291135 0x264c47b8ad10bd6)) (q (w 0x4a625882a31746 0xe345f284510111 0x3e82228c00b000e 0x2014301832f0dce) (w 0x198444d84011336 0x160c388835306e2 0x246c0058d3908a2 0x123c243846d0f4a))) (q (q (w 0x266a200ca0709ee 0x12429c85f30d5e 0x6dc0808d951136 0x2cbc33082290362) (w 0x29f43f087ff1456 0x291c5428d8d03fa 0x264c7a888f715a2 0x13dc24780630802)) (q (w 0x25fc46480a708da 0x1e9448d82a3140e 0x1a8a0d8c35b007e 0x1a642e3852f1376) (w 0x181c36185c51136 0x17cc18e81af0202 0xa8c0948ad1165e 0x241446e891b1ea2)))) (q (q (q (w 0xfc528897f1192 0x162c4a989930776 0x1f8453e8415101a 0x18c3d28ba3148e) (w 0xd6c50385050836 0x4a615b8a088203 0x4a2080c69d0201 0x1cc4b841298016)) (q (w 0x1c4fe852f0837 0x2e8c28081290d3a 0x36644cd4451940e 0x25c21e4c5470792) (w 0x1094214837318a6 0x4041e4836b071a 0x246c50385010a0e 0x266a080c95309fa))) (q (q (w 0x17cc30386af0d96 0x363428186770776 0x1f84080846d0362 0x3d445688a47063a) (w 0x246c1518a071326 0x2e8a080c03f0f4a 0x281c0808f190802 0x4063d2891b0546)) (q (w 0x123a0d8c5c51319 0xedc0d843c989ee 0xb9c2128585035e 0x1ffc37083770cc2) (w 0x39c5428a031256 0x162c4c9895308da 0x6c63d28a070f22 0x1a744c685850f3d)))))) (q (q (q (q (q (w 0x264c23681b1120a 0xd4c3d28a070f22 0x26e20d8c48707a2 0x7c13386ef02ca) (w 0x80c17c89f504c2 0x2cec38e81af03ea 0x4a434e8927131a 0x101446480a70016)) (q (w 0x281c3c889930486 0x18c0d883bb0f4a 0x26ec4ec412986b6 0xdcc3da897101da) (w 0xd242128a990852 0x1c744c688c7071a 0xa8c48d831b03ea 0xd4c0d88129120a))) (q (q (w 0x121c00583bb07a2 0x264c1e480c50176 0x1e9450380630f22 0x281c03183c90a06) (w 0xf240d885028253 0x3b46a641b1940e 0x10943d183731416 0x2634463838d0692)) (q (w 0xeec1a981f50e3a 0x246c28187790636 0x2ec243800b0546 0xf240948953018a) (w 0x1e9450387911326 0x214c21240ed8362 0x27d40a7837704be 0x13f40d782ff0dca)))) (q (q (q (w 0x249c4c68b3b134a 0x3b4482869d018e 0x1e441e489930362 0x281c24387a50016) (w 0x3eb452040ed8252 0x20c094895304be 0x1e4460340ed81da 0x281c00580070112)) (q (w 0x27c5f2412981da 0x27e2368c070f22 0x3c642c78b650a6d 0x1c5048fb907ae) (w 0x6c60628a070016 0x281c42982d7013d 0x24140768953090e 0xfa04fc1290362))) (q (q (w 0x28aa094c0ed171e 0x6c601f89930bba 0x2ea40d880890f21 0xfc503800b000e) (w 0x4a404f891b01da 0x1a74307841a8253 0x4a4429800713fa 0x19820d8c09f090e)) (q (w 0x241415181010ebe 0x264c54287ff0362 0x27c48d80ed08da 0x36fc4f841018f4a) (w 0x15bc1c687111f2a 0x34e45f280630cd6 0x214c08083d70f22 0x121c076809f0252))))) (q (q (q (q (w 0x27e3d28a070016 0x21ec06b81610525 0x16ac4cd891b0f4a 0x3b64fe8a07013e) (w 0x27c07684511209 0x3b404f856881db 0x281c18a831d1b46 0xc5204fc22f01da)) (q (w 0x2652076ca07045e 0x10543ac80ed063a 0x4062c2899281db 0x25044c684d50de5) (w 0x21ec4a980d9013e 0xa8c53041298d3a 0x246c094887b120a 0x3b64a987a501da))) (q (q (w 0x45434a81611b89 0x16a4120898c8253 0x131c06d86a90772 0x31e442c871712a6) (w 0x13f40af880d0e92 0x246c1fa84150d9a 0x21ec07689630252 0xd544d88d4c81b7)) (q (w 0x36c2ef89048253 0x13f463c85d881b7 0x36c076896308ee 0x45433140db92a6) (w 0xfa0afc00b000e 0xa8c4f341b18aa6 0x2a6a117c91b0faa 0x3e540768d6d1f5a)))) (q (q (q (w 0x39f206dc95301b6 0xd3a12fc3c319f2 0x1a9c2b58ced058a 0x1c241ce89c50f6a) (w 0x2a5c41988370e1a 0x7e2130c0e70f8a 0xd6c40541f986b6 0xb9e1ad86d48527)) (q (w 0x1b6a001c35b0005 0xd6c36e42f986b6 0xd3e1ad8c288693 0x149a1dcc35b0c2d) (w 0xd6c1b343c986b6 0xfd61ad876e86cf 0x1dc2200c35b1169 0xd6c367441b86b6))) (q (q (w 0x12c61ad86d288a3 0x239a27bc35b0a49 0xd6c1b1452586b6 0x8161ad820486c7) (w 0x28f2293c35b1abd 0xd6c3f4453786b6 0x15be1ad8a268ad3 0x2fa22c1c35b1e0d)) (q (w 0xd6c5b645a986b6 0x17761ad8ab68bb3 0x1c12290c35b0a41 0xd6c66d45eb86b6) (w 0xb661ad82d88c07 0x1362307c35b1365 0xd6c5ae44d986b6 0x7ee1ad81fa8c2f)))))))) (q (q (q (q (q (q (q (w 0xe1224fc35b093d 0xd6c065438586b6 0x110e1ad84428197 0x10b2323c35b0c8d) (w 0xd6c082442d86b6 0x198e1ad86ee820b 0x20fa34ac35b16b1 0xd6c67b46af86b6)) (q (w 0xa461ad82908d9f 0x78a11ac35b0469 0xd6c6b041e386b6 0x19e1ad80668da7) (w 0x10ea0efc35b03bd 0xd6c745443b86b6 0x122e1ad848a8dab 0x25522bcc35b0af1))) (q (q (w 0xd6c19346db86b6 0xcae1ad832a864f 0x1eca1adc3370a6d 0x3a240a346dd810a) (w 0x4160ae81048ddf 0x53c0aec2fd06ad 0x1b3437287630e66 0x284c3e942fd89fa)) (q (w 0x1a742ef83d90016 0x1c4607e8ae88e0b 0x123a38ec3d9091d 0x1b445a785c31702) (w 0x2161ec8005010a 0x170e0738a950f89 0x1d5a0d8c1b11085 0x6c23afc71d00fa)))) (q (q (q (w 0x1c1400c8a4101ce 0x1d7c03e8063010a 0x14368407d8e3a 0x6c603e805107b2) (w 0x206238ec0f71261 0x55a3afc07d0236 0x108c08d875f08aa 0x1d7e1ec807d00a2)) (q (w 0x2ba23b7c2410361 0x170c76988f116be 0x14741b8846d0c8a 0x3dc042803f0016) (w 0x1d7c21383771356 0x1c1402883d90032 0x2e03e81210ede 0x23c4484832f15d1))) (q (q (w 0x399401f8ed3110e 0x46c07b80850016 0x1f400c875f0242 0x16f40e0400b8e0a) (w 0x1440d884270016 0x3e3a005c3d900fa 0x2c0ca800b1e32 0x2eac4cd40519866)) (q (w 0x216228840080fb 0x46e1718201054a 0x39f42f782270409 0x2cec01f41b18786) (w 0x8067758e4a8383 0x2bf2113c4351301 0x1a9a152c39d07de 0x1bc4520432f9a96))))) (q (q (q (q (w 0x16f669b85f687b3 0x219a322cd7f10cd 0x191448546a782c2 0x1bc603f8c3e8c8b) (w 0x21c002858f18f9 0x290406c88388b1f 0x1d5c0158a1904fa 0x1fc03186cd1416)) (q (w 0x1ff2382c58f028e 0x243c48589171db2 0x282c63c8035185e 0x105436684fd0eb2) (w 0x1c142b18757028e 0x1a74043807f0cd6 0x123201ac5df0b1e 0x2e9c3e9446988d2))) (q (q (w 0x36407b887710d6 0x1b345058a41029e 0x1c3ab84fd14b2 0xdfc573814e81b3) (w 0x30c4445448d8826 0x51a246c48d1216 0x177c34e803501b2 0x366031807f010e)) (q (w 0x237c332878f0011 0x75202fc1cd00be 0x376c0048125189e 0xb402f809d0bbe) (w 0x36410a825d00fe 0x2efc39a458f839a 0x19ac0ea84690a5a 0x2742c7869d05de)))) (q (q (q (w 0x8542ef825d00be 0x1fc043803501b2 0xb60e68007005a 0x21ba01ac1cd0ba6) (w 0x2ba407b810f1056 0x584433887f064a 0x7d401a872302aa 0x7340168a0d04ca)) (q (w 0x341a38a34806b 0x1c8c20f8b5b17b2 0x28640aa8757131e 0x99c01a80051bba) (w 0x7340168a0d04c6 0xd66df853e805b 0x126a02fc3c71925 0x202444685f10b4e))) (q (q (w 0xc9418f86df0ace 0x186206cca470fc2 0x169c24c8e1d0d6a 0x100434286a51506) (w 0x2cc22885270fca 0x105440f8ad119ba 0x8ba12eca470fc2 0x1ada117c87b01ae)) (q (w 0x127a131c32d1a4e 0x27641d380150a16 0x294407a80f30ad6 0x279c02087470e02) (w 0x35c0b180e105c6 0x54086832a81c3 0x534410856b13b2 0x1c043728a5101ea)))))) (q (q (q (q (q (w 0x26f200ac0d702c6 0xab4086850b0cb2 0x1be439b845106ce 0x2ac25080c90dee) (w 0x3d407983ad002e 0xb6200bc2c502c6 0x7428583a50236 0x20842b589d9021a)) (q (w 0x1c0c38487c1029a 0xb9416280170dfe 0x205c3a38b2d0d52 0x58c06b80e1002a) (w 0x114436b401589c2 0x3c841eb8050802f 0x2ae2838cee80a3 0x2232064c6090225))) (q (q (w 0x349427e40e183be 0x85c67d40f386fe 0x21ac06b89e681eb 0x122a06bc8f50546) (w 0x29441b085510bb2 0x143446889870dca 0x11cc26e80848237 0x15ac2b683e9008a)) (q (w 0x29440a78c4b06a2 0x58e28786e50f56 0x247a0efc7070d49 0x85e283850d0076) (w 0xb161a3840d10d9 0x1f6a195c0450cc5 0x2964215840f07d6 0xb0c1aa432d89fa)))) (q (q (q (w 0xe843ed43478552 0xe86228848a86a3 0x10021d3c4b10df9 0xd842ec89dd09ae) (w 0x9fa1d6c4fd0dca 0xb8418f832103b6 0x60a206c3551432 0x227a234cac70a32)) (q (w 0x5a44ba41838306 0x460b280108937 0x60a12dc25b007d 0xc4401f449f82b6) (w 0x1286041803e8623 0xfa10cc219007d 0x4dc35244b18512 0xb9c3bd83ce826f))) (q (q (w 0x138661283ac85cf 0x142e20a87b5175a 0x1c7a1aec10d06b9 0xfa29fc0470092) (w 0x378401f420b8416 0x163e14c872a8ad7 0xfa2e9c9e3007d 0x26c44f1465993c2)) (q (w 0xfa342c03f1dfa 0x25cc3dd46b792ba 0x23e45e58a9a8def 0x39644ce46f98152) (w 0x130237ecdff0692 0x27143708a93065e 0x390c36d8d0a865f 0x24e445782a48db7))))) (q (q (q (q (w 0x7c1ec872b13da 0x130454d8a410082 0x24dc26184fd18f2 0x10627e86f318f2) (w 0x10449e83d912d9 0xe243b2848a854b 0x27b463c80f1073a 0x3ca1c4c4fd0e56)) (q (w 0x11c4038814f0092 0x29544d1842f182e 0x27b40728a0b1526 0x1b345018a470e56) (w 0xfa1ecc37f0de6 0x27444ac442f9c0a 0x124e08a849288e3 0x2eaa37fc0ed0f65))) (q (q (w 0x25fc1ec4701899e 0x274c38084cf131a 0x1b6a380ca03175e 0x1c0e2678ced11a2) (w 0xf62382c0e71eed 0x242c48988a91f2e 0x3941a44707828e 0x133456e864701be)) (q (w 0x1eac70643898712 0x68239ac4fd0712 0x2eac4c641a18506 0x43c39a4283927a) (w 0x257c565898b122e 0x1b6c4b147359182 0x1dbe4c4875f9192 0x247a21ec43d13d9)))) (q (q (q (w 0x1dc64b389091ab6 0x1de6481837911f1 0x2a447c8b11110d 0x4f405585808ef7) (w 0x554078892b098e 0x2ae23b84fd18f2 0x16060c4818704a1 0x18823c7c0a9110d)) (q (w 0x250c4f246218cf2 0x23ec4788d070712 0x1ffc3a684fd0f56 0x11c21c4c477150a) (w 0xe2407387c5099a 0x1b943ff80a10e9a 0x6423b84fd150a 0x1e7e55582c68713))) (q (q (w 0x240207cc7c501f1 0x10cc33447a3906a 0x1e966598d4c8cd3 0x23c4443810511f1) (w 0x13ca082c8fd114a 0x10323eac7db080e 0x143c15188811126 0x1d243b187d51bd2)) (q (w 0xc8c590450f8d9a 0x414287890f111e 0x53c3d3869d1b86 0x1b3455d86e50ec6) (w 0x18c42318a8509fa 0x23ea287cccd1032 0x2b3c6d14105820a 0x143e28782408fd3))))))) (q (q (q (q (q (q (w 0x290426b80750109 0x154413383ad1832 0x309448988a91432 0x11c408781091a0e) (w 0x13f4372836114a2 0x33445bb8e94810b 0x141c6778146900b 0x186c2b18d2b100a)) (q (w 0x23c42a883ac900b 0x13f45288c251226 0x164c12f897a9013 0xa8c206480b8fca) (w 0x3e607c8146902f 0x2aec2028085100a 0x1a7427e86e5150a 0xcdc0ef40858a1e))) (q (q (w 0x19e44718a190aa2 0x43c7a988a906aa 0x1d8c27e8a5108e2 0x77e20a880d0d9a) (w 0x1f54286811b1211 0x13f4372814f1536 0x244461789748237 0x2140ef811b1043)) (q (w 0x2a1455d86310b46 0x21634e86cd0ec6 0x243c47c8d9710d1 0x1852042c69d010a) (w 0x126c46c85b51a4e 0x13d42ba83bd100a 0x235423b810f1792 0x168c0428f0d0e86)))) (q (q (q (w 0x299c28784050c62 0x2165428aaf1576 0xb040fc80231d1d 0x24646e588db0786) (w 0x320c75b86070c4e 0x46e48984050c9e 0x368c63584d70835 0x10a408d89f7105e)) (q (w 0x26fc1a8826704d6 0x4244898c250aa2 0x118c5c28e4108e2 0x294452c86e5080a) (w 0xfc03b858109fa 0x46e3668733010a 0x16d4551814b0935 0x15d41a487c90b0e))) (q (q (w 0x2f242dd80e50a0e 0x11dc119805d096a 0x168c08d8f0d11aa 0x31e43728a851576) (w 0xfc03b858109fa 0x1763668733010a 0x175433d831f03ad 0x11443ec841b11ca)) (q (w 0x46e13580210692 0xbe41e780230131 0x94417f8bc70ee6 0x9ac134811b165e) (w 0x2e140ae810b020e 0x243c2a8832d08c6 0x1744ad89590e86 0x21401f80770b02))))) (q (q (q (q (w 0x296452887630e66 0x13f436687ff0dca 0x101431885a3150a 0x2024488405d8482) (w 0xf0c0bb8450810b 0xd8447e89030802 0x202a083c4fd0dca 0x1544083850b0bb2)) (q (w 0x294461287d50a12 0x1d454d836103d2 0x41e27e86e5029e 0x3b444338eab028d) (w 0x31e434e88f10237 0x1e0407c414b89fa 0x1b9434e810f080a 0x2a1427e87591576))) (q (q (w 0x2a207cc14b082a 0x1a745d687e91da2 0x3e602e814b01f2 0x31e428384c70aa9) (w 0x13f42be857f1576 0x3c343ab8465150a 0x17602e80f902aa 0x90207cc761110d)) (q (w 0x5f414a405d80ba 0x584437414b88ca 0x23e46cb84a483af 0x17448781d70d3a) (w 0x5600a886680bb 0x77e36687630f01 0xc840ed82030709 0x28640e98d9101c6)))) (q (q (q (w 0x23d45d689e51642 0x22bc4858bb9127e 0x80e36687491272 0x1fd217fc5a30711) (w 0x131c0b787a10efe 0x80c17f845309a2 0x5be02e869d03be 0x242c1a8cc2f1289)) (q (w 0x12d653d891e879f 0x1dec6dc8d5b1c49 0x51c1c484770ee2 0x13f455d86e518f2) (w 0x168c0b7869d150a 0x30dc20e416f80ba 0x1c341dd84291526 0x43c7208bf917ba))) (q (q (w 0xa8c662438988ee 0x109220ecaab099e 0xc8419445099cce 0x1d8c17c8355103a) (w 0x275c42187c100ca 0x18c284842908ae 0x229406f80e50712 0x1c147bb88fb11fa)) (q (w 0xca623b810f083a 0x24220b7c16f0481 0x261c7cd897504c2 0xe2666b887e84c3) (w 0x24a220eccd710dd 0x233479589d7074a 0x10721d2c8b712b2 0xd6419083a508a6)))))) (q (q (q (q (q (w 0x29443ac880d06aa 0x51c5cb87470e7e 0x17449a86310b46 0x243c34e88f90546) (w 0x20920b7c24102de 0x1743dd81550f16 0xc9431043a582de 0x3c3446a849b08e2)) (q (w 0x141c178441d82d2 0xe9420e857d10ce 0x75c786815502c2 0x1743dd875708ae) (w 0x9040b7869d187a 0x25646f28baa80bb 0x7720b7c93512c6 0x368c4ef89cd0536))) (q (q (w 0x135c2198a19010a 0x242c47889111236 0xbc648988a911da 0xe9628584dd13b9) (w 0x8be02e822f1209 0x10cc20ecc8b028d 0xbc408780d7045e 0xe1206bc05d0d3a)) (q (w 0x279450c807104f6 0x2c844f3832101c6 0x22ec4b489710546 0x43c06b893711f6) (w 0x5bc34e805d05e2 0x31e408d40d780ba 0x3e208dc8f109fa 0x2eb43b18ed10152)))) (q (q (q (w 0x35c34e811b0d9a 0x23e46cb8ca881af 0x243c36687490d3a 0x9f451740d781ae) (w 0x5be0be8c7e8237 0x1a74117427d8a86 0xbc60b98910845f 0x1a7406b840505fd)) (q (w 0xe167cb82f085ff 0x2564284c1ab028d 0xbfe02e82ff12c6 0x2104666850702dd) (w 0x51c23b80e70b86 0x388421283bb06ee 0x7ac42284550106 0x8bc47884ab007e))) (q (q (w 0x5be06b869d05fe 0xc8c0a38d5b0f1d 0x5bc3668da31416 0x258a0b7c2ff0d3a) (w 0x93c437422f83d6 0x20c519814706ee 0x12ac01f822f109a 0x5bc487896311f2)) (q (w 0x17406b869d05fe 0x584434886680bb 0x1a7461e8f0d01ce 0x2eb202ec05d01af) (w 0x174120416f874a 0x8be1c2891a80bb 0x93e47d8aab02e5 0x3b3a17fc0870db9))))) (q (q (q (q (w 0x147c2b6438584ce 0x136435743a58856 0xf2c25385468857 0x14d41e9882906a6) (w 0x70c02382508797 0xe5c1b8805087a7 0x1156073832e86e3 0x19c226cc4ab1359)) (q (w 0xc8c6d1450b8c36 0x2d822a3c8870a1f 0x39c252456d9c4a 0x16ee22688f28b0f) (w 0x166e3b5859b1a85 0x5543ab84650af9 0x23444c388168b87 0x165c62045d59212))) (q (q (w 0x8ac2b446158b2a 0x135c357422b8a36 0x15a61d285510836 0x30c453f80710bb1) (w 0x112a310c3c90802 0x2a0c55282290cfa 0x3e5c4f68a1906aa 0x112e2d188a91222)) (q (w 0x10543da82991519 0x189e0a38299899e 0x115431389a91211 0x10544068a03099e) (w 0x112c0a383f7028e 0x18c436687630d3a 0x1154127890487ef 0x23ea127ca03099e)))) (q (q (q (w 0x1a74117824f032e 0xfdc0a38a030dc2 0x5420cbc241104a 0x3dc3eb422f81c6) (w 0x92c464424f9536 0x17744724187830e 0x5760a7815d0b02 0x1164256865517a9)) (q (w 0x14b42b6424b8a5a 0x1760a3819700ba 0x1742c380a90a8d 0x1760cb869d028e) (w 0x1fa21fbc083118d 0x1a7402e81970152 0x51c71284b4832f 0x65c07384a500ba))) (q (q (w 0x17606b8241028e 0x35e0aa8c7f0ead 0x244202ec05d0481 0x65e487890b1cd6) (w 0x3372223c44712b1 0x2262225c463199e 0x25844b788c502c6 0x25647668d1282c7)) (q (w 0xf40028d76895b 0x112c01f84ad0a8f 0x51c05080df02c6 0x18c6668a031002) (w 0x1b945628b550036 0x17427e87ab032e 0x11443f24105820a 0xf412f81770026))))))))) (q (q (q (q (q (q (q (q (w 0x2de461283c306c2 0x242c488891911e2 0x10543da890f1152 0x22720b1c4fd0dca) (w 0x208c466425f9172 0xa9627e86e5054a 0x1bc1ce874d0741 0x31e44f280f108ee)) (q (w 0x1cac501880109fa 0xf6449a40f193da 0xfc07888b712be 0xb4416a82ee81e3) (w 0x3c40e688df0012 0x334401e8005043e 0x2845c5872b0a0e 0x3940678a031002))) (q (q (w 0x158c0a382a501be 0x25ba078c05d0cd6 0x3c423882a5895a 0x158c27e87ab028e) (w 0x41a078c05d0cd6 0x23e447d88f51a0e 0x1f74082816301e2 0x158c27e8a850f56)) (q (w 0x18c4355805d0cd6 0x1ac21a894c81e3 0x73c37888451f2e 0x242c48888f1007a) (w 0x26e46328cce820b 0x18c47082670512 0x13f43728a59091a 0x186c2ff83bb00ba)))) (q (q (q (w 0x174335821b028e 0x45c27c819082c7 0x2af42d5828708ce 0xec1b584a70d36) (w 0x58c29c850b16c6 0x3d42a48b530a6a 0x174335821b0c36 0x45e191871081eb)) (q (w 0xc742d580f715d1 0x142c5b186c7094e 0x3d408b88870a72 0x17fc0fa83bb020a) (w 0x19ac30d821b16a6 0x245a07ac0f100ba 0x58e48881058e0e 0x154406c81bb04b9))) (q (q (w 0x9a413581ff165e 0x160417e88991126 0x2b9c07e810b065a 0x1ed402e846300ee) (w 0x1b343998415101a 0x24fc6de844a81b3 0x118c06c8dc08217 0x133c1ec40d98216)) (q (w 0x42e57380fd1126 0x42c0a780630a8d 0x2ebc27e86e513a6 0x1b947b881471406) (w 0x42e0a3805d09fa 0x1bb461887ed0b65 0x25b449b889106fe 0xfc0a3810b0d82))))) (q (q (q (q (w 0x13f4372863101b2 0x3d40b18a03175e 0x1401e40d980ba 0x3dc28183e10217) (w 0x2dc4446425d88c6 0x24fc49e81ff0b0a 0x11b4501880104ba 0xc743d4425d9812)) (q (w 0xb1436281850513 0x334433a836b094e 0x57216ac5391812 0x3bc40fe8b2f0376) (w 0x9744b7896912da 0x302423682d5007e 0x10543ac80d90a72 0x1b3439984fd0dca))) (q (q (w 0x3c429a80f502c6 0x1d6407c40d980ba 0x320436240f9882a 0x3024236865b0cee) (w 0x23ec63980f90a72 0x280c400816301b2 0x174078853501ea 0x223c449816e81b3)) (q (w 0x74c2878ccf0312 0x33340cb8dc31706 0x13f43d584150eb2 0x1c62078c6cd0dce) (w 0xa846a489df0446 0x2de40428a1906aa 0x22a44858919122e 0x1d6416e890f1226)))) (q (q (q (w 0x1f745018baf082a 0x3c4093805d150a 0x1eac0878106810b 0xcb431040f189fa) (w 0x154433d806b02ce 0x256c4af8813081a 0x1d6416e80f1116e 0x13f437284150f6a)) (q (w 0xa8c50188010dc2 0x3e6101893481eb 0x257c4b0807701dd 0x3be16e80f101ea) (w 0x25a439687a70819 0x3e407784711176 0x1d6416e80850546 0x1b8427e86e5082a))) (q (q (w 0x17454287dd1406 0xfd4290893a810b 0x3be19881990dbe 0xcec33e82c30cb9) (w 0x352411484d701de 0x28641aa85510b1e 0x242c488891716f2 0x1d6435589131152)) (q (w 0x20045d784150f6a 0x37400b40ef9406 0xc840da81bd00be 0xb842c284a5063e) (w 0x2264440889306aa 0x1b8420a8759112e 0x5e28782a31406 0x3024236899f0cbd)))))) (q (q (q (q (q (w 0x280c40084150eb2 0x14e400b888a81e3 0x3bc151850f01e2 0x2a143ee80850a6a) (w 0x1aac02e80d903be 0x85c07540178c62 0x51c7cb800d08ee 0x152401e8087121a)) (q (w 0xf5c48783bb0436 0x216488866b1492 0x243c6668de909e5 0x364093801481b3) (w 0x23c43c0875914c6 0x244c4548911010a 0x29241eb83bb121e 0x5600b805d0cd6))) (q (q (w 0x1d8c0318b3f11c1 0x362423b87ad17f2 0x141c66686fa810b 0x28e401d82c5063a) (w 0x21c4868b89001a 0x2144ac88cd007a 0x186c10d8549028e 0x19ac52483d70776)) (q (w 0x23e419481468077 0xec3358a4907ae 0x1d2c3ac87808077 0x51a042cccd060e) (w 0x2d4c0fa810f0ea2 0x3663358a490776 0x6d40de85dd1a3d 0xb8418383010582)))) (q (q (q (w 0x95439f874b001a 0x1e0448a8759050e 0x36445b895b12be 0x5401d82a3010a) (w 0x152452481f507ae 0x174335821b16a6 0x3e5c2c74015802e 0x7ea042c9110077)) (q (w 0x6c38f85ef02ee 0x107206ccbad13ca 0xf8c21180eb8852 0x3be0028b890892) (w 0x2047208c4705f9 0x13f437280ef00c6 0x17401e804d007e 0x2060428015002e))) (q (q (w 0x17bc62583f301b1 0x6fc390840081df 0x16b450e881d0b9a 0xddc427849113ea) (w 0x108c21384570b3a 0x1f7407783bb0782 0x1d8c031801b175e 0x2eb45018a850f56)) (q (w 0x25b427e86cd13ca 0x1b044ac896f12d2 0x13a45b340ef8c62 0xddc3ed89ed0b5a) (w 0xeec21184270852 0x2ebc40087dd01b2 0x18c5018a8515ba 0x341c4818c73130a))))) (q (q (q (q (w 0x3bc040890111f2 0x5c31886ab00ba 0xfa00bc085002a 0x1d9c0e980631d9e) (w 0x1b9c151810f13ca 0x39c0a340818d9a 0x5e0428017094a 0x3dc07e81111121)) (q (w 0x51c5fb887081b3 0x1f7406c84fd0dca 0x25bc5018a851002 0x21400b86270d82) (w 0x77200ac05d002a 0xd547a684d70cfa 0x1d6440682f11432 0x244448d890f082a))) (q (q (w 0x1aac02e89131152 0x22bc36d4017802a 0x133c3f9875f1756 0x20040a380a11916) (w 0x20b2042c0151406 0x37c23b8c1706fe 0x27945d68075028e 0x22ec4b4896d126e)) (q (w 0x31e452c808512b2 0x3be02e84fd0f56 0x28426781730ebd 0x3c65018801028e) (w 0x43c2ee895b0dad 0x37c1f58c0281eb 0x51c00d8cef1b12 0x11c445d89e5175a)))) (q (q (q (w 0x3bc20280f112b2 0x179c00a84fd0f56 0x27544334017802e 0x246c48b890b0866) (w 0x3c42077c05d002a 0x46c31d88450852 0x17fc30384150fde 0x1724077826d07ae)) (q (w 0x5c335891b122e 0x51a077c05d002a 0x388c02040f18e02 0x51c07884cf127a) (w 0x154426b83b88083 0x18542198bab1b8e 0x17400a804081e3 0x51c4dd8a4e8083))) (q (q (w 0x12ec5a5851d06ee 0x3e61eb809f05fe 0x3ae01e80eb1e41 0x74c04180f70f21) (w 0x1102083c90110aa 0x387c02880830a72 0x41c2e4863b0852 0x45c07c811b01d6)) (q (w 0x17fc302860703ea 0x31e4020826d07ae 0x3bc20a84fd0fde 0x17400a80170cd6) (w 0x181c216863a81df 0x19ec18e86c9194e 0xd5429c86770cfa 0x24dc6e18bd31432))))))) (q (q (q (q (q (q (w 0x25b42e489691176 0x1d6400a8971002e 0x3bc20a880d0fde 0x14e402840f980ba) (w 0x18ec08b84291122 0x17fc302860703ea 0x17243f780f907ae 0x24444b68971082a)) (q (w 0x5402e866b01de 0x2e2c3b74017802e 0x20040a380a10e6a 0x17400a80171406) (w 0x1002042c085080a 0x1ebc0bb845108e6 0x3b3402f8bc906f6 0x13f43d58937088e))) (q (q (w 0x25a445d896f12b2 0x3be179826480bf 0x182c18f82a70a4d 0x385c343876700de) (w 0x3e4077803e81f3 0x9403181af00be 0x201c4f2829d06ee 0x24444b4896d12e2)) (q (w 0x1b044ac847112de 0x2ebc20a87ef010a 0x1f7436686e71406 0x17400a8017150a) (w 0x7f42b38a1880bf 0xeec1f684ff08da 0x161429c871f0be2 0x26344c980351ea2)))) (q (q (q (w 0x2a143ee86ab1192 0x13401f834b0956 0xe1a01ac05d00e6 0x9413b82c91c32) (w 0xd540d58f4d09ba 0x172c14e8d491432 0x245c5bc88f105e2 0x244c45489191236)) (q (w 0x2ebc20a880d0eb2 0x21c7d440259406 0x24143d9803f1b22 0x280c370809f135a) (w 0x1bc116404d8016 0x1be0d9871f063e 0xd401285090099 0x5400b8041080a))) (q (q (w 0x17d2012c05f00ba 0x102c01f8641070a 0x1fbc49b84ab0812 0x1a1a01ac063082a) (w 0x1fbc70b81ff00de 0x101400581c1082a 0x53c0d78063006a 0x364403829d136a)) (q (w 0x244445d896d12e2 0x139401286c112de 0x2ebc40087dd00be 0x13f45018a850dca) (w 0x5602e8015002e 0x217200bc05d0209 0xf40e786f1044e 0x1dc475815c804b))))) (q (q (q (q (w 0x1b944c38025007e 0xf4009873309fa 0xd620a87590d9a 0x1a0435a822b0d65) (w 0xd433c83a5064a 0x1ed431885e70aa2 0x1d641a88415103e 0x17743d34035882a)) (q (w 0x76c0dc827f0dae 0xb8418f8321037a 0x261c46882a306aa 0x286461789911212) (w 0x18c400b8035079e 0x13f437284150eb2 0x17400a8a030dc2 0x5420a87591042))) (q (q (w 0x135c26e8602802f 0x207c28689cd105e 0x173c36a4035882a 0x13741aa86a507be) (w 0xf5c2ff84b50c0e 0x245c33c8035121e 0x19ac48988a9123e 0x105440687590bce)) (q (w 0x261c3818146806b 0x10620a87b512ce 0x13620a8759185e 0xc7c07185dd0dad) (w 0x32a4182881d04ea 0x234448485d506aa 0x181c0fa88d9130e 0x90c2ff86051432)))) (q (q (q (w 0x13413683d701d6 0x207c3ac866b006a 0x1b9c50186e1082a 0x1d64410805d0d9a) (w 0x5c3188015082a 0x172433c8656802f 0xd648d891f122e 0x3c44a2868d0081)) (q (w 0x266c20a87b50fde 0x25942f3866b1322 0x5400b805d006a 0x24444b28974802f) (w 0x5e00a80170083 0x1f6c306843b0889 0x15bc2b48a1907be 0x1ce439d873d0eda))) (q (q (w 0x14dc4ed87da809b 0x1a9419b86d509ae 0xaa41aa8d49096a 0x1d0432e80b7009a) (w 0x2ebc40087dd11c6 0x18c43b18a51101a 0x2a8c20a8a03150a 0xd4366867909fa)) (q (w 0x246448f891716f2 0x251201ac9131152 0x1862012c1a9004a 0x177417e87e504d2) (w 0x3212026c46300ee 0xeec026894508ae 0x387438f885d07da 0x9401f8f7b0aa6)))))) (q (q (q (q (q (w 0x2344318803d0026 0x1f744c889970b0a 0x1e5c23f4025950a 0x37424b86df0102) (w 0x197418f8321035e 0x99c4ef8b970cc2 0xa8c1aa8d911a92 0x200401289091432)) (q (w 0x280c3b18749175e 0x23444cb86cd0b0a 0x5c01a8991130e 0xd4793805d002a) (w 0x9602e8015002e 0x266c7348f9b0d51 0x1d646178415101a 0x17401a8025082a))) (q (q (w 0x540208017002a 0x5e0ed8200802b 0x8d417c8065029d 0x9fc03380d501a2) (w 0x1c5a012c1990dae 0x10642e8035898e 0x1362e78279154a 0x942a9814b10b9)) (q (w 0x21fc50c8267009a 0x18c4567831f0642 0x1d644688987123e 0x368c27e86e5082a) (w 0x17e7688ca8809b 0x77c026c04d1321 0x17ba032c01500ba 0x181c2e7888d0096)))) (q (q (q (w 0x384c0d785fd1c96 0x12e12189191226 0x28ec6de820f043d 0x3b4455f827f0f0e) (w 0xcc402588f11a92 0x1b9436686311112 0x244c5018baf09fa 0x8a413388671152)) (q (w 0x12a033c2431432 0x277a025c1850582 0x3524768833b0586 0x19c093804b11e2) (w 0x244c5018baf1bbe 0x99c5bc89171152 0x51a025ca190452 0x91444640678c8a))) (q (q (w 0x39d42e386070402 0x211403382671d66 0x2864025803f0aa6 0x245c48c84fd0dca) (w 0x1f7403280151b46 0x5a025c05d150a 0x224c42f80250b9e 0x5e44c88971102)) (q (w 0x150c47f836b10d9 0x61470985fd0c4a 0x18c402f80170152 0x13f437284150eb2) (w 0x28641338a030dc2 0x1a5a00bcddf0486 0x224c02fc58503fe 0x19e44c88971102))))) (q (q (q (q (w 0x215441e885100bd 0x19c2a1814910ae 0x5c01f826f04d6 0xc8c18f83211432) (w 0x1943188015063a 0x12c02e8a850fba 0x5402e804d1b46 0x1e14216832a802f)) (q (w 0x219c31d80d501a2 0x181c5aa8ac50a0e 0x1b0c5f386c51b0a 0x19ec26388450dbe) (w 0x9dc13d86770cfa 0x28647a6883503d6 0x20343f7831d0696 0x5427e86e5082a))) (q (q (w 0x246c2e488a91226 0x368c02e8917002e 0x150c19a81468097 0x51a026c89710ee) (w 0x16c442f883509aa 0x173c5d4802480bf 0x3614464897f10f6 0x19dc2638e9f0d4a)) (q (w 0x17c2a186c516c2 0x10544068759009a 0xc8c18e84fd0dca 0x368c50c8321063e) (w 0x12c00a805d002e 0x1c6c0f58040804b 0x546d1899b159e 0x5e00b802500ba)))) (q (q (q (w 0x1ac1ef83eb081d 0x2114214890b0c0e 0x1c5c3288eb30c9a 0x131c26d85c70a6e) (w 0x1a94567833704ce 0x219c6d18a1914f6 0x296440680150d56 0x1d64471867909fa)) (q (w 0x245c4548017082a 0x10543ac8c2f00ba 0x139c1aa4015802e 0x245c40a891a804b) (w 0x544b286790083 0x14da00ac01700ba 0x11ac3f340178a36 0xee2b0803a8097))) (q (q (w 0x3d5c5b0404d9ea6 0x134488854300bf 0xb82026cf53199a 0x38c07a8065836a) (w 0x1294114831f05f6 0x43c45b8a1906aa 0x280c37084150eb2 0x116c5ec8f4680cf)) (q (w 0x341a037c54302fa 0x43c4af80670bbe 0x13600a805d009a 0xec488852d00bd) (w 0x161c443403b923e 0x19e2c388fa80bf 0xe741e4849d1505 0xfbc280846d097e)))))))) (q (q (q (q (q (q (w 0x322c5468d930a0e 0x3f42728147099e 0x31e420a880d0f6a 0x13407b803b09fa) (w 0x21600a85de8103 0x17c03385870151 0x3f40408147010a 0xc9a01dc04d0076)) (q (w 0x23d2026c0f30286 0x17e47c89030186 0xec00a85df1261 0x133c3d189048077) (w 0x12041a4879680cf 0x141c21480508103 0xfa028ca8d13ae 0x1444040407f80fe))) (q (q (w 0xf0c230817709ea 0x53c00d87ab00e2 0x20654d84fd0dca 0x27e3cd86d905c5) (w 0x176416c80650dad 0x434084809f01c6 0x39460685ea80cb 0x1341938049015a)) (q (w 0x13620a875909ca 0x238c2d489a11431 0xb9a061c4150eb2 0x31c420983e90092) (w 0x1aca06ac0e501a3 0x183a06cc5990b2e 0x3ae4ef8a410166 0xcdc059879b0db1)))) (q (q (q (w 0x280c6d189df0dc2 0xec0a380e701df 0x245c4548913002a 0x2a6c04288f100ba) (w 0x259404288f11c8a 0x19bc1d540158076 0xe5c2d285bc8077 0x2161eb861b06e2)) (q (w 0x8cc3fe80e51059 0x296437283cd06fe 0x3d627e87ab18f2 0x5207cc8250029) (w 0x21ba07ec05d1df6 0x3c344e980fd01ea 0x20040508baf02c2 0x1eec02e80151406))) (q (q (w 0x43c4374105802a 0x41e00a81610d4e 0x3c34677850701ad 0x584082810710de) (w 0x219a082c0f9002a 0x134c3c64107821e 0x50403a80710de6 0x43e78684f501e6)) (q (w 0x305c49584d31385 0x1454288810f09d2 0x1eac3728c790466 0x446786837f09fa) (w 0x13cc1de82930d51 0x13f43d58415101a 0x13a460b41178f8e 0x45c4d1810f0526))))) (q (q (q (q (w 0x1eac63c8a590f8e 0x45e786837f09fa 0x11841e189a3021d 0x2b5a087cf0d06fe) (w 0x12dc0a9878d003a 0x15ca00ec4b909a6 0x4da093cf0d09a6 0x58408341378d06)) (q (w 0x1bf46384107802a 0x1bcc1e2814101ca 0x1eac52c89d3021e 0x11e45018baf09fa) (w 0x34cc3dd41479e1a 0x13cc6c983bb028e 0x15fc28384c7143e 0x5543ab84650292))) (q (q (w 0x1eac20a880d0e46 0xa7c20c414b89fa 0x45c2c4415d82aa 0x13f43d58a59021e) (w 0x261c5018baf134e 0x5744a28e5d100e 0x1c8c78682d70b92 0xb5a087ca03175e)) (q (w 0x3e407e81070296 0x45e02e8015020a 0x18441e2801d028d 0x1b9420a87ef1e1a) (w 0x280c5d785c9134e 0x13f43d584f3143e 0x43c27e86e51c9e 0x3e407e81070296)))) (q (q (q (w 0x45c02e8015020a 0xc9409b8578803b 0x44441a890b09a6 0x3c3400e85150a22) (w 0x105440f880d0eb2 0x3e4083814b021e 0x45c2e489a7020a 0x545018baf01fa)) (q (w 0x166474f401d80ba 0x203408b801d021f 0x21fa00ec0fd082a 0x1c8c0b082d702ba) (w 0x3e407e81070296 0x44602e8015020a 0xaaa015c02b1e19 0x4dc1be84d30fee))) (q (q (w 0x345c181861704c6 0x287c23c8867064a 0x105440f880d0eb2 0x17244d386cd0dce) (w 0x1a9208bca03175e 0x134c221863b0d5a 0x45c28a8511106a 0x5a40b081651e1a)) (q (w 0x101420a880d0fde 0x444015810f0b92 0x414083814b003a 0x105440680fd01f2) (w 0x17400a84fd0dca 0x13dc24c8834803b 0x1fbc09386110c2e 0x21ba015c5c9082a)))))) (q (q (q (w 0x7600a8161003a 0xb5a082c82b0e45 0x21dc22c872302ba 0x740b0887f02aa) (w 0x41e07c805d002a 0x31c42638429125d 0x43e78681550de6 0xc9406c802b05ad)) (q (w 0x5a478689d30082 0x2ebc20a881f09ca 0x1c8c29785c31406 0x7400a80f902b6) (w 0x3f4083867900ba 0xac74f89408057 0x1054406867901fa 0x3e4391852f0b86))) (q (w 0xae083801d002a 0x130422d84c7125d 0x4f4280846d090a 0x14bc786815501ee) (w 0x83 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(5,14698537099),(6,810744151738220686),(7,98967590600851),(8,657604719695413281),(10,1523744),(11,2535561198998127675154686405869602),(12,1491030),(14,1786042),(18,563013732343971872),(20,113812004331655),(21,13825949811),(22,1058469619772547207),(25,1058448728514551943),(26,123705595404377),(28,10552596076484711604256),(29,76473450484242045187326066),(30,126456119214177),(31,1425454),(32,846818997028934480070602661915),(37,9335137998014946549874),(38,36390151968093990486555776143977611291),(39,8486434621845811880075),(40,106394143082204135221288992),(41,6973711529761297465501),(43,932345739924955275),(44,70730425570697160346714208),(45,933974),(47,856725237389638863758578597914),(48,111834936455214295537082418),(50,3456770691647401446892058070518767792593059867),(51,8855473083356948389942),(52,70730646931578211273465906),(54,1013428677307007133),(55,1139534415011225745),(57,1080990366688133217),(60,282280555275775397087943393303),(62,76171181631376704605380640),(63,79724190687278),(64,2535583483127539239161829917982746),(66,9335137998015282503887),(69,113259563843727),(70,702641815480746017),(71,1139544861982556253),(72,76473413581726354863652979),(73,1139543212715114672),(75,66498631664601462463430801),(76,1504245711217672239),(77,76170997447705630625464474),(78,131953543487632),(79,421969078570239425368011341345364549746706),(80,203424281813093),(81,47833453633558),(84,123707273224246),(85,68009751716821545016410145),(96,8043627195683057139855),(97,37782621423459779951607823),(99,1080966727188471920),(100,4612194984015260409898),(101,123623216840922668328001550),(102,606657117106701645274896547980),(104,3724368744993824620565539639631362904876498950),(105,104576326629737570555781146),(106,3724368744993824620565539639631362905212076046),(107,123709823770657),(109,131956496031856),(112,20605366676720917908702815054700265506),(116,128657894252640),(117,1825612476386311107638899157196822),(118,131956093378672),(119,20771499883880000182899046885772976150),(120,7464798281412341473378472091574304),(121,463918595677175822),(122,34760417793609769295667234),(124,1835194),(125,1139531115805499549),(126,1523814),(128,8855491060922825105507),(129,76171219020333935068840108),(130,1013430323420282913),(133,126456119255137),(135,6774881946831817708176373193031694),(137,486447589735653418),(141,226506978885649),(145,71032730812568866141888668),(146,1139534413333717165),(148,391846156621316110),(149,1139534415615238288),(150,986391134476591218),(153,544755278406032920444406988938),(154,916151799441246122774821748752),(156,9335156013512968044752),(157,157240565883023),(162,1139543211977146528),(164,1085491220019650705),(166,157232310468630),(167,157232310468622),(168,157232310435854),(169,157231907782670),(171,10470162465),(172,594281947732747471301391278134),(175,1139513522344140947),(181,1693492013389733992),(182,119309226369078),(184,436899747228778528),(185,62128917250080),(186,4612203994514123972650),(187,50032745381907),(188,436897547668365329),(189,76473450479729096623521907),(192,4169401058206027210784),(193,138548935024668),(195,1360219032015683619),(199,91819019944070),(200,94018043199622),(201,98416089710726),(202,124804368777350),(205,92918531571846),(206,9298240006262598221958),(207,99515601338502),(208,8892366574258851537069),(210,1062978719843835950),(211,1013430326775996573),(213,62128917241888),(214,194621209362531),(216,60149737269758787654810196241998233606),(225,10847144912192706764806),(226,100616656707630),(229,9298240006267967348906),(231,100617059360865),(234,9298240006267967332527),(235,14630469665),(239,139104396075040),(240,1053921485226065969),(241,1393953121746632990587091135090559083788517382),(244,1630431714076123171),(245,925713),(247,72544035688058035408396335),(248,199018853261347),(251,132505379938449),(252,264949393471234821048244518918),(258,17531121683048928624328710),(259,119860794843279),(260,10994736881380184383498),(261,102815948431406),(262,1085496714558021798),(264,96768433111086),(268,1085460978416574510),(270,4612167953621134778447),(272,8560329705973458714759),(279,1288059732145324039),(280,1085494515534741673),(281,104584702257691367991533587),(284,13356005721448724906026),(286,76170591596771825752129568),(288,1892466),(293,9335106467319594090611),(294,12987070831177098330141),(295,8080110801832988901398),(301,792727004046802990),(303,579425459663894030720105799722),(304,5111721872268520895654160687693850),(313,76473192180282668304949362),(318,1139534414675681425),(320,97318390079534),(321,72544035606949261717733408),(324,12685025312),(325,1085464828586500252),(327,563013182924087356),(328,123314123386406114666217497),(330,1085491219214500000),(332,139094731186208),(336,109412029908202684592807978),(338,7018293146509753131294524483231770),(340,11289668611578937106450),(342,11289920815357093109778),(345,102816485367922),(346,68312389427989571186147442),(348,102816619585650),(349,102816350888050),(350,936862535436583047),(351,819754100241612915),(354,1139543210299138205),(355,8855446074959027961910),(357,102816753819818),(358,704572),(360,1139531664017686696),(361,4243161012350191091737),(363,16107044897),(367,8892371099300633370793),(377,8634058125027579355278),(380,1823976541990764550),(392,1085481321059459118),(396,48384350765078),(406,436892599731879950),(407,15532676472404940611606),(413,2515266397298923014271456770277404),(417,1080992018774425760),(419,96725355237781912846336018),(420,1841990940500246534),(423,123623216985037856403734538),(425,14228750536),(429,309516747924517576079019769890),(430,2150183033501095941553142800908315),(431,71032730817071915745009831),(432,1288079526508888075),(433,156547503123621811077211596800599508926496),(435,1805998431794724936),(438,139103322218696),(441,123709286916303),(442,1139543212648243404),(444,4612203991214515216463),(452,124528657664801822336540704),(453,827042477460455760500823244872),(455,4612194978516896579613),(456,1058470171138973835),(458,8892371099300566261929),(463,960673812940915499691307376719),(466,12987070831176561827872),(467,212942008510136900825406062598),(468,8670956116774760177821),(469,1085491220020134100),(470,16617317566371968862434698710594355223),(471,1450016),(473,1139543212312625357),(474,1058466323519627468),(484,307039356319764441765379637276),(485,76473450479735144071774323),(489,50184320121860138040179832348880232454),(490,1058469622188712051),(494,71031291808897980798419078),(495,68727195140188),(499,130307833176253),(504,623991297277692577921230364751),(506,1824012830304206920),(507,8523382166934332498065),(508,8892398120348642025670),(509,111611974123661),(510,132506587996365),(511,9298244509318241452204),(512,1747451636638908488),(513,9335106467318923386994),(520,55497297290311987246705503494408912910),(521,1504245711217672206),(522,413),(525,1837523629186318408),(527,139103322177569),(528,517963990832963606),(533,8276094665860160089348510792810521),(535,1058470170803527726),(541,309515236545868603263935578129),(542,508960090112991264),(543,72845455409661261185933454),(550,1085494517682487497),(551,4766938251050350465139613189152906),(552,1751918947952836614),(554,1896078670947868727),(558,111829881547431942942285874),(559,896306371617738378730550288463),(561,43433863675930),(564,702630269064798268),(567,72846488553457116522037415),(570,139104396075225),(573,1139543212648169641),(575,12470404365078758055954),(577,123624471534807938914074656),(578,120410819158130),(580,120410684416114),(581,14315123814493904920648),(583,986402131404865678),(585,102816485187731),(589,138553498501153),(591,138548935024673),(592,113809185431598),(596,1135033560404377661),(597,7583686688),(599,8855473083356276973600),(600,132503030603822),(601,138546787049495),(606,842273747042099354),(607,1540279456911474758),(609,1540279456911376406),(610,1540278906820018198),(614,2332729673507765141262236760932374),(616,76473192207307014848250063),(620,131953609531424),(623,134702188298408),(624,58488060295684537173479764579749986327),(630,1139534415481421978),(631,1558296054712647754),(632,12765664863547799822362),(633,1558296054712582170),(634,1558295504352788506),(636,792729753027223687),(637,9335115471219240435867),(638,428),(649,98968060395688),(651,157239759601690),(656,15052993577442286829597),(658,1824007879146037254),(659,255045873156951779398740230154),(661,1139540460714754163),(664,9335070435223637811314),(666,1139543211574403187),(670,8634089656272956285088),(671,58830448975883),(672,842266599142613106),(674,1139527816330846322),(678,467997858884264306003884032134),(679,871585957584304634248542478368),(680,1585320400450560032),(681,3154378769),(682,856757874586225719177231654945),(683,9335133493865563725938),(684,1058470171944280203),(685,10551929466763308433433),(686,123159127375905),(687,43433863675926),(689,9335137998015014060238),(690,277331515939561726010775109666),(692,123323420671525002857275424),(693,842268248410013742),(698,128657893703713),(699,1008859096780374042),(704,166029410197518),(705,15053106169082507141192),(709,15705333875),(710,15705358563),(712,247723820377620494),(717,8523409193480704614602),(718,132505379938511),(719,842273747646120104),(720,6899906535768945041562),(725,1139531116342124698),(727,1080992568865276009),(730,563013181917323351),(733,72846304040973788767707338),(736,124807925784691),(744,47834259308599),(745,86446866914381592246206496),(748,1751930493898776586),(751,1499250),(752,134704470073458),(753,139104664068210),(754,131957033337000),(756,1099002567986659442),(763,1035942277397692616),(764,1139540460714762354),(765,842271545871089778),(777,124808731189362),(778,1657386792058101839),(782,2028456387322359838346022978994186),(785,886435798775263854489156403279),(788,8486484172435084238994),(789,1080994218401956012),(790,1085466478256726191),(791,15235440754),(793,15235178610),(796,14161436786),(798,134704335839346),(799,15436529779),(803,15052993577442018517068),(809,76473413581726355199197299),(812,1441254696504639520),(817,193132550029904561722414415878),(818,72844680538322124993282214),(819,1666400589322141746),(820,34156102471269142070222927),(821,15436898419),(822,134704738500723),(823,1139540463198052466),(825,1139540462795399282),(831,8043591158639566749851),(834,8670811935606254714912),(835,62126433886240),(836,103371644007166285533864018),(837,986399381619105906),(840,6899902034917157068915),(841,916146359718113031114648567858),(842,130870426222777471049400349),(844,1135039055345377392),(845,98967590625448),(847,1013430326574817395),(848,32987496529942),(859,1058448727105191982),(861,563003285104230429),(862,126458870415393),(863,990912327095312498),(864,8634112177563386011744),(870,432),(871,2332742054721878788405404268511246),(872,1035941727305842822),(873,143617366974359995321851920390),(876,2312442301262406305528384630046738),(877,284756435760206055206260326432),(879,15089887040847405711394),(881,990912328505090187),(882,3514655),(884,37782916774058281973399612),(885,62126433763345),(887,103915124400214),(888,1085463728604979335),(890,119857237147681),(891,8486430063813982429206),(892,8302016717947247263766),(895,1080984316354281584),(900,3383583),(901,6936818044912748806259),(905,9335137992516986142927),(906,12322934001327489499150),(907,123709554925713),(910,12215083040),(911,58830449360938),(912,3186983),(913,1277985),(914,3186987),(915,1135039055211135064),(916,6936818041062914310258),(919,6936818041063652671602),(920,24181431311148993462222862),(921,3547439),(923,3186995),(926,3350835),(927,3383607),(928,13873563895874768879689),(929,123159932780577),(930,916151800253308249208303517746),(932,3547447),(935,9335137998013403193519),(937,8892344070006086434985),(938,8043694750228364476572),(939,1179681),(945,3547457),(946,3187015),(948,104576695600647841765367834),(949,123709890977992),(954,11807055750386759901216),(955,1022419930287661190),(956,579421831557904821954267439158),(957,856722517306436613118012088374),(958,3318099),(959,1139543211977056371),(961,103371201177185291808202822),(964,842273747041992818),(965,1139543211977072800),(966,2028466291749516060052333485178886),(967,123707272380444),(969,70730241049186286936604787),(970,626468390340871112955428175987),(972,100953940049995798590119950),(974,8043622688235273388188),(975,1080987069697146934),(977,1035927977437364278),(978,391843406701395982),(979,1288072926284955665),(980,11878760480),(981,3514715),(984,1103481976277581939),(985,1080944184179867760),(987,37783175050993862202327072),(988,8080516178031825715357),(989,13825064993),(990,2312442312143882537840047045541906),(991,6899902032168378056819),(993,1053922586415644778),(994,1288077325875019802),(997,130305953980587),(998,72846414743955678869184710),(999,856725234659007280464064102416),(1000,9334894774494520754291),(1001,986399379404505203),(1005,53332488618016),(1006,3416427),(1007,932341891634348167),(1008,3481963),(1009,9334894770645156020338),(1016,132503030833198),(1017,8855419053355559501905),(1019,48384350666807),(1020,6936818045462168944774),(1021,1139531664151781490),(1022,103367400792108542871592982),(1024,3449203),(1025,113259361976353),(1027,1612350795918622790),(1031,9298244509318241714380),(1032,71031291772857637833588850),(1033,916146359274931756155043266610),(1036,15033663521),(1037,950359589014364275),(1038,175924612169745),(1042,1835041),(1043,12765709902292852490266),(1047,563003285842886688),(1048,21476384800),(1051,391843407506702362),(1059,6936818041062712983666),(1069,206716575572072),(1072,98967590600728),(1073,12214542390),(1082,98967590600871),(1086,70729761325728686972256298),(1089,138548935098401),(1090,1058448728716075162),(1094,517973337956999210),(1098,9335137985368885264541),(1102,70730646877534465519370282),(1104,32342566095827116572925966),(1105,130307229155533),(1107,819735405792378934),(1109,8486322008206566809616),(1110,10551947485560401297437),(1112,927821796849270799),(1116,69521277926230652866912298),(1118,1008886590141939808),(1119,1013430325232271517),(1121,1950149901203800086),(1125,9298244509318174343337),(1126,1008926169338945623),(1127,1040428282691068039),(1129,1135006073687965820),(1131,1035951624051876045),(1135,1085468127255675049),(1137,175930249486368),(1138,14315123789751940145186),(1140,13429788193594314203180),(1143,8634062628076712550547),(1151,8892344074404670046384),(1155,343),(1158,1085463728806281351),(1166,1441281085924556832),(1168,26390426763278),(1169,76473192009125538680750227),(1170,9335065931621728469106),(1173,47834259308566),(1174,436899197539844125),(1175,8302021240248908120221),(1205,238050106335270),(1212,623989486545600564960034553917),(1214,37783211994024354503131168),(1217,12214984736),(1220,62129319977047),(1223,16980353057),(1228,8264961050187678531609),(1232,14905419600110645796898),(1236,206716575572056),(1239,896344759624742151614636867626),(1242,1035951067181686880),(1243,7600900817820719300686),(1244,4026925088),(1247,29058531360),(1248,47832447180832),(1250,3449209),(1251,139100906020897),(1252,1085495067505189033),(1253,102816485294234),(1254,563003285842821152),(1255,842269349062525062),(1260,1585320401054597152),(1261,1630361895557537869),(1263,3691397142),(1269,43985767284783),(1271,8855473083357954695207),(1273,3481959),(1274,517972787932479526),(1276,63779258556504),(1277,70730204160208885702017159),(1279,1835097),(1280,1058466873409683663),(1281,420),(1282,1139531114798727325),(1285,3547423),(1287,2914833287466688184342),(1288,5838921778),(1290,175929444130848),(1291,9335137990317962666160),(1292,393248),(1293,1049465718582927530),(1295,50583642456090),(1296,1855612251642642464),(1300,481935743771099215),(1302,15033565217),(1307,936862535235526801),(1312,2147663886),(1315,424),(1316,1139543212648317130),(1317,1085491219751624864),(1318,1139513522008596634),(1320,3514721),(1323,76473450488742895968469198),(1324,3514703),(1329,3383643),(1330,50029926785038),(1333,707150362641645626),(1334,26390426730510),(1337,8080525187430506422427),(1340,1139531116141191322),(1342,3481903),(1346,416),(1350,1585320401323089952),(1351,12618523262569463603279),(1357,2147696662),(1358,563012083009781840),(1361,63779392733266),(1364,100062068416566),(1365,123157516853302),(1366,986403780672577675),(1367,3416445),(1370,1139531114798792861),(1374,1085497268005109960),(1379,68727195009084),(1386,9298244509318174744777),(1387,1612350795918393382),(1389,1085463728873414798),(1390,436899196801646618),(1391,53332421566489),(1392,1008926173768187931),(1393,8892393606853006991505),(1394,1085497268004847784),(1400,1058449279075868826),(1401,1135030266030686301),(1403,3154296849),(1404,12987435648586110173216),(1406,2028471242300489109506482273075206),(1407,1040445877024571527),(1408,596758434119240261596547211430),(1409,8634058125027579117706),(1412,8634062630277010899082),(1417,8892380109248801398926),(1419,1135037413930401981),(1421,31133049957884130555592721),(1422,102816753819802),(1423,932341891634372743),(1427,8633918497494601515146),(1429,1139535512979595432),(1434,2213825487468602064910),(1436,1666400589322010674),(1438,1396172513025056790),(1439,21476286496),(1441,1085496717980688557),(1442,1288072927291637782),(1444,129207784136843),(1446,129207784038539),(1449,1139543212648317098),(1461,1504317188130594886),(1466,990912328639144083),(1471,96218677321870),(1476,1085481323139809415),(1482,1135026963334570077),(1483,170430141227058),(1485,8634112174262502154254),(1486,1135020363647705166),(1487,563003285641101341),(1488,1085491220020134095),(1493,508960090113040416),(1495,3449191),(1498,76169927396920719559032864),(1502,9335061411529963667552),(1505,206722816704602),(1511,9298212975317508284491),(1512,623994323983093688972834766890),(1513,13873032533799022264416),(1519,8486322025257252274310),(1521,96768432914478),(1525,819734300642893839),(1527,72544035606946511663259680),(1528,9298140911124588765262),(1529,1080977167783157775),(1530,96768164479022),(1533,96766553079847),(1535,8597218666330316988586),(1538,563003285842837578),(1541,896312544523829383),(1542,175930249314333),(1552,1139540460647653546),(1554,12986944727088460570656),(1555,842273747645841542),(1565,7637758287067730985106),(1566,12214255649),(1579,1745010702),(1582,123709354016928),(1585,1058448728111824942),(1587,76473192009122789901680778),(1589,15089999657227509891106),(1591,12683968544),(1592,12322888959833724805134),(1593,8634112154473641828406),(1595,1035948324778795213),(1596,3514711),(1597,11806479219253095694365),(1598,71032730812578761746538634),(1599,1013430876330262673),(1600,1548385),(1604,12765709907790410670109),(1605,53332153073696),(1607,231453036568614),(1612,8633923006042299809964),(1614,8634112168221497196715),(1616,1085497266527731744),(1621,2332724719933924086383570313297926),(1622,123155772022812),(1623,12322906976431257542670),(1624,4612203982418153283609),(1627,108203104115611853010952271),(1631,1139544860908806301),(1635,792729753094414482),(1636,109412029912708484048838735),(1641,16617195862012337906097615151594356742),(1647,932341891634348177),(1648,1067476820973691080),(1649,1040428282355720238),(1651,824251650273296430),(1653,1288114711418036256),(1654,12987070831177367224352),(1655,517964540790104090),(1656,1139543211641364653),(1658,119856431841313),(1662,463919145969901623),(1666,103366643761299),(1670,128104447197230),(1673,12765664862997775466522),(1678,132503030800430),(1680,1058449279075876910),(1684,238053864243226),(1689,1035947225267167434),(1695,93469629595694),(1698,9335115471769533120691),(1700,1612345298024587305),(1702,1288077325875019790),(1703,50033081049117),(1707,9298244509318241714379),(1715,123151745212439),(1716,14315231909132372639788),(1728,1058470171944542378),(1731,1058448727910498350),(1733,100953607963565375965708302),(1734,63779392602162),(1738,29922832695026112912244742),(1739,119858981978135),(1744,8486511180284925698087),(1745,491552),(1749,128108541304966),(1750,126458401448070),(1751,13651113095330943262770),(1753,113259361722383),(1762,1548320),(1763,12987016787981905813536),(1764,491568),(1767,846779546095444138),(1771,986399381686542483),(1773,101716571013289),(1775,1139543212312354989),(1792,9335151511563211866284),(1796,1053969871657287846),(1797,1080994218401956011),(1798,1558304301049856011),(1799,788223404620783751),(1811,131957033410728),(1812,76171219020333935337275560),(1815,188022327492633),(1817,8634058125027780444298),(1819,8855364996965891448886),(1820,927841582420713487),(1821,1490967),(1829,13208386729564038815782),(1831,157243987836954),(1833,76171219020333934464827560),(1838,9298194954321929101383),(1841,579425459663898580501503492230),(1852,138546317779030),(1856,981870491076845706),(1863,409871001766641678),(1864,1139540463198101692),(1866,124806650757288),(1872,500184299868763656465291255862),(1873,1058466323049701515),(1878,111230030877649032968880176),(1881,1085495068646301872),(1882,8080516174183870578843),(1884,1139513522210095258),(1887,1053941280395296874),(1889,927840490828922958),(1890,8486430115490425069607),(1892,12214075406),(1894,8265123242997524987979),(1896,450583),(1902,1035926881885814886),(1904,12322888959833657655343),(1905,170430141227046),(1908,12214263858),(1915,282284484801080869710603763744),(1917,15435874337),(1919,792729753027199111),(1924,1040445325121503367),(1926,704545),(1929,1040445877024596103),(1933,9335137998015013806255),(1934,170436516569138),(1937,1085481323140030609),(1940,8264983604474263158880),(1949,1080962878159519856),(1950,9298244509318241558704),(1951,9298212975316300472413),(1965,8670956114573656211590),(1966,131948912320545),(1967,981883686357368922),(1973,138546787393625),(1977,9298240005716868702286),(1982,1058470170803527819),(1990,114852565067384285721010205),(1997,138553498501209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536570 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc020810f1005 0x2dac27f405d827a 0x1314263846d125e 0x2a3a06cc52f0986) (w 0xeec49784ff098e 0x50463880f30852 0x3c340aa837f01b2 0x14bc27e8c7914b2)) (q (w 0xac07e805d1c9e 0x13f463c8a590dca 0x7400a80f90e46 0x3e4391852f01ae) (w 0x31fa00ac01d002a 0x9ec1ac401d8a0e 0x17603a822e8057 0x2a6a068ca5901a1))) (q (q (w 0x33b43f940d981d6 0x133c12740eb93b2 0x3e61bb878281e7 0x3f62138c0b17bd) (w 0x6f4520801f15ad 0x7e5018baf01c6 0x10f2083caab0f45 0x20c21f410f89ba)) (q (w 0x12438a408388ae 0x2cf2024c071029e 0x11d401d40718e92 0x23d201dc52d0c36) (w 0x1214280411182b2 0x133c075807c822f 0x36ba03eca8d17e2 0xe2a075c93d173a)))) (q (q (q (w 0x23e2093c39f0eca 0x5e44454137939a 0x4fe42f883b195a 0x4fc7b5852315f1) (w 0x4fe27e8a51176a 0xfa0a3c215007d 0x21c01f414b839a 0x5660e8803e810f)) (q (w 0x2220aec1c7007d 0x84c01f40898486 0x59e12c803e82c7 0xfa0b7c257007d) (w 0x1ec01f417984aa 0x6160e4803e80f7 0xfa0cbc285007d 0x2dfc01f419984a6))) (q (q (w 0x6ce50d803e8353 0xfa0decb13007d 0x1a4401f41bf99be 0x71e1218c668383) (w 0xfa0e4cddf007d 0x383c01f41cd9b9e 0x74e663803e83a3 0xfa0edcddb007d)) (q (w 0x2b6c01f41dd98fa 0x7f6750803e83f7 0xfa0ffceff007d 0x237c01f42019d6a) (w 0x83e3fc803e8407 0xfa109c2430a99 0xf7401f42158ab2 0x86e394803e842f))))) (q (q (q (q (w 0x2c9a10fc72f007d 0x233c01f42278486 0x8b65ff803e8457 0xfa117c2431939) (w 0x48c01f400d801a 0x8d6578803e8247 0x248a129c885007d 0x14c01f42558486)) (q (w 0x95e1218c9880a7 0xfa063c0c7007d 0xe5401f42599e36 0x98e1c8803e84bb) (w 0xfa132c74f007d 0x243401f412d825a 0x8c6118803e84db 0xfa13acf09007d))) (q (q (w 0x29cc01f405780ae 0x9fe332803e84f7 0xfa142cb1f007d 0x18b401f42879876) (w 0xa7627c803e8527 0x5ea14fc2df007d 0x204401f417b8486 0x13e027803e8487)) (q (w 0xfa0eac1d5007d 0x1f7c01f409b8136 0xce019803e8547 0xfa153c7e3007d) (w 0x73c01f420d841a 0xaae4e7803e839f 0xfa0d0c1a1007d 0x211c01f42c1889e)))) (q (q (q (w 0xb661af803e85ab 0xfa16fc979007d 0x1bc401f42e39392 0xb6016803e85cf) (w 0xfa041c083007d 0x3f401f42f1946e 0xfe1fb803e81fb 0x31741fe83b50a95)) (q (w 0xbee2298a4b0afa 0x9bc14a846510a9 0x164c32e426f84ce 0x181c37442fd8b32) (w 0xbfe30286010776 0x16ea041c4b10105 0xc061ea83d7076a 0xc0e3bf83750289))) (q (q (w 0x264c49f80f11315 0x10543f787b512de 0x406080898c81e3 0x62445b82a1115d) (w 0x61e0c48186860b 0xa520a4c5430291 0xd8a0c4c4650962 0x2c0a14ac50d1552)) (q (w 0x19b409c43079cc6 0x1d5c13e87228273 0xc7e00586fe84fb 0x108a190c31d1669) (w 0x4dc48443239aae 0xf40e782e6826f 0x6260c4875685cf 0x22f2192c3a50855)))))) (q (q (q (q (q (w 0x10d46454327807a 0xcae49f88570653 0x251219ac3f51341 0xd2e49b888b173e) (w 0x26444cb8e5d13e9 0xbde17b801486a3 0xd6600a84151441 0x19ac0ea8a051032)) (q (w 0x24721afc015028e 0x1d640a38a051032 0x26e21b1c015082a 0x9ec08e82671032) (w 0x51c189831b063a 0x18cc0ea436b802a 0x541af836b06c6 0x10bc043819486bf))) (q (q (w 0x13c1eb80fd0d16 0x19ac2ef8015028e 0xd8e00a83d7085e 0x14821b5c7b11c01) (w 0xdc66e3840b0196 0x14e42d587cb1a89 0x4741a280fb156a 0x16bc42d40fb802a)) (q (w 0xdd620a880d132e 0x165c48488d106e1 0x5d44d7871f100e 0x10543da8585111a) (w 0x1f844f986cd1416 0x24f21b8c10f148e 0xdc61b88991071e 0x1aec38f84070195)))) (q (q (q (w 0x25044cd81010ad2 0xdc448288c912fe 0x1b3450584150f6a 0x157465b86bc8197) (w 0x70440d8b0886e3 0xdee00a89cb0636 0x52157c2af0029 0xacc00a42b18562)) (q (w 0xcfe19f80148567 0x5219ec33d0029 0x17ec00a4147828e 0x486090801486fb) (w 0x5208fc11f0029 0xc3c00a411d823a 0xc2e1858014861f 0x5208cc1190029))) (q (q (w 0xc4c00a4115822a 0xc5e18b80148627 0x5218ac3150029 0xc6c00a4345868a) (w 0x82617b82088637 0xaa2156c2f70559 0xae400a42a985ee 0x82e10580148573)) (q (w 0x520b1c1630029 0xadc00a42bb8576 0xc261848014856f 0x521a0c3410029) (w 0xbdc535430d861a 0xe1e58e8014870b 0x521c5c5310029 0x150400a439196ea))))) (q (q (q (q (w 0xe5e6828014872b 0x521cecaad0029 0x71c00a41c18382 0x81617b8204838f) (w 0x520e6c1cd0029 0x361c00a41dd83ba 0xe862b58014873f 0x521d2ca050029)) (q (w 0x167c00a42cb8596 0xee62d08014876b 0x521decea30029 0x1d5400a41fd83fa) (w 0xf166eb80148783 0x521e6ceb90029 0x1afc00a42018402 0xcee17b833a879f))) (q (q (w 0x521eacbbd0029 0x83c00a43d99e52 0x84e1098014841f 0x5210bc2170029) (w 0x86c00a43dd936e 0xf8e3bb80148437 0x521f4c6590029 0x89c00a421f843e)) (q (w 0xfae7be8014844f 0x521fac7890029 0x1c2c00a43f78f3a 0x48e091801487fb) (w 0x5211ac2350029 0x23bc00a425384a6 0x10263dc8014880f 0x5212ac2550029)))) (q (q (q (w 0x14c00a440b9842 0xea61d4801480a7 0x3bda12bc2570029 0x31c00a440d85ee) (w 0x6960d28014818f 0x5212cc2590029 0x99400a440f9a42 0x4b6096801484cb)) (q (w 0x5202cc0590029 0x247400a441998c6 0x10ae25e8014883b 0x52216cab50029) (w 0x9ec00a44359656 0x10f617b869484f7 0x5213fc27f0029 0x10bc00a443f8f7e))) (q (q (w 0x11065a18014885f 0x5215ac2b50029 0x49400a44438fa2 0x111645f8014824b) (w 0x52060c0c10029 0x32fc00a4447938e 0x90e12180148893 0x1b4a027c04f0029)) (q (w 0x75400a444b85ee 0x26e04d801483ab 0x52227ccf10029 0xcc00a40298052) (w 0x11664e580148067 0x52153c2a70029 0x68400a42ab8556 0xb0616080148343))))))) (q (q (q (q (q (q (w 0x5216ac2d50029 0xb6400a41a7834e 0x116e613801485b3 0x52230c4930029) (w 0xb7c00a44658d6e 0x119e2e9801485bf 0x6c20afc15f0029 0x293400a41b185ee)) (q (w 0xd1e17b834688d7 0x13200ac6850029 0xbdc077404d85ee 0x36617b80d881df) (w 0x19204fc2f7013d 0xbdc36c406585ee 0x6a60d4800c85ef 0x11c648286eb1085))) (q (q (w 0x11e611182251371 0x2bc0588c730cc1 0x11e4102448181ba 0xe861d081a888f3) (w 0x3dc031848d88b2 0x3f2248c7c51a9a 0xe3c49f40fd8776 0x8121c7c9971132)) (q (w 0x18f436544938086 0x14e453c85ab1c16 0x125e08e8345085a 0x41c24cc0e701e5) (w 0x10f400c41078032 0x127647d8891087b 0x41c482843d1135 0x18fc3668497093a)))) (q (q (q (w 0x122415a410786be 0x221a15ac2ab06fa 0x240a126c909049a 0x3cc07389090472) (w 0x3ba11cca470fc2 0x266c077c7c501ce 0x2414464897f131a 0x25d221ec6cd1416)) (q (w 0x25b44b488bb01de 0x1b34505823911f6 0x10a4645849c81df 0xeec2478423023a) (w 0x644043843d01de 0xd7c3668019025a 0x41c0b181f50c7e 0x39c079849c81df))) (q (q (w 0x41e00c86cd0f3e 0x41a096c1970539 0x41e31f80ef01f6 0x24dc4ba804d0f89) (w 0x282c24c896d1176 0x41c00c86cd0f3e 0x19a026c63f01de 0x1b34505849d0922)) (q (w 0x13431f83a50032 0x474043848c80cf 0x1244005824d114e 0x3be5468507079e) (w 0x64077849111f5 0x105436687b51416 0x19e033804d0c7e 0xc5a077cbab0695))))) (q (q (q (q (w 0x10543ac81079062 0x1e7c5058ceb049b 0x13403380190d9a 0x371418a404d904a) (w 0xaac22d811f00cf 0x1e4a14ec1630052 0x1cc003834b82c6 0x124632982ee8913)) (q (w 0xc3424880cf1535 0x82c24480f7061e 0x3e6a24bc0730296 0x60c077838f1f1a) (w 0x207c24b8489023a 0x3be2ef80c7082a 0x25b41c7ccb71291 0x177c52389f312de))) (q (q (w 0xd7c14e80ef126e 0xc6a077c04d018e 0xa422d8327023e 0x34a4366429d8016) (w 0x1e4c07b84899a7e 0x1cc00280070296 0x24dc1c7896e892f 0x291c4f9849712da)) (q (w 0x3bc14e85df018e 0x136412835f009a 0x1a22077cd1d0509 0x140a142c019099e) (w 0x1a6c1f08d1d142e 0x58c0a3833f0a6a 0x2e2463b8352853b 0x17a21afc0870b3a)))) (q (q (q (w 0xd7c00484850bc2 0x1ae452b400981de 0x178c34d8d1d0126 0x12c40968e5286bf) (w 0x11b42f4835f0a9e 0x4741868019050a 0x13f463c84150f6a 0x19c08f81910012)) (q (w 0x6842c6863f02c6 0x23ea004c147009a 0x1b3450580090f8a 0x2600c806701ee) (w 0x25b449b8b1b109d 0x64483828511f6 0x4b40778b0908da 0xc2431f837d043e))) (q (q (w 0x51c0b18009061e 0x1ea413d4009809a 0xd7e189831b063a 0xd34098812f0149) (w 0x7dc299809a814b 0xe4410881e5014a 0x22c0628293001e 0x119411a843f08b2)) (q (w 0x24dc3d3884e8117 0x12c4366813f1416 0x22c07b811d0402 0x684335825906be) (w 0x22e1b18009009a 0xd5a052c43516a5 0x5447d412f8ec6 0x6409787c10a9e)))))) (q (q (q (q (q (w 0x99c2588d1d014a 0xc6c18e811d04f6 0x18bc1f540158626 0x5741218f5b077a) (w 0xa4c289821103a6 0x22c00a82b30576 0x2402681a106c6 0x8b420b82e2802b)) (q (w 0xa4c00781a90a0a 0xdec22c831b018a 0x802045c1a1087e 0xebc100412f8512) (w 0x54004804d0116 0x15431c839c802b 0x8445f1815d0336 0xacc15d82930a26))) (q (q (w 0x684004801506be 0xb62004c825009a 0x94c1fa827f0cd6 0x52c1774015828e) (w 0xd34165819f0066 0x1fc41da8313014a 0x54090811f0402 0x560a382030812)) (q (w 0xa4019cdc5041d 0x339a052c0090117 0x206451680530942 0x24014820f014a) (w 0x12c451689b880a7 0x83c18e805304ce 0x14e02680090052 0xa741f083c50f25)))) (q (q (q (w 0x842052c53502c6 0x540e480a50856 0x40c0e282ee8263 0xadc20381039ca6) (w 0x5410581630f26 0x199c4ba413f8262 0x8440e782970d82 0x2004098813f0636)) (q (w 0xc5200ac0151406 0x1fc468e83b518de 0x20942ef801504ce 0x56004804d00a6) (w 0xaac0a5851717e9 0x47440c80f703a6 0x5408f86cd1416 0x206450c40098012))) (q (q (w 0x241338015023a 0x5618e83128013 0xa8a026c2b10121 0x3712029c08713f6) (w 0x4c618b83451032 0x1a9426b89db06b5 0x4044cd89cd0536 0x241434c87450e4e)) (q (w 0x2034464898d12c6 0x200452387e1082a 0x1d8c1ba83551406 0xa844c8413f8d9a) (w 0x135c1f986090792 0x2eac6e3810f1172 0x1ed43a282fd01d6 0x200452387e1082a))))) (q (q (q (q (w 0xac19d40eb9406 0xb0c0c586090c16 0x32c1aa813f01d6 0x97c2cb86cd0ec6) (w 0xa6402d40cb86ea 0xd14096821e81d7 0x4fe40c8a2d054e 0x213c0d78267037d)) (q (w 0x22ec0f5840d1432 0x3ac47d897112d2 0x230a075c63f027e 0x2134428884909c2) (w 0x1b34096883d1086 0x46c0ae84150f6a 0x43c64082d5043e 0x1e34142415d882a))) (q (q (w 0x309402e855100b6 0x258c482894106c2 0x240ae88c912fe 0x1ed43668a0b0c7e) (w 0x3ac27e8c79082a 0x1d0c3348f5c82bb 0x3c342ba855d0d7a 0x51c075800902ba)) (q (w 0xac1648d9482bb 0x368c00f836102ee 0x282c3b1896d11f6 0x20345e9813f0d9a) (w 0x44c38f84150c16 0x24dc4b789591d9a 0x7d40a3815d12e2 0x4c4075863f0012)))) (q (q (q (w 0x16c0d5843c803f 0x1af2015c01f0c7e 0xac78682d71312 0x64c04383a08057) (w 0x3ae1ca84590636 0x10a402c84a10845 0x25d40f58a9d109e 0xac4b78971136a)) (q (w 0x2402780eb028e 0x24e202cc01f0c7e 0x38dc09b41318c2a 0x4fe03e8018826f) (w 0x5760fa814717a1 0x9340dfcb971e19 0x1d240ae831b052e 0x16401588fb0d9a))) (q (q (w 0x3e200fc009003e 0x18c00c8b03099e 0x1b34505804f029e 0x3dc00484fd18f2) (w 0x1e8a015c147003e 0x2a6c02d84cf01ce 0x24143e2805a80b3 0x282c07b805901f3)) (q (w 0xae015801f0d9a 0x16607c81ab00b5 0x54c1bb806305e5 0x133c0a380e70fee) (w 0x3dc78686cd1416 0x7c004802b187a 0xbc428380968057 0xb3c756803709e6)))))))) (q (q (q (q (q (q (q (w 0x99c143819f013a 0x48c189839707fa 0x32043f787ab081e 0x181c027841509fa) (w 0x19ac30283bb0c02 0x5bc4fd403781ee 0xff40e68287033e 0x13c6408313072e)) (q (w 0xac00f8009006e 0xde6e283128057 0xac3668a0b00b1 0xae0b4801f01ee) (w 0x1a943ed8677011d 0x105440686350c6e 0xa844a040598c0e 0x286202dc98d12c6))) (q (q (w 0x97c02d805980b2 0xc3406586ab01e2 0x1f8400f81f5028e 0x16e0158009148e) (w 0xc4a047cb4903b9 0x110c640839706d6 0xac335808f00b6 0xd5a02dc009003e)) (q (w 0x12041028223044a 0x2a6c0a780e30086 0x23c02d81370196 0x280c3b18a0b1002) (w 0x3dc004866b0d9a 0x1002021c02b003e 0x135c2ec8663077e 0x7c42f98173008a)))) (q (q (q (w 0x291c3f0805901ba 0x6c20a811b021e 0x11413b8492808b 0x11600d8a1901ba) (w 0x262426b8add00f1 0x240416388f900be 0x282c54d814f008a 0x4c427e87ab0d9a)) (q (w 0x320408784150fde 0x282c07c86ab01e2 0xd64021802b0d9a 0x4fc004801f01ee) (w 0xac00484150f6a 0x15742678cfc8087 0x258a022cf0d0d7a 0x23c02cc9350c46))) (q (q (w 0x30f202dc66b08ee 0xae0158043008a 0x7c47d80f70aed 0x11c200fc8250056) (w 0x18c2508a4101ce 0x23c0e081dc8057 0x1160bb81b08087 0x119202fcf731139)) (q (w 0x5340a880f700c6 0x25e14b846a80f3 0x3a540d4820708f5 0x2d4c30d82650816) (w 0x147c00b40cb828e 0x2abc4e286b10d4a 0x1d6c3ae83370666 0x259c33c841d004a))))) (q (q (q (q (w 0x1e200bc8b712be 0x10743ac87090966 0x38e2678018804b 0x242207cc67912fa) (w 0x181c00b80f9004a 0x684065866b0c02 0x365c03c4017828e 0x9620e87590e12)) (q (w 0x1c243da8ced04c1 0x32c00c84cf08ce 0x13c07580f70342 0x7c0a38017004a) (w 0x18c07e40f98012 0x282c531814f104e 0x6454687c10f6a 0x9407c89090a1a))) (q (q (w 0x13c00b80eb01ee 0x2400f81a10196 0x359c03c4017828e 0x23ec20e87590e12) (w 0xc445164017802e 0x5e0a3801f002e 0x90a012c66b0085 0x7ec0ee807f07c6)) (q (w 0xd6440c8a2d0432 0x240a38017004a 0xcfc10f4017803e 0x3dc18380ef0d36) (w 0x965208a9b00c6 0x15140438b891129 0x3aa021c345054e 0x39c54d802501ee)))) (q (q (q (w 0x23e4555892c804b 0x640218025110e 0x68402780090c7e 0x3c72012c01f002e) (w 0x181c053888d05ee 0x14c04981f5117a 0x1d24133827907d2 0x286418e82290ec6)) (q (w 0x25bc4278da30d9a 0x23ec4b689691176 0x20c0278009004a 0x1f6a012c01f002e) (w 0x10ec63587410b06 0xd542c28679103a 0x25844b3884d1432 0x1d8c45b895b12be))) (q (q (w 0x27cc20a880d0d9a 0x234419d4043948e 0x166433c82c914ca 0x34340ec86a500c6) (w 0x1e61ff8e530b8e 0x28641aa82670452 0x203436687630197 0x6840418043082a)) (q (w 0x2400b8025003e 0x2e5454680188087 0x99c18e80530436 0x1b343b18a1906aa) (w 0x9402784150f6a 0x10e0218009002e 0x99c029807905bd 0x6846d18a19066e)))))) (q (q (q (q (q (w 0x20344ba8959009e 0x240128043082a 0x20c516801f002e 0xa6400c4025803e) (w 0x15a46a48c6a8087 0x25844b383550b0a 0x24d445b895b12be 0x1ed4366876311f2)) (q (w 0x1e652389f3082a 0x1b343b181a10195 0x7c03c8415101a 0x5c01280090086) (w 0x6d415682e080f3 0x364635873d01ba 0xd542b488e3181a 0x22dc4ad895f12ce))) (q (q (w 0x1b343a48763126a 0x27a065c4150f6a 0x30942a88177075a 0x26444cb89450786) (w 0x1b343a488d1130e 0x20ba06cc4150f6a 0xd5411480d901c6 0x32c36687631432)) (q (w 0x301426787bc8197 0x30942a8882f02ee 0x23e447a89090786 0x1ed406588fd1206) (w 0x240218079082a 0x202021c017004a 0x24c4ba833300ca 0x44c04f860701ce)))) (q (q (q (w 0x99c11482050542 0x1f8450c805d06c2 0xc740bb8a0b0e92 0x368c76686cd148e) (w 0x22ec4ac893712de 0x10c47d896d12d2 0x5c012801f0012 0x2f3c2c28044802f)) (q (w 0x291c3f08991132e 0x7e3668a0b06c2 0xf200bc825002d 0x42c0ee40258052) (w 0x18c20c4043804a 0x19ac0ea83d514ca 0xbfc23b8948808b 0x11412c897515e6))) (q (q (w 0xc4c40c8891063a 0x98c10b845b07b2 0x19ac0a380170052 0x1192022c00912b2) (w 0x1140ee808f169a 0x5c004866b0086 0x2242021c0170bbe 0xc1c0af806314ca)) (q (w 0x1164ac8029064e 0x1140b180570635 0x20044a4845d052e 0x25bc4ac896d1406) (w 0x145430683de808b 0x11f4154873906ce 0x2a8c32e874108e6 0x1144ba867911c6))))) (q (q (q (q (w 0x2034366876305ba 0x200452389f3082a 0x25644b4896d1406 0x25d2022c6c112de) (w 0x16d422e83d9012e 0x1b040228f0d1032 0x944b6895912de 0x10c0148a031002)) (q (w 0x24d2012c0170012 0x31c52389f30c46 0x17626786da808b 0x5dc23c40659266) (w 0x1941e182a10092 0x29643668a0b060a 0x4c452387e109fa 0x4c20a87ef018e))) (q (q (w 0x133c093404980e6 0xa0c1e18dc70866 0x1ed40878049127a 0x31c09884fd14b2) (w 0x11602284150fde 0x371a024c6ab01e2 0x124022893f1e7e 0x11606384150f6a)) (q (w 0x11478683710ae9 0x11652389f3018e 0x251a024c32b12a1 0x1e649a884d0652) (w 0x28a2032c8af00c9 0x114420d848b08e6 0xd842a881770692 0x1941e181e9184a)))) (q (q (q (w 0x282c050804900f2 0x1f8420a87b50d9a 0x4c5018801148e 0xb9c516803d05ce) (w 0x10c00b8009008a 0xe0c7474045804a 0x5dc1b081b100ea 0x3b3449b80f51e1a)) (q (w 0x22ec4ac896f0d82 0x1f84022896d12d2 0x943668a471416 0x5c2ef80090086) (w 0x38340a1834e8013 0xd4a00bccef0c8e 0x45a012c373057a 0x21c01240438a52))) (q (q (w 0x3ac2c682b511ae 0x24021800b06c6 0xef43178214804b 0x75430981a68087) (w 0x84411b82930136 0x24940218243005e 0x1194129823508b2 0xad2017c009028e)) (q (w 0x3ba4054404382c6 0x10c31c831a808b 0x12631f802f0b1a 0x141402ac0550919) (w 0xe5418d81930092 0x18fc017858d0086 0x2c2431c80668087 0x940178043000a))))))) (q (q (q (q (q (q (w 0xc2404840438c7e 0x259c0ba89608093 0x79c5fa406592be 0x258a03ac3ff1ca6) (w 0x260c183406580ca 0x1e60b1814700a6 0x21f2040ced113bd 0x10c03c409783fa)) (q (w 0xdb4271827280f3 0x10c03c81791c66 0x240a3855702c6 0x371416a40798c7e) (w 0x27e15983cc8137 0x35346cb80a90221 0x4b400c80631482 0x1e427e86e503fe))) (q (q (w 0x2402181470136 0x82c31f809f0d36 0xac1834079875e 0x18fc16a831d0032) (w 0xae021814702c6 0x58c01583af00a5 0x2fea015c1470086 0x14e6a6896b00c6)) (q (w 0x25e47c80971211 0x1b3427e86e500a5 0x6421e80970032 0xf9403c81f50c7e) (w 0x58c0a380430056 0x38ec37c402b875e 0x13f436686e500a6 0x27c34d8d1d0032)))) (q (q (q (w 0x24015820b0086 0x3fc3c740538c7e 0x29040a78d4d1b2e 0x18c27e86e50032) (w 0x87a03cc00900ea 0x1e41338d1d18de 0x51c105802b00a6 0x3aa015c63f0086)) (q (w 0x322447a4043809e 0x2a448188871212 0xac126404f91f2 0x14e04e834c8057) (w 0xaa03cc17f05f5 0x474391402b8e3a 0xac31f802f012f 0x18cc5a681dc805f))) (q (q (w 0x51c23282530086 0x1d5a017c63f005e 0x6bc7714043832e 0x315c3a48063073e) (w 0x26e07380f70d9a 0xcf41a080431d29 0x30f404d8f0c813f 0x42017c02b005e)) (q (w 0x15c429e4011822a 0x26e0aa80d700da 0xbc01280cb8e46 0x9631f80090056) (w 0x94391811d0135 0x96017802b0012 0x1bda017c1550311 0x1d5c7868717098e))))) (q (q (q (q (w 0x1c8c61e8f0d01ce 0xaac096869a8137 0x9404d40d78416 0x262a012c0090056) (w 0x19402f87fd07e2 0x26e0fa83168057 0x3660aa84450e45 0x3cec761845f11a5)) (q (w 0x3767af8edd1d7e 0xfdc0e281db05dd 0xc4c1a2833f1d02 0xb4c43040e3828e) (w 0x3dc19e83850dde 0x80c017831100f2 0xc4c11f80e303aa 0x694131845b042e))) (q (q (w 0xb41b185df0cd6 0x1e60a380250012 0xfd422d866b1699 0x24016846504a6) (w 0x2482071c147004a 0x8044588267011a 0xb408e811f0242 0x1e40a380250012)) (q (w 0x177a016c0e301ee 0x94016808f0cd6 0x92016c0e300f2 0x55408240798116) (w 0x23600480790117 0x2404680cb00f1 0xed418d4079805a 0x3640198024811b)))) (q (q (q (w 0x1e4c2ef40338012 0x940b18033000e 0x1e4a019c02d00f2 0xc6c15b87d300aa) (w 0xb403c803307ea 0x12415c4033804a 0x111c6d14055855e 0x9402a8315063a)) (q (w 0x78a02ac20b005a 0x13d42188bcf01ea 0x50409e80e51736 0x31e4786802b08ee) (w 0x1f840f484fd0f56 0x284032805f148e 0x3714015ca031002 0x38e2ef81f5018e))) (q (q (w 0xc7407182330599 0x1b9402f8065062a 0x7d427e87ab18f2 0x212a071c0250bbe) (w 0x10dc5cd40eb826a 0x8cc015406b80d6 0x1b9402f80651e1a 0xae27e87ab18f2)) (q (w 0x1e4019805501c5 0x4b407540e3805a 0x38c14b83b508b6 0x17c501880100d6) (w 0x82c0b180550bbe 0x31c016807903ea 0x84202ac033004a 0x71422389b904ce)))))) (q (q (q (q (q (w 0xc5c18d831d076a 0x9402a8009024a 0x11a41a8895681c7 0xfd40d781c50772) (w 0xed2077c317063a 0x116a078c1970502 0x3bc12d807f00f6 0x1a4c03580eb01e2)) (q (w 0x38c02c831b052e 0x291c50189f31002 0x1e4019805507ea 0xce01280c7005a) (w 0x4e202ac1250119 0x14ec0f986c50c86 0x24c3a9826d004e 0xed422d82e905da))) (q (q (w 0x19c15782930612 0xcc2ef802f0efe 0x58c10580250012 0x341c382ee804f) (w 0x40c0bc81991a3a 0x2c243c980bf056e 0x58c10580250bbe 0x7140cc8e52801b)) (q (w 0x3d44a8406b8416 0x97c462898b12c2 0x2e6c214864f0c0e 0xbf403a80630d26) (w 0x19c14b82af0526 0x7d41058027001a 0x177c5018801005e 0x1e401280090066)))) (q (q (q (w 0x99c714400d805a 0x15418b831d1372 0xbc016800d0406 0x3601280090066) (w 0x18ac1b4836f19c1 0xc34105802d1d22 0x1242013c009001a 0xaac05e830702ce)) (q (w 0x82c01680250052 0x34186830f02c6 0x22cc6554033804e 0x13cc50f839b1266) (w 0x1eac283836d09e2 0x131c4fc405589fa 0x18ac12f88a31316 0x6c54d40758c0e))) (q (q (w 0x6e27e86e5029e 0x1d43638055131e 0x200401980590142 0x3dc5238a0313e6) (w 0x19dc01280c703ea 0xc34105802d1c02 0x177c0138009001a 0x2cfc5fa4027804a)) (q (w 0x1560a780630067 0x47c155814b012e 0x13f4372800d01ee 0x1d601286cd0ec6) (w 0x128408a8157029d 0xa418382ab00c6 0x3407b802d004a 0xce4234407982c6))))) (q (q (q (q (w 0x52c019407b8306 0x7c03d81150556 0xac0a7801b00c6 0x1d4032807900be) (w 0x13f436686e50ec6 0x31c00681f501ee 0x177c013802d004a 0x1ae447f401b804a)) (q (w 0x24c05c82db0d1e 0x66417588750556 0x18c01981c50296 0x1b343728763029e) (w 0x82c07b877f09fa 0x177c017830d061e 0x9400680090036 0x13f43728054803f))) (q (q (w 0xbc07b86cd0ec6 0x2400f806b001a 0x6e012802d0036 0x3400d812f0625) (w 0xabc1858090803f 0x92c0aa801e804f 0x340048125004e 0xbba015c025005a)) (q (w 0x7140d481db0276 0xcfc1a2802b0cfe 0x13f437280270626 0x494016801b001a) (w 0x942ef8009004a 0x3404b801e804f 0x99c28b8be2803f 0x5427e86e51372)))) (q (q (q (w 0x5600d800d01ee 0xc1c39184a10021 0x34014801500ae 0x4600f802d004a) (w 0x3740cd81d10ead 0x454016833d0682 0x60c189800d0232 0x7c008801502b6)) (q (w 0x291c3f080270036 0xa402b845a8023 0x560128011001a 0x6c07b82ed0911) (w 0x7e0128011001a 0x16c6898b39179d 0x3c3404b80590d26 0x4414b8015003e))) (q (q (w 0x280c3d589f31002 0x3407b84fd148e 0x942ef8027005a 0x4401780368023) (w 0x74a004c0090036 0x2415782b70526 0x34012801b0022 0x10b4147849a8013)) (q (w 0xc7403385751032 0x3612980ed062a 0x233455584770ba1 0x13f463c80190f06) (w 0x441bb82f28023 0x340338a2d0942 0x22b44b3400d84a6 0x60c1aa83391212))))))))) (q (q (q (q (q (q (q (q (w 0x2ec01f8132802b 0x2429781a7090e 0x32c0aa869f0e46 0x94c0b1800d00ce) (w 0xedc68685e4801b 0xe4c04384250b8a 0x34155801b82b2 0x90412980090b16)) (q (w 0x35c0ab400d8012 0x215a00fc3cd08d6 0x200c67a885d06f2 0x5940c1833d01ae) (w 0x1e4c033801f02b6 0x340b18019062a 0xf1c17c401f84a6 0x2124064884c804b))) (q (q (w 0x1c8a013c85d03c2 0x1c5c013402b88d6 0x11540c18dc9098e 0xc74045816502b6) (w 0x3c341298a0303ea 0x209406d83150056 0x3400f8067187a 0x3618d80090482)) (q (w 0x2bfc0d18e271c11 0xafc0ac8393010e 0x7e0a380090556 0x7c15881470091) (w 0x23ea013c20b001a 0xeec11c402b972e 0x5aa016c3c501da 0x441bb8e090b8e)))) (q (q (q (w 0x1d24406802b005a 0x640fa86cd082a 0x176c7044011828e 0x1dac2804033871a) (w 0xdc0228014806f 0x13f437280190066 0x3140a386cd0ec6 0x1a6c0c280270022)) (q (w 0xc2400f820b0562 0x46004800d052e 0x51c184820b06d5 0x51c184820b009a) (w 0x1f40168792802b 0x13f452880190056 0x13a00fc6cd0e92 0x1eac00c8793172e))) (q (q (w 0x7c366874909fa 0x58c1848011002a 0x3414b81f5028e 0x2c24040804e804f) (w 0x5400f8027018a 0xa5c00884fd0f56 0x34184816303ea 0x3640654011828e)) (q (w 0x1b343a481be802b 0x3414b8011187a 0x144a008c0090482 0x41a00fc44308b2) (w 0x9e36687630022 0x10fc0078341093d 0x3400f831708b2 0x338a006c0270022))))) (q (q (q (q (w 0x24013800d0086 0x3600482410022 0x21c2e281bd0849 0x4a2008c1590726) (w 0x3cf42dc8bf500c6 0x1eda013c147063a 0x221c55588fb0a46 0x16dc212402b9212)) (q (w 0xf4458b8b010c92 0x240bc8199091e 0x9c015402d828e 0x162c14f869b08c2) (w 0x6418e820b028e 0x1a7c58b864e804f 0xaac016802708a6 0x340a3858b0022))) (q (q (w 0x2b8435040278012 0xac0738af302e2 0x82c14f869b08c2 0x51c2c58019063a) (w 0x16dc1fc8b16805b 0xce2298eb30c9e 0x5e417985b70645 0x9c01684530066)) (q (w 0xf3400882ab062a 0x162c004829f0d36 0xac4105800d028e 0xa7c34d80110556) (w 0x162c105800d0012 0x34744654011828e 0xb60a3834a804f 0xce484877911e9)))) (q (q (q (w 0xde4b3805d12e9 0x2b8201fc5d70441 0x230c41b87c1151a 0x21f447c404381ce) (w 0xfc1b682c50086 0x141c155860702b2 0x137c16882b10d86 0x6412e80a50d36)) (q (w 0x82c0fa800d0012 0xa5c00881470b16 0xca01fc0670612 0xb400c82971422) (w 0x34013869b0562 0xfc033820b0012 0x1a6a008c1470022 0x8ac12e82ab08c2))) (q (q (w 0x206451684b10106 0x82c2c58011005e 0x460068009028e 0x11ba00fc01f0635) (w 0x144c149820d0c3e 0x34118825308b2 0xc6a013c0110012 0x6cc79e402d8022)) (q (w 0x7c18b84590526 0x24006802d0462 0x2412080270022 0x4628c8cee801b) (w 0x206200fc71d0019 0x44441402784fa 0x45401381830dea 0x2400d82ab023e)))))) (q (q (q (q (q (w 0x3c340a3858b01ee 0x47412588188023 0x107c152401b82aa 0x39c0b4832f098e) (w 0x6e78680f70036 0x141c40187cf19e9 0x5740c1857b0e2e 0x5a40b2815b098e)) (q (w 0x6c04b80e7065e 0x4427e8a030f56 0x7c0aa8f0d187a 0x460a3800d01ee) (w 0x454258822b0555 0x7c0178819145a 0x90400680090022 0x65421740118012))) (q (q (w 0xb61eb811f0242 0x67c0ce834507f9 0x109a019c1150232 0x3041e082870b82) (w 0xfe0918313072e 0x844250823700a5 0xfc0e585bf1a7e 0x9d40168033004e)) (q (w 0x541ec40278012 0x9d4013872302d2 0x7c008800d0012 0x27404f83fc802b) (w 0x46404781d30582 0x1c8c004811d022a 0x5400f8011001a 0xf7406987c2804f)))) (q (q (q (w 0x3dc08a8119070a 0x47c09088b0805b 0x1da407386f518ae 0x3dc01681831106) (w 0x13f43d5801b1e1a 0x7b41a1401b9406 0xc403f8e09145a 0x1c0ac81d31a7e)) (q (w 0x2400a80270036 0x30f40aa8011001a 0xbc5164007803e 0x12c408a81d2802b) (w 0x1c01780151032 0x904008800d003e 0x1e004869d0012 0x2608f8121033d))) (q (q (w 0x1a006c4ab000d 0xd1c32e401189b2 0x7e4001867d0e72 0xfb42288d688007) (w 0x944446871f0376 0x2bf200aca4714fa 0xb0c56386b307e6 0x27d200dc0b70896)) (q (w 0x14fc00d81bb0046 0x13f43728a41029e 0x280c400865d103e 0x203452389f30e82) (w 0x323c501401b882a 0x13ea00fcefb0372 0x2d4c30d8a49061a 0x3448240278ac6))))) (q (q (q (q (w 0xbe07089f4805b 0x1b3450587c50031 0xb941248a188063 0x50c00386cd0e92) (w 0x39c00c40318062 0x229a018c0311482 0x141c371846d0722 0xddc5468783097e)) (q (w 0x134421288fb1556 0x2fac03184571e26 0x13f463c84150f6a 0x18fc7648e390032) (w 0xb4003803102da 0x1dd4536402d8062 0xb40ef80108067 0x38ec2af80068023))) (q (q (w 0x7e4128402d91ea 0xb6018802c807f 0x10e27e8a5100a1 0x33bc264835d09dd) (w 0x20bc23b83a30872 0x10c47c89cd0a1a 0x13f43d5840511fa 0xc4484802d0032)) (q (w 0x38ba021c5e70022 0x166c500886508da 0x10c47d877b07ae 0x6427e87ab18f2) (w 0xc4484863f005a 0x38ec07940438022 0x5a022c8fb0032 0x143423b84cd0872)))) (q (q (q (w 0x11447c89cd047a 0x23f445285a311f6 0x13f43d586e5080a 0x240c4848019120a) (w 0x2a463d8886802f 0x1b343b18043002e 0x444848007120a 0x5e018863f005a)) (q (w 0xea444383390055 0xae48483d7089a 0x23ec015829511f1 0x101448488a50b46) (w 0x2192015c5e70032 0xc0444388f91962 0x64484802b0152 0x10e55589a88057))) (q (q (w 0x2b545d0876b0ef5 0x13f440687ab0086 0x6400b802b082a 0xc40b68909005a) (w 0xe92008c63f0022 0x1a74008401781f6 0xd2414883a68057 0xd52018c0ad021a)) (q (w 0x156c4a940438662 0x2a8a022c00710f6 0x1b94022401b8036 0x116006894109fa) (w 0x126192826b0905 0x239439081c3007d 0x1c841e9403f84d6 0x9ac4d088e505f2))))))) (q (q (q (q (q (q (w 0x17b432e404d8b02 0x84154809904a2 0x239401f87370046 0x13e1048250807f) (w 0x13439280010042 0x613480ad11ca 0x200427e8a59007d 0x1b3439985811406)) (q (w 0x2cc59c402180ee 0x2a6c52080c3016a 0x363201fca031002 0xc52028c0af0162) (w 0x10a418e847b076a 0x7d41338731166a 0x2d4c01383cb0776 0x158c22080071492))) (q (q (w 0x19f433d833480a7 0x39406f80d080ab 0x157c23184fd01ea 0x261c468895706fe) (w 0x19ac03b80531322 0xf32029c5e7000e 0xc8202bcec3076a 0x68c146852b1b66)) (q (w 0xf2c0fa826700ae 0x2d4c013861b0ac6 0x442208053128a 0x1c015866b008a) (w 0xf40028792804f 0x14e23180f704aa 0x149c0fc838313e9 0x10c134826b002a)))) (q (q (q (w 0x1b0444889bf0a7e 0x14c4b4896f12da 0x1dc2c08763002e 0x118c05686cd0e66) (w 0x204c4af40178abe 0x26fc02a80690062 0x4c0e3829705fa 0xf41968551000a)) (q (w 0x200427e8a5105ba 0x1dc2c0855f1406 0x118c07b86cd0e66 0xd1404d82a0800b) (w 0x25bc4b68ae112b2 0x2a143ee8017000a 0x362a002c46301ee 0x1e543e984a30776))) (q (q (w 0x4e3bf84ed0a5a 0x353c42a8149112d 0x2a8a00bc95f0aa6 0x251c2c286cf09d6) (w 0x3d45e1403192a2 0x160420a880d0062 0x1b34399800700ee 0x254466489468063)) (q (w 0x39401289608087 0x23a402180f51dc2 0x19f44d086df0fd6 0x26fc134826b0062) (w 0x2a143ee84fd14b2 0x1b3439980770b02 0x1c2af8463015a 0x4c00b87990142))))) (q (q (q (q (w 0x13f452c8255000a 0x3dc03b8a031002 0x16003863108c6 0x9144fa83830005) (w 0x9a4135853f002a 0x261c4cb89bf0b0a 0x160405680051322 0xb7403b855f08c6)) (q (w 0x1b3439987630c62 0xe0038a031002 0x8c32e867d03f1 0x91418d89f5052e) (w 0x9a4135801503ea 0x26fc07b80ad0a7e 0x1b943668a41029e 0x1614501880109fa))) (q (q (w 0x91c124802e800b 0x24fc0028a190027 0xc49e8939115e 0x1143188011004e) (w 0x2001c02b000e 0x1d8c4bb89bf11c6 0x352000c7330b02 0xf7a00ac0ad06fe)) (q (w 0x11fc1b284950aca 0x1df439b82a91672 0x9a413589a111ca 0x238c3998581137e) (w 0x544a580178ec6 0x200427e8a5905ba 0x1ccc03b85811406 0x157c23180ad0d9a)))) (q (q (q (w 0x149c392804e802b 0x16044df826911ca 0xe0c22540238e66 0x16542c982fd0b5a) (w 0x238c00a83610046 0x118c2c080ad0002 0x18c416e80770abe 0x1ccc3b184fd0dca)) (q (w 0x280c4008baf0d9a 0x1a8a000c5e7000e 0x2ce432e84b90b4e 0x1cdc00b82510552) (w 0x8c472810d008e 0x13f4372814f137e 0x200420a880d0e66 0x1b343b188e31406))) (q (q (w 0x30c00ac03f00a2 0x22bc5ce803f00a2 0x179c000893d1272 0x1aac003863105ba) (w 0x262c01089be8003 0x118c05686cd12ee 0x161400d40178abe 0x1b343998581002a)) (q (w 0x6ec22540158cf2 0x25ec17e8e4b0a7e 0x5c00a85950b26 0x1604056867911c6) (w 0x1d8c03b855f08c6 0x20045d786cd0e66 0x14406140179406 0x2e7400a801b807e)))))) (q (q (q (q (q (w 0x5c49e8939115e 0xac00186ab0002 0x18c400882dd000e 0x116c1134001808a) (w 0x6a001c0070016 0xfaa00bc9571cf2 0x36c3d9401b87b6 0x6c039800d12e2)) (q (w 0xc7a010c0290cd6 0x12ac4b84023801a 0x95c1578090804b 0x4c0024027824a) (w 0xd5c343898d1326 0x1d8c3558027063a 0x9e3668733030e 0x258c08085b51335))) (q (q (w 0x94013800d12a6 0x200403980230142 0xac01080071406 0x401480110002) (w 0x234401b400d8022 0x53c0268a188043 0xfc06f80e50186 0x238c39984fd0dca)) (q (w 0x255a011c6cd0ec6 0x18445940218042 0x255a012c18b031a 0x3a013c4530712) (w 0x115c10985f71e46 0x644044811f078a 0xf5c01c8d810da2 0x6c0148441000e)))) (q (q (q (w 0x25245708d12801f 0x2b8c55e402f92b2 0xbc229830302f6 0xeec0c8815f007a) (w 0x1c5248b530c36 0xbe33580290036 0x25b4018c0c30029 0x84053803d004a)) (q (w 0x200405082dd064e 0x5c00a40379406 0xc40114015929e 0x19e401f8051002a) (w 0xbc01b8025004e 0x6c014800f0142 0x3431882dd000e 0x1eac37284150cd6))) (q (q (w 0xac501880109fa 0xbba007c0110002 0x63c0cd80cf05ea 0x3dc08f80091536) (w 0xe005800308b6 0x4c14b8c6f0625 0x3a4002845d045e 0x25b44b789591292)) (q (w 0x18c4355803d1176 0xa450188010142 0x25642da8948800b 0x14010803d0d82) (w 0x280c40080a10052 0xe5c3148316800b 0x203c1f38543045e 0x192c1b48ba10476))))) (q (q (q (q (w 0x36ac1cc8dad1d66 0xc00284530f9a 0x34015800f0052 0x60008011000e) (w 0xe000882501b2 0x315c07b81051049 0x3c3461e80e702aa 0x1c00087bb00ee)) (q (w 0x10441f784ee800b 0x132c1c0861d19a6 0x424086892b0142 0x108452c87ab1002) (w 0x13f45018c5708ee 0x1dc2c8800503ae 0x30f407380070f76 0x1634e80011e1a))) (q (q (w 0x2092004c7230001 0x75c4f584290156 0x3bec3dd837f0006 0x47868007000a) (w 0x2e4128000800b 0x1b4263801d0aa9 0x13f43d58c7902aa 0x240eb87571e1a)) (q (w 0xc00080050016 0xe76282e48003 0x902002c0010bbd 0x27bc3d240098002) (w 0x604005cbf3120a 0x90441281ef17de 0x4003801913fe 0x1c243ac8032801b)))) (q (q (q (w 0x24da007cb4500ee 0x3c435893515be 0x19cc0fb8ca08023 0x2bdc00780111092) (w 0x186c00c8e3b13fe 0x40038825001a 0x38e403b8002801b 0x9c43ac8a6d0e7e)) (q (w 0x2e0058003942a 0x1d5c223854500dd 0x3a52007c0010e46 0xeac2fc85430516) (w 0x19bc21a8ae5028a 0x186c025856308ea 0x38ec007800b0076 0x1c00680090032))) (q (q (w 0x2e00085df0002 0x21dc4bb80491321 0x29b45078da10372 0x1c243da875900ee) (w 0x124484400d968a 0x3447e88fb10ca 0x29f43ac87b50b02 0x29b45a2870f0e12)) (q (w 0x1c4366400d80ee 0x344e088f48023 0x209400c8e3b000e 0x221a006c0090016) (w 0x4e48480a9181a 0x22ac254817d04dd 0x4c50789ef0372 0x29b4384875906aa)))))))) (q (q (q (q (w 0x1dc5a2800315ee 0x42001c0071c76 0xc47a893d1c76 0x2400680070016) (w 0x31e401a84c28007 0x6e41bf82e50e8e 0x1d5c3dd8e3b1df6 0xc7868723187a)) (q (w 0x177c0038009001a 0x209401640038002 0x18740d689da8017 0x32bc08684130f8e) (w 0x6dc10e83c30a4a 0x2cc0208ee310de 0x296463c87490fba 0x2a144508c5713be))) (q (q (w 0x21fc43c84fd0d9a 0x3c2c8816110e6 0x1d5c3dd8e3b00ee 0xb47868723187a) (w 0x2c00380030002 0x12bc00c4003800a 0x2400085df000e 0x2e30d8ca0800b)) (q (w 0x115c4278adf1099 0x115c650400b8016 0x27fc57b800b1072 0x2e71d80190c36) (w 0x2e8455e8ae30255 0x11d400584530f16 0x2400280850c36 0x400185df000e)))) (q (q (q (w 0x364e080068017 0x177c006824f11f5 0x177c71d80190002 0x23e2008c9ff0002) (w 0x4400688651332 0x4600085df0032 0x4743fd80cd0891 0x2540bf83fb068a)) (q (w 0x23fc1e783b1084a 0x14b469984e3089e 0x1e2c2c687130716 0x2c00884030766) (w 0x1400480030002 0x3405188648027 0x100c00987cd06ee 0x38ec00280090022))) (q (q (w 0xc2ef800b0032 0x3c41240038002 0x2d406140038006 0x24245208a9b0632) (w 0x3445288fd10c6 0xc00380191c76 0x7a001c0010bbe 0x30f478680070012)) (w 0x85df0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h28 h31 h32 h55 h59 h60 h61 h76 h79 h95 h96 h97 h107 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2536570 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1039,(R u98 Z1948 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z333,Z3941,Z333,Z333⟩,Z1211,Z2088,(R u60 Z2977 60)⟩,⟨⟨Z624,Z4044,Z624,Z624⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3437⟩,⟨⟨(R (R Z825 u76 76) u79 79),Z4146,(R (R Z825 u76 76) u79 79),(R (R Z825 u76 76) u79 79)⟩,Z1764,(R Z2487 u128 128),Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R Z2007 u119 119),Z2787⟩,⟨⟨Z403,Z3981,Z403,Z403⟩,Z1247,(R u34 Z2137 34),(R u60 Z3085 60)⟩,⟨⟨Z664,(R Z4081 u107 107),Z664,Z664⟩,(R u32 Z1502 32),Z2344,Z3498⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R u98 (R u82 Z2587 82) 98),Z3722⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3900,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),Z2031,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4005,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,(R Z2193 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z729 15),Z4110,(R u15 Z729 15),(R u15 Z729 15)⟩,Z1534,Z2370,Z3574⟩,⟨Z940,Z1860,Z2636,Z3764⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3921 u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2055,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z528,Z4025,Z528,Z528⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u60 Z2242 60),Z3333⟩,⟨⟨(R u32 (R u15 Z783 15) 32),Z4128,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,(R u34 (R u1 Z1669 1) 34),Z2435,Z3618⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),(R Z2695 u124 124),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,Z1965,Z2755⟩,⟨⟨(R Z347 u79 79),Z3945,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1218,Z2109,Z2997⟩,⟨⟨(R u15 Z631 15),Z4049,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1478,Z2330,Z3460⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4152,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1769,Z2512,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1087 18),Z2011,Z2799⟩,⟨⟨(R u1 Z411 1),Z3985,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u98 Z2152 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z674,Z4091,Z674,Z674⟩,Z1507,Z2356,Z3536⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2604,Z3737⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3906,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1135,Z2040,Z2904⟩,⟨⟨(R Z484 u2 2),Z4009,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1306 18),Z2224,(R Z3228 u125 125)⟩,⟨⟨(R u15 Z742 15),(R Z4115 u107 107),(R u15 Z742 15),(R u15 Z742 15)⟩,Z1546,Z2377,Z3579⟩,⟨Z950,Z1872,(R u60 Z2652 60),Z3774⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z3926 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u32 Z1184 32),Z2060,Z2946⟩,⟨⟨Z532,Z4029,Z532,Z532⟩,(R u123 Z1371 123),Z2281,Z3341⟩,⟨⟨(R u32 (R u15 Z787 15) 32),Z4133,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,(R u98 Z1735 98),(R Z2456 u64 64),Z3633⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z2706,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3860,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,(R Z1983 u55 55),Z2767⟩,⟨⟨Z374,Z3952,Z374,Z374⟩,(R Z1232 u96 96),Z2117,(R Z3012 u124 124)⟩,⟨⟨Z638,Z4056,Z638,Z638⟩,(R Z1494 u95 95),Z2335,Z3465⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4157,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1782,(R Z2539 u97 97),Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z2017,Z2859⟩,⟨⟨(R u1 Z421 1),Z3994,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z717,Z4101,Z717,Z717⟩,(R u32 Z1512 32),Z2361,Z3542⟩,⟨Z922,(R u98 Z1827 98),(R (R Z2619 u55 55) u59 59),Z3749⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3910,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),Z2044,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4015,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1323 82),Z2230,Z3318⟩,⟨⟨(R (R u15 Z749 15) u31 31),(R Z4119 u107 107),(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u63 Z2390 63),Z3595⟩,⟨Z962,Z1880,(R u60 Z2664 60),Z3791⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z3931 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1191 32),Z2067,(R u123 Z2954 123)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z4034,(R (R (R Z563 u76 76) u79 79) u107 107),(R (R (R Z563 u76 76) u79 79) u107 107)⟩,(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z2299 u61 61),Z3392⟩,⟨⟨(R u32 Z791 32),Z4137,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u98 Z1740 98),Z2472,Z3641⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R (R Z2722 u55 55) u61 61),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1069,Z1991,Z2779⟩,⟨⟨Z399,Z3956,Z399,Z399⟩,Z1236,(R u34 Z2128 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z652,Z4060,Z652,Z652⟩,(R Z1498 u125 125),Z2339,Z3491⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4162,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R Z1796 u97 97) u107 107),(R u34 (R u18 Z2561 18) 34),Z3716⟩⟩,⟨⟨⟨Z139,(R Z3895 u76 76),Z139,Z139⟩,(R u82 Z1114 82),Z2025,Z2878⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1274,Z2174,Z3220⟩,⟨⟨Z722,Z4106,Z722,Z722⟩,(R u32 Z1516 32),Z2365,Z3559⟩,⟨Z935,(R u98 Z1839 98),(R u123 Z2629 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3914,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z2051,Z2922⟩,⟨⟨(R u15 Z519 15),Z4020,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u82 Z1332 82),Z2236,Z3324⟩,⟨⟨(R u15 Z779 15),Z4124,(R u15 Z779 15),(R u15 Z779 15)⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u63 (R u15 Z2398 15) 63),Z3614⟩,⟨Z970,Z1893,Z2680,Z3800⟩⟩,⟨⟨⟨Z323,(R Z3935 u76 76),Z323,Z323⟩,(R u32 Z1199 32),Z2077,(R u60 Z2966 60)⟩,⟨⟨(R u15 Z619 15),Z4040,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1452,Z2309,Z3417⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,Z1751,(R Z2483 u111 111),Z3661⟩,⟨Z1027,(R u98 Z1937 98),Z2733,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3839,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R u98 Z1950 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z336,Z3942,Z336,Z336⟩,Z1212,Z2089,(R u60 Z2978 60)⟩,⟨⟨Z626,Z4045,Z626,Z626⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3439⟩,⟨⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z4147,(R (R (R Z826 u76 76) u79 79) u96 96),(R (R (R Z826 u76 76) u79 79) u96 96)⟩,Z1765,Z2488,Z3683⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z2788⟩,⟨⟨Z404,Z3982,Z404,Z404⟩,Z1248,(R u98 Z2145 98),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R Z665 u79 79),Z4083,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u32 Z1503 32),Z2345,Z3505⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2594,Z3724⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3901,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,Z2033,Z2897⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R Z2195 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z735 15),Z4111,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1535,Z2371,Z3575⟩,⟨Z941,Z1866,(R u123 Z2640 123),Z3765⟩⟩,⟨⟨⟨Z300,(R Z3922 u76 76),Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),Z2056,(R u123 Z2940 123)⟩,⟨⟨(R u15 Z529 15),Z4026,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3335⟩,⟨⟨(R u15 Z784 15),Z4129,(R u15 Z784 15),(R u15 Z784 15)⟩,(R u34 Z1719 34),Z2446,Z3619⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),(R Z2697 u124 124),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,Z1971,Z2757⟩,⟨⟨(R Z348 u79 79),Z3949,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1224,(R (R Z2112 u97 97) u107 107),Z2998⟩,⟨⟨(R u15 Z632 15),Z4053,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1479,Z2331,Z3462⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4153,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1770,Z2513,Z3690⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2013,Z2802⟩,⟨⟨(R u1 Z414 1),Z3986,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1259,(R u98 Z2154 98),Z3177⟩,⟨⟨Z700,Z4093,Z700,Z700⟩,Z1508,Z2357,Z3538⟩,⟨(R u82 Z914 82),(R u34 Z1814 34),Z2610,Z3739⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3907 u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1151 u31 31) u55 55),Z2041,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z495,Z4010,Z495,Z495⟩,(R u82 Z1316 82),(R u60 Z2226 60),(R Z3229 u128 128)⟩,⟨⟨(R (R u15 Z745 15) u31 31),(R Z4116 u107 107),(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,(R Z1547 u96 96),Z2380,Z3589⟩,⟨Z951,Z1874,Z2653,Z3784⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z3928 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1187 32),Z2063,Z2948⟩,⟨⟨Z536,Z4030,Z536,Z536⟩,(R u123 Z1376 123),Z2283,Z3359⟩,⟨⟨Z788,Z4134,Z788,Z788⟩,(R u98 Z1736 98),(R Z2458 u64 64),Z3635⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),Z2707,Z3817⟩⟩⟩,⟨⟨⟨⟨Z88,Z3861,Z88,Z88⟩,Z1063,(R Z1984 u55 55),Z2768⟩,⟨⟨Z378,Z3953,Z378,Z378⟩,(R Z1233 u96 96),(R u34 Z2119 34),(R Z3013 u124 124)⟩,⟨⟨Z643,Z4057,Z643,Z643⟩,(R (R Z1495 u95 95) u125 125),Z2336,Z3467⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4158,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1791,(R u34 (R u18 Z2551 18) 34),Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1108 82),Z2019,Z2871⟩,⟨⟨(R u1 Z423 1),(R Z3995 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,(R u98 Z2163 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z719,(R Z4103 u107 107),Z719,Z719⟩,(R u32 Z1513 32),Z2362,Z3543⟩,⟨Z924,(R u98 Z1828 98),(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3911,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1156,Z2045,Z2912⟩,⟨⟨Z515,Z4016,Z515,Z515⟩,(R u82 Z1325 82),(R u60 Z2231 60),Z3319⟩,⟨⟨(R (R u15 Z750 15) u31 31),(R Z4120 u107 107),(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 (R u15 Z2392 15) 63),Z3596⟩,⟨Z964,Z1881,(R u60 Z2665 60),Z3793⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z3932 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1192,Z2070,Z2958⟩,⟨⟨(R Z588 u28 28),Z4036,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z2300 u61 61),Z3395⟩,⟨⟨Z792,Z4138,Z792,Z792⟩,(R u98 Z1742 98),Z2476,Z3642⟩,⟨Z1021,(R u34 Z1922 34),(R (R Z2724 u55 55) u61 61),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1070,Z1997,Z2781⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,Z1239,(R u34 Z2131 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z653,Z4061,Z653,Z653⟩,(R (R Z1499 u95 95) u125 125),Z2341,Z3493⟩,⟨⟨(R u82 Z901 82),Z4164,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1799,(R u98 (R u82 Z2577 82) 98),Z3718⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3896,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1115 82),Z2026,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),Z3999,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1280,Z2179,Z3221⟩,⟨⟨Z723,Z4107,Z723,Z723⟩,Z1525,Z2367,Z3560⟩,⟨Z936,Z1852,Z2630,Z3761⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),Z2052,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,Z1337,(R u60 Z2239 60),Z3325⟩,⟨⟨(R u32 (R u15 Z780 15) 32),Z4125,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2399 63),Z3615⟩,⟨(R u18 Z971 18),Z1894,Z2683,Z3801⟩⟩,⟨⟨⟨Z329,(R Z3936 u76 76),Z329,Z329⟩,(R u32 Z1200 32),Z2080,(R u60 Z2968 60)⟩,⟨⟨(R u15 Z620 15),Z4041,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1453,Z2311,Z3422⟩,⟨⟨(R u32 Z796 32),Z4143,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1752,(R (R Z2484 u111 111) u128 128),Z3665⟩,⟨Z1032,(R u98 Z1938 98),Z2736,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,Z1958,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z342,Z3943,Z342,Z342⟩,Z1214,Z2096,(R u60 Z2981 60)⟩,⟨⟨Z628,Z4046,Z628,Z628⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3445⟩,⟨⟨Z830,Z4148,Z830,Z830⟩,Z1766,Z2499,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z2793⟩,⟨⟨Z405,Z3983,Z405,Z405⟩,Z1251,(R u98 Z2148 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R Z666 u79 79),Z4085,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u32 Z1504 32),Z2351,Z3517⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),Z2597,Z3733⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3902,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,Z2034,Z2898⟩,⟨⟨(R u65 Z452 65),Z4007,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R Z2196 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u15 Z737 15),Z4113,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1536,Z2374,Z3577⟩,⟨Z948,Z1867,(R Z2643 u119 119),Z3769⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z3923 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1181 u95 95) u119 119),Z2057,(R u123 Z2941 123)⟩,⟨⟨(R u15 Z530 15),Z4027,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2276,Z3337⟩,⟨⟨(R u32 (R u15 Z785 15) 32),Z4130,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,(R u34 Z1723 34),Z2448,Z3620⟩,⟨(R u82 Z999 82),(R Z1904 u97 97),(R Z2699 u124 124),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R Z1979 u55 55),Z2761⟩,⟨⟨Z353,(R Z3950 u107 107),Z353,Z353⟩,Z1227,(R (R Z2114 u97 97) u107 107),Z3001⟩,⟨⟨(R u15 Z633 15),(R Z4054 u107 107),(R u15 Z633 15),(R u15 Z633 15)⟩,Z1481,Z2332,Z3463⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4154,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1778,(R Z2537 u97 97),Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2014,Z2804⟩,⟨⟨(R u1 Z417 1),Z3991,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1260,(R u98 Z2157 98),Z3194⟩,⟨⟨Z701,Z4095,Z701,Z701⟩,Z1509,Z2358,Z3539⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),(R (R Z2615 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3908,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),Z2042,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4011,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u82 Z1319 82),Z2228,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R u15 Z747 15) u31 31),(R Z4117 u107 107),(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,(R Z1552 u96 96),(R u63 Z2385 63),Z3591⟩,⟨Z960,Z1875,(R u60 Z2655 60),Z3787⟩⟩,⟨⟨⟨Z310,(R (R Z3929 u76 76) u107 107),Z310,Z310⟩,Z1189,Z2064,(R u123 Z2952 123)⟩,⟨⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z4031,(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,(R u123 Z1382 123),Z2285,Z3382⟩,⟨⟨(R u32 Z789 32),Z4135,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u98 Z1737 98),(R Z2459 u64 64),Z3637⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z2719,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,Z1985,Z2776⟩,⟨⟨Z387,Z3954,Z387,Z387⟩,(R Z1234 u96 96),(R u34 Z2122 34),(R Z3015 u124 124)⟩,⟨⟨Z650,Z4058,Z650,Z650⟩,(R (R Z1496 u95 95) u125 125),Z2337,Z3488⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4159,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R (R Z1794 u97 97) u107 107),(R u34 (R u18 Z2557 18) 34),Z3704⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2020,Z2872⟩,⟨⟨(R u1 Z424 1),(R Z3996 u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1271,Z2166,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z720,Z4104,Z720,Z720⟩,(R u32 Z1514 32),Z2363,Z3546⟩,⟨Z926,(R u98 Z1836 98),Z2624,Z3758⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3912,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1158,Z2046,Z2920⟩,⟨⟨(R u15 Z517 15),Z4017,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1329 82),(R u60 Z2233 60),Z3321⟩,⟨⟨Z777,(R Z4121 u107 107),Z777,Z777⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u63 Z2394 63),Z3602⟩,⟨Z966,Z1886,Z2670,Z3794⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z3933 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1196 32),Z2074,(R Z2963 u125 125)⟩,⟨⟨(R Z590 u28 28),Z4038,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z2302 u61 61),Z3397⟩,⟨⟨(R u32 Z793 32),Z4140,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2479,Z3644⟩,⟨Z1023,(R u98 Z1932 98),(R (R Z2726 u55 55) u61 61),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1072,(R (R Z2005 u111 111) u119 119),Z2782⟩,⟨⟨Z401,Z3958,Z401,Z401⟩,Z1242,(R u34 Z2134 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z654,Z4062,Z654,Z654⟩,Z1500,Z2342,Z3495⟩,⟨⟨(R u82 Z902 82),Z4166,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u34 Z1800 34),(R u98 (R u82 Z2583 82) 98),Z3719⟩⟩,⟨⟨⟨Z194,Z3898,Z194,Z194⟩,(R u82 Z1119 82),Z2028,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4000,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,Z2185,Z3222⟩,⟨⟨(R u15 Z725 15),Z4108,(R u15 Z725 15),(R u15 Z725 15)⟩,Z1532,Z2368,Z3561⟩,⟨Z937,Z1854,(R u123 Z2634 123),Z3762⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,(R (R Z1177 u95 95) u119 119),Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z524 15),(R Z4023 u107 107),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1341,(R u60 Z2240 60),Z3327⟩,⟨⟨(R u15 Z781 15),Z4126,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u34 (R u1 Z1666 1) 34),(R u63 (R u15 Z2401 15) 63),Z3616⟩,⟨(R u18 Z982 18),Z1898,Z2692,Z3803⟩⟩,⟨⟨⟨Z330,(R Z3937 u76 76),Z330,Z330⟩,(R u32 Z1202 32),Z2083,(R u60 Z2969 60)⟩,⟨⟨(R u15 Z621 15),Z4042,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1455,Z2320,Z3424⟩,⟨⟨Z818,Z4144,Z818,Z818⟩,Z1754,(R (R Z2485 u111 111) u128 128),Z3668⟩,⟨Z1037,(R u98 Z1942 98),Z2745,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,Z1962,Z2753⟩,⟨⟨Z345,Z3944,Z345,Z345⟩,Z1215,Z2097,Z2990⟩,⟨⟨(R u15 Z630 15),Z4047,(R u15 Z630 15),(R u15 Z630 15)⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3447⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4151,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1768,Z2511,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),Z2794⟩,⟨⟨Z406,Z3984,Z406,Z406⟩,Z1254,(R u98 Z2151 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,Z1506,Z2354,Z3524⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),Z2598,Z3735⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3904,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2039,Z2901⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,(R u18 Z1305 18),Z2223,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u15 Z739 15),(R Z4114 u107 107),(R u15 Z739 15),(R u15 Z739 15)⟩,Z1545,Z2375,Z3578⟩,⟨Z949,Z1868,Z2647,Z3773⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z3924 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1182,Z2059,(R u123 Z2942 123)⟩,⟨⟨(R u15 Z531 15),Z4028,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1367 u31 31) u59 59),Z2277,Z3339⟩,⟨⟨(R u15 Z786 15),Z4132,(R u15 Z786 15),(R u15 Z786 15)⟩,(R u34 (R Z1729 u2 2) 34),Z2450,Z3632⟩,⟨(R u82 Z1000 82),Z1905,Z2700,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R Z1982 u55 55),Z2762⟩,⟨⟨Z363,Z3951,Z363,Z363⟩,(R Z1229 u96 96),(R (R Z2116 u97 97) u107 107),Z3010⟩,⟨⟨(R u15 Z634 15),Z4055,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1490,Z2333,Z3464⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4155,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1779,(R Z2538 u97 97),Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2016,Z2805⟩,⟨⟨(R u1 Z420 1),Z3993,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1262,(R u98 Z2158 98),Z3195⟩,⟨⟨Z713,Z4097,Z713,Z713⟩,Z1510,Z2359,Z3540⟩,⟨Z917,(R u98 Z1826 98),(R (R Z2616 u55 55) u59 59),Z3745⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3909,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),Z2043,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,(R u82 Z1322 82),(R u60 Z2229 60),Z3317⟩,⟨⟨(R (R u15 Z748 15) u31 31),(R Z4118 u107 107),(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,(R u32 Z1620 32),(R u63 Z2388 63),Z3593⟩,⟨Z961,Z1877,(R u60 Z2656 60),Z3789⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z3930 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1190 32),Z2065,(R u123 Z2953 123)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z4033,(R (R (R Z561 u76 76) u79 79) u107 107),(R (R (R Z561 u76 76) u79 79) u107 107)⟩,(R Z1388 u95 95),(R Z2297 u61 61),Z3385⟩,⟨⟨Z790,Z4136,Z790,Z790⟩,(R u98 Z1739 98),(R Z2460 u64 64),Z3639⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R (R Z2721 u55 55) u61 61),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1065,Z1988,Z2778⟩,⟨⟨Z395,Z3955,Z395,Z395⟩,Z1235,(R u34 Z2125 34),(R Z3017 u124 124)⟩,⟨⟨Z651,Z4059,Z651,Z651⟩,(R (R Z1497 u95 95) u125 125),Z2338,Z3489⟩,⟨⟨(R u18 Z890 18),Z4161,(R u18 Z890 18),(R u18 Z890 18)⟩,(R Z1795 u97 97),(R u34 (R u18 Z2560 18) 34),Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),Z2021,Z2875⟩,⟨⟨(R u1 Z426 1),Z3997,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,Z2172,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z721,Z4105,Z721,Z721⟩,(R u32 Z1515 32),Z2364,Z3553⟩,⟨Z934,(R u98 Z1837 98),(R u123 Z2628 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3913,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,Z2047,Z2921⟩,⟨⟨(R u15 Z518 15),Z4018,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1331 82),(R u60 Z2235 60),Z3323⟩,⟨⟨(R u15 Z778 15),(R Z4123 u107 107),(R u15 Z778 15),(R u15 Z778 15)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2396 63),Z3613⟩,⟨Z967,Z1892,Z2679,Z3799⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z3934 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u32 Z1197 32),Z2076,Z2965⟩,⟨⟨Z618,(R Z4039 u107 107),Z618,Z618⟩,Z1447,Z2307,Z3412⟩,⟨⟨(R u32 Z794 32),Z4141,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1746,(R (R Z2482 u111 111) u128 128),Z3651⟩,⟨Z1025,(R u98 Z1936 98),Z2732,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1074,(R Z2006 u111 111),Z2783⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,Z1245,(R u34 Z2135 34),(R (R u123 (R Z3068 u107 107) 123) u124 124)⟩,⟨⟨Z663,Z4064,Z663,Z663⟩,(R u32 Z1501 32),Z2343,Z3496⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R u98 (R u82 Z2586 82) 98),Z3721⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3899,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1120 82),Z2029,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,(R Z2191 u59 59),Z3223⟩,⟨⟨(R u15 Z726 15),Z4109,(R u15 Z726 15),(R u15 Z726 15)⟩,Z1533,Z2369,Z3572⟩,⟨Z938,Z1855,(R u123 Z2635 123),Z3763⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3918 u76 76),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1178 u119 119),Z2054,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z525 15),Z4024,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1362 u28 28) u31 31),Z2241,Z3328⟩,⟨⟨(R u15 Z782 15),Z4127,(R u15 Z782 15),(R u15 Z782 15)⟩,(R u34 (R u1 Z1668 1) 34),(R u63 (R u15 Z2402 15) 63),Z3617⟩,⟨(R u18 Z983 18),(R Z1900 u97 97),(R Z2694 u124 124),Z3805⟩⟩,⟨⟨⟨Z332,(R Z3939 u76 76),Z332,Z332⟩,Z1205,Z2086,Z2971⟩,⟨⟨(R u15 Z622 15),Z4043,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1464,(R (R Z2323 u111 111) u125 125),Z3432⟩,⟨⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z4145,(R (R (R Z824 u76 76) u79 79) u96 96),(R (R (R Z824 u76 76) u79 79) u96 96)⟩,Z1763,(R (R Z2486 u111 111) u128 128),Z3670⟩,⟨Z1038,(R u98 Z1943 98),(R (R Z2747 u119 119) u125 125),Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
