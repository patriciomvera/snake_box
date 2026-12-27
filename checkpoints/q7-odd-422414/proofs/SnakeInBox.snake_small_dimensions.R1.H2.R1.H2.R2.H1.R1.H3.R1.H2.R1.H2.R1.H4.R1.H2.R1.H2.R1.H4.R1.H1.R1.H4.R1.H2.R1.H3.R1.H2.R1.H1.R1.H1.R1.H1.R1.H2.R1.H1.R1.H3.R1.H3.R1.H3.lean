import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2545692 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885450816) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524526737) (lf 63227757748243) (lf 3129438)) (node (lf 7600842263877932630150) (lf 35737953542169) (lf 1810525) (lf 3440975)) (node (lf 14832607389) (lf 9298010295745849426076) (lf 15503777959) (lf 3219847)) (node (lf 15637749897) (lf 99740291233316286277107722) (lf 1666395641519816786) (lf 11677319203))) (node (node (node (lf 13355786375) (lf 15704342595) (lf 13355786375) (lf 13355786375)) (lf 133602945179827) (lf 1089990970954113170) (lf 3211535)) (node (lf 14161207443) (lf 1116998273120764072) (lf 139103053766813) (lf 3408225)) (node (lf 1400995) (lf 630857) (lf 59930565173291) (lf 10939924496)) (node (lf 129205167055019) (lf 7315497035) (lf 68727329415253) (lf 15436374118))) (node (node (node (lf 2885902347) (lf 126458199326806) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 12617996332616565440534) (lf 3506479)) (node (lf 14429642887) (lf 103366643761306) (lf 23623073872) (lf 3359083)) (node (lf 56628540153895) (lf 98531217785703672605851654) (lf 1062978719843958954) (lf 286744)) (node (lf 15906218155) (lf 43435743043599) (lf 9298276040562678857908) (lf 11677769774))) (node (node (node (lf 25839664226315) (lf 16241279077) (lf 25839664226315) (lf 25839664226315)) (lf 101717107859607) (lf 51133398212635) (lf 3408193)) (node (lf 120407060603019) (lf 68723839311901) (lf 1908965) (lf 3359091)) (node (lf 8486285992611741450374) (lf 7047094345) (lf 1925295) (lf 10940022812)) (node (lf 11745452199) (lf 5436465225) (lf 1121530463204868280) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 106114751733905) (lf 120410953392339) (lf 3227907)) (node (lf 14026940553) (lf 66524816023577) (lf 6241869853) (lf 3342675)) (node (lf 1237135) (lf 1441187618913452080) (lf 7047274569) (lf 3506557)) (node (lf 58827026571307) (lf 120410282221707) (lf 134706483716275) (lf 12482723875))) (node (node (node (lf 11208417415) (lf 117661569302606) (lf 11208417415) (lf 11208417415)) (lf 133603213631667) (lf 14564368595) (lf 3178789)) (node (lf 7748434236364146507923) (lf 32439015923739) (lf 1135028616360984732) (lf 3514795)) (node (lf 1384611) (lf 1745097) (lf 1630362445917470762) (lf 105562780467216)) (node (lf 8633859947400709554314) (lf 7315628109) (lf 112434676543674628493180980) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 16443187381) (lf 118211661586583) (lf 3424567)) (node (lf 1269787) (lf 35738222026805) (lf 106994141352965631956762658) (lf 3506539)) (node (lf 56628540137479) (lf 118210990497927) (lf 7315742765) (lf 12482723864)) (node (lf 15906349229) (lf 12322848423038629232654) (lf 1693419988130267192) (lf 133052584837166))) (node (node (node (lf 9731956875) (lf 16913309820) (lf 9731956875) (lf 9731956875)) (lf 101167352135830) (lf 12765570287955624935450) (lf 3522881)) (node (lf 12550627467) (lf 139101174472891) (lf 57731273482279) (lf 3506547)) (node (lf 3288670247) (lf 14564335817) (lf 128658297176238) (lf 105563585773596)) (node (lf 35737416622125) (lf 663629) (lf 1711436585663037532) (lf 105565599039546)))) (node (node (node (node (lf 1105927) (lf 133053792796736) (lf 1105927) (lf 1105927)) (lf 32439284441139) (lf 133605361377491) (lf 3350935)) (node (lf 3422773267) (lf 136902151184567) (lf 8389369933) (lf 3490135)) (node (lf 1581213) (lf 12953559225) (lf 136904835915977) (lf 3408255)) (node (lf 58827026554891) (lf 129206509461643) (lf 134156727894194) (lf 1335363))) (node (node (node (lf 92918464454791) (lf 126457662455886) (lf 92918464454791) (lf 92918464454791)) (lf 8929043885775664726162) (lf 16443449557) (lf 3326245)) (node (lf 1237015) (lf 1414162721943142426) (lf 6376087639) (lf 3342691)) (node (lf 1482921) (lf 1876181) (lf 15906726091) (lf 119856431841296)) (node (lf 3288703019) (lf 15906513101) (lf 136905641320629) (lf 16912769148))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 1499191) (lf 118761685827734) (lf 3359035)) (node (lf 50031738707979) (lf 33539064504349) (lf 1089997568963535010) (lf 3285391)) (node (lf 96218610196615) (lf 127008023044231) (lf 110016824868412175078228012) (lf 14362001432)) (node (lf 25841409253391) (lf 113813078204559) (lf 136905641238713) (lf 105565330604086))) (node (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 1515577) (lf 121510733373595) (lf 3293509)) (node (lf 120409073868939) (lf 139100906021037) (lf 1612345848116068390) (lf 3342709)) (node (lf 11879653543) (lf 14564270217) (lf 7047094321) (lf 119857237147676)) (node (lf 35737416622097) (lf 114912858284177) (lf 139104664395965) (lf 119859250413626)))) (node (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 63225878470707) (lf 1089990970954121427) (lf 3514795)) (node (lf 12013707411) (lf 864792845495992488) (lf 139103053766869) (lf 3473755)) (node (lf 352291) (lf 581699) (lf 1117020816129425608) (lf 3539327)) (node (lf 102816082665643) (lf 1053962173263995018) (lf 2007157) (lf 14362632278))) (node (node (node (lf 1138699) (lf 138552290541646) (lf 1138699) (lf 1138699)) (lf 7852171315) (lf 1761367) (lf 3359023)) (node (lf 12282159251) (lf 102816351084699) (lf 193520355475536) (lf 3457383)) (node (lf 1876149) (lf 56629748359175) (lf 15772442827) (lf 133050571571216)) (node (lf 7315365933) (lf 15906480269) (lf 139104933028021) (lf 11677491246))) (node (node (node (lf 86321394720907) (lf 15435874405) (lf 86321394720907) (lf 86321394720907)) (lf 1396146674501730326) (lf 119311374647496) (lf 3506491)) (node (lf 12550643867) (lf 68723570860061) (lf 860261) (lf 3457393)) (node (lf 127005875364007) (lf 1035945575462789254) (lf 1067481769849749676) (lf 15704342552)) (node (lf 1360112928808026126) (lf 1712209) (lf 136905574121656) (lf 119858981978166))) (node (node (node (lf 13892706443) (lf 136355683172466) (lf 13892706443) (lf 13892706443)) (lf 35737953558553) (lf 120960977617050) (lf 3162443)) (node (lf 10478164998020038606860) (lf 139101174472861) (lf 15638257863) (lf 3424633)) (node (lf 11879653513) (lf 58829979623499) (lf 202317119488048) (lf 128653330300956)) (node (lf 3288702993) (lf 63227757764691) (lf 139104597278908) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 113262583201856) (lf 1138823) (lf 1138823)) (lf 106114751783081) (lf 63228026183699) (lf 3162371)) (node (lf 1187857) (lf 66524816023605) (lf 6241869909) (lf 3457359)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 3375485)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 1666395641519816754) (lf 11678277678))) (node (node (node (lf 10134610055) (lf 16241279043) (lf 10134610055) (lf 10134610055)) (lf 102816485367955) (lf 6241820755) (lf 3244303)) (node (lf 12013756563) (lf 1531963) (lf 139103053717661) (lf 3440993)) (node (lf 1466531) (lf 696397) (lf 59930564976683) (lf 95667175669776)) (node (lf 129205167022219) (lf 6241787981) (lf 68727329415221) (lf 15704342563))) (node (node (node (lf 5033385995) (lf 128657222615126) (lf 5033385995) (lf 5033385995)) (lf 12685058227) (lf 119311441748167) (lf 3522863)) (node (lf 14429905047) (lf 846779546229620890) (lf 1859683) (lf 3391851)) (node (lf 30239724199943) (lf 118211393167559) (lf 1941613) (lf 1335320)) (node (lf 12685025453) (lf 12322848423588720623686) (lf 2039929) (lf 15369355310))) (node (node (node (lf 25839664226311) (lf 16242221170) (lf 25839664226311) (lf 25839664226311)) (lf 100617327796375) (lf 50033349713947) (lf 3440961)) (node (lf 120409073885339) (lf 106115557187765) (lf 1941733) (lf 3391859)) (node (lf 8486322021408760414342) (lf 14027399367) (lf 1892559) (lf 95667980976156)) (node (lf 11745452175) (lf 663631) (lf 2072701) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 864788446912544936) (lf 133605092925651) (lf 3260675)) (node (lf 7674638247921714299016) (lf 106115288719541) (lf 68725718605853) (lf 3359063)) (node (lf 10403111055) (lf 175926223011896) (lf 7047274537) (lf 3539325)) (node (lf 58827831877675) (lf 129206375243915) (lf 134706483585203) (lf 12483584058))) (node (node (node (lf 13355901063) (lf 119860592590926) (lf 13355901063) (lf 13355901063)) (lf 133602945163411) (lf 14832804051) (lf 3227941)) (node (lf 116558702747794) (lf 1414163272303001642) (lf 778331) (lf 3539297)) (node (lf 1417379) (lf 1876169) (lf 1630362445917274154) (lf 9664225296)) (node (lf 8633913990596238000266) (lf 14832738507) (lf 112434676557187076642734132) (lf 16643981347))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 12685058197) (lf 118761685926086) (lf 3473719)) (node (lf 32437539397651) (lf 35738222026797) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 68726792478765) (lf 12885426200)) (node (lf 15906218125) (lf 14027448523) (lf 206716307144760) (lf 136351119769646))) (node (node (node (lf 113809185431691) (lf 128658296356966) (lf 113809185431691) (lf 113809185431691)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3547567)) (node (lf 14698111115) (lf 103916399665309) (lf 57731273252903) (lf 3539315)) (node (lf 3825541159) (lf 15638077641) (lf 7315726417) (lf 10469531676)) (node (lf 3288719405) (lf 663625) (lf 1711436585663037500) (lf 12482797626)))) (node (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 63225610018867) (lf 120410953375891) (lf 3416479)) (node (lf 5570256915) (lf 136901614297257) (lf 6241755165) (lf 3539287)) (node (lf 1581201) (lf 12953559217) (lf 136904835915945) (lf 3441023)) (node (lf 58827831861259) (lf 129207314768011) (lf 134156727763122) (lf 13825064995))) (node (node (node (lf 92368641532038) (lf 128656685744206) (lf 92368641532038) (lf 92368641532038)) (lf 8929061900174174208146) (lf 14564368533) (lf 3162407)) (node (lf 30238247673875) (lf 103916399648939) (lf 6376087631) (lf 3359079)) (node (lf 1876137) (lf 125358554317000) (lf 15906726059) (lf 9664503824)) (node (lf 4094009387) (lf 14027432077) (lf 139104664576213) (lf 100067235512366))) (node (node (node (lf 13624500363) (lf 133055537627226) (lf 13624500363) (lf 13624500363)) (lf 31339772796967) (lf 118211594469526) (lf 3391803)) (node (lf 10404368996933625331722) (lf 68723570860085) (lf 1089999767986790562) (lf 3375473)) (node (lf 100616656707719) (lf 1035945575865450695) (lf 139104127639757) (lf 14630469656)) (node (lf 1360113478899417126) (lf 13893197967) (lf 136905641107641) (lf 12214362166))) (node (node (node (lf 11745239183) (lf 133056611369066) (lf 11745239183) (lf 11745239183)) (lf 35737953558581) (lf 120410684874907) (lf 3342661)) (node (lf 8043618171440365453450) (lf 139100906021021) (lf 1612345298024710182) (lf 3252619)) (node (lf 12416524455) (lf 15638012041) (lf 202317388120144) (lf 10469810204)) (node (lf 4362477615) (lf 114912656949392) (lf 139104127525053) (lf 12483076154)))) (node (node (node (node (lf 4764917767) (lf 14630469699) (lf 4764917767) (lf 4764917767)) (lf 63225610002451) (lf 981902380739747986) (lf 3547567)) (node (lf 14161191059) (lf 1116998273120780468) (lf 121510733455517) (lf 3490139)) (node (lf 417827) (lf 614467) (lf 1049465172316979368) (lf 9663873040)) (node (lf 102815948431499) (lf 1679437) (lf 68727597867123) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 4094107701) (lf 1540282755446358086) (lf 3408175)) (node (lf 14429642899) (lf 846779546229620890) (lf 23623090268) (lf 3506535)) (node (lf 1026919682631073954) (lf 56630687948871) (lf 15772442795) (lf 136349106503696)) (node (lf 11879686315) (lf 8707854109071898132620) (lf 9298276040563618513076) (lf 113261375242286))) (node (node (node (lf 918828891648401546) (lf 15436914790) (lf 918828891648401546) (lf 918828891648401546)) (lf 1396146124410372118) (lf 136354006204616) (lf 3522875)) (node (lf 14698127515) (lf 35738221977629) (lf 893029) (lf 3482023)) (node (lf 127005875298439) (lf 1646665) (lf 1135037413527748780) (lf 16241279000)) (node (lf 11879702699) (lf 5436465229) (lf 136905573990584) (lf 12214640694))) (node (node (node (lf 11745222791) (lf 138554706460786) (lf 11745222791) (lf 11745222791)) (lf 66524816023607) (lf 120960977551514) (lf 3244363)) (node (lf 12684861595) (lf 139100905906333) (lf 15638257831) (lf 3449251)) (node (lf 15637815465) (lf 58829979639883) (lf 1990771) (lf 133051376877596)) (node (lf 4362477609) (lf 47834460741651) (lf 139104060407996) (lf 133053390143546))))) (node (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 97318524493969) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 9731956873) (lf 35737953443865) (lf 6241869901) (lf 3490127)) (node (lf 1269911) (lf 1581121) (lf 1908841) (lf 3391869)) (node (lf 1400875) (lf 113813212455051) (lf 1666395641519685682) (lf 12214255651))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 133603213615283) (lf 7852433491) (lf 3277083)) (node (lf 14161240211) (lf 33539064487979) (lf 139103053652125) (lf 3473761)) (node (lf 1859747) (lf 11953940565911115726914) (lf 58830516477995) (lf 100065222246416)) (node (lf 6862972516324592599178) (lf 7315529805) (lf 68727597867061) (lf 15704809578))) (node (node (node (lf 11476770955) (lf 133055269191766) (lf 11476770955) (lf 11476770955)) (lf 16443154611) (lf 119311441748119) (lf 3359031)) (node (lf 118209782145159) (lf 102816283967642) (lf 63229100089443) (lf 3441003)) (node (lf 56628540203047) (lf 113812943986823) (lf 8389501035) (lf 11677319192)) (node (lf 11879686285) (lf 12322848423588720623630) (lf 66528306077753) (lf 126455514972206))) (node (node (node (lf 43433863553039) (lf 16643981413) (lf 43433863553039) (lf 43433863553039)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3473729)) (node (lf 12550627475) (lf 106115557187757) (lf 2007269) (lf 3424627)) (node (lf 8486322024707295297670) (lf 14564270279) (lf 1892527) (lf 100066027552796)) (node (lf 792729753094504590) (lf 5436465169) (lf 68727329366077) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 797232803100295312) (lf 133605361361107) (lf 3293443)) (node (lf 3422724115) (lf 136901614297269) (lf 8389369941) (lf 3424599)) (node (lf 10335993998) (lf 175926223011888) (lf 8121032745) (lf 3359103)) (node (lf 32438747488267) (lf 129207314800843) (lf 133605898215603) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 13825253454) (lf 13356032135) (lf 13356032135)) (lf 133603213598867) (lf 16443416787) (lf 3260709)) (node (lf 116560313360530) (lf 1414163272303001626) (lf 778327) (lf 3162467)) (node (lf 1482915) (lf 1745101) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 8633913991695749628042) (lf 15906480331) (lf 139104933028083) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 15369715802) (lf 13624270987) (lf 13624270987)) (lf 16443220149) (lf 972895731106496662) (lf 3506487)) (node (lf 50031738724379) (lf 35738222026781) (lf 133606435250403) (lf 3244397)) (node (lf 88859811120682653817520134) (lf 118211393151111) (lf 8389501005) (lf 548888)) (node (lf 8707709976289488486540) (lf 114912858300559) (lf 206716307046456) (lf 138550143057966))) (node (node (node (lf 9731956871) (lf 133056342933606) (lf 9731956871) (lf 9731956871)) (lf 101167352037526) (lf 121510733439179) (lf 3178821)) (node (lf 14698373275) (lf 139100906021045) (lf 1612345848116297798) (lf 3277173)) (node (lf 3825606697) (lf 14027399305) (lf 7315726385) (lf 113260167282716)) (node (lf 35737416622121) (lf 663569) (lf 1711436585662906428) (lf 113262180548666)))) (node (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 63225878454323) (lf 133605092909203) (lf 3449251)) (node (lf 5570453523) (lf 136902151184565) (lf 8389369885) (lf 3359067)) (node (lf 12886179984) (lf 12953526449) (lf 128108608430249) (lf 3473791)) (node (lf 90068884478223274941366282) (lf 981897982156300426) (lf 1099011914909499570) (lf 13825761358))) (node (node (node (lf 109962438189190) (lf 133054732320846) (lf 109962438189190) (lf 109962438189190)) (lf 8929061901273685835922) (lf 16443482325) (lf 3162411)) (node (lf 30238247673863) (lf 103916399648923) (lf 6376054863) (lf 3408231)) (node (lf 1482925) (lf 1630279) (lf 130307900334251) (lf 126453501706256)) (node (lf 7315234859) (lf 15906611405) (lf 139104664576181) (lf 102266258800686))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146674501828646) (lf 136903762043093) (lf 3440955)) (node (lf 10537361555) (lf 33539064438813) (lf 1876069) (lf 3408241)) (node (lf 127005875314855) (lf 963883583378350214) (lf 139104127639725) (lf 1875992)) (node (lf 1360113478899417102) (lf 13893165199) (lf 136904835801273) (lf 113261912113206))) (node (node (node (lf 13892722831) (lf 136355146301546) (lf 13892722831) (lf 13892722831)) (lf 31339772813337) (lf 120960977617098) (lf 3162439)) (node (lf 1286173) (lf 139101174472885) (lf 15638257891) (lf 3375481)) (node (lf 15637749927) (lf 8560262142083443769480) (lf 202317388120112) (lf 15369207836)) (node (lf 3288719377) (lf 1728595) (lf 139104597410012) (lf 15369453626)))) (node (node (node (node (lf 4765048839) (lf 1876035) (lf 4765048839) (lf 4765048839)) (lf 63225878437907) (lf 1089988771796639890) (lf 3383707)) (node (lf 10403111059) (lf 1116994424628740264) (lf 139103053766861) (lf 3318163)) (node (lf 811043) (lf 680003) (lf 1117020815994978472) (lf 85771570872336)) (node (lf 129205167038635) (lf 5436448843) (lf 66528306159701) (lf 1876003))) (node (node (node (lf 2885804043) (lf 14362124374) (lf 2885804043) (lf 2885804043)) (lf 7852204085) (lf 1540282755446358038) (lf 3440943)) (node (lf 118209782145171) (lf 103366643826858) (lf 193520355475536) (lf 3539303)) (node (lf 1368103) (lf 56630687883271) (lf 15772246187) (lf 138548129792016)) (node (lf 12684992683) (lf 1695823) (lf 9150688575524852891828) (lf 117659421818926))) (node (node (node (lf 918828892453732493) (lf 15704342629) (lf 918828892453732493) (lf 918828892453732493)) (lf 101717107957927) (lf 1794139) (lf 3350935)) (node (lf 120407060603027) (lf 68723839311925) (lf 958565) (lf 3506545)) (node (lf 6715398561535624495238) (lf 5436416071) (lf 1925351) (lf 16643981336)) (node (lf 11879702695) (lf 5436465229) (lf 1121530463204868280) (lf 15369420854))) (node (node (node (lf 13892706439) (lf 138555109113976) (lf 13892706439) (lf 13892706439)) (lf 31339772715033) (lf 990912328639266970) (lf 3342667)) (node (lf 14832345243) (lf 9298023808194401697948) (lf 15504007367) (lf 3473785)) (node (lf 12416524425) (lf 58829979607051) (lf 64329148555315) (lf 136349911810076)) (node (lf 4362477585) (lf 63228026216531) (lf 1139544861982818492) (lf 136351925076026))))) (node (node (node (node (node (lf 1335431) (lf 119859653066816) (lf 1335431) (lf 1335431)) (lf 106114751766673) (lf 102158438020455122562727954) (lf 3195139)) (node (lf 11879456911) (lf 66524816023593) (lf 8389369947) (lf 3162451)) (node (lf 1269903) (lf 35738222010417) (lf 8121032807) (lf 3416479)) (node (lf 32438747504683) (lf 129207314784459) (lf 1666395090623021106) (lf 12215148598))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 102816619585683) (lf 7852499029) (lf 3522845)) (node (lf 14161436819) (lf 33539064422427) (lf 995415378645057692) (lf 3490145)) (node (lf 10773348927599370633250) (lf 1679561) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 8633913991695816810658) (lf 5436448781) (lf 112434528969722038816768052) (lf 16241279011))) (node (node (node (lf 13624254603) (lf 136353804124246) (lf 13624254603) (lf 13624254603)) (lf 12685090997) (lf 119311441649815) (lf 3408183)) (node (lf 963870385950048390) (lf 1548349) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 56628003266567) (lf 127008023060679) (lf 7315742797) (lf 12214255640)) (node (lf 15906250925) (lf 12322848423588720590862) (lf 206716307144808) (lf 128654538260526))) (node (node (node (lf 9961593089371192508422) (lf 16644874360) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 101167352135846) (lf 12765570287955625000986) (lf 3506497)) (node (lf 14698111123) (lf 106115557187741) (lf 1892455) (lf 3473779)) (node (lf 1384489) (lf 15638012103) (lf 1695919) (lf 102265050841116)) (node (lf 1450033) (lf 5436465169) (lf 68726792364093) (lf 138550679928886)))) (node (node (node (node (lf 89070240874630) (lf 128655746220096) (lf 89070240874630) (lf 89070240874630)) (lf 1466419) (lf 120410819158163) (lf 3326211)) (node (lf 5570224147) (lf 106115288719529) (lf 6241820701) (lf 3473751)) (node (lf 1286289) (lf 175926222979120) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 58827831894059) (lf 120410416439435) (lf 134156727894226) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 15369617486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6863008549520194945170) (lf 14832836821) (lf 3309861)) (node (lf 116560313417877) (lf 1414163272302936090) (lf 778319) (lf 3309923)) (node (lf 1417385) (lf 1876173) (lf 15906726115) (lf 117657408552976)) (node (lf 1417261) (lf 14832771277) (lf 136905641320661) (lf 16912449571))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 9002857885867424759956) (lf 118761685926038) (lf 3522871)) (node (lf 50031738707987) (lf 68723839311931) (lf 1053968771944571042) (lf 3342701)) (node (lf 100617059377319) (lf 127007486173319) (lf 8389500973) (lf 13825064984)) (node (lf 1433647) (lf 13893198023) (lf 136905641238745) (lf 102266795671606))) (node (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 100617260679318) (lf 121510733439131) (lf 3195205)) (node (lf 120409073868947) (lf 103916399599773) (lf 1612345848116297766) (lf 3309941)) (node (lf 7046897705) (lf 15638143177) (lf 7315529777) (lf 117658213859356)) (node (lf 3288719401) (lf 114912858316945) (lf 1711436585126035516) (lf 117660227125306)))) (node (node (node (node (lf 4764852231) (lf 13825065027) (lf 4764852231) (lf 4764852231)) (lf 32439284424723) (lf 133605361344659) (lf 3482023)) (node (lf 10403094675) (lf 136902151184553) (lf 68725718556701) (lf 3391835)) (node (lf 319523) (lf 106115490054320) (lf 136904835670185) (lf 3506559)) (node (lf 90068884532266470469812234) (lf 1053955576194228362) (lf 133605831098546) (lf 14362001443))) (node (node (node (lf 109962438246537) (lf 136353267253326) (lf 109962438246537) (lf 109962438246537)) (lf 3825639475) (lf 14832803989) (lf 3244331)) (node (lf 47832447000599) (lf 103916399583387) (lf 193520355475536) (lf 3424615)) (node (lf 1876141) (lf 56630687899719) (lf 130307900137643) (lf 128652524994576)) (node (lf 4094042157) (lf 14832738445) (lf 139104933028053) (lf 105564793733166))) (node (node (node (lf 9887797121270329483274) (lf 138553095848026) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1396146674501828630) (lf 136903762043081) (lf 3473723)) (node (lf 10537361547) (lf 68723570860077) (lf 827491) (lf 3441009)) (node (lf 100617059360903) (lf 1035941177416278150) (lf 139104127393965) (lf 15435874328)) (node (lf 1360113478899384334) (lf 936862535504150670) (lf 136905574121688) (lf 117659958689846))) (node (node (node (lf 11745222795) (lf 138554169589866) (lf 11745222795) (lf 11745222795)) (lf 35737953558569) (lf 990912328639266970) (lf 3211591)) (node (lf 10478164998020038606868) (lf 139101174472877) (lf 128108608643271) (lf 3408249)) (node (lf 12416589993) (lf 1663051) (lf 202317387923504) (lf 126454307012636)) (node (lf 4362477613) (lf 50033618231379) (lf 139104597409980) (lf 126456320278586)))) (node (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 102816619602099) (lf 1089990970819895442) (lf 3244301)) (node (lf 12013723795) (lf 1116998273120780456) (lf 121510733389981) (lf 3375457)) (node (lf 1368227) (lf 811075) (lf 1925227) (lf 9663963152)) (node (lf 102816082649227) (lf 6241755211) (lf 66528306159669) (lf 15435874339))) (node (node (node (lf 5033287691) (lf 15369683030) (lf 5033287691) (lf 5033287691)) (lf 7852236853) (lf 1540282755446259734) (lf 3457327)) (node (lf 12282159239) (lf 103366643826842) (lf 23623090256) (lf 3342697)) (node (lf 56628003282983) (lf 98530627489893313900199942) (lf 129207851638955) (lf 10469212184)) (node (lf 11611234445) (lf 44535523139599) (lf 9298262528114529304756) (lf 119858445107246))) (node (node (node (lf 1171471) (lf 15705350250) (lf 1171471) (lf 1171471)) (lf 101717107957911) (lf 51133398278219) (lf 3375425)) (node (lf 102814874558603) (lf 68723839311917) (lf 1876195) (lf 3539313)) (node (lf 8486322024707362447522) (lf 7047028807) (lf 1925327) (lf 16912449560)) (node (lf 96218744414351) (lf 5436465225) (lf 136904768684216) (lf 126456051843126))) (node (node (lf 13892968591) (lf 66524279136281) (lf 120410617757850) (lf 3359055)) (node (lf 12684861589) (lf 9298023808194401632412) (lf 15504007335) (lf 3187075)) (node (lf 15637881001) (lf 99739700883462732043010058) (lf 63228563054643) (lf 138548935098396)) (node (lf 106114751783085) (lf 50033618214931) (lf 1139544861982818492) (lf 138550948364346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154243fc4110895 0x7f43db488189b6 0x7cc394488383ea 0xf0a442c8830e46) (w 0x22261f18887895e 0x222e18c831f09d9 0x223608b811d09dd 0x1aca447c3690665)) (q (w 0x1bec31e48918e1e 0x22561f781149127 0x19a244bc70f0cbd 0x1bec37c46698c36) (w 0x1b5a44dc6631133 0x15e444ec6f90df6 0x22860fe830e913f 0x18e2451c36908b5))) (q (q (w 0x1bec35148a58e1e 0x12fc37cc6f9114f 0x171a455c5cb1153 0x1c3430048ad8a0e) (w 0x1c3c37a48af8c3a 0x22ce387870c9163 0x12fc45ac6010d3e 0x22e644886f4916f)) (q (w 0x1cd245dc70f0ca1 0x185c35c48bd87da 0x9a2460c4f3117f 0x22cc37a48c382e6) (w 0x22b4462c6011167 0x18e644b8638918f 0x11d2458c8b10c89 0x9c413448c9871a)))) (q (q (q (w 0x233638786d29197 0x18042bc88cf8e1a 0xfbc1f8833291a3 0x18ac37986cc91a7) (w 0x74a2a8c1270aa2 0x227c45646cd828a 0x227e28381fd07da 0xc3a46ac2290579)) (q (w 0x1c5c30048d783e6 0x236e1f684be91b3 0x237625584ad1075 0x12fa46fc18f03a9) (w 0x8b400748e18d3e 0x30c08648e38246 0x239e167830891cb 0x17aa474c2490b81))) (q (q (w 0x15d22d2c5a505a6 0x1142286c1ef0a1a 0x1aca475c36306d2 0x22742ba46b3919a) (w 0x22762a285070b9a 0x8ba466c50108a1 0x7042fb48ed8482 0x22ec32f48ef837a)) (q (w 0x23ce2d6859291e3 0x23d640a82e70ffd 0x23d417c82f30fd1 0x1c1438386a091eb) (w 0x23e63cc800e91ef 0x199c47dc6a90d4d 0x23fe36d868291fb 0x1904342c6a90d09))))) (q (q (q (q (w 0x240e30a86489203 0xc3438287070cc1 0x1a563878694920b 0x1c1c32949078d3e) (w 0x1e6e3cd800e9213 0x3a485c6950e05 0x1e3c007490d8f62 0x1e2e3c5800e921f)) (q (w 0x18c419286110ce5 0x1c4e38986009223 0x11ea489c38f1005 0x20aa48ac49d0706) (w 0x18fa48bc79b00f2 0x19940eb89198c2e 0x20a403c800e9237 0x247625784ad0f32))) (q (q (w 0x201248fc8a50e05 0x12b43de4921895a 0x200c2b387b69247 0x39c075800e924b) (w 0x24a6255884c924f 0x1912495c4ab10ad 0x24be32f892d8e1e 0x1864326493184b2)) (q (w 0x138c27285f48c33 0x24d637d868c9267 0x3a345c70f0d15 0x1b6c38a47878f0e) (w 0x75c31fc6010c7e 0x190e30d8642926f 0x9ba340c9350d01 0x1274199493982b2)))) (q (q (q (w 0x24f6345869e9277 0x43249fc7070e09 0x1e6409d494180fe 0x19b41924799907e) (w 0x138c27285f69287 0x21a43d8813a928b 0x49c30886308f63 0x18c61c7847a8c23)) (q (w 0xaf24a3c5ad0bb5 0x252617283170376 0x137c4a5c4e50b21 0x253e17482be929b) (w 0x1e6a4a8c04b0589 0x23f418649538956 0x255e076810c92ab 0x243a4acc4ad0fdd))) (q (q (w 0x48c137495b80f2 0x3943cd495d823e 0x4324afc0ed01d2 0x258e074896180ee) (w 0x13024adc95b1005 0x16b42c848f791ee 0x259e257874e92cb 0x19fa4b4c91b0619)) (q (w 0x25ae34f867f8e1e 0x175a34bc7070d2d 0x224c324496d8b5a 0x25be13885da9127) (w 0x213a4b8c38f08e9 0x1dfa4b9c86d07fa 0x1c324bac2cf059a 0x1c36300830d112e)))))) (q (q (q (q (q (w 0xb343bb489785c2 0xff440849778fee 0xb843e64979900e 0xb8443b497b8ec6) (w 0x1acc2bc497d8ef2 0x26063c1800e92ff 0x3a4aec95d001d 0x13942c747958f2a)) (q (w 0x47c0b0498389be 0x1c5e354871682c3 0x2616171821f0579 0x261e27084e50bb1) (w 0xfca4c4c6170db1 0x172a4c5c329065a 0x1c3c360498d8b36 0xb640c782ae8d83))) (q (q (w 0xa7c098829a931f 0x4bc09a829c8537 0x26460f8830e853f 0x264e0f8891b061d) (w 0x26561bb83f508fd 0x1954372c6fb0dc9 0x1b8638786e0932f 0x11e423f83ab072d)) (q (w 0x1baa4ccc07f0e1f 0x5cc0af499b8c36 0x267e1a6802e933b 0x26863ec8145109d) (w 0x191a4c9c1451325 0x12a24d1c6e30e0e 0x1be426049a5875e 0x26a637a85cc934f)))) (q (q (q (w 0x26ae06080bb001d 0x26b61208247057d 0xab237bc93f0ded 0x9524d7c30b11e2) (w 0x8640c781d91126 0xb140de81a89363 0x1bfc30149b3857e 0x49c0008629136b)) (q (w 0x6260c48191136f 0x9524dcc7070dc5 0x1b8437a48b19162 0x160c4d182569377) (w 0x160c4d1825a937b 0x21d413d880e937f 0x270e13c87509383 0x27160ea86390619))) (q (q (w 0x180e30286030001 0x1b52302c9090d69 0x27262f789c7927e 0x166c2c249cb8aee) (w 0x273e48c81d2939b 0x1c1c31d49d18cae 0x12a24eac65313a7 0x270c18549d78202)) (q (w 0x276e21584a893b3 0x277613c827b0eb9 0xc2c478c8f1055d 0x47c0af49df859e) (w 0x267c1b6803682bf 0x63c3e5436d82be 0x12bc41a49e18ffa 0x279625787d493c7))))) (q (q (q (q (w 0x20e24f3c4af106d 0x3b423c49e9895e 0x12ac257882a93d7 0x27be0a2825893db) (w 0x7624f8c2190561 0x186c32d49f3828a 0x196e2cd85ec8c37 0x27d624a82d90bd9)) (q (w 0x172a4fbc9c31241 0x269e4d389f984fe 0x13424fdc14509e5 0x1c0a268c12509be) (w 0x185c32549fd9176 0x9544d1858493ff 0x280e25688289403 0x1732502c27b061d))) (q (q (w 0x26a237cc4c10df2 0x7d42bc49a98a0e 0x141c2e64a0787da 0x282e30b86649413) (w 0x26ba506c5990be9 0x5e44cf49af859a 0x282c36c4a0f82e2 0x166416385f88db3)) (q (w 0x284610c89ae9417 0x24ea509c27f0ea1 0x12bc501493b8932 0x3bc209847e9407) (w 0x285e21885bc942b 0x2866185892f04ad 0x17e24d8c1451361 0x274c3714a1b848a)))) (q (q (q (w 0x16042a18a0c8dc7 0x287623782c0941b 0x287e24085990bf1 0x1b1a510c0ef08f1) (w 0x27fc35c4a238db6 0x2896279825513ff 0x17ec2fa824d0b79 0x13cc30289f0944f)) (q (w 0x13140a2818f1453 0x28b610c82ac9457 0x1b0a517c18f0a55 0x12bc3ca4a318e0e) (w 0x28d6216841c9467 0xaba51bc4c50a59 0x28e630982c70ca6 0xaaa51dc5430bf5))) (q (q (w 0x274c3614a3d8c36 0x1fb2361c52d03aa 0x3b416249d3895e 0x1f42558916947f) (w 0x95248bc9ed077a 0x12ac3f84a41828a 0x291607380e51487 0x2142523c4ab109d)) (q (w 0x10d42fd4a498956 0x293625788309497 0x293e4f3827f12cd 0x1be2343c6ff0d0d) (w 0x19e237cc3ed0a0e 0x1fc4c046798dfe 0xe3423f4a5180fa 0x26ce09089b294a7))))))) (q (q (q (q (q (q (w 0xba42fc4a55858a 0x29662a285ee94af 0x11ec05280eb121d 0x9fc4094a5b88ea) (w 0x1f4014810c94bb 0x29861b2835694bf 0x200a531c453089e 0x104423f4a65895e)) (q (w 0x29a62a2857694cf 0x58235bc6fb0d6d 0x12ac40346fb9186 0x29ae16c87689187) (w 0x29b6014802d08a5 0xf5a537c42f0665 0x161a538c025005a 0x96c262864f1336))) (q (q (w 0x200c03e895a9337 0x1b8e371858692b7 0x16642cd85d71025 0x29d61e78a6494e7) (w 0x43253bc3ab08f1 0x244c4034a7981ce 0x15d2489c4ab095e 0x29ee0e984ef0a42)) (q (w 0x201253ec4531241 0x3cc25880a508a6 0x11cc53e4a7f900e 0x29d653a805114fe) (w 0x230a53ec34d08a5 0x3b44614a7f81b6 0x29d60868a7f14ea 0x96453fc89303a5)))) (q (q (q (w 0x29d61e98a749503 0x12ac403841312b5 0x2a1609782a09507 0x1612532ca7514c9) (w 0x26ee2cd85cb1376 0x134253ac18f0fd1 0x2252543c5410aba 0x23ac23d833301b6)) (q (w 0x104c401895b07ae 0x248422984af0812 0x13ba44aca651016 0x230a45cca091172) (w 0x10ac1994895912a 0x202c1d7845311d6 0x2a0c2294895912a 0x2994401889507ae))) (q (q (w 0x16fa44ac921095e 0x2a262eb85df0492 0x15d40e984e90a51 0x185c369863b0d8e) (w 0x194c32b861d0c26 0xb642a282af0ca2 0x127c08a4613831e 0x1d41a1842f0666)) (q (w 0x202c0868a83089e 0x201c3c7834d124e 0x225425788030956 0x43454184771242) (w 0x201c401834d124e 0x225449084ab095e 0x296a23bc78f14ca 0x269c40946518182))))) (q (q (q (q (w 0x128440a8a8914e6 0xccc1b583f1022a 0x10ac1eb83d9075e 0x1f444058449088a) (w 0x20443a580790186 0x194424080eb14ce 0x200c3c789ab1226 0x3ac23f8477095e)) (q (w 0x11dc3c789ab1226 0x194610782c488ef 0x1b1e40684c5101d 0x149a3c7c78f1355) (w 0x16642eb4895941a 0x18f435c8a7a9227 0x187430a86170da6 0x96432286490c96))) (q (q (w 0x18560a2827f0a0e 0x146a23bc4771185 0x185e2eb85db02fe 0x18762bc86b309e1) (w 0x2482322c1f50c29 0x247c2f7447788ee 0x19260c7854503aa 0x9ba359c17302c1)) (q (w 0x1d0c00746b98df6 0x44da866c8e87 0x1584267466d864a 0x85c4db48c38aca) (w 0x25fc277491f8422 0x1702490c507028a 0x3a4bfc5f1049a 0x139454441298252)))) (q (q (q (w 0x15144e549a78bae 0x26d6114826e9357 0xb024e5c2290589 0x24440934a0d85ca) (w 0x296e13787d69223 0x17d2532c4310be9 0x185442a4a738b5a 0x1efc3a9884f10a2)) (q (w 0x51453f825a94f7 0x9e40a2875694ff 0x17c412683029507 0x133e26f84ce9517) (w 0x1eea546c4af1065 0x2840634a8f895e 0x2a4e23f8a671523 0x12ea1aac36506a9))) (q (q (w 0x162c2fa495592aa 0x1b7635486dc952b 0x2a5e24e838708f5 0x11e454cc4350b1d) (w 0x115c2eb4a9b881a 0x5fc2ed4a9d8a2e 0x24bc1874a9f8bae 0x17e43e6492f84ae)) (q (w 0xebc1db808a9543 0x29de53b847e9547 0x172a552c2290b2d 0x166c459c6011166) (w 0x2aa645a84ba954f 0x1194555c6970e21 0x2ab625584870c02 0x11e423a8051072d)))))) (q (q (q (q (q (w 0x2ac6170830a955f 0x2ace122858b0b79 0x161a55ac0ed057d 0xb12154c52d0552) (w 0x14fe076847f0a7e 0x12fa55bc5450a4d 0x19b255cc43f127a 0xaf21fbc3ff07ee)) (q (w 0x17321ffc245049a 0x114a336c5071152 0x1b7435348a98696 0x2aee11485908dbb) (w 0x2af628483eb0ae5 0x2afe25f896b0785 0x95c30cc6190d21 0x2b0e16382c09583))) (q (q (w 0x1a3634688a70975 0x2aa2453c1a31395 0x1c5c3484ac58902 0x1c4430047178c02) (w 0x2b2624a8aa8958f 0x12243e682f30ec5 0x121c5508acb890e 0x2b362438aa89543)) (q (w 0x1c42550c4811541 0x17a430087050e0e 0x19ce33983248e0b 0x1a42388c0790219) (w 0x68c47146918d52 0xac430d8718959f 0x27f42f74ad18c02 0x193a569c2d9055a)))) (q (q (q (w 0x95c38c864f8cd6 0x1e0c4934ad58c02 0x112c015844e8f07 0x2b5e2af87ba924f) (w 0x1b6c38ac7150c01 0x1aa438485ee8db7 0xd5c22546a78d4e 0xf8c25e4ad9924e)) (q (w 0xb4015826c95b7 0x2b7e14985de95bb 0x12da570c3e30aed 0xa40b04ae3916a) (w 0x2b1a572c26704d2 0xf8c57147078e0e 0x233e467860095cf 0x10f2574c50709d9))) (q (q (w 0x194a575c6a3126a 0x93415f46538e0e 0x2bb6148826c8e0f 0x2bbe255848715c5) (w 0x177a578c1750a35 0x24f425b4af388b2 0x19c4192493d887e 0x165c12285c08ce3)) (q (w 0x1aa434d4af58b1e 0x1aa621784748d37 0x1f1257bc0f108fd 0x194c1564af9918e) (w 0x1a0e36d86828ca7 0x1b6e3008aab08cd 0x432555c33b0785 0x9e41874afb8102))))) (q (q (q (q (w 0x9a4014826695fb 0x2c06028839495ff 0x8ca267c125099d 0x47c0ae42338246) (w 0x59608f816482bb 0x16fa2dec4e50b79 0x49426945bf89ca 0x8c6091823089a7)) (q (w 0x69a0d2c1210349 0x4840d541a78242 0x6a609081a88357 0x8d20b1c11f02c5) (w 0x13942dd42358246 0x8be091822e8b77 0x1702474c4e511d1 0x4840d645c189ca))) (q (q (w 0x15662718558835b 0x146a28cc4e10a31 0x138428e451b89c2 0x156e271855a8a3b) (w 0x2212476c12311d9 0x1e45284b03860a 0x267608f899c94a3 0x230a50bc4e5142d)) (q (w 0x139455948c3824a 0x25fe21a897e9567 0x16a20cac1190329 0xc6c1c045a989ba) (w 0xdfe18d837e8703 0x143a0cbc119032d 0x13742d5450f89b2 0x169e26e85a68b57)))) (q (q (q (w 0x1012203c31d080d 0x45c0a64405863a 0x52e08b814a829b 0xcfa1a0c3190681) (w 0x474264433f8632 0x131e08e84c68993 0x211a265c11d0995 0x4640c44a139426)) (q (w 0x2ae62568ab88313 0x2b3255fc4af157d 0xc741fb4acd8956 0x24f6256893c87ef) (w 0x2306c60d0001 0x181c000460f8c1e 0x182630480008c0f 0x49a000c60b0001))) (q (q (w 0x18ac093460b8c52 0x18ae31681268c53 0xc92093c62f024d 0x1c6430043258cde) (w 0x189e33586268c03 0x19d2316c6ff0d59 0x1bfc319462f8dfe 0x18d637f86348c67)) (q (w 0xc92303c7010c0d 0x1bcc30443258e02 0x18a637986288c13 0x18aa000c6d10001) (w 0x1a74306462b8da2 0x19ae34e86708c1b 0x3a307c65d0c1d 0x4b4007411f823e)))))))) (q (q (q (q (q (q (q (w 0x496092800e825b 0x3a090c121001d 0x4ac00741238246 0x19763c8800e8257) (w 0x3a337c7a1001d 0x1d8400746718f52 0x1a763d6800e8ceb 0x3a356c7a5001d)) (q (w 0x1c09d400f8e42 0x2e005813a800f 0x1322006c00d0275 0xc7c263413b863e) (w 0x132618f84ca898f 0x131a09dc4d70275 0x135c26444c789ae 0x132e26f84d28993))) (q (q (w 0x2aca269c4df1185 0x13944bf46d1885a 0x1bfe1bd8aaa8de7 0x1642380c25f11d9) (w 0x941374719814e 0x2c00381228e43 0x163c38c841a8ec3 0x1e46166830a8e33)) (q (w 0x6a23d0c697158d 0x28435c47a5809e 0x6f40d447a9800a 0x240528a548f5b) (w 0x25fe457865e9187 0x15da555c8cf0aed 0xe2423d4ab38db2 0x2c1e3278256960b)))) (q (q (q (w 0x165a54cc42b1531 0x1eea584c591085a 0x7242ac4b0b8ac6 0x36415f4b0d8bf2) (w 0x2c4616f8610961f 0x2c4e05f80b90249 0xc3a467c8cf0ae5 0x28420d4b1592fe)) (q (w 0x1a0e34183c4962f 0xc3258cc04b0351 0x271c2f54ab39566 0xc3c44d85cc938f) (w 0x2c6e1fa85929137 0x244258ec00501e5 0x27f41574b1f8316 0x2e41344b218bde))) (q (q (w 0x83c4654b238456 0x2c9617485fa9197 0x272a555c5451555 0x114a4d9c2291366) (w 0x3941184b2786a2 0x1aea594c2c1057a 0x25fc1854b2b8d36 0x2cbe47f83c8965b)) (q (w 0x10f2598c42d0bf1 0x3b423d4b33816e 0x2cde00b89b6966b 0x15362a7854d1221) (w 0x17d259cc5450ae5 0x2cee2db8b0d961a 0x176a59ec5b70be9 0x1c3259fc2710b32))))) (q (q (q (q (w 0x1b642bc4b41859e 0x29c3d44b43861e 0x2d1e12685bc968b 0x2d26064820f057d) (w 0x17ea5a5c02708a5 0x17ea5a3c5f5168e 0xcca565c4811596 0x2992251c4a3094a)) (q (w 0xaa423544a5885e 0x29962a285e88553 0x22da5a6c8fb097d 0x28420f4b4f87c6) (w 0x16a25a8c4510896 0x163a2d4c5cd047a 0x171a5a9c5b30816 0x16d42c845a98b52))) (q (q (w 0xfc009860e96ab 0x49a5abc3c70786 0x2d5c3444b59850e 0x10ec21f808f080e) (w 0x101e1d68396811f 0x2d5e2fa842d168d 0x160c2c080950809 0xf0c01f838096b7)) (q (w 0xf8c25f4b5d878e 0x2c9e0628b2696bf 0x149a5b0c36508b5 0x1afa1cfc3a9073e) (w 0x23f425d43a98c22 0x2d960de81a496c7 0x11ea5b3c59b14c9 0xbc40d44b698726)))) (q (q (q (w 0xba41604b6b858a 0x2bae57584ba96db 0x11424aac2cd12a9 0x90c1184b6f86a2) (w 0xb145b9c2c116e3 0x68c06f82c096eb 0x2de632f830e96ef 0x2dee23d80a50839)) (q (w 0x10ea5bec0a304d1 0x29c4614b7f8676 0xb025c1c41d1703 0x11ea5c2c2e5033a) (w 0x8a41334b87872e 0x22cc505830a9713 0x2e2e30886f09417 0x126e24f849b0665))) (q (q (w 0x65631486370329 0x18de5ae86791285 0xc5a33cc34908a1 0x1a9c25e4b5d8522) (w 0x1d8a353c49505b2 0xddc44a4b8d821e 0x225623c847b07ea 0x9bc13682410465)) (q (w 0x2e4605f815b171f 0x2e4e22b84550665 0x12da5cac0c516dd 0x10d45444b97891a) (w 0x10bc1d7888e9733 0x2dee5bd8474911f 0xc325cdc2cf0615 0x9840ae4b9d859e)))))) (q (q (q (q (q (w 0x1144281802902e6 0x16e414685d884c3 0x98613085de973f 0xbc42fd4ba1868e) (w 0xbb42fc4ba38aaa 0xdac5444ba58b72 0x183c33e4ba78652 0x1c4c37285809753)) (q (w 0x2eb6113826e9757 0x9342df4baf817a 0x2b7e2898ade9763 0x2ece28d81310b7d) (w 0xaa40c984030c1d 0x120c56586730f6a 0x1e043dc87c1090a 0xaa629385430a5a))) (q (q (w 0x1c5e38b83fd16fd 0x2b2e114819d0579 0x17e25bfc4170b2d 0xeb423a4bb58392) (w 0x12745394bb7876a 0xc9c19684589773 0x10445db8b929777 0x2efe1d78332977b)) (q (w 0x2ce25e0c229057d 0x8942c94bc387c6 0x2ef45dc4bc58b62 0x2ea41c04bb99726) (w 0xfc009832307f6 0x22241e3808f0876 0x24f434f867f0d16 0xc5a047c3e3096e)))) (q (q (q (w 0x3345c6432385ca 0xfee0bd851a8703 0x2dea444cb4f15ad 0x1314276493d8706) (w 0x16dc30b4ad7866a 0x8e42d54b7b8652 0x17da11cc5810b0e 0x2d3c5854b8d8aaa)) (q (w 0x10d421688c89617 0x2cee59d83329753 0xcca49ec32d1279 0x177259ec93b167a) (w 0x1b742bb4bbd84e2 0x126e24d847a978f 0x10f421d801b0681 0xca41a18b508037))) (q (q (w 0x2f2610782688683 0x15242ba81b10a51 0x13bc335816b024e 0xfa42ce859f0b9a) (w 0x1f0457c850707d6 0x1b4c26287810f72 0x1c4c35b88af0dea 0x2f2e3e28ac71462)) (q (w 0x129a192c3250ced 0x7ec30846778652 0x1bbc2d34bcd83ee 0xeac5374bcf8cd6) (w 0x2f4e5c585a697a3 0x2f5620585af0b1d 0x17325ebc22d0589 0x19ac37748c5918a))))) (q (q (q (q (w 0x103e207847897b3 0x1d8c46d810f0e45 0x2aa4457869f092a 0x10a420f4bdb8f9a) (w 0x2f7e1d685fa97bb 0x2f86052809d1151 0x15ac277801d09d9 0x8e422f85270552)) (q (w 0x1f142f184c51796 0x26e451888d90d36 0x1bbc38986b7158e 0x1ee43e083eb0cd6) (w 0xaa655484850906 0x12fc15488890f8d 0x2c2c5ed88af0d3e 0x2212154c7bf0f92))) (q (q (w 0x1a6c186846b0702 0x1edc45788d90cbe 0x1bbe34886e88703 0xba430781930f69) (w 0xc345ad87b70802 0x13bc1638599003a 0x15ac2fd85f509da 0x14b429385430ade)) (q (w 0x19cc4a183770d0e 0x1f041fa842308ea 0x117424087810f72 0x8e200ec4c5073e) (w 0x742c0842717b2 0x12fc1cf8bcb07d6 0x1a7c51889b90d6e 0x22bc56387130cbe)))) (q (q (q (w 0x1f042af87c7098a 0x2f6c2f18aa90f72 0x1f145a787bb0552 0x1f2a00ec7c91616) (w 0x8e62cc85ad15f2 0xe0448484610559 0x1ed41fa820f158e 0x163c2c882c705f2)) (q (w 0x7424085f91542 0x2aa4244876317b6 0x8e45ed42a9899e 0xcb42ac42f9803a) (w 0x158c17c82a88703 0x1efc5a787bb0abe 0x17342b8830e8553 0x23ec44c865f097e))) (q (q (w 0xbe646c8713115e 0x236c200c6dd0af1 0x194c3da442387da 0x156448a80c9056a) (w 0x164416381c9041e 0x2d3c3dd85f50bf2 0x2c2c44484cf0472 0x12045ed801d0552)) (q (w 0xff421e401d9552 0xaa61fe843a8473 0x17e2230c8af1351 0x173c2fa460f8b6a) (w 0x222614b85de8d0f 0x1ed43758219160d 0xfd411882bf0b02 0x112c05880bb020a))))))) (q (q (q (q (q (q (w 0x1ecc3e4836311d6 0x26a60e385f686c7 0x236a550c4310b7d 0x83257cc3ed178e) (w 0x9342ec4b078226 0x9b405c82329617 0x4d45834b5b84ce 0x3342334b078262)) (q (w 0xa4050811e978f 0x2f6e1a684509797 0x1c9229fc53f0b2d 0x67c1604be3821e) (w 0x2f9e0c281d497cb 0x104c22983d108fd 0x2fae14487e497d3 0x6e4143823b024d))) (q (q (w 0x2fbe16c85ee97db 0x29a25f8c1a30589 0x23c45ce4bf38db2 0x12244aa48f1859e) (w 0xb24140830a92ab 0x7a40f6812697eb 0x7b6076847e83d3 0x2fde16082430589)) (q (w 0xb025fcc2870c21 0x10a42c74bfb81c6 0x10a420d4bfd8862 0x300612185f897ff) (w 0x300e23d80a508e9 0x3016217842908f1 0xaf258bc429162d 0x3943c34c07844a)))) (q (q (q (w 0x25ac1e24c0981d2 0x16a65ec85a892d7 0x226a5ecc22d057d 0x17ea44dc1f30a0e) (w 0x5d40b14c0b838e 0x8942d8859082eb 0xb0405182bc8b63 0x303e00480c6981b)) (q (w 0xdd2608cacd0fcd 0x11fc1cb83d1079a 0xf3623c893b093a 0xb644c789fd14b1) (w 0xd3403883d693fb 0x305649d84789827 0x225651889b91129 0x23de1f688f714b1))) (q (q (w 0x185a5cccb990bad 0x14a2544ca891766 0x125447b4bb38a86 0x9141184c1785b2) (w 0x18a6314867a9833 0x9c42c089a304b1 0x19ee2eb85df0b32 0x268e2258bcb08a1)) (q (w 0x113c5e5c42f08f1 0x13ca60dc09f0146 0x28e42fd49ff93fe 0x307632181d49473) (w 0x29dc5e5cbcb0665 0x114c2278365183f 0x29e605d8a789843 0xc0a50cc2791431))))) (q (q (q (q (w 0x30960e18c238486 0xb12613c2cd1431 0x9e44974c2984c6 0x30ae498830e925f) (w 0x48a616cbdd08a1 0x10ac5df4c2f813e 0x17aa5dfc47f08f6 0x24c41854c318a96)) (q (w 0x298a498c2cd04f2 0x4245198c338826 0x27b42b2807700f6 0x165a61ac5671406) (w 0x9142cb4c378822 0x27a261cc4110b1e 0x1b9c2dc898914d2 0x1664218858308b6))) (q (q (w 0x93c21980aa9877 0x114c22783491876 0x24ea61dca030182 0x166422985f90692) (w 0x13142c3858307ea 0x30e41178596987b 0xd2422d4c3f8822 0x114c22784310ba6)) (q (w 0x9b411984110b1e 0x27a2620c0c104de 0x1b942948c3d0a8a 0x27c432b86551446) (w 0x278c0de84c50432 0x30fc5268a8d0356 0x20bc26985650ac2 0x324002800304a2)))) (q (q (q (w 0x30408680ed0fda 0x27b403d84ad1052 0x11da621c185095e 0x9c416382cd062e) (w 0x193c30d8255055a 0x29b41fa85870dd6 0x77610c813d03ba 0x26242bb846f1475)) (q (w 0x1c37383ed1876 0x7fc1018c3d0e5a 0x11dc41c8113062a 0x20bc16382cd05b2) (w 0x1db407687ed000a 0x20a4060810d01b6 0x12bc4f6807b095a 0x30ea61ec1e7098a))) (q (q (w 0x80c396800707da 0x44c189831503fe 0x161c18683f508ee 0x195445d86e50cbe) (w 0x7940f38c3d055a 0x8d4262821903ba 0x30fc5268a8d13c6 0x134c2b285611886)) (q (w 0x3b406d87ed0eda 0x1ec060810d0192 0x12bc414882f000a 0x77612889ed095a) (w 0x166453b8b930bb5 0x160c1388a4f07ea 0x240c37282570b0e 0x16e4005423593da)))))) (q (q (q (q (q (w 0x11dc52781ff0406 0x1db42cc8c27137a 0x20e42a184a10bee 0x11e41bb8ab70a4e) (w 0x8d4362874f08fe 0x1e54075810d0162 0x27b40ee8c3514f2 0x29342b08a8d098a)) (q (w 0x20bc25688290aca 0xfb43964315895e 0x11dc28281130af2 0x9c452782790bbe) (w 0x161c375864f04ae 0x79c18a83f5088a 0xab40c282c703ca 0x195436b874f0562))) (q (q (w 0x3ac08680b1046a 0x77461a8a790f2a 0x158454684c513da 0x12b44148565149a) (w 0x49a4dec4af105e 0xfb4306857903f2 0x44c3b6872d0196 0x177c23b85050222)) (q (w 0x9f413a82790292 0x95c12d8271149e 0x11142c386eb0c9e 0x1e4c40b882d07ea) (w 0x12b4414874f0162 0xc4c23b40cb895e 0x79415383151432 0x11fc1bb80530a5a)))) (q (q (q (w 0x1d3c01c89bd0196 0x2c411a86d70d8a 0x29e43ca80eb021a 0x13144f681dd186a) (w 0x15945268561151a 0x12bc41784ad1052 0x7e60cf8b748197 0x7e43f682190195)) (q (w 0x30d453c879501d6 0x27b425684af1052 0x32e4f181dd04a2 0x308211ac3651795) (w 0xe5a153c0bb0826 0x3b453b88e30a7e 0x404545858e862b 0xb0426981c30626))) (q (q (w 0xc54026819f03ca 0x10440768a6708f2 0x242698c3e8627 0x114c11a844e862b) (w 0x29dc18a8a330176 0xc4c2088251105e 0x20a44f681dd0196 0x28ca065c4ad095e)) (q (w 0x8d64f680eb01ce 0xc4e0fe8bf31739 0x11dc0888c170ed9 0xc5625783ed0626) (w 0x20a441782a7023d 0x32c4f684ad095e 0x2632153c1dd046a 0x1cb21cbc9e7149e))))) (q (q (q (q (w 0x2a3425787ed062a 0x200c498876c862b 0x1be229fc113021e 0x22544f38a4f0902) (w 0x96c2cc86470bb2 0x13140b98219137e 0x29340ba816313c6 0x20e42698565187e)) (q (w 0x9444f68a8d062a 0x1fb429f872d0012 0x2c425688290e9e 0x4f41538077021a) (w 0x12bc0ee82350196 0x134c54d40cb8ac2 0x40423b82e90952 0xb1c23c8a771432))) (q (q (w 0xb141608411041e 0x1d3c065819f03f2 0x2403b810d0162 0x9440ee8235054e) (w 0x27b425684af1052 0x9b41208c408197 0x3b411a815704de 0x134c61a8a79021a)) (q (w 0x32c4f280c313da 0x159c25684af1052 0x5d62cb88528197 0x96a0eec2791855) (w 0x1e6a153c4c513fe 0x114a18ac0c10176 0x157c42846d787aa 0x29f42148450912b)))) (q (q (q (w 0x6343064931869a 0x186c18482af03d2 0x1af410b82110cd2 0x7a60a284f3144a) (w 0x83c10c826f13c9 0xb141718230931b 0xed42ad49bd8582 0x27564ea82aa8ab7)) (q (w 0xf4c23f49ff83aa 0x27cc449825a944b 0x2ec3a14893828a 0x7a45264bcb8ea2) (w 0x114c261833506a2 0x28444f18411187e 0x7a616689e50022 0xcca508c51b0bb1))) (q (q (w 0x13145144bf3868e 0x5142af86ad031e 0x1b941fa85869453 0x27c419a865508a6) (w 0x19bc0c784c51452 0x8642af85630d5a 0x30fc338895d0f0e 0x1e0c092878b12ba)) (q (w 0x32407680eb01ce 0x28a624a8ad28f07 0x5cc569c23304d1 0x305e5c781610262) (w 0x28ac19a8c2d08a5 0x21445238c170fb2 0x3242bd855f0ac6 0x3a425587f10f7e))))))))) (q (q (q (q (q (q (q (q (w 0x32c082878312a6 0x18ec51c892a984f 0x1cc40fa81d30c26 0x23ac19983b107de) (w 0x11441eb840b111e 0x24a408280c908a6 0x28e606587bf031e 0x141c1f681f50c39)) (q (w 0x16b408988550e62 0xb34495859108ee 0xac4157898f041e 0x32c25587bf031e) (w 0x30d608984769857 0x30ee0fa81f30e62 0x30ac32b891903a6 0x63c0a28a39066a))) (q (q (w 0x158c42884cf148e 0x12ac3df80c90abe 0x35c3b880510196 0x4143c184ab0fe2) (w 0x1cc261ec0e90196 0x310e4c48113140e 0xac44d7865708ee 0x9bc136820f04e2)) (q (w 0x311625581050192 0x4f4615860509e1 0x1efc0c780c9188a 0x185a302c0cb0956) (w 0x21542d6858f0886 0xcd41a186050a0e 0x30ec309892b1252 0x12ac3df8a470192)))) (q (q (q (w 0xec454a43438196 0x23ac09e833304de 0x11441eb8a39111e 0x24ac1a18b5308a6) (w 0x133c5238c3b0c26 0x1f642af856310a2 0x1fc46138853187a 0x32425587bf0ee2)) (q (w 0x3a402880d71252 0x32c082878312a6 0x51c09f89b68687 0x26de25588948c0b) (w 0x147c51584cf02e9 0x12ac3df87d9136e 0x291c35c8453066a 0x2f8452280a3014a))) (q (q (w 0x32406587830686 0x1b742604175820a 0x241452c434394d2 0x1cc4089847705c2) (w 0x12ac24a834307da 0x11dc0c788f08f07 0x1dc406c81110fe2 0x12ac61d80c90f06)) (q (w 0x16b444f88548f07 0x11dc39885f90b32 0x44408780fb01fa 0xed425340fb8956) (w 0xad444fc5f90bee 0xa2444d48f18b22 0x1efc23b8753120b 0x1bf2515c0cb0956))))) (q (q (q (q (w 0x141c4568a2b1886 0x23c42cc85ad10aa 0x1e0c49580fb01e6 0x158c42884cf148e) (w 0x32c20f87bf0abe 0x29f449880050006 0x3ce255810502ea 0x63c29085810ff5)) (q (w 0xabc4cb858081f7 0x51427487cf0fc6 0x123c19246fd83a6 0x23ec27984c1067e) (w 0x1f3c3b386e9028a 0x63c29080fb0fd6 0x136448c88bf0dfa 0x1fec2628580864b))) (q (q (w 0x1b9c07d82af067f 0x15dc28483250cae 0x1f3a07dc1f5140e 0x190c15781d3028a) (w 0x63c19f43258c36 0x1b7c36986e1064a 0x161207dc1f501f6 0x21cc10c82ad132e)) (q (w 0xab2192c7e10ff2 0x131410c8581132e 0x1ecc3e487b5067f 0x1c9c19f87248a43) (w 0xc9429080fb0e72 0x16642e9823304d2 0x17d451382c7049a 0xe6c1f783b10bf6)))) (q (q (q (w 0x157c1de89330666 0x44c01b40fb87b2 0x4d40af82ff133e 0x4bc1b642ff8262) (w 0xbfc17e83010226 0x21a44c7877485fb 0x197c19988bb10be 0x4544ba830b07de)) (q (w 0x9c422d829108ee 0x21ca17fc8eb04d2 0xab40c787e10432 0xc3432f88bb055e) (w 0x27f2180c97503e6 0x1c7439e8325892a 0x184c3ba433f8e6e 0xccc0f9885f10d2))) (q (q (w 0xe6e08983ef08ee 0x197c10788bb0559 0x25d4180830d05fe 0x8cc12285d88603) (w 0x2e3c17f829115e2 0xc5a17fc8eb08b6 0xbf41b68a0f052e 0xc0423b845b05fe)) (q (w 0xfcc19f832f03ea 0x3ec2b1855f0736 0x11bc23983d711d6 0x3cc07680db0822) (w 0xd342288a7d07ea 0x5d400280111262 0x32c21c80c9020a 0xd0c0fa872685fb)))))) (q (q (q (q (q (w 0x1fe4199849507de 0xbf43fa87670ffe 0x23ac07d83d90abe 0x1044237847307ae) (w 0xfd407980ed01b6 0x24c41a6845114fa 0x4140ba80050022 0xbf606584390192)) (q (w 0xccc47b83ef0e45 0x1ed43e382d9092a 0xbf43b187cd0f86 0x32421c80cb01f6) (w 0xfd44988011000a 0x104406d80ed08a2 0xf5c475855f08de 0xd3453e80f308e6))) (q (q (w 0x161207dc10502ea 0x9a437287df0432 0x174c15782330caa 0x289c1638599049a) (w 0xc9443885fb0bea 0x1ddc199818f0762 0x216c43687f710d6 0x32406580fb0f8a)) (q (w 0xfd42288931000a 0x11bc20880db01da 0xf5c47585630abe 0xd3453e80f308e6) (w 0x1942079c10502ea 0x3ee0e9825b030a 0x74c0eb80630311 0xbf6267859682eb)))) (q (q (q (w 0x14142cc89c70ae9 0x219a17fc5df0bb6 0xd0c44a4301930e 0x1dc4398849507da) (w 0x11dc25581110226 0x2c461d875303ba 0x9fc37c43258956 0x215c0a28324867f)) (q (w 0x43425580cb0f7e 0x23ec260432581e6 0x9641cdc64d06db 0x65a1f7c14507da) (w 0x176431a859913ea 0x1364282854f0c16 0x281c2bb811900c2 0x262449f81d303ae))) (q (q (w 0x1aac35286a10c86 0x9f413a84c10686 0xfb40a283ef04e2 0xb644de87b4832f) (w 0x24fc29485ef030a 0x9d636986d50d82 0x1f1c2a284c514d2 0x26041c78a670f92)) (q (w 0x65e2af83ed032e 0x2e621f7c2d911ed 0x1ed457b847b088a 0x9d42b9850507de) (w 0x151453387c9098a 0x1f0c4c087c7071e 0x4542af819703ea 0x2ec05880cb01ea))))) (q (q (q (q (w 0x65e1f680830182 0x2624093854f0aed 0x5240a086650c1a 0x22843e482130436) (w 0x299c497827903ba 0xe41c784771106 0x1d8c3c089810222 0x1de213ac7c10f72)) (q (w 0x11dc088855f0686 0x9d40a281f503ba 0x2c406583ed032e 0x1c9a0cbc0c10176) (w 0x9d60c2818f137a 0x7bc11b821b166d 0x96c12c84f303d6 0x191c35a81d303b2))) (q (q (w 0x9d42948a310c76 0x299c2a28739098a 0x157c01c838f0e6e 0x1cac399871f001e) (w 0x77211bc1450226 0x8dc23b827583e6 0x68c3e343ef828a 0x1ed449f8a59058a)) (q (w 0x2ac410782190cc2 0x299c13c8a190f92 0xe3c23b876312f6 0x1c8c4c08113021e) (w 0x2c4065819707de 0x15020cbc0c10176 0x17bc0c287590a86 0x229449f81d314b2)))) (q (q (q (w 0x7cc186865f0cc2 0x6141078a7e8a43 0xb3c3a482c1057e 0x5140f98521058e) (w 0x153e28284ee8a43 0xfb40fa83430eb1 0x148423b82370abe 0x1d141c78a6709a2)) (q (w 0x10e406581971796 0x30405d80b109ce 0xfbc0fa81dc832f 0x44423b8981028a) (w 0x11ec1c787430cea 0x32c0cb8481092a 0x30405d80b111ca 0x65e19280f3021a))) (q (q (w 0x112420489a507ad 0x11dc088823788fe 0xe3c0a2847b04ea 0x24343e6875f0687) (w 0x30405d80b10196 0xfbe19280f3021a 0x1a743ae83430f95 0x30405d80b10196)) (q (w 0x65c19280f3021a 0x8dc23d434387de 0x1ab4322800e846f 0xe341c789810e86) (w 0x32c0888113046e 0x43406080bb0162 0x184e1a1832501e6 0x148231ac89b1301))))))) (q (q (q (q (q (q (w 0x2822290c14504ea 0x1f243e38b670dee 0x299c23d84810a42 0x157c2678635071e) (w 0xd0c309847713ba 0x30419283ef032e 0x32c08680b10176 0x22720cbc4e701e6)) (q (w 0x2e9c54443258512 0x1114224840907ae 0x7cc19287e508fe 0xe3c53387dd09ce) (w 0xc963f384ab0fb2 0xc9423b8111046d 0x1d1c2af838f0fc2 0x1f6405d80c10f0e))) (q (q (w 0x65c06587b30956 0x3cc08680f311ca 0x16041b686e8832f 0x12043f185d70b32) (w 0x141c20084c0864b 0x1c940fa83250fca 0xf5c1ec836b07e2 0xfd42228449098a)) (q (w 0x11fc3f184811276 0xe3c3f08a6708f6 0x2ec06087870abe 0x1ecc25587d9021a) (w 0x3cc47280cb0fba 0x26f44f04325832e 0x253c3fe4343830a 0xd0c53f820f0432)))) (q (q (q (w 0x22e21a1c61510f2 0x1ce4283827f098a 0x5141a181f50e76 0xfbe262867a8687) (w 0x1ce40c781f51501 0x8c415f83ef0ff6 0x177c2dc85f104e2 0xd0e0a283430bae)) (q (w 0x8641f7c9b90b09 0xafc12c87f90c8e 0x16e42f882710462 0x21d42eb85df0b32) (w 0xd0c39b8873067e 0x11dc08983f306d6 0x51424080cb04ea 0x1d740fa89208687))) (q (q (w 0xdac1f8867b0e36 0x1d643ad893b098a 0x24540a283430eaa 0x9c41b1434387b2) (w 0x177c2cc85b90be2 0x1c8c19f87cb0bae 0x24ec262836b07e2 0x1f0c3a287c90f8e)) (q (w 0x2ec05880cb0686 0x11241eb855f0902 0x11ec23f83f5088a 0x3cc472838f14ce) (w 0x29ea19fc325032e 0x139c06584ab1876 0x2dec20f43438a3e 0x190c0ba4363888a))))) (q (q (q (q (w 0x142c35e82130436 0x166430e84f3137e 0xd042258617066a 0x5d6262814509ce) (w 0x15417482f7034d 0x223c1d883b30bf6 0x111c5c9838507ae 0x214c1b181748767)) (q (w 0x206c42580b109ce 0xc4425385f882eb 0x16b430b85db064e 0xd8e4948b7b0222) (w 0x24a405d84ab02e9 0x100632181d282eb 0x65c19283ed02e9 0x1486255873082eb))) (q (q (w 0xd0c1d9836302e9 0x139c07980cb0a3e 0x14840fa81971252 0x51413a84770226) (w 0x26dc19f83250162 0x12ac3a94175867e 0xd0e25587be832f 0x32c19f819702ea)) (q (w 0x8640c78a7e82eb 0x1e2c0fa86ad0ce2 0xb14007855f187e 0x11dc0908c2f0226) (w 0x254c3a1814504ea 0x3040ba8981024a 0x239406580b10176 0x9520bac32501e6)))) (q (q (q (w 0x5d408641978432 0x158c42d417581e6 0x8641cd8256864b 0x9fc2ef886e867f) (w 0xcfc436436384e2 0xafc107892e867f 0xe6e088810108ee 0x156411882450bed)) (q (w 0x26f4174819b057e 0x1fdc1cd8237022a 0x1cd40fa8363067e 0xebc5df836b07e2) (w 0x111422483d707b2 0x11ec240855f08fe 0x1f143ab838f14ce 0x3042b1866f0fbe))) (q (q (w 0x32c0868a790162 0x5d419280f311ca 0x8de0f98afc81e7 0x5d40798563148d) (w 0x5d625587d881e7 0x74a19fc0cb0685 0x12ac42943438c72 0xece257882e86c7)) (q (w 0x184e1b7836708a1 0xda30ec2370e9d 0xd4452646358302 0x2a3c09e8145005e) (w 0x1aa231cc0cb01e6 0xa4422d86458a72 0x26bc1a484cf08ee 0x114c2278b271882)))))) (q (q (q (q (q (w 0x1044110820f04e2 0x19465c7826f04da 0xa3423b889b13cd 0x9c40658a8f0516) (w 0x1aa606585688cf7 0x22641488a0913cd 0xabc4ef865508ee 0x27a413482d904e2)) (q (w 0x6f409a85fb0466 0x1ad606581a50a66 0x1ba624a82d91641 0x19ec13486d11801) (w 0x15542a980071726 0x150c37488390cf7 0x54c1d986b50a82 0x1aa401689a3149a))) (q (q (w 0x56c536841109a2 0x27b425787ed0ca2 0x19ee1d9867a8d6b 0xfb4304861f00ad) (w 0xab426083a7011a 0x186c47d80f901ee 0x17bc38587090c4e 0x19ec4f4849505b2)) (q (w 0x61c0c685410a86 0x2a3c35486b5030a 0x1e4c40b80110196 0xb44d18a4d02a6) (w 0x56c536841109a2 0x27b425787ed0ca2 0x1944536847308de 0x1fb407582350192)))) (q (q (q (w 0x36c257876d01da 0x15e07989ed021a 0x279c52788b11411 0x195c0fa89ce811b) (w 0x6ec55189f10e5a 0x150423a8185034a 0x2345c98bb7070e 0x27b44f184d10432)) (q (w 0x1fb41d980cb151e 0x20e207bc0f3149a 0x120424a89e714e6 0x15dc26089210a86) (w 0x44c39681f507da 0x23ec369861d08ee 0x1af435d88910cd2 0x3dc61f84c309e6))) (q (q (w 0x8452686a90c72 0x114c227833506a2 0x1db407580cb151e 0x3b406d805713ca) (w 0x434064823513da 0x150207bc0f3095e 0x17640d285bf0aa6 0x57c5788131025e)) (q (w 0x27a207cc4d1133a 0x57e2a185531452 0x4bc1dd8089006d 0x57c2a081a5037e) (w 0x2e4c22b80f9005e 0x3ac1d980cb0886 0x864204846f08e6 0x15c4f286a913c6))))) (q (q (q (q (w 0x1fb406d876d046a 0x43406480ed095e 0x27b407b841109a2 0x2d942a0408981e6) (w 0xccc544815f0bf6 0xecc04484510692 0x278c10c840908de 0x8d4354841109a2)) (q (w 0x11cc06480db0eda 0x1fb402b89e501ee 0x43407680eb095e 0x23406580f313da) (w 0x32c54784e7028a 0x3dc20889e30432 0x43407684af0fda 0x3cc02b89e513da))) (q (q (w 0x63c2ae8a8c8113 0x192c48c81d301f3 0xdc40fa863904aa 0x11dc089845b0e5a) (w 0x32c5478a4f03d2 0x1db43c98817105a 0x86420480c901b6 0x1fb407b841113c6)) (q (w 0x27944f680ed095e 0x2245268b6f00ae 0x57e079810d046a 0x2a340c789d113e1) (w 0x44c396855d03ea 0x7a20c3c0cb151e 0x32c54789ed04f2 0x18d4281418d93ca)))) (q (q (q (w 0x157409e86390996 0x63423b8113030e 0x2dbc0af84570e9e 0x278c0448a4d06a2) (w 0x15c4f280f70822 0x205c3c987ed0eda 0x3b406d84af105a 0x27b408680c9046a)) (q (w 0x3cc4f68a7901e6 0x164c2cc85ca80af 0x279c5278257041e 0x3cc06189e50162) (w 0x23b42ee408980ae 0xd1c19984350b26 0x2245c9887f09ee 0x1b2c362864f1132))) (q (q (w 0x30fc26184cf0a5a 0x29dc23c80c30766 0x2a3c0c782a306ee 0x11fc1c98a8d0196) (w 0x2ec0608a33020a 0x22607989ed00ae 0x192c51185450a55 0x27a421a896f04ae)) (q (w 0x27b41a38c150666 0x2a3c0c781050162 0x27944f182190196 0x2e4c22580570186) (w 0xa9a07bc0f30766 0xcd407b8a4d028a 0x32c5478b930896 0x278c10c80b10766)))))))) (q (q (q (q (q (q (q (w 0x3cc02b80c313ca 0x16642fb89e881ef 0x150c16385cb072e 0x242437a852b0556) (w 0x192c323892d1446 0x3dc4f38a4f04ae 0x63c04489e30432 0x279405880cb151e)) (q (w 0xddc53b84790186 0x41423f8393151a 0x15c05d80c11466 0x133a044c0f313da) (w 0x10bc54c887f09fa 0x286423b82e90952 0x90c16381010462 0x274c16282c1041e))) (q (q (w 0x29dc1c980530112 0x2c44f6847f08f2 0x28cc06189e5020a 0x15c4b380bb0182) (w 0x166c1f7408981e6 0x17dc12b89e90c8e 0x14442ac89e7149e 0x30c4f280b10a06)) (q (w 0x278c02b844907ea 0xecc19984110996 0x3cc4f680890812 0x57e0a2899a81ef) (w 0x3dc19385db0a39 0x132c0af8a4d0a06 0x57416081a3151a 0x4d41218241048a)))) (q (q (q (w 0x2a3c10782310262 0x279408280b10196 0x2ec0608a330186 0x15c224844507ea) (w 0x27b4044841113c6 0x196c4f440f781e6 0x197c185847705d2 0xb1c323892d127e)) (q (w 0xbb428a800a82bb 0x1bdc2e441879276 0x61c4f4859b0cb6 0x96409e85030a0a) (w 0x27b44f38a4f02ba 0x61e24082c70766 0x2a7c12383110531 0x17c45d8418d8bb6))) (q (q (w 0x5744f78a4c834b 0x2a3c4f38a4f030e 0x6940c684810196 0x14c0cd84cb08f6) (w 0x3dc16282bf0346 0x30c4f281050162 0x111405d80c11466 0x278c20480570892)) (q (w 0x3cc4f680890822 0x127417b805c81ef 0x196c0c289e900aa 0x191c484893f0556) (w 0x6344f38a4f04ae 0x27b4240846d034a 0x286423b81130222 0x27944f18219058e))))) (q (q (q (q (w 0x16640c6415d92ce 0x1b9412b8585149e 0x63c15586551206 0x57423d8393151a) (w 0x32c54789ed058e 0x27944f1821907ea 0x61e288826082bb 0x150c2f28b4713d1)) (q (w 0x26e429582ab0b0a 0x192c3238a231212 0x29340c38a4f04ae 0x2a34265818f02be) (w 0xddc1c483930666 0xecc0658a8f08f6 0x30451981050162 0x112422283f50176))) (q (q (w 0x3dc4e982190812 0x27b4044841113c6 0x3cc02b80c313ca 0x7040e5805482bf) (w 0x27a424e8558830f 0x191c4dc85850b36 0xfd40588a4f04ae 0x279407b89d30432)) (q (w 0x10444f189e70186 0x2240af846d030e 0x3cc0608a3313da 0x63602b81050176) (w 0x51402e84af0a7d 0x15742998a4d00aa 0x2a3c2fb8187031a 0x10240ae89670196)))) (q (q (q (w 0x2ec0608a33088a 0x12742cc846d020a 0x16142cd89e90942 0x293c12b86471372) (w 0x274c10c83f50162 0x15c06189e501ee 0x22420889e313ce 0x6360af80f313da)) (q (w 0x16120f4c2cf1431 0x240c3728257167e 0x986257876c846b 0x1540c282ab05b2) (w 0x11dc08884a9076e 0x29320f4c9e903d2 0x9c40a285df0a22 0x32c547825704b6))) (q (q (w 0xa5411b8476854f 0x2a7c2fb81870016 0x26e42c285990bb6 0x7a449d82a70c8e) (w 0x63411a86630caa 0x8640ae815f08da 0x10244f180f713a6 0x2241fa84450822)) (q (w 0xecc0658a8f13da 0x30c4f281050162 0x259c05d80c11466 0x98202bc0f300ae) (w 0xb3c16c84770222 0x3ce2a285288113 0x63c15586571446 0x3de04480cb151e)))))) (q (q (q (q (q (w 0x83c4c680250d71 0x15c08480cb01ee 0x275207bca4d098a 0x3dc4f289f30432) (w 0x15c02f818f0112 0x3de52680cb151e 0x26e429689950b0d 0x13144f9863b1462)) (q (w 0x306c53b89d682bb 0x90c11884131442 0x5740c282c50582 0x15c083805f13ca) (w 0x27b44f180cb151e 0x113c0138a6082bf 0x120452c418d88a6 0x41c519804d08f6))) (q (q (w 0xb1c4f689e900ae 0xc44185847683d3 0x7a4012826d04e2 0xb141608227058e) (w 0x3dc4e9815f020e 0x1c0c375866913d2 0x6341fa85870dc2 0x293426280570212)) (q (w 0xa444f3415f93c6 0x61407941e988ee 0x161c3738a2302be 0x15c084818d07ea) (w 0x27a44f18a4d098a 0xafc02587ac81e7 0x274c079820f058a 0x41c06589e301ee)))) (q (q (q (w 0x3ce28f89e900ae 0xc442be854f0bb1 0x8dc24084770bda 0x2e4c1c3896708f6) (w 0x226435b865f072e 0x18ec31e88a5127e 0x11444f2814513e6 0x28cc012802704de)) (q (w 0x61402582c71762 0x17c10782c5057e 0xecc0658a8f020e 0x278c2098409149a) (w 0x10440798a8d13d2 0x27b402b8109031a 0x13c41ae84c081ef 0x12042f7854d0a12))) (q (q (w 0xe1c4b3847b04fa 0x135c2d085a31726 0xe5c12a811d063e 0x1adc47d85870b0a) (w 0x26e449f88991206 0x27cc31d863d0c82 0x9bc16389e5028a 0x2a3c083805f057e)) (q (w 0xfd452683b30196 0x3cc54689e913c6 0x940c280f70822 0x12c519802708a2) (w 0x4244f6818d0826 0x115c508415f80ae 0x91431e8899072e 0x8c44f981310482))))) (q (q (q (q (w 0x32c547805f13ca 0x27a44f18413149a 0x15c084818d0822 0x26ec4f3423593da) (w 0x87c13880070526 0x11440af823504da 0x6745198025004e 0xfd41d981850096)) (q (w 0x2a344f489e30826 0x4240c6841101e6 0x57e07b89ed00ae 0x161437086f51159) (w 0x278c1fa8a4d0b36 0x63420880f713d2 0x3de02b89ed0212 0xe1c23d83b50a81))) (q (q (w 0x2e4c30989a6846b 0x279c130c2350666 0xecc083815f01ee 0x3cc54684d10812) (w 0x15c084818d0822 0x98454640f793da 0x41c20884d101e6 0x27b40c684090766)) (q (w 0x2802079c0570212 0x2a3c0a28219149e 0x945c7415f8196 0x166c0af4261982e) (w 0x27540ec415f93ce 0x8640af80f3030a 0x22413089e5028a 0x17c4f480f713a6)))) (q (q (q (w 0xfd452680cb151e 0x63420889e30826 0x3ce4f680570212 0x2a3c52681450119) (w 0x104c13089e50432 0x63420889e30196 0x274c4f680570212 0x16143098912811b)) (q (w 0x2a5c4dc83331726 0x26c412a8a8d0c8e 0xfd41d9810700be 0x2a3c52681450812) (w 0x104c13089e50432 0x63420889e30196 0x274c4f680570212 0x177a07bc0f3011a))) (q (q (w 0x57e1998b930c26 0x2a340aec18f02b9 0x3dc138815f152e 0x9844f28219011a) (w 0x2a3c083805f13a6 0x102452683b30196 0x63420889e30826 0x27b407980570212)) (q (w 0x11ec0d282c0811b 0x9c519804d0096 0x2e4c30984510bae 0x10241d981070666) (w 0x4240c684110826 0x3de04689ed00ae 0x32c07b8a970ad1 0x27b40798057020e))))))) (q (q (q (q (w 0x9c22d845081ef 0x127423d804d1466 0x104c2048107064e 0x3cc02b8109031a) (w 0x17da0afc0f713da 0xb0415f85330da2 0x16742cf891084c3 0x4fc26d81b5074a)) (q (w 0x222c2ba85790b0a 0x1b844c4820f03ae 0x199416288a51122 0xc3408c81850cbe) (w 0xba423b81f3138a 0x141c3548261058e 0x32c547810700be 0x10444f183f5149a))) (q (q (w 0x3dc4f3808d01e6 0xecc0af833306b6 0x4244f6818d0812 0x12bc396408d80ae) (w 0x3de16089d281e7 0x114c2278347183d 0x75c1b6864082bf 0x184c1a38503027a)) (q (w 0x7d41d9805f1276 0x3cc1f680cb151e 0x132c23d848100d2 0x134533808d0aba) (w 0x15c08489ed020e 0x63c16380f684c3 0x190c49f81d514b2 0x27a453486df0daa)))) (q (q (q (w 0x12042ae8a8d04c2 0x27b4083805f08f6 0x7d4025804d011a 0x3cc1f680cb151e) (w 0x27fa07bc05700d2 0x17c044898d01f2 0x7d4012841113c6 0x104c519806d01e6)) (q (w 0x4241d9808d02be 0x15c07b89ed020e 0x9b2044c0cb151e 0x8c4186859b03d2) (w 0x83c12182c70b0a 0x7540c282c50582 0x1b4c33486430dc2 0x140c28285750dbe))) (q (q (w 0x157454684cb0a8a 0x17c4f4808913a6 0x9420889e307ea 0x1b407981f5004e) (w 0x2340af84131466 0x27b408381090766 0x32c547805701ee 0xeb43438b468113)) (q (w 0x184c199893b08f6 0x9c01284cb0a06 0x28cc044855d16de 0x57c20884090826) (w 0x27b41d9808d01ee 0x22602b8109020e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,846849518089057877544720253000),(14,11677712430),(43,14429569119),(68,14430093407),(71,18943649108113574266252607040392806434),(101,1433695),(125,6288294749438710112992674367979542),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(157,194621209362531),(165,10847144907794660253702),(166,10847144912192706764806),(174,36390740160449585979594182511202525198),(176,1035923583082487942),(177,1035927981128999046),(178,1035927981531652230),(186,119858982019126),(195,8744666513181148037259),(196,2170465435547780508135207559380998),(198,8486470663288824971407),(202,2150183021712667094620374800023562),(203,11437499272096421175334),(210,1103514964445528253),(211,1053944579064430763),(212,1053937981860438154),(213,1053944578930204810),(214,1053944579064422538),(238,2398324453952576495638),(246,120410617757883),(252,73146911988719982226849931),(279,837769598330101906),(280,1089971177462849682),(281,1089973376486105234),(282,8670987648569556943002),(283,1441187618577834009),(284,12618090912057635037206),(314,2398324453402820681750),(333,136352328261814),(335,136351858475181),(340,12618090912057635037254),(380,66526762246200),(382,1094503367748239538),(383,75263602093181566812913712),(384,15369437304),(393,4612167947572344217617),(394,981902926401323098),(401,869297544769175725),(402,15369625702),(415,14630510638),(416,8929206035155875651785),(417,1445681871819456550),(426,977398780709625990),(433,133055537627231),(447,12175256455500821782538),(448,130307833110700),(461,4482875559437732340836256847175702),(463,1630361895557636173),(468,13318999609771288756258),(486,344404639948950028715977774019962511376520),(503,1878064824006098994),(507,2028466291749516060052333485178886),(509,128108541313201),(511,134702725243050),(512,1950085030084952102),(514,12470404365078758055954),(515,1067481768373346442),(519,990912328840200339),(529,57180913270801),(560,66527366463544),(571,12885680192),(589,8412701696994047139994),(593,1139536064882999453),(594,139104060383445),(611,194620672491619),(612,194621209395299),(613,16242262243),(615,15705358563),(617,1859759),(646,1657391190573965353),(647,13282196222757367775272),(652,136355080093896),(653,128108541313192),(654,136355079848104),(656,119856431882256),(678,2535571101611267883558907536539682),(680,2515288693821595256373964144181282),(684,130307833036972),(685,138554371711148),(722,14020088512500382261301),(723,13724918087124272185396),(724,62476231120297846563905718228315865154),(725,13724936103172250435636),(728,1121529913046163637),(733,1135043461982863540),(734,1117027414004367540),(735,1135041812513849524),(736,1135043461982617780),(768,3539038),(769,14351864145614343323654),(770,17115838850114959986196219847254360074),(771,14499438098204019736582),(772,14647012050793696149510),(773,14315123789751604543522),(774,14942159955973048975366),(775,1139544311153000629),(776,15089887040847405711394),(777,128107534688406),(778,299613832073013721411117850646),(779,9187577553475574890696),(780,2810167),(781,3547451),(788,12212194965348715659298),(789,14794739135668052885538),(790,3187043),(791,3187015),(792,990912328437547147),(793,3186983),(795,3724368744495445259213762556098501381221564482),(799,2482270),(801,3547439),(802,8670992152169989972178),(804,309517351981490918034218803214),(807,3547447),(809,423371354281492506),(814,80273610948675),(820,3547457),(821,14942313105852063088706),(822,544992186069549112),(823,1035908187906162790),(824,1089951383434608754),(825,15052993570294320398402),(826,702641815480746012),(827,995415378108162204),(828,972895730502123655),(831,3383631),(832,2810191),(833,423382350740144142),(834,3514703),(837,3383639),(838,23019110492),(840,3514711),(842,3383643),(843,3416411),(845,3514715),(846,1116972981198831736),(851,4612172458869559615517),(854,1053922586415644778),(857,1035929630799093894),(859,3449191),(860,8486326530506415587462),(864,3383659),(865,32342381569822541354450958),(867,8634112159971199967296),(870,11142297321521979711530),(872,136355885244595),(875,968389382498336911),(876,3023169),(877,423388948615282714),(878,3023201),(881,1364653915589197874),(882,3449203),(887,3039575),(889,136355885326525),(892,544992185935134737),(893,69519986937908557633470598),(895,826976288808761382545797021775),(896,837771247530205330),(898,563013732344250460),(899,1103484725191131290),(902,51681409073200),(903,8634062630277010899082),(904,113809789468811),(905,3440734),(906,3473502),(907,4243215059397970157647),(908,9003105606939157643476),(912,824256598411174023),(929,80273610948632),(944,8412526043962317013138),(963,819735405792378934),(965,837749804301860922),(967,968379483135492160),(968,1441187618846343197),(970,927821796849270862),(972,963869287847886934),(973,981864992377716826),(976,2842718),(978,1053937981860438171),(980,8486452634045029662867),(984,1135006073687965820),(1087,1094495120471548102),(1088,13429788191944845393964),(1090,105564794388529),(1091,1504246261309063238),(1092,1121523865061171369),(1093,196819561537603),(1094,196819561537571),(1097,31131869222130632009891854),(1099,563001634830286877),(1100,3449209),(1101,544992184123195439),(1103,9335151499467107565724),(1105,136354006204625),(1106,3383599),(1107,8966176068551893532811),(1108,1040449725517127830),(1109,544999332895129656),(1110,206716307144807),(1111,3383390),(1113,66528238878776),(1114,2891870),(1115,770128),(1117,3383611),(1118,126453501706321),(1119,3481959),(1120,1914086473058533414),(1121,8634026588833729331347),(1122,66527433572408),(1123,66528238952542),(1124,1058466873409683663),(1125,100615380738099),(1126,1040450275608158358),(1127,59380607991888),(1128,57180913532976),(1129,1026937277300465809),(1130,1094478076094898346),(1131,175926222979119),(1132,3506270),(1133,23623090193),(1134,14631485535),(1135,11142315338119512449038),(1136,27649622096),(1137,1094477525801844870),(1138,118209782169742),(1139,11806479192865622130736),(1140,1135043461982617785),(1142,837771247731761298),(1143,139104596893867),(1144,5132053817913626334644123978662043),(1145,1139547611231568050),(1146,851266649557827642),(1148,963850593868234838),(1149,3514721),(1150,2892097),(1151,3481935),(1152,2744623),(1153,3449143),(1154,544992184123121689),(1155,2892123),(1156,3416379),(1157,3121499),(1158,1134987379708313724),(1159,864771402066083904),(1160,2028448957264014187371642338213922),(1162,1139531116141191322),(1163,119856566493279),(1164,3481903),(1165,1445681871819423758),(1166,963850594203779167),(1167,16616688732438838669006218255830958086),(1169,117659421892654),(1170,105558351282222),(1171,118761685926023),(1174,3383607),(1175,2398324455052759212054),(1176,968391031765778567),(1177,16980418780),(1178,3449175),(1179,423364756406321166),(1180,1040432131183337622),(1181,1139536064883155144),(1182,8929215044004330725581),(1183,3416445),(1184,113811198787734),(1185,14315123807345938333762),(1186,16980418748),(1187,1139547611231617208),(1188,869297544769192109),(1189,133606032556210),(1190,16309330098),(1191,1139516821147631770),(1192,842270997189091467),(1194,3468397749161574137885),(1195,120409073827982),(1196,117660227199034),(1197,864771402401169472),(1198,824241204979908742),(1199,102814740168794),(1200,96217603424395),(1201,102816082477195),(1202,1139547611231699122),(1204,2398346971951317434382),(1205,13023824698389683585038),(1206,1139547611231748312),(1208,990912328639307915),(1209,8929260079443331440723),(1210,1134992872366907451),(1211,8486340029205837258813),(1212,8929206021953145167936),(1214,9298212941231439749181),(1215,2629726),(1217,16309330130),(1218,869297544702107818),(1219,16711983288),(1220,3481969),(1221,14295900304),(1224,1441187618644942865),(1225,31132238184038102347161614),(1228,70730241067212230855090314),(1230,1035929631336022183),(1232,8486484158686758821927),(1233,972895730300936330),(1234,1135028616361025692),(1235,9298280542513307254996),(1236,1139544858761240749),(1237,4612167954170420625456),(1238,102816753819802),(1241,73450877460088965743984778),(1242,1094477526070509718),(1244,3416435),(1246,73147133372170714242826386),(1248,9150639008432972570679),(1249,963817603619823671),(1250,2398346971951317467150),(1252,1661896989224960060),(1253,1094477526070542490),(1254,13651153631026661179442),(1260,11806880024777732882487),(1261,1135028616293875868),(1262,136343804387383),(1269,120960977617083),(1275,7896071206908717375543),(1276,1693419988129865753),(1277,13208332681418425950255),(1281,14362984543),(1282,1441218405574565936),(1283,202317119217681),(1285,96723400612530075793367096),(1286,869297544030929050),(1289,1117010361103884343),(1290,986406529451647123),(1291,1117027414004408500),(1293,1139531664621740211),(1294,8154447284909110681770),(1295,139100838338653),(1296,990912328639144083),(1297,3481963),(1298,986403781007851663),(1302,11585073225236054728730),(1303,13355929156954310008879),(1304,3416427),(1306,1103514963975757970),(1307,13355960682153647882282),(1309,139102986403949),(1310,1950091627960090666),(1311,120409074057386),(1312,11437445227251558137903),(1313,119859250454586),(1315,126458467762271),(1316,128657491050591),(1317,1139545411738575036),(1320,113809252540462),(1321,1058466323049865370),(1322,8633918497494601515146),(1323,1139544860908855483),(1324,1711436585058926652),(1325,7896008195550892179510),(1326,9150449786876590481433),(1327,113810661916807),(1329,8486470663288824971398),(1330,1711436585663029340),(1331,1094495120404332698),(1332,1657393389530382384),(1333,7084252354570109820987),(1334,118211594215559),(1335,1026942225639637192),(1336,936862535503896711),(1337,1139547611231781084),(1338,7084387452663326171179),(1339,120410617782426),(1340,120410952851598),(1342,968389382498336903),(1343,31131869222131182101413910),(1344,16926990832651539952484374),(1345,8485795039221945589799),(1346,1116998273120764077),(1347,1090000867967975594),(1349,9039899997201130422428),(1352,963886330949066886),(1353,73450324125320197769977990),(1355,1139539913039519898),(1356,133605831188693),(1357,1094498968963555482),(1358,1121530462063894697),(1359,136905573990569),(1360,1135041812513890484),(1362,1094498968359362743),(1363,563016481593081912),(1364,770140),(1365,563008783602286640),(1366,68725584314442),(1367,8634067138824709456076),(1368,1441220604597829661),(1369,486432744583692336),(1370,120409141239986),(1371,1630371791766306890),(1372,47834125090838),(1373,1099011914909311159),(1374,202317388111945),(1375,43985767317574),(1376,1544765462205054998),(1377,102815746965565),(1378,1810526),(1379,3407966),(1380,8389378077),(1381,8966176069101918019757),(1382,1024091),(1383,8966176068551625236614),(1384,423370803921633306),(1385,73146875104243433853862034),(1386,423369154989801494),(1387,13208765036330985783399),(1388,8486475169637500305608),(1389,193520355475535),(1390,109413756493959),(1391,1121523315305275561),(1392,202317387915312),(1393,6308986960),(1394,8486331036855090659496),(1395,6308986959),(1396,1612355193965133894),(1397,423388948346847254),(1398,1121502422369616022),(1399,8389353552),(1400,1049465172316979367),(1401,9187523501482879549624),(1402,76171477315282266889027794),(1403,986403780672577675),(1404,59379936526353),(1405,62266099870727869073277062),(1407,101167352135815),(1408,981897982156300443),(1409,95667175825457),(1410,990912328303329419),(1411,106115020234926),(1412,133605831123122),(1413,1121523863249158325),(1414,1139544861848600780),(1415,103366643826845),(1416,1012672734756945604285477224482),(1417,124806851911818),(1418,51681409040432),(1419,981904030141407383),(1420,1053937981860438159),(1421,134156727500883),(1422,8043618171440365387911),(1423,145657470096019569166547312004427082432546),(1425,133603012305043),(1426,1139540462862344379),(1428,8929070911221921120426),(1429,2941275),(1430,51681409073208),(1431,15680155844453767626766),(1432,1139531666299707580),(1433,12617996332616565317657),(1434,120960977551547),(1436,1657393389530579024),(1437,76473745623141674552754376),(1438,76473745632148873740386504),(1440,563001634830377008),(1441,468418346074177584),(1442,1035943925054292115),(1444,103366642786331),(1445,968389378673074311),(1446,28790472784),(1447,770127),(1448,8929206035155875692742),(1449,1139544311555875029),(1450,1139544311555596466),(1451,9335169527061367455955),(1452,1000292125438272184708288053282),(1453,8929061902373466046630),(1454,1121502422705299632),(1455,23623090255),(1456,136354006204615),(1457,21542715484),(1460,1058466873409224843),(1461,626468389012561405766419038346),(1462,1139516821147566234),(1463,1040450275608019079),(1464,1089975025887764626),(1465,73146911988722182323912850),(1466,8929066404872709161106),(1467,1058449279075721355),(1468,226503757856816),(1469,9335174024063388156117),(1470,828762947153215635),(1471,1094498968963268755),(1472,1053958323832209555),(1473,73148646126798443791212718),(1474,1058452027854921882),(1475,70730278001249820706291850),(1476,1094477526137757862),(1477,13761721467540317995042),(1478,1139544861915447469),(1479,8929061901822569136274),(1480,8929264565456209068167),(1481,1121521666105204940),(1482,1040450275608289415),(1483,1585335794620080208),(1485,1441220604597854264),(1486,1441220604597854256),(1487,1139547610493149365),(1488,616564265785070719723181252782),(1489,1139539913106481325),(1490,1139547609687875765),(1492,1103511116020621519),(1493,522480785271013458),(1494,842273746773524627),(1495,968376736504135827),(1497,1630433364417462314),(1498,1139544862049927341),(1499,130306826453197),(1500,76473745663674071132086487),(1501,14564376781),(1502,1121530463204868153),(1503,8412701700842472407194),(1504,1094478076094898330),(1505,1657393389530579023),(1506,1121529911972421813),(1507,104575551798932480008347677),(1508,101167351906355),(1509,680119419028553752),(1510,15089887047994768236578),(1511,2434178864865468816033824912195636),(1512,1026942225639629000),(1513,2434178864865468816020628893401122),(1514,1121529913046393045),(1515,1094477525197996179),(1516,1094478076094660755),(1517,972895730904776839),(1518,1089990971155439762),(1519,1139531665762771132),(1521,100066094661648),(1522,846779546028163211),(1523,1360181098931675150),(1524,66196621656182437750923407),(1525,9150404751430072582169),(1526,1000292125770471208420668547106),(1527,14020088505352482938909),(1528,1058448728715903115),(1529,8523422700980582056135),(1530,1441187618846318617),(1531,102816485294234),(1532,1012671525831125987457279295522),(1533,986391685037899933),(1534,133605831155925),(1535,981904030141407378),(1537,120960977551507),(1538,120411087610010),(1539,1094478076094881962),(1540,842273196279382070),(1541,1139531664621707437),(1542,103366643761299),(1543,963870385949991046),(1544,138550679658550),(1545,7933036814230610911367),(1546,9335079442422691332250),(1547,599232499111764944048062873734),(1548,1103514961828012178),(1550,1950085030084952078),(1552,8412701704141543784598),(1553,9298023808193931870364),(1554,9298023808193931911324),(1556,6899906535768877908119),(1558,73148055835491134084399250),(1559,98416425255046),(1560,14020088509751536091181),(1561,69521315270132641979064454),(1562,9731563584),(1563,1094498968963571890),(1564,1094498968963571893),(1567,73450582456316567458594962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545692,get4 s2545692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2360c282c71389 0x75a079c6130a31 0x290c0a282190dc6 0x1ae446184c502ea) (w 0x105405381f506c6 0x245c2908a49148e 0x1d402f80cb067e 0x114c1fa856300fa)) (q (w 0x15c084808907aa 0x3e610c815c81ef 0x19bc07c82c50f15 0x48452887870d5a) (w 0x2fa4338895d0246 0x158c1e980f714ce 0x424083805f0abe 0x15c044807d00f2))) (q (q (w 0x15c065892280af 0x5762af884281ef 0x57e02b8a030626 0xb6424a864902b9) (w 0x57c23b81110ede 0x7d425680571406 0x11fa0afc3ed01ee 0x17ec21a85ad083a)) (q (w 0x23bc00480eb071e 0x5d60d381ad037a 0x11d40d6c4810981 0x1764380810c83d3) (w 0x29cc2d6846f0b22 0x2840864261883a 0x10a45bd42a781ce 0x163a130c2a704c2)))) (q (q (q (w 0x1314422833f8b5a 0x9840f483770d86 0x14142838543108e 0x23ec3698a070aee) (w 0x63c0ea8641114a 0x158c26788431082 0x7d4256883f0abe 0x128423d41e987da)) (q (w 0x63c0ae426181b6 0xd8e16689c5068f 0x25640af81e91091 0x12b402b88dd1406) (w 0xc1408a415f81ee 0x224c3eb41e98106 0xafc0c2820f0452 0x7a423b82e916da))) (q (q (w 0x126420e85631082 0x98423f847b054e 0x43405880f71406 0x7a602b88dd01da) (w 0x210444980bf0fad 0x158c0c2820f185e 0x2c41748b6d057e 0x15c4fb899286db)) (q (w 0x23e21c3c47701ee 0x21021cbc0bf0172 0x1f5c1c383a78ac6 0x7a41c7836d072e) (w 0x3b408680f71406 0xe9a0f4c05711ba 0xe1e0eb836d828a 0x210c53486df0c86))))) (q (q (q (q (w 0xe6c4d243b3871a 0x23e4015875107ae 0x11fc23d82a70856 0x2c407b8a030766) (w 0x212446e80ed021a 0x61402a439b80ae 0xeee0018c0e8767 0x3b408687d70736)) (q (w 0x27221cdc05711ba 0xafc2a28a69058e 0x107445382291086 0x2bdc23d84810856) (w 0xe6c05c8397071e 0x3b408681e91092 0x15c46e8a0302be 0xfb407b81f5095a))) (q (q (w 0x29c2b187a882bf 0x7a608383d308fe 0x11e21cdcb6b057d 0x21241cd80a7035a) (w 0x229447d86d314d2 0x210c1f681f50c82 0x7d42568387095a 0x1f5c03c81070abe)) (q (w 0x57c03e891d03d2 0x32c50188dd01ee 0x280a0d6c057095a 0xe9a1c3c0570abe) (w 0x1f5c20b884501f2 0x25641c38a251086 0x1f448e81e9035a 0x280c065815f020e)))) (q (q (q (w 0x12b407b805711ba 0x15c1b18a0281f3 0xb120afc0f703e6 0x197c10788a517ce) (w 0x6b60f98237125e 0x8a415f808d0589 0x2bdc23d842b083a 0x1f5c05c8397071e)) (q (w 0x3b408680b1035a 0x1dbc0f9815f0fde 0x44c08784770ea2 0x280c07c872f00ea) (w 0x12b407b805711ba 0x57e2b184ce81f3 0xafc0808a8b0b22 0x11ec215841d0452))) (q (q (w 0xe5c1c78af70336 0x6b6076810d0172 0x197c452836d03a5 0x1d420f4c2c7061a) (w 0xafc1078363925e 0x2c40d687d703d2 0x6b618280ed021a 0x3b408680b106c5)) (q (w 0x1074215847a83d3 0x8a41c7836395ee 0x7a41b6c7d7072e 0x6b4162820f013e) (w 0x21220d6c0ed021a 0xafc16382e91356 0x1204215841d0452 0xe5c1c78af708f6)))))) (q (q (q (q (q (w 0x280a0f4c0ed0172 0x6a2268c0570ac6 0x83c13882c51292 0xe9c0a28a7f1502) (w 0xfb40f487d70776 0x6b423b81130e5e 0x210c07b8a030196 0x43405884ad070e)) (q (w 0x237407680f900be 0xfb453441ad80ae 0x2db4397884903d3 0x197c18684770226) (w 0x12b4325892d1312 0xdb21d3c2c1058e 0x83c04f83a704b6 0x6b40c281d1058a))) (q (q (w 0xe1c42180f71406 0x17c08680b1095a 0x15c46e80ed01f2 0x7cc61a872e835b) (w 0x1be442341d183ea 0xc5c42082710522 0x17417b81c50ac6 0x44450183b70952)) (q (w 0x15c25681130e5e 0x1be4420405d8902 0x5d42b18271108e 0x69c0dd81bd062e) (w 0x29a416c89c882eb 0x61c0ba88490a8a 0x10ac02e8055034e 0xe3c23f847b0902)))) (q (q (q (w 0x237450180cb072e 0x3dc0e881ad12b2 0x1cbc1f681110ede 0x43402b84ad0226) (w 0x17628f80f900be 0x2a044238271128d 0x210425481450c2a 0x158c1d783f306d2)) (q (w 0x31c20e802b07ae 0x11fc23d82a70856 0x44c08888dd1406 0x17c08680b10ea2) (w 0x6b44ac818f01f2 0x1743eb80f703a2 0x14aa065c057095a 0x183451881270a92))) (q (q (w 0x85c108863b04fa 0x51453f81d31502 0x32c1bb84d11082 0x1e5c0c7805d0fae) (w 0x6b44ac883d1032 0x184031875103a2 0x15c25681130e5e 0x17c08680b101ee)) (q (w 0x12b4501815d01f2 0x51452d405d80ae 0x123c2604061827a 0x14242a386110ce6) (w 0x1b4c50385770a16 0x74c32088a511f6 0x83c16882d500c2 0x20643cb82b1055e))))) (q (q (q (q (w 0x63c1f684ad107a 0x211c57687d680c3 0x74c283813d028a 0x195c4c48919140e) (w 0x63c2b1884100c2 0x324082815d095a 0x44c3b7872f00ba 0x6b44ac8a030222)) (q (w 0x15c07b84ad03a2 0x22ec1a382ae80bb 0x1dbc166830d0cbe 0x237450180c901b6) (w 0x12b40e881ad12b2 0x17423b805701ee 0x1414281884080c3 0x15e409e84c309d2))) (q (q (w 0x1b044c481d30a5a 0x18e32f8665114a 0x452065c3970219 0x19c069808301ea) (w 0x181c00086210c4a 0xaac00a803b0122 0x229445d81d3055e 0x1174257830d0cbe)) (q (w 0x20643cb80f711ba 0x1f5a000c47700ae 0xfb40658063046e 0x1cbc1bb838f079e) (w 0x212408782610ea2 0x416682cf0ede 0x1841c38843031e 0x6b44ac805d08ee)))) (q (q (q (w 0x12b407c805f03a2 0x3dc02b88dd1406 0x99c05f8c2e8003 0x10ac20e405784da) (w 0x12645988c1480bb 0x4f40e940618652 0x24621885d880c7 0x34e10882d30555)) (q (w 0xd6207ac36706b1 0x13142c140f786ca 0x5762d68aba81f3 0x90c2a082b3045d) (w 0x154c2fa85f70756 0x11b4159854082eb 0x28720c3c5f50bee 0xad423d41ad8be6))) (q (q (w 0x14c429981ad0bf2 0x1c642ec88ed030e 0x5d41998b9306de 0x16b42c8858f014e) (w 0xba414c417597fa 0x138c180822f0bee 0x170c0ba81390266 0x16b42c8858f014e)) (q (w 0x155417885f682eb 0x23b412084e10ec2 0x5d42ed8a9f0bae 0x16b42c8858f014e) (w 0x20e4566882a82eb 0x6b619d83c6830f 0x7161f683e30e59 0xd4c01741d18af2))))))) (q (q (q (q (q (q (w 0x85e31f81d88423 0x9f61b780c108b1 0x75445286d303a1 0x1b402f8505110a) (w 0x7465fe827d021a 0x74413ec0010039 0x2b3c15983170abe 0x17540c281a10572)) (q (w 0x146c098822f02f6 0x16442c780a706de 0xb461f188ce83a3 0x61a169c145126d) (w 0x201a168c54305a2 0xf8c34142d5959a 0x48c017805f030e 0xb442a083770716))) (q (q (w 0x1c6422284430112 0x2bc42828175046a 0x1644053851b0302 0x2ff41b783330abe) (w 0x4a2044c4e10b1e 0x110c083802f01d2 0x8bc5fe8719088a 0x16442c780a70262)) (q (w 0x29c098822f01da 0x60457885910b1e 0xdbc0e8851b0112 0x1945f1408989c2) (w 0x4bc00e82570606 0xbc05883110532 0x193c47f83c900be 0xcec21d86930d1e)))) (q (q (q (w 0x2d34326418784e2 0x1ef40a283e304aa 0x61e13881870fae 0x74605b8ac11665) (w 0x8d642087df0eae 0x51412a86191665 0x1eec3ea88290e9e 0x26741608235030e)) (q (w 0xe3409185610a7a 0x83c1bb84730726 0x29c476827107ea 0x7443a741878482) (w 0x7463ea88290abe 0x18da168ca410039 0xf8c0478b970922 0x1e143e987db0fce))) (q (q (w 0x193c47f869f05a2 0x10ec349868f0d16 0x120459a408f8676 0xf8c32688fb096e) (w 0x74404787d705a2 0x61c2b0855f046a 0x11641ad836506e2 0x15ec28f845d0822)) (q (w 0x2ff41fa820f02ea 0x1764476800104e2 0x16442c780a70112 0xb444818712811f) (w 0x2e1414b8760830f 0x235c3e841d18482 0x1a5423380c903a2 0x2d7c355869f0cd2))))) (q (q (q (q (w 0x1f643d987e7090e 0x23b413887dd0faa 0xb4611b880c846b 0x1a5423380c903a2) (w 0x2d7c355869f0cd2 0x216c4388757090e 0x61c418884f0f8a 0x23c2af8561046a)) (q (w 0x176413888ed0002 0xfd410781750112 0x2262c8858f014e 0x222047c4950975) (w 0x30409140898aba 0x23b40e482c101d2 0x7341728298830f 0x157430b8613030e))) (q (q (w 0x9043b088ed033a 0x163c0538a9f0bb6 0x2242eb84e10b22 0x150458082c0830f) (w 0x7360ce81c70386 0x72c2a080470729 0x157c20881cd030e 0x6742ae8617064e)) (q (w 0x176c120876111da 0x16442c780a7153e 0x11e04485d709c2 0xa620c3c3e30789) (w 0x1384120847303a2 0x200a0e5c0a711da 0x15cc2ba83e303e6 0x74607682c0839b)))) (q (q (q (w 0x1c640e585410392 0x157430b8329008e 0x9042708761033a 0x176c54f85d711da) (w 0x16442c780a70112 0x22651e8600808f 0x7fc3b041cb859e 0x1c3c542358406)) (q (w 0x58a16cc7f50016 0xb620b1c1e50aca 0x3a416042d9801a 0x11bc215841e8603) (w 0x17dc21a85bc868f 0x243a1b6c5fb06b3 0x202c003800b001a 0x164458488e886e3))) (q (q (w 0x1dc03d890e870f 0x394074890e8717 0x203419d8804874f 0xf3e12382bc876f) (w 0xbc42aa83591745 0xfce1788b2886b3 0x16f223bc42b0835 0xed42ac44b79496)) (q (w 0x13462fc85f70983 0x7042ac451591de 0xcb421a85fb0a3f 0x2ed42fa45158a2a) (w 0xf3e12083ce8a43 0x14c60bb817303c9 0x1dfa25bc4b70b75 0x164229fc4870912)))))) (q (q (q (q (q (w 0x159c531454189a6 0x15ce1f6866c8a9f 0x4ea2a7c5650a9d 0xf0a2cfc6110d62) (w 0x105453145a186f6 0x1cc03b800e8b77 0xb4616400f80f6 0x77c162461594da)) (q (w 0x18760f182c08c33 0x187e060807b0219 0x484209899914f1 0x6840cf80ed0c3e) (w 0xcd459786988c4b 0x30c4ae462788ca 0x18de0ab826e8c6b 0x257231cc0a70589))) (q (q (w 0x18ee061806900da 0x43231ec231057d 0x30bc57d4647985e 0x192e0cd82c08c93) (w 0x215a31ec9ad0c79 0x14fe29f8771092a 0x8e2326c5ad0bed 0x13143ef46518d1a)) (q (w 0x195e0268a668cab 0x130232dc1db079d 0x13062fc85f70342 0x2c6a331c2ed0579) (w 0x92426846718b32 0x54403781e48cf7 0xdbc578406f840a 0x177a343c5d90bb6)))) (q (q (q (w 0x16fc218832915e2 0x141c2ba468d8d0e 0xf0a34cc1f30d1f 0x2fea1e1c43b0d02) (w 0xba418b468185e6 0x12cc1bd86828d53 0x16e417685f68d07 0x1aee37285868d6b)) (q (w 0x1aa235ec0011551 0xdec23446c3852e 0x2d4400283568d8b 0x151446746cb883e) (w 0x1b865c98bfe8dab 0x17540bf836f0a39 0x14760c7852882ff 0x17ea2eac90103ad))) (q (q (w 0xbec2ff46e38902 0xa4413342fb8946 0x1ba62b1851a8dcf 0x1c52375c2791629) (w 0x177a37bc4c51182 0x47c02b46f98522 0x162c05382328dfb 0x3ac08f4701848a)) (q (w 0xdec43b470981ce 0x112c1b38ad88e17 0x8e437785868e3f 0x3944ae46ef87fa) (w 0x1c8e06188e501d2 0x2e411386190219 0x138422c85d68c33 0x1cae19584e50662))))) (q (q (q (q (w 0x1cce24084790a7d 0x1d162408a3b0aed 0xf8c3ea47558da6 0x1dfe2228b168ec7) (w 0xd1a0d2c4350349 0x30c1cb4347814a 0x1d860068760872f 0x18da11cc4b10471)) (q (w 0x12cc37f4637818a 0x32e47280ca8dff 0x2bd21acc13506b1 0xcc45bd47819306) (w 0x1ea60028b908f07 0x1c5a3d6c4dd179d 0xcc403047178966 0x1a1e4c3868680c3))) (q (q (w 0x153217dc13705f5 0x45c302454d89b6 0xf0e25a83c28c0b 0xaa2256c4ad1665) (w 0x115c1a042a98962 0x61e25781868683 0x25523d9c4af15b5 0x240fc47b58956)) (q (w 0x12be2578ae683f3 0x1c323ddc4b5115d 0xa7c19147c1859a 0x14423883988f87) (w 0xb663fa82d888e3 0x1f3658485c10b21 0x2e3a3eec0231695 0x120423c486982ae)))) (q (q (q (w 0x223e0dc89109107 0x2c72448c4c509dd 0x225608688938006 0x1c9244ec29f062d) (w 0x1cf2450c11307da 0x1db2458c83907ca 0xc5a45cc71d07ca 0x1a9c42448bb8516)) (q (w 0x29c53146a78ede 0x230e05182329183 0x233e119800502c1 0x9b21abc35708a1) (w 0x56434348dd8046 0x9a412288c282b3 0x56413648c3821a 0x23ae05c812082b3))) (q (q (w 0x23b6438850710f9 0x143a47bc4890e61 0x13fc2c843a98752 0x24460b88b5a9203) (w 0x47a19bc33707ed 0x9a21fbc05702ae 0x21e2489c5d9048a 0x21d248bc86d0a0e)) (q (w 0x1a7248ec86b0a0e 0x219c003800b001a 0x248e05c8b7c9243 0x20da494c0b90219) (w 0xdec235492b8ace 0x24be06b8114925b 0xd249bc42d089d 0x97415e437386e6)))))))) (q (q (q (q (q (q (q (w 0x255604e82be92a7 0x26143d2c7a5057d 0xe1a4acc2e3026a 0xff42c043878452) (w 0x25be282850292cf 0x4924a9c95303c9 0x137c003800b001a 0x25ee10f876089bf)) (q (w 0x16fa4c0c00d023d 0x166c3f24985885a 0xa5c1018316931b 0x172628385c8931f) (w 0x249a4c9c4110b1d 0x54c13249958822 0x26661c98af6932f 0xb1416082ef12f5))) (q (q (w 0xbac10f82ba9337 0x267604e82c48577 0x8a45c4802904d1 0x54c4bd8268933f) (w 0x2f3433949a58052 0x19ee09a867a935f 0x113c229836514dd 0x67446a83589363)) (q (w 0x11bc20d435985ca 0xdb41c085bc936f 0x10bc2ed438189a2 0x9446e49bb8b6e) (w 0xdac1b485de91bb 0xd161a283d686d3 0x16fe114821f0b7d 0xaf215dc0df0575)))) (q (q (q (w 0xf9c4d549bf844e 0xe040e3836c9357 0x271e1bb847e938b 0x220a4e4c0bd04d1) (w 0x5544bd49cf87ea 0xc5a4e8c26904da 0x19c42f649d38566 0x2a842ef45ed88ce)) (q (w 0xa4c26f46718bb2 0x14cc0d449d5851a 0x277e17682be93af 0xf22383c7071575) (w 0x2f2a4f0c8d90d0a 0x164a4f1c4390182 0x1c35649e59702 0x279e42f800d0016))) (q (q (w 0x4824f4c1991819 0x1e524f6c00d000e 0x20bc006800b000e 0x20c40a287d493df) (w 0xdec4b584b893e3 0x16b42ec44b980ca 0x1fb424484b892d7 0x1fe43b387f10e4e)) (q (w 0xba415e44b98002 0x27d617485f693e7 0x27de3e7818f0fc1 0x27f633a84890f35) (w 0x2c00680070cdd 0x1004300485b90b6 0x1fb41f284b88803 0x104461044b98e4e))))) (q (q (q (q (w 0xd9c1b7887e93ff 0x48c1c7871e86cf 0x21fc2c984f7013e 0x2f4421a8a99132a) (w 0x27fc53383670666 0xd9e208847914ee 0xc3238fc22516a9 0x144c4444a0183e6)) (q (w 0x139427085d69113 0x28262a2851c9407 0x6a2507c27b1629 0x2a12508c4d30a76) (w 0xf9c5554a19826a 0x2896246866a943b 0x2c42513c2890615 0x2f343784a2985ba))) (q (q (w 0x124424686729457 0x8f451585a69467 0x12462488a249457 0x532512c57b16b5) (w 0x5360e981d5002a 0x2fe200cc0190295 0xc3446b82cb0592 0x1bac3a8414b83e6)) (q (w 0x182c319814c9473 0x53421388ac947b 0x182c32186331552 0x52c16586010ce6) (w 0xa1c141830d031e 0x288c294414b91ae 0x22b624384bc829b 0x29062a2814d0e29)))) (q (q (q (w 0x106a521c0c91281 0x17b2522c5971612 0x22da2f6c93f0d2e 0xfb44564a478002) (w 0xfb424a8ae2915b 0x4443b74a498002 0x1cbc524876e9497 0x210a526c1130222)) (q (w 0xc4e2b083ed0626 0x43a882791659 0x150c3714a4f8fae 0x262447d8577097a) (w 0x26ba371c6650cce 0x12245e349af87d2 0x109621285aa94b7 0x22ca2d5c6330c15))) (q (q (w 0x7f437546338002 0x1d4408780010e5e 0x15da530c8050fae 0x43004a6f87da) (w 0x1dbc1668a4e8c03 0x293e40287ef14c2 0x197c530c001115d 0x16b42fc4a798616)) (q (w 0x29fe10c865294f7 0x2b8a540c3ed15c5 0xfb445b4a858912 0x4089872f1513) (w 0x1cba527ca4f151b 0x120400081131502 0x2a3e0f98b409503 0x222264c4c909dd)))))) (q (q (q (q (q (w 0x7cc0eb4089831e 0x2a860f981d2952b 0x10962c184250b0d 0x184431686f1098e) (w 0x13340ba462d8c16 0x40f98a389547 0x2b06089872e9473 0x2a6459d4acf83ea)) (q (w 0x17e256dc329065a 0x29c1174ae79276 0x143e1b0850e845f 0x2bb62ae84cb0a05) (w 0x2d02578c18f0555 0x43c3b74af58002 0x2c0654787bc95fb 0xf8c2a2810f0d4d))) (q (q (w 0xc4c41488430e5e 0x212400085670ac2 0x21240008b010fde 0x1a32189c8050fde) (w 0x17da353c687048a 0x161a580c249048e 0xdbc1fd4b11898a 0x128a1fdc94712d6)) (q (w 0x251c4b58a7b06de 0x146c1b785da962b 0x134258bcb9f0b72 0x2c6e09a85b90486) (w 0xf1258ec97f11ad 0xfac0a54b2180ca 0x1c320a5c8e107d2 0x1bd40a54b2783e6)))) (q (q (q (w 0x52e0f988af0cbe 0x184410e86f10849 0x74c0b5803f0c0a 0x2464187852d11be) (w 0x1c5432f8a311372 0x211426288af158e 0x63c3cb883d1032 0x29ec2508718807f)) (q (w 0x1dbc01f85ad15b6 0x1c3416582cd0592 0x178c41f8841099e 0xfe42181f30b86) (w 0x116256dc5b909a1 0x141c4684b2d86ca 0x22bc3aa8ae2965f 0x7cc1f1870d058e))) (q (q (w 0x15842af87bd1052 0x159c5a788288eab 0x52a599c7bd1663 0x9443cb883d1032) (w 0x2ccc3f78847149e 0x52e00087551086 0x1ef2598c0011661 0x20140008b31164e)) (q (w 0xfc3f74b33858e 0x18e0318b5a807f 0x7cc2fc85b90c7e 0x2e7c32180628c7f) (w 0x128c3d985110d56 0x1dbc58a863f0902 0xc3446b82cd04e2 0x20a40f983e30dc6))))) (q (q (q (q (w 0x63c599803f0ac6 0x210c0a58b310f7a 0x293c3f7883f0eaa 0xfe18988050002) (w 0x18e121824704cd 0x2d6a0a5c37b145d 0x16e45ad4243829e 0xb5616a88148627)) (q (w 0xafc16281bd0605 0x1b8e170876c8c7f 0x11a3aac33b13f5 0x2832023c58b0b1a) (w 0x16fa191c3230376 0xf9441545bf886a 0x10bc1b784588fdf 0x1d1a517c5db0bb2))) (q (q (w 0x1d2a3a3c9dd17d6 0x27b24eec9dd14ba 0x16b438c49ed8016 0x218e4c188628e33) (w 0x101a3d2c7a50579 0x2b82203c0530a6e 0x194394498383e6 0x1b743d94a5d9006)) (q (w 0x121c39846dd9306 0x23f446b4ae18e7a 0x123c33948fd8f66 0x17540d6448f8926) (w 0x5545ad4493828a 0x137426c85c68bab 0x4f4138826c8b8f 0x11a2598c1d7061e)))) (q (q (q (w 0x2b1c5718697073a 0x494522439d890a 0x2c4bd89de8d2f 0x192e177864a93bf) (w 0x1d82599ca291465 0xd843d64b37848a 0x2cfe0f98a0e8f5b 0x2aaa5a3c23d0bd5)) (q (w 0x56c0924b4b87c6 0x89415f4b4d899e 0x2d962a2883296bf 0x19d2175c2eb0f31) (w 0x2d9e0058007001a 0x21425b5c4a10bf5 0x18325bdc877090e 0x11f2067c0cf01a2))) (q (q (w 0x16242ec40d187ea 0x10f419b843e88fb 0x16262448768866f 0xaba2f4c90b0bd1) (w 0x279c5b3818f019a 0x129c2fd42af85b2 0x279e0dd89ec9217 0xe025b3c1451121)) (q (w 0xbdc1574b7d85d2 0x172443a42af858e 0xbd426f4b8590d6 0x63c43a4b9185ee) (w 0xbd44904b978ffa 0xbd4268492185ee 0x4d41064b99826a 0x7d43964b9f8262))))))) (q (q (q (q (q (q (w 0x2ec651785f8974f 0x27b44f94bb58b72 0x2f2e0e288b6978f 0x20e25e7c5071019) (w 0xd125f0c76d092a 0x1943984be38732 0x7d40eb4be79056 0x20e25f3c73117ce)) (q (w 0x121c2574be996ca 0x2fe606c82c097d7 0x20dc39685731061 0x20e45b285ee8ae7) (w 0x2d963b089648e5b 0x25ac4a3836f0dd1 0x2ff428b845897f7 0x26ca600c96b128e))) (q (q (w 0x2745eb8aa50a76 0x2ff24d9c009168a 0xdbc53d84591722 0x16b44b58947145e) (w 0x226421385a89723 0x141c46383eb0746 0x16a645b8aa90e26 0x9b4229802d14c5)) (q (w 0x1b9c27f859697af 0x11f627a847c8dcf 0x13e637c84f910fd 0x140a37cc50108a5) (w 0x13e42e78263088e 0x1044373847d1326 0x11f65fe8780888f 0x170227ccba911d1)))) (q (q (q (w 0xfb457046e79752 0x2ea627f84ce91d3 0x12ec25f83e317c1 0x1ffc0c78876981f) (w 0x175609885d4982b 0x140a4acc21f12b1 0x25741a88b6f02fe 0xb04113825d0336)) (q (w 0x2d3c4f74b6f857e 0x22d645a8c0e9837 0x303e3b080070d71 0x260600580071301) (w 0x286e11982f51435 0x9b42c784470efd 0x144c27d84f51722 0x111e2d6896b128e))) (q (q (w 0xd9427e8b5308b5 0x13421b2c44f08a6 0x1dfc2c744fb9352 0x2e324d4c5ad128e) (w 0x2d842294c1f85ee 0x16b43434b61889e 0xc9c1cc8a709843 0xd344d1845b1146)) (q (w 0x9bc35c834d8006 0x155425b8c1e9147 0x24dc2de44b785ee 0x5c44bd4937942e) (w 0x2514354826904da 0xa3c6074a1785d2 0x12fc3dd869e981f 0x71c10647bb87c6))))) (q (q (q (q (w 0x281e2838a06984f 0x2d6a615c02d02c1 0x1cda467cae5119e 0x108a61ac7270112) (w 0x63c51b4c3b83ea 0x15143824a3786ee 0x11ec4ed847e8e0b 0x29be537873a93b7)) (q (w 0x22e261ec38f0df9 0x2f2a620c8b1092a 0xfb438e4c438ac6 0x311e0e78568988b) (w 0x312645b8ac91889 0x4446248a890e79 0x23b461d873c9893 0x31260898c489897))) (q (q (w 0x313637e815b00ad 0x1db22cdc59b118d 0x52e3b887790296 0x26545b0864517f9) (w 0x19b43bb46458822 0x1f42b447798efa 0x11c61d58470932b 0x22120c0c18106e5)) (q (w 0x13841b34373839e 0x37e06f864a86cf 0x19ea0d6c4b50359 0x12cc2d044b5848e) (w 0x192e2558a5a8b43 0x244a25bc135096d 0x27c4aa467b851a 0x1c1e10f87069227)))) (q (q (q (w 0xea2456c4ab1159 0x39430c43a989b2 0x255611689e48c33 0x194208dc11b123d) (w 0x261c34644ab8956 0x1a3625989e08ca3 0xcda353c9870d4d 0x12cc36243378962)) (q (w 0x12c625886ee8967 0x6b2362c3e50789 0x1341b141ad87ca 0x23ae05f88ea8ddf) (w 0x1074215832d170d 0x1854391491f8e1e 0x1856061810701da 0x89c5b7899512b9))) (q (q (w 0xb0415f8b190096 0x30b24cac8e50186 0xdb24f0c7dd004e 0x6ec10f8b7d0a66) (w 0x31241748b6d057e 0xdb40e38b7c93cb 0x1c724acc2e912b2 0x285a52dc7310912)) (q (w 0x2794082895906b2 0x256662486a9039e 0x14c28f847f1215 0x116419380570346) (w 0x17642ef8a350b6e 0x27b4113817102f6 0x25145b682bf0646 0x147e354811105d2)))))) (q (q (q (q (q (w 0x31345438a710ad1 0x129c1d583af0246 0x71c0dd85fb1376 0x39450b826d04d2) (w 0x147c08280ed01d2 0x73c3548959173e 0x44c0888c4905d2 0x147e0e089ec838f)) (q (w 0x22dc62283ed11ed 0x147c0e888f79552 0xa3c145829106da 0x25140888113038e) (w 0x2f1a0e3cc4905d2 0x2e7c4e2451f8ec2 0xc5c08981cf1217 0x16f42fc49599892))) (q (q (w 0x23dc55480610902 0x8345cf891080c3 0x73c18b8959096e 0x83608981c71892) (w 0x1c9c0fa85070845 0x2d5a211c7f70ffa 0x22dc0e289150ab2 0x23dc554848108f2)) (q (w 0x83417b81130222 0xe345e5420d9892 0x23dc554848108f6 0xa2c188806085ef) (w 0x44462482f7041a 0x265c09440618226 0x23dc07580e70466 0x158c572420d8262)))) (q (q (q (w 0x39c24081c51436 0x83447b8aa9116e 0x4440e38c49039e 0x18603081050226) (w 0x21e2106c55f1835 0x22cc5c2851d098a 0x108c45e85990a86 0x7142b185f90bf6)) (q (w 0x22dc24088991462 0x31245548713158e 0xc441388113038e 0x12dc106438d80c2) (w 0x184147828b071a 0x2d1461e40619892 0x23dc384847b08f2 0x54c5ae85f10ad2))) (q (q (w 0x17545ad868702e2 0x44c14881110262 0x233c0898c42841b 0xa440e781c7041a) (w 0x22ea030cc4900c2 0x2f2a0e3c2f5173e 0x71c030820d8abe 0x18662481cf0226)) (q (w 0x9bc522853b1751 0xafc08280ed01ca 0xa2e174822911aa 0x41405f80550df9) (w 0x9b41d683b90212 0xc5c2fd81710ab2 0x30d202ac12f1646 0x30f423d438d91b6))))) (q (q (q (q (w 0x291408280bf0b7b 0xb1c1c6820f04d2 0x2aa434f848100aa 0x4bc0d38b23115e) (w 0x44c0e78569099e 0x310c62480610516 0x302c18b40558226 0x24cc1c68761058e)) (q (w 0x2aa445784810d3e 0x44c0e78ae5041e 0x15462480610516 0x29ba02ac1131886) (w 0x150c2e5873b03ea 0x26242fc85fb0b32 0x1c4c38a84811132 0x15413883111552))) (q (q (w 0x73c0e38c490226 0x44c10681131892 0x83629784ce80ab 0x2e445178c0114e6) (w 0x15414884470b5a 0x6a202acc4900c2 0xd1c4d840618376 0x17e418b83b5132a)) (q (w 0x24dc485836d0996 0xba44a281c70186 0x56c1a685688517 0x145407680e512ba) (w 0x26d446a82bf009e 0x30c174828b0452 0x2f241c6428b8226 0x1a7c2fc82c70622)))) (q (q (q (w 0x24dc5548481115e 0xa2c08981c70186 0xd1e0e78c4900aa 0x1e408680c90ca5) (w 0xc44136834d12ba 0x83c2c5889f058e 0x2d8420884151146 0x133c211856916a6)) (q (w 0xa2c08981110186 0x312402a8347039e 0x116c19582ae869b 0x554466889f17ce) (w 0x9a4136858b027a 0x10442b181cf038e 0x28ea157c3650816 0x192c193814b094e))) (q (q (w 0x4f44668be708b6 0xc4444f86d104de 0x186c34a86c1055e 0x12fc355869f0c86) (w 0x104420581c50972 0xd341b2856307ea 0xa2c08981110186 0x312402a8347039e)) (q (w 0xd646078a168297 0x2b4a145c2e9128a 0x306c17b828f1246 0x71c145855f0222) (w 0x12dc0e780c30226 0x312402a814b0aba 0x1dcc2d48776851f 0x2f9c325876b0efa))))))))) (q (q (q (q (q (q (q (q (w 0x2f5c09e83f50822 0x1aac321857b04da 0x71425f869f0d2a 0x1cc45038854855f) (w 0x191453142f7909e 0x225453143478822 0x192c17b434d831a 0x9c434a89890ef2)) (q (w 0x12fc157869f0d4a 0xd341fa81c50846 0x1574145828f068e 0x73c0e3814b0abe) (w 0x1540618c490bc6 0xc8a0a5c1130222 0x9a450b82270c2a 0x1922145c0c304da))) (q (q (w 0x28c05388e50dae 0xa2c11980050012 0x71c061829104d2 0x111c61041c78226) (w 0x52c148826d038e 0x1540618c49039e 0x52e26284b080ab 0x71e4628aa711d9)) (q (w 0x10fc11c833b109d 0x169426b859e8517 0xa3e2a28a090a1a 0x245a148c2270245) (w 0x21c20e3c8c5038e 0x15400e42af8b52 0xd1e0fa873485ef 0x2b621a6c0c304d1)))) (q (q (q (w 0x4c412143598816 0xd9620884748487 0x2f2a1c6c563106d 0xbde17b85670226) (w 0xed63d989070965 0x27b2223c2271391 0x1514537445b8332 0x1d0a258c87d10ea)) (q (w 0x12de337890f120a 0x12e640a859b1021 0x14361c780eb08f5 0x120408788b50a7e) (w 0x12e4406452f9552 0x1d5c2cd875a8973 0x71c25c82890ebe 0x235c5e785cc838f))) (q (q (w 0x1aac35186691132 0x186413244b9897e 0x71a132c2270172 0x7841ff41c785ee) (w 0x15041c387cd1712 0x1f322cdc22909a6 0x8a445384cf0e0e 0x8a437d89b48b3f)) (q (w 0x12dc074859e8b4b 0x166c00e85a51366 0x1ca22cdc1c705ee 0x108c5a088b707da) (w 0x14bc00e8c4b06e6 0x1fc454788068847 0x209c157452f959a 0x22bc37a85c70a5e))))) (q (q (q (q (w 0xe4c1c78568855f 0x166c17b84228a5f 0x105c56284788847 0x9ac09881608b97) (w 0x37445a84f90dce 0x165c26785cb013a 0x12dc11584170b26 0x15ec00e82af0846)) (q (w 0x2760e3859b05ee 0x20e43a782cf144d 0x73c2b389250fda 0x166c457865f169e) (w 0x1ae204ec2f7013a 0x15320e3c227017a 0x2e3a135c7a31042 0x1622157c26f014e))) (q (q (w 0x30c40284ab021e 0x1bec5d644238162 0x17c423d44b7844e 0x133c0298abb148a) (w 0x13e645382bf058a 0x153616082f113bd 0x452255c4890955 0x2d3c401459b80e6)) (q (w 0x201c1b1838f0b97 0x12ae40288110956 0x12ac27cc22909f1 0x30c487810f0ed2) (w 0x1ca405883a70172 0x7440685071876 0xe9c034810c8957 0x141c61d8729121e)))) (q (q (q (w 0x1736255801d101a 0x200c1d380750219 0x17340e388050f76 0x7461d87290956) (w 0x277a255c80d0a0e 0x12aa2a6c54d0336 0x1c6a255c09d05ee 0x141c44d8c3b0512)) (q (w 0x22f414484b88b9b 0x13e225cc5cd0eae 0x150c2fe44f98012 0x166424082c70d32) (w 0x231c554870d0da6 0x2c722e6c1f3115e 0x17342eac7570512 0x12ae255809d003a))) (q (q (w 0xb0415f82270241 0x39406c86748be3 0xd0e1a1830c8bfb 0x202440084230b51) (w 0x20342838c3b0e52 0x12043184423803a 0x201c3dd8aa91006 0x30c01f85e30846)) (q (w 0x18664bb8b268847 0x108c25c810f0b9a 0x12ac00e809d05ee 0xfd42408aea8847) (w 0x2f2a25cc47f08f6 0x18c6086806900f2 0xa1c14184db111d 0x1a641f4888b111a)))))) (q (q (q (q (q (w 0x1b4c47086b711ae 0x22bc3898b270cbe 0x108c31846458a0e 0x1d461d87288847) (w 0x7405c810d0b96 0x203428382f7121e 0x231a211c42305ee 0x191426d85a90b3a)) (q (w 0x1adc1f586991116 0x22bc3898b2f0da6 0x722cec50703e6 0x108c04e85d50b9a) (w 0x2b5c4074423803a 0xf64401855f07ae 0x200445b85a9169e 0x1c4c35b85071012))) (q (q (w 0x144024880d0bc6 0x122406a87688093 0x300c51b880e8b97 0x200c2e588071192) (w 0x2aa42d48b4f0902 0x29440488010bc6 0x1244878ac71462 0x12640687e9003a)) (q (w 0xfac3358b5911ad 0x197c16582c90906 0x2c9c55488b7073a 0x35c3bb439d915e) (w 0x1fdc0f9884f0f6a 0xbdc21180490b3a 0x12ac04e85e3003a 0x172c07086188b97)))) (q (q (q (w 0x12ac21180490b3a 0x2742f1801d05ee 0x207c3cf839c81c3 0x742ce87f710b2) (w 0x37430c439d8bc6 0x1674337839d109e 0x108c02480c90bc6 0x7417b809d0956)) (q (w 0xe5c4ae401d81c2 0x159c401404981ce 0x159c418409d969e 0x38624487b281bb) (w 0x184438681b90d1d 0xa0c2138673179a 0x223423088c7050e 0x1adc36985071116))) (q (q (w 0x22bc37a85c70e26 0x22dc55483e907d6 0x2d3c06e409d813a 0x7600e82f7013a) (w 0xb1204ec2270589 0xa8206ec1230242 0xe7637e8129025a 0x11e2211c589100d)) (q (w 0xbcc2f844ab8942 0x201c49688028b13 0xddc1d9459d901e 0x20dc55b852900d6) (w 0x1642a28b4b098a 0x1df45bb84b110ea 0x225c3698a31058e 0x21e44578ac7164e))))) (q (q (q (q (w 0x7cc437887d0b3e 0x10942a48b8a80b3 0x21e443a84c50a52 0x83c11481850346) (w 0x235c15f82c10476 0x197c51889b9058e 0x1eac4578ac7164e 0x178c2a6816710ca)) (q (w 0x1f2c437886700b2 0x2c9c16385f080b3 0x1cea02cc7cb00b2 0x59e3be8a89021e) (w 0x204c0f987fd0f82 0x204c02c87cb05ee 0x2aa202cc01d05ee 0x21540b383b38912))) (q (q (w 0x159c02c4167803a 0x12c65a3830a80b3 0x2dfa2cfc07711c9 0x2d3c41b45c78456) (w 0x1df202cc01d00b2 0x3ac42a83b301ae 0x59a2e5c01d00b2 0x742e5869d01ce)) (q (w 0x3a434e401d80b2 0x25fc4c8405981ca 0xca4214835682cf 0xff45884357883e) (w 0x173624487768b97 0x298a2cdc59b0219 0x2d142cb435786ae 0x197c50545d58456)))) (q (q (q (w 0x241b14619915e 0x18c60e885f100a6 0xd8a2f8cbe50be1 0xe6a322c0090726) (w 0xedc40146538246 0x12607580488ceb 0x12234ac7ef0e61 0x2942cb40498872)) (q (w 0x12c47246d18146 0xab236bc63103a2 0x199c32c830b1196 0xe1e1c3899e8cb3) (w 0x14498841f14f9 0x1bee00289e08dcf 0xe6a383c5310541 0x1d0e0778709844e))) (q (q (w 0xd8e00480f106c5 0x103a23ac38908e9 0x3ac582440f81ce 0x1ed605e8c328ef3) (w 0x1eee46b81f31235 0x2aba3e5c4131441 0x3a44a8447588ea 0xd8a3f7c7230452)) (q (w 0x15141354827871e 0x213e31282c484d7 0x2da2433c3bb0219 0xb8452c488b81d6) (w 0x21fe5f9887e911b 0x261a17fc54505fd 0x223e09c81330532 0x1dbc421888d1091))))))) (q (q (q (q (q (q (w 0x10ac21a8594911b 0x26e04d80ac8b2b 0x43244ac1f31685 0x228e060889b80fa) (w 0x1142457c9dd0fa1 0x12f2459c0270046 0x43d044bd8002 0x22d60608c2e8f43)) (q (w 0x20e44588b210e79 0x51410b48b18002 0x17a425942178002 0x280c30b45e98a8a) (w 0x175c27b858e8c2f 0x175e47d87b289ef 0x120445bc00115c5 0x231e1f1882a9177))) (q (q (w 0x1f42464c37b156d 0x232e00088af15aa 0x12ea466c4810d79 0xc9c33b44bb8002) (w 0x19e606286788cef 0x1c92371c6e31071 0x2952470c735028a 0xfd431348f791c6)) (q (w 0x189e000844f08a2 0x1f543a78b63046d 0xf1a483c0011006 0x1b72485c00107c6) (w 0x37c00549118a8a 0x245606c861e81bf 0x1d7a48bc19f0241 0x12043d9491b846e)))) (q (q (q (w 0x24de13c88fc925b 0x283a389c0010e25 0x42b949518002 0x134427d87c28ae7) (w 0x298434f44fb85d2 0x1b6e00086da8f87 0x2d921fdc17707f5 0x13c46a495989be)) (q (w 0xbc4565497f9782 0x26562b084ce9323 0x12fa21dc0010875 0x446d44bf8002) (w 0x11a6000846891b7 0x1192233c00108cd 0x421f44658002 0x11060008440887f))) (q (q (w 0x11aa21ec0010879 0x41e2446b8002 0xf1e00083c6878b 0x225a1e4c0010791) (w 0x455348978002 0x19b6000866c932f 0x23624d8c001158d 0x438a48d98002)) (q (w 0x26ce0008ad08e2b 0x6a4ddc00115f1 0x40e5401b8002 0x1b5600086d48397) (w 0x2eaa37bc0010ded 0x445549c58002 0x1bae00086ea9157 0x29024e4c0011439))))) (q (q (q (q (w 0x404449dd8002 0x277e0008aaa8113 0x1c324f0c001151d 0x42f6470d8002) (w 0x27960008a848bdb 0xb4a200c0010801 0x424942d38002 0x1f0600087c08927)) (q (w 0x2c9a505c001167d 0x453f4a0f8002 0x16a600085a8942f 0x118202ac00100a9) (w 0x438244618002 0xa2e000828a8e0b 0x23a362c0010d89 0x4462408f8002))) (q (q (w 0x286e0008ac8918b 0x234217bc00105ed 0x400e48d18002 0x59e0008166803b) (w 0x2d3a2cec0010b39 0x417c4a1d8002 0x28860008b2e85f3 0xeca25cc0010971)) (q (w 0x430c43b38002 0x37e15d80de8003 0xba15dc691087d 0xa545944037806e) (w 0x116a30cc6a905d2 0x1b0c30c8295128a 0x1bea22dc6a905d2 0x159413e46198046)))) (q (q (q (w 0x2b7c1aa85028df7 0x3145ed43558a26 0xf6c24284bc8a07 0x3c461481e487b7) (w 0x184c28d4a27833e 0x266e071899a8c27 0x12c251ac16b03a5 0x12c651986111452)) (q (w 0x28de0028b4514c5 0x220251dc5d31185 0xea2440c18f173a 0x17ec43d4a4182de) (w 0x120416385430bce 0x28d651a8a3c94df 0x29fe33486431661 0x26c2542c0e917e1))) (q (q (w 0xfb44554a89927e 0x2a9e0c789b2951f 0x1ae2554c2e11401 0x267c30a47218e42) (w 0x2aae11c88068c2b 0x1c3a4cec2271339 0x11ea562c0ef0142 0x13e452283030202)) (q (w 0x13e65e08229099e 0x203a563c55d1019 0x5541aa4ac98aba 0xf5c2af847095a3) (w 0x39430a826c95a7 0x4bc0b146158182 0x251a0b1cc23184a 0x1b6a4d4c9a91772)))))) (q (q (q (q (q (w 0xff423546db87fa 0x2b5e49a843c95ab 0xe5256cc33b10dd 0x75c13e43958756) (w 0x2b8e1e78b2895bf 0xd8a575c2f10581 0x1f4257cc1a900a6 0x22ba582c74b016e)) (q (w 0x158413e47478e8e 0x16dc3658418915f 0x69e57c81a68833 0x20435c80a30219) (w 0x1b2e05c8009000a 0x153257cca6116f1 0xff42334b1181d2 0x2c761fe844088cf))) (q (q (w 0x103e199893b081d 0x2e3a590c3bb0e21 0x1c4a593c005017e 0x29843694b2f8dca) (w 0x2cfe0fe85769663 0x11022f6c48b0bd9 0x2a242f54b418d22 0x2d1e0f98af89687)) (q (w 0x1c521f7c3ef1361 0xbbc1754b4b91fe 0x2c2e1238b0a85d7 0x151442482f10c99) (w 0x4d41054b4f8a86 0x2c644334b578262 0x1ad43cc4b598352 0x150c2a28b4f1092)))) (q (q (q (w 0x2d6e5118714969f 0xaf402785650351 0x13341128135057e 0x2c2a027ca4f0b62) (w 0x293c2d8804f09ea 0x9cc24b8bd2809f 0x7ec558888d0bd6 0x298438686690e06)) (q (w 0xbc43b788490c02 0x1e641758b4f035e 0x170c2bd8797107a 0xb944028843058e) (w 0x283c40242e5825e 0x125e2a28b4285d7 0xba42ec88490b32 0x144c17582c7052e))) (q (q (w 0x157442182e50f32 0x1f5c16385650f7a 0x1bea172c04f149e 0xbae3eb88051472) (w 0x1cbc4e485631051 0x21240f382091086 0xa5c4b583170aba 0x826172851305d6)) (q (w 0xbae4ef83ed1581 0x29ea266c7bd159e 0x210c26688491502 0x143a266c55d05ca) (w 0x9dc30885750d7e 0x1c5457c82dd1312 0xb760f989df141e 0x29ec14c85ad145d))))) (q (q (q (q (w 0x210c5a782dd1092 0x1ef426688050aba 0x1f5c3cb883d149e 0x6bc17285c309ce) (w 0x159402782090f32 0x25441758804809f 0x7cc37d42099086 0x1a7c46d42dd900a)) (q (w 0x293416e42e594c2 0x13c42387d70412 0x166454742099092 0x44c50984fb0e5e) (w 0x13c4238a4f0fae 0x282c3de42098412 0x1f5c10488050aca 0x13e2ae804f108e))) (q (q (w 0x122431188fd00cd 0x1dbc41d80830c12 0x3640768115007a 0x2cc452810d03a6) (w 0x77432f80b1016a 0x1e5c3a8823704f2 0x7cc182805f1032 0x293c3de87d7028a)) (q (w 0x190c32780fa807b 0x150c59288488107 0x12f42bb8481092a 0xfb404186ab0dbe) (w 0x2c4089872f03ea 0x3b4088810d0ede 0x12f42448a4a8107 0x20ec56087c307da)))) (q (q (q (w 0x293c01e88050106 0x17c3de87d7028a 0x20e3278600807b 0x51440289c30f75) (w 0xf408987bd0fae 0x190447d88da8167 0x2cc39781f503ae 0x1ef43eb8145007a)) (q (w 0x2ce51c87bc807b 0xdb405ac5431375 0x2bb42188b2c81f7 0x5ec07d88890bb2) (w 0x2e7c59489e702e2 0x1aa4174872f03ce 0x2104027883f0226 0x201201eca4f007a))) (q (q (w 0xf63eb803d0166 0x21240598a4d1009 0x8c201ec7d7007a 0xfb425e40b3814e) (w 0x74e1388b4681f7 0x2c92104c7bd007a 0xfb405a8a4f1176 0x201456781130e5e)) (q (w 0x95205ac7bd0412 0x2b3c20042098106 0x9c44cb42dd8f7a 0x21040278845007a) (w 0x1ef2218c0b51092 0xbac42144cd959e 0xa5c14a89ed033a 0x13345718431108e)))))))) (q (q (q (q (q (q (q (w 0x1f5c0a28841009e 0x212401e87bd107e 0xb74027ca4f016a 0xaf41078208816b) (w 0x293c01e82710fae 0xc4405a8185009e 0x2d1c402404f807a 0x1ef401e8271009e)) (q (w 0x13e1f184be807b 0x27b205ac2e91569 0x13441228381131e 0xb1c4ec42098332) (w 0x2a3432f88050fae 0xb7609a8ada852f 0x123c175c3eb097d 0x7dc16d86110d7a))) (q (q (w 0x9e4375830b03f6 0x20643cb883d0ea2 0x197c54688050fae 0x3ea16dcafd0d3e) (w 0x1cbc0fe83ed0e8a 0x1a7c546880505b6 0x7a214bc2970da6 0xbac25841e983fa)) (q (w 0x1bac0fd81f70d7a 0xa5c42485450ea2 0x1f5c40c8797107a 0x1a7c32f8a8d100a) (w 0x210a14bca610e06 0xf601e82970ac2 0x26da14bc27f0c65 0xb6e15f85970da2)))) (q (q (q (w 0x10ac23780a50835 0xc464bc859c85d7 0x1bfa218ca890bdd 0xf74339448f9696) (w 0x104411843dd87c2 0x24244d843e18826 0x13364c5889e8963 0x1c3227ac495116d)) (q (w 0xaec46c450f83fa 0x10c616784308577 0x2be22cecb9f062d 0x12d41c045b183ce) (w 0x17be5ad852c896b 0x18263fe827b0fd1 0x188e54281a316e5 0x1cea319c6f308f1))) (q (q (w 0x208213fc71b04fe 0x149e18d831f0a4e 0x10c42f584270b4d 0x169e5308703059e) (w 0x1002320c6d91305 0x1afe3fd8873031e 0x240778b810e1d 0x19063208a0081df)) (q (w 0x2fe236cc2f316d5 0x14402b46df85e6 0x2c3a379c2c11652 0x68c18046ff85e6) (w 0x19b61f1866c8603 0x9623a2c42f113d 0x61c41c475184f2 0x1e5e1638a0e830f))))) (q (q (q (q (w 0x176a2dfc5bf145d 0x261420e87998852 0x1af44e7843c8f77 0x29a23e1c713126a) (w 0x274c0f247d783e6 0xcec58e4235846a 0x22c0df81a8907f 0x211e5558804908b)) (q (w 0x2fc14848739022 0x214c07c88509113 0x1f140a587be81f3 0x52e3e487bd0f8e) (w 0x1bca3dec1f1112d 0x28041eb82c700a6 0x1af4523842307b2 0x298432f8079021e))) (q (q (w 0xf5c1ec84be8f7f 0x1c3416382c100a6 0x23ec3df837310e6 0x1e438988d9126a) (w 0x2c410f805501d2 0x3dc114826304be 0x1f1606188890006 0x1c323e3c3d9148d)) (q (w 0x1543df887306e6 0xf5c02986f3058e 0x3d403c821f0f8e 0x159c0a587c50bbe) (w 0x83c11480b104c6 0x30c444800304be 0x52e34888d881eb 0x1d8207ac56301ea)))) (q (q (q (w 0x3a412f821f0646 0x8d42b443239112 0x97c10f82270212 0xc1918ad104c6) (w 0x30c11484cb1112 0x8d629f86bc8213 0x2c443b0819b01be 0x30c001856906aa)) (q (w 0x98c44480f50996 0x45206fc229043e 0x5ec10286710dbe 0x17c40e1c1c30ec2) (w 0x37c0cf807703ca 0x97c10f82290212 0x2224074800304c6 0x11642ee40df81ea))) (q (q (w 0xcac272833109c2 0x37e061825f01be 0x3d62c283fd01f1 0x200a07cc28b1055) (w 0x1e5c1804205941e 0x1a44439428b84fa 0x9f2145c28b11b2 0x37c2b0828b00aa)) (q (w 0x222406180b10452 0x97c4c3810880ab 0x30c41380e90c8a 0x37e44480550452) (w 0x2c443dd85bf13d5 0x89c4c3852f06aa 0xc131825f043e 0xd8c07486450996)))))) (q (q (q (q (q (w 0x15411480c3104e 0x70c51341099112 0x1bbc06f89870212 0x3a402a86310566) (w 0x87c11382290186 0x156444800304be 0x176c06fc42d083d 0x3c42de410997ba)) (q (w 0xf9c1e341c38006 0xc8e1b08a408517 0xcae0b989ad13d9 0x27aa1aac0b7087d) (w 0x29c413643638952 0x13e602984f889c3 0x233a297cad70e25 0x9b22c2c56317f6))) (q (q (w 0x2f422945bd80aa 0x26d21a5c34b082a 0x244a2dfc02d0056 0x252a2eec99d037a) (w 0x272c0de832b09be 0x18c612381730452 0x191646a89130241 0x2842ee8a111549)) (q (w 0x2f022eec009133a 0x8a4134826f0c62 0x134c27f85a48c63 0x177413786310da2) (w 0x20aa2eec229000a 0x20e43b685ed01da 0xc244c882ef0cc2 0xf3c0f982c709be)))) (q (q (q (w 0x157c29d880311aa 0x134c27f827d099e 0x9a40b9827105ee 0x18c4064822904de) (w 0x17b60768a448613 0xbc41c385d308a2 0x1c2df86310bba 0x5cc2c8824909ca)) (q (w 0xe1e114826f04d2 0xa822dfc2290bd9 0x15a42df85030ba6 0x56c00383871596) (w 0x9bc0b986310bba 0x9a42c8824909ca 0x3a408f43878452 0x177417b83870ad3))) (q (q (w 0x8a4184826f0c62 0xc240ab85688613 0x1774114826f0c62 0x2fc06186968613) (w 0xbbc31f80e901da 0x8a417b813505e2 0x24040b042ef8bba 0x4c412680630a82)) (q (w 0x8a454284f8849b 0x81413e44f99396 0xb1c17b85650ac6 0x272c27c8120840b) (w 0x3a4076869689f3 0x30c126820509f2 0x177411482f7017e 0x1912102c30905de))))) (q (q (q (q (w 0xc24102897f017e 0x9bc09e8aa0840b 0x20442e58806849b 0xbbe407880d100a) (w 0x213a184c49d1279 0x4d41f944f981da 0xca42db8ae687e7 0x99e2de82668a83)) (q (w 0x1d0a0e1c1c30df9 0x2fc08645698012 0x19e22dec0ed00f6 0x99a2dfc3331726) (w 0x4322e5c1530526 0x3a42fe45dd9226 0x71e00281c68bdb 0x19122fec0050f69))) (q (q (w 0xcc42a0464592fe 0x12de00284b68a83 0x1fba23ac97108e9 0x2456246718006) (w 0x1a5e00487088cf3 0x1b5a0cac1190329 0x165416d46d781d2 0x1656004862285b7)) (q (w 0x10620dac1b51101 0x68410444198b9e 0x188e2e1801c8413 0x28da377c28d162d) (w 0x16b420c46f3817a 0x1c2628984ce8833 0x164a3a1c56704f9 0xba415f8a5705d6)))) (q (q (q (w 0xbc417684de8f6b 0x25223ddc5f909bf 0x22cc09547bf853e 0x30c23e2cb190096) (w 0x23342fa47ef85ae 0x183a271c4e509c6 0x251428f42f585ea 0x4f4133451f85d2)) (q (w 0x209e38086868c1f 0x291a427c1c5116d 0x2d2c0d64873838a 0x291c62086bc9103) (w 0x26e407a89729113 0x16bc27b40f587de 0x1d2414487fc89ef 0x10541168596911b))) (q (q (w 0x1c2e38588569167 0x1c120c3c839030e 0x7243b048bb890e 0x23564b28a7b14e6) (w 0x204a304c6090f9d 0x19b6401880d0cda 0x240653d81c914e5 0x20da49ec27b1735)) (q (w 0x2526418874f120a 0x1d3a4a5c4871071 0x1ffa4b8c7d50dd6 0x25ce4ba876705c2) (w 0x10ea4a5c94b1055 0x17423f49758676 0xcd4278405d88f6 0x51402f857107ae))))))) (q (q (q (q (q (q (w 0x25e61ec82170d9a 0x3ae07580e7121d 0xfa4c2c0b70ead 0x26143ef403f951a) (w 0x200a4bac975087a 0x43c393498b87c6 0x2676581870c931f 0xaac02081b10329)) (q (w 0x9c41a641b1855a 0x16964cf85a4869b 0x8ac20a834b05f9 0x1f84502887485fb) (w 0x23fc1e449ad901e 0x16b454f43c98e2a 0x1db41668802936f 0x27260c788329387))) (q (q (w 0x2032188c7a10621 0x9e440349cb88c2 0xf9c59f49d38ea6 0x1b6c5a483ee93b3) (w 0x287441b49e787fa 0x16ee00285ba940b 0x291c45c84890d29 0x5ac27746958d7a)) (q (w 0x91c4ac416b82de 0x29ec4a389b71406 0x1fe426287f682df 0x195632a87e0848f) (w 0x298a366c18f0d99 0xb14053845307aa 0x15ec086845d0c32 0x243c388835687ab)))) (q (q (q (w 0x11742bd861907aa 0x245ba43d5821a 0x108c34f87b29173 0x200c040810f14c2) (w 0x18e44544a03821a 0xf5445c890f1406 0x43422e857b0c32 0xb142b288c087ab)) (q (w 0x18641ea89410716 0xf56086845d0af6 0x2034454c5631405 0x12c0f1827d042e) (w 0x1f4430c83d5030a 0x43402f845d0af6 0xcae0ce832a87ab 0x2ebc0ef88a90d65))) (q (q (w 0x18640258121088e 0x43422e857b07aa 0x114c19a868c87ab 0xdec243862717ba) (w 0x26aa22ec80f100e 0x1b5c24082c706e6 0x153440a845d166a 0x18c402f880b025e)) (q (w 0x243c026880f0186 0xe2c13e895b004a 0x239404e863b0e52 0x274454e801c8c4f) (w 0x308c12e897b1276 0x1b5c1628101034a 0x30c318880b166a 0x696472804d004a))))) (q (q (q (q (w 0x11740aa854d1029 0x1c4431381a506ae 0x9404e890f12b6 0x17c06186311016) (w 0xf9c341409d91ca 0x256c407805f100e 0x45222ec63b0e52 0x204a2a6c2a311ea)) (q (w 0x189e1388293132e 0x189c346c99b0229 0x18ec22e81d10a9a 0x202c04e8bad04da) (w 0x30c318881111ca 0x25ec0ce868c813b 0x189c136445d9016 0x150c36c454d8186))) (q (q (w 0x20541b989bb022a 0x18c4408845d0a9a 0x1ca41c5827d04de 0x23940618bad0c76) (w 0x18642ae835688bb 0x2eb44ad83bd08ba 0x1176061863111ca 0xd5c54381c913a1)) (q (w 0x256c48783bd009a 0xb14160822704ba 0x2044405880707aa 0x117401280c30c62) (w 0x724543425d91ca 0x12c02681a50602 0x1174061863111ca 0xcac162404d84ba)))) (q (q (q (w 0x1344878447044e 0x2394405845d004a 0x16fc24f8102809b 0x4542148a19015a) (w 0x243c3e287dd11ba 0x87c15981bf0c76 0x189452a8b19044e 0x27402583d5100e)) (q (w 0x23943188811009a 0x294a025c80b0186 0x200c4ad841701ce 0x202c3c789fe809b) (w 0x15741db83c8813b 0x105c23f8377013a 0x1b4034890f01d6 0x220440240ad80be))) (q (q (w 0x1ca402f8ac7034b 0x272026c04d015a 0x10443ee80eb0cae 0xdcc169404d809a) (w 0x9f42ae880d00be 0x201a04ec06d00f6 0xa4c46a40ad97d6 0x2b440a89cb1026)) (q (w 0x15c110858d04e2 0x1f7404e87d10e42 0x8c001880b119a 0x1ec02680250aba) (w 0x1ca40d2800512b6 0x1402f806d12b6 0x5ba026c55d101a 0x141c5b3409d9202)))))) (q (q (q (w 0x3ae1718b5e815b 0x1b0a0b7c2e3180d 0x1ed40b7876107f6 0xf9452341a58b5a) (w 0x3b451d8374837f 0x108c1848b3b0a42 0x1af440a83d90902 0x297c3b4808f097e)) (q (w 0x1a7c038880b021e 0xb401482f714c2 0x204c33d8371003e 0x54c28280290a0e) (w 0x1c5445f813d1122 0xa617b880f1022 0x2c9c44d80ed0845 0x1af417b80bf021e))) (q (q (w 0x157c2b1880d0052 0x226a014c2f7121e 0x9bc1078aa70192 0x15bc25f425d817e) (w 0x29c420083770a56 0x1fa4407818f027a 0x288c530869f124a 0x9741de855f0e2a)) (w 0x157c40789250fd2 0xace17b83bd040a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139531660124495928),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,96217066496016),(12,10847144907794660253719),(13,103375185313601849316196424),(14,136354878382214),(20,599227664183249721233666818112),(27,495235863741076722881387413639),(30,14362787926),(31,14362820694),(35,9187573052623585460403),(36,986406528176316550),(37,7932964745640181710912),(38,8966176071297988091968),(39,2883663),(42,1121499123834839191),(43,101167352037514),(44,1116995522328051832),(46,8929210537655118545042),(48,1053939631262097546),(49,103916131229862),(55,788223404620783751),(65,311),(68,481918149437308975),(70,6973639411135840378894),(71,23623344157),(72,1121523865128444088),(77,116562393989269),(78,1139547611231650008),(86,108203325485547936780050479),(89,1089987120515678387),(90,1139531115201519794),(101,824243403734728790),(103,122407096840672632358789126),(104,990912328102002771),(105,11585118260682304167978),(110,842257802512646278),(111,1103514964244193426),(112,193520154042397),(117,1094480824873951386),(119,8634062628076712738963),(121,1117020816129319062),(122,8458364038432407622417266235858994),(123,1035947225669755014),(124,846820508149536170097108508694),(125,23623073809),(132,9187568539678109270162),(141,2028404386284037923462673126735878),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(157,194621209362531),(165,343),(166,1914089222441812010),(172,9187577528183787217046),(174,9335174031210079281335),(175,15705333967),(176,1035923583082487942),(177,41874576557865098696580131602163679366),(178,1035927981531652230),(179,35737886384145),(181,1612345298024603689),(183,1094480824873951402),(186,9335174031210683580598),(191,15638143161),(192,15637487750),(195,100954604150796859099545614),(196,2170465435547780508135207559380998),(198,8486470663288824971407),(202,262473513392659557448776220682),(203,11437499272096421175334),(210,42041886288397654486520289972691763370),(211,73148646149317538956542123),(212,1053937981860438154),(213,1053944578930204810),(214,12322888959833657188366),(216,52174349017582079009859655311515041832),(218,7383589410300383460056998363914283),(223,647185),(225,544759813611985542716354347142),(226,13825605713),(227,8486470650642897944723),(229,562985691509047338),(230,13577731485333833187375),(232,120409141239978),(233,12415672367),(238,2398324453952576495638),(244,1657393389530259473),(246,120410617757883),(252,8929066404873044705419),(258,133603213631566),(260,5132048861618779749337566893433003),(262,15906685155),(264,4665484109443757495728421985124487),(267,463901001343385614),(279,950361788171845811),(280,1089971177462849682),(281,1089973376486105234),(282,16913219740),(283,1441187618577834009),(284,1540294300586926102),(289,8929061902373466005673),(291,8634112156672665083962),(294,91280651690958681792700458),(302,62568663421059799846445103),(304,139102919409821),(306,842274297670394003),(307,1121499123901980838),(309,70726772624412777812230184),(314,2398324453402820681750),(318,1425454),(319,1116971876250738704),(325,1504245710948802574),(327,4237642543515028428393852107909265964690407458),(328,842273747645841542),(331,66528238559257),(333,136352328261814),(335,136351858475181),(339,120410684416142),(340,1540294300586926150),(343,8929174493463661822102),(345,8966054482357070651456),(349,5839044630),(360,96722551936191447609761817),(361,463901001410535438),(362,138553096405056),(364,837768498281513018),(365,73450582465323217091780786),(366,1139547610627408053),(370,17),(373,121510397894811),(375,7505090787060779112545626662371378),(378,1139544311153041589),(379,1581239),(380,8120705080),(381,9335151509361906786461),(382,8966171580347039801491),(383,75263602093181566745804848),(384,129205234262155),(392,599233709218279772077454524442),(393,626472924550667999259517182118),(394,981902926401323098),(401,297137347494756763937762803746),(402,15369625702),(411,56826586155609843818239467277732888582),(415,1139547611231699154),(416,9187568539678377894089),(417,2398346971951317467174),(418,7674777890850203615367),(419,1035907085977919535),(421,8966158069548157690003),(422,118209782366265),(426,1540278906014588953),(427,599232500292500697545736077446),(428,73450730016758360065032392),(433,76170407264504506205298844),(434,1094495670428688586),(435,1094502817254269082),(436,136903225057464),(438,9335169527061367193780),(440,864790096045736000),(441,105562780344367),(447,12175256455500821782538),(448,76473708765685620539818156),(451,601707170485895038201123487879),(453,864787345521631296),(454,136354944974926),(458,995415378242396298),(459,100615448510550),(461,76473192009122789901680778),(462,9150449852303505703046),(463,1630361895557636173),(467,864793943195304000),(468,297137347494716228791800496162),(473,745501),(474,481935743771074586),(477,117659959222411),(481,3210102807980673679430),(482,1504246261309063182),(483,1504246261309030414),(486,344404639948950028715977774019962511376520),(487,102816753819818),(493,193520154042445),(494,15052993570294656000066),(496,8080642294215360282803),(503,63779392602162),(505,9335142475223409205418),(507,828762948495360138),(511,134702725243050),(512,26391433527334),(514,12470404365078758055954),(515,130305953980587),(519,9335079442422288679059),(524,5132066197918740406717715165331656),(529,981890282352779328),(530,921139219441970303187357696050),(536,563009333223759931),(541,188022327492678),(542,188022327492630),(543,188022327394326),(544,1540278906820018198),(557,626472924439766858985140256943),(560,8121016376),(562,1558296054712647754),(563,12765664863547799822362),(564,1558296054712582170),(565,1558295504352788506),(568,128657693171867),(570,1053963273782313099),(571,995415378779332754),(574,9298276039463033053394),(583,3948067152569081397327),(584,14942425704639981224002),(585,255041945181199821217651351566),(587,68727262240828),(589,8412701696994047139994),(593,1139536064882999453),(594,139104060383445),(597,1139531116342124698),(598,1540278906819895321),(599,753743),(600,315),(601,12765628834750780792858),(602,76473708765685620539859116),(603,8486344547653704138899),(604,986399379404021782),(605,2883676),(606,23623073872),(607,2883664),(608,76473560948512811589664939),(611,194620672491619),(612,108211921663782136115421222),(613,16242262243),(614,76473561083632895910969488),(615,15705358563),(616,1139544861848338604),(617,1859759),(623,1139535512979595432),(624,62871780481835524919836807),(625,2072805),(634,8389263389),(635,75264598429080764441837767),(636,986406528444940463),(637,76473708774692820130160822),(641,972895730905047175),(646,120960977592459),(647,4362567697),(650,1139539362880913579),(652,136355080093896),(653,128108541313192),(654,13355929156955920621615),(655,9334921798841533825192),(659,199027308986435),(663,5839142934),(664,833262149740863630),(671,138553096110173),(672,1139547609620979900),(679,968389380350853254),(680,2515288693821595256373964144181282),(684,130307833036972),(685,138554371711148),(692,76473192153242926384005267),(697,9150621001733594791992),(706,5132066186432210919250982914605224),(708,76471457997153916479946886),(714,8929282580404407320715),(717,864787346192810134),(718,7121289990349050462352),(719,968374536943911051),(720,12322906976431257542726),(722,73450729886136926427529366),(723,921065172587917929112461074484),(724,4575337528513956446274),(725,10884029392041627942946),(728,11878801464),(733,8966153565948462940307),(734,986391135013691527),(736,1135043461982617780),(739,1094498968963309715),(740,1693419988130259000),(741,1121499123834757255),(742,1035913683048046683),(746,8966153571994233585811),(747,28790456399),(750,846779544618819726),(756,37783211989518006096617498),(758,102814740168732),(759,58830449360938),(760,6936818045462168944774),(766,8486488680436113793171),(768,432),(769,14351864145614343323654),(770,2089335797133173826439968242941962),(771,14499438098204019736582),(772,9150449853955188408377),(773,14315123789751604543522),(774,14942159955973048975366),(775,1121499123901980711),(776,15089887040847405711394),(777,1049465171444301974),(778,7932942225992777425031),(779,1121530463070650568),(780,1089990971020664967),(781,3547451),(782,846779546028163215),(783,118209245298823),(785,126456119214201),(786,986406528444915883),(788,12212194965348715659298),(789,14794739135668052885538),(790,4125806661722910743014263376384913609589063714),(791,3187015),(792,1094477526070411414),(793,9150688562879261024410),(794,968374534997622918),(795,968374537145409671),(796,950362337122140307),(797,968374534997680271),(798,73146948904731627220058258),(799,76169411027718040785748122),(800,486432194827878447),(801,3547439),(802,8965964399369407094918),(803,806229005225246854),(804,62266284428242797739458694),(805,1558295504352665629),(806,1139547611231781052),(807,3547447),(808,76171514204267911373553831),(809,626468388938715869480406302854),(810,8634112154473641828406),(812,129361814882671981649944602),(813,842274847292006575),(814,80273610948675),(817,1139513522210095274),(820,3547457),(821,14942313105852063088706),(822,9150621001736815902776),(823,1035908187906162790),(824,1094492919501873291),(825,15052993570294320398402),(826,8486466157489234174016),(827,121510666248348),(828,8634062628076712550547),(831,3383631),(832,1139531114798727325),(833,481935193277063182),(834,3514703),(835,1121530463070388391),(837,3383639),(839,1657391190574424112),(840,3514711),(842,119860593131664),(843,76473192009125538680750227),(844,13577348633185682464815),(845,3514715),(846,1116972981198831736),(851,76171514204267911373545639),(852,1139516821147680944),(854,1053922586415644778),(858,1139547610761617589),(859,3449191),(860,8486326530506415587462),(861,1896078671618916402),(862,92),(863,73148646000643767215185958),(864,3383659),(865,9335174003719671251113),(866,1504245711217238030),(867,8634112159971199967296),(869,8486430116046624153744),(870,91277847448039477437923375),(872,133605830647955),(874,68726658236496),(875,73148092607368896418242694),(877,517964540790104090),(878,486439342593024047),(879,139100771664029),(880,75264044968212307621019794),(881,9298086840439994327101),(882,3449203),(883,8929206034605582499975),(884,128106997809320),(885,35737819283481),(887,9335174024060367970472),(889,8486470661088258408595),(891,517972787932479526),(892,1040449725516800150),(893,1892398),(894,828762946549137542),(895,139100771729565),(896,134704335896755),(898,68727262240860),(899,74960485199096212155089038),(900,1121524965713928361),(901,9298212975317508284491),(902,4362567728),(903,8634062630277010899082),(904,113809789468811),(905,420),(906,424),(907,517970588104056911),(908,76473745663672971553325268),(911,1139544311555645621),(913,968376736503939206),(917,16711983318),(918,114857251076358489888112700),(921,1135022565288525917),(929,1695790),(930,76473561097148644541825180),(931,136352328237113),(936,11437274089914821189654),(938,108202661326189092844003375),(944,1026919683100868776),(945,113261912137782),(956,120960977576075),(959,119861331779735),(960,9298276039463033012434),(961,1139547610359202005),(963,819735405792378934),(965,837749804301860922),(967,968379483135492160),(968,1441187618846343197),(970,927821796849270862),(971,12684107823),(972,1121530461929758904),(973,981864992377716826),(976,347),(978,8633923006042299809964),(980,1089998115900416135),(982,2434178864865653283477311055216692),(984,1135006073687965820),(985,23623073871),(989,9335151504415446753448),(990,562985690703568913),(991,9150454358104572575917),(992,35738087718941),(993,120406858719254),(995,209),(997,990912328974688403),(998,9298276039463032750258),(1003,13577366647032892629039),(1015,14020088509751536082989),(1043,75264118723646360825258151),(1055,103367400792108542871592982),(1058,4746598883509989897574609851596936),(1059,103371201321342812893478934),(1063,13825605724),(1069,1035926881885814886),(1073,15369650290),(1075,963870386151342219),(1076,73146875099735434166681735),(1081,1687696),(1087,601708682971479263127449272524),(1089,120410617364573),(1090,105564794388529),(1091,1504246261309063238),(1092,138552290803856),(1093,129207382007947),(1094,1116994966531817529),(1095,136904567161014),(1096,13208386729564038815782),(1097,981886983818403975),(1098,468418346074177583),(1099,68723839205405),(1100,3449209),(1101,113809789468807),(1102,9150454358654328373421),(1103,9335151499467107565724),(1104,106115086557238),(1105,118211392782471),(1106,3383599),(1107,8966176068551893532811),(1109,66528238764088),(1110,193522435842065),(1111,1925166),(1112,100954604024655382099607599),(1113,1094498968694907027),(1114,118209513709706),(1115,753744),(1117,68727262240859),(1118,126453501706321),(1119,3481959),(1121,74055635513298410416554126),(1122,8121024568),(1123,119860592590929),(1124,13356005718149586182223),(1125,9150449851748246241302),(1126,221),(1127,599232499111769452597506064552),(1128,6979977264),(1129,1026937277300465809),(1130,626472924476817994562544238760),(1131,175926222979119),(1132,428),(1133,2883601),(1134,101167351849095),(1135,11142315338119512449038),(1136,8486322008206566809616),(1137,1094477525801844870),(1138,118209782169742),(1139,11806479192865622130736),(1140,1135026962529230929),(1141,100616790794378),(1142,1135043460975263849),(1143,139104596893867),(1144,5132053817913626334644123978662043),(1145,1139547611231568050),(1147,73450877460084016599351430),(1148,963850593868234838),(1149,3514721),(1150,414374600789917743),(1151,3481935),(1152,1139547611231649965),(1153,3449143),(1154,544992184123121689),(1155,7600923349558523183151),(1156,3416379),(1157,183623744012302),(1158,1134987379708313724),(1159,864771402066083904),(1160,4612167954170353557551),(1161,103366643605651),(1162,968376735967191175),(1163,842269349062525062),(1164,3481903),(1165,11807051182454293848111),(1166,1117021365884239977),(1167,599233709255209296722970951818),(1168,9335169500120178032760),(1169,101167351947411),(1170,105558351282222),(1171,118761685926023),(1172,100615649910926),(1173,136351186878542),(1174,23624130639),(1175,105563519320203),(1176,968391031765778567),(1177,16980418780),(1178,3449175),(1179,3394556729670939041817),(1180,1040432131183337622),(1181,1139536064883155144),(1182,11806479223652350386231),(1183,3416445),(1185,14315123807345938333762),(1186,16980418748),(1187,1139547611231617208),(1188,9150621001729165500463),(1189,1135026966689980494),(1190,16309330098),(1191,1139516821147631770),(1192,66524816007216),(1193,465521978879489530049099808910),(1194,9003105611335123452051),(1195,120409073827982),(1196,76473745663674068514472104),(1197,864771402401169472),(1198,824241204979908742),(1199,102814740168794),(1200,96217603424395),(1201,102816082477195),(1202,1139547611231699122),(1203,13651113095330339184727),(1204,2398346971951317434382),(1205,1139547611231748280),(1206,1139547611231748312),(1207,1040455772025438313),(1208,927841584031473712),(1209,1135009371148263485),(1210,12618608874393025790031),(1211,8486340029205837258813),(1212,7261850416460390495037289012781098),(1213,8412557571359201657000),(1214,9298212941231439749181),(1215,1094478076094898315),(1216,1026919682631073959),(1217,1657384041802375215),(1218,1035883995227152407),(1219,16711983288),(1220,3481969),(1221,113262583226432),(1222,9150404784419448447030),(1223,102265117949968),(1224,9335147005211651268781),(1225,1099011914909573335),(1226,15436898479),(1228,1058466323049701515),(1230,95667175825468),(1231,1094477526137757831),(1232,8486484158686758821927),(1233,972895730300936330),(1234,68915671629080378624761991),(1235,9298280542513307254996),(1236,626472924476817994562208727191),(1238,96723216208178772049739824),(1239,2028448958775171461897076169121826),(1240,416),(1241,32438948806682),(1242,1094477526070509718),(1243,1139547611231617193),(1244,3416435),(1246,73147133372170714242826386),(1247,846779546565165203),(1248,9150639008432972570679),(1249,7600923335263932358715),(1250,63779392733266),(1251,120410617364555),(1252,8634004010904221769771),(1254,13651153631026661179442),(1255,120406858768467),(1257,981890277923299383),(1258,1121521114201645228),(1259,1067448780742549642),(1260,1657384041802375185),(1261,9298145413631751454874),(1262,68726658187306),(1263,68726658039856),(1264,68723839295535),(1265,118207634554904),(1266,6107562013),(1267,56826413126651923451830359),(1268,846779546028318867),(1269,120960977617083),(1270,1026919682631098536),(1271,927840490828922958),(1272,8486430115490425069607),(1273,1139516821147631786),(1274,1139544861982597307),(1275,8633913996085943459883),(1276,1693419988129865753),(1277,13208332681418425950255),(1278,8043483057952845250653),(1279,8966144560948835467414),(1280,175926223011887),(1282,16644685944),(1283,1657391190238421009),(1284,13356005718149585920047),(1285,66524816007215),(1286,869297544030929050),(1287,4362567727),(1290,986406529451647123),(1291,517946946456313882),(1292,136352328261805),(1293,1024029),(1294,79),(1295,139100838338653),(1296,66527366348848),(1297,3481963),(1298,6863017558368784269427),(1300,123617277192009961460531234),(1301,2434178864865468816027776591470626),(1302,11585073225236054728730),(1303,1121530462466654392),(1304,3416427),(1305,15053106169082238533698),(1306,411078048925822023393198867443441444667426),(1310,411078048925814595148352666896638757109794),(1311,120409074057386),(1313,113811198754843),(1314,8966135553199758000274),(1315,80),(1316,8388845585),(1320,113809252540462),(1321,1058466323049865370),(1322,8633918497494601515146),(1323,1139544860908855483),(1324,1711436585058926652),(1325,981870490338172944),(1326,7600923328665922953231),(1328,413),(1329,8486470663288824971398),(1330,1711436585663029340),(1331,1094495120404332698),(1332,1657393389530382384),(1333,7084252354570109820987),(1334,118211594215559),(1335,1089933789302071357),(1337,1139547611231781084),(1338,7084387452663326171179),(1339,120410617782426),(1340,4362567736),(1341,1139547611231649980),(1342,968389382498336903),(1343,130872972157190267312922638),(1345,8485795039221945589799),(1346,129205167079563),(1347,1090000867967975594),(1348,381),(1349,9039899997201130422428),(1352,963886330949066886),(1353,73450324125320197769977990),(1354,1360122824748220430),(1355,1139539913039519898),(1356,133605831188693),(1357,1094498968963555482),(1360,1360122824748253222),(1361,9335174031210683621558),(1362,1094498968359362743),(1363,481917599077490714),(1364,1441220604597755933),(1366,68725584314442),(1367,8634067138824709456076),(1369,486432744583692336),(1370,120409141239986),(1371,1630371791766306890),(1372,47834125090838),(1373,1099011914909311159),(1374,202317388111945),(1375,43985767317574),(1377,102815746965565),(1380,127006478778432),(1382,1024091),(1385,8154397743114857177230),(1386,12765664862997775466522),(1388,9150620954450769600583),(1390,109413756493959),(1391,1360182748199043086),(1392,1135026962529230864),(1393,8929070911222122463402),(1394,8486331036855090659496),(1396,1612355193965133894),(1397,1139513521673158810),(1398,1089998668676251814),(1399,8389353552),(1400,11585037196439035723823),(1401,9187523501482879549624),(1402,68723839295536),(1403,986403780672577675),(1404,4362534960),(1405,62266099870727869073277062),(1407,101167352135815),(1408,139104060121269),(1409,95667175825457),(1410,864791189852258327),(1411,106115020234926),(1412,133605831123122),(1413,136904768463029),(1414,1139544861848600780),(1416,9335079424828693086347),(1417,124806851911818),(1418,76473745663674069051441309),(1420,1053937981860438159),(1421,1139547610627350707),(1423,145657470096019569166547312004427082432546),(1424,963884131925835915),(1425,133603012305043),(1426,1139540462862344379),(1427,1089973376687325319),(1428,8929070911221921120426),(1429,2941275),(1431,371),(1432,369),(1433,2535548816574497813508442351271970),(1434,120960977551547),(1435,1103507265045233832),(1436,1657393389530579024),(1437,76473745623141674552754376),(1438,76473745632148873740386504),(1439,1657384041869484049),(1440,1932092074401251350),(1442,1035943925054292115),(1443,4362534959),(1445,335),(1446,8634098644228005576842),(1448,8929206035155875692742),(1449,1139544311555875029),(1450,1139544311555596466),(1451,105565264421038),(1452,70730056473670155645575322),(1456,1117010919316668566),(1459,108203104088588605979025455),(1461,1139540462795194525),(1462,1139516821147566234),(1464,1089975025887764626),(1466,8929066404872709161106),(1469,1135035763588415581),(1472,1053958323832209555),(1473,73148646126798443791212718),(1476,1094477526137757862),(1478,1139544861915447469),(1479,8929061901822569136274),(1481,1121521666105204940),(1482,1040450275608289415),(1483,9150639005135377129515),(1484,1139544861848379573),(1485,1441220604597854264),(1486,1441220604597854256),(1488,616564265785070719723181252782),(1489,1139539913106481325),(1490,1139547609687875765),(1491,927820693310414895),(1495,968376736504135827),(1496,9335174031759029797048),(1497,1630433364417462314),(1498,9335174015264610517173),(1499,130306826453197),(1501,14564376781),(1502,1121530463204868153),(1503,8412701700842472407194),(1505,1657393389530579023),(1506,1121529911972421813),(1510,15089887047994768236578),(1512,1026942225639629000),(1514,1121529913046393045),(1515,69521167673662056447795350),(1516,1094478076094660755),(1518,1089990971155439762),(1519,1139531665762771132),(1520,1135020366264770638),(1521,4746623651983399795855580090941575),(1524,1135035762783133774),(1526,1000292125770471208420668547106),(1527,14020088505352482938909),(1530,1441187618846318617),(1531,102816485294234),(1534,133605831155925),(1535,981904030141407378),(1536,76473745663672971284644009),(1538,120411087610010),(1540,842273196279382070),(1542,103366643761299),(1544,138550679658550),(1545,7933036814230610911367),(1546,9298212957725321977899),(1547,599232499111764944048062873734),(1548,1103514961828012178),(1550,1950085030084952078),(1551,1139544861915488429),(1555,1067450430144184464),(1556,6899906535768877908119),(1557,1035937327380496551),(1559,98416425255046),(1563,1094498968963571890),(1564,1094498968963571893),(1567,73450582456316567458594962),(1571,128658297176111),(1574,1040432681274458250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334171c10f0ed1 0x2a9c0648bbf100e 0xf2c4698b09041e 0x203c26782b307e2) (w 0x202c2af8563124a 0xbdc1de82050fd2 0xa617b890f0052 0x972066c37314d1)) (q (w 0xdcc0c78401027a 0x1fa41de892504bb 0x972159c2f7101e 0xacc487425d85ee) (w 0x2fc44d42b385ee 0xace2af82b28613 0x243c195c0ed0611 0xdd617b80290566))) (q (q (w 0x3641dbc4230db5 0x201440383090192 0xbdc1de82051022 0xa4159890f06ea) (w 0xef4102402985ee 0x6e4314837e8567 0xa821bac4db0742 0x9bc136817d043e)) (q (w 0x211210fc2f7005e 0x2b0c507406180c2 0x1dda1d0c27d00c2 0x13821e4c87105c2) (w 0x2c0a1e5c3d70056 0x140148af90ace 0x2f8a1eac2710006 0xdae001832706d6)))) (q (q (q (w 0xdac28c85cb0a35 0x20f21f2c55f11ba 0x135c425886112ce 0x158c1f243f189ba) (w 0x21221f2c32b07aa 0xfee397876f0f7a 0x2b5442b88970ee1 0x3d607a89b08853)) (q (w 0xfec0c48bb30bed 0xc2406c85990806 0xb1c11d85830b0e 0x59c50784c502d6) (w 0x210440c883b1086 0x1401480110e5e 0x288c45f827d0006 0x26c44dc83f10e2a))) (q (q (w 0x81419585630ace 0x13341e54011877a 0x283c16385f908e2 0x59e03e830901b2) (w 0xf2e1e5802309c1 0x28842f285d910f9 0xddc1e583d90aee 0x32450784290792)) (q (w 0x16640b3830901b2 0xf541f2801101ea 0x140148b0304fa 0x1b4c46c869b0006) (w 0xcac2b1856714c2 0x1ce2008c3bd040a 0x236447d801111b6 0x2bfa008c3bd040a))))) (q (q (q (q (w 0x157c1ea8011041e 0x59e5818af88023 0x2154244810f0ef9 0xc0028029120a) (w 0xc2619586bd0022 0xbe41f5866b17d9 0x1d342418a0f0d32 0xc243a9875d0e82)) (q (w 0xa452386bd0746 0x29843698003000a 0xcac4d889b907e2 0x1d5c14482f88613) (w 0x14014830910de 0xace159827d0006 0x56c1a780bf043d 0x159c00880710566))) (q (q (w 0xe645698bde843f 0x16dc46983d70742 0x157c353868705e2 0x1c400180050052) (w 0x267c1958add0022 0x2b9413389a5003e 0x9f2008c21f0b96 0x14014801f968e)) (q (w 0x158c00882710006 0x44395821e8023 0x30544d940118ace 0x87e06d897280e3) (w 0xab43fc81f305fd 0x1c43ff42b38962 0x1c6064821f0566 0x161403888cd08f1)))) (q (q (q (w 0x1ba4380824506d6 0x1401485df0bb6 0x157c13e80110006 0x159c572820f11ba) (w 0x87c50740718ac6 0x17641cc870108f2 0xc1b4836f068a 0x11643748090843f)) (q (w 0x1204193821e8123 0x176412285850d7a 0x2b94038809106de 0xc002802911ba) (w 0x157c2b3827d0022 0x9c400f40718ac6 0xc002802900e2 0xa4c02b401f8ace))) (q (q (w 0x7e001801f02a6 0x21a202bc17f1899 0x43c29f4071800a 0x9b441382688123) (w 0x5fe2b180c514fa 0x74c4c3401f803e 0xbc424e85fa843f 0x26943538b930aae)) (q (w 0x2b9428180c50dce 0x442e5899f04ce 0x74c10f801f0ac6 0x7e2b3827d039e) (w 0x1c16a82fb0845 0xa4c2e98383075a 0xf640bf8c13051a 0x1fa452386bd04ba)))))) (q (q (q (q (q (w 0x2e4c22b856704fa 0x14014880b0a06 0xbdc2af880f0006 0x304c394417f803e) (w 0x291c1c183d907da 0x133c0bf83870dce 0x3142b185670abe 0xbdc40585031726)) (q (w 0xc002801f0052 0x5fe46d8728803f 0x18c210fc0c514f9 0x2a9452280a50142) (w 0x15bc218425d8452 0x249a159caf5116e 0x2ec34e42fb88fa 0x7f440742ff8182))) (q (q (w 0x11541ac43098e6e 0x2784487432b8652 0x13dc2254345921a 0x169a1a7cb930666) (w 0x2f342be83598de2 0x151406985290396 0x180430d87151446 0xd621b4c2cf092e)) (q (w 0x1eb42ba4359979a 0x14a40e583690afa 0x1c54511898901a6 0x125c21386010c36) (w 0x151421883a3059e 0xdac1b08b1e86d7 0x277c2ba82770746 0x19a438a898911ce)))) (q (q (q (w 0xb3c24b84270c02 0xe321b0c5450862 0xdae3428525110e 0x18341e38013087d) (w 0x117c049837f080a 0x21bc1b58587156e 0x1eac339835f0a12 0x1a443428865104a)) (q (w 0x26e438a8a2311b2 0xb3c24b84271362 0x1ff40c985450862 0xea2009c6890cfa) (w 0x4c190839f098a 0x10c438a8a230ae2 0x1ff42a28359179a 0x7ec3d581f7024e))) (q (q (w 0xf74495401390ca 0x86451680130daa 0xda45e6835904fa 0x20943d5836103e6) (w 0x109c300861b10ca 0x151421882cf092e 0x2e6a009c7fd10ea 0x1804334801304e6)) (q (w 0x47429440138ffa 0x44c2ce41938232 0xbdc5b882310482 0x4445b687328643) (w 0x7d40ea818501f6 0x23ec32181130e72 0x43402f88d90c02 0xc84072809f014e))))) (q (q (q (q (w 0x51443643218f92 0xda6089873886c3 0xdae46c88fb01f6 0x125442980b510f5) (w 0x4443bd40b58912 0x2d6190836b016a 0x1ce2190c55f1069 0xc840dfc113037e)) (q (w 0x158c1b086be86d7 0xdac17b87e303ea 0x6fc41a80b50f92 0x2d1c3e440b586d2) (w 0x1d6c05a88110512 0x21ec18985f8837f 0x1f8c1638271027a 0xc3418786bf173a))) (q (q (w 0x180433488110dd6 0xa8e15187c9016a 0x7c0c289bf0385 0x260c09e88350802) (w 0x7cc2408a6f04ce 0x1c544c482c71022 0xc820e1c0b50f92 0x70c3fd82a3143a)) (q (w 0x283c37582710fc6 0x1d6c3e481f3168e 0x6fc43c80b51022 0x2d1a0dfc6bd0902) (w 0x20443ad87c904f2 0x183c55041c3816a 0x184416581b30ff6 0x24641f588790ce6)))) (q (q (q (w 0xa241408483090a 0x1c545238271050a 0x1e9c5a38a0f0d7a 0x20443e488611046) (w 0x6fc3ad8853016a 0x19ca05ac1c30fc6 0x1af4523848307be 0x6fe46c88fb07b6)) (q (w 0x17ea0e1c3a50aa1 0x159c41a4281880e 0xa261f184f4850b 0x28a424b823d14f1) (w 0xf8c14242a3979a 0x12a05aca47016a 0x237a025c2f7074e 0x1a7c027428586e6))) (q (q (w 0xc8650e88028627 0xbdc27d436185ee 0xdae26288c886d3 0xdbe24184851285) (w 0x2d21bfc1750169 0x41c30e4387986e 0x15641938352871b 0xb6c0948b25005e)) (q (w 0x147c17482b90da2 0x2ae2017c10d0e3e 0xbc05888ab15b2 0x67c08981c50ae6) (w 0x5cc0be838d03ca 0x134428f85990b5a 0x158418b8271007a 0x134c38f856705d2))))))) (q (q (q (q (q (q (w 0xcfa017c2f70aca 0x295a16dca7b05d6 0xa7a1a9c2eb0b16 0xbc0cc8a0d05b6) (w 0xba418b82f709a6 0x5bc2da84c0805f 0xbc10181ff0a3e 0x1584268402f85d2)) (q (w 0x76c1ff416f85d2 0x5be101851f02de 0x116c57181a10969 0xbc0b7831705ee) (w 0x6641f9416f85d2 0xbe17b802f02de 0x4342b183cd01e9 0x44c0198649016a))) (q (q (w 0x18f410780051226 0x66c01e812f129e 0x174c2e889450b32 0x6ec18b813506da) (w 0x2c9421a8b8305d2 0xfcc0ce88ef0382 0x213a019c02f05ee 0x70459284810226)) (q (w 0xd520b7c2f707e6 0x23643a987d90d22 0xebc569833513ce 0x5bc08380ed094e) (w 0xf405a803301fa 0x2c9421a84810b32 0xbdc1f981c111de 0x16b444e403385d2)))) (q (q (q (w 0xba417b88ef0376 0x29ec613889c82df 0x4bc17482f7164a 0xbc3548207119a) (w 0x13fc01b41a18066 0x41433b812509fa 0x44c0e880e9020e 0x283407e8c0d025e)) (q (w 0x16b419f8c1f099e 0xd4c0d0829d14f6 0xcc0b78a0d057a 0xba417b8135025e) (w 0x5d429a81a48067 0x16b432684d11546 0xcc174894505ee 0x10dc04b80aa806f))) (q (q (w 0x2ae14a824e812f 0x5dc0bd842f0bc1 0x2ac28f889f0d86 0x44415f8ab5012e) (w 0x7b43a2409785d2 0x5dc0bd85370bc2 0x147c59480b30d86 0x13444fa811105ee)) (q (w 0x44c61340ab85d2 0x2ac09882410d52 0x192204bc9f5012e 0x19dc57940ab94a6) (w 0x1400481a90156 0x10d460c80b30572 0x157c10881208157 0x41c08286770aba))))) (q (q (q (q (w 0x1e9455a8a8501ca 0x5e408980ab057e 0x1b0c0bb817b02e2 0x25c2dc851f1652) (w 0xbc17482f70222 0x1e9204bc0370066 0x2c9401780330a66 0xbdc04b8ba51652)) (q (w 0x275a055c2e9006e 0x2ca40558c190012 0x25c52b8b25174a 0xbc17482f7006e) (w 0x14cc26840378066 0xba41248b01079e 0x2c1c35440978066 0x23da04bc02f012e))) (q (q (w 0xf5c03e810700f2 0xe042ac83ad0762 0xbc1748b250abe 0xdc04b88cd0066) (w 0x51413f8258812f 0x44c17b88a107da 0x10fc45e86930c9e 0x9f404b83351572)) (q (w 0xbdc01e8037005e 0x281c3ab40978226 0x1c92055c75d0e36 0x2dc3f287df140e) (w 0x9f404b8b310156 0xbdc01e8037005e 0xde08988730226 0x3b40e8855d16b1)))) (q (q (q (w 0x4442b18694812f 0xcc01782e9012e 0xbe089803705ee 0x2cda019c18d0219) (w 0x165c05a403789ca 0x3f617487a4812f 0x25a08dc11b0555 0x4be1fa84c30afe)) (q (w 0x2d20b7c5b51731 0x2334539417191e6 0x21d4341885482eb 0x264c1f0863282f3) (w 0x16603d805882f7 0x63638780a7147d 0x78c0c683e702f1 0x1fc41b805900be))) (q (q (w 0x1dc03d869d0ac2 0x2d202cc0730e76 0x1b8c39641798b76 0x86413981b08343) (w 0x1944f8416d82da 0x287c35e41a591c2 0x104405a41b1852e 0x7fe2bd82328377)) (q (w 0x2d2101c2210169 0x164405a4207844a 0x8862c780b48423 0x2d2112c5930169) (w 0x15ec265423391c6 0xa562c680b4849f 0x107a118c57b0461 0x16b405a42978af6)))))) (q (q (q (q (q (w 0xa7e2d980b4853b 0x2d216dc40b0169 0x15ec20e4317881a 0xd562bd842086a7) (w 0x2d21b6c4170169 0x162c05a4381882a 0x8a611480b4871b 0x2d21cfc5af0169)) (q (w 0x8ac05a422d845a 0xe8653380b48457 0x269a1d1ca930169 0x2a6c05a43c98af6) (w 0xf363c080b48797 0x2d21e7c8a70169 0x26d405a43d594e6 0xf762bd8b5087b7))) (q (q (w 0x2d21efcb530169 0x2a6405a43e19646 0xfee5ea80b487cb 0x2d21ffc57b0f51) (w 0x15ec1a0440397fa 0x101661f80b48683 0x2d2205c57b182d 0x15ec5c7440d9872)) (q (w 0x5760ae80b48823 0x7e220ac57b1379 0x23c405a41f98af6 0x10762bd8650882f) (w 0x2d220fcbd90169 0x1f3405a442192ca 0x10be4c980b48853 0x2d2218c99f0169)))) (q (q (q (w 0x2e2405a44359576 0x10fe32680b4886f 0x2d2223c57b1185 0x25ac05a444b96aa) (w 0x11665e280b488ab 0x2d21b3c3670169 0x1c7c05a445b93fe 0x117e4aa80b488bb)) (q (w 0x2d2238c57b150d 0x251c05a447d94f6 0x121658a80b48907 0x2d224eca450169) (w 0x15ec594449f9546 0x12d62bd88ce8963 0x90a260cc010169 0x175405a42438af6))) (q (q (w 0x13362e380b48997 0xaba270c57b0c31 0x15ec37342af8af6 0xd5e2bd835689cb) (w 0x2d227ac57b0dad 0x1b4405a44f78ce2 0xd961b280b489f7 0x2d227ec97f0169)) (q (w 0x21fc05a45039322 0x11e02380b48a13 0x2c9a28cc8f70169 0x15ec576451b8af6) (w 0x69e2bd81a68a43 0x2d2292c57b123d 0xcfc05a45378e32 0x15364b680b4867f))))) (q (q (q (q (w 0x8222a8c9a90169 0x15ec2ca42098af6 0x81610280b48aaf 0x422177c57b05dd) (w 0x18c405a41098af6 0x15be32280b48ab3 0x2f722b9c57b16e9 0x253405a457d8af6)) (q (w 0x37e2bd80de8aff 0xfca1a5c34b0169 0x15ec02e43f38af6 0x161648080b480bb) (w 0x2d2188c57b0621 0xbd405a458b92b2 0x163646a80b485eb 0x2d22c7c9b70169))) (q (q (w 0x22cc05a42fd85fa 0x164e2d280b48b23 0x2d2075c0eb0169 0x13405a434f869e) (w 0x3d62bd80f4809b 0x1c21f8c57b07e1 0x27405a40718af6 0x2ce2bd80b2813b)) (q (w 0x2d217dc2fb0169 0x97405a432b8656 0x5be0b780b484bb 0x2d20bac1750169) (w 0x221456f40b582f6 0x260417882bc82f7 0x117420b84e3071a 0x8d416d81e109a6)))) (q (q (q (w 0x29b42be8151122a 0x268c30f80ed000a 0x22da016c003005a 0x245434a41518a7e) (w 0x7862b3861f01da 0x18dc12082b90e0d 0x16c40f242db84da 0x2d8414b845c882f)) (q (w 0x144a28515000e 0xc40c1445d846a 0x76c0cc82b708ba 0xa6c3a3866d082e) (w 0x134c48a80f305b6 0x3b42b085670aca 0x784089802d0c3e 0x113a079c07b0182))) (q (q (w 0x249a14dc5cf0832 0xa6c06f81830ba6 0xd2400284d10842 0x37c00384530062) (w 0x8d4268842105ba 0x140ed8199056e 0x159c2b2856109a6 0x184c58580068063)) (q (w 0x79415e806f0402 0x187c07689150062 0x44c447802d0aca 0x3040f080f300f6) (w 0x1c32d85d88063 0x1bc1008613006e 0x223c01882b903ca 0x44c01685650c3e)))))))) (q (q (q (q (q (q (q (w 0x3cc03d80c103c2 0x80457c83708063 0xa3415c81e503ce 0x9b431b85cb04e2) (w 0x78408980f30062 0x1ec060861f005a 0x67c1048232805b 0x2db41748945129e)) (q (w 0x245c1604031805a 0x2d411a4037883e 0xdc2b284cf0852 0x158417b802d01d6) (w 0x632037c1110062 0xbdc312841503f2 0x159c11a80b58ac2 0x1be03781110062))) (q (q (w 0x542075c35f0b41 0x44c0e28111016a 0xe241b140b58062 0x13e41d081bb0246) (w 0x133c2c88151005a 0x2d42b281110656 0x15840378113038a 0xed2018c5670062)) (q (w 0x484258406f8916 0x243409682e905ee 0x257c2f680c900de 0x159c3ca85610d5a) (w 0xc4072802d01d2 0x166424585e880df 0x48c4f98211121a 0x159c3ca806f122e)))) (q (q (q (w 0x17b44af81250d5a 0xc406480e501d2 0x11aa018c02d0ac2 0x32404b83f50f42) (w 0x1ab44af879506f6 0x48c09285670ac2 0x1be07280e9005a 0x302405ac27914f1)) (q (w 0xe9c1ab80c313c6 0xb1c03780ed0ace 0xb407280e90062 0x245c09182bd0aca) (w 0x1be074802d01ca 0x372079c1bb0e1d 0x2ba06ec02d00de 0x2a421980ff0496))) (q (q (w 0x1b1439e40a9889e 0x153a057c8390e16 0x2ec08681e30c72 0x376037802d01ba) (w 0x8b420f83810151 0x18d43c340a98176 0x1c3434f817e81ff 0x1c920bfc1e714c2)) (q (w 0x240c12d87d10a1e 0x5fc0f2813d0e26 0x1dc0188163021e 0xb1410789630162) (w 0x167c0cf82c1058e 0xb6016806f01ba 0x15443a38a791195 0x138c269800b0a62))))) (q (q (q (q (w 0x2fdc0fc80b10062 0x1dc16382c5041e 0xb4178859f12c6 0x1bc06e819f0582) (w 0xb606b89608017 0x47a037c2790e91 0x53206ec61f12c2 0xfba0a6c715098a)) (q (w 0x186c10a8af1047e 0x192c3be41638c02 0x636283889082ff 0x76e2bb83230ae9) (w 0x1f3a0f0c1310ddd 0x7963fc87f716ce 0x1f42100c3eb135d 0x1bb4212420996ce))) (q (q (w 0x2034104880e8497 0xa6e1f18abe8413 0x1f5215bca1d0fd9 0x86455342b9943a) (w 0xc8e50d87e685b7 0x1c32195c3b30fb1 0x52c11c435f858e 0xdee282852086c7)) (q (w 0xe063fe86cd10dd 0x21521c4c8bf0e29 0x9e43ab417f82fe 0xc6018802e876b) (w 0x6612b801904a9 0x23ec11c88db0e61 0x148440642398d22 0x14140bd828b09d6)))) (q (q (q (w 0x236446886430d0a 0xf9c3db83730c02 0x8c02f83db0e52 0x1b41c58025004e) (w 0x25bc468425792b6 0x3b43878a55052a 0x940138003077a 0x1344ad872907ce)) (q (w 0x17c3e882d3101a 0xe2c3db806d06e6 0xa2c34188068517 0xf9c02f804d101e) (w 0x1364ad806d0e52 0x2034026837b11a1 0x9c02f87d105a6 0xe2c3db8373004a))) (q (q (w 0x256c036872907ce 0xef41b0402584ae 0xf142918ac8804f 0x1b4c34281d50aee) (w 0x180453088d90c86 0x1ca41f387b706e6 0xe2c012890f00d2 0x2032026c05f12b6)) (q (w 0x9c3e8804d05a6 0x94487806906e6 0x17c1c5895b0f6e 0x13ec04f845a804b) (w 0x1f52013c405070e 0x114c53e83350536 0x3041b283770376 0x1340738786809b)))))) (q (q (q (q (q (w 0x6ec1b2847900a2 0x109c4e2404d919a 0xff400d40e787f2 0x95e07481f88037) (w 0x12b2145c2cb0c59 0xc2a14ac9d307fa 0x2d0446c42d384f6 0x1f644e982588617)) (q (w 0x1f9c3a8875e86c3 0x25cc535881486cb 0xe2e5448a5886f7 0x29e21fcc5450299) (w 0x32447243fd84e2 0x15fc1178862880b 0x1c341b844178272 0x106609b81390266))) (q (q (w 0x1c2212c27b05f1 0x3142724071818a 0x9f40f98418818b 0x4e409983710833) (w 0x10ce4a282c7026e 0x10cc2b384af105d 0x28ca219c9330902 0x13542a282a3157a)) (q (w 0xdc40fd881d0f3a 0xa8e09b81390266 0x9f4151856110bd 0xdc415989e1173a) (w 0x4cc21987b10fea 0x197c3698139026e 0x4dc099885b14c2 0xb3c20c85650272)))) (q (q (q (w 0x4cc1b884330f62 0xa8e3fa81370272 0x291a20cc4871221 0x29e4386823d0402) (w 0xdc440e879d09aa 0x4dc09987b1091a 0x125c24089330272 0x24cc3d8856110be)) (q (w 0x4e409b81330902 0x8f4507827c847b 0x4e409b813306e2 0x16c04d8102847b) (w 0x43c4f58b3500a6 0xcbc09b813903a2 0x2cfa02dc0e30662 0xb1c02d409b87da))) (q (q (w 0x213424a8775047a 0x120449987b1090e 0x4e409b81330546 0x2b343d840e38d7a) (w 0x4e409b813309c6 0x1dd4173805a847b 0x213435e8481092a 0x138c3d880e3047a)) (q (w 0x16e09c81370266 0xc942628a090e85 0x1ec438a8a23082e 0x4dc02d84e30fea) (w 0x4cc09c80e305ee 0x16c027882e80b7 0x20ba02dc8d911f6 0x16c42f8a1d0abe))))) (q (q (q (q (w 0x1e1c25c839680b7 0x8c02f80b1042e 0x216a071ca5100f2 0x1ab40c780e30ac6) (w 0x4a416282d90abe 0x30bc090812b025a 0x284011807914a2 0x234c1eb402388da)) (q (w 0x2d1c3f4406b80d6 0x1ae02d806a81c7 0x29540d481350461 0x25cc3f4412b8ae6) (w 0x2b8425e413386f6 0x4e6297803c826f 0x131438982190d75 0x85e356866f0f16))) (q (q (w 0x10b430b423d8f0e 0x2843bf841b0652 0xb66466850c8547 0x2fc2b1801d0546) (w 0x74c37e42a38186 0x159c13e82a30052 0xa8e06180bf0142 0x19bc13e814504e9)) (q (w 0x158c4f185670f0e 0xa8c05080b10f1e 0x4242a842758182 0x2052084c05b0142) (w 0x1d1c556810906ca 0x2c412c836104e2 0xb443ab42e787ea 0x1f9a168c2e7028a)))) (q (q (q (w 0x2ab413887470212 0xb443e887d9168e 0x197c389890307ea 0xa8c267874314c2) (w 0x9d41c783910ac6 0x5140ee410986ee 0x1f9c43888150ebe 0x1d64375880e83bb)) (q (w 0xf213ac9df0fc2 0x2c43e142d18f86 0xe6423982e7807a 0xc9615181090776) (w 0xcbe19683830835 0x424197855f0649 0x2c429741098142 0xc96151803d07ea))) (q (q (w 0x159c3c38a55042d 0xe3c2398563116a 0xa8c05083f50376 0x27e4490432f8182) (w 0x243444c85fb013a 0xeb42cc8aad0e26 0xe6418a82110756 0x278c3c38129024a)) (q (w 0xa8c05083f5116a 0xcbc22280c106ee 0x5fe0bf87fc862b 0x2ae0bf89f90155) (w 0x1194428870510ad 0x1664055809d0a7e 0x1a6c2678211058a 0x1b4c389889911b2))))))) (q (q (q (q (q (q (w 0x173423240ab94c2 0x83c12d89a1028a 0x240c46c869b0156 0x122407d40ab8e26) (w 0x5fe39287d90eca 0x236413e88fb0156 0x44433b85630ace 0xe1402983330226)) (q (w 0xfd4058831500a2 0x11241ee83770546 0x424192832f088a 0x2c3411a405180b6) (w 0xcb4216842b0222 0xc94084832f00a2 0x85c1d140518abe 0xa8c05083f50f0e))) (q (q (w 0xf6445b40ab8ac6 0x2ac015810987ae 0x157c028847b0902 0x6ec25c803c8157) (w 0x28405880ab0256 0xa8c02885670abe 0xc1518a908157 0x112408440ab8156)) (q (w 0x14423d84810156 0x8e028847b0046 0x144055c7c707ad 0x4e2011c0230216) (w 0xc2c01e41098182 0x2c401183350892 0x2a42011c2a307ea 0xae151802b0892)))) (q (q (q (w 0x9c424188bb1219 0x240c4fc825905fe 0x278c2cc87131132 0x157c24e82110d5a) (w 0x1e1c092866f028a 0x284058879b185e 0x9f4011877f0546 0x77209cc5630ace)) (q (w 0x43c088837304ea 0x77613e88b70a7e 0x14401580790155 0x2ac08481388157) (w 0x2ae15183f50162 0x158c2b380b103b9 0x37c2af8b0d0546 0x2ac14b842b065a))) (q (q (w 0x8f206fc0a10046 0xf5c08580790256 0x158c2af80df07b2 0xac2b382a307ea) (w 0x2ac1aa80c100a2 0x3072011c0a10046 0xae2008601034a 0x24ea028c05b0665)) (q (w 0x16c00640ab80b6 0x1e02d8006801b 0x2e4a06fc05b1679 0x16c59d410980b6) (w 0x4ae02d84a28217 0x1b8209cc05b0ec1 0x16c5e841a580b6 0x85e02d897a83bb))))) (q (q (q (q (w 0x116a11ec05b1349 0x16c242427580b6 0xbfe02d89ec8547 0x142218ac05b0935) (w 0x16c207432580b6 0xcc602d8b10865f 0x162a199c05b11a5 0x16c2c6435580b6)) (q (w 0xd3e02d834e86c3 0x28aa013c05b004d 0xe2c53c870d084e 0x8f4133405b892e) (w 0x69211ec135051a 0x3da0d2c38f070a 0x63c2f740f78886 0x1fac18f831b04fa))) (q (q (w 0x2e6c0b68b9c86cb 0x290c235416d859e 0x13ca1b8c31d0636 0xc644fd437b8712) (w 0x205a1c1c389063e 0xe0c40f85630536 0xe0e3dc831b0632 0xa6a0a5c14b0875)) (q (w 0x205a14dc31b0632 0x157c41043858abe 0xdc21c5c3650713 0x2364185869b0162) (w 0xe0a185c31d0632 0x158429343918ace 0x288c27688870ad6 0x1c4c38a86b711fe)))) (q (q (q (w 0xe0c18f831b0632 0xe4640f8391102e 0xe421cccb2f0b0d 0x52a1c1c3830aca) (w 0xf0a0a5c31d0632 0xc7418d831907c6 0xe0c3e982051032 0x20842b383648723)) (q (w 0xe4414d88170abe 0xe8e24c810a8723 0xe821d5c29b0709 0x87c32e838f0092) (w 0xa6c40b83ab05fa 0xe0c3e983910376 0x1f4c14d82048723 0xc2c1c543ab8706))) (q (q (w 0x20641c8881b0756 0x1e440b430b902e 0x1a6c202846a80f3 0x197429680790d92) (w 0xe1441082fd031e 0x1fac18e831f0636 0xc2c1c8881b0756 0x205c1c187d3003e)) (q (w 0x1dac166865880f3 0xdc401680c90d36 0xbdc40080c30b3e 0xe4440d83ab0fd6) (w 0xe0c3e9830b102e 0xdc603c87b9005b 0x19721c2c56105f9 0x1e43dc838506e2)))))) (q (q (q (q (q (w 0x205c1c187d3003e 0xeac1b240798616 0xb601688170712 0x1974115834b0d71) (w 0x1f4c061807f00fa 0xb418588170706 0x11ac5958ae8805b 0x23942b180c9103e)) (q (w 0xc7418f831b0632 0xe4440d83830fa6 0x1e4412830b102e 0xe62016c29b005a) (w 0x83c016831d063e 0xc7c18c837a805b 0xbdc5a3880080f3 0x24e43dc83830fa6))) (q (q (w 0x9c409e8079103e 0x30c016826904de 0xe0c3e9814b1032 0x8f42e582fe805b) (w 0x1fe2548aae80f3 0x1a0a5c94b120d 0xc44402426f8b96 0xc2e036810c8537)) (q (w 0xc6e07683198182 0xc7606080bb1219 0x1a7c25f88e90d79 0x1c2422a431f94c2) (w 0x43c57d434b8982 0x2e406a8009000a 0x291c24488c681ab 0x1d1c5a343658d7a)))) (q (q (q (w 0x111a182c30506e3 0x8f4137437b8172 0x83c2cc8210847b 0x1c10b866284df) (w 0xe0e0e786b8800f 0xa8217ec55f05f9 0x6221c2c4210896 0xb43354189805a)) (q (w 0xe2e01686028713 0x18121c8c02d0c0d 0xb42484399805a 0x33e01680ce8757) (w 0x8021d6c02d0b51 0xb40df4201805a 0xeee0168b32837f 0xdba08dc02d0235))) (q (q (w 0x43c0e2402d805a 0xf0e072841e86df 0x13f21eec2f70829 0xbdc1ce440589ea) (w 0x103e17b87be873b 0x1c9210ec21d154d 0x24f443a441581f6 0x21dc3f0880f0ff2)) (q (w 0x106e0dd8478882f 0x61a013c591004d 0x1940ea41879696 0x15bc13441f183e2) (w 0x15d220fc2290862 0x298420086d309d2 0x2e417e8178884f 0xaac02082ac82f3))))) (q (q (q (q (w 0x10f44e784ba8557 0x197c333868b11f6 0x15342c78612855b 0x10ae53a880e85fb) (w 0x2be2216c0b104b5 0x1204000443184e2 0x10ce09e81d68003 0x9fe39d827f1189)) (q (w 0x89612482410449 0x49a120c145068d 0x48c214443b8756 0x15f42294429824a) (w 0x4cc50b443d88a2 0x4e009887c8887 0x73214bc0a5052d 0x22d451f41cd8a0e))) (q (q (w 0x4b60968428888f 0xf52224ca1d0e9d 0x2ec227444b8aa6 0x287441944138826) (w 0x44c46d873688a3 0x1bda22dca610d3e 0x17ba00ac015002e 0x9f2020c0410086)) (q (w 0x83c09740438332 0x4be0a2875504b6 0x1f543ec87170fbd 0x600086bc8333) (w 0xb222ec2cb1469 0xaa41ae801b0c5e 0x236435e8a470d22 0x24d41b180f88037)))) (q (q (q (w 0xb60cc8713016e 0x291a07cca1d1061 0x197c0b6419987d6 0x5b64d8890914c2) (w 0xb3c02d42a993c2 0x21d41f1848e86bb 0xd8e41b885510de 0x17bc57c89c10fc1)) (q (w 0x662d5801888cb 0xefe45b83bf08d1 0x20dc3ea893d1071 0xbe2234c8030fda) (w 0x15d217cc7fd0c12 0x62235c4d909b6 0xb4c16582c903f6 0x14a4261821085a7))) (q (q (w 0x62c3f7854b0b32 0x11ce08b8aa088db 0x4a23cc9e11071 0x282c169448584f6) (w 0x1f7c10c895104f6 0x298432f88590f3e 0x14a2169c7131206 0x70a0c5c18b0a96)) (q (w 0xc1c34785790372 0x6e62838283050e 0xefa0e1ca0f168e 0xa0e46c869b0912) (w 0x6ec10f8123070d 0x17aa10fc4cd05b2 0xc3a1dfc4dd09b6 0xf8c3f641fb83f6))))))))) (q (q (q (q (q (q (q (q (w 0x7ee13b81fa861f 0x112e22581090139 0xa4c0a7844504d9 0x122e04e8361067e) (w 0xc92247c4571741 0xc96193832908ae 0xcfa121c2930485 0xa8c4e14457932a)) (q (w 0x2d1c5078271058e 0x21740b688768923 0x2c345db85f482db 0x160c2c3859907ea) (w 0x1e8c4ee87ae8933 0xfba08ec119023a 0xcd429043ef8b32 0x27dc4ee87e68937))) (q (q (w 0x622251c6550fc2 0x1882109c21b0426 0x21c2033c0670722 0xe460a288e1115a) (w 0x8540b184630561 0x8720b1c6010c36 0x58c0938399019e 0x534296854906fa)) (q (w 0x28c43c287db0caa 0x1f7c0a3813f1362 0x12ec50e894a827f 0x58e57787d8829b) (w 0x1c9a10ac49517dd 0x15b4366421d91b6 0x159c13e851d16ce 0x1adc3008643098a)))) (q (q (q (w 0xac64d88a310e26 0xac41bec8bd148d 0x23ec10e845b0ac6 0x876089855f11b2) (w 0x1d9a10ac5450429 0xac63ff87271492 0xe661f682150e79 0x874231c11310e5)) (q (w 0x12562af8462843b 0xfb439d850704fd 0x9fe0898a47117a 0x12be089856310e5) (w 0x8bc19f427f84fe 0x12bc267422f8842 0x125417b816f045e 0x291a0b7c21d04fe))) (q (q (w 0x87653087030732 0x23ec10e88db0e39 0x44c08882b111b2 0x5be24a845b02de) (w 0x161c1fa89c70bdd 0x1d3a10ec7130dca 0x126213fc4ad12ea 0x53c13e42b18432)) (q (w 0x5960e78164829f 0x9f20abc15704f9 0x73c040407b80f6 0x6a60e781a88103) (w 0x9f20cfc19f04f9 0x1cc13e407780ee 0x78e0f1827c80e7 0x82a0efc1df04f9))))) (q (q (q (q (w 0x73c0b0420b839e 0xe66269827c82c3 0x2d1224ac1cf1701 0x73c20544ad839e) (w 0x7e60fc827c8817 0x9f21cdc1cf0735 0x18dc13e44af8a62 0x3e007827c8973)) (q (w 0x9f21fbc3f704f9 0x27a413e415982b2 0x117e0e7845e897b 0x9f225ac1cf0969) (w 0x73c58c44c192a6 0x132e0e784ca899b 0x12da0e3c1cf038d 0x17c413e44b7839e))) (q (q (w 0x134e0e7865289a3 0x9f226ac96304f9 0x166c13e426584ca 0x13a60e78a5489c7) (w 0x30aa275c1cf0a31 0x73c0d344ed839e 0x13d60e786f2834f 0x1a5a27cc1cf0d95)) (q (w 0x73c3d244fb839e 0x3be0e780ee89fb 0x9f2284c1cf16ad 0x73c2b4450d8b7a) (w 0x14560e7899c8a1f 0x59a28cc1cf0b25 0x73c0304167839e 0x16602c827c80c3)))) (q (q (q (w 0x5ea07ec1cf01f9 0x245c13e417b839e 0x37606e827c8a4f 0x9f201bc03704f9) (w 0x95c13e400b8016 0xc6018827c84af 0x123a06ac1cf01a9 0x90c13e41cf839e)) (q (w 0x122e245827c8487 0x9f222bc45704f9 0x83c044407180e2 0x9f614782d708da) (w 0x5bc08982e50e49 0xa3e190816f85ee 0x20e216bc27b1189 0x9bc12a42e5943a))) (q (q (w 0x298437a85c9032e 0x13bc26186010c9e 0x1c4c35b8507028a 0x233422542558e8e) (w 0x4243c1805084df 0xa8c44f43418682 0x283c5a382c704e2 0x135c2c142a3853a)) (q (w 0x8dc224444b89ba 0x157c1478a610cbe 0x278448d4449915e 0x96a236ca610cbe) (w 0x13c401448f9506 0x262c57788068987 0x50430844d7902a 0x2d45fa81970596)))))) (q (q (q (q (q (w 0x298432f81bf04f2 0x1b9422586010c9e 0x215c3af82190e26 0x2bd4375875e8283) (w 0x137600d8806837f 0xb240b481170031 0x29e457c81970596 0x1b9422586010c9e)) (q (w 0xc5200cc2190e26 0x7cc2ba411781b6 0x1fa40378b4682d3 0x9cc145406f82de) (w 0xa2e5a38a0f03f6 0xe8a18ac13d0935 0x2af421d43a38652 0x126e3a182b68877))) (q (q (w 0x1b1c45b84810931 0x126638986e51316 0x233438986e50561 0x13141da80188563) (w 0x5bc24c84510562 0x126c3a184490432 0x1db41b78a468033 0x1a7c027882b0766)) (q (w 0x663a1801914c2 0x5bc06480db0885 0xddc24080d08563 0x1b1c55b87b30b0e) (w 0x1a7c40a8803101e 0x28c438986e514c2 0x220c3d940d19362 0x161c1fa8a610d3e)))) (q (q (q (w 0x86438986e5098a 0xacc2d1843a86df 0xdbc41c818b0a8a 0x28c436984c50b06) (w 0x1b9410c844b1362 0x298432f81fb0e26 0x3440b6811d01f2 0x5bc10c82b10e86)) (q (w 0x34624d84490032 0x50643881411071 0x7a4159809115c1 0x2984369811d0282) (w 0x3443a184d702da 0x126c224801902de 0x201c1b5880e8033 0x24640688151006))) (q (q (w 0x624315821b0495 0x2a5455081b3002a 0x141c2858a0104e6 0x1fe43f480e3028a) (w 0x1fcc3fb824703ca 0x197c128816f0f12 0x1adc300864314c2 0x6422487130dca)) (q (w 0x1b342b6851c802b 0x203440786c70412 0x11243ac40d184a2 0x344530865f046e) (w 0x26c45188019002a 0x180432187130d6e 0x65a0a0c16f0892 0x2240a286cd060e))))) (q (q (q (q (w 0x2dac4d0416d8432 0x49c0a18543019e 0x2d1c0fd8aa103b6 0x5b4169897703e6) (w 0x11cc16382c90596 0x5040c782db0112 0x5410c844b01a2 0x1b4c32f825102de)) (q (w 0x1804327864314c2 0x28c438986e50d6e 0x178c00c84491362 0x5bc06887e8802b) (w 0x1c4c35b86010c86 0x6422489b11462 0x17c1eb87ec81a3 0xcd41bb83c107b2))) (q (q (w 0x27ec55b87d7152a 0x91c3fc87ff028a 0x190c53086d30fee 0x28c438986b70c02) (w 0x34400c84491362 0x11b400c4141802a 0x560a0801501a2 0x46423940198df6)) (q (w 0x151416f81da81a3 0x5b603780188283 0x1a7c00a85630985 0x26b20c4c16f14c2) (w 0x944182418b83e6 0x298432f828a832f 0x1c4c37282190896 0x6ce300864301a2)))) (q (q (q (w 0xe2c04983ef0bed 0x76c0a1803b0a86 0x235c55088df0c16 0x1b4c32f81f303f6) (w 0x1c4c372844b14c2 0x63c300864301a2 0xb2c16482c705b6 0x12aa01dc2190112)) (q (w 0x6ca044c54106a6 0x139c0cb85c30076 0x6400a81890bc6 0xfb4066401582da) (w 0xaa443b403b8e52 0x1c4c37282190896 0x63c0e5891a8127 0x86400a81890126))) (q (q (w 0x64530865f02da 0xbe43f440158892 0x2c6c117401982de 0x112412880938842) (w 0x5b61cc80cd802a 0xeea0c4c2510032 0x170c02d86bd0332 0x1fa43f987890032)) (q (w 0x298432f81fb02de 0x5bc3f4801504a2 0x11243fc81890ffe 0x23ec49683d48033) (w 0x280432086670a86 0x12042a186dc80b7 0x16c163847d087e 0x66037801880b7))))))) (q (q (q (q (q (q (w 0x1941f385230789 0xb5a037c1f113b2 0xeb440941898a0e 0x178c0b78809101a) (w 0x247416b8874832f 0x7f40c487348333 0x1dcc1d6418992a2 0x1e440c4810f0eee)) (q (w 0x2814530865f04f6 0x642f181970e86 0x10945024189802a 0x203412a8812832f) (w 0x7cc1c041b384a2 0x640d98a0b0332 0x62422486010c86 0x66637d818982de))) (q (q (w 0x5bc0c485630641 0x10406783748367 0x94c09d8aa708ca 0x76c09386b10286) (w 0xb2c30883131542 0x7ec4328b9704e6 0x282c5a38a0f0316 0x190c0d980d103e6)) (q (w 0x2984300865f0da6 0x5422482510332 0x624273816f0032 0x332067c16d0083) (w 0x336224804102be 0x12420a1c16f0642 0x3340a1805b80b6 0x10400a801902de)))) (q (q (q (w 0x23b416b4041819e 0x197c24280131736 0x4e00c844914c2 0x1d0c2838bc308d1) (w 0x4c40688151026 0x298432f86d3082e 0x5bc224804104a2 0xddc4bc40cd8df6)) (q (w 0x151436a81cd0a56 0x203440a88130a0e 0x180432186d30026 0x26c451887130d6e) (w 0x298432f8417031e 0x944224804102de 0x204a009c0cd0032 0x2d1a067c81504fa))) (q (q (w 0x4c27380cf090a 0x1c0c5188417023a 0x29844d8865f0da6 0x6400a8251019a) (w 0x4e0b784490082 0x298434f87430985 0xeac35e40cd82de 0x34c0f781eb024e)) (q (w 0x1b4c30d8427157a 0x2034530860113ba 0x20542a288090f1a 0x64066818f0082) (w 0x33e0b78449101e 0xeac403835b022d 0x1da41bb86bd090e 0x4ec10a852b0d5e))))) (q (q (q (q (w 0x26c44ee87031462 0x63c2a2880914c2 0x6400a80cf09ce 0x10440a8449101e) (w 0x13c2066c0cd02de 0x15b443581490672 0x12340ca811b04d6 0xacc0fb835906ba)) (q (w 0x1adc300861b023a 0xb3c1df8af50e26 0x2e6c13b82730e06 0xb92067ca610cbe) (w 0x1322069c0410e86 0x15b4358886b04a6 0xd645e6835d0556 0x180430d811d019e))) (q (q (w 0xefc57a87130d6e 0x2e6c1398703059e 0x540698a610cbe 0x170c22480410032) (w 0x4e37d80cd0026 0x7cc02081bf0031 0x21da009c013019a 0x2b343f8401593c2)) (q (w 0xcb41d140198ffe 0xc2c08788928083 0x281c00e8729017e 0x3360b7880d1026) (w 0x102a067c9e10385 0x30c47283830146 0x4c1b887d081a7 0x21aa08bc74302de)))) (q (q (q (w 0x1b4c42e87f9019e 0x180432180d114c2 0x5bc44680e2819f 0x47600e81168237) (w 0x146a09dc16f0855 0x2034409818d027a 0x1adc2af816f101e 0x9320a1c1170e26)) (q (w 0x63c0a4caa7041e 0x157c067811b8236 0x3243a186010c86 0x50c08b80bf1136) (w 0x52443a415f823a 0x50c0af87fd172e 0x47405f889b0192 0x157c3a186010c86))) (q (q (w 0x83c5534143822e 0x23940a4c3830192 0x524086415f8186 0x151c1bc852a8293) (w 0xe416c8807066e 0x2e415d890f067a 0x57c01f81490162 0x203c404878d0fd2)) (q (w 0x1a442af813b101a 0x5bc4d88a3111b2 0xa1209dc1170e86 0x3320b6c05f00ea) (w 0xc0028029043e 0x1b4c321816d0276 0x1fa44078a610c02 0x157c267874302de)))))) (q (q (q (q (q (w 0x21d2014c143022e 0x190c08d40cd819e 0x32405f80cd0c02 0xa408e80bf1136) (w 0xa608b855f0e86 0x5a446883a50369 0x1b3c26385830b8a 0x28f430882a50d62)) (q (w 0x197c36986430dca 0x1c4c16482cb050e 0x283c5a38a610c02 0xb2422e40cd83e6) (w 0x18045078b470c86 0x158c01440cf83e6 0x9c43cc82a28053 0x645a3829d067e))) (q (q (w 0x6626780290e86 0x1aa08bc4030f05 0x8c17e80f7034a 0x3de00f833f022e) (w 0x27208dc23b0281 0x5c208ecbff08ee 0x84209dc22b06da 0xb6409d81250246)) (q (w 0x14da092c29d003e 0x19a08bc125022e 0x16042c188db012a 0x13cc2cc8191002e) (w 0x4f43438aa1152a 0x23ec1de81e1144a 0x1adc300864311b2 0x1d0c01487130dca)))) (q (q (q (w 0x4cc0f4898e802f 0x1fe412380170ffe 0x298438686d30abe 0x1fdc07181f304e2) (w 0x5bc3c487cf0fd2 0x1f6200bc7430026 0x1d9409f837704c2 0x7cc3e084010bde)) (q (w 0x195425189f70fc2 0x1d0c009816f0fa2 0x243c16c884680cf 0x57c0a480b10172) (w 0x7c0b7880f02da 0x180432188d90d22 0x1ab204ac0290e86 0x2a540c7805f06f6))) (q (q (w 0x289409e86871542 0x7c16c8b4704e2 0x1804321806703c2 0xfa071c0290e86) (w 0xa9402f80f501a6 0x1a1c5508a950b32 0x283c1388a25027a 0x19c0f0801f168e)) (q (w 0xa43a186010c86 0x157c033809501c6 0x51c19b40d3802e 0x2a8406783e910ae) (w 0x1804321869113c2 0xfc446c88fb097e 0x2e41a2803905b2 0x57c0a4803f0162))))) (q (q (q (q (w 0x34400a816d031e 0x1c4c04a86430dca 0x1d0c009816f0c02 0x5c2af8067003e) (w 0x1f9a00ac0d30052 0x1f443e789e10126 0xa43a1801302de 0x5e2af84cf002a)) (q (w 0x3fc38880f7125d 0x5bc08b84cb0186 0xa400f87430026 0x854171803a8073) (w 0x5bc3f4880f102a 0xb643c540678e86 0x1c0c033801f0032 0xe40148a610da6))) (q (q (w 0x157c00b8015099e 0xb64087831e8033 0x4cc00f8019068a 0x1b4c3818067141e) (w 0xe43a1802914c2 0x542af84cf002e 0x2d1c13883e102de 0x2984369870300ce)) (q (w 0x133c00b80390e86 0x313200ac0150abe 0x248c494401783a6 0x2d1c53f827100be) (w 0x562b180148033 0x7cc05c80190c01 0x75c18a83c68033 0xe628881ce8053)))) (q (q (q (w 0xae2033c015051d 0x1042049c0150026 0x740028157017e 0x1f9a04ac0930df6) (w 0x43c5f040d382c6 0xc3c0e288390566 0x372071c01507c6 0x37606185fd0092)) (q (w 0x294472807310e5 0x298c15780dd06ae 0x24c0618071002a 0x5ac09340718df6) (w 0x39c100838915f2 0x6bc3a786bd17ea 0xfa407181e113de 0x20c42628a4707d6))) (q (q (w 0x1fb44198793105a 0x24c37d824300ce 0x1c4c35b8a610cbe 0x544578071007e) (w 0x6e2038ca1d012a 0x281407c89cd031a 0x1adc5078bd707ea 0xd3410787130dca)) (q (w 0x7cc53086d308d6 0x4f4300864301a2 0x30c5a3827104da 0x124280843c812b) (w 0x2394491809507fe 0x9c453f826d00be 0x30c00a8b470c02 0x1c403381f30126)))))))) (q (q (q (q (q (q (q (w 0x10f406d81328093 0x30c0b784ed03c2 0x35c4e140958262 0x25462682b70626) (w 0x9a447280a303fe 0x29fc138805f04da 0x19c0f98b47141e 0x1c40b78a610c02)) (q (w 0x12404980c3002a 0x544e487ec8093 0x544a48070812b 0x332051ca1d00ce) (w 0x1e4c41680cf031e 0x5400987ed106e 0x1c405184e7143a 0x22411c40a380ce))) (q (q (w 0x47c05880d7021e 0x12d4512826902a6 0x270c0f080d503fe 0x5bc46c87ed08f2) (w 0xb1c5a38271002a 0x22601f8071141e 0x139c2ae80951469 0x28743f680890596)) (q (w 0x190c11d846b01a2 0x18045a38a0f0da6 0x19c0f980a314c2 0x5403880130092) (w 0x6ac25740498126 0xfdc1018a190542 0xc03d88af0972 0x1bec0b78179003a)))) (q (q (q (w 0x2260718a4680e3 0x22bc0f084cf0915 0x1c403388cd0112 0x1c637d80490126) (w 0xd8c16680db0ef9 0x540008a790ffa 0x4cc06d814c8003 0x298453c80010d3e)) (q (w 0xfdc0868271115e 0xc00280bf00f6 0x19c00a816f003a 0x1bec0498071007e) (w 0x128423784e28003 0xa740ac829306c2 0xd2c5178360807f 0x29c08e803f04be))) (q (q (w 0x78422b84cf0422 0x19a01fc8af053a 0x24c000803f0112 0x1bec0b7804900e2) (w 0x19c50e89488003 0x11e201fc0150002 0x540b787ed00b6 0xfc0338a1d0092)) (q (w 0x254067403f8002 0x20b43c987ed0026 0x2874273855d002a 0x60008067007e) (w 0x1d5a009c1730709 0x563a7871b035a 0x1d3c3a9883f0ead 0x11fc256805c807f))))) (q (q (q (q (w 0x16e08e833e8093 0xb140fc80b30e1d 0x26a033c00117ee 0x1cdc38680fb0bce) (w 0x2984369869f0612 0x88c0004071901e 0x24e10380008113 0x204ac2ed0001)) (q (w 0x68c000409b833a 0x29611980008147 0x2066c0f10001 0x3a400040cf81da) (w 0x35e15a800081a3 0x206cc0d90001 0xaf400040db81ca 0x38e160800081bb))) (q (q (w 0x2072c2c30001 0xbcc00040e7857e 0x3b6162800081d3 0x2078c2290001) (w 0x67c00040438086 0x3e6174800081ef 0x207fc22d0001 0x66c0004117844e)) (q (w 0x47e1788000823b 0x2092c95f0001 0xf6c0004127879e 0x4ee24a80008267) (w 0x209fcba30001 0x255c0004141974a 0x51e0ae80008287 0x20a4caf70001)))) (q (q (q (w 0x2db4000415987ba 0x57e1cd800082bb 0x20b1c1d10001 0x1ad4000416b874e) (w 0x5be340800082db 0x20b8c2170001 0x1c8c00041739332 0x62621a800082f3)) (q (w 0x20c5c4370001 0x12f4000418d88b2 0x6464f98000831f 0x20cac45f0001) (w 0x71c00041998982 0x67625b80008337 0x20cfc4d10001 0x135400041a389a6))) (q (q (w 0x6ae1328000834b 0x20d7c5890001 0xda400041b38bda 0x6e631f8000836b) (w 0x20dfc4e90001 0x2ebc00041c389d6 0x72e2588000838f 0x20e6ca850001)) (q (w 0x27ac00041cf94ae 0x76e33c800083a3 0x20f2cb350001 0x13ec00041e98c2a) (w 0x7c6198800083d7 0x20fbc6df0001 0x3bc00041f989fa 0x7ee489800081df)))))) (q (q (q (q (q (w 0x20ffc5570001 0x1f2c00042018602 0x7b60f680008407 0x2102c2050001) (w 0x103c000420789be 0x85e2868000842b 0x210cc2670001 0x1774000405580aa)) (q (w 0x87e2ac80008437 0x2111c56f0001 0x1bfc00042278ae6 0x8ae55a80008453) (w 0x2116c51f0001 0xfcc000422f8a1e 0x8e63dd80008467 0x211dc5190001))) (q (q (w 0x9740004243929e 0x460088000848f 0x2017c02f0001 0x12c000424b89ee) (w 0x9465fb80008097 0x202cc0590001 0x28fc00042558a06 0x97e202800084bb)) (q (w 0x207ec0fd0001 0xdc00042658a4e 0x2a60548000806f 0x2005c00b0001) (w 0x94000425784ae 0xc60188000804b 0x2133c2910001 0x8f4000407980f2)))) (q (q (q (w 0x9ae6148000847b 0x2136ca150001 0x2bac00042738636 0x1e003800084ef) (w 0x213dc41f0001 0x111c000427d8786 0x98425082808003 0xbec214426181d2)) (q (w 0x9e0dd8027081a 0x9c2e083e508e9 0x9e206842f0376 0x862140c11f000d) (w 0x16020a7c293029e 0xa1632a87e7131a 0x1f9a143c6230d39 0x34a145c7df07f2))) (q (q (w 0x28743b640d38ec6 0x1e0c14b428f86ca 0x2dec3d94291889e 0xa3410c42979066) (w 0x53c02181df05fe 0x10c03c826483bf 0x3408f818e851b 0xa9c2128058801b)) (q (w 0x1c3c29282b90642 0x95c06780310e86 0xa1202cc00b115e 0xfd449a86e504fe) (w 0x1643a1870f0e26 0x22bc12b80cf007a 0x122436d40598016 0xae42128320831f))))) (q (q (q (q (w 0x22bc01e803106c6 0x298434f814d0016 0x16602c874304ff 0x65e15c81970641) (w 0x1ec09640318062 0x1f0c0588143034a 0xf2c01883cd06da 0x133c005803d0e86)) (q (w 0xc602c80cf115e 0x9fa02cc4890965 0x72018c7430062 0x432096c031042e) (w 0x9fe00e80bf00f6 0x20ec41480590edd 0x63c3b640599086 0x291c1f1818f9056))) (q (q (w 0x236434d8059050b 0x2fc0ab8133115e 0x36406880db050e 0x1d0c005827f0192) (w 0xa9a018c031025a 0x95c132870f03c6 0x1d0c45780cf00ce 0x50c0ed80c680b3)) (q (w 0x99412e40678016 0x1dc38780a506da 0x22bc067805900ce 0x9840b740598e86) (w 0x1ec173814280cf 0x166067800b00b2 0x43402f80730029 0x1d0c01688d90d0a)))) (q (q (q (w 0x56005803d00b2 0x1a4400a80b1007d 0x1643a1802d11b2 0xa5a00ac00b007a) (w 0x8440578599092e 0x29402f80730842 0xdc16381a5021a 0x3fc0508096806f)) (q (w 0x1a1400a8037018e 0xc453088d90d3e 0x1d0c45784cf0016 0xb401f401580b2) (w 0xdc02d814c806f 0x1403d810d0162 0x236400a869f0d22 0x1d0c45784cf14c2))) (q (q (w 0x164005803d0062 0x4944fe8466802b 0x36c06880d90192 0x1cfc0708752807f) (w 0x1ce530869f01b2 0x63a01bc0b1006d 0xb406c80c900e6 0x7f41af81ca80e7)) (q (w 0x22dc2408a5b0282 0x1d0c0394077838a 0x2c01e8059002a 0x1cc02d823480e7) (w 0x2c01888af099e 0x5406d80d900b2 0x77c4758142802b 0x694133405981ee))))))) (q (q (q (q (w 0x85c02c825d00aa 0x3b4140826680b3 0x784006828d01c6 0xc400a814f03e2) (w 0xa34135810c801b 0x7f40d58219001e 0x3e53c870d04e2 0x38c0cf804300f1)) (q (w 0xbdc048800f058e 0x91c3a187151446 0x164457800b099e 0x3600680150062) (w 0x23e2007c1ab07ed 0x79c0cc807b007e 0x29e457c869b058e 0x22bc3a1829b11b2))) (q (q (w 0x34406482f70016 0x91a021c27101b6 0x3c14680430732 0x2c00680d101b6) (w 0x2e018801500b2 0x38a006c28b0fc1 0x1ca2007c2c7030a 0x564068803035a)) (q (w 0xc637180b50e9d 0x3b411982510271 0x2e37d800a8087 0x1663e88b0504b5) (w 0x203a039c3911341 0x203440987d1015a 0x96c19e821280f3 0x5141fc86f70a16)))) (q (q (q (w 0x202440a880f0412 0x3c200407b901a 0x3f41228b988123 0x5142004097826a) (w 0x1c5448c81d4814b 0x2be0978440815b 0x1e3205ac05f0159 0xa2063c11908e6)) (q (w 0x197c28288a50cfe 0xa60f988d7112a 0x3861c980a308e1 0x38407181c90ab5) (w 0x3de44580cd0146 0x3fe14981550431 0x4fc2aa839508e1 0x38a08cc23d0136))) (w 0x222c06680e10be6 0x26c13b40cd8146 0x137 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,986406527303868554),(3,9334876754598251790471),(5,46),(6,76170960747876111647948842),(7,10335264811),(8,117661637206151),(9,76472896883739457244946546),(10,827013467078185193477627183118),(11,8523220001059232030767),(12,100615179477039),(13,4243210559096877670478),(14,136354878382214),(15,136903090692231),(17,14161666199),(18,105562915332160),(19,623996741834741925980799418482),(20,571963057718994479494145105934),(21,69520835506133846121111594),(22,69521278336098901424791577),(23,16980295873),(24,9298086840439994327095),(25,8486470663288825004182),(27,846820508149536206934841909335),(28,9187519004480523280431),(29,111228259602857261540048943),(30,14362787926),(31,12766128768946921168983),(32,1139547610627662037),(33,9334872249898978459763),(35,9187537010630480781426),(36,569518614656015118688978886703),(37,118209782005824),(38,986406528108871734),(39,2883663),(40,14228750536),(42,136901480046743),(43,8597223189171867369610),(44,93698835389561030740164646),(45,76473745587107379572523122),(46,8080637785666051260531),(48,579418808837617502599097942063),(49,103916131229862),(51,139102919442589),(53,7822351843439678726283),(55,911224825362293052977612972049),(56,1053947875585663082),(57,7140032171786466048879597231398951),(59,42041886226493397270034954943953002561),(60,7261716727097430374910370771370031),(61,32704556093828235482006698954060852692935825022998),(63,623992510040907897224212086940),(64,7600707155339020124207),(65,311),(68,12148170899),(70,6973639411135840378894),(71,23623344157),(72,693587880941314086),(73,12148170866),(74,16980091061),(75,1139539361538678831),(77,139103992914074),(78,1139547609688113266),(81,15771984011),(82,463901001410535466),(84,118207835955314),(85,139103053766856),(86,26391433527310),(87,59489890163013391590610494728813535254),(89,950359589014364275),(90,78618302996522),(98,8043748803868984664179),(99,166039141081123),(101,824243403734728790),(102,1139539913038979187),(103,1794203),(104,1269899),(105,1135026966690709558),(106,927842139089559599),(107,12685041819),(108,1286299),(109,1269907),(110,12617924778),(111,9335174027361318961352),(113,12617859226),(114,103366039781530),(115,12617924762),(116,16980091037),(117,100949254013981303954333769),(118,11946770586),(119,1053962723153567791),(120,12282388594),(121,70730241089747271422132338),(122,70730646931578211273465906),(123,1135036313411608691),(124,16980123837),(125,23623073809),(126,9335106449724656681007),(127,136904701305001),(132,136903762043084),(133,9335174026261874442440),(139,12282388627),(140,5132066194895872347253293532110963),(141,61147023404444538569972634036977664034),(142,11611234443),(143,16980091053),(144,94018043199622),(145,98416089710726),(146,10402971738),(147,1058446528081911922),(148,92918531571846),(149,139103053611165),(153,100616455241842),(155,12987642854854053462032),(157,128657021624367),(159,139103993299117),(161,14698070158),(163,1139547610090496114),(164,120410617757835),(165,76170370343984863940034607),(168,138553096110160),(172,869288196906827891),(174,139101174317210),(175,9335106441476708581423),(176,1035920284480225327),(177,14698381482),(178,1035927981061619759),(179,79169199734831),(180,1657384043480096815),(181,105563519238208),(182,139104932954293),(184,100617327837352),(185,129207314825355),(186,139104932954226),(188,118209782071430),(189,11142698190817015939086),(191,12987489712676319395894),(192,15637487750),(195,9298212975323011579918),(196,134155586691186),(197,101167352037490),(198,136903292002418),(200,139101174382762),(201,199018853261347),(202,1099006961804787759),(203,136353267843254),(205,1035946124077326383),(206,1035928529676689455),(208,940910600817528784348730998849),(209,76473191860486407596326959),(211,70730241085224981237751855),(212,1053936882281431087),(215,9334876746350840594566),(216,1139514067938369561),(217,10402971676),(218,1139547061543059649),(220,9298023803246062305434),(221,120410953375858),(223,1053940179675463727),(225,8633769856713981050927),(226,13825605713),(227,118209782268051),(229,846776797584769139),(230,15772041355),(231,139104597278913),(232,14765744338),(233,12415672367),(238,121510599155912),(242,14765744330),(244,968375087236604039),(245,9335106444225487724591),(246,14698561738),(248,139100503212171),(251,16979935389),(252,1053945678844493871),(253,12617703571),(255,1058445978326098035),(256,15772123275),(257,120960977658003),(258,12281856078),(259,139103456174248),(261,864788446778294319),(262,15906685155),(266,136352395313325),(268,136901547188390),(269,103364428980366),(270,66194370739048437453832234),(271,100615649935474),(272,134155586912370),(273,846777345394131058),(274,115461137539186),(275,819748601005752435),(276,16980000925),(277,14698381490),(278,1139516820677820584),(279,9335106464018643181615),(280,819754100241612915),(282,16913219740),(283,1441187618577834009),(284,1139544861378838696),(285,8486331036853211119663),(286,136901479989383),(288,8486150822492593578023),(289,139101174382746),(291,1017933376915955826),(293,118209782046834),(294,91280651690958681792700458),(295,15705333875),(298,1139539910623338610),(302,14698299562),(303,986391684769210502),(307,100617327558790),(310,120410953302163),(311,1139547610694738034),(313,120410952835207),(314,986406526230118514),(317,103366442541170),(318,12617670770),(321,409870998746382351),(322,8043708243430228025370),(324,8389255197),(327,14631420060),(328,5132066193384715117788596664451187),(330,846816880412436791415219347481),(334,139104933027954),(335,139104664330354),(337,76473745551075277307125807),(342,1445775887244648470),(360,986405978353385494),(362,138553096405056),(364,14698537099),(366,1139547610627408053),(373,121510397894811),(375,7505070978810781986962331767668786),(378,1139531664957284466),(379,1581239),(386,136351656189999),(389,84672462856327),(392,579421832443650278667359617050),(395,120410819158130),(396,118207835938951),(398,1135025313731919996),(399,16913219728),(400,13825998912),(401,138550679355421),(402,9187519000632232583282),(405,119858981683229),(407,1139531115939823763),(409,116562259992721),(415,1139547610090717298),(416,626472923997157606601636020339),(417,2398346971951317467174),(419,1035907085977919535),(421,76473745623133975555154034),(422,118209782366265),(423,75264155635162102235725938),(425,963886882650996851),(426,9335173996571838972018),(432,76473745587108476802629746),(435,1049459124130234482),(441,105562780344367),(446,15436218470),(447,9335174026812032729202),(451,1017933926738837618),(454,134704335839346),(459,100615448510550),(462,1116993322700849286),(463,136905641074802),(464,986406529451376754),(468,297137347494716228791800496162),(474,1035883993750773815),(475,539799891323669417044549828634),(484,9298280537014675341427),(490,1139547610761887858),(495,1139534964968824946),(509,1121520566459342962),(510,12415672380),(512,26391433527334),(515,130305953980587),(521,120411020517523),(522,1585367134056972342),(524,4612167953620597743663),(525,990912328974418034),(526,76171514150199426809127027),(528,1139547610090455154),(529,981890282352779328),(534,1396198901304148006),(535,1099002568590942322),(536,12415672368),(537,1360178899908419598),(542,8043748798918967836787),(554,1139547610493157490),(557,15705055338),(560,8121016376),(561,1687745),(571,995415378779332754),(574,1139547609687883890),(577,1139547609419415666),(583,767592339989897076615930044438),(585,255041945181199821217651351566),(590,8338910223695174844530),(591,9335174026812368273522),(594,139104060383445),(605,2883676),(607,2883664),(614,1053936882281472047),(615,15705358563),(619,1135026966690791488),(622,539799889810977861153013219392),(624,981902925864427635),(626,8043748803866770071667),(634,8486470661088258187311),(636,8486430116044812189743),(644,105565264420911),(650,79169199767599),(656,1044962120431878259),(658,579422134970316159343226077299),(671,138553096110173),(706,1139547609687761010),(711,1139547609419292786),(747,28790456399),(768,432),(794,968374534997622918),(797,968374534997680271),(801,3547439),(803,806229005225246854),(807,3547447),(820,3547457),(826,8486466157489234174016),(831,3383631),(834,3514703),(840,3514711),(845,3514715),(859,3449191),(862,92),(864,3383659),(867,8634112159971199967296),(877,517964540790104090),(881,9298086840439994327101),(882,3449203),(892,1040449725516800150),(898,68727262240860),(901,9298212975317508284491),(903,8634062630277010899082),(904,113809789468811),(905,420),(931,136352328237113),(956,120960977576075),(963,819735405792378934),(971,12684107823),(973,981864992377716826),(985,23623073871),(993,120406858719254),(1059,103371201321342812893478934),(1075,963870386151342219),(1092,138552290803856),(1101,113809789468807),(1103,9335151499467107565724),(1105,118211392782471),(1106,3383599),(1110,193522435842065),(1112,100954604024655382099607599),(1115,753744),(1126,221),(1131,175926222979119),(1132,428),(1133,2883601),(1136,8486322008206566809616),(1138,118209782169742),(1141,100616790794378),(1143,139104596893867),(1148,963850593868234838),(1149,3514721),(1150,414374600789917743),(1153,3449143),(1157,183623744012302),(1159,864771402066083904),(1169,101167351947411),(1176,968391031765778567),(1178,3449175),(1179,3394556729670939041817),(1183,3416445),(1197,864771402401169472),(1198,824241204979908742),(1204,2398346971951317434382),(1208,927841584031473712),(1212,7261850416460390495037289012781098),(1214,9298212941231439749181),(1218,1035883995227152407),(1220,3481969),(1221,113262583226432),(1232,8486484158686758821927),(1258,1121521114201645228),(1261,9298145413631751454874),(1265,118207634554904),(1266,6107562013),(1272,8486430115490425069607),(1277,13208332681418425950255),(1278,8043483057952845250653),(1280,175926223011887),(1287,4362567727),(1294,79),(1303,1121530462466654392),(1324,1711436585058926652),(1326,7600923328665922953231),(1328,413),(1330,1711436585663029340),(1332,1657393389530382384),(1339,120410617782426),(1343,130872972157190267312922638),(1349,9039899997201130422428),(1355,1139539913039519898),(1360,1360122824748253222),(1364,1441220604597755933),(1369,486432744583692336),(1372,47834125090838),(1385,8154397743114857177230),(1410,864791189852258327),(1414,1139544861848600780),(1417,124806851911818),(1424,963884131925835915),(1436,1657393389530579024),(1443,4362534959),(1446,8634098644228005576842),(1456,1117010919316668566),(1459,108203104088588605979025455),(1469,1135035763588415581),(1478,1139544861915447469),(1482,1040450275608289415),(1491,927820693310414895),(1496,9335174031759029797048),(1498,9335174015264610517173),(1501,14564376781),(1502,1121530463204868153),(1520,1135020366264770638),(1524,1135035762783133774),(1538,120411087610010),(1544,138550679658550),(1559,98416425255046),(1571,128658297176111),(1574,1040432681274458250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2f409d86f9038d 0x283c369811a817b 0x1482070ca61168e 0x20ca096c15b06a2) (w 0x10cc10c40e181c2 0xa435582710c86 0xb72014c1f3009e 0x14c0764095812a)) (q (w 0x5a2097c70f08fe 0x107209cc4d909b6 0x9c410c81610262 0x6fa0a0c00b168e) (w 0x53600582d904ce 0x61409081fb0499 0x2c50782c701ba 0x4740d340dd84ce))) (q (q (w 0x55e0908226829f 0xf413981090826 0x14c0f24109819e 0x9cc05582270346) (w 0x56e00580cf01de 0x58640184230f65 0x93c01c815b051d 0x56e01e855d0016)) (q (w 0x8bc29282730345 0x10f20b4c00b019e 0x5be05e863506a2 0x9c406589231899) (w 0x122401488fd00be 0x201441d876f07c6 0xe5c0b4816f1052 0x157400580ff03e2)))) (q (q (q (w 0x33408440cb82b6 0xc82084c0cf152e 0x29c07382c7141e 0xa3a053c0bb0066) (w 0x32c0058c470212 0x47c5c64109821e 0x7a4148823d0ba6 0x18ec47281790286)) (q (w 0x20a208fc19b0186 0x311c08f815b943a 0x2c08780cb0212 0x68c3bc80508197) (w 0x2c07780410156 0x2c1278039051e 0x57a020c03d0aba 0x2ae00180050462))) (q (q (w 0x157404a800b0082 0x4944f281b28083 0xd44060843c8213 0x42606780db0212) (w 0x40c08583b90bf5 0x3a409582310132 0xe408480410452 0x32c0e2800b007a)) (q (w 0xe62ae8095049e 0x201439780650051 0x2e52014c1c51052 0x2f431a812d00ae) (w 0xe407f81f10052 0xa6065800b0aba 0xa3a01cc0a7044d 0x7dc01c8041819e))))) (q (q (q (q (w 0xdcc01e802b030a 0x28c27081208073 0x239408a81f700ce 0x15e0058c4709f2) (w 0x56c02b80d90229 0x2c06580290072 0xe603488668053 0x72a02bc00b0346)) (q (w 0x283c05682c7030a 0x43402f816103e6 0x24077815f185e 0x236447d800b00ae) (w 0x10400580ab021e 0x2972020c439021e 0x61416380ad0a2a 0xdcc118822701ce))) (q (q (w 0x2c040864680cb 0x240af800500cf 0xa12032c00b00ca 0x19406480cf01b2) (w 0x15418540818082 0x2c0f5815f0346 0x313413888d68133 0x26406480db0622)) (q (w 0x7c42ae800b02d2 0x2d4086409981fe 0x57c0fb8055030a 0x7c42ae800b022a) (w 0x10c462640a381fe 0x32406780db0622 0x7c404c83730146 0x1804334808101fe)))) (q (q (q (w 0xa4005855d012a 0x2c144c58ab88103 0x27c204cc4390cea 0x1204051c6670bae) (w 0x7440c2830d0686 0x7ec050825d058e 0x28600581f3185e 0x2ae12e808d01cd)) (q (w 0x25a413888fd13e1 0x10c16385170306 0x120429e81f30396 0x2ac05981d103da) (w 0x21c055808903e6 0x284086805f010a 0x55c197809903e6 0x204014800b02ca))) (q (q (w 0xd0a021ca9703fe 0x12040f98a010146 0x39c1a982c703a2 0x5b406f82310652) (w 0x17404c8185080e 0x2a5c0218005044e 0x20401484390016 0x55c01b830a8087)) (q (w 0x2d201bc8d90d22 0x216071821b030a 0x7cc5008087858e 0x23ec334803702c2) (w 0x7fc02188d90c02 0x43c04080290016 0xa404a8040806f 0xb4141873e8083)))))) (q (q (q (q (q (w 0x2a8405689f11342 0xb60f986010c86 0xb40c28bb50395 0x28045a382c704e2) (w 0x33c30086690132 0x43c02080370192 0x20401484390016 0x19c1148114805b)) (q (w 0x89c0c2802a806f 0x7fc01b80050083 0x25403240378016 0xb41b98081006e) (w 0x1dc21140378016 0x36401588b7030a 0xdcc0e28037019e 0xb6040800b005a))) (q (q (w 0x124133853d01d9 0x43201bc00b019a 0x10e0e6806900aa 0x23ec32180dd02c1) (w 0x311c01b88d90c02 0x2fc18540498016 0xa421c80430092 0x2c040802d188e)) (q (w 0x46401f4043821e 0x34406788d90d36 0x1260d78048807f 0xb1c074851502c1) (w 0x236447d80490402 0xde0058c47006e 0x10c01b809b0479 0x2040168c47007e)))) (q (q (q (w 0xa600580290872 0x17c37183351215 0x4340b08a0108a6 0x55c05d80ef0276) (w 0x236447d86850016 0x22a016c6010cd2 0xf2428981810416 0x276c2228409075e)) (q (w 0xc201bc14908f6 0x14fc06988b707c6 0x474022803709ae 0x434004822700a6) (w 0xa4005802d00d2 0xf42ae8319021e 0x200c1448814805b 0x61c08d897c8063))) (q (q (w 0x17c0f98a01168e 0x3bc087810d09ae 0x19a40df8157013e 0x190c0638a610da6) (w 0xa42e1800b0c02 0x10e401c855d09ce 0x4d40d44037805a 0x140df82270462)) (q (w 0x157401c8037007f 0xb6005802d0872 0x1b4c2bb8a1d17d1 0xa40e2837314c2) (w 0xb62ae802d0016 0xde0f98087141d 0xe6053803d0132 0x2645078a1d0dc5))))) (q (q (q (q (w 0x55c18c803d021e 0xa400581ff0072 0x311c0054039805a 0x19a01cc02d0072) (w 0x61411380ed0012 0xe41b9802d0056 0xdcc020402b8016 0xb401c802b000a)) (q (w 0x1ecc371402b8016 0x135c46c88fb141e 0x33c016c0d90a7e 0xa4005802b0073) (w 0x30c0f98a7e8057 0x1804472832100be 0x2c00b890e8083 0x4f455084d6802f))) (q (q (w 0x614029806300ba 0x15407680e70372 0x10e0878069021a 0x205401d80f700e1) (w 0xee53086d309ae 0x38c073811d02e1 0xdcc01d830d058e 0x180432186690086)) (q (w 0xa407f80170082 0x1da200bc00b0056 0x9a413888d70062 0xc608b80b901aa) (w 0xdcc02f8a7f0049 0x5c05f830b021a 0x2c30086690062 0x243a00bc02b0052)))) (q (q (q (w 0x50401d404981ba 0x190c02080490086 0x5c30086690062 0xc600580290056) (w 0xdcc53f80151009 0x2fc086830b00be 0x180402086850062 0xac005801711b2)) (q (w 0x5600580290072 0x1b1c4fd40178ac6 0x283c19a880d0fa2 0xd04196811500d6) (w 0x1adc00a82d90016 0x3ea014c0170e26 0x15c28a87290846 0x8a407382c70052))) (q (q (w 0x14c46c823111f6 0x68c113809505b2 0xa600a800b0abe 0xae48782d905a9) (w 0x9e43af8aa90e7d 0x1cc200403191ae 0x34018810f06e6 0x89c0ff82d9030a)) (q (w 0x236447d800b02ae 0x39201cc6010cd2 0xaa01dc1210246 0xa400b80150072) (w 0x5ec46d88e08053 0x236430088fb0c86 0x2ec086805f00ea 0x2143cb82ee8057))))))) (q (q (q (q (q (q (w 0x1d41e9837308fe 0x30bc389810d0dca 0x157c0af813b041e 0x1ea004c0090016) (w 0x193c3e8855f160a 0xdc38986b70c02 0x2c015803d0012 0x260148017002a)) (q (w 0x1d2c12c87c30529 0x193c46c8691160a 0x1f440a287d10c02 0x2541184029901a) (w 0x32015c55f037e 0x2941da400d8abe 0xc4087837302ce 0x89c0c28029001a))) (q (q (w 0xf401586010cd2 0x2400180051146 0x2600a800b002e 0x36406889fd0d79) (w 0x1392006c0cf01b6 0xedc40340178182 0x1840108ad28053 0x16dc0e083330bf6)) (q (w 0x9c45d881f90396 0x2c5078b47058e 0x33c00b807d01a2 0x36c2af80950462) (w 0x3d412984148043 0x17ec2cc84010902 0x72c0e088ef030a 0x14540b382c703f2)))) (q (q (q (w 0x23ec014802106e6 0x2542b1823111b2 0x36c06c80c90abe 0x2c0068017007a) (w 0x8600a8009019e 0x283c42b82e10ee1 0x8429f80290db6 0x32400a8017007a)) (q (w 0x2400680cf01b2 0x158c0cd40098016 0x2c06187110c6a 0x283c4234021803e) (w 0x2c402a80e7058e 0x68c46c87110d22 0x2c2af81eb029a 0x540048021003e))) (q (q (w 0xa62af814c8043 0x98c550818501c9 0xec10c8711027a 0x2d1c00c82c704e2) (w 0x190c00f800b141e 0x7c01482d50c02 0x6600480150042 0x27f431a86db11f1)) (q (w 0x33c06c80db024a 0x7c00c80c901a2 0xc82004c0150012 0x560058009060a) (w 0x1adc2af856300f1 0x54004800b0e26 0x24182800a802b 0xa426e4015802a))))) (q (q (q (q (w 0x20142738321143a 0x240258809003a 0x97c06e4019802a 0x18045078643058e) (w 0x7e00a80190016 0x2874415801b1051 0x1b4c09c801d09ce 0x24005804114c2)) (q (w 0x6600f8019002a 0x6400485630039 0x6140b14019802a 0x190c50081d5058e) (w 0x3c056401b8cd2 0xc2c1b9805f0a2a 0x1405f810d004a 0x1600a800b0032))) (q (q (w 0x1406780d9051d 0x3c0628010801f 0x34406780db073a 0x160048015000a) (w 0x2c16c8c2f037d 0x3e19d80ae8013 0xbc08881131111 0x25c11882428023)) (q (w 0x7140a8401585ee 0x5640a781568033 0x1200fc2f70016 0x962af802188c6) (w 0x87404284c5068d 0x61400582d90242 0x44c121820f02ba 0x9040bf402981f2)))) (q (q (q (w 0x86c042805f03b2 0x6140898029002a 0x8408880f902ba 0x180432188d911f6) (w 0x1417b800b08b6 0xf44602844c802b 0x80c1368a770952 0x6fc091810d0276)) (q (w 0x2c16c80090222 0x25e41a340299146 0x6140398401116e 0x89c29f817f00a6) (w 0x236447d811102ae 0x1c4c35b86010c86 0x8408982f70016 0x158c00a8029000a))) (q (q (w 0x1401088a3004a 0x22dc2b88b668057 0x5fc03981d7068e 0x180432188d911f6) (w 0x17c29f87130d6e 0xac08880bb021a 0x158c00a80290226 0x2c451802508b6)) (q (w 0x56010800505ee 0x5406780170019 0xbdc590400d8042 0x5e0888234802b) (w 0x34012802f003e 0xf4c0f6401f800a 0x2c004813b021a 0x2600f8021004a)))))) (q (q (q (q (q (w 0x34089802f063d 0x5401f8009000a 0x1417b800b004a 0x1dc2004c00d0042) (w 0x1b6c34f8857011e 0x33c06c853f14c2 0xbc01e80090192 0x1600282f7001a)) (q (w 0x63429a82eb01c9 0x81c14c85f70126 0xa74241858f013a 0x3c3ab400986fe) (w 0x24d4481800b04f2 0x8e41b0400d8d6e 0x3e14e834b145e 0x9d400fc20f0859))) (q (q (w 0x8ea010c0cf070e 0x51c2ae89d51626 0x3c40e6800b04aa 0x23ac10f4025800a) (w 0x1407880cf04ba 0x30409080008057 0x6ec054827502e6 0x121c49b4001819e)) (q (w 0x1e6c4f1831d0f0e 0x80201bc0bb0182 0x23201bc0370f2e 0x43407380ed00be) (w 0x7cc01980470016 0x142ae800b0642 0xc840058037005a 0x25c4002800104de)))) (q (q (q (w 0xce005832103e6 0x33c23f804704b9 0x12941ea81f7094e 0x14e4106853b1776) (w 0x2624f837f0012 0xde05880cf05a1 0x7cc00d86ab009d 0xdc0a1805f0016)) (q (w 0xab411b401b8642 0x6c3a787d5016e 0xf4190800b019e 0x3446b401b8066) (w 0x12fc30086a30cd2 0xc841f1800b01a6 0x34c2498984801b 0x2c4086805f07c6))) (q (q (w 0xc8400581f3001a 0x6c2ae814b005a 0x14019803d0012 0x70a004c1970016) (w 0x22c083806900da 0x71422a817d02ee 0xee41d88ab30a26 0x161458682c706aa)) (q (w 0x5d446685430bf2 0x140f9829d012a 0x2ef447e400d8016 0x14424081dd073e) (w 0xc9420d836714ee 0x2c06781bb0742 0x1bc09b401b800a 0x19fc4c488fb021e))))) (q (q (q (q (w 0x199c5bd853f114a 0x235c47e865f0cca 0x9e4069402d87c6 0x1d6420c87528067) (w 0x6c01680330ebe 0xc84004800d0016 0x43c5f081a08037 0x24fc4c48a69038a)) (q (w 0x20cc11b86610cca 0x6c3a787d51072 0xc840f98009001a 0x4040b1400d8016) (w 0x3cc53b805300fe 0x33c0dd83a10836 0x2c0068c468037 0x74c007400d8012))) (q (q (w 0x14190800b012a 0x20e2006c009001a 0x7cc50e879301c2 0x3c2738c46801f) (w 0x2c19085c3001a 0x2d1c00540098012 0x260048196801b 0x554007c3fd0315)) (q (w 0x22a016c00503e2 0xebc0988509006a 0xb42548303064e 0x4545458189099e) (w 0x4bc0f283170202 0x14c2668045058e 0x8ac0018127037a 0x2c067802b04ba)))) (q (q (q (w 0x1400480f10642 0x22940c28aa08007 0x4f40a9865f000e 0x13d44ae813311ae) (w 0x73400580c3069a 0x1574002825501e2 0x14d423b85fe8057 0x1c1038249044a)) (q (w 0x9a40ce81530542 0x91c589801d0266 0x954012855d0056 0x3c4190800b039a) (w 0x1e00180050012 0x9a406d8b4d0025 0x92c06181bf0266 0x1400480f10016))) (q (q (w 0x9ec0aa82068027 0x133c5a382710316 0x2c0038013048e 0xc00280090642) (w 0x9c429f88fc800f 0x4e10f826901b2 0x814078800b0186 0x4c005401d800a)) (q (w 0x1c002820501e2 0x4e19080090006 0x73426784ff001d 0x2fc1118b13058e) (w 0x1c00e82470026 0x1400480f10642 0x1e2af80038006 0x227a004c5630005)))))))) (q (q (q (q (q (w 0x5ac06b805b1262 0x256c086814301b2 0x108419f81950046 0x141de800b053a) (w 0x83c02c400f899e 0xb6401081bf007a 0x8143e8800b019e 0x4e0028003077a)) (q (w 0x4a007c00f05a9 0x203400781450106 0x2c1de82050fa2 0xc0048007099e) (w 0x226c0d1400f800a 0x4e00580cf05b2 0x4c02d83fb0545 0xa7419f81950046))) (q (q (w 0x4e00284cf0016 0x123c3f387050fc1 0x12043008b470c9e 0x8c11081d10b32) (w 0x6fc44d820f0162 0x81406782d90386 0x14267800b077a 0x24003800f0026)) (q (w 0x24428a401d8006 0x364087807306e6 0x141de82050062 0x74530869f0cbe) (w 0x1c001800f0026 0x1f62010c0090016 0xef410280211822 0x3c009801d000a)))) (q (q (q (w 0x1e00380030012 0xef4102874708c1 0x1c40980050006 0x32004c009101a) (w 0xef410280070e8e 0xe00480050006 0x1e00288cd08f9 0x263ab81b110dd)) (q (w 0xc005821501f9 0x6ec53b834e801b 0x114a007c005064a 0x4a41a48105071a) (w 0x8b4028815d0322 0x4fc2a98533053e 0x17ec10081cf05ea 0xc07c88cd04fa))) (q (q (w 0x44c00c4013800a 0x44400080130abe 0xa000c003000a 0x42af80138022) (w 0x1e07c80068003 0x22c2007c0cf001d 0x1cc200cc8390e16 0x2e9c0fa83a901d6)) (q (w 0x64c11f81b703de 0x29645328a691672 0x44c0e280190a8a 0x19fc3608989127e) (w 0x12ec34f86a50d42 0x139c2e1800b08b6 0x444007853f0ac6 0x158c0084007800e))))) (q (q (q (q (w 0x1e0018001000e 0x3e414e842f113d 0xa400d400f87f6 0x311a008c005019e) (w 0x66000800b000e 0xfec0078011002d 0x133c00180050222 0xdf2007c001000e)) (q (w 0x83c058825b028a 0x44c0e181bf1136 0x1c4c48180cf05b2 0x640058001000e) (w 0x226a008c0050006 0x70c0df8073003e 0x1400580150226 0x1c6a00ac2f7005e))) (q (q (w 0x2dc3af8753115a 0x83c089807304b6 0x4400a80db093a 0x1c4c34f89030032) (w 0x3c017803d14c2 0xbdc0028007099e 0x1e00580030002 0x3e2b184630005)) (q (w 0xe345b081450859 0x6d41ef8009041e 0x1c4c48180f9001a 0x1c00784cf0016) (w 0x2600280030002 0x133c0048027002d 0x1c17b8005001e 0x70a003c0030002)))) (q (q (w 0x4c011838f1136 0x14fc0e881e5019e 0x1c01786bd0902 0x14088800b0002) (w 0x13419540018006 0xbdc00281110eca 0xc8a002c0010006 0x43b28005005e)) (w 0x182f70222 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h44 h48 h55 h56 h59 h61 h76 h79 h80 h95 h97 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2545692 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4065,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1211,Z2080,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z349,Z1406,Z2329,Z3683⟩,⟨(R u80 Z713 80),Z1551,(R u119 Z2639 119),Z3868⟩,⟨(R u82 Z1012 82),Z1877,(R (R Z2933 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4093,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1265,(R Z2116 u97 97),Z3384⟩,⟨(R u65 Z447 65),(R Z1446 u76 76),Z2365,Z3759⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1719 34),Z2707,Z3899⟩,⟨Z1064,(R u34 Z1911 34),Z2971,Z4006⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3542⟩,⟨(R u79 Z556 79),(R (R Z1497 u95 95) u125 125),(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3801⟩,⟨Z926,Z1769,(R Z2751 u125 125),(R Z3920 u76 76)⟩,⟨(R u82 Z1109 82),Z1971,Z3017,Z4026⟩⟩,⟨⟨⟨Z303,Z4147,Z303,Z303⟩,Z1375,Z2285,Z3615⟩,⟨Z653,Z1516,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨Z966,(R u34 Z1811 34),(R u127 (R u119 Z2847 119) 127),Z3942⟩,⟨(R u119 Z1168 119),(R u56 Z2017 56),(R Z3123 u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1225,Z2091,Z3321⟩,⟨(R u80 Z397 80),Z1413,(R u48 Z2333 48),Z3706⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z1628 u31 31) u64 64),(R u56 Z2653 56),Z3878⟩,⟨Z1027,Z1887,Z2947,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4103,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1274,(R u98 Z2145 98),Z3488⟩,⟨Z455,Z1464,(R Z2381 u112 112),Z3763⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3903⟩,⟨Z1072,(R u34 Z1922 34),Z2990,Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1329 82),Z2211,Z3575⟩,⟨Z618,Z1501,Z2512,Z3808⟩,⟨Z937,Z1781,(R u56 Z2757 56),(R Z3924 u76 76)⟩,⟨(R u82 Z1120 82),(R Z1984 u55 55),(R (R Z3093 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4152,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3619⟩,⟨(R u79 Z658 79),Z1530,Z2598,Z3840⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),(R (R u119 Z2855 119) u120 120),Z3946⟩,⟨Z1184,(R u56 (R u48 Z2025 48) 56),(R (R Z3198 u61 61) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨Z88,Z4076,Z88,Z88⟩,Z1236,Z2102,Z3328⟩,⟨(R u1 Z423 1),Z1427,(R u48 Z2343 48),Z3722⟩,⟨(R u80 (R u79 Z806 79) 80),(R u80 Z1644 80),Z2681,Z3882⟩,⟨Z1039,Z1894,(R (R Z2960 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨Z173,Z4108,Z173,Z173⟩,Z1285,(R u98 Z2157 98),Z3496⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3774⟩,⟨(R u82 Z907 82),(R u98 Z1742 98),(R u119 Z2729 119),Z3908⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),Z2995,Z4016⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3589⟩,⟨Z638,Z1506,(R Z2538 u97 97),Z3823⟩,⟨Z949,Z1792,Z2778,(R Z3929 u76 76)⟩,⟨Z1141,Z1997,Z3112,Z4035⟩⟩,⟨⟨⟨Z333,Z4157,Z333,Z333⟩,Z1394,Z2311,Z3639⟩,⟨Z664,Z1535,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),(R u56 Z2878 56),Z3951⟩,⟨Z1190,Z2044,Z3222,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1248,(R Z2111 u97 97),Z3337⟩,⟨(R u65 Z440 65),(R Z1441 u76 76),Z2361,Z3738⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),(R Z2694 u120 120),Z3886⟩,⟨Z1051,(R Z1903 u97 97),Z2965,Z3996⟩⟩,⟨⟨⟨Z194,Z4113,Z194,Z194⟩,(R u18 Z1297 18),Z2170,Z3536⟩,⟨(R u79 Z550 79),Z1490,(R u48 (R (R Z2457 u16 16) u44 44) 48),Z3789⟩,⟨(R u82 Z914 82),Z1756,(R u119 Z2738 119),Z3915⟩,⟨(R u18 Z1094 18),(R u98 Z1950 98),Z3004,Z4020⟩⟩,⟨⟨⟨Z275,Z4141,Z275,Z275⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2271 u76 76) u112 112),Z3595⟩,⟨(R u79 Z647 79),Z1510,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z961,(R Z1796 u97 97),(R Z2802 u120 120),(R Z3935 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2011,(R (R Z3119 u123 123) u128 128),Z4040⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4165,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1400,(R (R Z2325 u111 111) u125 125),Z3661⟩,⟨(R Z695 u16 16),Z1542,(R u119 Z2626 119),Z3860⟩,⟨(R u82 Z1008 82),Z1860,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3956⟩,⟨(R u56 Z1198 56),Z2067,(R (R Z3226 u125 125) u128 128),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4067,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1213,Z2083,Z3317⟩,⟨Z353,Z1407,(R u48 Z2330 48),Z3684⟩,⟨Z722,Z1552,(R Z2644 u123 123),Z3873⟩,⟨Z1021,Z1880,(R (R Z2934 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1267,(R u34 Z2122 34),Z3385⟩,⟨(R u65 Z449 65),Z1447,Z2374,Z3760⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1723 34),Z2710,Z3900⟩,⟨Z1069,(R u34 Z1916 34),Z2972,Z4007⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4119,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1319 82),Z2198,Z3543⟩,⟨(R u79 Z557 79),(R Z1498 u125 125),Z2488,Z3803⟩,⟨Z934,Z1777,Z2753,(R Z3921 u76 76)⟩,⟨(R u82 Z1113 82),(R Z1979 u55 55),Z3071,Z4027⟩⟩,⟨⟨⟨Z306,Z4148,Z306,Z306⟩,Z1381,Z2294,Z3616⟩,⟨Z654,Z1527,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨Z967,(R u98 Z1826 98),(R u127 (R u119 Z2849 119) 127),Z3943⟩,⟨(R u119 Z1171 119),(R u56 (R u48 Z2019 48) 56),Z3177,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1230 u120 120),Z2093,Z3323⟩,⟨Z402,Z1421,Z2339,Z3716⟩,⟨(R u79 Z761 79),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u56 Z2654 56),Z3879⟩,⟨Z1032,Z1888,Z2948,Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4104,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1277,(R u98 Z2148 98),Z3491⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1469 u31 31) u61 61),(R u63 (R u48 Z2385 48) 63),Z3764⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨Z1074,(R u98 Z1936 98),Z2991,Z4013⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨Z624,Z1502,Z2513,Z3809⟩,⟨Z940,Z1789,Z2762,(R Z3925 u76 76)⟩,⟨(R u82 Z1121 82),(R u119 Z1987 119),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨Z330,Z4153,Z330,Z330⟩,(R Z1391 u123 123),(R Z2302 u61 61),Z3620⟩,⟨(R u79 Z659 79),Z1532,Z2604,Z3841⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R u56 Z2871 56),Z3947⟩,⟨(R u56 Z1186 56),(R u56 (R u48 Z2028 48) 56),(R (R Z3199 u61 61) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1239,Z2103,Z3331⟩,⟨(R u1 Z424 1),Z1429,(R u48 Z2344 48),Z3724⟩,⟨(R u80 (R u79 Z811 79) 80),(R u80 Z1646 80),Z2682,Z3883⟩,⟨Z1043,Z1898,(R (R Z2961 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4109,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1286,(R u98 Z2158 98),Z3498⟩,⟨Z515,Z1478,(R u63 Z2396 63),Z3784⟩,⟨(R u82 Z909 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2730 119),Z3910⟩,⟨(R u18 Z1081 18),(R u98 Z1944 98),Z2997,Z4017⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1343,(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨(R Z640 u15 15),Z1507,(R Z2539 u97 97),Z3826⟩,⟨Z951,(R Z1793 u97 97),Z2787,(R Z3930 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u119 Z2000 119),Z3113,Z4036⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4159,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1395,Z2320,Z3641⟩,⟨Z669,Z1536,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3953⟩,⟨(R u56 Z1191 56),(R (R Z2063 u112 112) u120 120),Z3223,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1251,(R Z2112 u97 97),Z3339⟩,⟨(R u65 Z441 65),(R Z1443 u76 76),Z2362,Z3739⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),(R Z2696 u120 120),(R Z3895 u76 76)⟩,⟨Z1057,Z1905,Z2966,Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1299 18),(R (R Z2191 u44 44) u59 59),Z3538⟩,⟨(R u79 Z551 79),(R Z1494 u95 95),(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3791⟩,⟨(R u82 (R Z916 u66 66) 82),Z1763,(R u119 Z2739 119),Z3916⟩,⟨(R u82 Z1103 82),Z1955,Z3013,Z4022⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4142,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2275 u76 76) u112 112),Z3596⟩,⟨(R u79 Z648 79),Z1512,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z963,Z1799,(R Z2805 u120 120),(R Z3937 u76 76)⟩,⟨(R u119 Z1159 119),(R u48 Z2013 48),(R (R Z3120 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4166,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1401,(R (R Z2326 u111 111) u125 125),Z3665⟩,⟨(R u80 Z700 80),Z1546,(R u119 Z2627 119),Z3861⟩,⟨(R u82 Z1009 82),Z1866,Z2912,Z3958⟩,⟨(R u56 Z1200 56),Z2068,(R (R Z3227 u125 125) u128 128),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,Z2086,Z3318⟩,⟨(R u80 Z384 80),Z1411,(R u48 Z2331 48),Z3686⟩,⟨(R u80 (R u79 Z751 79) 80),Z1606,Z2647,Z3874⟩,⟨Z1023,Z1882,(R (R Z2935 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1268,(R u34 Z2125 34),Z3446⟩,⟨(R u65 Z450 65),Z1452,Z2375,Z3761⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2719,Z3901⟩,⟨Z1070,(R u34 Z1917 34),Z2978,Z4008⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4121,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1323 82),Z2200,Z3572⟩,⟨Z558,(R (R Z1499 u95 95) u125 125),Z2499,Z3805⟩,⟨Z935,Z1779,(R u56 Z2755 56),(R Z3922 u76 76)⟩,⟨(R u82 Z1114 82),(R Z1982 u55 55),Z3086,Z4028⟩⟩,⟨⟨⟨Z310,Z4149,Z310,Z310⟩,(R Z1388 u95 95),(R Z2297 u61 61),Z3617⟩,⟨(R u79 Z656 79),Z1528,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨Z969,(R u98 Z1827 98),(R u127 (R u119 Z2850 119) 127),Z3944⟩,⟨(R Z1176 u95 95),(R u48 Z2020 48),Z3195,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1231 u120 120),Z2096,Z3325⟩,⟨(R u1 Z414 1),Z1424,(R u48 Z2341 48),Z3719⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u56 Z2665 56),Z3880⟩,⟨Z1037,Z1892,Z2958,Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4106,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1280,(R u98 Z2151 98),Z3493⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1470 u31 31) u61 61),(R u63 (R u48 Z2388 48) 63),Z3765⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨Z1075,(R u98 Z1937 98),Z2992,Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4126,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1332 82),(R Z2218 u111 111),Z3578⟩,⟨Z628,Z1503,Z2525,Z3813⟩,⟨Z941,Z1790,(R u56 Z2767 56),(R Z3926 u76 76)⟩,⟨Z1126,Z1988,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4033⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4155,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1392 u95 95) u123 123),Z2307,Z3632⟩,⟨(R u79 Z660 79),Z1533,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),(R u56 Z2872 56),Z3949⟩,⟨Z1187,(R u56 (R u48 Z2031 48) 56),(R (R Z3200 u61 61) u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1242,Z2106,Z3333⟩,⟨(R u1 Z426 1),Z1433,(R u48 Z2345 48),Z3733⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R u80 Z1649 80),Z2683,Z3884⟩,⟨Z1046,(R Z1900 u97 97),(R Z2962 u123 123),Z3994⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4111,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1287,(R u98 Z2160 98),Z3517⟩,⟨Z520,Z1479,(R u63 Z2399 63),Z3786⟩,⟨(R u82 Z910 82),Z1746,Z2733,Z3912⟩,⟨(R u18 Z1083 18),(R u98 Z1948 98),Z2998,Z4018⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,(R (R Z1363 u31 31) u59 59),Z2252,Z3593⟩,⟨(R u79 Z645 79),Z1508,Z2541,Z3827⟩,⟨Z952,(R Z1794 u97 97),Z2788,(R Z3933 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u119 Z2003 119),Z3117,Z4038⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1397,(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨Z671,Z1539,(R u119 Z2621 119),Z3858⟩,⟨(R u82 Z1000 82),Z1850,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3954⟩,⟨(R u56 Z1192 56),Z2064,(R (R Z3224 u125 125) u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1254,(R Z2114 u97 97),Z3341⟩,⟨(R u65 Z443 65),(R Z1444 u76 76),Z2363,Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R Z2699 u120 120),Z3896⟩,⟨Z1058,(R u34 Z1906 34),Z2968,Z4002⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4116,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1303 18),(R (R Z2193 u44 44) u59 59),Z3539⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3792⟩,⟨Z917,Z1766,(R u119 Z2742 119),Z3917⟩,⟨(R u82 Z1107 82),Z1958,Z3015,Z4023⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4143,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1369,Z2276,Z3613⟩,⟨Z651,Z1513,(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨Z964,(R u34 Z1800 34),(R u127 (R u119 Z2843 119) 127),(R Z3938 u76 76)⟩,⟨(R u119 Z1162 119),(R u56 Z2014 56),(R Z3121 u123 123),Z4043⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4167,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1402,(R Z2327 u125 125),Z3670⟩,⟨(R u80 Z701 80),Z1549,(R u119 Z2632 119),Z3862⟩,⟨(R u82 Z1010 82),Z1872,Z2921,Z3959⟩,⟨(R u56 Z1202 56),Z2076,(R Z3228 u125 125),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1222,Z2089,Z3319⟩,⟨(R u80 Z387 80),Z1412,(R u48 Z2332 48),Z3697⟩,⟨(R u80 (R u79 Z752 79) 80),Z1617,(R u56 Z2652 56),Z3875⟩,⟨Z1025,Z1886,(R (R Z2938 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1273,(R u34 Z2134 34),Z3458⟩,⟨(R u65 Z452 65),Z1455,(R Z2377 u112 112),Z3762⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z1071,(R u34 Z1918 34),Z2989,Z4011⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4122,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1325 82),Z2205,Z3574⟩,⟨(R Z562 u76 76),Z1500,Z2511,Z3806⟩,⟨Z936,Z1780,(R u56 Z2756 56),(R Z3923 u76 76)⟩,⟨(R u82 Z1115 82),(R Z1983 u55 55),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4150,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3618⟩,⟨(R u79 Z657 79),Z1529,Z2594,Z3839⟩,⟨Z970,(R u98 Z1828 98),(R u127 (R u119 Z2852 119) 127),Z3945⟩,⟨Z1182,(R u56 Z2021 56),Z3197,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4074,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1235,Z2097,Z3327⟩,⟨(R u1 Z421 1),Z1425,(R u48 Z2342 48),Z3721⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2671,Z3881⟩,⟨Z1038,Z1893,(R (R Z2959 u123 123) u125 125),Z3988⟩⟩,⟨⟨⟨Z139,Z4107,Z139,Z139⟩,Z1282,(R u98 Z2154 98),Z3495⟩,⟨(R (R Z511 u66 66) u76 76),(R (R Z1471 u31 31) u61 61),(R u63 (R u48 Z2390 48) 63),Z3773⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),(R u119 Z2727 119),Z3907⟩,⟨Z1076,(R u98 Z1942 98),Z2994,Z4015⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1337,(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨Z637,Z1504,(R Z2537 u97 97),Z3817⟩,⟨Z948,Z1791,(R u56 Z2768 56),(R Z3928 u76 76)⟩,⟨Z1129,(R u119 Z1996 119),Z3111,Z4034⟩⟩,⟨⟨⟨Z332,Z4156,Z332,Z332⟩,(R (R Z1393 u95 95) u123 123),Z2309,Z3633⟩,⟨Z663,Z1534,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u18 Z985 18),(R u98 Z1839 98),(R u56 Z2875 56),Z3950⟩,⟨(R u56 Z1189 56),Z2041,(R (R Z3201 u61 61) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4079,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1247,Z2109,Z3335⟩,⟨(R u65 Z437 65),Z1438,Z2348,Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1654 u95 95) u128 128),Z2693,Z3885⟩,⟨Z1048,(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4112,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3521⟩,⟨Z522,Z1481,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3787⟩,⟨(R u82 Z912 82),Z1754,Z2736,Z3913⟩,⟨(R u18 Z1087 18),(R u98 Z1949 98),Z3003,Z4019⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4132,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1364 u31 31) u59 59),Z2257,Z3594⟩,⟨(R u79 Z646 79),Z1509,(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨Z960,(R Z1795 u97 97),Z2799,(R Z3934 u76 76)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2006 u111 111),(R (R Z3118 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4161,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1399,(R Z2324 u111 111),Z3644⟩,⟨(R Z694 u16 16),Z1541,Z2623,Z3859⟩,⟨(R u82 Z1007 82),Z1852,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3955⟩,⟨(R u56 Z1197 56),Z2065,(R (R Z3225 u125 125) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4091,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1262,(R Z2115 u97 97),Z3375⟩,⟨(R u65 Z446 65),(R Z1445 u76 76),Z2364,Z3758⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),Z2700,Z3898⟩,⟨Z1063,(R u34 Z1910 34),Z2969,Z4005⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4117,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1306 18),(R (R Z2195 u44 44) u59 59),Z3540⟩,⟨(R u79 Z555 79),(R (R Z1496 u95 95) u125 125),(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3800⟩,⟨Z924,Z1768,Z2745,(R Z3918 u76 76)⟩,⟨(R u82 Z1108 82),Z1962,Z3016,Z4024⟩⟩,⟨⟨⟨Z300,Z4144,Z300,Z300⟩,Z1370,Z2281,Z3614⟩,⟨Z652,Z1515,(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨Z965,(R u34 Z1802 34),(R u127 (R u119 Z2846 119) 127),(R Z3939 u76 76)⟩,⟨Z1167,(R u48 Z2016 48),(R (R Z3122 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u79 Z346 79),Z1404,(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨(R u80 Z709 80),Z1550,(R u119 Z2633 119),Z3866⟩,⟨(R u82 Z1011 82),Z1874,Z2932,Z3960⟩,⟨Z1210,Z2077,(R Z3229 u128 128),Z4064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
