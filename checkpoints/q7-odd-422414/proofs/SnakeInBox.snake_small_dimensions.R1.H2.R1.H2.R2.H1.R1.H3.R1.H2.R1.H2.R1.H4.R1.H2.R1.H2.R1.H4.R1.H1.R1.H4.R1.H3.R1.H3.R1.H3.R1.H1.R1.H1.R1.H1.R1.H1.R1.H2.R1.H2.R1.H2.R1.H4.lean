import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2209418 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 6510321749) (lf 3424599)) (node (lf 113809185431691) (lf 127008023109831) (lf 66528037642313) (lf 117657408552976)) (node (lf 119307280507017) (lf 8191291231262545068174) (lf 132507191877809) (lf 117659958689846)) (node (lf 100617059377319) (lf 16443449557) (lf 3482023) (lf 136355548954736))) (node (node (lf 4765048839) (lf 1396146674501828646) (lf 53332287299617) (lf 3309923)) (node (lf 7674566190327676371080) (lf 15638012103) (lf 59930565173291) (lf 117657945423896)) (node (lf 1810587) (lf 62128917192777) (lf 8121131093) (lf 15704342586)) (node (lf 15637749927) (lf 999917878962176198) (lf 3473695) (lf 15637749927))) (node (node (lf 900812294652559497) (lf 172627285393450) (lf 7181492323) (lf 3482023)) (node (lf 1243039680132456466) (lf 99740291179273090748661770) (lf 1941613) (lf 13825064995)) (node (lf 6509830161) (lf 132505178579089) (lf 16712106216) (lf 136353267253326)) (node (lf 1053937981793255562) (lf 53332287332377) (lf 3522863) (lf 1053937981793255562))) (node (node (lf 9731940491) (lf 1876173) (lf 1612345848116297766) (lf 3391869)) (node (lf 118207768879251) (lf 15906480331) (lf 16175194287) (lf 100067235512366)) (node (lf 1368227) (lf 5839151123) (lf 8658067577) (lf 15033401440)) (node (lf 1071953480082833550) (lf 123709622493337) (lf 3178821) (lf 1071953480082833550)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 8389369933) (lf 3359067)) (node (lf 783705509597364358) (lf 1035941177416278150) (lf 132506789404841) (lf 126453501706256)) (node (lf 972865490711134344) (lf 8781650092016033906830) (lf 1085498367919587504) (lf 126456051843126)) (node (lf 127005875364007) (lf 48934106488855) (lf 3522823) (lf 127005875364007))) (node (node (lf 13355786375) (lf 100617327796375) (lf 12987084341976047943712) (lf 3457383)) (node (lf 1812111379) (lf 14027399305) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 990879889287708812) (lf 101553901283135817486237712) (lf 68727597867093) (lf 13825065027)) (node (lf 1400875) (lf 999917328870719638) (lf 3195173) (lf 1400875))) (node (node (lf 2885902347) (lf 1450145) (lf 1876069) (lf 3506547)) (node (lf 1677910035) (lf 129206509461643) (lf 68726792478765) (lf 15033720928)) (node (lf 15100813465) (lf 8855446076609906966728) (lf 70926889558125) (lf 15369683030)) (node (lf 7315267629) (lf 66526963769369) (lf 3473719) (lf 7315267629))) (node (node (lf 1171471) (lf 47834058006599) (lf 128108608413863) (lf 3408255)) (node (lf 118209782145159) (lf 14832738445) (lf 16040911055) (lf 117659421818926)) (node (lf 434221) (lf 1744981) (lf 8658034785) (lf 16108003440)) (node (lf 11879702697) (lf 8265118743802991411352) (lf 3293509) (lf 11879702697)))) (node (node (node (lf 1105927) (lf 12013813906) (lf 123160135106764) (lf 3539291)) (node (lf 927837190347636870) (lf 5973286983) (lf 136905372803273) (lf 9664692240)) (node (lf 221203) (lf 53331750412361) (lf 7852548179) (lf 12214829110)) (node (lf 8486322021408760414342) (lf 1540279456911376406) (lf 3277077) (lf 8486322021408760414342))) (node (node (lf 11208417415) (lf 12282282134) (lf 123710025113761) (lf 3539307)) (node (lf 5570224147) (lf 1663051) (lf 138004481728715) (lf 10201563160)) (node (lf 1812127759) (lf 123709085573321) (lf 2039929) (lf 16643981379)) (node (lf 32438747488267) (lf 48934106603545) (lf 3162411) (lf 32438747488267))) (node (node (lf 13624254603) (lf 680003) (lf 958565) (lf 3252619)) (node (lf 5838675991) (lf 5436448843) (lf 110016824881924623227781164) (lf 15704342563)) (node (lf 10805780625) (lf 8855446076609906933904) (lf 1711438235534524524) (lf 136353804124246)) (node (lf 25841409253391) (lf 119311441764505) (lf 3211577) (lf 25841409253391))) (node (node (lf 5301739535) (lf 47834057990151) (lf 1071984270166769830) (lf 3539327)) (node (lf 31338296188951) (lf 44535523139599) (lf 62129722695761) (lf 126455514972206)) (node (lf 15302197410) (lf 7852499029) (lf 3195139) (lf 1876092)) (node (lf 16174686383) (lf 6241804315) (lf 3342663) (lf 16174686383)))) (node (node (node (lf 2617368583) (lf 11363716797751741530132) (lf 123160269340878) (lf 3490145)) (node (lf 114910844559503) (lf 7047159881) (lf 9150634525732254580904) (lf 100065759117336)) (node (lf 3959644179) (lf 62127843434513) (lf 203417436438578) (lf 15033172026)) (node (lf 3825541159) (lf 119311441748119) (lf 3522841) (lf 3825541159))) (node (node (lf 92919001325703) (lf 66524279136281) (lf 1013431976714698912) (lf 3285391)) (node (lf 12013723795) (lf 7181295691) (lf 9224444023324234498218) (lf 12215148598)) (node (lf 157231907782670) (lf 123709085573265) (lf 13872528070710125199416) (lf 15369617486)) (node (lf 90068884532266470469812234) (lf 66526426882121) (lf 3408175) (lf 90068884532266470469812234))) (node (node (lf 11476885643) (lf 1679561) (lf 2007269) (lf 3506553)) (node (lf 3691175943) (lf 7315529805) (lf 131957302001868) (lf 16643981347)) (node (lf 319523) (lf 5839167571) (lf 2056431) (lf 126458870415456)) (node (lf 1360112928808026126) (lf 136903762043081) (lf 3506491) (lf 1360112928808026126))) (node (node (lf 3154239495) (lf 98531217785703672605851654) (lf 62129454243913) (lf 95667175669776)) (node (lf 84628054252200188107210772) (lf 1504246261309063182) (lf 13577380161132188991536) (lf 11677958190)) (node (lf 56628540203047) (lf 14832804051) (lf 3326211) (lf 15436054630)) (node (lf 132503030800529) (lf 190221686292506) (lf 3457359) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 3691421747) (lf 6510321741) (lf 3473751)) (node (lf 113809185431687) (lf 118211393151111) (lf 66528037642281) (lf 123154966773776)) (node (lf 720660063086346376) (lf 8781587041621250719886) (lf 132507057856689) (lf 123157516910646)) (node (lf 127005338443943) (lf 16443482325) (lf 3514795) (lf 16107143280))) (node (node (lf 79187223900077411688054791) (lf 1396146674501828630) (lf 12987084341976316444752) (lf 3342691)) (node (lf 7674638256168252850316) (lf 13490512009) (lf 59930564976683) (lf 123155503644696)) (node (lf 1220749) (lf 53331750363153) (lf 8121131061) (lf 16107044922)) (node (lf 11879653513) (lf 8191327264458147414166) (lf 3490079) (lf 11879653513))) (node (node (lf 1812062219) (lf 172627285393434) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 10268876947) (lf 129206509478091) (lf 68727060930667) (lf 13825761358)) (node (lf 53328528744465) (lf 132506252353737) (lf 16712106200) (lf 13825441870)) (node (lf 128654337392778) (lf 66526426865689) (lf 3277107) (lf 128654337392778))) (node (node (lf 13758472331) (lf 1876181) (lf 1612345848116068390) (lf 3416479)) (node (lf 118207768879239) (lf 14832771277) (lf 16040943847) (lf 11677417518)) (node (lf 1400995) (lf 679955) (lf 8658067569) (lf 15436914790)) (node (lf 1071952929991475342) (lf 136904298930377) (lf 3195205) (lf 1071952929991475342)))) (node (node (node (lf 1335435) (lf 3959873587) (lf 68725987057749) (lf 3391835)) (node (lf 927820697673220230) (lf 1035945575462789254) (lf 136904835915977) (lf 128652524994576)) (node (lf 972865490711117960) (lf 1712209) (lf 1085498367919390896) (lf 128655075131446)) (node (lf 127005875298439) (lf 47834326425623) (lf 3244303) (lf 127005875298439))) (node (node (lf 10134610055) (lf 100617260679318) (lf 123710025212121) (lf 3539303)) (node (lf 3422724115) (lf 15638143177) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 2214813719) (lf 123709085573325) (lf 68727597867061) (lf 15033172035)) (node (lf 32438747504683) (lf 1777753) (lf 3309861) (lf 32438747504683))) (node (node (lf 5033385995) (lf 1441952) (lf 827491) (lf 3539315)) (node (lf 47830433718291) (lf 113263389532298) (lf 68727060930637) (lf 1876003)) (node (lf 1319057) (lf 8265082710607389065360) (lf 70926889492573) (lf 126458199326806)) (node (lf 1433647) (lf 66526426767385) (lf 3506487) (lf 1433647))) (node (node (lf 1140973579) (lf 56630151028807) (lf 1071984270166999238) (lf 3441023)) (node (lf 819738705199775878) (lf 8707854109071898132620) (lf 16040911023) (lf 123156980039726)) (node (lf 10773348927599370633250) (lf 6241820755) (lf 8657969249) (lf 16643981413)) (node (lf 97318524493969) (lf 9150562459341049888920) (lf 3342661) (lf 97318524493969)))) (node (node (node (lf 1006706695) (lf 3825639475) (lf 15101321431) (lf 3318163)) (node (lf 1187857) (lf 7047028807) (lf 136905372803241) (lf 10200834072)) (node (lf 3959644171) (lf 62127843434569) (lf 7852417075) (lf 548922)) (node (lf 8486322024707295297670) (lf 1540278906820018198) (lf 3211543) (lf 8486322024707295297670))) (node (node (lf 13355901063) (lf 31339772813337) (lf 123709890961569) (lf 3178861)) (node (lf 3422773267) (lf 5302231115) (lf 138004481728683) (lf 11677319203)) (node (lf 157232310468630) (lf 132505178595529) (lf 66528306077753) (lf 117661569302606)) (node (lf 58827831894059) (lf 53332287348809) (lf 3309867) (lf 58827831894059))) (node (node (lf 10403045515) (lf 811075) (lf 1876195) (lf 3375481)) (node (lf 47832447000599) (lf 6241755211) (lf 132507057873101) (lf 15704809578)) (node (lf 15100813465) (lf 8855446076609772716176) (lf 1711438235534524508) (lf 14362312790)) (node (lf 1360113478899417126) (lf 123709622509769) (lf 3391803) (lf 1360113478899417126))) (node (node (lf 43433863553039) (lf 56630151012359) (lf 1071983720075411622) (lf 83572547584016)) (node (lf 48930482233367) (lf 44535523106831) (lf 62129722695729) (lf 128654538260526)) (node (lf 1368103) (lf 6241820693) (lf 3227907) (lf 128658296356966)) (node (lf 132503030849681) (lf 6241738779) (lf 3162443) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 31339772796951) (lf 1843297) (lf 3514795)) (node (lf 114910844559501) (lf 7047028745) (lf 9150666052578913616040) (lf 10201022488)) (node (lf 3959644171) (lf 62128917192781) (lf 203416228479026) (lf 827450)) (node (lf 7046832169) (lf 122610110881943) (lf 3359007) (lf 7046832169))) (node (node (lf 92919001391241) (lf 66524279119897) (lf 1013431976446263456) (lf 3375473)) (node (lf 14161207443) (lf 5302214667) (lf 8781713157805590528170) (lf 475171)) (node (lf 1318945) (lf 132505178595473) (lf 13872528070710125068344) (lf 126457662455886)) (node (lf 129204361715851) (lf 48934106505241) (lf 3440943) (lf 129204361715851))) (node (node (lf 13624369291) (lf 1745097) (lf 1892455) (lf 3187075)) (node (lf 5838659591) (lf 7315628109) (lf 16175194347) (lf 16644333688)) (node (lf 352291) (lf 696403) (lf 2056415) (lf 128657893703776)) (node (lf 97318524477583) (lf 119311441666201) (lf 3522875) (lf 97318524477583))) (node (node (lf 5301723143) (lf 98531217821732469624815622) (lf 62129454243881) (lf 100065222246416)) (node (lf 84628054252200188107210760) (lf 1504246261309030414) (lf 13577380161132188794928) (lf 12214288438)) (node (lf 56628540137479) (lf 16443416787) (lf 3350935) (lf 131957099724906)) (node (lf 16174686353) (lf 190221686226970) (lf 3490127) (lf 16174686353))))) (node (node (node (node (lf 1204359) (lf 3959857203) (lf 8389402717) (lf 3490135)) (node (lf 113811198713999) (lf 127008023044231) (lf 136905372803303) (lf 9664503824)) (node (lf 972865490711134356) (lf 8781650092566125297806) (lf 132506789224625) (lf 12214640694)) (node (lf 127005875314855) (lf 16443416725) (lf 3547567) (lf 16644014200))) (node (node (lf 10134560903) (lf 1396146674501730326) (lf 12987084341976316444704) (lf 3408231)) (node (lf 7674638256168252850312) (lf 14564335817) (lf 1630362445917470794) (lf 10201374744)) (node (lf 14832279693) (lf 62127843385361) (lf 8389566549) (lf 16643981370)) (node (lf 15637815465) (lf 999917878962176150) (lf 3522847) (lf 15637815465))) (node (node (lf 2885804043) (lf 172627285327898) (lf 126459139874978) (lf 3391859)) (node (lf 14295441557) (lf 113813212455051) (lf 62129722712109) (lf 14362632278)) (node (lf 10805780625) (lf 123709085524113) (lf 16712007896) (lf 123159664394326)) (node (lf 3288703019) (lf 66526963769417) (lf 3424565) (lf 3288703019))) (node (node (lf 13758505101) (lf 125358554317000) (lf 1612345298024710182) (lf 3359103)) (node (lf 118209782161559) (lf 15906513101) (lf 16040943823) (lf 11677491246)) (node (lf 1466531) (lf 14228807826) (lf 8658067553) (lf 15704342629)) (node (lf 1450033) (lf 123709622395033) (lf 3227973) (lf 1450033)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 15101305045) (lf 3440987)) (node (lf 927837190414786698) (lf 1646665) (lf 136904835915945) (lf 131951059927056)) (node (lf 1269787) (lf 53331750412365) (lf 1085498367650955440) (lf 131953610063926)) (node (lf 6715398561535624495238) (lf 1540279456911474758) (lf 3375377) (lf 6715398561535624495238))) (node (node (lf 11208351879) (lf 12282380454) (lf 123710025179345) (lf 3391851)) (node (lf 1812127763) (lf 15638012041) (lf 130307900334251) (lf 131951596797976)) (node (lf 2214813711) (lf 132505178595533) (lf 112434676557187076642734132) (lf 1876035)) (node (lf 58827026571307) (lf 53332287348821) (lf 3326245) (lf 58827026571307))) (node (node (lf 5033517067) (lf 581699) (lf 860261) (lf 3309941)) (node (lf 1677910023) (lf 128656552321162) (lf 68727060930605) (lf 1335397)) (node (lf 15100813457) (lf 8855378520966094717072) (lf 68727329366109) (lf 128657222615126)) (node (lf 26941189349415) (lf 123709622509781) (lf 3522871) (lf 26941189349415))) (node (node (lf 25839664226311) (lf 56630687899719) (lf 1071984270166999206) (lf 3473791)) (node (lf 963870385950048390) (lf 1695823) (lf 16040714415) (lf 11677769774)) (node (lf 1384611) (lf 6241853525) (lf 3162371) (lf 16644874360)) (node (lf 132503030849705) (lf 9150593986187708924056) (lf 3162439) (lf 132503030849705)))) (node (node (node (lf 2617319431) (lf 7852171315) (lf 15101321423) (lf 3375457)) (node (lf 82209907429036952849072136) (lf 7047094345) (lf 9150666052579048063144) (lf 10939990040)) (node (lf 221195) (lf 62128917192783) (lf 203417436569682) (lf 13825065018)) (node (lf 1384489) (lf 122610110882003) (lf 3375385) (lf 1384489))) (node (node (lf 13356032135) (lf 66524279136309) (lf 1013431976714764496) (lf 3244397)) (node (lf 5570256915) (lf 58829174317131) (lf 138004481532075) (lf 11678277678)) (node (lf 157232310468622) (lf 114912858284177) (lf 66528305946681) (lf 123159127523406)) (node (lf 58827026554891) (lf 66526963769431) (lf 3326251) (lf 58827026554891))) (node (node (lf 11476787339) (lf 630857) (lf 1908965) (lf 3424633)) (node (lf 3691175955) (lf 7315497035) (lf 131957302051044) (lf 16107044899)) (node (lf 15100813457) (lf 1728595) (lf 1711438235534458972) (lf 15033213024)) (node (lf 1360113478899417102) (lf 136904298930391) (lf 3440955) (lf 1360113478899417102))) (node (node (lf 3154239499) (lf 56630687883271) (lf 1908841) (lf 9663963152)) (node (lf 31337759301641) (lf 43435743043599) (lf 62129454063665) (lf 131953073193006)) (node (lf 30239724216359) (lf 7852433429) (lf 3260675) (lf 131956831289446)) (node (lf 11879653521) (lf 5570650139) (lf 3342667) (lf 11879653521)))) (node (node (node (lf 2617434119) (lf 31339772698647) (lf 53332555800657) (lf 3539297)) (node (lf 114910844559497) (lf 14027399367) (lf 1925227) (lf 10201096216)) (node (lf 10403070090) (lf 53331750395921) (lf 2007157) (lf 1876026)) (node (lf 7046897705) (lf 119311441649815) (lf 3408159) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 66524279021593) (lf 1013430876934635680) (lf 3408241)) (node (lf 14161436819) (lf 58829174300683) (lf 9224444023324234301610) (lf 1335354)) (node (lf 2214797329) (lf 132506252353741) (lf 13872528070709319761976) (lf 128656685744206)) (node (lf 95668988559498) (lf 66526426882073) (lf 3457327) (lf 95668988559498))) (node (node (lf 13624500363) (lf 1876169) (lf 57731273252903) (lf 3219847)) (node (lf 5838921751) (lf 14027432139) (lf 16175194343) (lf 1015843)) (node (lf 417827) (lf 5704933395) (lf 1958111) (lf 131956428636256)) (node (lf 1071953480082866342) (lf 136903762043033) (lf 3350935) (lf 1071953480082866342))) (node (node (lf 5301985295) (lf 118211393167559) (lf 66527500755017) (lf 9664151568)) (node (lf 84122774184073) (lf 1504245711217672206) (lf 13577380161131920359472) (lf 12214362166)) (node (lf 88858040197222780681601030) (lf 14295916693) (lf 3416479) (lf 136355146301546)) (node (lf 1080961229026295952) (lf 190221015138330) (lf 3244369) (lf 1080961229026295952))))) (node (node (node (node (lf 1335431) (lf 3557187603) (lf 8389369941) (lf 3539287)) (node (lf 113811198697611) (lf 963883583378350214) (lf 132506789404873) (lf 15369109520)) (node (lf 972861642219094152) (lf 8781650092566125265038) (lf 1085498367919587536) (lf 15369420854)) (node (lf 100617059360903) (lf 1761367) (lf 3383707) (lf 100617059360903))) (node (node (lf 11208302727) (lf 1396146124410372118) (lf 12987084341976316379168) (lf 3424615)) (node (lf 7674638256168252833928) (lf 15638077641) (lf 1630362445917470762) (lf 15369175064)) (node (lf 1810581) (lf 62128917192721) (lf 8389566517) (lf 1015866)) (node (lf 15637749897) (lf 999917878962077846) (lf 3178789) (lf 15637749897))) (node (node (lf 5033287691) (lf 1414162721943142426) (lf 128658163130530) (lf 3424627)) (node (lf 1237015) (lf 129206375243915) (lf 68726792478797) (lf 15033172003)) (node (lf 1319065) (lf 132506252353681) (lf 2056426) (lf 14362124374)) (node (lf 7315234859) (lf 53332287234073) (lf 3424567) (lf 7315234859))) (node (node (lf 112159850864778) (lf 1630279) (lf 131407277777063) (lf 3383707)) (node (lf 118209782145171) (lf 15906611405) (lf 16040943791) (lf 113261375242286)) (node (lf 1859747) (lf 14363025554) (lf 8658034801) (lf 15705350250)) (node (lf 62125695688721) (lf 136904298930329) (lf 3260741) (lf 62125695688721)))) (node (node (node (lf 89070240874630) (lf 92484965266054652776169490) (lf 15101305037) (lf 3490139)) (node (lf 927837190414786694) (lf 5436416071) (lf 128108608430249) (lf 136349106503696)) (node (lf 3959644179) (lf 62127843434573) (lf 1085497268139327664) (lf 136351656640566)) (node (lf 8486285992611741450374) (lf 1540279456911474710) (lf 3178773) (lf 8486285992611741450374))) (node (node (lf 13355835527) (lf 12282380438) (lf 123710025179297) (lf 3457387)) (node (lf 3422740499) (lf 8560262142083443769480) (lf 138004616011947) (lf 136349643374616)) (node (lf 2214780943) (lf 114912858316945) (lf 16443539668) (lf 16107044931)) (node (lf 58827831877675) (lf 66526426882133) (lf 3309863) (lf 58827831877675))) (node (node (lf 9597722763) (lf 614467) (lf 893029) (lf 3342709)) (node (lf 3691192343) (lf 1679437) (lf 110016824868412175078228012) (lf 15436374118)) (node (lf 1843361) (lf 8855446076609906966672) (lf 14020102025498824900700) (lf 131955757547606)) (node (lf 26941189316623) (lf 136903762043093) (lf 3178809) (lf 26941189316623))) (node (node (lf 3154255887) (lf 56630687948871) (lf 1044962122311188646) (lf 3506559)) (node (lf 1253401) (lf 44535523139655) (lf 1974385) (lf 15369355310)) (node (lf 1876137) (lf 7852466261) (lf 3187075) (lf 1015909)) (node (lf 11879702673) (lf 6241804363) (lf 3211591) (lf 11879702673)))) (node (node (node (lf 1543626759) (lf 7852204085) (lf 14967038159) (lf 3408225)) (node (lf 97316511015053) (lf 5436416009) (lf 8855486620552901755048) (lf 95667712540696)) (node (lf 483355) (lf 53331750412305) (lf 203417436569650) (lf 14362001466)) (node (lf 3288670247) (lf 119311441748167) (lf 3490073) (lf 3288670247))) (node (node (lf 13745036271623) (lf 31339772715033) (lf 1013431976714764448) (lf 3342701)) (node (lf 14161191059) (lf 7181279307) (lf 9224444023324234498250) (lf 12214255651)) (node (lf 157232310435854) (lf 132506252353743) (lf 13872528070710125199448) (lf 13825253454)) (node (lf 90067113590792198824411146) (lf 53332287348761) (lf 3359023) (lf 90067113590792198824411146))) (node (node (lf 13624270987) (lf 11953940565911115726914) (lf 1941733) (lf 3449251)) (node (lf 5838659603) (lf 6241787981) (lf 130307833233612) (lf 16107462768)) (node (lf 1335331) (lf 5839167571) (lf 3129472) (lf 15369764960)) (node (lf 1360113478899384334) (lf 123709622509721) (lf 3473723) (lf 1360113478899384334))) (node (node (lf 5301723147) (lf 98530627489893313900199942) (lf 66528037642343) (lf 10939924496)) (node (lf 48932092911641) (lf 1504246261309063238) (lf 13577380161132188991568) (lf 136351119769646)) (node (lf 30239724199943) (lf 14564368595) (lf 3293443) (lf 136354877866086)) (node (lf 16174686377) (lf 190221686292554) (lf 3408207) (lf 16174686377)))) (node (node (node (lf 4764917767) (lf 30239992635415) (lf 53332555800609) (lf 3162467)) (node (lf 6493974569610265067656) (lf 14564270279) (lf 59930565173323) (lf 113259898847256)) (node (lf 1269909) (lf 62127843418129) (lf 8389599349) (lf 15435874362)) (node (lf 11879653543) (lf 118211661586583) (lf 3440927) (lf 11879653543))) (node (node (lf 900812294652502150) (lf 11511025036863824265240) (lf 1859683) (lf 3457393)) (node (lf 1220629) (lf 7181262859) (lf 9224444022773874507946) (lf 1335363)) (node (lf 6509830169) (lf 123709085556881) (lf 136905574121688) (lf 131955220676686)) (node (lf 128654538793122) (lf 66526963769429) (lf 3506479) (lf 128654538793122))) (node (node (lf 7453250302387237781643) (lf 1745101) (lf 1612345848116297798) (lf 3375485)) (node (lf 84023517546404981246148614) (lf 14832738507) (lf 16175194319) (lf 1335420)) (node (lf 811043) (lf 712787) (lf 16779165918) (lf 136354475212896)) (node (lf 1071953480082866318) (lf 136904298930389) (lf 3547567) (lf 1071953480082866318))) (node (node (lf 81605370723237347941498886) (lf 127008023060679) (lf 66527500754985) (lf 113259361976336)) (node (lf 119307280507029) (lf 8781650092566125297862) (lf 132507192074449) (lf 113261912113206)) (node (lf 88859811084653856798556166) (lf 14832836821) (lf 3449251) (lf 15704490090)) (node (lf 1466419) (lf 1810525) (lf 3408215) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1e34181e70dd5 0x1e26126825308bd 0x1e2e0ac815f08c1 0x7523c6c2a504c9) (w 0x199c2cd478f80de 0x1e4632b85ba8b37 0x1e4e3ac84770ebd 0x1ab23cac3c90d51)) (q (w 0x1e5e3c0875d0792 0xc123ccc1170265 0x1e543ac479b865e 0x195c32a47958eee) (w 0x1e7608b87188cab 0x16da3cfc3db04c9 0x11dc29b45b78cce 0x1e8e08b871e8f43))) (q (q (w 0x4dc3d2c59b0c29 0x161c33285568f4f 0x1ea633386148b0f 0x18543d5c6670cc9) (w 0x10a43d7c5570f5b 0x1dd419386888f63 0x18a62c086288f67 0x1eac32947b588ca)) (q (w 0x126a3dbc5570f57 0xac18347b98342 0x1ef616e878c8f77 0x199c31d47bf860e) (w 0x155c27e87c18cca 0xcbc19a82648f87 0xcd62c285a4865f 0x133c2f286510c69)))) (q (q (q (w 0x5e40e944cf84ae 0x16de2db863a8f8b 0x19c23e3c66f0aad 0x16962d285570b0a) (w 0x1f262de86410b41 0xc1a3e5c0dd0f31 0x31c11747cd84ce 0x1f4608b81348f9f)) (q (w 0x7523dfc7bf0611 0xce418347d38366 0xa8423484988fab 0xa7415283a68faf) (w 0xd413f818e8fb3 0x4fc06781368fb7 0x1ef61bb87bc8fbb 0x10ea3efc3dd0a89))) (q (q (w 0xd7c1c947e1866e 0x186630d86188fc7 0x19b42fcc6410bf1 0x1f9e2ab82fb0fcb) (w 0x10ea3f4c1f70495 0x186c2fd47eb8686 0x171a3f6c5bf0bf7 0x1e94213457f8afe)) (q (w 0x185433386088fdf 0x199e2c185d88c13 0x16742e9c6630ba5 0x199e333860e8fe3) (w 0x3a3f9c6df001d 0x1af400746c98d92 0x95c2bd85ea8d7b 0xa0417f47f58b5a))))) (q (q (q (q (w 0x19ae33585568fef 0x16f23cfc3d10f3d 0xcac13247f98b02 0x1ff62c185ca8ff7) (w 0x167c300c6570c01 0x20062bf859e8fff 0x19b235cc6b9001d 0x200e2ab85bd0c82)) (q (w 0x16142e0480583ae 0x1982403c1d70b83 0x160c2d148098cc6 0x202e1ee85428b07) (w 0x1b7e3b886df02e1 0x203636f81e90df1 0x1b163a486c502e1 0x16b2407c5e104ad))) (q (q (w 0x14622bdc16b0af6 0x5c22d6c57d0c8a 0x82c121481183d2 0x205620a855e9027) (w 0x17fc40bc6630c15 0x1de424287829033 0x207614083069037 0x1d2a40fc27d060d)) (q (w 0x1d7a410c74f090a 0x171a411c5650ac2 0x158c35645c78f22 0x59411647918d62) (w 0x168409b482582c2 0x2222dec5bd0b02 0x22618382ff00ae 0x10e417f82df04c9)))) (q (q (q (w 0x20464128810904f 0x3a412c47708c5 0x1b0c00746b58d6a 0x20a62de81d68d87) (w 0x19ba0c7c161031d 0x168e2d1866f8c36 0x1502415c5a5026d 0x1432416c45508b2)) (q (w 0xd4a417c2a50556 0x160431f483185ba 0x115c17284d88b03 0x96c12f83528c7f) (w 0x191e32b86469067 0xb7416645d58baa 0x20de2608508906b 0x198441cc51f0aa5))) (q (q (w 0x194c29e457d8afa 0x20f622b84d69077 0x15b22e3c5c703b1 0x42d3883f8cb6) (w 0x6b40da884182d6 0x6d6290853a835b 0x1912421c3c90a75 0x198c31248458cc6)) (q (w 0x15b400046258c8a 0x202431e456d8ade 0x18f601983068adf 0x16e2423c51f0a31) (w 0x82c11148498cc6 0x1c940d986f69097 0x213e1998264909b 0x210a2c2c5850bb5)))))) (q (q (q (q (q (w 0x5e423245db8472 0x59c22984449087 0x21462608550888b 0x1912429c20b0a35) (w 0x190431746459092 0x19060cf81de8c5f 0x902316c6630c59 0x121c28348498b0a)) (q (w 0x16de2db81d490ab 0x1d0a2f9c65b0be5 0xcdc21a48578a3e 0x216e261855490b3) (w 0x217627684e90325 0xea41d2829f0511 0x218626184fa90bf 0xc22313c6570c4d))) (q (q (w 0x1fda431c4e90502 0xdfc13247f789d2 0x1ef63de83a690cb 0x141c28581a50931) (w 0xf341e9826490cf 0x21ae26f855e90d3 0x992436c3e304c9 0x11d42a2486f86f2)) (q (w 0x21ce0d2854490e3 0x1fea0ddc1bb03c5 0xcdc17f47fb8662 0x1a54007487589be) (w 0x21de0f2824a8d2b 0x95c000883f0bc1 0x80410488408bc3 0x5b60b6800e8413)))) (q (q (q (w 0xd9241fc34304c9 0xb8c21b484186ee 0x97c1f588798876 0x1fd40b5487b84b2) (w 0x10e415284368feb 0x21fe14f828690fb 0x19ea440c3270851 0x1092441c6e100de)) (q (w 0x34409948858f4a 0x2226331859c910f 0x222e0aa833f0871 0x14ee2ab87ab0a75) (w 0x1ebc21247ab8a3e 0x223e40b8668911b 0x1014448c55707ee 0xaec2f048938aca))) (q (q (w 0x200409b42b38566 0x5341a648958446 0x96c44bc435086e 0xb9c26b489984be) (w 0x226e26184a489af 0xfa43ac41510e9 0x182a014c0290546 0xfec3cc803f9112)) (q (w 0xd5c2f0460b822e 0xf84132435786c2 0xf7c436488987ca 0x20fe19e883e90db) (w 0x10a226bc4d70a0d 0xa041d447a58f4a 0x10141fd489d882e 0x13b432081e2913f))))) (q (q (q (q (w 0xfe430484248c83 0x155c2d181349143 0x186c32445a380fa 0x17d2451c60f0a2a) (w 0x416085790bba 0x11e419084f68beb 0x1ff63fe8604914b 0x200411148a78446)) (q (w 0x1ffc09b48018266 0xc4421448a9871e 0x22b60fa824a9157 0x19be2ab866f0c09) (w 0x19a42ab48af8722 0x22ce202888c9163 0x198633086630cd1 0x95a331c54f0aae))) (q (q (w 0x1ea421145eb8bd6 0x186c30246658cca 0x155c33085548c0b 0x1ea606e88ae8cd3) (w 0x91c45ac5850ce1 0x177c2e648b78aae 0x155c11186710b9b 0xe8401983a49173)) (q (w 0x22f618582fe9177 0x22fe182802f05fd 0x19862ab86610aa1 0xe82460c5cd044d) (w 0xa2a461c8bb0512 0x150a145c2ff117e 0xf5421a48bf87aa 0x1e863db87a0918b)))) (q (q (q (w 0x8b41178031031d 0x232606e8132918f 0x150a465c4e50515 0x1f042ab48cd86f6) (w 0x233e23b845e8f83 0x8ba468c1fb0495 0x12342a248d38176 0x17962f28256891b)) (q (w 0x15be27b856f0a9d 0x11ac2368035050d 0x11ca46bc47511ab 0x125a3dcc46b0f72) (w 0x53433c44978342 0x23661858319087a 0x133a2f4c5e904ad 0x19942ab44cf8392))) (q (q (w 0x183e30d860e8ccb 0x1bd245ac8b50aad 0x219a46dc6f10f42 0x17416548dd89b6) (w 0x90a46fc4b9096e 0x1eb421348b5916a 0x238620287ad8aae 0xfe2471c5fb05f5)) (q (w 0x10ea447c557111e 0xbda472c43906fe 0x105442c48e784de 0x23a614083a090b3) (w 0x1182475c4850a0d 0x1f942ab48ed82e6 0x23be03881348fcb 0x842478c0710cf1))))))) (q (q (q (q (q (q (w 0x5840c6421182ca 0x64e0b08192831b 0x111a297c4590a5d 0x58c0de444782ce) (w 0x6fe0b181be837b 0x7020e1c1630385 0x5840c841c182c6 0x1f5e22a87d68323)) (q (w 0x126a24ac4550929 0x115c26c449b88aa 0x135622b84d489b3 0x1fda24cc4550931) (w 0x58442e47f7882e 0x231620988c490bb 0x9ea3edc1610fb5 0x93c160427b849a))) (q (q (w 0x6e60ad81b88583 0x83a296c4510a59 0x5640be420f82ba 0x134622784d082fb) (w 0x5fa0dbc15b036d 0x93413c417f82b2 0x9de126827684f3 0x176a221c15f0885)) (q (w 0x15ac44045db8ad2 0x226620688989103 0x6b22fac24f0be9 0x93c15941ad82b6) (w 0xd5e12883568567 0x2413c415104d 0x15e400045778aee 0x15c62b880008af3)))) (q (q (q (w 0x22b9c5730001 0x162401140018aea 0x15d62d3816a8047 0x5aa2c4c5a902d5) (w 0x171410c416b8b56 0x169e2f182568433 0x155a12bc5e704ad 0x19b42ab45a98ce2)) (q (w 0x86632b82188aaf 0x16622cbc61b0b2d 0x177c01145998bbe 0x16ae32d861e8047) (w 0x16c22e2c65b0bd9 0x19742b845b18cb6 0x162632e85888ae3 0x15ca2d3c65d0b4d))) (q (q (w 0x19442f245738ca2 0x631c80008bbf 0x15da12bc63904ad 0x184c2f445778c26) (w 0x16d62ee85b48bc7 0x3a2bcc5dd0af1 0x59c007416182c2 0x55e0ab800e82cf)) (q (w 0x3a0b1c163001d 0x1afc007416582ca 0x1796366800e8bbb 0x3a2f3c6cf001d) (w 0x1b6c00745e98dae 0x184e369800e8bdb 0x5c2007c677001d 0x2c0b84007800e))))) (q (q (q (q (w 0x3600681708017 0x5c622582530885 0x1f5a221c453088d 0x159445944478342) (w 0x187e2b288e08c37 0x18e61dc83af0bc5 0x4c417e4651871a 0x18042fc83fd0726)) (q (w 0x22c43358557102e 0x196e15c88e68caf 0x59232ec5d30485 0x221a336c00b000e) (w 0xcf446d4671822e 0x11f423f87f48cef 0x161c32f855288fb 0x1b363e084fa8d7f))) (q (q (w 0x157a32ec65d0b39 0x15c16646cf89d2 0x6da369c30705fe 0x20f428346d78232) (w 0x226c31785568db7 0x15b23ebc6f30dea 0x178c40785b30dae 0x9c413481c705b6)) (q (w 0x12ac1fb83fd008a 0x183c17c82f7094a 0x155c3e385f90c5e 0xae435986e50dda) (w 0x36c06b8578808b 0x9a42f046d7826e 0x23c417c48b384e2 0x235a470c30b068e)))) (q (q (q (w 0x53421c48d7887e 0x222e207888a91cf 0x2c00680070d69 0x17ec03882f88d6b) (w 0x19e437387c70572 0x1bcc185833f0656 0x1bd4261866891e3 0x18b425246698de6)) (q (w 0x1b3626186cc91e7 0x23d63e385830265 0x157a47bc3630565 0x237c37948f989c6) (w 0xae447985f691f7 0x1bcc22084c30cb6 0x1afa2fbc6e711be 0xffc37b88f38a3e))) (q (q (w 0x127c2a748fd8df2 0x23fe40483f70a2a 0xdfc1c1854311f9 0x237a47ec6ef04ca) (w 0x1942480c44509b2 0x5c43dc862104ce 0x21143028515087e 0x240422d88b10f8e)) (q (w 0x53c21b855d082a 0x1be428f88f30812 0x23f437286ed0dde 0x19461af849d0dee) (w 0x223a480c4e50abd 0x104c44b490386be 0x31c47a489791fa 0x104c4808896920b)))))) (q (q (q (q (q (w 0x1bc2328c6510dd2 0x110413388978f72 0xd7c15c80450cae 0x105418586e90dce) (w 0x10dc21e855d0826 0x23f4377826506d2 0x194632884430de6 0x1942483c0c7074d)) (q (w 0x23543784651829e 0x1f3e0ff87ce9213 0x1f1c485c605071d 0x1a5c1d5890d81a2) (w 0x1ba41af83e1121f 0x1bbc1328911879a 0x9a415946518ca2 0x23ea48ac2711227))) (q (q (w 0x2384260843f093e 0x21142fd85510a2a 0x161c45887c70cbe 0x157437c851f0dce) (w 0x216420986e906be 0x127e47e8437087a 0xef4068813d1151 0x194424f86f691f7)) (q (w 0x145446b8536893f 0x994488849e8ca3 0x18bc301449f8dde 0x9bc220838d094a) (w 0x127a301c35f0572 0x79404a449f829e 0x1f3204ac0f50496 0x225a07ac39100d2)))) (q (q (q (w 0xe46377826704de 0x23ba3e6c07111f5 0x17ec47048978b4a 0x23e446d48d78f8e) (w 0x4f444348e18a3e 0x245e0d2824a91f7 0x156c48cc14f086d 0x127e47e849f1237)) (q (w 0x127a1c8c43f0721 0x127e37782651222 0x244626684cb0fe9 0x14cc12581e509f9) (w 0x7f60fe824a923b 0x18ec329891d0a79 0x150a48ec6530a6e 0x191c28a891f8a3a))) (q (q (w 0x18fc46f866b087e 0x248e282824a9243 0x1f9a492c4850a89 0x1c449286f104de) (w 0x157449083470cf2 0x1054373843d0616 0x10dc20986e906be 0x99424f83df11fa)) (q (w 0x1f0427b47e78dde 0x13da493c4c11243 0x11ac23a86f90986 0x18ec37a82670de2) (w 0x161c46b86570882 0x1bcc22182b9008a 0x1ba4373835f0fce 0x157420984150616))))) (q (q (q (q (w 0x23f41b48437087a 0x1bbc132849f07be 0x1f9e20a8900808b 0x11246bc0d11055) (w 0x17c413c4045829e 0xd541d245f18af2 0x9941ef891a9203 0x127c02288fd0dde)) (q (w 0x1be224fc40f008b 0xe4417d48fd8a3e 0x1f1c32385fb0a2a 0x19e403888fd0cd6) (w 0x10f4185833f067a 0x104c374835f093e 0x1b9c02288790aba 0x2f446943918dee))) (q (q (w 0x19e43e68696893f 0xe423e6c14d0292 0x191c3064391829e 0x228e45183f68c1b) (w 0x154a469c2670751 0xffc47948fd9012 0x23c427186509237 0xeac33b86e906be)) (q (w 0x11433586550c8e 0x23c626185508cef 0x22c440488e10de6 0xeac21c833d0dea) (w 0x24a6022891b0a3e 0x19ac32386550ca1 0x1edc29b492b91b6 0x134c2838475125b)))) (q (q (q (w 0x1944378492f8a3e 0x195c323865504de 0x24bc37982b90cd6 0x10b4374835f1256) (w 0x114494855d0826 0x1bdc28f83ab0dce 0x224615c88908ca3 0x11433b840f0871)) (q (w 0x1fd233bc55b0a3e 0x154c2a88407099a 0x202411e823b0902 0x22c42c387ab123a) (w 0x10e4185833d0dea 0x19dc1eb86971236 0x1bb428f86510ab6 0x11416786b30dca))) (q (q (w 0xe4437c83ab0dee 0x19de37786b48ca3 0xe341fb82ef0845 0x1f1c30088170c32) (w 0x1452177c66b1162 0xc5433246b587de 0xbbe1af82ee8ccb 0x18da48ec1a70211)) (q (w 0x7ec28546378af6 0x24ae08b83fc9253 0x153a498c51f0cc5 0x101447949338986) (w 0x24de37b86f9126b 0xe9c1d080bb06c9 0x202441c86f89273 0x1be241cc6f71162)))))))) (q (q (q (q (q (q (q (w 0x7ec286493b880a 0x11c00b8578927b 0x1b8249fc2fb05ee 0x14640ff821b045e) (w 0x52c468421b818e 0x13f416d84ce9283 0x1292267c47709ee 0xe3a169c2db05a6)) (q (w 0x147c499421b8436 0x11cc150846c85b7 0xa1614283a69267 0x24ba4a1c7ef0265) (w 0x136c19e83910756 0x1bac02286f705da 0x20fc21c492f926e 0xf944868696928b))) (q (q (w 0xffc35f490d8756 0xd7c15c892a928f 0xfaa495c8b1102e 0x1bbc4a2843502a6) (w 0x2526022833d04be 0x25241ff835f1121 0x24dc375892f0de6 0x53c4a2492f8dd2)) (q (w 0x24dc375825b0dde 0x24bc37b851f128e 0x10bc1c8492f8df2 0x1f3437b43918ca2) (w 0x1ba41af89370dd6 0x10bc4a3843c885f 0xd7c1c88343121a 0x1bdc176851f125e)))) (q (q (q (w 0x24dc37586e90df2 0x2436137838c8f9b 0x1bac176842f0ca1 0x53c375442f926e) (w 0x86c3d5492f926e 0x19ac32386010756 0xffc2a9421b8a3e 0x10bc497887d128f)) (q (w 0x22c440489370dd6 0x10be37b86f90a3e 0x18fc23585f70de1 0x10f418582a7053a) (w 0xd7c28a821b087e 0x191c37a86f90a3e 0x1ba437b82590cd6 0xe442ae855b0f9a))) (q (q (w 0x24dc375842f05da 0x53c37c86f71236 0x42a10dc9370dd6 0x132c27b4391824e) (w 0xf3421b442f861e 0x1122fbc413128a 0x1f3621a8343067a 0x21f612d829d1271)) (q (w 0x246e12d827f1271 0x1b6a497c87d0875 0x121e12c84dd090e 0x19424a4c0c71201) (w 0x24dc37582ed029e 0xf4c0a7892e8ca3 0x1bac10d84130ca2 0x136c2af421b926e))))) (q (q (q (q (w 0x24be0d482408ca3 0x11b423580350319 0x9fc1ec83a6926f 0x25361d585429297) (w 0xf661ec83cf04c9 0x253e235829f11a9 0x1e361bf82e30f19 0x141a4a8c4910a89)) (q (w 0x122c2a2495389a6 0x149c102851692ab 0x1bb42da857b036e 0x14942a745b58d66) (w 0x11ec2da85eb0816 0x129c27b84fb038a 0x130c15e82b5114a 0x1bb437a87d7062a))) (q (q (w 0x197c31d84410dca 0x18b433586470b0e 0x16ba15ac6f31162 0x15120bec17d0aee) (w 0x16c40db42bd854e 0x191c28a440b8aea 0x44415945b18cd6 0x229623a84628b6b)) (q (w 0x10144abc91f0aa5 0x1be410d85870cbe 0x53c21e49598dd6 0x103c3e6495b87fe) (w 0xfdc15884b70ab6 0x11143e3860f12b6 0x134c19e8545090a 0x256426d8951008a)))) (q (q (q (w 0x1123e6c35f0436 0x24fa4adc25b04be 0x178c1348393015e 0x5f249fc6210c46) (w 0x65c00e821f0576 0xe4c23182f7015e 0x146449f817104de 0x13f427b854d0a2a)) (q (w 0x1bb41ff840711b2 0x10bc1af86b30dca 0x5f60a7843a803b 0x741fc81170dc5) (w 0x181430786270c8e 0x1f1c335863b0bf6 0x151437a84750b0e 0x256410d849d0f9a))) (q (q (w 0x21e200ec35f0df2 0x15141508045029e 0x1ba4209895b1272 0x764ac821b003a) (w 0xc5426185110add 0x224415c86f50fae 0x17820cbc6f3080a 0x9cc1358049098e)) (q (w 0x110422f84ab094a 0x227c0cb84850de2 0xd8c30786270c5a 0x1f1c33588b106b6) (w 0x1acc37286ed1122 0x101437982b90436 0xffc46c419788ea 0x2244288854e885f)))))) (q (q (q (q (q (w 0x18ec32f84f7085e 0x256415c85870fae 0x7437986f50986 0x86c2a28475090a) (w 0x104c49c442f8df2 0x99c13786e90a23 0x1534438845e8a9b 0x1bc4220866b0c4e)) (q (w 0x86c00e86f3085e 0x23da00ec95912b6 0xd0449e442f86b6 0x1a5c30d81430cf2) (w 0x121426e83d907ba 0x199417786f50dd2 0x741d5821b0dde 0xd0637586f9080a))) (q (q (w 0xf6433c84d31251 0x1ba4185831709b6 0x199417784230dea 0xeac10d86ef080a) (w 0x161c30a86eb003a 0xd7c48642ef8df2 0xbbc0cb86f88a9b 0x7ec28741978dd6)) (q (w 0x108c0a1830b0cf2 0x1bac20282b50c36 0xf7434b85870c2a 0x1f1c302854d0dd2) (w 0x65c00e821b0756 0x18b422084a50982 0xae41a086f11162 0x50e37c82ef0de6)))) (q (q (q (w 0x243a0cbc83f12a5 0xf54374835f07ce 0x7600e821b0286 0xfe20a1c66f0a99) (w 0x1814307838f0256 0xad626982648437 0xbbe274828108d5 0xa2e17f829f0515)) (q (w 0xf7434b813f1119 0x22321a0c3ab0dd6 0x1ba41af87c70436 0x86e1d586eb0682) (w 0xd062c3865f12ad 0xfe22a6c117113d 0x1eec1d3456f822e 0xd0437c46658506))) (q (q (w 0x1b8e04083088683 0xd023ddc37b04c9 0x17cc160421b8436 0x85429642c1901e) (w 0x9e21a0c5150a36 0x9e61c7838d003e 0x20e2296c1170271 0x154182421b8436)) (q (w 0x169e2d385ee8be7 0x21923e6c0dd026d 0xb0c3cd483985be 0x213e196884e8f37) (w 0x219612c82c31195 0x86a107c5c3041d 0x23a210dc6eb1276 0xa0420b83a70176))))) (q (q (q (q (w 0x11ac15587b88b87 0x1926302864890e3 0x1ec2465c51d0a31 0x67c0c648d98616) (w 0x24361af838e91ef 0xfda487c35f0719 0x4dc2ce881706be 0x236a494c6e901a2)) (q (w 0xeac25888710a3e 0x1fec20a82ff0dee 0x74373821b12b6 0x105447044b18dde) (w 0x12c400e86e70436 0xa7c37b86d3127a 0xeac022886d0556 0x1fec20a843b1116))) (q (q (w 0x1bbc00e86e712b6 0x12c610d814d0df2 0x22a6068835f1151 0x1fec20a814f0871) (w 0x74373821b12b6 0xffc49448db8dde 0x1a443488890d2e 0xa7c17f82b1060e)) (q (w 0x236c20780450876 0x86c4ad87fb082a 0x4f4377801d0dce 0x105421d88890d2e) (w 0x74373895b0ff6 0x103c25886790dde 0xe4a33cc21b11b6 0x3441af83f71032)))) (q (q (q (w 0xac4133827d0dd2 0x1fec20a8305060e 0x1bbc00e86e712b6 0x206634b821b008a) (w 0x1401583650745 0x1ba213ec27d0112 0x1fec20a827d11ae 0x74373821b12b6)) (q (w 0x1a5c40c80690dde 0x19e409d84330292 0x236c1ff840f008a 0x1782022c4b10436) (w 0x7c13685250196 0xd7c4878515071e 0xf541f386e90d2e 0x1acc37286ed0756))) (q (q (w 0x10d41ff86688197 0x191c15f82b70196 0x1f1c33587d70c0a 0x256c3fd84150882) (w 0x13a437886ef0436 0x11426f84e50de6 0x32e37c801d0dce 0x147c16d86b50fad)) (q (w 0x191c26f86f50882 0x1bdc45888090cd6 0x1bcc27486f10196 0x1be400e86e709ca) (w 0xa7c369401d808a 0x32e0ff822c808b 0x1bac10dc5650df1 0x9f6249867684db))))))) (q (q (q (q (q (q (w 0x158c37a85610dee 0x180c48442b7803a 0x65c37486f30886 0xf8c43683d507be) (w 0x141c26085450756 0x9b437386ef056e 0x158437b85630dea 0x180c37942b7803a)) (q (w 0x21b41ea84d30dd2 0x158c37a86ef0756 0xb6e26085610dee 0x92a15bc2b70df1) (w 0xadc28283a3829e 0x1be42b186f504da 0xf7c2a24433803a 0x10cc00e85610dee))) (q (q (w 0x158c37a82b7107e 0x7413686ef0df2 0x10ce0678894856f 0x11042a4854b1145) (w 0xf54374835f0c06 0xae42b086f70756 0x136c37886f302fa 0x742b186f509ba)) (q (w 0x7413686e70df2 0xe0c48c44b1856e 0x20fc27f83df0a7e 0x158c2b086f50dee) (w 0x91227fc01d0dde 0x13fc37c454b8b0a 0x7413682b70962 0x9941738506856f)))) (q (q (q (w 0x86e10d801c8963 0xb7c17388eb0515 0x21b41ea814f0872 0x137c2b086f70dde) (w 0x742b186f5066e 0x5f410d86eb056e 0xadc2b186f5066e 0x86c375801d0df2)) (q (w 0xa2e195886c8437 0x1bc215bc5630df1 0x65c16d8443129e 0x10b4373827d0a0e) (w 0x1bd41ef86ef10da 0x15741368413056e 0x9f637c801d0436 0xb6e37b85610df1))) (q (q (w 0x9b213ec01d04fa 0x86c00e827d082a 0x9b615b801c8437 0x86c0a789230879) (w 0x1594375826d0dea 0xe0c297426d803a 0x1514136827d8a86 0x7416d821b0df2)) (q (w 0x10942be8616803b 0x15041c0852e8437 0xaac0d2849a84db 0xc405d8160856f) (w 0x1204241891085b7 0x43c08985788907 0x44408a857689ff 0x103c20682648afb))))) (q (q (q (q (w 0x1ae2334c4350c07 0x19de383800d0016 0x19e601681db11ed 0xc2233bc0070ced) (w 0x6440f146b3810e 0x11c2fa46418c82 0x1b9601a81e28d6b 0x21b20e1c1c303c5)) (q (w 0x157a375c3df032e 0xfda257c50b095e 0xb8416546098c12 0x19da165c4bf0972) (w 0x181448646778e0e 0x28c0d180288ddb 0x6840c840298142 0x19e03381288147))) (q (q (w 0xc020c8c0b30359 0x75a041c2830106 0x189428a428382e6 0xa0e2e082828c4b) (w 0xb6e1d082db074d 0x16de43081b30b6d 0xc1a0b2c0b902c9 0x1ef418346ef906a)) (q (w 0x1bce26485508de3 0x78a37bc1890461 0x63237cc16302c2 0x63623584730342) (w 0x11ca3dec20b0441 0xa040c647d78502 0x20d6108822e9033 0x146244ac1e70cf9)))) (q (q (q (w 0x20b43b645198416 0x235e22284ba9147 0x169e12685a704ed 0x1d8a46dc5c103a5) (w 0x2386229845505de 0xa0443186f11139 0xddc1cb87be8de3 0xb40178472872f)) (q (w 0x23de297854091d7 0x904065c1730195 0x24262e0858503a6 0xccc36d82a1060d) (w 0x10343fd42a189be 0x10e2494c43b0667 0x20bc15a493b9072 0x24f62208516856b))) (q (q (w 0x24fe25c82e1097d 0x253e03e806f0cfd 0x13f24a9c26f05f5 0x1f441549578632) (w 0x256e06e838e92b3 0x12e24aec31505f1 0x16a226cc93f09b2 0x139c0dd48499092)) (q (w 0x6dc2bb85b28377 0x24fe0f48006836f 0x1c7400580070d79 0x58c0b081dc92bf) (w 0x257a4b0c00b000e 0x344b0495f801a 0x258e27081dc92c3 0x142428682e51079)))))) (q (q (q (q (q (w 0x20f6499828685cb 0x110a4b2c26708e5 0x11be238846f09c6 0x259e18b83270e7d) (w 0xbda4b4c0bd0421 0xae417c496b8572 0x25be271847092db 0x1c224b8c51f0d21)) (q (w 0xeac21b49738882 0xd14132497587fe 0xc40f0433f867e 0x5942ae89778056) (w 0x125a4bcc231045a 0x25ee2a085430556 0xe0412d84970a89 0x154224bc97b0a5e))) (q (q (w 0x9641a8497b8ac6 0xc54213434f869e 0x13e623b84f886a3 0x121e12d883f090d) (w 0x142242ac4dd10a9 0x12624bec48509ba 0x25fe285850f09ba 0xfea4c0c6470a35)) (q (w 0x189422f49838572 0x24e400282888c4b 0x130c490428986ca 0x1fb40eb49218ac6) (w 0xc042ae8302930b 0xc0e26f850c8603 0x208c3b085690f09 0x11043da85569047)))) (q (q (q (w 0x1c941de869a8f6b 0x1c3c1de8698930f 0xc01a82da9313 0x2636153849a9317) (w 0x263e1da83bd0d45 0x263c35783b70ebd 0x1d141e486a0931f 0x264e0f4824a9323)) (q (w 0x265612d825f0699 0x1d424cbc35f07f9 0x1dfa4c7c98f1322 0x25a411749918572) (w 0xedc3554969874a 0x2c0b049998eb6 0x15602a81dc9337 0x8424cec37b06c9))) (q (q (w 0x8c411680b98172 0xe40718108933f 0x15602a81e09343 0x268e12c88890fd5) (w 0x269619b8347129d 0xb942a083810569 0x192428d42b58a8a 0x782324c35f121a)) (q (w 0xa824d3c1a50342 0x124c17242a184b2 0xeac2a2898e85cb 0xd4151803c9353) (w 0x19da4d5c3a70212 0x7d433b49ad83ee 0x10e41e687fa935f 0x26ce434843a9363))))) (q (q (q (q (w 0x22b2431c41710c5 0x105c47449b582a2 0x21862b1886091d3 0x19b2041c4170105) (w 0x158c42d466d801a 0x1f5e27487d690b7 0x199243ec2a510f9 0x15ac1a84665882e)) (q (w 0x93e12782c086a3 0x1902160c4db0dd5 0x105c378464189da 0x6de0ad81b68dd7) (w 0x1e82378c4e91031 0x15843d547a18ace 0x65e26d81968f57 0x12ba40cc44f1221))) (q (q (w 0x113424144af89b6 0x11f6226847c8907 0x23a04ac0f10129 0x1baa046c08d0006) (w 0xe541cb408f89d2 0xe562b185b681e3 0x1fa1cbc567099d 0x257a03fc5730b16)) (q (w 0x110423044cf8e3a 0xd423480a28ae7 0x1d0c18b86908b17 0x1bae13784628b6f) (w 0x237a25ac4b503bd 0x257e130891188ae 0x140c749b788a6 0x14220c7c99f0422)))) (q (q (q (w 0x1de24dcc45508ae 0x8aa4ddc74304de 0x16002802b0422 0x8ae23689330935) (w 0x16262c485d1047d 0x17463bc84770f09 0x267a499c5210bd5 0x1740de49bd830a)) (q (w 0x267a25cc4b9096e 0x151c2af49bf833e 0x1a0c18c87349383 0x1dcc23b877c9387) (w 0x2c00686f8938b 0x179a37cc1e9127e 0x7a449f800b001a 0x2c00685ec927f))) (q (q (w 0x11ca4e3c76d000e 0xae4255483d907a 0x9b613685449393 0x14524e5c0e5045d) (w 0x103c43449cd86be 0x23de0d288f6939f 0x27463b6851f0ee1 0x342f6851f0fe5)) (q (w 0x17b64e880070016 0x1c005800d02cd 0x340b049d388a6 0x14ba4ebc00b13ab) (w 0x147c3c1437b86f6 0x26264c4870093b3 0x20524edc4770a71 0xfd428d481589da))))))))) (q (q (q (q (q (q (q (q (w 0x277e275855e93bb 0x109a4f0c0cd0af1 0xef448649e3864e 0x16016800493cb) (w 0xa9615382a50a89 0x12fa0c3c18703c5 0x39c11744bf89ce 0x27a60c4822c93cf)) (q (w 0x9b2479c56111e5 0x68c1c849eb8926 0x27b60a9824b086e 0x206424183b90a6d) (w 0x54c12543b98ac2 0x1f1c2fd82fc93df 0x2c006869493e3 0x1a5635380070d4e))) (q (q (w 0x3400580070c25 0x16943e849f38ece 0x58a4fbc07113eb 0x1b0a0b1c00d000e) (w 0x1ce4006800b000e 0x145c32281d28d87 0x27e615c87348c8b 0x12144fdc4dd126d)) (q (w 0x21be43788ba93fb 0x1a8606e80cf0d41 0x27fe37d81b30e15 0x1b22500c5690f59) (w 0x280e005800d000e 0x1c5a4c5c55b1315 0x1c02502c69b01a2 0x281e350869901a2)))) (q (q (q (w 0x282609e813f0d05 0x280a505c00b001d 0x1c2f347578eae 0x280e3b1800b001a) (w 0xbe2506c1790f79 0x16a23f6c1d50fda 0x5043e848db91b6 0x1f1c2c18a0f80de)) (q (w 0x284e26e846c9423 0x155a50ac33b0605 0x85c0b54a178ac6 0x20a250cc4510332) (w 0x1f4296482980fa 0x14661af85189437 0x10944a6c51d1299 0x115429f4a1d8aa6))) (q (q (w 0xae43b9445988b2 0x14fe17d82f904de 0x1b362b183190d99 0x45c50fc06f0269) (w 0x14e63db85389443 0x1e823dbc51f0aa1 0xf144554a238a3e 0x1ede26187b69157)) (q (w 0x109a512c62f094d 0x21c0ef4a27880a 0x28ae475883c9453 0x1502516c1130ad9) (w 0xf9c2a14a2f890a 0x28ce063882a9463 0x28d62618a25142d 0x11822a5c54b0b51))))) (q (q (q (q (w 0x11d441b447d88fa 0x105419c843a906f 0x28e608b88b4946f 0x28ee1d583ff0879) (w 0x10ec21b840d067d 0x28fe4458889147b 0x89a520c20b1471 0x157a521c0c702e6)) (q (w 0x51c1254a4589c2 0x1e644f78a06948f 0x1d143a7858303e2 0x90c2b285630bb2) (w 0x1b1251cc1171472 0x292e5238a4983d2 0x1c5c380820b1471 0x9143f881389473))) (q (q (w 0x4ec524824a8fe3 0x160450b4a399472 0x158c1938a269493 0x293606c856c944f) (w 0x250a527c32b1111 0x29462b28117080a 0x10da529c02d0145 0x13ea52ac94507be)) (q (w 0x82c45a4a57864e 0x296e19a879894b3 0x204a52ec4250c3a 0x1d4a52fc59d0ba6) (w 0x17644094a399472 0x298606c81368bb3 0x20844be84dd0569 0x1d2e3a587490e9e)))) (q (q (q (w 0x992410c4050aa9 0x20be285882f05ce 0x28b24bec1fb1429 0x15945204a15821e) (w 0x1c5c3a987010e8a 0x293606a8a4c945b 0x6c40bb81750411 0x21b451b42098356)) (q (w 0x105427281550f36 0x1f403787330d02 0x2122531c74900d2 0x299610587530ac2) (w 0x7640f281790e95 0x1c042eb87f903aa 0x28dc49d83048e97 0x105426f82a102aa))) (q (q (w 0x298c4d287330d02 0x1d2c034807d00de 0x1d243a78117048e 0x2122150c7010416) (w 0x29943a882a10ac6 0xa86380820b0ea6 0x1d263a985611481 0x14ba3a5c4150fc1)) (q (w 0xf9c0828a31070a 0x4d40638a070276 0x82c08b865d0272 0x1c043a4875114c6) (w 0x1ba415081b30e9a 0xa8651c8717145a 0x154a1c2c40511e5 0x6cc424452f880a)))))) (q (q (q (q (q (w 0x1c0646085a88dd3 0x103c3fd886d0875 0x103c4364749881a 0x5c23f0c4390876) (w 0x148c28b45ab8b56 0x5ae310816b02e2 0x239a291c1e503ad 0xdfc4174849868e)) (q (w 0x23062d28138905f 0x902473c3370a19 0x25dc0b2493b8366 0x62437b822d00aa) (w 0x28b62208a3492ef 0x16a202ac05512f1 0x18dc268497994b6 0x22c431684aa8c6f))) (q (q (w 0x267a51cc441146b 0x25d43d04a5b8302 0x1f43e8497591e6 0x2996436843694c7) (w 0x299e206883f0fc1 0x1422092c1250215 0x7d436242b5856a 0x10143c245098496)) (q (w 0x29ae18b87b094d3 0x93a536c4050849 0xed430d4a6f8096 0x4dc3e481d894e3) (w 0x29ce20485ea8f93 0x18542ce88091439 0x78400e4a1d8b36 0x7940348173039e)))) (q (q (q (w 0x29d6249850c839f 0x210a53bc3ab1219 0x124c15a484384de 0xc5434642b583ee) (w 0x8c24b3c9670cfe 0x1be44b04a798342 0x29f62b1875c94f7 0x143235fc4050d7d)) (q (w 0x29fe19d849303f2 0x58a540c07d026d 0x5e440241638016 0x18141f8838e9507) (w 0x2a163e3888d11ea 0x8b2543c3150f61 0x2a26003800b02c2 0x1a42545c4050f05))) (q (q (w 0xc5c30f4a8d880a 0xa0c1184a8f8cf6 0x5e44c289528507 0x204c2ea8518930b) (w 0x16a406382828bab 0x6cc45b42839056 0xa0e03782829523 0x14da549c1b30a95)) (q (w 0x178254ac451089a 0xb441fd4a978222 0x100c45887ad102e 0x1c0068a0a9533) (w 0x2a6e0d2826c9417 0x1bea54ec61b0e21 0x19b45444a9f822e 0x1c9c53887249513))))) (q (q (q (q (w 0x2136426877c94e3 0x37a550c2d114dd 0x200c0ec40df8b26 0x200e24184fc8b27) (w 0x4e22e3c5c7044d 0x1f1c2c188b50f9e 0x90406581d88f9f 0xbf421f89648197)) (q (w 0x1cd42ae89f90956 0xfec21783f893f3 0x28ae2ae8a2a885f 0xb2e2ae855b0595) (w 0x17a2551c1b31391 0x17a60058007001a 0x2a96105835f0a35 0x1ba2553c4050efd))) (q (q (w 0x156c25c4aa98416 0x147c2d844b98aba 0x5cc29180a49557 0x63423988eb004e) (w 0x5cc4b240278aba 0x45415f83fc831b 0x148e105893a857f 0x24ea4b2c1790ae5)) (q (w 0xae425586310b0a 0x1c2c50687728c63 0x6b42554a0d8e42 0x1c9400f847f0572) (w 0x83410187150e36 0x1ef41128461049a 0x15fc0bc87b50442 0x22c4316866b0c4e)))) (q (q (q (w 0x2a8c37f447f8882 0x18b4220847f0df6 0x148c384447f9162 0x15fc506847f0e3e) (w 0x11fe45885d30cd6 0x2a0c220807d0e79 0x291c23a81e508c2 0x19ac31384190fbe)) (q (w 0x11044e447bd82f2 0x1bfc38581b3141b 0x18b43de8aa38df6 0x2aa43b947bd9162) (w 0x1dfa556c71f0e12 0x12aa49ac77d126a 0x6cc10588b713ba 0x22c4316866b0c8e))) (q (q (w 0x12ac0c8851693bb 0x8d42998405085e 0x1c9439382730572 0x191c4ee87150d76) (w 0x934458862d102e 0x67422687b50526 0x19ac313844108c2 0x18b4551893502f2)) (q (w 0x2ab43de847f1162 0x277438c4191803a 0x1d6c38187590882 0x18c20c8c01d0322) (w 0x113610581b30882 0x1d0c3bf87110e4e 0x1c6223fc5650ef2 0x1d6c3818759089a))))))) (q (q (q (q (q (q (w 0x740c8847f0e6a 0x1c2c52087208323 0x11fe291801c889b 0xc5c0a380270cf9) (w 0xbf417c82670616 0x1c5400e82b900fa 0x170445885d308fe 0x9e2ab85f90b52)) (q (w 0x1bfc38882b90a99 0x205c22680270df6 0x9e0c884431162 0x51c12581f5099d) (w 0x174c2918718889b 0x1c0c00e875b1162 0x206c3ef4027804e 0x64422d84191046))) (q (q (w 0x9e013856b0aca 0x18bc0ec817313f1 0x24ec2eb87f90bf2 0x82c0d9873500fa) (w 0x9c3ad87030e32 0x1c92013c191003a 0x64638f872313b6 0x92c0d2819f08d9)) (q (w 0x50433e447f8aba 0x153606e86fe8a67 0x175e2b585650f05 0x18c638a87d30e79) (w 0x1ef639181b30ef5 0x11d422e84710ee5 0x1ef427d84fd0946 0x5cc17c82fb04ce)))) (q (q (q (w 0x17e40eb863103aa 0x16a42ab863b0b82 0x1c9a22ec55d0b0e 0xd2c36d46318fa2) (w 0x1b6e12e826108aa 0x2a22321c64310c1 0x54446847bd801a 0x1ef42ae86da90c3)) (q (w 0x9c52381f710c2 0x242418a86428db7 0x27cc36f81b30ed2 0x22b422687bd0d86) (w 0x190e0a8824b03ca 0x7249ac07d0e29 0x190e36d80270c86 0x92c0f2894f08b9))) (q (q (w 0x259c2eb801d028e 0x7f40cf823088bb 0x6cc06549db8496 0x16843fc859d0ba6) (w 0x168644a87228197 0x117636d864308b9 0x190e39f81e70cfd 0x1b6e12581f70ead)) (q (w 0x158c2d44895828e 0x7940d987611212 0x1d743ad8719148e 0x117400e8027112a) (w 0x117622b84b8804f 0x3400589fb0bcd 0x115c2818a83000e 0x274c36f84b90aca))))) (q (q (q (q (w 0x7dc0f2801d0cee 0x74430894f0496 0x92c0fb8757004e 0x136422b81628a07) (w 0x15742ad89d30972 0x1c345418774912b 0x25bc25e84c109f6 0x75415882670352)) (q (w 0x17042c082f905f6 0x1f1c2d485570bf6 0x259c4a7855d0ab6 0x225445681a5033e) (w 0x7412581e5004e 0x1bfa44ac5030bae 0x175c44a87151482 0x158c52048958a06))) (q (q (w 0x1c0c38c87610eba 0x140e0a38503112a 0x156c165895f02c5 0x19b2165c9d30aba) (w 0x106222ec9d308ba 0x9c281845d1396 0x8c40cf8a46804f 0x140c013841901ca)) (q (w 0x11764df824a804f 0x6cc03781170fe1 0x1c0c38c868301ba 0x159455445038eb6) (w 0x19dc36f84cf13e6 0x291c0fd8503003a 0x9c20b82a1003a 0x133c55489f28a07)))) (q (q (q (w 0x152a3f8c5d70cee 0x1d840d981170ac6 0x1fc43ad87190eba 0x2082281c01d0a06) (w 0x159426085870cbe 0x140c4e986df0972 0x50453845038eae 0x7dc52347f18cfa)) (q (w 0x175c35f87829043 0x242635f8690912b 0x24240a083270f61 0x151428e83ab112a) (w 0x51c12581a50a82 0x225641085d7136a 0x283c34789711211 0xa843e385830fe2))) (q (q (w 0x105c41088950bae 0x140c4da801d004e 0x160c3ce81388fe3 0x7dc3ae85630f8e) (w 0x1a0c06e806f148e 0x1fc438187450ec2 0x105c00e8503136a 0x274435f4027804e)) (q (w 0x9c36f87bd105a 0x1fc60a08a508a07 0x9c281814708b9 0x92c0fb87bc8a07) (w 0x15a42eb88a3028e 0x4e2281c0270a06 0x1bc06381ff0cba 0x67c3418231045a)))))) (q (q (q (q (q (w 0x1c6408b8757136a 0x140c01381470496 0x3445424027803a 0x1da42f44503876e) (w 0x1a7c1e487408bd3 0x225608b87248cbb 0x19ca484c3c90e49 0x197418b868f0792)) (q (w 0x282a4afc425084e 0x288434049cb8d0e 0x27e620b871493bb 0x27ee36184170d89) (w 0x19f24fcc9f90e2d 0x1e12505c13700de 0x1a6a507c6b10792 0x105c2db49099212))) (q (q (w 0x10a421284050ea6 0x221c3394a418f5e 0x282a523c1171442 0x28161c38a47140a) (w 0x1e14505c0d113c9 0x109420286b1148f 0x167c2cd86010c2a 0x72c0138a41140a)) (q (w 0x10144af4a418836 0x263c50784170f5e 0x106c0e580271482 0x28144ee89f89483) (w 0x109420285b693bb 0x220454545b78852 0x283a4fcc425151a 0x1d4a4afc95f080a)))) (q (q (q (w 0x16da502c6b1076e 0x20b43de495f92be 0x27cc06587d094e3 0x1b0c22b807d0972) (w 0x72c3de89d3099e 0x133c06889788197 0x32c20b86c50d2a 0x32e20d81cb004e)) (q (w 0x9c065813f0d29 0x29d2065c41b0396 0x52c12544b983ee 0x12e2542c1f514eb) (w 0x157421489f90616 0x27e60d0826c8973 0xe6c53c4a898462 0x18c21cdc5430a82))) (q (q (w 0x185c19a88090a5e 0x27dc3a1452f8c3a 0x109c2028a8d0e4e 0xeac2a2849312ce) (w 0xe6c28e852f0b6e 0x106c542894f0832 0x32c5428a410196 0x28142028a1c8737)) (q (w 0x27742cd86150972 0xbb420d81cb004e 0x291c3a94493882e 0x185421284050d62) (w 0x27742cf859b0c02 0xbb420b8493131e 0x72c0138a850736 0x19ca1cdc0cb0836))))) (q (q (q (q (w 0x2a14249c141027e 0x72c01380cb0736 0xa9442a40cb8836 0xe042a783e90982) (w 0x121451785450a3a 0xe062028a5c854b 0x3d21cdc8a30cd9 0xc2c335882b0c02)) (q (w 0xe0438a40f58f62 0x12e6242826c87d3 0x217a297c13f0a05 0xd611883a9006a) (w 0x283a284c14b0a11 0x257a2a0c90914a2 0xfa22a7c94f0f4e 0x1c9a1f4c7430cba))) (q (q (w 0x45c33e45b7822e 0x185e09b813300de 0xc5423482ff0e65 0xa94212874f1352) (w 0x182c40486150562 0x1014185859d0b36 0x1d4c38b8a510f32 0x20b44cd42a58836)) (q (w 0x32c27182a513ce 0x8b4297813f01de 0x9b2152c1cb118e 0x231c065855f08ce) (w 0xa942a3822d0396 0x2e4063822d0062 0x1c5c4c78380854b 0x153a17fc41b0ea6)))) (q (q (q (w 0xe0609f80ef1282 0xc2c09b85410f49 0xb2443187f700d2 0x79453a446782c2) (w 0x119c2a783e91052 0x72c11688c702e6 0xa9417f80e901ce 0x3bc09f852f018e)) (q (w 0x266c4ac873881d3 0x14bc09f86c501ce 0x1b3a073c031018e 0x231c07382a58a8e) (w 0x3a406581cb045a 0x12e40c740b98172 0x8bc298839a81cf 0x1bc3e8872281d3))) (q (q (w 0x10942148a8d064e 0x8c217fc5a50f5e 0x263c30d43e98172 0x19b2233c41b0ea6) (w 0xe943ed83ed04c6 0x8bc10880bd0752 0x119c065841b0396 0x4fc29780b901d2)) (q (w 0x1dfa05cc3e901de 0x1b8a074c7270366 0x246c3dc43e98592 0x116c14088e110e2) (w 0x1a04535873287db 0x31c41a849f006a 0x14bc09f80cb0702 0x6841368a85137a)))))))) (q (q (q (q (q (q (q (w 0xc0a01ac0b9133e 0x267c0d0803511b2 0xd605c81f7027e 0xd409f8a8505fd) (w 0x31c4b440358172 0x1514347806f1056 0xeac4cf81a11352 0x2e401a83c9150a)) (q (w 0x4fc07780cb0836 0x17a454386c2806b 0x68614083a68173 0xbfe005800713a9) (w 0x2412181c5871075 0x45c49a4381822e 0x127e09b813308cf 0x1efa25cc4770605))) (q (q (w 0x1b4a2a0c28109d2 0x137c3fb897f05c2 0xe7443f42e18502 0x2a1434a454f8066) (w 0x19760a089ca8b4b 0x271c36f84050435 0x1b3e40184fa8437 0x1b14072c0e51355)) (q (w 0x51c4cf89c7076a 0xe144e346e38756 0xe164de8a710dbe 0xd434d8a110ce5) (w 0x27ac07388c68ea7 0x20b424b899e81cf 0xe140e580e70f4b 0x1974371821a81cf)))) (q (q (q (w 0x32c0a3824b03ee 0x7f2065c0e70ea6 0x1d4c0a380e788ba 0x1692065c1cb0196) (w 0x231a01ac0cb006a 0x544456818f831e 0x32c1c281cb006a 0x1a3426184f8806b)) (q (w 0x24f2065c6910d16 0x1dca10dc77b13b2 0xe163ba87790f6e 0x11763478a570f01) (w 0x2862371c9990e99 0x974243475382b2 0x1e9e3b1893e890f 0x29fa3cdc4e50f35))) (q (q (w 0x9840cb47af89be 0x1f6e2758976832f 0x15227cc56709f1 0x105c2a040558aba) (w 0x102e0ad840a8a83 0x28fa104c15d0411 0x113c31b4803828a 0x18de20a8748889f)) (q (w 0x125a35fc5650d7d 0x105c1f64497905a 0x1b3e2b086ce87db 0x22aa3a4c25d1345) (w 0x26e441745698ad2 0xad60b782b49053 0x86e3c0821b0ee9 0x1dd618388310611))))) (q (q (q (q (w 0x1844417c5850485 0x20c6261875a8c23 0x20d640b884511fd 0x1a8a41dc5791265) (w 0x4ec41580d1028e 0x52c01a868300de 0x21560a780350e8a 0x13e2160c2c11249)) (q (w 0xfaa3e0c4c30f82 0x1c5a1f5c43b11ca 0xc2c367485f930e 0x21540e580e68d9f) (w 0x1804505869490e3 0x22b436289c70cd6 0xee2455c85510e2 0x22d43ab8205032a))) (q (q (w 0x23cc08b8551080e 0x1d843ae87190a3e 0x1cac3af86c70e8a 0x6562c3865f0ca6) (w 0x1cb410286cf0871 0x22d41ff84070d96 0x1b7c08b88f31006 0x161c31d85e9099e)) (q (w 0xee43b688028773 0x6540f28871115a 0xd445588550496 0xee6444843a832b) (w 0xf8621b83e11289 0xac428084bb13e5 0xff421c84a10352 0xffc26085b10a96)))) (q (q (q (w 0x23cc2a8835f022e 0x133c36f85ed13a6 0x205c2c3865f0d8a 0x92c01a86db1162) (w 0x271c42a81950fd2 0x6560ca88550fd2 0x12ee1258a9b14e1 0xfaa0cac19510aa)) (q (w 0x13e2022c43b008a 0xc644a943eb8986 0x11643d80448a03 0x20f21cac3190729) (w 0x1c005800d02c2 0x296c00e416193a6 0x13ac11546cf832a 0x288c3ac472b8312))) (q (q (w 0x1c623b6c7610eba 0x83a38bc717076a 0x147c35840018002 0x34427680f4841f) (w 0x263c3ab86950172 0x7409d81470d8a 0x2e60a786cf032a 0x13844dc8a5b12c1)) (q (w 0x65400e824901eb 0x114c40840b98172 0x1e9a124c1e90e56 0x17a44e385ed0f42) (w 0x1b3e12481e9131e 0x17b43d383b50f41 0x292c2f48757138e 0x92c0f482490d9e)))))) (q (q (q (q (q (w 0x1b3e05c8195003a 0x20343d385ed12e9 0x9240f486cf0bd2 0x271c05c8195003a) (w 0x92c0ca801d03d2 0x7c412546cf8172 0x1b3c42ac01d1023 0x270a05cc1950172)) (q (w 0xc9c13382af0eea 0x11dc27e84630616 0x1ec40a587b2832b 0x271a193c13b0eb2) (w 0x17a2367c24b03d2 0x1d6a3bac24b03d2 0x1d643af87610f82 0xa0c34747b38eba))) (q (q (w 0x21c614186888f83 0x1f0443882830195 0x1ecc0aa85870c76 0x8b2065c13b006a) (w 0x1edc3ad47b391da 0x1a2a3dbc75d0ec2 0x79c348897111e2 0x1bc519822e8f83)) (q (w 0x1f0410d868d03fe 0x4ec01a87b702aa 0x21142c3865f0196 0x79c34747b79162) (w 0x1edc3af878102aa 0x14e2065c0350196 0x1d7c3b0851f0f26 0x4f434745398eba)))) (q (q (q (w 0x27cc1f585e88f27 0xfae0f481e50f4e 0x723d3c267120d 0x63a065c24b0196) (w 0x32c3dbc99f033e 0x17a452483ea8197 0xfae0f481cb101a 0x32a193c795064d)) (q (w 0x151c40a43eb87d6 0x18ec22e87410ebe 0x1a3c2c384c30d9a 0xfac3c287810efa) (w 0xfae06581e503de 0x8a405e88d308c5 0x2f64cf821102e6 0xbcc14785290b4d))) (q (q (w 0x216c490855105ae 0x112c4f9801b0986 0x60423084631056 0x8bc11680c702e6) (w 0x197c1c38477017a 0x84633586270b0e 0x8b41b5817308f9 0x11040ff82050b62)) (q (w 0x23cc2a884c70992 0x27643bd821b0e46 0xe1410886d50e5e 0x19ac32f88450c4e) (w 0x1eca108c5871162 0x11043358627017a 0x1e0c3bf87790ba2 0x11ec23c87f4817b))))) (q (q (q (q (w 0x6bc4cf817308c2 0x129c293852505a6 0x18a431785510aaa 0x285c26184410cbe) (w 0x1ddc392877d0b0e 0x1b64398876b0f02 0x92c09d80bd0422 0x2f61f580b90196)) (q (w 0x23ca065c14f064d 0xf243d0421187fe 0x7452d85ed0d2a 0x20644bd421b806a) (w 0x8f411d83cb0786 0x14e4351876d0a3e 0x197c3c4878b0436 0x32c2c3862908ee))) (q (q (w 0x32e0a78147142e 0xffc02084370329 0x1a1c07285810c52 0xeac50b88f304ba) (w 0x139c24a87a10df2 0x5cc0ed85ed1406 0x7943db81ef03d2 0x2f4065824b133e)) (q (w 0x1e5c30d40418172 0x4ec0a781470eba 0x92c3ba87b6817b 0x1d82020c041017a) (w 0x1e0c0a781470436 0x7a436f40bd8ef2 0x10405e824b0f6e 0x1d7c513868e8083)))) (q (q (q (w 0x2f609d814f0296 0x2f436787b70495 0x1e143c085870c2a 0x13a41f640418082) (w 0x32e0f38394817b 0x1d7434187870505 0xd409d814f0296 0x1f440340e5803a)) (q (w 0x5cc05e87390b52 0x267c0f289d30f7a 0x10405c89bd0496 0x1f6a072c0e5003a) (w 0x9240ee419583d2 0x1cac4ef84430966 0x1042758189032a 0xeac480404181ca))) (q (q (w 0x52c510868281cb 0x4ec38c85a9066a 0x65600e8035029e 0x1040ca87e9031d) (w 0x269440e894e831f 0x1f3a0edc4dd00d2 0x7ec414421b822e 0x26940ed843b0872)) (q (w 0x86c26741db89ba 0x26f401a875703b6 0x2e4020818f032a 0x13844e040b9803a) (w 0x6564dc8960831f 0x10405c81f101e9 0x2e638b87248083 0xc2c12581e50f85))))))) (q (q (q (q (q (q (w 0x76e0a0888081eb 0x110413383550c49 0x8ee27683088437 0xff211ec047132d) (w 0x57c28d40b18162 0x1742f9424982ba 0xa0e26f830884bb 0xc1a169c2b11179)) (q (w 0x115c28342f380ae 0x59c3eb432788aa 0x59e14085c305b6 0x21a21c2c2c310d1) (w 0xe143fb886709a6 0xe16272885907a6 0x1a7a065c0730195 0x67c1724395877a))) (q (q (w 0xb964fe84851426 0xe821c1c383117d 0x15843c143c3853a 0x260c3a143cb8ace) (w 0x158c3c043eb8efe 0xfc2b743ed8ac2 0x282435144578f32 0x1c43ee445d8926)) (q (w 0x11f6229891088f3 0x104612c825b0821 0x23ba249c1790b25 0x2372263c3170fde) (w 0x1f82173c2e305ce 0x21cc12544c9829e 0xf2e1e587848a0f 0x274a293c8310eb9)))) (q (q (q (w 0x226a294c1471326 0x115449b45398572 0x1cfa22ac45302de 0x14e22aac7410ace) (w 0xfb41e54539887e 0x1a240bc867a8797 0x70603081c087db 0x160639a85650e85)) (q (w 0x230a2c9c0cf1501 0x1d822e1c37906fe 0x19f22f6c5d714fa 0x170c14445f380e2) (w 0x215c3a042899186 0x180c4e7891a8b87 0x61e01581868c4b 0x10da343c1df0039))) (q (q (w 0x229c1c7469584fa 0x1b563ff83928d9b 0x1c5e4b18a5303bd 0xbe415c853f0e99) (w 0xd9646683648a7f 0x1b7a2dec5bd03a9 0x1402395c5e90ac6 0x9bc3f1472f80e2)) (q (w 0x1db603881368e63 0x4a23bac7a705f5 0xf1c2f5406180c2 0x6cc3f647818782) (w 0xe0c3fd47898572 0x150c24887ba8707 0x1f417d44918a8a 0xc3420184268f17))))) (q (q (q (q (w 0x16f603785bc861b 0x2d61b580b50bc1 0x2a61b980a90bc1 0x42a0d0c4170341) (w 0x140a1b5c1290f1a 0x79c3c743738ad6 0x1bbe377823a8a07 0xe4a36ac6d50271)) (q (w 0x15fc3008227031a 0x17e44b5418d8aba 0x1e56133878a8f1f 0xff23cbc605121d) (w 0x82c322403f807e 0x82c366464582f2 0x1e9e03e801c8d9b 0x1ece08b803f0fa1))) (q (q (w 0xb7625b82dd11bd 0x12de1af85c30b61 0x105439f843101e9 0x60402a40f588ea) (w 0x235414e846a80ab 0x155421f84b688d7 0x1ede20a84130e66 0x11ac15389170935)) (q (w 0x1054209855d0f6e 0x110425b47b78862 0x155420987330e7a 0x12de20a87b70e76) (w 0x156c25b892705b9 0x11dc18585550aba 0x1d0439f87b70e76 0x12de3db8445082a)))) (q (q (q (w 0x10f23dbc1550495 0xd7c13c47bb8c06 0x10540fa86c284f3 0x170c47e47b78f6e) (w 0x19b23e0c8b10e86 0x140c373822f1326 0xdc4407856d009a 0x1ca439b888f07fa)) (q (w 0xc9418f87390d82 0x31c4ad86ff0cfe 0x183c1c780db01ae 0x20ea1b8c5570ff2) (w 0x1ca439b8371022a 0xc9418f87410d82 0xe3c06d80d70cfe 0x5cc4a781d6863f))) (q (q (w 0x13d437b8231003a 0x19543d085370e76 0xc962ab87f90cd6 0x1d041928153063d) (w 0xe3c063895b0dfe 0x1f1c20a84130e66 0x203c1498920863f 0x152a192c56d0bea)) (q (w 0xff42038325009a 0x1ca439b81170ade 0x1c543e3860f0d82 0x52421e8889059e) (w 0xc7c06b80db0e86 0x1ce4337838f071a 0xc7e20a84130e66 0xc7c1d581530879)))))) (q (q (q (q (q (w 0xffc20a87c0863f 0x1cfc34f835f063e 0x12dc2aa84130e66 0x279218fc4150f6e) (w 0xc7c06887c70c0a 0x155420987410e66 0x4ec51d431f882a 0x183c099890d0ade)) (q (w 0xd7c08b85830c0a 0x28ac4d3846c864b 0x192a115c55d0456 0xdc608b851b105e) (w 0x15121c6c5630e85 0x1f1c192842d01ea 0x104c3998715063e 0x232c51840f5882a))) (q (q (w 0x344117869f03fe 0x19ac07a8647018e 0x104c399835f063e 0x105439f838d082a) (w 0x3741c680f4863f 0x1ccc39f831f0dfe 0xe4a07ac4150826 0x16b4458431f8c0a)) (q (w 0xff415f8a96864b 0x9a440b8409080e 0x195c458889104e2 0x53c4c942bf8572) (w 0xd7c15f438d8f7a 0x1cb423e876708db 0x112613084490d96 0x55c2f285dd08d9)))) (q (q (q (w 0x2c00384d90c26 0x11240b1c163001a 0x274c362855d0ab6 0x1b12236c5e90ac6) (w 0x17a42b189d302c6 0x1b142b1844902c7 0x112c2d844498bd2 0x57c255447d88a2)) (q (w 0x93415f44b782b6 0x12dc1af865708fa 0xafe15c88b10c5a 0xff409c82f50725) (w 0x11f6133846e85eb 0x53c12589bf0d89 0xcec26f850a896f 0x1a040a0874489eb))) (q (q (w 0x12dc15045038a12 0x180c1f044b78a06 0x137428643e18e92 0x5241f044898912) (w 0x140e11c853a87c3 0xc1a285c5610cc1 0xecc2f5453b8cf2 0x1f9432d4555875a)) (q (w 0x177613788ae8b5b 0xc1c2f2c29f1071 0x7bc125464b860a 0x1f434686f50cab) (w 0x179421d465b80e2 0x3d418283070872 0x1a43b4865b0e7e 0x1cfa2f2c30b029e))))) (q (q (q (q (w 0x1bc03886f509da 0xa2330c1550d1a 0x9941e582e907ce 0xf2a014c769053e) (w 0xa418082df10da 0x13b437a806f0d1a 0x10ec21c80690ed2 0xa62ae866111ca)) (q (w 0x1984014865b0e7d 0xf2a014c30b0bca 0xf2a14fc7690fc2 0x157414f42df87aa) (w 0xa7a174c75d0616 0xa4454429f882a 0x2a142f440298756 0xa428381628bcb))) (q (q (w 0xe1c14f873f027a 0x179434687830ab6 0xf2c18587690fc2 0xf9c283846c8053) (w 0x1f843c180290d5a 0x1cfc3b483870796 0x10ea014c30b053e 0x1d3a0b1c41305be)) (q (w 0xc2c17481630052 0xa63ae814f0eba 0x1c8a0b1c3e312a9 0x374113429f822e) (w 0xba610588b685bf 0xf8e33982390d1d 0x250a236c5630f8d 0xb4e08b860b05a6)))) (q (q (q (w 0xd222f2c0cf12f1 0x123c15743499132 0x123e20a8026855f 0x1d0a32dc151014d) (w 0xb72330c76112ba 0x19b62ae855b0c7e 0x180c445814d14c9 0xd9642083648cdf)) (q (w 0x1a064b389c30eb9 0x1b062ae81f11371 0x19c202ac1e900a9 0x105c3a8898f110a) (w 0x1abc08b84c70e82 0x4ec0a581470d1e 0x208c39284050d9e 0x274435f44c78f0a))) (q (q (w 0x1b7c09d89930f7a 0x1afe00e813b1326 0x223418a83b513f5 0x1ef436087691402) (w 0x208c52d86df080a 0x131e00e84c70d7e 0x1d1235fc8230f8d 0x4ec1c046c1882e)) (q (w 0x1b1602a87568703 0x14c445180550f79 0x15636281cb098e 0x17b401a83810e31) (w 0x742ae8a89056a 0x15429888a30f7a 0x131c54d824a898f 0x131e29888a30f7a)))))))))) (q (q (q (q (w 0x1e6439a80d10d81 0x22b422e40d194c6 0x9c360c7570276 0x160c35f46c580aa) (w 0x9c35186c501a2 0x15400e84c70e32 0x344411803481a3 0x34602a801d098e)) (q (w 0x1f82263c31905f5 0x1afe37f80f50ff6 0x1e92362c1550ca9 0x1b2e4cf80410312) (w 0x20b4018818513ad 0x27e446346cf8082 0x8a611480410d9e 0x267a367c8ad13ad))) (q (q (w 0xa9424b42298452 0xa9611480410462 0x1b9e125819f03f9 0x8a411886f5829e) (w 0xce447288268e53 0x122c234872902aa 0xa94272849704da 0x1041148231105a)) (q (w 0x14c4456839a84db 0x8a4117814b8296 0x1bc40242a58082 0x1d7415286830f0e) (w 0x8a4118817304da 0x1cd2114c01d006a 0x741148035029e 0x8c636580e70d96)))) (q (q (w 0x8c40aa88ad0d85 0x7401a82290e6a 0x55436742298d96 0x8b41178031105a) (w 0xf2c0a582290bda 0x60437a414b8452 0x52c11485ed133e 0x8b61e582288303)) (w 0x17a2118c14f0bd9 0x20343ed426d8302 0x152c1cb0f4a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,12282093703),(3,15302197383),(5,15302197387),(6,15302197395),(7,657604719695413264),(14,1425454),(17,130868802688602808906743815),(19,123160269013145),(20,1080934836585889873),(26,100613904670767),(31,157785422118938),(32,136354341511296),(34,41210895662242009811808463268764450968),(42,123160269086895),(48,8117288053044910629003),(51,66498447071047290813808778),(63,1582191371073917348503010435743750),(65,7933036814230610911367),(68,589326561757607511420547760262),(70,113261375783055),(71,8523422700980246069390),(74,673487741355767225429839192078),(81,1049465169229701254),(84,16617236399593237087901235419493253126),(88,1558286154745438227),(90,16617236416925606785221221818539524102),(92,1117015867252219962),(94,9150666051479267893455),(101,37783101309046414865981457),(104,15034212535),(111,118477903405421912725274630),(114,999917324843294803),(115,1080964527561113744),(116,128651182333995),(120,71939498959767378251604110),(122,131956496654414),(146,8154433746070332874888),(161,576517383058546767),(165,1080985968641712206),(171,80273610948643),(176,8781690635958357704872),(177,136904701649097),(178,98416425255046),(179,69823657410009292784877702),(181,67133518578305132504567109716080394274),(182,92918531571846),(184,194620672491619),(190,123709958062288),(191,10847144907794660253702),(192,1080985968641908814),(195,8781474434036232544391),(198,8539466439748039542110470267093014),(199,132506856439983),(200,931005871798895127404382470200),(201,1035927981531652230),(202,1085498363892588712),(203,8892389116998885998797),(208,1040450275608486038),(214,2170465435547780508135207559380998),(218,13872528070708245995576),(219,163425616307353245215308726278),(220,10994736881380184383498),(221,1058442130840731787),(222,11678343306),(223,15704899755),(224,1053937981793116301),(225,8781704117616959930506),(231,130845172359183),(237,1585329197751664657),(254,1080959579356135568),(260,247607957310063223079140941863),(263,83571004842008),(264,14832083065),(268,15532680958410100195348),(269,7785422279210133422183),(276,1080985968641572942),(277,5030631862748276263157399928823974),(278,1117024663882883150),(280,16107446401),(285,8191286724913870004366),(286,1558293301570953227),(292,24830951459),(295,262473514573395310948597170186),(299,14794739153262386675778),(302,8781650092566125043851),(310,1080985968641441870),(315,12027664488512367419398),(316,103375185313602399407554632),(317,12027736550504451858438),(318,16711917784),(321,8892330556458291216526),(322,8523395679932774531207),(324,69521425977624183921295560),(325,9187505493132019638479),(335,16107044891),(336,14362787926),(338,1121528260892942460),(343,69823436013043914066174088),(345,247613398214211335395356065798),(346,136905372844201),(347,1117024664621359281),(350,136903694885065),(351,576529478961520719),(352,75264524660127665414242529),(357,1058468521804365962),(361,39549036082100280704744116900505845782),(365,8191327264457341853834),(366,75566645439072129009721550),(367,1396163716932059174),(368,337600155725599819002295588076814880604328),(370,616566986126455306714852278446),(371,614091105937186065674684440776),(372,576493191587774490),(375,1044962122311327951),(377,71939277558301698507194507),(378,856757880894989669439354650646),(383,15302197415),(384,936862535504150670),(385,576527279736946744),(390,12987084341975443939360),(399,1932092074401251350),(402,70376529477682),(403,132507124932816),(407,1026937277300465809),(409,1026944424931369167),(410,3547423),(415,1026944424327389329),(416,112443752373287389384835154),(420,594278322209923965346723233992),(423,1080987069898670224),(424,12987016787981905813536),(427,247614305056154502556540813318),(434,16711835794),(437,564563830191860011780623401096),(440,53881573171250),(441,508960090045546521),(445,2007251),(448,88520820523067),(449,75264044999739704304345295),(450,5030634339837354449519372133859535),(454,125359426560175),(456,995414275643351176),(458,7600743172038122463310),(459,4103505916690493054526937070523963172245274690),(461,12013863032),(465,1843376),(476,68917073752780512433537177),(481,8191327264458147504329),(485,16644964481),(492,1121521666105204940),(496,1085492869623169177),(497,9150269686871960772624),(500,71939757236698009402744971),(501,12766200854577834328090),(502,8486322008206566809616),(517,247605539200129040543652315146),(520,15034196169),(535,856684733725530249477381898246),(537,2066283061724913541134),(545,1917155),(546,1884387),(547,136355079839911),(548,619042563973481077867021312079),(550,10268844090),(551,307042983687456028022492430370),(554,1071983720276607150),(555,414376249654509590),(556,16711983320),(558,123155504037921),(563,113252851998735),(565,71939646596776410226499790),(566,28723617905),(567,127558852591782),(572,10551974502760118951953),(574,127558852329543),(575,1040455773703184544),(577,2535600816102142132265419658395682),(579,1085496168560730313),(580,1085494517749383337),(582,136904701575337),(583,122609439457433),(584,9187564041576375804108),(585,4722830383870988599310),(586,1117024664621465768),(587,136905305669799),(588,1117020816129196200),(589,1117024664621220008),(591,1288142746280001558),(599,8892389111500186714283),(600,596759038582136555363808968904),(602,75868876889454591134261390),(603,14362001441),(604,4722911480553876947000),(605,16711606432),(607,9224430507025579237546),(611,12322933991431280402446),(612,1121521666642133200),(615,1376314),(616,13429788193594314162220),(618,16108069098),(619,72846562335930364978766032),(620,9224453031623000866986),(634,1085497266461343889),(636,13577348635934797389872),(639,15089733922307694616582),(640,100949475365900790123339790),(641,4722911482202137485337),(643,136903694557344),(644,14362484822),(645,68727597858924),(648,1013428677844304070),(652,1666395639640449079),(657,1414189110826295343),(659,8855491120847081283680),(660,15235145881),(662,157234122375182),(663,70375254450201),(665,79171347234849),(668,13356465095208189386831),(669,589326561757607511421084901543),(671,100953940049993599566864398),(672,69823878775441777262977166),(677,70372703944730),(678,927841584635559959),(679,119310837670039),(682,123314123386405015691821122),(683,3473536),(692,12987052816778052313120),(694,14351864145614343323654),(695,190221686292539),(696,14499438098204019736582),(697,1612347497450889254),(698,14315123789751604543522),(699,14942159955973048975366),(700,15089733908562725388294),(701,15089887040847405711394),(702,1823994135250690054),(703,3449143),(704,123159127793742),(705,3514655),(706,3547451),(707,3383424),(708,247605237042488134778759692312),(709,128106460790951),(713,10551893424772149936153),(715,3514649),(716,3547417),(717,3383583),(720,1080943079298834479),(721,576504186167099418),(722,10201735192),(723,247614002861602096447494873094),(724,3539072),(725,213862125977699),(726,4722848424660461813839),(728,70376529608786),(730,247613398214211335395356139526),(731,1015835),(734,1771099123350495215633),(736,3547439),(737,136353267228750),(738,3187015),(739,16624574905800796888285198),(742,3547447),(744,1117019159747502185),(745,3416379),(746,522465389490659354),(747,16107184225),(748,235299448217626),(749,13872496542762679066649),(750,4722830402015615115286),(751,14647165200672710262850),(752,2028448957264014187361744988487686),(753,14942313105852063088706),(754,576493191587692569),(755,1035908187906162790),(756,16107503728),(757,15052993570294320398402),(758,16107962497),(760,2068998919981883390543564107759622),(761,79170139275279),(762,262466865186225991416331452422),(763,8892357587952868188320),(764,3481935),(765,3514703),(768,3449175),(769,125359426871496),(770,3514711),(772,194069976989770),(773,414371851607998486),(774,3039579),(775,3514715),(776,190769227251738),(777,1053922586415644778),(779,1288108661419540502),(780,3514721),(781,68725987016736),(783,68725986951200),(786,8523422706478811422935),(787,3449191),(788,3481959),(790,3416427),(791,3481963),(792,157238484533262),(795,9187505493132288057504),(796,122408203798455938494070850),(798,71939277558301695017074823),(799,16108069073),(800,69520872399639044158505094),(801,8855364976073895190575),(802,287233222569890881542723854378),(803,3449203),(804,441401147832811542),(805,589328375662908828270603133070),(808,137455128633566),(810,11745362065),(811,4722758341122505392198),(813,7674638252319962136712),(814,92368641204257),(816,100953571006976258510241806),(817,576529479565672540),(818,8781623074816718921863),(819,2842939),(820,8412728729588001800392),(821,3440768),(822,8855495625552797769934),(823,9187505493132355109009),(824,1288077326143455257),(827,12215189558),(828,100067437764751),(832,1080987069696835665),(835,1071953479747092526),(842,1121520017173315744),(848,117657945169943),(857,71939277553795349765021835),(858,262466865186225991416331493382),(860,819735405792378934),(862,80273610948666),(863,5050914271445196625825036705054774),(864,123155503644705),(865,13825802318),(866,15100928145),(868,1008886590141939808),(870,26599578134318276101464086),(873,71939720343210412343918790),(874,3210102802479558344718),(875,1012721393541574235948188811274),(877,132506184843360),(879,1376380),(881,8634085150470546735193),(882,8781546491630270398599),(883,1080959579289026704),(884,576519580135342127),(885,13208337187767973437478),(886,235851150450710),(887,589330189051575189372006416522),(888,69823804979453883109982342),(889,14020102025498824892461),(891,127005875363990),(892,1071982067519447182),(896,576490992228941846),(907,596759038619039029267589882026),(917,16107503745),(919,12322934004626561294353),(920,1540287703248658454),(933,1085491219751624864),(937,1819518574713471015),(939,15033761888),(950,1288072926284922897),(954,827011049595584393299989028878),(960,123314123386405014953541657),(964,32341717509559933328547854),(965,1504246261309030447),(966,125359158403281),(967,1914088670873903174),(968,131951596937240),(969,1116971880478416921),(970,1504311682318065711),(971,235851150450758),(972,157234122457110),(973,8670969627573977489550),(974,15033171995),(975,1026940026482163865),(976,544999334170386520),(977,15435874331),(978,136905305669815),(979,11677589519),(980,576509136654090295),(981,68727597629496),(982,576514084792041504),(983,1121528812259319953),(984,576514084523606048),(985,369335855334293518),(986,576519583088295974),(988,614090803816416130059610947782),(989,8412728726288929980576),(991,589328375662890811123247399054),(993,576522881690370096),(994,11142297321521979711530),(995,3506304),(996,1734183115005916004366),(997,1288077326143643680),(998,1288077325875019790),(1000,157234122457102),(1001,11142315338119512449038),(1002,71939388301816535211712654),(1003,1040455773166624934),(1004,999917328803635350),(1006,1288082823433101326),(1007,136904768675993),(1008,9187505493132355174560),(1009,188022327394326),(1010,2744448),(1011,137454725898447),(1012,16174620832),(1013,8892344075504450085024),(1016,4612122911575667556369),(1017,80273610948732),(1019,1040449725382910154),(1021,1026944424327389391),(1022,2810167),(1024,2066283061724913549334),(1025,1026944424998019217),(1028,3416445),(1029,136905573982361),(1031,14315123807345938333762),(1032,16174669984),(1033,172627285434394),(1035,3416411),(1037,1121524408642306150),(1039,71939277589827445923061902),(1040,16174620825),(1041,16644833409),(1042,13208413754460270542886),(1045,70370891841550),(1046,2040037),(1049,1080987070167130256),(1050,126035239624321693385457746),(1051,1085498363892047977),(1052,1026942225639629000),(1054,71939609680763667063554182),(1055,1085492869623087313),(1057,108202661326189092844003375),(1058,3416435),(1059,1666400589724663858),(1060,1085491220154384529),(1061,1396148323836420118),(1062,1117021362126258219),(1063,1085492868750647503),(1064,1711498159119638644),(1065,1666385743700254775),(1066,16174546990),(1070,1076474122610204806),(1071,1117010365533331514),(1072,16174489745),(1073,1040449725315760270),(1074,71032878404550149388493005),(1075,614091106047893552814687387848),(1076,1026944424662982860),(1077,137455128527055),(1078,1121521666642092236),(1079,564567761451555793583522513031),(1082,1085491219147604166),(1083,1310769),(1084,1013431976446238880),(1086,122060220801225),(1087,977398780709625990),(1089,819750799357165583),(1091,1288077324331466777),(1092,1026944424662892697),(1093,123709957972113),(1094,576514084792107040),(1095,70374918864922),(1096,576519582350196815),(1097,68725986967626),(1098,16643981339),(1099,576504185160417297),(1100,8855450587357031080142),(1101,13356005721448725102666),(1102,1040449725517127830),(1103,1558314197057093658),(1104,38689205310397982976507930),(1105,1876088),(1106,1612416766616059942),(1110,11342708881),(1111,576509136654090262),(1112,3408000),(1113,16617114724944771795730637837180223498),(1114,70372704010266),(1115,576493191252230170),(1116,576491542320398358),(1117,999917878962176135),(1120,70370489188366),(1121,69521425955105635693084872),(1122,1121520017039089872),(1124,1288077325875019802),(1127,13208413754460270772294),(1128,16174547089),(1131,8781713157805858963626),(1133,576487143736950822),(1137,1932088225909227534),(1139,8892402627797768069296),(1140,1040450275608510671),(1141,1071983720074961031),(1143,1288072926284955665),(1145,8389599324),(1146,70370891874326),(1147,136903426187433),(1148,137454725947614),(1149,1288077323928805393),(1153,70374918905882),(1157,1932092624492707862),(1158,188022394642454),(1159,188022394642502),(1161,2028456387322359833842423351623686),(1162,247614305093061503154592694290),(1164,123709958095064),(1166,8597155608787634299030),(1167,16711876725),(1169,132506789224608),(1170,136905372786904),(1172,68917073752787660064809120),(1173,576519582014627899),(1174,576527280542384216),(1175,172634801659954),(1176,576529479901216860),(1178,113253590360079),(1180,999917878962192582),(1181,1414189110826254383),(1184,1974417),(1187,1711489363026616436),(1188,999917878961135639),(1189,9187519002281500024982),(1190,16711065689),(1191,113259361722383),(1192,136905372664009),(1195,111225898279992691517685777),(1196,576504186167099414),(1197,1540279456911474743),(1200,1071982067452338344),(1202,13208350699117684908079),(1205,1504261104783188038),(1206,1504261104783187982),(1207,1058473471284658342),(1209,1035927977034801206),(1212,70372703862806),(1214,132506722099345),(1216,231453774987314),(1217,1558304301116940314),(1218,255041945181199821217651351566),(1220,9150548930945954291766),(1221,1130522268155568263),(1222,1117024664621293736),(1223,1117015867252736089),(1224,128651182596171),(1225,11745435808),(1226,1080981022584717456),(1227,190221350682650),(1229,1026913085225582726),(1230,16443400338),(1231,1499302),(1232,7969961806681882173575),(1234,1085491219280551951),(1235,1071984816164249742),(1238,132503366410294),(1239,100067437584438),(1240,564568668182832008201582010528),(1241,68917073752784360993030304),(1242,11342651537),(1243,1126030764498788558),(1245,1035941172315086919),(1250,9150639029324163661929),(1251,16644374648),(1252,1630361895557521450),(1253,11275468816),(1254,203417436569687),(1257,1859752),(1259,125355601223814),(1261,8855261409780643840144),(1264,123615100178949695544115210),(1265,106390195001530327400448017),(1268,127005875388591),(1269,16712081577),(1270,1013431976445943961),(1271,15100936345),(1272,576504187979350030),(1273,15704850538),(1274,70372703862798),(1279,1053942371987087403),(1281,15436415078),(1282,963853891463290969),(1283,117659959230487),(1286,1630361895893065770),(1290,14351864159359312551942),(1293,1288072928097067030),(1295,1288055334098911249),(1298,1914089222441812010),(1299,12987070839973862440977),(1300,8781582520977380950155),(1302,563012083009773610),(1306,576519582752784426),(1307,1013428677307007121),(1308,576519583088328746),(1310,8412728729588001407121),(1313,1396207703839662130),(1314,137455128527023),(1318,14351864157160289263626),(1319,8412728726838752960665),(1320,4612122911575667638294),(1322,75264524628598619127906464),(1324,70372704051226),(1327,157783878459418),(1328,1288059732145324039),(1331,75264524628598619127914656),(1332,136347495702621),(1334,12987084357369814777888),(1335,262473514573395310948597170203),(1336,16711606440),(1337,123315045737121698873409602),(1338,1441937),(1339,188031051685910),(1341,1071982067385172110),(1345,4722830383871055749134),(1346,1384593),(1347,4722875442959758254112),(1350,79171347521552),(1351,55011438017762140837298208),(1352,4722848400468722704410),(1353,576519580135317530),(1354,1693423836756484184),(1356,576514083785015322),(1358,819708464401399840),(1359,12214255643),(1360,262473514573408822846990909467),(1362,1666385744035799095),(1363,128649974784093),(1364,576519580135383087),(1365,576529479901134930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209418,get4 s2209418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b4152814f03f9 0x604116826d0ac6 0x1b7a0a5c2290296 0x275a0c0c9c70ac2) (w 0x14c41cd822f0062 0xb44eb4229905a 0xc9c3a584390c96 0x208c0a784df066e)) (q (w 0x52c4cf82290082 0x8a64118040805b 0x1fa40a7822d93d6 0x1d02016c14b005a) (w 0x1fa4361422f8ac2 0xb40a5826d829e 0x1cd42c08034854b 0xb600e802d054a))) (q (q (w 0x652152c085060d 0x8b40f8819589c2 0xb40f8824b029e 0x53c3f4402d8296) (w 0x34420a826c8297 0x3d4068422d805a 0x65a016c02d045a 0x13b4359419784be)) (q (w 0x9b627384b4845b 0x278a1cdc4df11cd 0x159453644698ad6 0x12d619384d68917) (w 0x59a26bc32710cd 0xcdc1c24167882e 0x96612c82e6870b 0x1bba173c4e10e2d)))) (q (q (q (w 0x104c4d946b389da 0x2d612880b48d97 0x1afa12dc25b0691 0x105c17043498e0e) (w 0x12e62b384b885c3 0x24c212cc26104b1 0x15ac54342618ac2 0xb9626e82e48ad7)) (q (w 0x96a1b9c13f06e5 0x104c144425b84be 0xb8624482e08d7f 0xa04001854105b5) (w 0x122637887d711d6 0x1a3a068c0d10451 0x342114c6910ac2 0x21541e546cf829e))) (q (q (w 0x264c03889ca8ddf 0xb4176894f003a 0x1b1406846f58d9e 0x1bd601687a70dea) (w 0x1c5e39285610e4d 0x21540d981810a95 0x2a394c6cf0fd2 0x156c165c2cb136e)) (q (w 0xbb426d81810082 0x1cb636787e9005a 0x1cb44f981170e51 0x1ca636787e9099e) (w 0x72c39486cf01cd 0xb4176844881cf 0x104c2ae855b0e52 0x1b3c4c9844981a2))))) (q (q (q (q (w 0x1122073c0e7003a 0x39e36780e7115a 0xb2e2ad855d0595 0x276a224c6c50039) (w 0x160c09c80c7071a 0xf2c3b885b70f8e 0x39c39486f50d9e 0x24ac4f940e781a2)) (q (w 0x14241c6c2cb099e 0x104c07383cb115a 0x1b3c068802d05da 0xf2c020402d8e52) (w 0x29c4016c729005a 0x53c125819f0083 0xb2068c99f0bda 0x12cc0e140e78976))) (q (q (w 0x39a0c3c18708e6 0x125c01640e7829e 0x228c00641c3933e 0x62c364802d0a62) (w 0xd40e1899f030a 0xd607380d1003a 0x5940028033030d 0x13ac4f486f70abe)) (q (w 0x39c02a87a50312 0x1402002c02d006a 0x7bc53a40358fca 0xc0c2899a80ab) (w 0x14c445180050012 0x160e1899f005a 0xb400289eb0081 0xb60aa88d0800b)))) (q (q (q (w 0xfaa020c4ed1451 0x54401e40d18b6e 0x1c52073c107020a 0x179438c4107822e) (w 0x19820b2c7030d46 0x6163a187831322 0x61e33f81410c3d 0x62637f8a8f0e21)) (q (w 0x1bfc38a85e50d3d 0x70e03487dc8317 0x9721f5c26708c5 0x10d212ec4df066e) (w 0xe4a239c4d707a6 0x12c224bc2270ffa 0xa821bfc37f0f1a 0xc5439144b1800a))) (q (q (w 0x12ee09d89928967 0x14063f083450cdd 0xce419f834704b5 0x96e44586cb10d2) (w 0xde43fd82f30fed 0xbce274828111d2 0x121426e837f1249 0x1cc0f3898486ff)) (q (w 0x14c6154810a8a13 0x1574034807d0d0d 0x19860b885b08bcb 0xd9a29fc7e50a7d) (w 0x5ec23243678176 0xb64252417b84ea 0x66423042d185a2 0x159433142d9833a)))))) (q (q (q (q (q (w 0x1c84220871e88c3 0x1a1e4b9870a8cdf 0x6e2367c2970151 0x9cc2f041b98b66) (w 0xd8c1ad89c90092 0x260c17e82d1051e 0xae44b688910882 0x183c2ab862f0bf2)) (q (w 0xb2411642d18f8e 0x28e42618778845b 0xaac3a542fd8952 0x1d1a155c4950932) (w 0xd8e228844b139a 0x112e35885b7110d 0xf6224ac02b0c79 0x15943bf43d9905a))) (q (q (w 0xab40d3849a8933 0x5ae109816a834f 0x84e21c8a4f086d 0x14ea156c35f0d99) (w 0xa0417787d70a0a 0xf0c46142ef89ba 0x188429286608787 0xaec15c85770566)) (q (w 0x96e0a6825a8953 0x17aa261c0cf0b79 0x22343d884010622 0x1f1c30c830d0f02) (w 0xf9c4a887ba8a0b 0x44405888f48a4b 0x227a058c7c70c1e 0x54c109453b8562)))) (q (q (q (w 0x192c21d45b3882a 0x35c17a45bd882a 0x17435942f586c2 0x51c4c943618476) (w 0xa9627682a48bc3 0x14340f0858b060d 0x6940cf896e8b17 0xbcc43781668c7b)) (q (w 0x21a43658437069a 0xbce270858a82cf 0x146a1dcc1530771 0x15b42ef820706ba) (w 0x134422786330c6a 0x6c0e4819b09e6 0x76446d8293008e 0x18a42d485c10ae6))) (q (q (w 0xb5445888450aae 0x1e82023c441146a 0x1aa4357819b841e 0x21a41d582c30fee) (w 0x72634f83d50d4e 0x66e35783ab0335 0x147c285420787aa 0x137c26b86b10982)) (q (w 0x81c356420f8d5e 0xf541e986a9041e 0xf34353869f0ff6 0xb840028678840f) (w 0xf4c22180bd0fae 0x1fec103854107aa 0x81e353869f079a 0x1ab2107c2590709))))) (q (q (q (q (w 0xb0c3fb820f0392 0xf5434f87fb040e 0x7261e686a710d2 0x66e1ea819b0d51) (w 0x20fc12c84d308e5 0x104c0cd86ad09b6 0xf34353886907aa 0x147c2b0892c8337)) (q (w 0xf5435783ab0d62 0x1a9c434819708ea 0x120c2f1816a832f 0x154c2a88407099a) (w 0x147c352869d0d26 0x19ac32385870cbe 0x14dc240819d0ace 0x147c3d585870ca6))) (q (q (w 0x1a9c43482cf0756 0x159c0cd845b093a 0x65c35683d50d5e 0x99c3c7416b8d62) (w 0x159c18c87b90aae 0x53c2fb419789de 0x66e35782110d4e 0x14e2103c6b107aa)) (q (w 0x15842ab81970c5e 0x19cc065801d09d6 0x1ac410386ad04b6 0xf4c20986a70d36) (w 0x5ac35583d50d5e 0x6bc25341978392 0x9ac2f5857b098a 0xb64290862f119e)))) (q (q (q (w 0x1e842ab8627042e 0x110434d866b0606 0x1a4c356856708ee 0xb3c1d586a50d3a) (w 0x5ac35586a710d2 0x1abc0cb86a90392 0x1cc541416b87aa 0x1a640f281f10d2e)) (q (w 0x214428741af800a 0xb423a8673035e 0x161c329865f0a6e 0x65c35481c90756) (w 0x1a9c1e6816b107e 0xf5435786b10ac2 0xf5435786b10a3e 0x197c4a3891882d7))) (q (q (w 0x15840b584130b0e 0x1ac428f86af0d62 0x12441e141af8d5e 0x104c35388c5067a) (w 0x1afa0e4c1af02d6 0x6bc0b581c912a2 0x6bc0a7874a835f 0x7fc4f441af82d6)) (q (w 0x7fe3f2896a8393 0x6bc492819b0d61 0x23cc358419b82d6 0x1c43ba876c835f) (w 0x5ac2098918840f 0x104c43e834c841f 0x1a9c107825b05c6 0x1a9c264819b0826))))))) (q (q (q (q (q (q (w 0x1a9c264420f8826 0xe0c48c42118826 0x5ac353820f0422 0xe040b3420f8826) (w 0xcc419583390342 0x1a6c0b584130d4e 0x1abc0cd86ad0ace 0x104c44c4167841e)) (q (w 0x11ba108c19b02d6 0xa7415387d91486 0x21e409d820684b3 0xcfc3398259069a) (w 0xcd42e685fb0422 0x1a9c10585a90f8e 0x159c34d816b0826 0x1434c820f0d5e))) (q (q (w 0x1ab40b3869f0616 0x1a9c19941678336 0x66e209816b086e 0x10dc0b3887d0d7d) (w 0x53c0cd841302d6 0x59e209816b02fa 0x5ae2008403101d 0x1bfa0bec5650d61)) (q (w 0x1a8a0cdc67b00e2 0x5043af417d82fa 0x34c386420f8d1e 0xf9c13e42118d5a) (w 0x27ca12cc4990eb6 0x96421b855d056a 0x12643ad814f07ce 0x45c03e86d484b3)))) (q (q (q (w 0x1cf4503835f04de 0x1420984150542 0x2952135c4990eb6 0x1dcc135829d94ce) (w 0x53c221825905ca 0x1d6c3b380050396 0x3a212cc77b0932 0x1c8412c884d0ac2)) (q (w 0x158c3bf42598396 0x1594074425984b2 0x9ae12c81b30e32 0x1d0a153c16f0301) (w 0xdfc35f422f845e 0x158c34642b588b2 0x158c38642e18d22 0x1d2a195c0050e22))) (q (q (w 0x210c48687150756 0x17242e586290c0a 0x9d4011862a867b 0x19f4036803702f6) (w 0x8dc106802d035a 0xcf411282270466 0x6cc389871b01a6 0xc2c4c2402382f2)) (q (w 0x19f438a843d00e6 0x21840f2874b04fa 0x8c34d824b07ce 0x8e0d9871f0e2e) (w 0x17dc3f5886b0569 0x8c150841307aa 0x110c2a382e50cde 0x3a438b85630e46))))) (q (q (q (q (w 0x72c00289ff0e3a 0x1b7a011c2590366 0x9aa01bc7570aca 0x53c13540238046) (w 0x15943bc40238046 0x110c172406d8eb2 0x5ee41180e9800a 0x8ce34885650d05)) (q (w 0xe941d3851d0435 0xf7440584751036 0x13bc35880270fbe 0x86c03642379046) (w 0x11d41d283a70a3a 0x1f7c1ee880b02f6 0x8dc2b286a3004e 0x12643ad417b9046))) (q (q (w 0x1c0c2b287108437 0x15843874237800a 0x158c35842598e22 0xad6067816684d7) (w 0xda12cc00504b1 0x1bc2c082330f5e 0xa82119c82300fa 0x4fc36d417b82f6)) (q (w 0x5e411987c90276 0x8c41180e900da 0x8dc0be80cf0396 0xcf60fb803682fb) (w 0x1f243e680c702f5 0x16fc2c1824b0276 0x3bc19e823303b2 0x3a4036817902fa)))) (q (q (q (w 0x1410d8823046e 0xe8c036c0230396 0x1de42b0877681d3 0x3a40fb8a0282f7) (w 0x72c002844305ca 0x5f40bc89ac82fb 0x1bfa10dc00501d2 0xac415c826710ea)) (q (w 0x1c2434384ab08ca 0x1912119c0050e16 0x129c36f84cf0a92 0x74c2dc862d0882) (w 0x189c11989f302fa 0x74c2dc85bb0c5a 0x1422182e50436 0x1b40f281f70396))) (q (q (w 0x1df20bec02301d2 0x10e20e9c77f0ac2 0x137c19b82ab096a 0x2834117421b882a) (w 0x1f142dc862d0436 0x7940a781f702f6 0x3a412c802300da 0x4e20bdc17d03a6)) (q (w 0xa8412c811701ba 0x16fc2c186030bee 0x53c002807303aa 0x8a4153802303ca) (w 0x5f438b80e903f6 0x1ce036817b090e 0x105419b86030871 0x5ec2438073045e)))))) (q (q (q (q (q (w 0x1b40a7817d054e 0x33c52f813280db 0x1dfc2b1877a80e7 0x5ee036823081d3) (w 0x1b40bec2310495 0x844069826a83a7 0x1ca108c32b000a 0x4f42614073822e)) (q (w 0xf9c28381fc8437 0x24c10d86ad0453 0xcac1e580230396 0x7940bd806d0bda) (w 0x1f43c4422f83a6 0x8bc170850101ea 0xf2c3b480290e46 0x5ec07485d70bda))) (q (q (w 0xa603681d303ca 0x1ac2074ca850e55 0x3a4170821b0452 0x74c0f280290ac6) (w 0xcac1e580230396 0x8e0bd806d0bda 0x1c9a014c16f0e55 0x125a036c7230ac6)) (q (w 0x5e4069826f06be 0xa72074c0050542 0x1ce414e417b8ec6 0x156c105817b01d2) (w 0x3a4383829c81d3 0xa72074c0050ab6 0x3a62ad80e90e3a 0x1424284550581)))) (q (q (q (w 0x5ee01185590396 0x1d2c432832710d9 0x156c01180e9066e 0x10da074c17b0ab2) (w 0xf543a587eb0512 0x3a62ad817b01d2 0xa6014850103f9 0xf7c01488f70495)) (q (w 0x72c2ad80e90d2a 0x6ac2bb87528053 0x14640bb811b0232 0x211411382430482) (w 0x57c12985cd0b0a 0x243432486070bfe 0x1752074c20b055a 0x3a41d58117123e))) (q (q (w 0x1afa074c2110656 0x10dc21d87e7057a 0x46620983d511f2 0x46415080e900d9) (w 0x1b60148023000a 0x3a6328842b04f9 0x1fa401184150595 0x3a60748a548233)) (q (w 0x3a41938337136d 0xa403684db0232 0x1a9c14e40238046 0x8c3c880230232) (w 0x52c0c08023829e 0x27ba011c0230796 0x8c0c0802983ee 0x141c395406d8796))))) (q (q (q (q (w 0x54c03683e70232 0x49c08240e98046 0x274154803d004a 0x27b421b843b0722) (w 0xf9c0a9824b01d2 0x13d2011c02300da 0x27ac01b402583f6 0x286a036c023006f)) (q (w 0x8c2f6409d8b06 0x8e011882300da 0x208a036c2b50d41 0x8c37740e9829e) (w 0x7a439540e981d2 0x46613e843c820b 0xda08dc02310a9 0x5f4074811b029e))) (q (q (w 0xdc0f88104806f 0x1422011c023003a 0x4ec12540378632 0x41601185a281d3) (w 0x106c22e813f0b49 0x52e2ae89608237 0x104c20a855d02c1 0x5ee011895882c3)) (q (w 0x5f601184150719 0x1e0a0c0c0230f8d 0x74e011877b057e 0x20aa0fdc0230f85) (w 0x248c2a241fd8046 0x17a2108c42d0862 0x92c28381e503f6 0x151423a84310616)))) (q (q (q (w 0x1ce2108c211085a 0x5be20a816f02fa 0x86e20984b1107e 0x7a431e87950039) (w 0xc2c12589d30453 0x17ec10d80f50862 0x8c22284430f8e 0x174415f89c4845f)) (q (w 0x79427e847508d6 0x8bc16e81d30496 0x15742ad85870c76 0x104c258830b082a) (w 0x86c31f80f50422 0x225a10dc0230862 0x1c14159422f8046 0x4e417a80dd0d6e))) (q (q (w 0x16d44604231822e 0x1bec38d86bb01ba 0xbe413482710462 0x104c258807105f6) (w 0x17ec2c1866b0c02 0x8c601187c70c1e 0xa400e81f10295 0x23ec460869f134a)) (q (w 0x8c437f810701ba 0xda413184b10616 0x160c20a821b132a 0x8c20980050f8e) (w 0x37450d88548297 0x52c33f867d0cf6 0x265400287c70b06 0x104c20a84b10436)))))))) (q (q (q (q (q (q (q (w 0x171a0a5c0230862 0x86e0ad815d02b2 0x14fa118c3af0565 0xc2c20984150cda) (w 0x8c0a5834701ea 0x8de4e2877a8467 0x52c1a384150cd9 0x8dc375877284b3)) (q (w 0x8c15c82fc84c7 0x98c0e781fa84d7 0x1574119826b046e 0x19ac31382110616) (w 0x9640e985570c5e 0x8c0a5834701ea 0x27c11581c0839f 0x111c143802f034a))) (q (q (w 0x11ac3dc849b034e 0x10542ae81a9039e 0xd1c10884310826 0x9640b7814b068a) (w 0x6942f282fa805f 0x11ac3dc849b04ce 0xc2c20984150aba 0xd1c07a83450422)) (q (w 0x12844e241a78296 0x17940f284fb03f6 0xbc0d38233039e 0x18ec2fd825903a6) (w 0xc2c0b785870f8e 0x52c1a380f50422 0xbe20984b10046 0x2aaa0b7c4130961)))) (q (q (q (w 0x1dfc0d3c02306be 0x5bc01782110efa 0x1ddc0d387788383 0x17940f5898d08d6) (w 0x272403e81a9003a 0x10542ae85ad12da 0x3d4108830b0826 0x5bc017814b068e)) (q (w 0x9640e085570c5e 0xbe01187e50046 0x8c20484cb0cc5 0x45415d83fc82df) (w 0x73e08882f48383 0xfda0e9c43f034d 0x704159857914e6 0x18042c1860f039e))) (q (q (w 0x1b641af866b0f8e 0x9a413881d30ed6 0x9120e9c023049a 0x69c1088725022e) (w 0x6a421f85a90b0a 0xac42ad863f097a 0xcfc1b481d305ee 0xd1c07a802f08a6)) (q (w 0x157418582110296 0x72428d41d38046 0x1e2a0e4c02f087e 0x1c440e4801d122a) (w 0x1c9c2db8aa5132e 0x114c19f8369087e 0xc2c0a5834701ea 0xbc1af86dd0ede))))) (q (q (q (q (w 0x7ee48a82f88393 0x73c0e986470391 0x19ac30085830c1e 0xd1c07a87c70bf6) (w 0x117a0e4c0230296 0x7242e887791376 0x189c21f81d30f06 0xbc3e385fb0cd6)) (q (w 0x1054108814b068e 0x110c20984b10046 0x744380402f805e 0x72601182e90416) (w 0x10a20e8c8a50a89 0x8c21241d38046 0x8ae011853c8423 0x13da119c0230a6d))) (q (q (w 0x8c2a842378046 0x9360118426848b 0x154a12cc0230845 0x8c0da42638046) (w 0x9a6011888c836b 0x2282135c0231171 0x8c3d4427d8046 0xa260118656850f)) (q (w 0x16a214ec0230b0d 0x8c33542a78046 0xaae01188b08553 0x22da156c0230aad) (w 0x8c47a42b58046 0x50e01181428577 0x1ed215ec0230f61 0x8c2d842c18046)))) (q (q (q (w 0xb7601189568597 0x22d2170c0230f59 0x8c4f842e58046 0xbf601186e885eb) (w 0x2a0a193c0231529 0x8c54c432b8046 0xcfe011854a867b 0x6421a3c0230a5d)) (q (w 0x8c52c41918046 0xdfe01189f486bb 0x20d2181c0230605 0x8c4bc43818046) (w 0xe1601184928707 0xc321c6c023111d 0x8c481430d8046 0xba601182e88723))) (q (q (w 0x1772169c02305a5 0x8c15f43a38046 0xebe0118a34857f 0x22ba1e1c0231181) (w 0x8c19243cb8046 0xd60118034864b 0x2a421e9c0230de5 0x8c28143df8046)) (q (w 0x62e011818a880f 0x2a4a0b2c02302c9 0x8c16844238046 0x1096011850485a3) (w 0x2c2213c0230951 0x8c02340b18046 0x7fe01181fe808f 0x10f2011c0231551)))))) (q (q (q (q (q (w 0xaa20a5c4370296 0x147413144298afe 0x10c6105826a885b 0x111e15684411449) (w 0x1c7a16fc20b05bd 0x1b2227c7210582 0x54432a445382a6 0x115623b857282a3)) (q (w 0x1c8438f89650df5 0x604302895a88b3 0x15ac38a445f86be 0xf7a232c7230e32) (w 0x181453b43df8416 0x1dc09c446b8302 0xd644078357142a 0xf2c1c7829304e2))) (q (q (w 0xd660c086050b06 0x16242e783d30b55 0x211c1658205047e 0xd643cb838b04de) (w 0x1c142d986ff0df6 0x197c0c086fd0d6e 0x8cc0ce82a90c8e 0x1eac28f829d0ca6)) (q (w 0xf5c15080ef0756 0x222416783e50c06 0x25409b40ef8e0e 0x19ec44184f1027a) (w 0x26b44d781e90e1a 0x53c33b82450496 0x160c11980ef0d32 0x6042c686530cbe)))) (q (q (q (w 0xeac28f87ab053a 0x3be3768180812b 0xf541f382a1140e 0x1c441d580950e1e) (w 0x4de0a08702812b 0x49644481250879 0x29609d89af0149 0x27a0cec09b01d1)) (q (w 0x4ec052819d135e 0x29404c824a814b 0x26bc05340998276 0x25c074419d8276) (w 0x2660528099033a 0x26604c803b0ced 0x5043818095086d 0x29604c867b0276))) (q (q (w 0x26409d85310699 0x29417187070f1a 0xf84298834a833b 0x1e3404c813b033a) (w 0x67605282e30e0e 0x81609d874b026d 0x814171841106a5 0xccc33d87070f1a)) (q (w 0x29404c8707033a 0x4dc20783b8833b 0x19ec38380a5033a 0x49c0a540a58132) (w 0x50438180a50276 0x1c0c04a80990cf6 0x26604c867b0282 0x123c052c9930ced))))) (q (q (q (q (w 0x29209bc0990276 0x29604c80270276 0x284032c0650249 0x13e438440a18076) (w 0x1c3c23884c10c76 0xf9c43f82eb053a 0x3b4084842b1112 0x1c34048800900ae)) (q (w 0x7e40d281eb033e 0x157438381e5012e 0x15e01d8413005e 0x4dc02b8065014d) (w 0x26401780a10076 0x15e383813b014a 0x15c01580950211 0x4ec383803b0142))) (q (q (w 0xee04c80a5005e 0x1c2411485f90559 0x32c18c80350e16 0xa437086fb0e1a) (w 0x19ec0cd899313de 0x4dc37f813b0076 0x26405284130542 0x19ea01ac6770e22)) (q (w 0x10ec3018345027a 0x1a6409d8707086e 0x2624077403b806a 0x104c02bca070542) (w 0xee04a80350076 0x25401d85070ced 0x4fc381403b8276 0xd601a86990076)))) (q (q (q (w 0xffc307856f0df5 0x2541af843d0302 0x53401784130542 0x1960a68a3c8077) (w 0xee383803b012a 0x2460a789b11231 0x180c20783310d95 0x15c048c14f0122)) (q (w 0x144202bc4150e0e 0xc6417d82a104ce 0x18dc1a4819b0e5e 0xec0a5867b081a) (w 0x25e38680950e0e 0x266386887705b9 0x3d4050c9290295 0x1c1c04980990dfe))) (q (q (w 0x1c3414e84770c76 0x24c01d867a8127 0x17ec04a80970e1e 0x53c384870d08da) (w 0xc2c10340938e22 0x8c41fb4097886a 0xd7c0a180db0e1e 0x183c1508951039e)) (q (w 0x60436585830c0a 0x103c0fe828d0686 0x1bfc0cd83ff0c06 0xec0a7874b0296) (w 0x1adc38287090126 0x24e04a80350e0e 0x188c3878171034d 0xafc36b81490a4a))))))) (q (q (q (q (q (q (w 0x104c38882a1140e 0x1c1c37e86b7005e 0x4543b6809308b6 0x160c01d867b11de) (w 0x25a04cc0350302 0x2641f08a070c4a 0xec33d819b0eda 0x24c04a80350e0e)) (q (w 0x6042fd85830dfe 0x146c10a8000812f 0x15f431081710a2a 0x2b408a801f07ea) (w 0x131c1bf896d05f2 0x19ec0cd876d11de 0x1bfc01a86fd0d6e 0x191c0c085fb0b06))) (q (q (w 0x1bfc33d83190552 0x116c04b870d0076 0x25448c40018126 0x41988603082a) (w 0x58c02b401f8e0e 0x1c1c21d86690292 0x7c20a8093012a 0xa2c05040018002)) (q (w 0x7e20a814f0992 0xcaa01dc3b501dd 0x8c00e405780de 0x24e1bf86fa8047) (w 0x3e3648141001d 0x145a04bc1c90785 0x6ac04cc1710ea6 0x15dc310824105fa)))) (q (q (q (w 0x44c087817902ee 0x82c04b826b044e 0x191c15385850b9a 0x4ac1ae40a18552) (w 0xc2c15e40a18142 0x25454e8702814b 0x29ea053c0350756 0x8e43d540ad934e)) (q (w 0x49606980ee8197 0x1c0c38c80d31095 0x52e32382a8826f 0x40a0a6c91307ed) (w 0x29a43af40398072 0x67618f818082c7 0x15a0f5c11706b9 0xd74383405783ce))) (q (q (w 0x1c7408b80050e3a 0x7e6304824c83cf 0x816040832f0601 0xfa103c06f03f9) (w 0x19f430b803f822e 0xfe01f87988463 0x146028805b0251 0x81201fc03f0e31)) (q (w 0x514030420583ce 0x19e09d806680c3 0xc2418582b103f1 0xce0158033092a) (w 0xca0a2c52d0b41 0x7c41364033880a 0x2ec075802b148a 0x1ecc019872683f3))))) (q (q (q (q (w 0x31c01f823100de 0xe7c01583090562 0x2ec00280eb08ba 0x741aa8367082e) (w 0x1994184883303f2 0x139400280eb0056 0xe641cf89390176 0x4a20fcc367082e)) (q (w 0x115c38c4231828e 0xfcc4094233849a 0x8fe381803f0e32 0x1c442db88130e4d) (w 0x1854119823f080a 0x16742cd830b0ba6 0xd540e586170112 0x1014169408989ca))) (q (q (w 0x8b436487f30d7a 0x105c2728089003a 0x14c02782308113 0x3c27282c90612) (w 0x31c0fc80e30112 0xde41be80bb000a 0x105c1cc839f1272 0x115c35e408986ce)) (q (w 0x38c36487f3080a 0xd9c05d8355018e 0xaec01985b683f3 0x1394063803f018e) (w 0xe7c01583090562 0x2ec00281f901d6 0xd541b3841709ca 0x82c308856e8067)))) (q (q (q (w 0x1fcc20286bd022e 0xd41aa80e30d92 0x2ec00283670066 0x7e609f869a807f) (w 0x1401a803f03d6 0x199c1fe422d8066 0x8b438c81171026 0x3ac01583090562)) (q (w 0xd540198035007e 0xe7c27280050176 0x2241f48367082e 0x13941b3839f082e) (w 0x1d640a082068067 0xd84020403f8d12 0x105c37882ef010e 0xd8432040898886))) (q (q (w 0xb6c0448193010e 0x1bc40c94089882e 0x64c0f780408327 0x20cc040830900ba) (w 0xc442e86d30112 0xcc221800505b6 0xe641cf893904be 0x78a018c367082e)) (q (w 0x106276808706c2 0x20ca02ec0610c2d 0x14402783010506 0x17409d812900c2) (w 0xe3423b8a68809f 0x1c6422c87230a86 0xa0c01a81c90e3e 0x14c02d81330272)))))) (q (q (q (q (q (w 0x160c313804f021a 0x10400e81810552 0xd54063800301d6 0xde41be80bb133a) (w 0x105c1cc839f1272 0x110c1b380310fae 0x2602020c0050066 0x1af422082a90416)) (q (w 0x92a027c6130bce 0x13c04181290136 0xd5409d803500ce 0xc43eb837906fa) (w 0x97c16680050886 0x105c1cc839f1272 0x10408e803306ce 0x187c2db40518176))) (q (q (w 0xc0418582bb02ca 0xae063802b01c6 0x144015804f0d71 0x2ec1aa8041059a) (w 0xe641cf893904be 0xd9c01887d7082e 0xae00280330886 0xac1b384170121)) (q (w 0x79c005402b83ce 0x79c2f0800a8063 0xac20b83a08067 0x1a243f887788083) (w 0x1c62028c7590e3e 0x5e4113820b0a66 0x160c01f8617006a 0xfe154857f0302)))) (q (q (q (w 0x1c2438f8117012d 0x1c8c412872480bb 0x89c23a820b0a8a 0x1bea030c17908c6) (w 0x17403080350706 0x1415486270afe 0x1bec528871080c3 0x182033c0350e06)) (q (w 0x99c005824b03ee 0x740a380c70082 0xac47480eb0066 0x79c002800301da) (w 0xdac3fb803e8083 0x105c0488147000a 0x79c03182c5003a 0x14c431803e80c3))) (q (q (w 0xf44162820500c2 0xe7407f81010f3e 0x244019801d0082 0x3ac07680c7082e) (w 0xce0f380050006 0x18c04f81f50015 0xbaa020c1e700a6 0x9843af406189aa)) (q (w 0xffc06882590a4e 0xfc00e84bf00c2 0x11140c0860f0c32 0x206340834f000a) (w 0x6ea041c94f0785 0x274c041801d0306 0x48403084e309b2 0x43403183ab0102))))) (q (q (q (q (w 0xd3c02c805b00a6 0x1b9c238803e80b3 0x92c15b86f9003a 0x14c02080590ab2) (w 0xf5c1ee8147000a 0x752020c1e70f3e 0x6a42c185c1028a 0x253c02f8181054e)) (q (w 0x20e44c9801d011a 0x51c005823107b6 0x14e0f3879f00c6 0x2c02981f50cb5) (w 0x1e7c031804106d6 0x31c2a780ff0202 0xc075814701da 0x2e0f38033000a))) (q (q (w 0x20c0c088e3020d 0x68c1254041929e 0x14a02cc10b00a7 0x1400180eb028e) (w 0x3ac0a3810b0062 0x16e00580050006 0xcaa030c413004d 0x160c0338051028a)) (q (w 0x253c06380050302 0x18421b8681003a 0x9fc1574063828e 0x10dc1a7803100c6) (w 0x1cd2031c14700c2 0x17ec0c282f9030e 0x6fc02f82b10302 0x1a0400e894f011a)))) (q (q (q (w 0x1ee413380408103 0x138c02f82eb095a 0x742468081058e 0x79c340834f011a) (w 0x168404e86428083 0x104028832b0302 0x1a04031826500ce 0x74030894f086e)) (q (w 0xc40a380c7000a 0x51c076899303ce 0x31407e800b0066 0xc4002800301d6) (w 0x26d402d8123024e 0x1400180eb0062 0xc408f80588067 0x3ac0058033028e))) (q (q (w 0x96a005c0050006 0x2084018403383ce 0x1400180eb0016 0x1060f382648017) (w 0x1fea028c1e70f3d 0x79c3df405983ce 0x360f3800c80b7 0x17da003c1e7000d)) (q (w 0x79c047405f83ce 0x18e0f380f080c3 0x2582033c1e7109d 0x79c37c408183ce) (w 0x21e0f388028107 0x29ea044c1e70c05 0x79c1f0408d83ce 0x26e0f386ca811f))))))))) (q (q (q (q (q (q (q (q (w 0xbfa04ec1e7065d 0x79c244409f83ce 0x3160f385008177 0x84a068c1e70b79) (w 0x79c52a40eb83ce 0x3c60f3816081db 0xee207ec1e714cd 0x79c03240ff83ce)) (q (w 0x2460f3809080cb 0x2b200fc1e7003d 0x7a43ab40ad83ce 0x6a419f41018496) (w 0x3e436780fa8217 0x7ec17d410d85ae 0x23a401581a0823b 0x7c42f08194823f))) (q (q (w 0x94412988528243 0x1bf2091c7130296 0x16a091c123000a 0x13a4140811f079a) (w 0x45409a405b882a 0x3244f0412780ee 0x253407741298246 0x33c15d4139864a)) (q (w 0x31c03041458d46 0x44400d85f08297 0xaec0ce83b30086 0x48c1af80ef03fa) (w 0x36416c822282c3 0x12940e381b70816 0x110428983f5075e 0x189c2bf82ab0c5a)))) (q (q (q (w 0x48c08881150552 0x60e23b822a82cb 0x5aa0c2c3b703a5 0x160c1888127149a) (w 0x48c0c082bd04d2 0x5ac14881fe830f 0xad20c9c123083a 0x48c45941958352)) (q (w 0x47c1ee80bc8343 0x6ee49781dc817b 0x4720dfc3e50111 0x76208ec1810bf6) (w 0x93c2bc84a30042 0x8609182d50bd6 0x162075c1bf01d5 0x16621d8437081a))) (q (q (w 0xe42075c14901d6 0x104c019414987fe 0x49c03583288067 0x5ac2ef8a4d0bfa) (w 0x6b20dfc1230802 0x48c31c41ad8246 0x7660918576838f 0xe5a0eec1230af1)) (q (w 0x48c12b41e78246 0x7ee091880e83ef 0x15c2102c1230ad9 0x48c2be42078246) (w 0x8b609184fe8427 0x29320dbc123036d 0x48c50a42318246 0x82609182088467))))) (q (q (q (q (w 0x1552054c1230151 0x48c03f423f8246 0x91609182d080ff 0x109a126c1230849) (w 0x48c02342518246 0x5ae091816a808f 0x432050c1230141 0x1433b410d8246)) (q (w 0x94e20a825c8247 0x242004c0090015 0x3f4076400b8826 0x2ee20b80ba8123) (w 0x19f2076c0350311 0x287c441868b07be 0x740c08583026a 0x62610281fa81fb))) (q (q (w 0x6d611181b5041a 0x9ac0c085131215 0x95e11c80d3080e 0x6c14782d70169) (w 0x23240c282690086 0xa7430a813f0fba 0x1814069838f0b06 0x10241fb40b58302)) (q (w 0x12412140d38342 0x100c05441858482 0x8440e982970026 0x165c30c80fb01f2) (w 0x88c40080430b96 0x2a6067813f0866 0x74c00981150219 0x3ec09987dd0422)))) (q (q (q (w 0x4fc2cb85830c32 0x144c13e4013819e 0x8140fb81150806 0xdd4060858f0b22) (w 0x3e414d80150156 0x5610a813f01f6 0x6420182950369 0x1f7410881d3022a)) (q (w 0x16642cd861d0266 0x8ac11280150b2a 0x4c32c85cb0bb6 0xf2409f80cf0152) (w 0x1d0411c869e8027 0x2a620a86b2802b 0xe42023c047088d 0x4bc096890d083e))) (q (q (w 0xecc1d682b28157 0x50c1af81cf0512 0x183c302858304de 0x9bc17a40c18302) (w 0x15a4118816a81f3 0x1dbc2c18619024e 0x204a07dc4050dba 0xa9c2c28715020e)) (q (w 0x43620b80050dfe 0x1c1409fc1dd0499 0x164c06680c90d6e 0x6042c1812702f6) (w 0x1ec08881dc8193 0x93409481fd0576 0x160c09386b70e0a 0x19d409f40cd8302)))))) (q (q (q (q (q (w 0x1ec08880550d0a 0x33c23c87dd0576 0x49c064801d019a 0x81209fc1810b06) (w 0x7f415d807b0222 0x6042c181270252 0x434002813e8253 0x4d403d842e827f)) (q (w 0x68608b869a8287 0xaec09a81bf0285 0x1a9418a83110342 0x60430785830d26) (w 0x1a6414e8615061a 0xa44102816a8287 0xfcc17b82f90036 0x187c35841a18222))) (q (q (w 0x49c0d041438286 0xaf4170810d0343 0x6d60c085fb0b06 0x5cc0f081ef1519) (w 0xfbc1a0817108c6 0x15a4148829905ee 0x193c30f816b0326 0x1dc0ee82050c46)) (q (w 0x23bc06c80d500d2 0x15740da82bb026a 0x4fc0028143004e 0xa7430a8413021a) (w 0x189c0c085fb0b06 0xb841b682a90c8e 0x81c06f4077857a 0x37c05782e481bf)))) (q (q (q (w 0xaec09a807b0df6 0x1403b81270342 0xaf41c3810d027e 0xb840c085fb0b06) (w 0x147440586d880ef 0x1adc11085170a6a 0x5760ae815902be 0x57403b861f0edd)) (q (w 0xaa415e85cd0c8e 0x4fc0028143054e 0x26d42f44077821a 0x26d433e415d8d02) (w 0x1434056806906fe 0xc5c185855d03da 0x2040f989ca815b 0x9c2ae815d015a))) (q (q (w 0x9a2040c315062e 0x7ea056c1fb077e 0x5761188187077e 0x4fc00280810285) (w 0x104c20b810d00ee 0x160c093815c80ef 0x2a9c23040818302 0xba40d485e4827f)) (q (w 0x50e0c08583026a 0x9c03881ef0d05 0x45c0a1814506fe 0x1c4002870280e3) (w 0x1c642098077021a 0x1d5a038c0770826 0x12ec3ab407783ea 0x1c420986c1004e))))) (q (q (q (q (w 0x3a40f7865c821b 0x434013813b1326 0x43408d80710826 0x28401a407180e2) (w 0x59c35140a1800a 0x8142288574821b 0x82c0d581b10a2e 0x32c393414382b6)) (q (w 0x141c4e540cb8e4a 0x12e20a2c3e307aa 0x10c433e415d8472 0xd409e80cf028a) (w 0x46c086813b000a 0x46c09d81010d8a 0x3a401980768203 0x21f404d40778236))) (q (q (w 0x4ec0388089081e 0x17ba04dc07708ba 0x9ec0258145840e 0xbe425c848102ee) (w 0x88c11280b305f6 0xf0c33a867f0d1a 0x8e4181813d019e 0xa9c2e681810bf6)) (q (w 0xc2c3c9894f070e 0x10e402f83ab07aa 0x1174005809b086e 0x434080801d00ee) (w 0xd409d80710236 0x21f4044405f800a 0xf5c03bc4370876 0x26e09d805f00e2)))) (q (q (q (w 0x25e04b89350785 0x2ce071800902d9 0x22b2080c2310785 0x55c050410d8276) (w 0xc400684cf000e 0x43407481ef003a 0x15d411981008143 0x6c40d5817502ee)) (q (w 0xa9c2e081d503ae 0x4060a0868a81d3 0xe60718039000d 0x17c0708009001d) (w 0xe9a086c09b0142 0x46e03883db0546 0x4ec08d80530079 0x40c08680a100be))) (q (q (w 0xe402f813b021a 0x3a01cc05f0276 0x1a4201ec0070062 0x2472029c7610282) (w 0xf41ee85450166 0x17c01c80c30276 0x432059c09b0142 0xc2071c05f01c6)) (q (w 0x30c007824b0346 0x42404d80a10072 0x3e02f813b01c6 0x4ec00789a10079) (w 0x28402f80390186 0x14ac10c400f8136 0xaa411a820101c7 0x1b1c3aa871901d2))))))) (q (q (q (q (q (q (w 0xe4061803c8207 0x17e02f809b0142 0x30e341806f0205 0x4bc09681c90cf9) (w 0x8d407141038282 0xaa433e80e90412 0x17040ea815b03ae 0x30c0818141054e)) (q (w 0x79414e8653064e 0x7412583ab041e 0x1401a813b1326 0x26c05080b3017e) (w 0x14c02f8039001e 0x211a007c09b0142 0xea201cc3f90c1a 0x14e03883a700c6))) (q (q (w 0x1c2a02fc9b513e5 0x1b8c25b8005024a 0x17c355841b001e 0x67c0d2847080bf) (w 0x17e02f810080c7 0x82c1c189490649 0x1c4002870b0e42 0x25241c6409b8a3a)) (q (w 0x26a050c0710576 0x26e1ee880b00be 0x22ec07080090c25 0x1dfa004c071074a) (w 0x21140048355108e 0x1c2c390820b0556 0x2604d877d000a 0x2ec39e818702f5)))) (q (q (q (w 0x1b4426e8121003a 0x14385805f0eca 0x241e883ab0886 0x2f42b5873c8167) (w 0x2cc221805f0ef6 0x1a2a059c0090756 0x1cf415e831710c2 0x147c09f40bd80be)) (q (w 0xcb426b877f0982 0x26c3be80bd09be 0x241ed80510756 0x147c3bf40bd8166) (w 0x1dcc05e877b0f42 0xeac04d877d0166 0x2a9c22b40098012 0x37402f835f0e42))) (q (q (w 0x1438580090e9a 0x26e05a82868013 0x2ce02f861b0efd 0x1aac00281c30e15) (w 0x1c40c740b58012 0xb84094816a817b 0x1b4439e8315049a 0x1dec1e3805f0eca)) (q (w 0x2437186ab017a 0x151205ec41b0166 0x28e002898b0146 0x28c041c08303c1) (w 0x157c0c08583016a 0x1df405e84ed023e 0xeac37183c900e2 0x24355841b0166))))) (q (q (q (q (w 0xf3c22180ba8147 0x2ce0518005023e 0xac1d0826703a1 0x2a84449402b80e2) (w 0xac1d28355071a 0x187c1d583c1078e 0x189c3bf8aa70c36 0x1aac02f87650552)) (q (w 0x5e403882ed0012 0x28c00e80b30ee6 0x26a059c0050e16 0x1aac38587650da2) (w 0x2cc37180050e9a 0x224a04dc41b0012 0xe941aa838d14de 0x1b8c1e3831b0056))) (q (q (w 0x101430f83ab0782 0x17c20d87650c36 0x157417680090d56 0x1dcc0bc84df0ef6) (w 0x189c38580a3003a 0x1404d84e90552 0x32439e409b8efe 0x1aac002805f0136)) (q (w 0x17e051801d0012 0x8e43b286d10025 0x17c3be80050e16 0xaea004c0090d56) (w 0x6c16040138222 0x12c1d740198032 0x1c4502404b8092 0x10b42a1405f8d46)))) (q (q (q (w 0x263c1d5829d0cbe 0x1c402f86a3080a 0xedc03884b080bf 0x19c402f409b80be) (w 0x26c3a281810b06 0x26e04d871900e2 0xa9c2e68005026d 0x12dc02f83b701ee)) (q (w 0x34a02fc0710136 0x73c0ce86bb0566 0x183c302835f00e6 0x6042c188870086) (w 0x41c00081fd00f6 0x6042c18415110e 0xa84155884506c6 0x160c503844b00e2))) (q (q (w 0xec41dd805f0302 0x26e03880050542 0x26c34c87cb0d35 0x1415081810b06) (w 0x9c40a6409b80e2 0x1b643f1835f039e 0xef41d880f30e82 0x28c0d786ae8147)) (q (w 0x4ec21e83ff082a 0x18142c183ab005e 0x21141b181810c1e 0x26c25b805f0556) (w 0x4ec08c40a380e2 0x28c1d5805f005e 0x604302890d0136 0x9e42e2816a80bf)))))) (q (q (q (q (q (w 0xaf4302890f051e 0xa8204dc18104d2 0x1c40028a0700be 0x5fc0ec85ae80bf) (w 0x265c35a81348147 0x6043078583067a 0x35c24e8a9f0167 0x2d606e86b701b6)) (q (w 0x63205ec76d0cf9 0x1f2c1b8859f087e 0x2fe10580dd06be 0x8fc06b80db03b9) (w 0x26e04d8161067a 0x2061c3210579 0x1c4150807d0f9a 0x4ac0a4843c8193))) (q (q (w 0x4ec487819d0756 0x34e1af81810c0a 0xffc095846b0879 0x26441af83f7132e) (w 0x604307813b0e86 0x1cc4138825081b7 0x3bc14881810c0a 0xaac422835f0492)) (q (w 0xe044a885c281c3 0x38407a873d0112 0xffc1c883f70222 0x34c07783ab087a) (w 0x604307813b06be 0x36c155884506c6 0xbc20a8071096e 0x26c11e837e805f)))) (q (q (q (w 0x183c38186fb153e 0xaac42282490302 0x5843ce409b86be 0x92404d80dd1192) (w 0xaac2c1884506c6 0x26e150835f0302 0x51c294847f0ced 0x133a069c00500be)) (q (w 0x2fc0a3852908fe 0x14150805f01a6 0x27c41e40bf80e2 0x51c2948993000e) (w 0x27e02f80710aba 0x4ec4c9800d0079 0x2fc01ec13b0caa 0x17c0a98810817f))) (q (q (w 0x2fc20a809e81a7 0x9c01480f0813f 0x2a7a05fc05f013e 0x3d40bd810501ba) (w 0x1c400282a1017e 0x17c04f8027003a 0x5dc1ab819c81b7 0x99c18783130092)) (q (w 0x18c11481d503ae 0x157407889ef03ca 0xa7c07a807d0436 0x17040c085fb004e) (w 0xd406e8097054e 0xaac422836301b6 0x27c247801d017e 0x1c400282a100be))))) (q (q (q (q (w 0x17c04f8027005e 0xa8406d803501ba 0x13a017c071000a 0x19dc1af8383016a) (w 0xc4267800d000e 0xbb40a389930eae 0x1c400282a10832 0x1e02f8027005e)) (q (w 0x1c02f803d004d 0x1f34034808c800f 0x264c0c085830002 0x1c400282a10aba) (w 0x36003805f02a6 0x160c064854d093d 0xa84006801d0302 0x1c20a8071000a))) (q (q (w 0x264c0be80f4801b 0x1c02f815301a6 0x9e03880050542 0xa84014817d0d85) (w 0x17c20a8071000a 0x3d4398805c8053 0x740c086050052 0x3401a80dd004e)) (q (w 0xbc03880050542 0x286c38f4007800e 0x9e193876a801b 0xa617082f107f5) (w 0x1c9437d85690101 0x60430c830d0e36 0x101407d8710805f 0x4d415d802902c6)))) (q (q (q (w 0x1c62014c1810b06 0x1a40a5402f805e 0x47c05c404f86fe 0x9c4487405d8756) (w 0x5c431081c703b2 0x69c0b781cf0382 0x1814307851f057e 0xa9c0c08727066a)) (q (w 0x1c6c35d87150e4a 0x1c152405f86be 0x183c08b802880c7 0x1c42440298302) (w 0xc540d0835080e3 0x27440f804080fb 0xeac0504041800e 0x122a040c4050c36))) (q (q (w 0x205c30a83f901ca 0x1c202859d0b36 0x95416b81e6811b 0x3e41fa8392813b) (w 0x12cc38a409f84de 0x1ee03d8a608143 0x9cc05881270409 0xb8415c85830326)) (q (w 0x1c840c082bd03fe 0x1aec38f87150142 0x1cc0cb40b18e36 0x114c03b407387ae) (w 0x53c03b40b5800e 0x32c0cb4077800e 0x1dc1d583d700e6 0x19f4235806480e7)))))))) (q (q (q (q (q (q (w 0x2324083876d0706 0x160c03984b101ba 0x1400080070302 0x6640ac80a280e7) (w 0x1de1ea80768147 0x1db41c180c50cf9 0x3744648107029e 0x6042c180770962)) (q (w 0x2039c00700e6 0x1a62039c073000a 0x54434d407782a2 0x740ee867d049a) (w 0x1c6c0bd80130eda 0x6042c181270d76 0x39c05b8364817f 0x252c24683a5050a))) (q (q (w 0x61c258869b0756 0x2fc06380dd019e 0x1aec38c871500f6 0x160c03981eb0e36) (w 0x2b205bc0070302 0xbc009820502d6 0x15a4186807b024e 0x1aec39287190e2a)) (q (w 0x160c05b81eb0e36 0x1414e81810c2a 0xa4381402f80e6 0xa600286fb0dfe) (w 0x29c014848d0245 0xa60398005005e 0x212c08780a3044d 0xc8c0c4402f8416)))) (q (q (q (w 0x13c33e81150802 0x92406c80d5010a 0x22741aa82a90c8e 0x1e7415e826905ae) (w 0x6042c181350016 0xeac063806100d2 0xa406e84b1023e 0x145428f8630809f)) (q (w 0x225402780bb087e 0x160c3238027026a 0xa740c082a90ca6 0xd541d584e9000a) (w 0x1a408f889d06ee 0x31c06e84b100c2 0x2943ce40278052 0xa0402d83ab060e))) (q (q (w 0x13e00384e9023e 0x6c12b802f0d35 0x3ac02c87e30756 0x15fc0c08605029e) (w 0x1c44a80430552 0xaec01d879c8037 0x99c3ea403b8962 0xec00d86170fc6)) (q (w 0x1a444a804f0962 0x7f415d85830c0a 0xa4274845b0302 0x1a6a00dc007004e) (w 0x1841ee80690fa2 0x37406784b1023e 0x53c0624027818e 0x26c00fc007003e))))) (q (q (q (q (w 0x7f415d8069009e 0xbb422d8005004e 0x6c0c085830052 0x14000809a8037) (w 0x29c08f82ed08b6 0x6e00d80050052 0x112013c3950e81 0x1c19b808f029e)) (q (w 0x2d41eb806c8053 0x10e02e80ee8077 0x6c022c1eb0069 0x374021804f800a) (w 0x3c25b8005006a 0xeac02c40438036 0x4ec021805b81de 0x12dc002803501ba))) (q (q (w 0x10e003801b001e 0x4540108475046d 0xf0c1fb8545041a 0xeac1d6819d0272) (w 0x2ac210841f0766 0x1c8c38c80ef06be 0x17041b1804f0d76 0x18ec302860f0c8e)) (q (w 0xa740c082a9054e 0x12dc002803501ba 0x74176801b001e 0x86021801f0086) (w 0x84021c03d0035 0x37409d805a8043 0x3c25b8005006a 0x8600380210036)))) (q (q (q (w 0x19f409e80eb0d35 0x5c40a1404f800e 0xaa432381d50fa6 0x90202dc2a70b82) (w 0x85c28b405d839a 0x1743e9805b02e2 0x5dc0ba822d0c46 0x17042c2821b05be)) (q (w 0x4b4087857f0c8e 0x25c15482a704d6 0xd406e845b0416 0x6c00784b7000a) (w 0xeb408e405b8042 0x1c6405080ef0222 0x1c6c35d8715126a 0xd406e805b012e))) (q (q (w 0x6c00784b7000a 0x10c00e405d8042 0x116c02f404380ba 0x1c8c00d800f096e) (w 0x11f202ec05b0042 0xb74263817308ea 0x1c8c2d0867d03ae 0x18ec2fd85c1018a)) (q (w 0x17414e8181054e 0x4ec02d8715126a 0x1c02180210036 0x78c018808a80b7) (w 0x440f482410352 0xbc362824b02e6 0x15fc2c2811305be 0x4ec15482a706ba)))))) (q (q (q (q (q (w 0x7400784b701ba 0x116c00280350416 0x13ac02180210036 0x133a008c05b003a) (w 0xbe09d80219326 0x6c02d801d0022 0x76431180988023 0x904087822d0356)) (q (w 0x82c1ae893b030a 0xa9c2c282a90c8e 0x74018c17702b2 0x9ac2bf82df007a) (w 0x3c25b80dd0552 0x6c00280350416 0x249405c404388b6 0x117c01a405b8756))) (q (q (w 0x10c02d84b7000a 0x10e00d800f0022 0x82c06e803104d5 0x12dc154857f05be) (w 0xc60028035001e 0xeac3f58089086d 0xd406e813b01de 0x12dc0088043000a)) (q (w 0x46003801b001e 0x15fc11381730375 0x6e15385850552 0x1d6a021c3ab146d) (w 0x5e416f40098012 0x3c25b80350062 0x2a7c2114031800a 0xa9c2c28523000a)))) (q (q (q (w 0x190202dc01d0012 0x1c276823b0dca 0x17402a819a80bb 0x28b444d81a90562) (w 0x1c2402d80090d0e 0xaac31680050e1a 0x24c38880690022 0x16a02ac1eb000a)) (q (w 0xb8201ec055007a 0x1c4202ac31b013a 0xd7438184b10102 0x304059405b800a) (w 0x1adc381805b01ae 0x5c1ae87090e0a 0x60415d8583026a 0xf424e8011000a))) (q (q (w 0xdec2a1403d822e 0x176003805b874a 0xc202fc3c50185 0xf2030c01d0852) (w 0x77a01ec005008a 0x6540ef40458216 0x17642c1813500d2 0x7c4270820b022e)) (q (w 0x1454f4073807a 0xa4c1c485a680f7 0x15cc15e836905aa 0x19c22383af0582) (w 0xbcc0d481730616 0x5c0cd81df03c2 0xaec09a88ef00d2 0xaa42c1862700f6))))) (q (w 0x1c14343867b0302 0x4400280730e12 0xf40f884e10012 0x20dc2234067800e) (w 0xe7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15100985398),(2,183),(3,223),(4,15705309290),(5,15101255887),(6,10552573494156553740310),(7,1761313),(8,231),(9,2147663891),(10,9150512885651294593079),(12,58830784421895),(13,71937580309146755731439638),(14,1425454),(15,16711950543),(16,11745361978),(17,95664692748343),(18,132506990534801),(19,9150512885652033036366),(20,74962293218735906111537359),(21,886440331730565115065897115686),(22,16175079569),(23,11744526369),(24,170428262113313),(25,15101255825),(26,12214255649),(27,34155954825249060334985233),(28,4612231004565337948186),(29,123709486981143),(30,16107962427),(31,8486511180288146923542),(32,71939019321899065149628558),(33,1013423726350442585),(34,8781442908836961148954),(35,2515283741154743727621145616498722),(37,58830448975883),(39,1013423725275988001),(40,119311441690777),(41,8781618566818373484686),(42,500916249596007452945182747868893746405408),(43,508963386433069073),(44,1013431976446255264),(45,1121518367503212694),(46,136903694934166),(47,544997683828957216),(48,11677425697),(49,936862535235526801),(50,123709958062225),(51,70730425377009934736515104),(54,123705259122711),(56,132506252443793),(57,72846562074652858859184170),(59,819751349180088344),(61,442395),(62,479173073694554328114105977979566263894043),(63,193132550029904561722414415878),(65,130853629116558),(67,123709957546129),(70,86748360332910008484495386),(71,132506252460185),(72,1121528813467713696),(74,123709622239286),(79,103366957998186578707660814),(83,14564114486),(84,70730462414642962280595594),(88,72544183289045417055436832),(94,10552186171942806749206),(98,1121520017172856977),(102,6715051735428465164313),(104,71939388297313485944258702),(111,212942008510136900825406062598),(117,123709957988505),(118,927841588460920886),(119,5906292758),(126,8633895977295427141658),(127,1013431975909359769),(130,43433863675930),(131,13825064987),(144,16174669977),(162,1472695771055865862),(168,11745304721),(174,4464621029226359218201),(178,19442129911227859670652998225307746331),(181,1747451637511462984),(189,43433863675926),(192,428),(193,13872496541113814548536),(195,247617327555184481319606550551),(197,927841588997636128),(200,113648177709826064551198776),(214,264949393471234821048244518918),(219,17531121683048928624328710),(220,14905446625006609326090),(222,11678343306),(236,1823976541990764550),(237,1585329197751664657),(245,483383),(252,83569393745953),(253,1747451636638908488),(254,2147663886),(258,1751918947952836614),(259,1769933346462318598),(265,222653386547206),(279,43432856993809),(280,1751930493898776586),(290,32342566154381060164829198),(295,262473514573395310948597170186),(297,1085491219147350155),(305,208915598835804),(315,12027664488512367419398),(318,3579082729849385910298),(323,48384350666807),(334,413),(339,432),(340,420),(349,2147696662),(371,72846377850447738093035690),(377,596754201993319784273983955086),(405,463901001410535438),(414,53331481591834),(416,112443752373287389384835154),(419,6510272537),(430,3959873562),(432,70730351734178520023523470),(441,62128917241881),(447,3959685134),(449,3959685142),(450,463901001343385614),(461,1085495068646301872),(465,463919145969901590),(471,58830449360938),(481,1745010702),(492,136903762043084),(497,9150269686871960772624),(501,1612398074985766950),(502,8486322008206566809616),(547,59380809392170),(548,15100682286),(550,10268844090),(551,1053968761339985958),(553,123705863102487),(554,13208413754460539248678),(555,414376249654509590),(556,108207494967663784039497775),(562,8855446074952719482912),(563,113252851998735),(564,12987016787981905428497),(599,8892389111500186714283),(600,1753174),(603,14362001441),(604,544997684231733304),(669,1558357079889813530),(697,1612347497450889254),(703,3449143),(705,3514655),(706,3547451),(742,3547447),(745,3416379),(761,79170139275279),(762,262466865186225991416331452422),(765,3514703),(770,3514711),(773,414371851607998486),(775,3514715),(779,1288108661419540502),(781,68725987016736),(783,68725986951200),(787,3449191),(800,69520872399639044158505094),(803,3449203),(823,128658296299578),(866,15100928145),(920,1540287703248658454),(950,1288072926284922897),(973,8670969627573977489550),(974,15033171995),(977,15435874331),(1007,136904768675993),(1028,3416445),(1042,13208413754460270542886),(1071,1117010365533331514),(1089,819750799357165583),(1103,1558314197057093658),(1124,1288077325875019802),(1128,16174547089),(1131,8781713157805858963626),(1175,172634801659954),(1178,113253590360079),(1184,1974417),(1191,113259361722383),(1206,1504261104783187982),(1214,132506722099345),(1283,117659959230487),(1295,1288055334098911249),(1299,12987070839973862440977),(1302,563012083009773610),(1307,1013428677307007121),(1320,4612122911575667638294),(1359,12214255643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c19d808505e5 0xf44a080668103 0x3f401286fe80cf 0x111c260807b020a) (w 0x8c384801d0366 0x2403380050022 0x7ac03d4025807a 0x33403b80ec80cf)) (q (w 0x16a03bc0050dfe 0x16e0038005014e 0x1ac05783c901bd 0x4d401c827d002e) (w 0xe1c1d2808d06aa 0x1c440038405018e 0x16c38780a70d6e 0x91a00bc005018e))) (q (q (w 0x202402682630a26 0x16741ad824f0ba6 0x115c3058323063a 0x5c2028a510266) (w 0xbb4040867b0e22 0xf40f8849d00ee 0x19c0f58705004a 0x4845034017800a)) (q (w 0xf400b82bb000a 0x14ec182401780ce 0x1bfc33d80690676 0x2a7c0828a1f026a) (w 0x60438885830c1e 0x7ac003801d09b6 0xf40028025002e 0x1c0a012c79d002f)))) (q (q (q (w 0x9400b800506ba 0x6e0f8801a802f 0x12dc06e803d09c2 0x1400b8035001e) (w 0xd410580090046 0x6a004c005002e 0xd400784b701ba 0xd41058061000a)) (q (w 0x5c00484db000a 0x2c438c4009807a 0x15cc1498276802f 0x6e390871f089e) (w 0xfd40b481b7075d 0x87c28b851b02ca 0x17bc00b82ed0036 0x37406c80d5040e))) (q (q (w 0x1bec38f86bb0e36 0x12c15486470c4e 0x5a00dc7210cde 0xd0200bc0110012) (w 0xfc4200816b078a 0x8140ed8469144e 0x84c009864d00fe 0x7f400c801705da)) (q (w 0x1c6c337804b0036 0x1c8438c871f0d76 0xaa4323829d0c2a 0x243918011000a) (w 0x54433e40138396 0x6638a822f002f 0x4c15d80cf0d36 0x6e00480050df6))))) (q (q (q (q (w 0x8e227826700a5 0x8c012c1730105 0xaec063801b09da 0x1a437d88c90962) (w 0x6042c18013026a 0x4e00880050012 0x36406a814504ed 0x28b4023401b81ba)) (q (w 0x83410181ac8047 0x15fc0fe822700f2 0x1f7c34d40398552 0xe406e80cf0962) (w 0x11d423d87250046 0x1c6c22c844f08aa 0xaa431387210d76 0x1c7c00286fb02f2))) (q (q (w 0x1c8c009801d0022 0x9d40d640138012 0x11ec10682030046 0x5e422c8227089e) (w 0x1bec38f86bb0e36 0xaa4313857f0e42 0x8c0a8801c8047 0x5040fc80dd0cfa)) (q (w 0x1c8c009800f096e 0x2438c80050df6 0x45407e40138022 0x1aec176897d0036) (w 0x25b2011c0050df6 0x24d40c38245083a 0x1aec38d80230e2a 0x6042fd87210e32)))) (q (q (q (w 0xa4c23a81cb0026 0x1c7c37d8179089e 0x14154862708b2 0x72011c0090022) (w 0x33c34d80230242 0x2400980050df6 0x11d44be867c8047 0x1422c893500de)) (q (w 0x1cc2b940398022 0x7840ef81730352 0xe400e84e103e2 0x1c7c01181fd00d2) (w 0x2415486270e42 0x19f2011c0130022 0xe609d814111a2 0x2438c80130046))) (q (q (w 0x7140ec81b88027 0x4c41c2832b0092 0x7ea011c0d501b2 0x17419e872500be) (w 0x1394028804106d2 0x1d449a879b0462 0x19f4011813500d2 0x1c7c35d871b00ae)) (q (w 0x1c8c009849d0e32 0x31c00881810b06 0x33c34d80dd0962 0x1c00480050df6) (w 0x17c00d8824807b 0x17200dc2a90c4e 0x45400d404187ba 0x1aec17680410e4a)))))) (q (q (q (q (q (w 0x1c8c00887190e3e 0x1a6c06e84b1018e 0x2400286fb019e 0x1c5403e8464808f) (w 0x1aec38d80470093 0xa7430a87230e32 0x240c085fb0b06 0x1ac226867c808f)) (q (w 0xbb402087250036 0x1c8c38c871f0d76 0x1a6c06e84b1018e 0x11c09a86fb019e) (w 0x1400481810b06 0x1a6c02380190022 0x2400286fb019e 0x15200cc03d003a))) (q (q (w 0x19f200dc29d0c76 0x1a403581e103de 0x7ec1188115026a 0x12e41b7851f0036) (w 0x104392819100be 0x1c6438f86bb0e36 0xa743298723093a 0x31c00881810b06)) (q (w 0x33c34d80dd0962 0x4c01e801d09ce 0x1bec00c821d02e6 0x9200cc0050012) (w 0x289c00b401b80d2 0xa7430a87190e4e 0x17200bc0090e46 0x186c1d580258056)))) (q (q (q (w 0x8e425887250e4e 0x89400b869b068e 0x1c6437d871f0036 0x139415486270afe) (w 0x1400481fd0026 0x9200bc0190022 0x8e4258872507b2 0x1e6c226869b06e6)) (q (w 0x740bc803f044a 0x1c6437d871f002e 0x189c2bf87230026 0x640fe80690552) (w 0x1c00880050012 0x1c6c00c82bb0092 0x185439187190d76 0x6042fd8583053a))) (q (q (w 0x11340fc40178012 0x1c6400b81410cfa 0x1a6c09080178012 0x2400286fb019e) (w 0x227c03a85f48033 0x8c3938135067a 0x1aec1768019003a 0x4c24e87190e3e)) (q (w 0x440c0860f0b06 0x2437d80d501b2 0x8c082401b800a 0x1c5400c8023803a) (w 0x4438f86bb0036 0x127400280090df6 0x187c39340198026 0x7c438c82f30616))))) (q (q (q (q (w 0x1400481fd00d2 0x6e00380170032 0x1c543b689410cf9 0x6042c180170036) (w 0xc1a00dc0090032 0x25f419d847507d6 0x5e449a806f0cfa 0x7f4034801b003a)) (q (w 0x1c7c15486270032 0x1400486fb0022 0x1c009801709b6 0x2438c80170072) (w 0x24075806c8013 0x4e00380050df6 0x1c9442f815d0d35 0x2400f800b01d6))) (q (q (w 0x4400286fb0e3e 0x114c0104017800e 0x8c00480050df6 0x4438f86bb093a) (w 0x19f200cc0050df6 0x6e3b6801d0d8a 0x5c38a801902f6 0x1c8c00481810b06)) (q (w 0x220c0aa8a36802f 0x86002809506fe 0x2406e803b0961 0x8e00480050002) (w 0x89c0b9892f03c5 0x1614154857f0416 0x960fe8069054e 0x5e00b80230705)))) (q (q (q (w 0x1d0400a80270305 0xb9a00ac73f0e76 0x140f8839b095e 0x1c2013c007066e) (w 0x1a430b814f01a2 0x740c081fd0b06 0xcdc26d8013004e 0x4e00880170012)) (q (w 0xdfc0f8806905e5 0x1c19b80050042 0xcdc07f801300da 0xaec0038009002e) (w 0x6f2009c013022e 0xb0c01388d704a6 0x136c008801309a6 0x6a009c0170012))) (q (q (w 0x60400c817b0b06 0x6600980090e2a 0x64004803b0705 0x7f4233801c8037) (w 0x12c406e80250576 0x5c00984db0036 0x1400480010032 0x13c02180ee8027)) (q (w 0x5e00784b70276 0x3c25b80dd022e 0x240098005006a 0x374004801706ba) (w 0x4c01a800f096e 0x1cc438a4017800a 0x60430281eb0e3e 0x12dc06e8011002e))))))) (q (q (q (q (w 0x140098035001e 0xeac1d1800c8027 0x3740438065002a 0xa7432981810b06) (w 0x3600380c5000e 0x1c7c38a80370cf9 0x1a6c0ae8724802b 0x7200bc71f0e46)) (q (w 0x6619c80630062 0x2a41b080030c81 0x892001c007000a 0x7403783ed07c6) (w 0x45c1e180690006 0x99c00b83830032 0x12c415382870b9a 0x164005806d0756))) (q (q (w 0x40a7801f01d6 0x4c0088009000a 0xe0c00b4003800e 0x3140328a070756) (w 0x40a78033010e 0x1c0088009000a 0xe0c05e8106802f 0xc00b80230266)) (q (w 0x112200bc1810b06 0x440a78003001a 0x400b800f096e 0x72006c009000a) (w 0x44391802f002a 0x340f5800f096e 0x240028001002e 0x2c01440038006)))) (q (q (w 0x1c0a7809109be 0x7f41c185f28017 0x27c083400d8316 0x3c25b812d0f46) (w 0x7c4022802e801f 0x1a44a7801d09c2 0x1814006800f0786 0x1b4016800b0302)) (q (w 0x4c0088001011e 0x1c0018009000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h55 h57 h59 h61 h78 h79 h92 h94 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2209418 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,(R u45 Z2330 45),Z3719⟩,⟨Z330,Z1789,Z2664,Z3907⟩,⟨Z600,Z2006,Z2895,Z4039⟩,⟨Z948,(R u98 Z2157 98),Z3335,Z4163⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1363 u31 31) u59 59),Z2453,Z3773⟩,⟨Z401,(R u98 Z1828 98),Z2707,Z3929⟩,⟨(R u94 (R u78 Z707 78) 94),Z2028,(R u57 Z2968 57),(R Z4060 u93 93)⟩,⟨(R u82 Z1000 82),(R Z2217 u123 123),Z3464,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z193 u66 66),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u57 Z2499 57),Z3830⟩,⟨(R (R Z484 u2 2) u14 14),Z1875,Z2753,Z3993⟩,⟨(R u15 Z786 15),Z2053,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4112⟩,⟨(R Z1072 u86 86),Z2236,Z3543,(R Z1072 u86 86)⟩⟩,⟨⟨(R u78 Z275 78),(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z542,(R u98 Z1937 98),(R u127 Z2841 127),Z4017⟩,⟨(R u82 (R u65 Z859 65) 82),(R u45 Z2077 45),(R u63 Z3265 63),(R Z4140 u126 126)⟩,⟨(R Z1180 u95 95),Z2262,Z3632,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,(R u45 Z2337 45),Z3733⟩,⟨(R Z347 u79 79),(R Z1795 u97 97),Z2680,Z3912⟩,⟨(R Z616 u92 92),Z2010,(R Z2907 u128 128),Z4044⟩,⟨Z961,Z2179,Z3349,Z961⟩⟩,⟨⟨(R u65 Z118 65),Z1381,(R Z2460 u47 47),Z3789⟩,⟨(R u1 Z411 1),(R u98 Z1838 98),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R u78 Z719 78),Z2034,Z2977,Z4079⟩,⟨Z1023,(R Z2222 u123 123),Z3489,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u94 Z1646 94) 96),Z2541,Z3840⟩,⟨(R u15 Z513 15),Z1894,Z2762,Z4000⟩,⟨(R u78 Z816 78),Z2058,Z3188,Z4117⟩,⟨(R u18 Z1089 18),Z2242,Z3577,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1751,Z2630,Z3882⟩,⟨Z558,(R u98 Z1949 98),(R u127 Z2849 127),Z4023⟩,⟨(R u18 Z894 18),Z2117,(R u63 Z3270 63),Z4146⟩,⟨(R u96 Z1213 96),Z2271,Z3639,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1286 u90 90) u93 93) u121 121),(R (R Z2376 u109 109) u126 126),Z3741⟩,⟨(R Z352 u79 79),(R u34 Z1801 34),Z2690,(R Z3917 u126 126)⟩,⟨(R u45 (R u15 Z631 15) 45),Z2016,(R u57 Z2920 57),(R Z4049 u126 126)⟩,⟨Z967,(R (R Z2195 u47 47) u59 59),Z3417,Z967⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2470,Z3809⟩,⟨(R u1 Z421 1),Z1852,Z2743,(R Z3939 u126 126)⟩,⟨(R u15 Z735 15),Z2042,Z3071,Z4099⟩,⟨Z1037,Z2227,Z3517,Z1037⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u15 Z519 15),(R u34 Z1906 34),Z2779,Z4007⟩,⟨(R u96 Z820 96),Z2062,(R (R Z3199 u30 30) u61 61),Z4122⟩,⟨Z1141,Z2253,Z3582,Z1141⟩⟩,⟨⟨(R u15 Z309 15),Z1764,(R Z2645 u123 123),Z3886⟩,⟨Z571,Z1962,Z2871,Z4028⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u34 Z2134 34),Z3319,(R Z4152 u126 126)⟩,⟨(R u96 Z1217 96),(R u45 Z2283 45),Z3651,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1311 u30 30),(R (R Z2430 u79 79) u109 109),Z3762⟩,⟨Z389,(R u34 Z1813 34),Z2697,Z3923⟩,⟨(R u45 Z637 45),Z2021,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4056 u93 93)⟩,⟨(R u18 Z972 18),Z2200,Z3439,(R u18 Z972 18)⟩⟩,⟨⟨Z175,Z1404,(R Z2485 u128 128),Z3823⟩,⟨(R u65 Z446 65),(R u45 Z1866 45),Z2748,Z3984⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2046,(R Z3093 u59 59),Z4107⟩,⟨Z1048,Z2231,Z3538,Z1048⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3863⟩,⟨(R u15 Z529 15),(R u34 Z1917 34),(R (R Z2805 u86 86) u126 126),Z4013⟩,⟨(R u18 (R u1 Z833 1) 18),(R u57 Z2067 57),(R u127 Z3254 127),Z4135⟩,⟨(R (R Z1155 u31 31) u55 55),Z2257,Z3595,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z317 15),Z1769,Z2653,Z3900⟩,⟨Z588,(R (R Z1982 u47 47) u55 55),(R Z2881 u55 55),(R Z4033 u126 126)⟩,⟨Z935,(R u98 Z2148 98),Z3327,(R Z4157 u126 126)⟩,⟨Z1227,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3684,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z1239 57),(R u45 Z2331 45),Z3721⟩,⟨Z333,Z1790,Z2665,Z3909⟩,⟨(R Z612 u92 92),Z2007,Z2898,Z4041⟩,⟨Z950,(R u98 Z2160 98),Z3337,(R Z4164 u126 126)⟩⟩,⟨⟨Z113,(R (R Z1364 u31 31) u59 59),(R Z2456 u47 47),Z3774⟩,⟨Z403,(R u98 Z1829 98),Z2710,Z3931⟩,⟨(R u94 (R u78 Z714 78) 94),Z2029,(R u57 Z2969 57),(R Z4061 u93 93)⟩,⟨(R u82 Z1008 82),Z2218,Z3465,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2511,Z3832⟩,⟨(R u78 Z486 78),Z1881,Z2755,Z3994⟩,⟨Z795,Z2054,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4113 u126 126)⟩,⟨(R (R Z1074 u86 86) u93 93),Z2239,Z3559,(R (R Z1074 u86 86) u93 93)⟩⟩,⟨⟨(R u78 Z282 78),(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z547,(R u98 Z1942 98),(R u127 Z2843 127),(R Z4018 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u57 (R u45 Z2083 45) 57),(R u63 Z3266 63),Z4142⟩,⟨(R Z1181 u95 95),Z2266,Z3633,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z1248 57),Z2341,Z3735⟩,⟨(R Z348 u79 79),(R Z1796 u97 97),Z2681,Z3913⟩,⟨(R Z617 u92 92),Z2011,(R Z2909 u128 128),Z4045⟩,⟨Z963,Z2185,Z3385,Z963⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1388 u92 92) u95 95),Z2462,Z3792⟩,⟨(R u1 Z414 1),(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R u15 Z725 15),Z2039,Z2978,Z4085⟩,⟨Z1025,Z2223,Z3495,Z1025⟩⟩,⟨⟨(R u1 Z212 1),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨Z516,(R (R Z1900 u97 97) u109 109),Z2767,Z4002⟩,⟨(R u96 (R u78 Z817 78) 96),Z2059,Z3191,Z4118⟩,⟨Z1129,Z2243,Z3578,Z1129⟩⟩,⟨⟨(R u15 Z302 15),Z1752,(R Z2641 u123 123),Z3883⟩,⟨(R Z559 u79 79),Z1955,(R u127 Z2850 127),Z4025⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2122 34),(R u63 Z3272 63),Z4149⟩,⟨Z1214,Z2273,Z3641,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1290 18),(R u127 Z2414 127),Z3756⟩,⟨Z353,(R u34 Z1802 34),Z2691,Z3920⟩,⟨(R u15 Z632 15),Z2017,(R u57 Z2922 57),(R Z4051 u93 93)⟩,⟨Z969,(R (R Z2196 u47 47) u59 59),Z3424,Z969⟩⟩,⟨⟨(R u65 Z129 65),Z1397,Z2474,Z3810⟩,⟨(R u1 Z423 1),(R u45 Z1854 45),Z2744,Z3981⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2043,Z3086,Z4103⟩,⟨Z1038,Z2228,Z3524,Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z522,(R u34 Z1910 34),Z2782,Z4008⟩,⟨(R u96 Z822 96),Z2063,(R (R Z3200 u30 30) u61 61),(R Z4123 u126 126)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2254,Z3591,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z310,Z1765,(R Z2646 u123 123),Z3895⟩,⟨Z572,Z1965,Z2872,Z4029⟩,⟨Z917,(R u34 Z2135 34),Z3321,Z4153⟩,⟨Z1218,(R u45 Z2285 45),Z3661,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1344,Z2435,Z3763⟩,⟨Z395,(R u34 Z1815 34),Z2699,(R Z3924 u93 93)⟩,⟨(R u45 Z638 45),Z2025,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4057 u93 93)⟩,⟨(R u18 Z983 18),Z2203,Z3460,(R u18 Z983 18)⟩⟩,⟨⟨Z184,Z1410,(R Z2486 u128 128),Z3826⟩,⟨(R u65 Z447 65),(R u45 Z1867 45),Z2749,(R Z3985 u93 93)⟩,⟨Z777,Z2047,(R Z3094 u59 59),Z4108⟩,⟨Z1065,Z2232,Z3539,Z1065⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1736 98),Z2594,Z3866⟩,⟨(R u15 Z530 15),(R u34 Z1922 34),(R u127 Z2834 127),Z4014⟩,⟨(R u18 (R u1 Z836 1) 18),(R u57 (R u45 Z2070 45) 57),(R u127 Z3255 127),Z4136⟩,⟨Z1161,Z2258,Z3596,Z1161⟩⟩,⟨⟨(R u15 Z318 15),Z1770,Z2654,Z3901⟩,⟨Z590,(R (R Z1983 u47 47) u55 55),(R Z2883 u55 55),(R Z4034 u93 93)⟩,⟨Z937,(R u98 Z2151 98),Z3328,Z4158⟩,⟨(R u96 Z1228 96),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3686,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R u45 Z2332 45),Z3722⟩,⟨Z336,Z1792,Z2678,Z3910⟩,⟨(R Z614 u92 92),Z2008,Z2904,Z4042⟩,⟨Z952,(R u98 Z2163 98),Z3339,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1366 u31 31) u59 59),(R Z2458 u47 47),Z3786⟩,⟨Z404,(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨(R u78 Z715 78),Z2030,(R u57 Z2971 57),(R Z4063 u93 93)⟩,⟨(R u82 Z1009 82),(R Z2219 u123 123),Z3467,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2538 u97 97) u121 121),Z3835⟩,⟨(R u78 Z498 78),Z1882,Z2757,Z3996⟩,⟨(R u78 Z814 78),Z2055,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4115⟩,⟨(R u18 Z1077 18),Z2240,Z3566,(R u18 Z1077 18)⟩⟩,⟨⟨(R u78 Z288 78),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z548,(R u98 Z1943 98),(R u127 Z2846 127),Z4020⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3267 63),Z4143⟩,⟨Z1182,Z2267,Z3635,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),(R u78 Z2368 78),Z3737⟩,⟨(R Z350 u79 79),Z1799,Z2682,Z3914⟩,⟨Z618,Z2013,(R Z2910 u128 128),Z4046⟩,⟨Z964,(R (R Z2191 u47 47) u59 59),Z3392,Z964⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2466,Z3803⟩,⟨(R u1 Z417 1),(R u98 Z1841 98),Z2733,Z3936⟩,⟨(R u15 Z726 15),Z2040,Z2991,Z4088⟩,⟨Z1027,Z2224,Z3496,Z1027⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u15 Z517 15),(R (R Z1903 u97 97) u109 109),Z2768,Z4003⟩,⟨(R u78 Z818 78),Z2060,Z3194,Z4119⟩,⟨Z1130,Z2250,Z3579,Z1130⟩⟩,⟨⟨Z306,Z1754,(R Z2642 u123 123),Z3884⟩,⟨(R Z564 u79 79),Z1958,(R u127 Z2852 127),Z4026⟩,⟨(R u82 Z901 82),(R u34 Z2128 34),Z3317,Z4150⟩,⟨Z1215,Z2275,Z3642,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1297 18),(R u127 Z2416 127),Z3758⟩,⟨Z378,(R u34 Z1811 34),Z2695,Z3921⟩,⟨(R u45 (R u15 Z633 15) 45),Z2019,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4053 u93 93)⟩,⟨Z970,Z2197,Z3432,Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1398,(R Z2482 u128 128),Z3813⟩,⟨(R u1 Z424 1),Z1855,Z2746,Z3982⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2044,Z3087,Z4105⟩,⟨Z1039,Z2229,Z3525,Z1039⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u15 Z524 15),(R u34 Z1911 34),(R (R Z2801 u86 86) u126 126),Z4009⟩,⟨(R u96 Z823 96),Z2064,(R (R Z3201 u30 30) u61 61),Z4133⟩,⟨(R (R Z1153 u31 31) u55 55),Z2255,Z3593,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),Z1766,Z2647,Z3898⟩,⟨Z573,Z1971,Z2878,Z4030⟩,⟨Z922,(R u34 Z2137 34),Z3323,Z4154⟩,⟨(R u96 Z1225 96),(R u45 Z2294 45),Z3670,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1349,Z2446,Z3764⟩,⟨Z398,(R u98 Z1826 98),Z2700,Z3926⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z2026,Z2965,(R Z4058 u93 93)⟩,⟨(R u18 Z985 18),Z2205,Z3462,(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1414,(R Z2487 u128 128),Z3827⟩,⟨(R u65 Z452 65),Z1868,Z2750,(R Z3986 u93 93)⟩,⟨(R u15 Z782 15),Z2051,(R Z3096 u59 59),Z4109⟩,⟨(R (R Z1070 u86 86) u93 93),Z2233,Z3540,(R (R Z1070 u86 86) u93 93)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1737 98),Z2604,Z3868⟩,⟨(R u15 Z531 15),(R u98 Z1932 98),(R u127 Z2837 127),(R Z4015 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u57 Z2074 57),(R u127 Z3260 127),Z4137⟩,⟨(R Z1177 u95 95),Z2259,Z3613,(R Z1177 u95 95)⟩⟩,⟨⟨(R u15 Z320 15),Z1777,Z2655,(R Z3902 u93 93)⟩,⟨Z593,(R (R Z1984 u47 47) u55 55),(R Z2884 u55 55),Z4036⟩,⟨Z938,(R u98 Z2152 98),Z3331,Z4160⟩,⟨(R Z1231 u86 86),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3691,(R Z1231 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z1245 57),(R u45 Z2335 45),Z3724⟩,⟨Z342,(R Z1794 u97 97),Z2679,Z3911⟩,⟨(R Z615 u92 92),Z2009,(R Z2906 u128 128),Z4043⟩,⟨Z960,Z2170,Z3341,Z960⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1367 u31 31) u59 59),(R Z2459 u47 47),Z3787⟩,⟨Z405,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R u94 (R u78 Z716 78) 94),Z2031,(R u57 Z2972 57),(R (R Z4064 u93 93) u126 126)⟩,⟨(R u82 Z1012 82),(R Z2221 u123 123),Z3488,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u121 121),Z3837⟩,⟨Z512,Z1888,Z2761,Z3999⟩,⟨(R u96 (R u78 Z815 78) 96),Z2057,(R (R (R (R Z3175 u93 93) u109 109) u121 121) u126 126),Z4116⟩,⟨(R u18 Z1083 18),Z2241,Z3575,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1746,Z2627,Z3881⟩,⟨Z554,(R u98 Z1948 98),(R u127 Z2847 127),Z4022⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3269 63),Z4144⟩,⟨Z1192,Z2268,Z3637,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1256,(R u78 Z2370 78),Z3739⟩,⟨(R Z351 u79 79),(R u34 Z1800 34),Z2683,Z3916⟩,⟨(R u15 Z630 15),Z2014,(R Z2911 u128 128),Z4048⟩,⟨Z966,(R (R Z2193 u47 47) u59 59),Z3412,Z966⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2468,Z3806⟩,⟨(R u1 Z420 1),Z1850,Z2735,Z3938⟩,⟨(R u15 Z729 15),Z2041,(R (R (R Z3016 u90 90) u121 121) u126 126),Z4095⟩,⟨Z1032,Z2226,Z3505,Z1032⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u15 Z518 15),Z1905,Z2778,Z4006⟩,⟨(R u96 (R u78 Z819 78) 96),Z2061,(R Z3198 u61 61),Z4120⟩,⟨Z1135,Z2252,Z3581,Z1135⟩⟩,⟨⟨(R u15 Z308 15),Z1763,(R Z2644 u123 123),Z3885⟩,⟨Z565,Z1959,Z2859,Z4027⟩,⟨(R u82 Z909 82),(R u34 Z2131 34),Z3318,(R Z4151 u126 126)⟩,⟨(R u96 Z1216 96),(R u45 Z2281 45),Z3644,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1303 18),(R u127 Z2425 127),Z3759⟩,⟨Z382,(R u34 Z1812 34),Z2696,Z3922⟩,⟨(R u45 (R u15 Z634 15) 45),Z2020,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4054 u93 93)⟩,⟨(R u18 Z971 18),Z2198,Z3437,(R u18 Z971 18)⟩⟩,⟨⟨Z146,Z1402,(R Z2484 u128 128),Z3817⟩,⟨(R u65 Z441 65),(R u45 Z1860 45),Z2747,Z3983⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2045,(R Z3092 u59 59),Z4106⟩,⟨Z1044,Z2230,Z3536,Z1044⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u15 Z525 15),(R u34 Z1916 34),(R (R Z2804 u86 86) u126 126),Z4010⟩,⟨Z830,(R u45 Z2065 45),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4134⟩,⟨(R (R Z1154 u31 31) u55 55),Z2256,Z3594,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z315 15),Z1768,Z2652,Z3899⟩,⟨Z584,(R (R Z1979 u47 47) u55 55),(R Z2880 u55 55),Z4032⟩,⟨Z934,(R u98 Z2145 98),Z3325,Z4156⟩,⟨(R u96 Z1226 96),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3682,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1355,Z2448,Z3765⟩,⟨Z400,(R u98 Z1827 98),Z2706,Z3928⟩,⟨(R u94 (R u78 Z703 78) 94),Z2027,(R u57 Z2966 57),(R Z4059 u93 93)⟩,⟨(R u82 Z997 82),Z2211,Z3463,(R u82 Z997 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1415 u32 32),Z2488,Z3829⟩,⟨Z459,(R u45 Z1872 45),Z2752,Z3991⟩,⟨(R u15 Z784 15),Z2052,(R (R Z3118 u123 123) u128 128),Z4110⟩,⟨(R (R Z1071 u86 86) u93 93),Z2235,Z3542,(R (R Z1071 u86 86) u93 93)⟩⟩,⟨⟨Z244,(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z536,(R u98 Z1936 98),(R u127 Z2840 127),(R Z4016 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u57 (R u45 Z2076 45) 57),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4139⟩,⟨(R Z1179 u95 95),Z2261,Z3620,(R Z1179 u95 95)⟩⟩,⟨⟨Z323,Z1780,Z2656,Z3906⟩,⟨Z595,Z2005,Z2891,Z4038⟩,⟨Z940,(R u98 Z2154 98),Z3333,(R Z4161 u126 126)⟩,⟨Z1235,Z2329,Z3718,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
