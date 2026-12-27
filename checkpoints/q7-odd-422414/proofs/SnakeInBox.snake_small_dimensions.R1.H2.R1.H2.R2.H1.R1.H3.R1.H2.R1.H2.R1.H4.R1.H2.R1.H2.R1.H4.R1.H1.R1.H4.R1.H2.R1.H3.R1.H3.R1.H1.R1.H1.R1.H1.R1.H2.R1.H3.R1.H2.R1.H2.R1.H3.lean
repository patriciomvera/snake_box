import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 14832804051) (lf 16107552880) (lf 1161964990027153414)) (node (lf 10738679958) (lf 127008761233574) (lf 10738679958) (lf 10738679958)) (node (lf 97318524526737) (lf 1711436585126035516) (lf 97318524526737) (lf 97318524526737)) (node (lf 1876169) (lf 3506539) (lf 1876169) (lf 1876169))) (node (node (lf 148435143614470) (lf 66526426882073) (lf 15704997994) (lf 148435143614470)) (node (lf 1417385) (lf 1630361895557480490) (lf 1417385) (lf 1417385)) (node (lf 12148170901) (lf 3244303) (lf 12148170901) (lf 12148170901)) (node (lf 14564335817) (lf 3506553) (lf 14564335817) (lf 14564335817))) (node (node (lf 1237015) (lf 8389369947) (lf 126458199326806) (lf 1237015)) (node (lf 12416524455) (lf 16175145169) (lf 12416524455) (lf 12416524455)) (node (lf 11511308765289616048152) (lf 3359055) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1504246261309063182) (lf 136349106503696) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 1286299) (lf 128658297356515) (lf 133056342933606) (lf 1286299)) (node (lf 15772016811) (lf 133605831098546) (lf 15772016811) (lf 15772016811)) (node (lf 8389107741) (lf 3375457) (lf 8389107741) (lf 8389107741)) (node (lf 132505178595473) (lf 117658213859356) (lf 132505178595473) (lf 132505178595473)))) (node (node (node (lf 1269901) (lf 1761367) (lf 1523894) (lf 1269901)) (node (lf 1318945) (lf 62129454243881) (lf 1318945) (lf 1318945)) (node (lf 132503030849681) (lf 2072825) (lf 132503030849681) (lf 132503030849681)) (node (lf 56630151028807) (lf 3457393) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 13892722831) (lf 136903762043033) (lf 16912957564) (lf 13892722831)) (node (lf 1876141) (lf 129207784521898) (lf 1876141) (lf 1876141)) (node (lf 12685058197) (lf 3326235) (lf 12685058197) (lf 12685058197)) (node (lf 1663051) (lf 3391869) (lf 1663051) (lf 1663051))) (node (node (lf 12282175639) (lf 68725718605853) (lf 136353804124246) (lf 12282175639)) (node (lf 15637815465) (lf 1085497268139327664) (lf 15637815465) (lf 15637815465)) (node (lf 136901614297257) (lf 3342675) (lf 136901614297257) (lf 136901614297257)) (node (lf 114363102478478) (lf 12483493912) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 120409073885339) (lf 1876195) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879686315) (lf 136905641320661) (lf 11879686315) (lf 11879686315)) (node (lf 139100906021037) (lf 3490145) (lf 139100906021037) (lf 139100906021037)) (node (lf 50033618214931) (lf 1425443) (lf 50033618214931) (lf 50033618214931)))) (node (node (node (lf 1400987) (lf 1540278906820018198) (lf 16241836146) (lf 1400987)) (node (lf 2214797329) (lf 132506789404841) (lf 2214797329) (lf 2214797329)) (node (lf 133603213615283) (lf 3162371) (lf 133603213615283) (lf 133603213615283)) (node (lf 117661570236615) (lf 3391859) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 13892968591) (lf 1558296054712582170) (lf 16107044931) (lf 13892968591)) (node (lf 100617059377319) (lf 68727060930605) (lf 100617059377319) (lf 100617059377319)) (node (lf 101717107859607) (lf 3211577) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698537163) (lf 3506557) (lf 14698537163) (lf 14698537163))) (node (node (lf 1253401) (lf 139103053766861) (lf 136354072559706) (lf 1253401)) (node (lf 1400875) (lf 1666395641519685682) (lf 1400875) (lf 1400875)) (node (lf 103916399648939) (lf 3473751) (lf 103916399648939) (lf 103916399648939)) (node (lf 62127843434573) (lf 119856968712216) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 14698373275) (lf 1612345848116297798) (lf 14698373275) (lf 14698373275)) (node (lf 15906349229) (lf 1693419988130136120) (lf 15906349229) (lf 15906349229)) (node (lf 1441184869865881632) (lf 3408231) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 133605361377491) (lf 1425475) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 11611021453) (lf 1777753) (lf 14631256154) (lf 11611021453)) (node (lf 10805813393) (lf 9150666052578913616040) (lf 10805813393) (lf 10805813393)) (node (lf 1482805) (lf 3449251) (lf 1482805) (lf 1482805)) (node (lf 14027399367) (lf 3252619) (lf 14027399367) (lf 14027399367))) (node (node (lf 5570224147) (lf 120960977617050) (lf 136353267253326) (lf 5570224147)) (node (lf 126455515512999) (lf 1657386792527921232) (lf 126455515512999) (lf 126455515512999)) (node (lf 101167352037526) (lf 3178821) (lf 101167352037526) (lf 101167352037526)) (node (lf 14832738507) (lf 12483428368) (lf 14832738507) (lf 14832738507))) (node (node (lf 7969822186296669536392) (lf 193519952724000) (lf 16108003440) (lf 7969822186296669536392)) (node (lf 12550774955) (lf 134156727894226) (lf 12550774955) (lf 12550774955)) (node (lf 103366643826842) (lf 3391835) (lf 103366643826842) (lf 103366643826842)) (node (lf 62127843434513) (lf 138548666662936) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 121508719730837) (lf 127008828350631) (lf 121508719730837) (lf 121508719730837)) (node (lf 96768768655502) (lf 1121530463204868280) (lf 96768768655502) (lf 96768768655502)) (node (lf 811075) (lf 3359083) (lf 811075) (lf 811075)) (node (lf 133055538446547) (lf 1425509) (lf 133055538446547) (lf 133055538446547))))) (node (node (node (node (lf 1543626759) (lf 16443416787) (lf 16241770610) (lf 1543626759)) (node (lf 10738679950) (lf 1908841) (lf 10738679950) (lf 10738679950)) (node (lf 132503030849709) (lf 16980549821) (lf 132503030849709) (lf 132503030849709)) (node (lf 1876181) (lf 3539307) (lf 1876181) (lf 1876181))) (node (node (lf 1187983) (lf 8120901657) (lf 16107651184) (lf 1187983)) (node (lf 1482921) (lf 129758144512170) (lf 1482921) (lf 1482921)) (node (lf 16443154611) (lf 3277079) (lf 16443154611) (lf 16443154611)) (node (lf 15638077641) (lf 3187075) (lf 15638077641) (lf 15638077641))) (node (node (lf 47830433718291) (lf 6241869853) (lf 128657222615126) (lf 47830433718291)) (node (lf 11342766217) (lf 16175145137) (lf 11342766217) (lf 11342766217)) (node (lf 101717107974297) (lf 3408207) (lf 101717107974297) (lf 101717107974297)) (node (lf 1504246261309030414) (lf 138548129792016) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 12550643867) (lf 133056343867619) (lf 133057014022256) (lf 12550643867)) (node (lf 15772115115) (lf 2007157) (lf 15772115115) (lf 15772115115)) (node (lf 103916399665309) (lf 3408225) (lf 103916399665309) (lf 103916399665309)) (node (lf 1728595) (lf 119857237147676) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1269903) (lf 1540279456911474758) (lf 1491011) (lf 1269903)) (node (lf 2214830105) (lf 66527500755017) (lf 2214830105) (lf 2214830105)) (node (lf 1466419) (lf 2072817) (lf 1466419) (lf 1466419)) (node (lf 56630687948871) (lf 3482023) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1433743) (lf 1794139) (lf 13825065027) (lf 1433743)) (node (lf 1876149) (lf 1941613) (lf 1876149) (lf 1876149)) (node (lf 16443220149) (lf 3522845) (lf 16443220149) (lf 16443220149)) (node (lf 50033081294923) (lf 3416479) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 14429659287) (lf 8389369941) (lf 138552827412566) (lf 14429659287)) (node (lf 12416524425) (lf 1990771) (lf 12416524425) (lf 12416524425)) (node (lf 136901614297241) (lf 3359063) (lf 136901614297241) (lf 136901614297241)) (node (lf 114363102445710) (lf 10201096216) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 1532059) (lf 1908965) (lf 1532059) (lf 1532059)) (node (lf 12684992683) (lf 136905641320629) (lf 12684992683) (lf 12684992683)) (node (lf 139100906021021) (lf 3514795) (lf 139100906021021) (lf 139100906021021)) (node (lf 63227757748243) (lf 1523747) (lf 63227757748243) (lf 63227757748243)))) (node (node (node (lf 1663131) (lf 118761685926038) (lf 1523779) (lf 1663131)) (node (lf 270361) (lf 136904835915945) (lf 270361) (lf 270361)) (node (lf 133603213631667) (lf 3227907) (lf 133603213631667) (lf 133603213631667)) (node (lf 126457663258823) (lf 3424627) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 1187857) (lf 1558295504352788506) (lf 117661569302606) (lf 1187857)) (node (lf 127005338443943) (lf 139104396091627) (lf 127005338443943) (lf 127005338443943)) (node (lf 100617327796375) (lf 3350935) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772278987) (lf 3383707) (lf 15772278987) (lf 15772278987))) (node (node (lf 84628054252200188107210772) (lf 193520221225040) (lf 138553095848026) (lf 84628054252200188107210772)) (node (lf 102816082665643) (lf 1666395090623021106) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399648923) (lf 3490135) (lf 103916399648923) (lf 103916399648923)) (node (lf 62127843434569) (lf 15369175064) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 1286173) (lf 1612345848116068390) (lf 1286173) (lf 1286173)) (node (lf 792729753094504590) (lf 1693419987324829752) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 581699) (lf 3424615) (lf 581699) (lf 581699)) (node (lf 119861130461395) (lf 13825851470) (lf 119861130461395) (lf 119861130461395)))) (node (node (node (lf 11611119757) (lf 8120901719) (lf 1523813) (lf 11611119757)) (node (lf 10805780625) (lf 1925227) (lf 10805780625) (lf 10805780625)) (node (lf 7852204085) (lf 3482023) (lf 7852204085) (lf 7852204085)) (node (lf 14564270279) (lf 3375481) (lf 14564270279) (lf 14564270279))) (node (node (lf 5570256915) (lf 120960977551514) (lf 138552290541646) (lf 5570256915)) (node (lf 7046766631) (lf 1657386792527724592) (lf 7046766631) (lf 7046766631)) (node (lf 100617260679318) (lf 3293509) (lf 100617260679318) (lf 100617260679318)) (node (lf 15906480331) (lf 9664225296) (lf 15906480331) (lf 15906480331))) (node (node (lf 1269787) (lf 1859683) (lf 16242221170) (lf 1269787)) (node (lf 129205167038635) (lf 134156727894194) (lf 129205167038635) (lf 129205167038635)) (node (lf 103366643761306) (lf 3473755) (lf 103366643761306) (lf 103366643761306)) (node (lf 7583965201) (lf 11678220316) (lf 7583965201) (lf 7583965201))) (node (node (lf 10805797015) (lf 127558852821190) (lf 10805797015) (lf 10805797015)) (node (lf 96218677297294) (lf 2072701) (lf 96218677297294) (lf 96218677297294)) (node (lf 696397) (lf 3391851) (lf 696397) (lf 696397)) (node (lf 7852433491) (lf 1876142) (lf 7852433491) (lf 7852433491))))) (node (node (node (node (lf 2617434119) (lf 14832836821) (lf 16644423800) (lf 2617434119)) (node (lf 10738647182) (lf 66528037642343) (lf 10738647182) (lf 10738647182)) (node (lf 97318524493969) (lf 16980484285) (lf 97318524493969) (lf 97318524493969)) (node (lf 125358554317000) (lf 3285391) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 11745239183) (lf 119311441764505) (lf 16241868914) (lf 11745239183)) (node (lf 1876137) (lf 129758144315562) (lf 1876137) (lf 1876137)) (node (lf 12685090997) (lf 3522841) (lf 12685090997) (lf 12685090997)) (node (lf 15638012041) (lf 3219847) (lf 15638012041) (lf 15638012041))) (node (node (lf 47830433718279) (lf 68725718605909) (lf 131955757547606) (lf 47830433718279)) (node (lf 15637749927) (lf 132506789224625) (lf 15637749927) (lf 15637749927)) (node (lf 136901614297269) (lf 3440975) (lf 136901614297269) (lf 136901614297269)) (node (lf 1504245711217672206) (lf 85772107743256) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 14698127515) (lf 133056612303075) (lf 136355683172466) (lf 14698127515)) (node (lf 1053944579064430763) (lf 68727597867123) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 139100906021045) (lf 3440993) (lf 139100906021045) (lf 139100906021045)) (node (lf 50033618231379) (lf 15369207836) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 1400975) (lf 1540279456911474710) (lf 14362787926) (lf 1400975)) (node (lf 270365) (lf 108807751488355205353373736) (lf 270365) (lf 270365)) (node (lf 102816619602099) (lf 2040049) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834057990151) (lf 3506545) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 1695887) (lf 1558296054712647754) (lf 14362001475) (lf 1695887)) (node (lf 125356406571176) (lf 68727060930667) (lf 125356406571176) (lf 125356406571176)) (node (lf 101717107957927) (lf 3195173) (lf 101717107957927) (lf 101717107957927)) (node (lf 58829979639883) (lf 3441021) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 118209782161559) (lf 8389369885) (lf 15369715802) (lf 118209782161559)) (node (lf 15637881001) (lf 1666395641519816786) (lf 15637881001) (lf 15637881001)) (node (lf 833265998702641304) (lf 3408215) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 113813011087502) (lf 113259898847256) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 1794203) (lf 1941733) (lf 1794203) (lf 1794203)) (node (lf 12685025453) (lf 9298276040562678857908) (lf 12685025453) (lf 12685025453)) (node (lf 1135011022027194524) (lf 3539297) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 102158438020455122562727954) (lf 1491118) (lf 102158438020455122562727954) (lf 102158438020455122562727954)))) (node (node (node (lf 1663147) (lf 118761685827734) (lf 13825949774) (lf 1663147)) (node (lf 270353) (lf 8855486620552901755048) (lf 270353) (lf 270353)) (node (lf 133053122248883) (lf 3260675) (lf 133053122248883) (lf 133053122248883)) (node (lf 126458200129735) (lf 3473779) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 114910844690577) (lf 121510733439179) (lf 119860592590926) (lf 114910844690577)) (node (lf 127005875314855) (lf 9298240007367613317292) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167352135846) (lf 3522881) (lf 101167352135846) (lf 101167352135846)) (node (lf 15772377291) (lf 83572547584016) (lf 15772377291) (lf 15772377291))) (node (node (lf 84628054252200188107210760) (lf 193520221224992) (lf 15436914790) (lf 84628054252200188107210760)) (node (lf 11745468587) (lf 134706483716275) (lf 11745468587) (lf 11745468587)) (node (lf 846779546229620890) (lf 3539287) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7583965263) (lf 133051108442136) (lf 7583965263) (lf 7583965263))) (node (node (lf 85837127663781805736280084) (lf 1612345298024710182) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96768768688294) (lf 16712114361) (lf 96768768688294) (lf 96768768688294)) (node (lf 614467) (lf 3506535) (lf 614467) (lf 614467)) (node (lf 133055269994707) (lf 14362722390) (lf 133055269994707) (lf 133055269994707)))) (node (node (node (lf 1171471) (lf 5973401625) (lf 1876154) (lf 1171471)) (node (lf 88521156264080) (lf 1630362445917470794) (lf 88521156264080) (lf 88521156264080)) (node (lf 12416622771) (lf 3547567) (lf 12416622771) (lf 12416622771)) (node (lf 15638012103) (lf 3424633) (lf 15638012103) (lf 15638012103))) (node (node (lf 15944596496403) (lf 120410617757850) (lf 119861129461846) (lf 15944596496403)) (node (lf 7046766601) (lf 1657386792259289136) (lf 7046766601) (lf 7046766601)) (node (lf 1515577) (lf 3342661) (lf 1515577) (lf 1515577)) (node (lf 1695823) (lf 117657408552976) (lf 1695823) (lf 1695823))) (node (node (lf 50029725442067) (lf 63229100089443) (lf 16644874360) (lf 50029725442067)) (node (lf 12550791339) (lf 134156727763122) (lf 12550791339) (lf 12550791339)) (node (lf 102816283967642) (lf 3490139) (lf 102816283967642) (lf 102816283967642)) (node (lf 132505178595533) (lf 12483526684) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 10805797007) (lf 127558852821158) (lf 10805797007) (lf 10805797007)) (node (lf 1450033) (lf 1711436585663037532) (lf 1450033) (lf 1450033)) (node (lf 11953940565911115726914) (lf 3441003) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 7852433429) (lf 15436464230) (lf 7852433429) (lf 7852433429))))) (node (node (node (node (lf 109962438312073) (lf 14832803989) (lf 16912859260) (lf 109962438312073)) (node (lf 10335993998) (lf 62129454243913) (lf 10335993998) (lf 10335993998)) (node (lf 132503030849705) (lf 139104664395965) (lf 132503030849705) (lf 132503030849705)) (node (lf 1630279) (lf 3408241) (lf 1630279) (lf 1630279))) (node (node (lf 11745239183) (lf 119311441666201) (lf 16644522104) (lf 11745239183)) (node (lf 1482925) (lf 1062978719843958954) (lf 1482925) (lf 1482925)) (node (lf 16443187381) (lf 3244315) (lf 16443187381) (lf 16443187381)) (node (lf 8560262142083443769480) (lf 3375485) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1252013892092182534) (lf 68725718605901) (lf 133055269191766) (lf 1252013892092182534)) (node (lf 12416589993) (lf 16174948529) (lf 12416589993) (lf 12416589993)) (node (lf 101717107875993) (lf 3490127) (lf 101717107875993) (lf 101717107875993)) (node (lf 114912858300615) (lf 11678187544) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 12550643867) (lf 893029) (lf 138555109113976) (lf 12550643867)) (node (lf 7315365933) (lf 68727329415253) (lf 7315365933) (lf 7315365933)) (node (lf 103916399599773) (lf 3473761) (lf 103916399599773) (lf 103916399599773)) (node (lf 63228026216531) (lf 138548935098396) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 1663119) (lf 1540279456911376406) (lf 1876150) (lf 1663119)) (node (lf 2214797329) (lf 136905372803303) (lf 2214797329) (lf 2214797329)) (node (lf 133602945179827) (lf 16913465584) (lf 133602945179827) (lf 133602945179827)) (node (lf 56630151012359) (lf 3359091) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 13892968591) (lf 1558296054712647706) (lf 15704342595) (lf 13892968591)) (node (lf 1368103) (lf 68727060930637) (lf 1368103) (lf 1368103)) (node (lf 101717107957911) (lf 3309861) (lf 101717107957911) (lf 101717107957911)) (node (lf 12175328519691929477186) (lf 3473789) (lf 12175328519691929477186) (lf 12175328519691929477186))) (node (node (lf 14429905047) (lf 139103053766869) (lf 126458467762266) (lf 14429905047)) (node (lf 15637749897) (lf 1666395641519816754) (lf 15637749897) (lf 15637749897)) (node (lf 1116994424494424216) (lf 3424599) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1712209) (lf 117657945423896) (lf 1712209) (lf 1712209))) (node (node (lf 14698373275) (lf 2007269) (lf 14698373275) (lf 14698373275)) (node (lf 15906250925) (lf 2039929) (lf 15906250925) (lf 15906250925)) (node (lf 499769) (lf 3359079) (lf 499769) (lf 499769)) (node (lf 120410953392339) (lf 1523886) (lf 120410953392339) (lf 120410953392339)))) (node (node (node (lf 909820593553129612) (lf 118211594469526) (lf 14362820694) (lf 909820593553129612)) (node (lf 10805813401) (lf 9150634525732254580904) (lf 10805813401) (lf 10805813401)) (node (lf 133053390684339) (lf 3326211) (lf 133053390684339) (lf 133053390684339)) (node (lf 7047028745) (lf 3506547) (lf 7047028745) (lf 7047028745))) (node (node (lf 7674638247921714299016) (lf 120960977617098) (lf 133054732320846) (lf 7674638247921714299016)) (node (lf 127005875364007) (lf 1974385) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352135830) (lf 3547567) (lf 101167352135830) (lf 101167352135830)) (node (lf 7315497035) (lf 11678122000) (lf 7315497035) (lf 7315497035))) (node (node (lf 101715631349911) (lf 193520221159456) (lf 15705350250) (lf 101715631349911)) (node (lf 129204361732267) (lf 133605898215603) (lf 129204361732267) (lf 129204361732267)) (node (lf 103366643826858) (lf 3359067) (lf 103366643826858) (lf 103366643826858)) (node (lf 5436465169) (lf 136349643374616) (lf 5436465169) (lf 5436465169))) (node (node (lf 121508719763613) (lf 128108608413863) (lf 121508719763613) (lf 121508719763613)) (node (lf 96768768688270) (lf 16712016057) (lf 96768768688270) (lf 96768768688270)) (node (lf 680003) (lf 3309929) (lf 680003) (lf 680003)) (node (lf 133055538430163) (lf 14631157850) (lf 133055538430163) (lf 133055538430163)))) (node (node (node (lf 43431850270727) (lf 48934106505241) (lf 15436562534) (lf 43431850270727)) (node (lf 10773348927599370633250) (lf 1630362445917470762) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685058227) (lf 3383707) (lf 12685058227) (lf 12685058227)) (node (lf 13490512009) (lf 3449251) (lf 13490512009) (lf 13490512009))) (node (node (lf 116560313417877) (lf 1810525) (lf 15369683030) (lf 116560313417877)) (node (lf 11879653543) (lf 16175177905) (lf 11879653543) (lf 11879653543)) (node (lf 8120639513) (lf 3342667) (lf 8120639513) (lf 8120639513)) (node (lf 1504246261309063238) (lf 119856431841296) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 155033018785810) (lf 133606435250403) (lf 16913309820) (lf 155033018785810)) (node (lf 129205167055019) (lf 1099011914909499570) (lf 129205167055019) (lf 129205167055019)) (node (lf 1548349) (lf 3318163) (lf 1548349) (lf 1548349)) (node (lf 132505178595529) (lf 10469531676) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 87971266216078) (lf 127558852591782) (lf 87971266216078) (lf 87971266216078)) (node (lf 7583703057) (lf 1711436585662906428) (lf 7583703057) (lf 7583703057)) (node (lf 1745097) (lf 3457387) (lf 1745097) (lf 1745097)) (node (lf 14564368595) (lf 15704899690) (lf 14564368595) (lf 14564368595))))))
set_option maxRecDepth 65536 in
private def p1871702 : Prog := (q (q (q (q (q (q (q (q (q (w 0x722234c0ff076d 0x6640e4446b839e 0xecc1b7446d839a 0x12e025821286df) (w 0xe7218ec31d0669 0x89c0c24335873e 0x11c61cf836488df 0x11d612c8473873a)) (q (w 0xcba23bc36f0735 0x5f404f833b06be 0x11e60608136865f 0x65223dc049026d) (w 0x3ea236c1cd08da 0x13c043447d81be 0x67413b829688ff 0xa5e09382ec84ef))) (q (q (w 0x6860cc81a10429 0xd8a240c0b704f9 0x20a241c3a90756 0xac1f644858062) (w 0x12260158406890f 0xda2245c31f074d 0xdac1a3448d86d6 0x123e1d98356868f)) (q (w 0x894237449186c2 0x11be1cf834e844b 0xd12249c3b30695 0x2dc09d449588de) (w 0x9461288184892f 0xea224cc49306c1 0xe9419643a98756 0x3da04fc09f0662)))) (q (q (q (w 0x10fc056432d8062 0xe9622f80ac8663 0xb6a24dc02b0105 0x440ab449d84de) (w 0x1bc043449f82b2 0xb401583f28943 0x129601580868947 0xc404344a780d6)) (q (w 0x12ae1d983408953 0x12be0e184ad86c2 0xd341acc3ab06b1 0x81c03c803e8963) (w 0x2dc07d40798252 0x7240ca80150253 0x113a103c02f0396 0x3ea227c46103ce))) (q (q (w 0x58420344b381ba 0x27c0a044b587b6 0xfe090803e813f 0x486134826f05b1) (w 0xe220a0c0dd01ed 0x86c20242d98636 0x3c4152431b87ea 0xecc1bc438981d6)) (q (w 0xe4e1cf839286f3 0xe3a25bc3b3071d 0xe6c179438f8916 0xbfc18c83ac8917) (w 0x4940ac4319873a 0xe8c188439d823a 0xe8e25b839a8623 0x9d41c883ab06e1))))) (q (q (q (q (w 0xea41c3437185a6 0xb4617282d0870f 0xbfa1c8c0350139 0x10404344b985ca) (w 0x98e13482628977 0x12f6006800f0551 0x122a25fc47305e5 0xacc15144c1850a)) (q (w 0x93e12782508567 0x3da128c38b06fd 0x3da261c0eb01da 0xeac1bd44c5817e) (w 0x204014809c86f7 0x131e15683008757 0x85c109819b0325 0xaee15682ba8993))) (q (q (w 0x2e21b9c39f06e5 0xc40e4439f88f2 0x6e60dc823888f3 0x53a1d1c3a305e1) (w 0x884178414f8142 0x38407d44cb85ca 0x133e01881cc899b 0xc02268c39f0275)) (q (w 0xce218fc31f074e 0xc460be80010622 0x4ea19cc0230105 0x44c0ae44d38226) (w 0xc1c095816c89ab 0x986134826089af 0x96226cc19b0321 0xdac1c644db83b6)))) (q (q (q (w 0x6e60dc823c871b 0x98a26ec11305c1 0x6ac188427984f2 0x8e400982368357) (w 0x8b418f8356846f 0xc7e156829c8623 0x32e065819f000d 0xd5e107849904b1)) (q (w 0x8b41bf838b06b5 0xdfe0d6835b8542 0x48e091812b02ad 0xa14111847505e5) (w 0x11d626280fa8717 0x1316009800b0391 0x137e117849104a9 0xda2270c09b0109))) (q (q (w 0x44c16d438d871a 0x96425681be89c7 0x139e0af815a89cb 0xd3e1a7847104a9) (w 0x9f2238c0e309a9 0x952148c0b50522 0x5ac1ed44e98446 0x13ae1208243080e)) (q (w 0x21a19ec33d02f9 0xdac1a944ed805a 0xdac1d8830086a7 0x4d2277c25506d2) (w 0x124412b44f18172 0x13ce08983ee8923 0x11be1b2846f0419 0x13d614980b504f9)))))) (q (q (q (q (q (w 0x13de175810f05b5 0x56227cc19104f5 0x340e444fb8256 0x83c24c82528393) (w 0x5f619d817c89fb 0xa3219dc051008d 0x2ee13882750176 0xa360e084ad04ad)) (q (w 0x140f481e50355 0x9d40df820b0516 0xdd41a0834b04e2 0xda41b0836b0766) (w 0x160c5825309fa 0xd72129c4af04b1 0x13cc1f6427186d6 0xd2e038823c8683))) (q (q (w 0x5721aec04f07d9 0x2c042436980d6 0x9ac13b436b8102 0xa5e137829684ef) (w 0xa52176c26f05d9 0x9ac14c429584d6 0xad613682b48533 0x7b20d7c175035d)) (q (w 0xac26641ed82ee 0x6ae0ba81aa8767 0x2002c21b0009 0xc4c0004317862e) (w 0x618a80008627 0xcaa18ac3370649 0xe641894325866e 0x61c280008627)))) (q (q (q (w 0xca20bec35f02f9 0xccc18b43298666 0x9961348264862f 0xd0a13bc0c504ed) (w 0x3ac0b6432b86b2 0xcde24a81c48667 0x80e16d820305c1 0x562119c4b10465)) (q (w 0x74042435980c6 0xe160f1823886bf 0x63e00f818f0385 0xc42195c32b0459) (w 0xbc2188c2ad035a 0x9240b083198632 0x1bc11d439985ca 0xac4157832e895b))) (q (q (w 0xae615682b8855f 0xbf2257c3fb0159 0xc18b42fd855a 0xe40f683490386) (w 0x8ea0f6c20b041e 0x120c12a4349801e 0x8ea279c2ff099b 0xfc02c44fd836a)) (q (w 0xa040ce827c89ff 0x11be23782548a03 0x5740ad811f0229 0x38c033815a822b) (w 0x14160c5820a8a07 0x4d2283c1f5046d 0x5a425745098226 0xfd410e83c68a17))))) (q (q (q (q (w 0x143e141827a8a1b 0x14460b1810d02b1 0x95a289c1e70a09 0x12341c04515871a) (w 0x146608981588a2f 0x142a15cc1d50571 0x44c278450b824a 0x146e030808289e3)) (q (w 0x95228ec4930415 0xa0c13f447388e6 0x14860ff81f68a3f 0xaf2291c353072d) (w 0x76c26d838d871a 0x14961db846909b7 0x82a293c1e70419 0x12c4108452983ce))) (q (q (w 0x88420244b1845a 0x13be12684ee8a57 0x212296c24d09e5 0xb9418c452f8092) (w 0x14ce03584088a63 0x130c08f80bf0159 0x56c0ae80fb01ee 0x103c1f6840901ba)) (q (w 0x3da05fc4870a66 0x56a29ac2a5057e 0x8c28d453781ba 0x14ee06f815c8a73) (w 0x57229ec0e302b9 0x2b229fc15b023e 0x90c26f440f881e 0x143e12d850e8a83)))) (q (q (q (w 0x3da2a1c16b02b5 0xc40e545458206 0x122e249848a8a8f 0x144a2a4c1d709c9) (w 0x144a19bc18b066e 0x9ca119c1e70466 0x4fc14282f308ee 0x44417582da84e7)) (q (w 0x61410282388223 0x47e08f816c830b 0x4cc0ae420581da 0x85223bc0fb05d7) (w 0x4407d45218a42 0x153606e81148a97 0x84c0dc819b0309 0x5407d4185842e))) (q (q (w 0x153e015847e8373 0x85a2a8c0b70271 0xaac15342178a42 0x7d4100823a8a43) (w 0x77c0ca41f58696 0x6760ce819483bf 0x1d20cac19b0329 0xaa201ec05d007a)) (q (w 0xaf203ac2a30376 0x93412a41bb83b2 0x154e037815a8403 0x124612184910461) (w 0x5722aac41d0159 0x2c07b455780de 0x156e035815a8ab3 0x15622aec55902b5))))))) (q (q (q (q (q (q (w 0x80c14b455f8206 0x75c248429785b6 0x35407a4491835a 0x11cc17845618206) (w 0x75c0d6828c88e7 0x6462808190851b 0x3d20abc12502ad 0x14522b1c0c70182)) (q (w 0x62c28e45158486 0x34c261815a8a3b 0xcd428f82f28987 0x8ec1fb436586ca) (w 0x122228fc23f0486 0x57c28584030972 0x10140ae815b0226 0x12bc1f780d90296))) (q (q (w 0xd8c1d481470286 0x75c007851f04ae 0x25c04d83db076e 0xb41f980810112) (w 0x122605f8087094a 0x12402b84870105 0x4740ab40578912 0x31c06080f282af)) (q (w 0x12262998056890f 0xf9e120824307cd 0xee41ee84910831 0x1ac0368421082a) (w 0x145420c449180b6 0x18403682bd07ba 0xee414281db012a 0xaf62138423083e)))) (q (q (q (w 0x40c08080b700d6 0x15c07b80fb01fa 0x142e01584890296 0x142c28ac06b07dd) (w 0x1ac2aa450b80ae 0x51c0a180570a16 0x15e02b80110912 0x109c08081450aa9)) (q (w 0x150404e8223006e 0xf7402b83c90112 0x85406581930332 0x24030805b00ae) (w 0x78c060800b010a 0x13c1f780b70992 0x1502004c06d0832 0xf7420c80090432))) (q (q (w 0x18402d84c903c6 0x2c042808900da 0x261f780b7009e 0x2426283910ab1) (w 0x184008805707de 0x26027800b010a 0x32e228822307a1 0x4400480fb07dd)) (q (w 0x75c12940098016 0x26004854e8287 0xfba0ccc1db0715 0x2440cc40098012) (w 0xedc1fe84010123 0xf720ccc405078e 0x6b40df41db8486 0x2600484088723))))) (q (q (q (q (w 0x53408e812502a9 0x145c150414d890e 0x90e12181ad04aa 0x5321e8c0dd0011) (w 0xf44035802b08fe 0xda20a6c0570012 0x5341f68009025a 0x12bc0b3809c87a3)) (q (w 0x121e1f680570292 0x100c11184eb0a61 0x10141e3840707ee 0x5ac0af8057027a) (w 0x8c2438057013a 0x21c040811d09a6 0x13c09d800902a6 0xd2208ec14d07da))) (q (q (w 0x20408e809d00ee 0x4ec0a980870046 0xfb40048057009e 0x1ac23f411d829a) (w 0xf4408e855a82a7 0x340a9411d8012 0x13c006808687a3 0xfb41e8811c890f)) (q (w 0x712004c009029a 0x934229411d8656 0x56a0a6c3e707c6 0xcae0358083001a) (w 0x95a1a7c34f0a4d 0x3407c43d183aa 0x31e06380c10ac6 0xf8e1058495037d)))) (q (q (q (w 0x8e2118c1ad0461 0xa4c13e43e780d2 0x12560f384b08913 0x142e21382210791) (w 0xf5e10d821d07ad 0x3da1e7c223079d 0x68e0d18295058a 0xa561eb83cf0891)) (q (w 0x4d207ac00d01e9 0x3d407c4117822e 0x149c29182d281eb 0x68c0e542c583ce) (w 0xb1c07b419d833a 0x5020d1c4c50022 0x62c1ab41418056 0xf3e0358086858f))) (q (q (w 0xf5e11f82390299 0x672133c267055d 0xbb416d419d88ea 0x7425d42af8406) (w 0x10ec0eb83c285b7 0x11e40ef84ce85db 0x64e0c9821483bf 0xa6210ac0110ab1)) (q (w 0x83a14cc27d0a02 0x10ee0c582850916 0x98a25dc1d5058d 0x12404042d785ae) (w 0xa8c03a82b48a03 0x6460c8828080eb 0x112a0d9c1b308d9 0xa8215ac44705ca)))))) (q (q (q (q (q (w 0x75c1634517835a 0x14c600481368a47 0x1a299c22308e5 0x9dc0e54007834a) (w 0x13409b41a581f2 0xa5e089829684ef 0x2b22a0c2690159 0x59c0ad4559821a)) (q (w 0xe1c15d45658ab2 0x42407b42bb898e 0x15962b2815c870f 0x159e0b1810d02a9) (w 0x159a2b4c2210a4d 0x3bc151456780ce 0x32414c40ef80ea 0x15ae05b81348533))) (q (q (w 0x4dc09c80b50ab1 0xe3e1c784b88adb 0x120e12a84830971 0x15420f6c18b03d9) (w 0x158c2a0456f809e 0x5242a0415782ae 0x5940ac4145828a 0x13ee27d84e282cb)) (q (w 0x2b20d2c0310349 0x7c40c2445588aa 0xaa416b815c830b 0xb5e1a5807101c6) (w 0xa5e14b82f509c5 0x3be15182bf01dd 0xe1a15fc11305b9 0x29c0a742f5804e)))) (q (q (q (w 0xe1e0778140829f 0xc2c20b83f501be 0x158e221825b088a 0x1d407780f10ab9) (w 0xfd403ac0df0546 0x156a077c417056e 0xfd406f82a3060a 0x110c2b1841701de)) (q (w 0x1c40f940ef84b6 0xf840318338860b 0x158e00780f68abb 0xaba182c30502b1) (w 0x80c18283030256 0x1034271811309ba 0x9742238571882e 0xcc2077c25b01de))) (q (q (w 0x50418280b101da 0x137414b82e9026a 0x111c08884e30226 0xfd403a844304ba) (w 0xc34184840d082e 0xef203ac25b01de 0x22404a808d0aba 0x44605b80f481df)) (q (w 0x44424080b70531 0xac03584c2852f 0x2dc17b81350ab2 0x103427a83f50902) (w 0x1d4220825b087e 0xa5c1fa4299882e 0x1d4220825b081a 0x64215bc2b70532))))) (q (q (q (q (w 0x2dc16182c1034a 0x111420683f50902 0x1d42208299056e 0x1242a8407584b6) (w 0x53c06e8156834b 0x55e089849e829f 0x3da14cc02701f1 0x6d416b42b781c2)) (q (w 0x44c035853a8583 0xb0e1fa840d082e 0x103416bc0b70765 0x98c1c342e987ea) (w 0x105c06f82c305d2 0x1240a742c387ea 0x98405b84d30a12 0xfd420684170ae2))) (q (q (w 0xba602b847a829f 0xb3c12a810b052a 0xe9c1d884b7091a 0x41c2b142cf8972) (w 0x94415080d10aca 0x78c0d482cd072a 0xf8403483e70476 0x8fc120824d087a)) (q (w 0x53c22382b5059e 0x1d421f830d0892 0xb0c22183f5081a 0x53e20b80ef05f6) (w 0x6a40e784790865 0x123418f825707a2 0x131c1d383b106f2 0xb0c22183f500ea)))) (q (q (q (w 0x111420b80ef05f6 0x3740ae40ef829e 0x1034167c113056b 0x90421e806907ea) (w 0xbde12683e1082e 0x111c169810b0569 0xc7c1be82f70726 0xf9c11d81e30352)) (q (w 0x93421e83e100d2 0x1114077823f0482 0xfd420b8075029e 0x1d617d82c30886) (w 0xfd420b80dd06d1 0x105c06e83f481df 0xb0e01580fa829f 0x5a42ad42f78162))) (q (q (w 0x3bc0a782f70ab2 0x105c21f840d07ea 0xf84031853681df 0x1d40af841702c2) (w 0x1d61fa80ef0896 0x21a077c0b30911 0x80c0f9414f80b6 0x2c408b420385c2)) (q (w 0xb86102815a822f 0x572033c0670ac9 0xafa17bc1590666 0x90417f430583c6) (w 0xda6149827e8667 0x96412081d70869 0x40407b437d84aa 0x41405880f8870f)))))))) (q (q (q (q (q (q (q (w 0x100c28983fc8727 0xf421cac3f707e6 0xefa1c6c1d5071a 0x5921dec3c30482) (w 0x17a0b2c0ad0ab2 0xec193c313064e 0xefe12d82748077 0x7b6255849303d9)) (q (w 0xdc2061c0c30171 0xefa1b8c18b04ba 0x3c415143bf815e 0x3a607480ac8787) (w 0x9da1f0c0490271 0x10e2026c04d09fe 0x2b213bc3cd0446 0x88c21343cd889a))) (q (q (w 0xf0411183b4881b 0x95412b827703ae 0xf64111846684ef 0xf6620683c88783) (w 0x96412a824105d9 0x9dc12083c085db 0x11c413042ed85da 0x103625e81b28783)) (q (w 0xef422980cb06f9 0xee2065c27705da 0x109c20f84230122 0x76e0ed84188123) (w 0x9de1e4821d082d 0x612048c0910791 0x4860f8806d0242 0x14c2003c0cf000d)))) (q (q (q (w 0x26429c40cf809e 0xbb608684fa830b 0x7d20d1c02f0345 0x1f40a9437d801e) (w 0xef614284da80fb 0xb12219c04f06d5 0x42c0aa443584ba 0x10e6285841682ab)) (q (w 0x10f620c824907b9 0xee221fc241069d 0xef6211841f077a 0x6ca20bc21b082d) (w 0xac0a9402f805e 0x45e05181168367 0x98220bc417084d 0x2c407a4441836a))) (q (q (w 0x9601282b68887 0x6661e3813f0331 0xaba15bc0930791 0x11c413082af85da) (w 0xe7c26942ed8226 0x124253439f8226 0x1240158084888b 0x9c270444b8112)) (q (w 0x904266833288a7 0xee407f83bc8667 0x1ac1c283f6877b 0xf3c0208569041a) (w 0xa411f815307ea 0x124c24683f309d2 0xe2c1cd83a103aa 0x24c09f819905e6))))) (q (q (q (q (w 0xff41428403078e 0x66603585008053 0x25429242f38136 0xa1401482f3076e) (w 0x147c1ed402987fa 0x22404b8469071a 0xbcc251800b001e 0xc6c1e381530866)) (q (w 0xff414280290446 0x80c183823a8053 0x574130801509c6 0x1ac0acc47102b2) (w 0xc3c0148113019e 0x56c0b481648053 0xc1e015847685e7 0xe1606e84a700d6))) (q (q (w 0xe860d984450529 0x6e2014c3850051 0x11e40c38273015e 0x73c0ea84150a8e) (w 0x4fc048838b004e 0xef2048c41f0792 0xfbc048804908a6 0x3fc15e40918052)) (q (w 0x1242a784530772 0xada0dcc3d9082e 0xfbc0dc80910896 0x41407940298052) (w 0xbcc0b58133013a 0xac29b815d0106 0x129c22c80dd00d6 0xa42118401088a)))) (q (q (q (w 0x44c0ac4029861e 0xbcc06c81648123 0x342a1809c82b3 0x1ac04380810046) (w 0x78c11f846e82cb 0xed20dcc23d0476 0x25404985010672 0x1241e242738112)) (q (w 0xa420242bd80c2 0xa60148427070a 0x1d2048c09105d9 0x72c2498187041e) (w 0x27412a81e106c2 0x21c0208049052a 0xe520e5c02d0106 0xc6c1fa82550932))) (q (q (w 0x12404e41cb8396 0x374253849b05ea 0x72c185814c83c3 0x5520a6c1e10122) (w 0x9741a782c509d6 0xff420183ff07ea 0x5404b8041052a 0xb4236851b010e)) (q (w 0x62c0d6854882ab 0xffc1fa83f3076e 0x14020e5c3fd0636 0x5423b41e1812e) (w 0x11b40aa82f3810e 0xa4048814d005a 0x37418384a682ab 0x6140aa81cb060f)))))) (q (q (q (q (q (w 0x10da0aac029029a 0x83c293844f0316 0xd8403a8493041a 0xacc04380cb0082) (w 0x55407184bd081a 0x78414a818504c6 0x2460148091029a 0x11d42b381030799)) (q (w 0xfdc06e802b0282 0x246014814d0122 0x7dc0bf81ff0325 0xb41cf80cb8992) (w 0x24423f854f009e 0x50600a81c88123 0x37c130830b055d 0x10a20a6c11302ba))) (q (q (w 0x10423782410616 0x1d420b808703ce 0xfbc212854f0056 0xfba0aac0290122) (w 0x41c05641938122 0x43c09980f90ac2 0x14cc0f182e305be 0x1041e4846f027e)) (q (w 0x12940248075082e 0x72620e854f0056 0xc2c13084290482 0x7de2a780748397) (w 0x24401481cb0325 0x12f404341cb82aa 0x1412d81c883ff 0x1d4017841503ae)))) (q (q (q (w 0x107c1f584130836 0x90407082f50772 0x162a7830b0852 0x7da157c1070885) (w 0x140c941f78436 0x24401481550396 0x5560b78472800b 0x10a417282410666)) (q (w 0x1420c416f884a 0x540fa40058122 0x6d40fa40918aa6 0x6d609f83a28327) (w 0x7840f183c7059a 0x13cc1ed823f07ce 0xff412e82e50a5a 0x72e20183ff080e))) (q (q (w 0xace0fa800f05e5 0x14048815f0396 0x139a179c0050326 0x6cc23f81cb001a) (w 0x1416082f3000a 0x7bc061804c8397 0x13c0f0804b0272 0x8641e3831b0012)) (q (w 0xe840e58223000a 0x12e014830b0396 0x554241404d87de 0x6d41e4415585ca) (w 0xf740f181e1059a 0x55411f824d0472 0x10a421082e504ba 0x13f20dac41f084a))))) (q (q (q (q (w 0x10942148155047e 0x7dc002804b036a 0x12e014830b009a 0x77c1b0851d0829) (w 0x107c11f823504aa 0x67c02c404d83c6 0x10429140598336 0xbd425284150772)) (q (w 0x1d420f80150362 0x86c1f7802905da 0x8ec0f882ed00ea 0x556002804b0472) (w 0x66e02582ed07dd 0x8fc11e84410391 0x13403a419f85da 0xa40cf81f1082e))) (q (q (w 0x5540cd800505da 0x16014830b0096 0x1361f7804b80d6 0x556025816f0831) (w 0x68c0b7c04f0195 0x140aa821b00ea 0x140368029009a 0x11b20aac0290616)) (q (w 0x12440cdc0130016 0xfbc030801105ea 0x67e02580050052 0x157c2aa810f019d) (w 0x67c0028011055e 0x12c0148155009a 0x2c00885348097 0xa4002804d0026)))) (q (q (q (w 0x24c1da40058096 0x9cc002404b812a 0x23404982bc809b 0x134044800b010a) (w 0x2e2028005800a 0x9042338159084d 0x136157845d069e 0x119404ac14d084d)) (q (w 0x1040248295009a 0x2c2a784a50892 0x1422882730052 0x2442438552809b) (w 0x153c1598426829b 0x14014800b012a 0x1c40fa404d809a 0x1b41a4808680e3))) (q (q (w 0x4fc1cc4095809e 0x67e0d8807082ab 0xaea0d1c161098d 0xf720dac16101fe) (w 0x143a0e4c3c90116 0xe4414e82b9030e 0xebc255837905b2 0x131c15681d5074e)) (q (w 0x6b418f41cb835a 0x7be08480f883bf 0xea0dac1d90369 0x7041168231003e) (w 0x95c1b084ab091e 0xda201dc1ad03ae 0x12341e841c18166 0x7d6002842683e3))))))) (q (q (q (q (q (q (w 0x131a0fbc1a90459 0x1a42b24219847e 0x86e0fd826680d3 0x14f2111c02b0a89) (w 0x754129423580d6 0x8f61d580868473 0x3ca10cc15f0431 0x11d405640f3840a)) (q (w 0x83a102c0dd0986 0x1bc1be424d8932 0x99e21980be84a7 0x56a139c1cf037d) (w 0x54038429d82d2 0x8cc00e814e8567 0xacc072414f866e 0x56603581588467))) (q (q (w 0xace21284950831 0xe1a15cc1e70421 0x75412c40d781ae 0x80625f82008577) (w 0x7460e981d10679 0x87412c84990a4d 0xa62a8802883a7 0xd620a7c1ad029d)) (q (w 0x38c2ad42bd82d6 0xb960ea838a859b 0x73c176c18706ad 0x40e08180ac85e7) (w 0xa9215cc18b0571 0x10d41fb40db81b6 0x100c1fa83ff07fa 0xcce01684b2861f)))) (q (q (q (w 0x4cc199804f061d 0x143408581130082 0x4cc1998049009e 0x6c00c809c866f) (w 0x27417080368033 0x1e03580070106 0x364035826b0ac9 0x6400b81c7000e)) (q (w 0x9ac0ac80ad01b2 0xcdc140827d09ea 0x4cc086802d0106 0x44c132806b0092) (w 0x644286830e800f 0x124027804104ca 0x42c0898133000e 0x1c06e82c2800f))) (q (q (w 0x13ac1a740078266 0xf1c1fa850d0126 0xb3420183f7002f 0x10408980070766) (w 0x1e024804f0266 0xfcc1fe821d0975 0x3ec0c88401078e 0x20c0cf808900ea)) (q (w 0x244132815106fa 0x12403580070326 0x4cc0208113009e 0x37c1514007861a) (w 0x6e12682548033 0xde060839d0159 0x74a0e3c0b70321 0xf1c00a83f708d6))))) (q (q (q (q (w 0x10402483f50122 0x224016808708fe 0xfbc28a832b02b6 0x8f2048c3f30806) (w 0x13b200bc0170082 0xd740b241d38092 0x100c0e9801702cb 0x67a00bc3ef02d6)) (q (w 0xfdc0e983ef02ca 0xfcc0488515002e 0x78c18182dc802f 0x143400a851f08de) (w 0xfd404380410092 0xf6c067808d09aa 0xfbc28c8113057a 0xfbc03580170946))) (q (q (w 0x24629582c4802f 0x67c1fb850d087d 0x10420383ef0596 0x20c044804f07ea) (w 0xd5a0b2c3ed005a 0x7340e781870a1a 0x135400a80890282 0xfd404181650806)) (q (w 0xfbc020804f005a 0x14540e984ed07da 0x5e1f683f3002e 0x13c01780e10251) (w 0xbac199402d8062 0x5c05f806b01ba 0x133c1798478805f 0x109421f842882cb)))) (q (q (q (w 0x98402682030612 0x3ec09484190266 0x59400980150362 0x12c017807504ee) (w 0x1040278049005a 0x4e00b8031017e 0x66a017c0610951 0xbc04e80570aa2)) (q (w 0xbe01880850952 0x89411481dd0051 0x123c11781e30426 0x2740e7825706c2) (w 0x184262841903b6 0x1074017800900da 0x21404484a900b6 0x2fc00984a70062))) (q (q (w 0x4a40cd4013802e 0xd407c40298022 0xbe09480b70282 0x1d41eb81230565) (w 0x13427b830905f2 0x5fc0c081f3015a 0x151c1038187032a 0x67408080350262)) (q (w 0x540d8832d01f6 0xbc130846d0352 0xb40c28029090a 0xc41c98041009e) (w 0x85401a84c48053 0x4c01484a9010a 0x4e05f80170062 0x4c20a84a7002d)))))) (q (q (q (q (q (w 0x128c25984148053 0x3741758013002e 0x4c20a802900d6 0x2b2009c017017e) (w 0x1c09c40298886 0xbe2a0849c805b 0x44c26a80eb006e 0x4ec28c81250182)) (q (w 0x4d2018c113026e 0xbc056402d805a 0xd606a8222805f 0x4a01bc11d0025) (w 0x1bc0c940c18286 0x3ae146801281ab 0x4a07cc2c70025 0x12ec00940fb8876))) (q (q (w 0x47612180128203 0x812091c06b0299 0xbbc002413180d6 0x4c60158130800b) (w 0x109a09ac2410395 0x10a20a0c3c9027e 0x40a0a1c3dd02c2 0x2641dc4103820e)) (q (w 0xaec24c8504820f 0x58604683c4829b 0x59608f80f1054d 0x4c20b5c1130405) (w 0x37403581318a7e 0x50a0c0c3dd07b6 0x6020c9c15f02ae 0x554202418187ca)))) (q (q (q (w 0x10120aac3db078e 0xa3c1d381958972 0xc441168401091e 0xf6c25a81ad0492) (w 0x108a0cdc2fb07fe 0x68c0a0819d861a 0xde418e83a702e2 0x10f40e485170706)) (q (w 0x34406e842107ba 0xac0c980fd0252 0x4c115804901ea 0xbec05b826504b6) (w 0x158409a84228327 0x43c2108143015a 0x154424b84d3018e 0xbec00982650326))) (q (q (w 0x2dc1d980b704d2 0xc141ad4135817e 0x135417b80d10256 0x6b4089815700d6) (w 0x92412f83ff0026 0x4d41ed83ef0806 0x4d605f82fb04b6 0x100c08980cf02d5)) (q (w 0x6f40c8419387de 0x6c605b819f8026 0x6440e5c0090add 0x4d40c981cd816e) (w 0x4c0de822b017e 0x4c0de81cc826b 0xc3414a8154839b 0x79c1ff83110802))))) (q (q (q (q (w 0x12d41ed824907ea 0x4b411a815585f6 0x7341f78057033e 0x15620e7c013026a) (w 0x8d416680e30786 0x1620e9c3fb016a 0x124174817f007e 0x66c0aa84f904f6)) (q (w 0x79c0e7819f03a6 0xfbc00981bd07ea 0x3aa01fc135039a 0x99c04483db0492) (w 0x3ac0e983fe81d7 0x54c00e8023076e 0xfc004804f0272 0x85a01fc1cd07de))) (q (q (w 0x24027813904f2 0xe2413881f681d7 0x42c16982cd072e 0x8d20a9c1370ada) (w 0x512096c3ef025a 0x6a420282ab01b6 0xe9c11684cb0602 0xe5c25b82710736)) (q (w 0x4b409d810b05a6 0x54c09e8057078e 0x92425a826904b6 0xfd40f3826507b6) (w 0xb2c01f83ef01d6 0x36e09a822b05f6 0x8d408580070121 0x36c0208049078e)))) (q (q (q (w 0x8ac1f780eb07ea 0xb2c01f826504b6 0xfc13282d7026a 0xfe05f81350596) (w 0xb3c048c2650399 0x36e05b80630766 0x7c21181ef0771 0x6340df81c503a2)) (q (w 0x8c402f83270652 0x7a41c0834704e2 0x3441bf851703ca 0x6c412d802b0252) (w 0x2dc0098421035a 0x1d4209841b07d6 0x2dc06d83b30396 0x114193401f80e6))) (q (q (w 0x79c1a784df0086 0x123404982548087 0x96c28b83810a1a 0x13540c980cf01a2) (w 0x4c11582cb0682 0xfbc03181e1078e 0x364033405f87fe 0x24027856d0142)) (q (w 0x10e286804280cf 0xc404084030112 0xf1c1f483f100e6 0xfd41f7806303c2) (w 0xfa41f880428103 0x17a021c3f5078e 0x23c021840308e2 0xf1c0338185076e))))))))) (q (q (q (q (q (q (q (w 0xfec1f7806303c2 0x2fc01f8073003e 0xdbc1df401f8482 0x6a41d980e10552) (w 0x954272842106c2 0xee413b81d70076 0x1cc0448099012e 0x1d40c5841307d6)) (q (w 0xadc13b801a8077 0xec03f80410092 0xac03a818b0482 0x107c20480610a9e) (w 0x13200dc01f0026 0x374252815d000e 0x7c00d80bf00c6 0xdc16d84b08037))) (q (q (w 0xdcc0ef80ba806f 0xd0c1a2837706f6 0x87c11081c502fa 0x974043814f003a) (w 0x79c01b8245048e 0xee00981ad0316 0x3ca01fc18b0929 0x1ac29b815d0266)) (q (w 0x6c17d802b01ba 0x7c41d84043894e 0x2fa02fc4c7009b 0xb8c18c40438086) (w 0x10e4213814105be 0xacc27b810f03c6 0xd40c580ad006e 0x12403d8075055e)))) (q (q (q (w 0x4c1158041009e 0x124201ac41d0812 0x6f425282150212 0x107c01a829b0026) (w 0x10c0a1822b087a 0x6b4044801b05f6 0x7c14d82610026 0xd402f8422806b)) (q (w 0x50c115843d0026 0x22400d82fb0086 0x2240268012806b 0xa2408d809e809b) (w 0x6ec0288171050a 0x4c1dc809d01fe 0x17e044841b07d6 0xa1c144821b0459))) (q (q (w 0x3f4152838d0352 0x155408c802501c2 0x17c01380d70726 0xd9c18e848f05b2) (w 0xac41e8836d06c2 0x13418082ff0556 0x102400f841f0026 0x8ac21e841307d6)) (q (w 0x22400d82fb0286 0x9602180350842 0x102400f830d03e9 0x9602180250846) (w 0xc34211835f0471 0xd84249820f0082 0x6c21e81c904aa 0x107c03a818b0456))))) (q (q (q (q (w 0x10cc13b8013003e 0xd60218409004a 0x3f416481ab04e5 0x5c4141828b0846) (w 0x109c0a0820105ca 0x83c0fd8045006a 0x12ac249803d0a0a 0xd84155831d064a)) (q (w 0x95429684ef06da 0xf7420d83eb04ee 0x62c0a1822b087a 0xbec012843300ea) (w 0x4c00f841f0812 0x10c1e4801b0392 0x1024024836a8037 0x6e02180250036))) (q (q (w 0x6c1f7819907d9 0x79c26483f4804b 0xd600981bd03c6 0x21c0c4801d0385) (w 0x8b402d805d0356 0xbfc1738035045e 0x12ac24783a9031e 0x75c12b836106c6)) (q (w 0x94044809b076e 0x4c024839f0806 0xfbc00f83fd07da 0xbec25a83e907f2) (w 0x9600d83db0492 0x5b41b882cd07fd 0x2e406580a107ea 0x4e4085810d015e)))) (q (q (q (w 0x6f41158035026e 0xfbc1fe83ed0026 0x148418040358596 0xd341ff83a901c6) (w 0xdc10881a9035a 0xd741fa818b03ce 0xfbc1fe80130082 0xf6c12482fb096a)) (q (w 0x7c16582630036 0x340b282cc807b 0xdc01d81a907fe 0x241fa818b03ce) (w 0xf4043803509a2 0xfb400982cb04c6 0xfe41f7801f07fa 0xf1c12482fb07e2))) (q (q (w 0x9600d83db004a 0xfb420183c10325 0x8ac012803587de 0xfbc035801b003e) (w 0x5bc1fa40258036 0xb2c1f68013037a 0x1c0ca4037806a 0xffc281823502be)) (q (w 0xfc1a681ad0752 0x62c1f680410422 0xdc0f3801307fa 0xfbc0128063006a) (w 0x904115801f0036 0xdc10482410102 0xfb41f7802500c6 0x6e115801f0036)))))) (q (q (q (q (q (w 0x7e09f822101f5 0x10940ae80dd0805 0x109429b8402804b 0x119400f83d48077) (w 0x104024800708c2 0x111c01584a70252 0x100c0a884110366 0x7e01284250076)) (q (w 0x7c01dc06b0849 0x10940358024803f 0x14dc0a880f6804b 0x116c086802b0206) (w 0x118c01d8025084a 0x7e2018411003e 0x40a012c0b70009 0xee2b58111021e))) (q (q (w 0x34411d821902b5 0xab418f829f0352 0x12c0c28160807b 0x10e036849a807f) (w 0x21a022c45d0261 0x24c01f404b804e 0x13600d8428807f 0x7a02dc10f003d)) (q (w 0xb2c132405d85ba 0x19e16a801e80bf 0x7a039c2cb03f1 0xb2c131407b8226) (w 0x2061a0801e80ff 0x141a04bc471003d 0x13c400f40998596 0x27e165854c8137)))) (q (q (q (w 0x7a05dc4e3003d 0xafc00f40d78a12 0x386165839481b7 0x45a071c121003d) (w 0xb2c12940eb8596 0x32e16580ca81e7 0x1c207bc2cb0245 0x55c00f40718596)) (q (w 0x35616580d481ff 0x8ca081c4d5003d 0x146400f41098596 0xbe017801e821b) (w 0x452018c031003d 0xe7c00f410f8596 0x24616580908227 0x7a08ac16b003d))) (q (q (w 0x153c05f401f8076 0x6c1fb403b80d6 0x13420c4117880e 0x46e0ea84e4809b) (w 0x2ce05981050531 0x7540f681fb0a09 0xe3c16841058926 0x27e035809e8243)) (q (w 0xfda091c47d00bd 0x124c043852900de 0xd5c1b0801d0082 0x24c0ea82bb0472) (w 0x8840c3812d802e 0x2d4066840504fe 0xc2c20083f50292 0x56402b83c707da))))) (q (q (q (q (w 0xd92066c3ed07f6 0x24c09682bb030e 0x5e09f8221002e 0x56405a802d080a) (w 0x3342b68049078e 0xfec1fa830b0802 0xecc02f40cd87da 0xc2c05b8309052e)) (q (w 0xcca066c0cd013e 0x71a04fc09f016e 0xac05f80b70246 0x5c1e3409f813e) (w 0x13d40248401080a 0x156404380b50522 0x4242ab80f3021e 0x1bc1fa83fb00be))) (q (q (w 0x354066809f022e 0x5e066809f022e 0xfc22c821d0299 0x4c222830b07a6) (w 0x79c135848108aa 0xcc4134826f0176 0x2ac054841d0366 0x113400d845f014a)) (q (w 0xde41d4803c8037 0xd841b183a508b2 0x87412a8309061a 0x8fc1e9845d0126) (w 0x1bc04c8445000a 0x6cc19881830036 0x9b400c845704ba 0x115420e826f0176)))) (q (q (q (w 0x2a4134826b0902 0x103c25780ab014a 0x6605480ab014a 0x83200dc1bd0025) (w 0x64127403d8916 0x1be00c80ac807f 0x1a2049c0190ad9 0x640ac40698032)) (q (w 0x27e00c80e88133 0x7a014c0190051 0x13c07140198032 0x3fc0928092803f) (w 0x16c053849701ca 0x102c2a783f0814b 0x11141e5406180c2 0x102c1f88413043a))) (q (q (w 0x34c288806e8153 0xeec17a80270726 0xf8c0ea81d70862 0x104c1f880630152) (w 0x184216801b0856 0x102c0bb817502e6 0x37c150842e8037 0xeec12882f501a2)) (q (w 0x46c0eb83510862 0x10b405483e30416 0x4c20983f10366 0x5dc0bc817502e6) (w 0x6c1ef808d0816 0x10041c284228037 0x18e185842280c3 0x18a021c04307dd))))))) (q (q (q (q (q (q (w 0x44094841f01f6 0x2140a084390082 0x13421980750a5e 0x102424d84270086) (w 0x461f7802b07de 0x10e021804d0612 0x9540eb810703b5 0x144c249836104b2)) (q (w 0x10c04480130456 0xc342134063883e 0xee401381ef004a 0x124c1b0825903ae) (w 0x961f784090026 0x9e1f7806d0095 0x194191833b0139 0x7400180870002))) (q (q (w 0x10401383b90182 0x94105820f03d6 0x107c0c5808907d6 0x9620c801b0026) (w 0x11c01980510139 0xc8419180650042 0xc1898001010e 0x4040f5801d0082)) (q (w 0x94030814d0472 0x4c0c580630832 0x10c04483eb0812 0x1292000c01b083e) (w 0x13c065801d80da 0xfbc2048013037a 0x7600e83ee8043 0x400e804904ed)))) (q (q (q (w 0x76204802100ea 0x74012c3090099 0x8403a8001082e 0xcfc17e81ae8003) (w 0xea418b817b0496 0xe4001810503da 0x46c07c836106c6 0x75411c814d0576)) (q (w 0xe00d80130316 0xa00ec14b07c1 0x10a41f5807504ee 0xc240ce804d0456) (w 0x400f80248007 0x1b404340218812 0xfbc0158309009a 0x9c0248002804f))) (q (q (w 0x420f80430112 0x7d4000c4090042 0x1040dc40038812 0x21c03a8277002a) (w 0xac036801f0252 0x2dc00e80430112 0x94204800307de 0x7e1d98090803b)) (q (w 0x102400180b7003a 0x6dc197401d87de 0x39c0cb80bd03fa 0x14c14f82a105e2) (w 0x9441cd817100aa 0xd44249831d062a 0xfac106803d06aa 0x108421380890836))))) (q (q (q (q (w 0x1d408c80d101fa 0x2940208043082e 0x152c23f819104b6 0x5041e48013037a) (w 0x4a404f805b05d2 0xecc04880f50056 0x102400183ef016e 0x17200dc01b003a)) (q (w 0x15ac093801b03c6 0x4a4048809f00b6 0x2dc01583b301ea 0xe1f784090006) (w 0x9fc04781d905d9 0xf2403080750872 0x642b780c90082 0x31c0148551034a))) (q (q (w 0x28405180130122 0x2cc1dc84090162 0x2c41d9800307de 0x6e20483ef0006) (w 0x15bc26c806705f1 0xa4c0e080eb0ad6 0x6f400d80ef0292 0xc1f784090026)) (q (w 0x10e407d80608037 0x13c157814100ea 0x2c409c80410092 0x109c1f784090006) (w 0xb94009401d883e 0x8604483c9084e 0xfbc20482af0005 0x1840108010804b)))) (q (q (q (w 0x7409e8147004a 0xc00d841f0002 0x14340dc40018812 0x58c08b81810116) (w 0x541e383f50132 0x2d402080d9005e 0xc4081856b05d2 0x1ac086807b01ae)) (q (w 0xc6c27740038002 0xf6c0038089055a 0xffc2508083080e 0x3c0af82f70222) (w 0x5a40b380ed01aa 0x1cc03880f7014e 0x40358003002e 0xcd409f84ca8023))) (q (q (w 0x1c1d683c7080a 0xf6c25081a30092 0x1a407983ff047e 0x45c20380d5046e) (w 0x28400880d90132 0x1e1fa8001002e 0x36404c8557022d 0x400b80a1000e)) (q (w 0x1c05b801e800f 0xbac06c806e800f 0x2d407f806b0256 0x36c03d80d7026e) (w 0x1e0008011000e 0x3cc06c82eb0941 0x26408b8003002e 0xe000806b016a)))))) (q (q (q (q (q (w 0x17c18580d5022d 0x400180d7033e 0x62001c00700c2 0x18400180b7003e) (w 0x4842024003800e 0xffc0da8061061a 0xf6c0f1823f054a 0x12b41db815f01e2)) (q (w 0x8c07b80690696 0x11fc08b8407001e 0x28406c807d0132 0xec049810b0102) (w 0xc0278433019e 0x69a001c0010026 0x27411381a100b2 0x1e403b811f007e))) (q (q (w 0x25407b80a1018a 0x11fc01b80230172 0x4e4089807d0186 0x13c21980cf0076) (w 0x1e00180010412 0x3e00080f30941 0x79c1b881ff07fd 0x1c1fa800f07ee)) (q (w 0x1ac03f801307fa 0xc268810b0002 0xfdc0848556801f 0x9d41ba83530572) (w 0x4cc11a83ff04ba 0x2e4050800f0082 0x1c1fa818b0002 0x2bc009800307fa)))) (q (q (q (w 0x1c016800a800f 0x135a003c0030002 0x2ec041823b00ee 0x40c130800d002a) (w 0x2840358097006a 0xc000809b01fe 0x42538007800e 0x1c15a80008017)) (q (w 0x4035800b0266 0x3e03580008017 0x3c06e80050089 0xc000800b005a) (w 0x242864003800e 0x2003c00300ae 0xc00483f5094e 0x2c09782b48017))) (q (q (w 0x241fa800f0002 0x374000400b8006 0xaf408e83da8023 0x45408b83f704b6) (w 0x8d41ff80030012 0x1400b81b90002 0x1bc0a484050442 0x4bc04480d9002a)) (q (w 0x21c041839d0082 0x2c00780090002 0xc02b83c701a2 0x130403040058022) (w 0x45c070830b0926 0xc09e8013037a 0x12008c3fd0016 0x3540084005801a))))) (q (q (q (w 0x12bc0a484050442 0x15c1e381030012 0x3c002839d0016 0x45a006c0030002) (w 0x56c00681690582 0x360078001000a 0x3cc1fb8007029d 0xc00480010026)) (q (w 0x40c04383ff0016 0xff4002800f0002 0x5740004007801a 0xa7407981168017) (w 0x4bc0038017010e 0x1408180090016 0xe0008003001e 0xc00783070001))) (w 0x17e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871702 : (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) p1871702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h69 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u98 Z2148 98),(R Z4030 u23 23),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R (R Z2646 u119 119) u123 123),(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨Z1211,(R (R Z3201 u61 61) u64 64),Z1211,Z1211⟩,⟨(R u98 Z1737 98),Z3808,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R (R (R Z321 u5 5) u15 15) u23 23),Z2233,(R Z4060 u29 29),(R (R (R Z321 u5 5) u15 15) u23 23)⟩,⟨(R u82 Z906 82),(R (R Z2726 u55 55) u61 61),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1322 82),Z3385,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1836 98),Z3863,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z512,(R u48 Z2332 48),Z4118,Z512⟩,⟨(R u82 Z998 82),(R u128 Z2902 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1418 u27 27),Z3680,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z1982 u47 47) u55 55),Z3916,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R (R Z2537 u81 81) u97 97),Z4155,(R u79 (R u69 Z646 69) 79)⟩,⟨(R u69 Z1065 69),(R (R Z2964 u123 123) u125 125),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u32 Z1516 32),Z3758,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2047,Z3950,Z2047,Z2047⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z2170,(R (R Z4034 u27 27) u29 29),(R u69 (R u65 Z225 65) 69)⟩,⟨Z777,Z2654,Z777,Z777⟩,⟨Z1218,(R u128 (R u127 Z3291 127) 128),Z1218,Z1218⟩,⟨Z1752,Z3829,Z1752,Z1752⟩⟩,⟨⟨(R u79 Z335 79),Z2259,(R Z4064 u29 29),(R u79 Z335 79)⟩,⟨(R u82 Z912 82),(R (R Z2752 u119 119) u125 125),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u82 Z1331 82),Z3449,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1852,Z3874,Z1852,Z1852⟩⟩,⟨⟨(R u79 Z544 79),Z2339,Z4122,(R u79 Z544 79)⟩,⟨(R u82 Z1009 82),(R Z2908 u119 119),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1429,Z3706,Z1429,Z1429⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z3924 u29 29),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z654,(R u98 (R u82 Z2577 82) 98),Z654,Z654⟩,⟨(R u82 Z1103 82),Z2994,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1535,Z3762,Z1535,Z1535⟩,⟨Z2077,(R Z3981 u23 23),Z2077,Z2077⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z2196 u47 47) u59 59),(R Z4047 u27 27),(R u69 (R u65 Z237 65) 69)⟩,⟨(R u48 Z795 48),Z2680,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1268,Z3317,Z1268,Z1268⟩,⟨(R (R Z1794 u67 67) u97 97),Z3835,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2300 u47 47) u61 61),Z4095,(R u79 Z346 79)⟩,⟨Z948,Z2768,Z948,Z948⟩,⟨Z1375,Z3582,Z1375,Z1375⟩,⟨(R u69 Z1893 69),Z3878,(R u69 Z1893 69),(R u69 Z1893 69)⟩⟩,⟨⟨Z565,Z2363,Z4131,Z565⟩,⟨Z1023,(R (R Z2935 u59 59) u61 61),Z1023,Z1023⟩,⟨Z1478,Z3721,Z1478,Z1478⟩,⟨Z2014,Z3930,Z2014,Z2014⟩⟩,⟨⟨(R u69 Z664 69),(R (R Z2615 u55 55) u59 59),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u82 Z1120 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3786,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2102,(R Z4020 u23 23),Z2102,Z2102⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z2223,(R Z4055 u29 29),(R u69 Z276 69)⟩,⟨(R u79 Z805 79),Z2699,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1288,Z3333,Z1288,Z1288⟩,⟨(R u98 Z1826 98),Z3854,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2325 u111 111) u125 125),Z4112,(R u1 Z421 1)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2880 u55 55) u64 64),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3632,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1936 98),(R Z3902 u29 29),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z615,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4146,Z615⟩,⟨(R u69 Z1057 69),(R (R Z2959 u123 123) u125 125),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3735,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2021,Z3939,Z2021,Z2021⟩⟩,⟨⟨Z716,Z2636,Z716,Z716⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3121 u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3801,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R Z2116 u73 73) u97 97),(R Z4026 u23 23),(R (R Z2116 u73 73) u97 97),(R (R Z2116 u73 73) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u98 Z2151 98),(R Z4031 u23 23),(R u1 Z99 1)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2647,(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1212,(R u128 Z3216 128),Z1212,Z1212⟩,⟨(R u98 Z1742 98),Z3809,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u48 Z2242 48),(R Z4061 u29 29),(R u79 (R u69 Z328 69) 79)⟩,⟨(R u82 Z907 82),(R (R Z2748 u119 119) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),Z3427,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1837 98),Z3866,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z516,(R u48 Z2333 48),Z4119,Z516⟩,⟨(R u82 Z999 82),(R u128 Z2903 128),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1423,Z3682,Z1423,Z1423⟩,⟨(R (R Z1983 u47 47) u55 55),Z3917,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z2538 u81 81) u97 97),Z4162,(R u79 Z647 79)⟩,⟨(R u69 Z1069 69),Z2965,(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1532,Z3759,Z1532,Z1532⟩,⟨Z2064,Z3951,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z2191 u47 47) u59 59),(R Z4036 u27 27),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z789 32),Z2655,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1235,(R u128 (R u127 Z3292 127) 128),Z1235,Z1235⟩,⟨Z1763,Z3830,Z1763,Z1763⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z2276,Z4079,(R u79 (R u69 Z340 69) 79)⟩,⟨(R u82 Z914 82),Z2753,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u82 Z1332 82),Z3458,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1854,Z3875,Z1854,Z1854⟩⟩,⟨⟨(R u79 Z545 79),(R u48 Z2341 48),Z4123,(R u79 Z545 79)⟩,⟨(R u82 Z1010 82),Z2912,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1430,Z3716,Z1430,Z1430⟩,⟨(R (R Z2009 u111 111) u119 119),Z3926,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R u79 (R u69 Z658 69) 79),(R u98 (R u82 Z2583 82) 98),(R u79 (R u69 Z658 69) 79),(R u79 (R u69 Z658 69) 79)⟩,⟨(R u82 Z1107 82),Z2995,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1536,Z3763,Z1536,Z1536⟩,⟨Z2080,(R Z3985 u29 29),Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z2219 u111 111) u123 123),(R Z4051 u29 29),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2682,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1274,Z3321,Z1274,Z1274⟩,⟨(R (R Z1795 u67 67) u97 97),Z3837,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z353,(R (R Z2302 u47 47) u61 61),Z4103,Z353⟩,⟨Z950,Z2781,Z950,Z950⟩,⟨Z1381,Z3613,Z1381,Z1381⟩,⟨(R u69 Z1894 69),Z3881,(R u69 Z1894 69),(R u69 Z1894 69)⟩⟩,⟨⟨Z588,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z4132,Z588⟩,⟨Z1051,(R (R Z2938 u59 59) u61 61),Z1051,Z1051⟩,⟨Z1479,Z3722,Z1479,Z1479⟩,⟨Z2017,Z3933,Z2017,Z2017⟩⟩,⟨⟨Z671,(R (R Z2619 u55 55) u59 59),Z671,Z671⟩,⟨(R Z1176 u95 95),(R (R Z3096 u59 59) u64 64),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3787,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z4022 u23 23),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),(R u48 Z2229 48),(R Z4057 u29 29),(R u69 Z281 69)⟩,⟨(R u79 Z808 79),Z2700,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u18 Z1303 18),Z3335,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1827 98),Z3858,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2326 u111 111) u125 125),Z4113,(R u1 Z424 1)⟩,⟨(R u18 Z974 18),(R (R Z2883 u55 55) u64 64),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3639,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1937 98),Z3904,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z618,Z2488,Z4148,Z618⟩,⟨Z1058,(R (R Z2960 u123 123) u125 125),Z1058,Z1058⟩,⟨(R (R Z1497 u95 95) u125 125),Z3738,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u48 Z2031 48),(R Z3943 u23 23),(R u48 Z2031 48),(R u48 Z2031 48)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z2641 u119 119) u123 123),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3177,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 Z1723 34),Z3803,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u34 Z2125 34),(R Z4027 u23 23),(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u98 Z2154 98),(R Z4032 u23 23),(R u1 Z102 1)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2652,(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1214,(R u128 Z3218 128),Z1214,Z1214⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3823,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u69 Z329 69),Z2253,(R Z4062 u29 29),(R u69 Z329 69)⟩,⟨(R u82 Z909 82),(R (R Z2750 u119 119) u125 125),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u82 Z1325 82),Z3439,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1841 98),Z3868,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨Z521,Z2335,Z4120,Z521⟩,⟨(R u82 Z1000 82),Z2904,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1424,Z3683,Z1424,Z1424⟩,⟨(R (R Z1984 u47 47) u55 55),Z3918,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z2539 u81 81) u97 97),Z4165,(R u79 Z648 79)⟩,⟨(R Z1071 u81 81),Z2966,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1533,Z3760,Z1533,Z1533⟩,⟨Z2065,Z3954,Z2065,Z2065⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z2193 u47 47) u59 59),(R Z4039 u27 27),(R u69 (R u65 Z232 65) 69)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2673,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1262,(R u128 (R u127 Z3295 127) 128),Z1262,Z1262⟩,⟨Z1764,Z3831,Z1764,Z1764⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R (R Z2297 u47 47) u61 61),Z4081,(R u79 (R u69 Z341 69) 79)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2755,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1369,Z3489,Z1369,Z1369⟩,⟨Z1866,Z3876,Z1866,Z1866⟩⟩,⟨⟨Z548,(R u48 Z2345 48),Z4126,Z548⟩,⟨(R u82 Z1011 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1441 u96 96),Z3718,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2010 u111 111) u119 119),Z3928,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨(R u79 (R u69 Z659 69) 79),(R u98 (R u82 Z2586 82) 98),(R u79 (R u69 Z659 69) 79),(R u79 (R u69 Z659 69) 79)⟩,⟨(R u82 Z1113 82),Z3017,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1552 u96 96),Z3764,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨Z2089,(R (R Z4017 u23 23) u27 27),Z2089,Z2089⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z2221 u111 111) u123 123),(R Z4053 u29 29),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2696,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3323,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3839,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨Z399,Z2307,Z4104,Z399⟩,⟨Z952,Z2805,Z952,Z952⟩,⟨(R (R Z1389 u95 95) u123 123),Z3619,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u69 Z1898 69),Z3895,(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩,⟨⟨Z590,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4142,Z590⟩,⟨(R u69 Z1052 69),Z2947,(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R Z1494 u95 95),Z3724,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u48 Z2019 48),Z3937,(R u48 Z2019 48),(R u48 Z2019 48)⟩⟩,⟨⟨Z694,(R (R Z2620 u55 55) u59 59),Z694,Z694⟩,⟨(R (R Z1177 u95 95) u119 119),(R u128 Z3110 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3791,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R (R Z2114 u73 73) u97 97),(R Z4023 u23 23),(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z300,(R u48 Z2230 48),(R Z4058 u29 29),Z300⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2721 u55 55) u61 61),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1316 82),Z3339,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1828 98),Z3860,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z460,(R (R Z2328 u111 111) u125 125),Z4114,Z460⟩,⟨(R u18 Z986 18),(R (R Z2884 u55 55) u64 64),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1394,Z3641,Z1394,Z1394⟩,⟨Z1958,Z3907,Z1958,Z1958⟩⟩,⟨⟨Z625,Z2499,Z4150,Z625⟩,⟨(R u69 Z1063 69),(R (R Z2961 u123 123) u125 125),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3739,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2040,(R Z3945 u29 29),Z2040,Z2040⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z2642 u119 119) u123 123),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1182,(R (R Z3198 u61 61) u64 64),Z1182,Z1182⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3805,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R u34 Z2137 34),(R Z4028 u23 23),(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u98 Z2161 98),(R Z4033 u23 23),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2653,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1215,Z3222,Z1215,Z1215⟩,⟨Z1746,Z3827,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z334 79),Z2258,(R Z4063 u29 29),(R u79 Z334 79)⟩,⟨(R u82 Z910 82),(R Z2751 u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),Z3445,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1850,Z3873,Z1850,Z1850⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z2337,Z4121,(R (R Z533 u15 15) u27 27)⟩,⟨(R u82 Z1007 82),(R u128 Z2905 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1428,Z3686,Z1428,Z1428⟩,⟨Z1985,(R Z3922 u23 23),Z1985,Z1985⟩⟩,⟨⟨(R u69 Z652 69),(R u34 (R u18 Z2560 18) 34),Z4167,(R u69 Z652 69)⟩,⟨(R u18 Z1094 18),Z2971,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1534,Z3761,Z1534,Z1534⟩,⟨Z2076,Z3960,Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z2195 u47 47) u59 59),(R Z4043 u27 27),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z794 32),Z2678,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1265,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z1265,Z1265⟩,⟨Z1765,Z3833,Z1765,Z1765⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z2299 u47 47) u61 61),Z4093,(R u69 Z342 69)⟩,⟨Z917,Z2767,Z917,Z917⟩,⟨Z1370,Z3495,Z1370,Z1370⟩,⟨(R Z1877 u5 5),Z3877,(R Z1877 u5 5),(R Z1877 u5 5)⟩⟩,⟨⟨(R u79 Z557 79),Z2361,Z4127,(R u79 Z557 79)⟩,⟨(R u82 Z1012 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1446 u96 96),Z3719,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2011,Z3929,Z2011,Z2011⟩⟩,⟨⟨(R u79 Z660 79),(R u98 (R u82 Z2587 82) 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u82 Z1115 82),Z3071,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3784,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2091,(R (R Z4018 u23 23) u29 29),Z2091,Z2091⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),(R (R Z2222 u111 111) u123 123),(R Z4054 u29 29),(R u69 Z244 69)⟩,⟨(R u79 Z804 79),Z2697,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3327,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u34 Z1815 34),Z3840,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z402,(R (R Z2323 u111 111) u125 125),Z4111,Z402⟩,⟨Z961,Z2859,Z961,Z961⟩,⟨(R (R Z1390 u95 95) u123 123),Z3620,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u34 Z1911 34),(R Z3900 u23 23),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z597,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4144,Z597⟩,⟨Z1053,Z2958,Z1053,Z1053⟩,⟨(R (R Z1495 u95 95) u125 125),Z3733,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u48 Z2020 48),Z3938,(R u48 Z2020 48),(R u48 Z2020 48)⟩⟩,⟨⟨Z713,Z2630,Z713,Z713⟩,⟨(R (R Z1179 u95 95) u119 119),(R u128 Z3115 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3799,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z4024 u23 23),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨Z307,Z2232,(R Z4059 u29 29),Z307⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2722 u55 55) u61 61),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1319 82),Z3341,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1829 98),Z3861,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2329,Z4117,(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z997 82),(R u128 Z2900 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u32 Z1413 32),Z3670,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3908,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u15 15) u29 29),Z2525,Z4152,(R (R (R Z639 u5 5) u15 15) u29 29)⟩,⟨Z1064,(R Z2962 u123 123),Z1064,Z1064⟩,⟨Z1500,Z3756,Z1500,Z1500⟩,⟨Z2043,Z3947,Z2043,Z2043⟩⟩,⟨⟨(R (R u79 Z771 79) u95 95),(R (R Z2645 u119 119) u123 123),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨(R u32 Z1202 32),(R (R Z3200 u61 61) u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u98 Z1736 98),Z3806,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u98 Z2145 98),(R Z4029 u23 23),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871702 ok1871702)
