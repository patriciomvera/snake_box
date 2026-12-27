import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2565788 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16912728094) (lf 90119) (lf 90119)) (lf 129204361732267) (lf 936862535504150670) (lf 9298262528114529304756)) (node (node (lf 1466517) (lf 126457662455886) (lf 1466517) (lf 1466517)) (lf 11289920815357093109794) (lf 1777753) (lf 3473695)) (node (lf 120409073885339) (lf 33539064487963) (lf 53332690034767) (lf 3293523)) (node (lf 319523) (lf 126457663258823) (lf 108807751456828358694338600) (lf 3539327))) (node (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (lf 12684992683) (lf 123709085573325) (lf 16711884985)) (node (node (lf 954862087519273109) (lf 128657893703776) (lf 954862087519273109) (lf 954862087519273109)) (lf 4094074901) (lf 16711884953) (lf 3359023)) (node (lf 8117414157133615939732) (lf 1548349) (lf 15101305049) (lf 3162467)) (node (lf 56628003282983) (lf 15638143177) (lf 129758144512170) (lf 133050571571216))) (node (node (node (lf 25840603750411) (lf 12214640694) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510375) (lf 133605361361107) (lf 3187075)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 1396146674501828630) (lf 990912328639266970) (lf 3391803)) (node (lf 87971601760398) (lf 1135011022429847708) (lf 133056612303075) (lf 3244397)) (node (lf 126456052433063) (lf 128656686547147) (lf 7047094321) (lf 136349643374616))) (node (node (node (lf 44532435656719) (lf 136351925076026) (lf 44532435656719) (lf 44532435656719)) (lf 3288702993) (lf 16443416787) (lf 3244303)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 121510733455517) (lf 3293509)) (node (lf 6509830173) (lf 1679561) (lf 1612345298024710182) (lf 3252619)) (node (lf 12416524425) (lf 15906513101) (lf 134156727894226) (lf 136349911810076)))) (node (node (node (node (lf 1006706695) (lf 548899) (lf 1006706695) (lf 1006706695)) (lf 128654538801323) (lf 1712209) (lf 66528306077753)) (node (node (lf 1728663) (lf 16913121358) (lf 1728663) (lf 1728663)) (lf 133603213615283) (lf 53332287234073) (lf 3195173)) (node (lf 14698373275) (lf 1414163272303001642) (lf 6376087631) (lf 3473755)) (node (lf 434211) (lf 7047028807) (lf 1117020815994978472) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 123709085573265) (lf 16980549853)) (node (node (lf 30238650327047) (lf 15435874405) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 1794139) (lf 3506479)) (node (lf 1302559) (lf 4094074909) (lf 123709622460577) (lf 3408231)) (node (lf 56628003266567) (lf 58829174317131) (lf 7315742797) (lf 86871619387416))) (node (node (node (lf 43433863667727) (lf 133053121708086) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688294) (lf 1990867) (lf 3260675)) (node (node (lf 84628054252200188107210772) (lf 16913350762) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 828762948696850582) (lf 1810525) (lf 3309885)) (node (lf 2214846493) (lf 4094042145) (lf 893029) (lf 3375473)) (node (lf 3825606697) (lf 5436448843) (lf 202317119488048) (lf 95667980976156))) (node (node (node (lf 88520417992841) (lf 15033172035) (lf 88520417992841) (lf 88520417992841)) (lf 401425) (lf 16443482325) (lf 3162391)) (node (lf 50029859676187) (lf 8120639529) (lf 139103322218709) (lf 3293511)) (node (lf 6509830161) (lf 1876173) (lf 127008828350631) (lf 3473785)) (node (lf 1400875) (lf 8707854109071898132620) (lf 2007157) (lf 100066161770526)))) (node (node (node (node (lf 4764852231) (lf 1876003) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 5436465225) (lf 1693419988130267192)) (node (node (lf 945853788618670228) (lf 126458467762266) (lf 945853788618670228) (lf 945853788618670228)) (lf 16308953267) (lf 15101272277) (lf 3326245)) (node (lf 103914386186389) (lf 103916399648939) (lf 53332555800657) (lf 3342685)) (node (lf 1482921) (lf 7047028745) (lf 1630362445917470794) (lf 9664225296))) (node (node (node (lf 112710479126669) (lf 133052584837166) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 1008921229187940496) (lf 139104664395965)) (node (node (lf 1253527) (lf 16241279077) (lf 1253527) (lf 1253527)) (lf 16443220149) (lf 12765570287955625001034) (lf 3309875)) (node (lf 10551960966121102950414) (lf 139100906021045) (lf 1859683) (lf 3539303)) (node (lf 88859811120682653817520134) (lf 58829979607051) (lf 139104127639725) (lf 10201096216))) (node (node (node (lf 113810124972175) (lf 113262180548666) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 6241820755) (lf 3350935)) (node (lf 119307280490633) (lf 101167352037526) (lf 53332555767837) (lf 3440961)) (node (lf 53328528793625) (lf 175925887369248) (lf 1941733) (lf 3506545)) (node (lf 7046766601) (lf 7315529805) (lf 1666395641519816786) (lf 113260167282716))) (node (node (node (lf 114910844559497) (lf 15704342595) (lf 114910844559497) (lf 114910844559497)) (lf 97318323159184) (lf 14564253847) (lf 3244315)) (node (lf 50031738740763) (lf 101717107875993) (lf 139103322218653) (lf 3408207)) (node (lf 88521357598865) (lf 56630151028807) (lf 127008761233574) (lf 3219847)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 13724918087123332661300) (lf 119857371365406)))) (node (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 6510223437) (lf 16712114393)) (node (node (lf 14295441557) (lf 16913219674) (lf 14295441557) (lf 14295441557)) (lf 7852171315) (lf 16711950553) (lf 3162411)) (node (lf 121506572181645) (lf 103366643826858) (lf 12986944728738600517712) (lf 3473761)) (node (lf 1876149) (lf 13490512009) (lf 130307900334283) (lf 9664503824))) (node (node (node (lf 17043571204107) (lf 12214362166) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417126) (lf 1522279351851835458) (lf 2072801)) (node (node (lf 12282224791) (lf 2064485) (lf 12282224791) (lf 12282224791)) (lf 31339772796951) (lf 121510733439179) (lf 3473719)) (node (lf 88521357582479) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 127005875364007) (lf 129206509478091) (lf 1135037413527748780) (lf 15369175064))) (node (node (node (lf 113260302041231) (lf 15369453626) (lf 113260302041231) (lf 113260302041231)) (lf 3288719401) (lf 5973385237) (lf 3514795)) (node (lf 7969714099905612644488) (lf 3825655849) (lf 123709890977997) (lf 3547567)) (node (lf 2214830105) (lf 680003) (lf 57731273482279) (lf 3424627)) (node (lf 15637749927) (lf 14832738507) (lf 134706483716307) (lf 15369207836))) (node (node (node (lf 7674638256168252850312) (lf 119860592590926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878454323) (lf 14497235094) (lf 3522845)) (node (lf 102815008792731) (lf 1116994424628740264) (lf 8265136760400524181660) (lf 3244369)) (node (lf 123705863938201) (lf 13893181639) (lf 7047274537) (lf 3408255)) (node (lf 90067113590792198824411146) (lf 114912858300615) (lf 139104664576181) (lf 126454441230366))))) (node (node (node (node (node (lf 286727) (lf 11677319203) (lf 286727) (lf 286727)) (lf 129205167038635) (lf 114363102478478) (lf 9298276040562678857908)) (node (node (lf 1728661) (lf 128656685744206) (lf 1728661) (lf 1728661)) (lf 102816619602099) (lf 66526963769429) (lf 3490079)) (node (lf 12550660251) (lf 33539064422427) (lf 6510338139) (lf 3211609)) (node (lf 352291) (lf 1646665) (lf 136904835915977) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 113261375242286) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 114912858316945) (lf 136904835801273)) (node (node (lf 1237015) (lf 133055940280416) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 123709622493337) (lf 3408175)) (node (lf 8117414157133615939724) (lf 4094124085) (lf 15101305041) (lf 3309923)) (node (lf 56628540153895) (lf 15638012041) (lf 129758144315562) (lf 136349106503696))) (node (node (node (lf 43432789794827) (lf 15369420854) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510351) (lf 14698586323) (lf 3195139)) (node (node (lf 48930482233367) (lf 16913317990) (lf 48930482233367) (lf 48930482233367)) (lf 1396146674501730326) (lf 120960977617050) (lf 3473723)) (node (lf 87421510402190) (lf 1135011022027194524) (lf 1876069) (lf 3309933)) (node (lf 1384489) (lf 128657491853515) (lf 202317388120144) (lf 16912678936))) (node (node (node (lf 82209907429036952849072140) (lf 16912957498) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 401453) (lf 14832836821) (lf 3490065)) (node (lf 1269787) (lf 3825639449) (lf 139103053766861) (lf 3342661)) (node (lf 2214797329) (lf 1745097) (lf 128108608643271) (lf 3375481)) (node (lf 15637881001) (lf 14027432077) (lf 134156727894194) (lf 16912711708)))) (node (node (node (node (lf 2617319431) (lf 13825064995) (lf 2617319431) (lf 2617319431)) (lf 128655344107691) (lf 53331750412365) (lf 66528305946681)) (node (node (lf 1466523) (lf 123159932829786) (lf 1466523) (lf 1466523)) (lf 16308936883) (lf 66526963769369) (lf 3227941)) (node (lf 1286173) (lf 1414163272303001626) (lf 6376087583) (lf 3490139)) (node (lf 368681) (lf 5973352521) (lf 1925227) (lf 95667175669776))) (node (node (node (lf 5033385995) (lf 15369355310) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 123709085556881) (lf 16980549821)) (node (node (lf 1252030384833748998) (lf 15436914790) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 12685090997) (lf 51133398278219) (lf 3522863)) (node (lf 17044242358287) (lf 4094009373) (lf 15101272225) (lf 3424615)) (node (lf 56628540137479) (lf 58829979639883) (lf 7315742765) (lf 95667712540696))) (node (node (node (lf 81605370651179753903570950) (lf 136351656640566) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 792729753094504590) (lf 16309248211) (lf 3285391)) (node (node (lf 84628054252200188107210760) (lf 136355683172466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167352135846) (lf 53332555817045) (lf 3326269)) (node (lf 53328528793629) (lf 3825606689) (lf 958565) (lf 3441009)) (node (lf 3288670217) (lf 6241755211) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 97316511015049) (lf 827459) (lf 97316511015049) (lf 97316511015049)) (lf 97318524526737) (lf 14832803989) (lf 3211543)) (node (lf 50031738724379) (lf 8120639513) (lf 123709890928797) (lf 3244363)) (node (lf 88521357631641) (lf 1876181) (lf 127558852821190) (lf 3506553)) (node (lf 32438747504683) (lf 1695823) (lf 66528306159701) (lf 102265185058846)))) (node (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 6510223439) (lf 1693419988130136120)) (node (node (lf 1243039680132481045) (lf 128657491050586) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 16308986035) (lf 16711885013) (lf 3162407)) (node (lf 121508719730843) (lf 103916399583387) (lf 53332555800609) (lf 3318163)) (node (lf 1876137) (lf 14027399367) (lf 1630362445917470762) (lf 113259361976336))) (node (node (node (lf 112711552868493) (lf 136351119769646) (lf 112711552868493) (lf 112711552868493)) (lf 26941189349391) (lf 1728595) (lf 1139544861982818492)) (node (node (lf 100615985504407) (lf 16242221170) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3359031)) (node (lf 10551960965571011592206) (lf 103916399599773) (lf 63229100089443) (lf 3211625)) (node (lf 100617059377319) (lf 99739700883462732043010058) (lf 130307900154029) (lf 113259898847256))) (node (node (node (lf 113811198713999) (lf 119859250413626) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 7852433491) (lf 3416479)) (node (lf 119309428072601) (lf 100617260679318) (lf 53332555702301) (lf 3473729)) (node (lf 2214846481) (lf 175925618933792) (lf 2007269) (lf 3539313)) (node (lf 11879653543) (lf 5436448781) (lf 1666395641519816754) (lf 119857237147676))) (node (node (node (lf 7674566190327676371080) (lf 16241279043) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 14161600663) (lf 3375389)) (node (lf 50031738707979) (lf 136901614297257) (lf 139103053717661) (lf 3457359)) (node (lf 123705863954585) (lf 56630151012359) (lf 1908841) (lf 3416479)) (node (lf 58827831894059) (lf 12322848423588720623630) (lf 136905641320661) (lf 123155906297886)))) (node (node (node (node (lf 110511187435657) (lf 2064419) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 6510223433) (lf 16712114361)) (node (node (lf 14295474325) (lf 15033213024) (lf 14295474325) (lf 14295474325)) (lf 4094107701) (lf 15101272217) (lf 3195179)) (node (lf 121508719730837) (lf 103366643826842) (lf 12986944728738600517664) (lf 3490145)) (node (lf 125356406571176) (lf 14564335817) (lf 130307900137643) (lf 15369109520))) (node (node (node (lf 25840603766799) (lf 113261912113206) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417102) (lf 14698586323) (lf 2040033)) (node (node (lf 1302679) (lf 2064613) (lf 1302679) (lf 1302679)) (lf 31339772698647) (lf 121510733373595) (lf 3506487)) (node (lf 720663361889681550) (lf 139100905906333) (lf 133606435250403) (lf 3441003)) (node (lf 100067236446375) (lf 129207314784459) (lf 7315726417) (lf 126454038577176))) (node (node (node (lf 113261375783055) (lf 126456320278586) (lf 113261375783055) (lf 113261375783055)) (lf 3288719377) (lf 7852499029) (lf 3547567)) (node (lf 7969822190145161576596) (lf 3825655833) (lf 139103322218715) (lf 3178821)) (node (lf 53328528777241) (lf 811075) (lf 1612345848116297798) (lf 3178869)) (node (lf 12416589993) (lf 15906480331) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 7674638256168252833928) (lf 123159127523406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 118761350283414) (lf 3359007)) (node (lf 120407194837147) (lf 1116994424494424216) (lf 9298167940976811344028) (lf 3342673)) (node (lf 123705863938193) (lf 127007486189767) (lf 66527500755017) (lf 3441023)) (node (lf 90068884478223274941366282) (lf 114912858267791) (lf 134706483601589) (lf 128653464518686))))) (node (node (node (node (node (lf 548875) (lf 12214255651) (lf 548875) (lf 548875)) (lf 129205167055019) (lf 114363102445710) (lf 2039929)) (node (node (lf 1269911) (lf 133054732320846) (lf 1269911) (lf 1269911)) (lf 12282405043) (lf 53332287332377) (lf 3522847)) (node (lf 14698143899) (lf 32439015923739) (lf 6510338127) (lf 3359067)) (node (lf 417827) (lf 5436416071) (lf 136904835915945) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 123709085573321) (lf 1121530463204868280)) (node (node (lf 17044108140551) (lf 136354475212896) (lf 17044108140551) (lf 17044108140551)) (lf 12416622771) (lf 123709622395033) (lf 3440943)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 15101304993) (lf 3342691)) (node (lf 30239724199943) (lf 1663051) (lf 129207784521898) (lf 16912613392))) (node (node (node (lf 25840603750407) (lf 126456051843126) (lf 25840603750407) (lf 25840603750407)) (lf 96218744414351) (lf 16309248211) (lf 3219847)) (node (node (lf 48932092846103) (lf 133056611369066) (lf 48932092846103) (lf 48932092846103)) (lf 1396146124410372118) (lf 120960977551514) (lf 3522875)) (node (lf 1318945) (lf 4094107697) (lf 827491) (lf 3342701)) (node (lf 3288670247) (lf 128657491869899) (lf 202317388120112) (lf 86871887822876))) (node (node (node (lf 82209907429036952849072136) (lf 13825065027) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288670225) (lf 16443449557) (lf 3522833)) (node (lf 17044376608779) (lf 8120639541) (lf 121510733389981) (lf 3162439)) (node (lf 53328528744465) (lf 1876169) (lf 128108608643239) (lf 3424633)) (node (lf 15637749897) (lf 15906611405) (lf 134156727763122) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 5436465229) (lf 66527500640313)) (node (node (lf 1728667) (lf 14630559834) (lf 1728667) (lf 1728667)) (lf 12550856883) (lf 12691792317210304249880) (lf 3260709)) (node (lf 85837127663781805736280084) (lf 1414163272302936090) (lf 6375989279) (lf 3539291)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 59930565173323) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 126455514972206) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 123709085524113) (lf 16980484317)) (node (node (lf 10671562903) (lf 15704342629) (lf 10671562903) (lf 10671562903)) (lf 16443187381) (lf 51133398212635) (lf 3162419)) (node (lf 10551960966121102983190) (lf 11658617006051033448476) (lf 15101206689) (lf 3457383)) (node (lf 88858040197222780681601030) (lf 50033081278475) (lf 13429720636300764741676) (lf 100065759117336))) (node (node (node (lf 81605370723237347941498886) (lf 16912924726) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768688270) (lf 1744981) (lf 3293443)) (node (node (lf 101715094462613) (lf 16913416306) (lf 101715094462613) (lf 101715094462613)) (lf 101167352135830) (lf 53332555817037) (lf 3350935)) (node (lf 18144022437905) (lf 175925887434800) (lf 1876195) (lf 3457393)) (node (lf 7046832169) (lf 7315497035) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 114908697059465) (lf 1876035) (lf 114908697059465) (lf 114908697059465)) (lf 97318524493969) (lf 9003002018649834406036) (lf 3490073)) (node (lf 32437673615371) (lf 101717107974297) (lf 139103322218701) (lf 3342667)) (node (lf 88521357631633) (lf 125358554317000) (lf 127558852821158) (lf 3539321)) (node (lf 58827026571307) (lf 44535523106831) (lf 66528306159669) (lf 10603749406)))) (node (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 53331750412305) (lf 1693419987324829752)) (node (node (lf 10537345173) (lf 133055537627226) (lf 10537345173) (lf 10537345173)) (lf 3825639475) (lf 14564368537) (lf 3211559)) (node (lf 103914654638229) (lf 102816351084699) (lf 53332555735073) (lf 3375457)) (node (lf 1482925) (lf 14564270279) (lf 1630362445917274154) (lf 119856431841296))) (node (node (node (lf 112161730035853) (lf 16912859182) (lf 112161730035853) (lf 112161730035853)) (lf 26941189316623) (lf 63228026200147) (lf 3129438)) (node (node (lf 10671562903) (lf 16643981413) (lf 10671562903) (lf 10671562903)) (lf 1499191) (lf 12765570287955624935450) (lf 3408183)) (node (lf 88521357615255) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 127005338443943) (lf 99740291179273090748661770) (lf 1135037413930598604) (lf 119856968712216))) (node (node (node (lf 113811198828687) (lf 123157785346106) (lf 113811198828687) (lf 113811198828687)) (lf 3288719405) (lf 6241853525) (lf 3449251)) (node (lf 119309428007049) (lf 1515577) (lf 12839352759550854397980) (lf 3506497)) (node (lf 53328528793617) (lf 581699) (lf 1892455) (lf 3359091)) (node (lf 12416524455) (lf 7315628109) (lf 1666395641519685682) (lf 123155772080156))) (node (node (node (lf 7674638247921714299016) (lf 16643981379) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 14497235142) (lf 3391773)) (node (lf 10404369013426366930954) (lf 136901614297241) (lf 139103053652125) (lf 3490127)) (node (lf 123705863954577) (lf 12027628456416746422278) (lf 8121032807) (lf 3359103)) (node (lf 58827026554891) (lf 12322848423588720590862) (lf 136905641320629) (lf 10604027934)))) (node (node (node (node (lf 109962438246537) (lf 100067235512366) (lf 109962438246537) (lf 109962438246537)) (lf 7315234829) (lf 6510223377) (lf 16712016089)) (node (node (lf 99516339658901) (lf 15369764960) (lf 99516339658901) (lf 99516339658901)) (lf 3825639445) (lf 16711885001) (lf 3244331)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 12986944728738600452128) (lf 3514795)) (node (lf 1368103) (lf 15638077641) (lf 129207851638955) (lf 126453501706256))) (node (node (node (lf 43432789811215) (lf 119858981978166) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899384334) (lf 16309199059) (lf 16913465568)) (node (node (lf 1499287) (lf 128658296356966) (lf 1499287) (lf 1499287)) (lf 30239992635415) (lf 120410684874907) (lf 3522871)) (node (lf 87971601793174) (lf 1135011022429913260) (lf 128658297356515) (lf 3457387)) (node (lf 126455515512999) (lf 129207314800843) (lf 7315726385) (lf 128653061865496))) (node (node (node (lf 113261375897743) (lf 128655343566906) (lf 113261375897743) (lf 113261375897743)) (lf 401455) (lf 14564368595) (lf 3383707)) (node (lf 7969822186296669536392) (lf 8120639543) (lf 123709890977949) (lf 3195205)) (node (lf 2214830097) (lf 630857) (lf 1612345848116297766) (lf 3309941)) (node (lf 11879653513) (lf 13758980237) (lf 134706483585203) (lf 128653330300956))) (node (node (node (lf 1237141) (lf 13825253454) (lf 1237141) (lf 1237141)) (lf 11289668611578937106466) (lf 14497136790) (lf 3408159)) (node (lf 12550643867) (lf 1531963) (lf 9298167940976811278492) (lf 3162451)) (node (lf 123705863905425) (lf 15503794375) (lf 66527500754985) (lf 3473791)) (node (lf 90068884532266470469812234) (lf 113813078204559) (lf 136905641074869) (lf 133051511095326))))) (node (node (node (node (node (lf 1161964990027087878) (lf 12482723875) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 102266259734699) (lf 113813011087502) (lf 66528306077785)) (node (node (lf 1466519) (lf 136353267253326) (lf 1466519) (lf 1466519)) (lf 12550840499) (lf 66526963769417) (lf 3178789)) (node (lf 120409073901723) (lf 11584825526706189451290) (lf 6510338079) (lf 3391835)) (node (lf 811043) (lf 5973286983) (lf 1049465172316979368) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 123156980039726) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 114912858284177) (lf 16980549869)) (node (node (lf 30238650343447) (lf 16913268832) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 9150593986187708924056) (lf 3457327)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 15101272273) (lf 3359079)) (node (lf 56628540203047) (lf 50033081294923) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 43432789794823) (lf 128655075131446) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 1794259) (lf 3227907)) (node (node (lf 48932092846101) (lf 136355146301546) (lf 48932092846101) (lf 48932092846101)) (lf 101717107859607) (lf 120410617757850) (lf 3277117)) (node (lf 18144022470681) (lf 4094107681) (lf 860261) (lf 3285391)) (node (lf 3825541159) (lf 1679437) (lf 202317387923504) (lf 10469269532))) (node (node (node (lf 79724190736521) (lf 14630469699) (lf 79724190736521) (lf 79724190736521)) (lf 401449) (lf 14564368533) (lf 3277077)) (node (lf 32437673631771) (lf 3825541145) (lf 139103053766813) (lf 3211591)) (node (lf 6509830169) (lf 1745101) (lf 128108608413863) (lf 3449251)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 133605831098546) (lf 95668115193886)))) (node (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 53331750412361) (lf 1693419988130267224)) (node (node (lf 1728691) (lf 15369715802) (lf 1728691) (lf 1728691)) (lf 133603213631667) (lf 12691900403601361141784) (lf 3309861)) (node (lf 85837127663781805736280076) (lf 1414162721943142426) (lf 1843297) (lf 3244381)) (node (lf 1417385) (lf 7047159881) (lf 59930564976683) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 1008921229322191048) (lf 16980353213)) (node (node (lf 12282175639) (lf 15705350250) (lf 12282175639) (lf 12282175639)) (lf 12685058197) (lf 50033349713947) (lf 3277107)) (node (lf 10551960966121102983182) (lf 103916399665309) (lf 1013430876934635680) (lf 3506535)) (node (lf 88859811084653856798556166) (lf 58829174300683) (lf 139104127639757) (lf 102264782405656))) (node (node (node (lf 96217938927759) (lf 12482797626) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 5973385299) (lf 3326211)) (node (node (lf 119307817394325) (lf 16913465464) (lf 119307817394325) (lf 119307817394325)) (lf 828762948696850582) (lf 53332555816989) (lf 3375425)) (node (lf 2214846489) (lf 175925887434784) (lf 1908965) (lf 3482023)) (node (lf 7046897705) (lf 6241787981) (lf 63228563054643) (lf 10469531676))) (node (node (node (lf 114908697043081) (lf 15435874371) (lf 114908697043081) (lf 114908697043081)) (lf 97318457409704) (lf 14564352199) (lf 3522841)) (node (lf 50029859659787) (lf 136901614297269) (lf 123709890863261) (lf 3359055)) (node (lf 123705863954589) (lf 1630279) (lf 127558852591782) (lf 3187075)) (node (lf 58827831877675) (lf 43435743043599) (lf 13724904574675183108148) (lf 113260301500446)))) (node (node (node (node (lf 4765048839) (lf 16241279011) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 5436465169) (lf 13872496542763149099064)) (node (node (lf 12147957909) (lf 136354072559706) (lf 12147957909) (lf 12147957909)) (lf 4094074931) (lf 15101272265) (lf 3309863)) (node (lf 121508719763613) (lf 846779546229620890) (lf 53332287299617) (lf 3440993)) (node (lf 1876141) (lf 15638012103) (lf 1630361895557480490) (lf 123154966773776))) (node (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 25841409253391) (lf 1522266157712302146) (lf 2072825)) (node (node (lf 12282175639) (lf 16644874360) (lf 12282175639) (lf 12282175639)) (lf 31339772796967) (lf 12765570287405265141786) (lf 3424567)) (node (lf 88521357615247) (lf 139100906021021) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 127005875314855) (lf 120410416455883) (lf 1067481769849749676) (lf 123155503644696))) (node (node (node (lf 95668115996815) (lf 12483076154) (lf 95668115996815) (lf 95668115996815)) (lf 3288719401) (lf 7852466261) (lf 3482023)) (node (lf 6789122479188201341064) (lf 3825655861) (lf 123709890978005) (lf 3522881)) (node (lf 6509830175) (lf 614467) (lf 57731273482311) (lf 3391859)) (node (lf 11342766217) (lf 14027432139) (lf 1666395090623021106) (lf 10469810204))) (node (node (node (lf 7674638256168252850316) (lf 2064451) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225610018867) (lf 118761350283414) (lf 3490077)) (node (lf 10671595675) (lf 136901614182553) (lf 9298167940976811344076) (lf 3539279)) (node (lf 88521223381137) (lf 12027736542807803314182) (lf 7047274569) (lf 3383707)) (node (lf 58827831861259) (lf 12322848423038629232654) (lf 139104664576213) (lf 15369224222)))) (node (node (node (node (lf 109962438312073) (lf 102266258800686) (lf 109962438312073) (lf 109962438312073)) (lf 11879686315) (lf 101553310987325458780586000) (lf 16712016057)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 14564270233) (lf 3309867)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 12986944728738332016672) (lf 3539297)) (node (lf 30239724216359) (lf 14027399305) (lf 129758144512202) (lf 128652524994576))) (node (node (node (lf 43433863553039) (lf 123157516910646) (lf 43433863553039) (lf 43433863553039)) (lf 1360112928808026126) (lf 1745107) (lf 3162371)) (node (node (lf 12282224791) (lf 133056342933606) (lf 12282224791) (lf 12282224791)) (lf 1396146674501828646) (lf 120960977617098) (lf 3359035)) (node (lf 87971601793166) (lf 1135011022429913244) (lf 133056343867619) (lf 3539307)) (node (lf 126456052383911) (lf 119860593524939) (lf 7315529777) (lf 133051108442136))) (node (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 14832804051) (lf 3162383)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 139103053766869) (lf 3227973)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3342709)) (node (lf 15637815465) (lf 14832771277) (lf 133605898215603) (lf 133051376877596))) (node (node (node (lf 1269909) (lf 15369617486) (lf 1269909) (lf 1269909)) (lf 11289920813158069854242) (lf 14094483606) (lf 3440927)) (node (lf 14698127515) (lf 33539064487979) (lf 9298154428528259072156) (lf 3277139)) (node (lf 1008894837687255184) (lf 15503843527) (lf 8121032745) (lf 3506559)) (node (lf 102816082665643) (lf 114363102478534) (lf 9150688575524852891828) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a468c44508e9 0x16b2469c79704be 0x9743c548d58a92 0x104c1f848d784d2) (w 0x229444b88870a02 0x104c28283f08a03 0xd541ad855a91b3 0x6040c3855c91b7)) (q (w 0x237e1cd836c91bb 0x238620384050772 0x238e20383930805 0x11d2472c2690f45) (w 0xdb41bc88e78892 0x156c46048e98772 0x23b601d823a91d7 0x156c3fc882d0f3a))) (q (q (w 0x1d2432e86a10e4e 0x1c9a477c8d70b92 0x1ddc33d48f18eee 0x4b447ac6cf11e7) (w 0x55c078835311ef 0x22443fc885b0a06 0x1a9247cc60d0aea 0x158411c872b0ece)) (q (w 0x23044258833034e 0x15d447c889e91f7 0x11e247cc8d711f6 0x167c2ec88fd8162) (w 0x17dc1bc836d0772 0x23fe24086270aa6 0x88c1f4842311f1 0x2ec042831b040e)))) (q (q (q (w 0x229247cc0a303d2 0x1eea480c89f0aea 0x1ddc36749038916 0x168c05e88f8920b) (w 0x23e61dc859f0a62 0x55c483c0f10259 0x225c3ff88610a06 0x100c20488ee9213)) (q (w 0xc6a477c1e900ae 0xcc103890b810a 0x23e4477842307d2 0x2ec2cf85310c6e) (w 0x23be31c83b90b46 0x14c47cc4230805 0x184432b8768921b 0x156c16e87698e5a))) (q (q (w 0x243e44f88a5107e 0xd4c36bc65b0dad 0xb7413487311223 0x1eb43c1855b02ae) (w 0x244e24587bb0f52 0x242439587670cfd 0x23ae487891311d6 0x240e4608903113d)) (q (w 0x1a0c1a986590da9 0x55c16d8269121f 0x1ffc3e087a31212 0x23ac48085751096) (w 0x81405e890d1206 0x28c47f80bb11de 0x17642ed8479097e 0xee42d1859f0a62))))) (q (q (q (q (w 0xdbc1bf837906da 0x18e431b85e90aa6 0x17dc31586290c4e 0x38c18d48eb8902) (w 0x19ec096890911df 0x9a41a986cf0cba 0x1e8c281815705b6 0x225c42587ff0f82)) (q (w 0x244e3b3876491ff 0x1d9c3a549158da2 0x23ac47349178eca 0x9a41a948e78902) (w 0x2466078885491d7 0xc6c285814f025a 0x222c05d80850fe6 0x129a48dc0a3077a))) (q (q (w 0xffc2ec84750736 0x189c31c86370b3e 0x196c3b6491d8bee 0x21c48d86850c26) (w 0x15aa48dc2eb0bd2 0x112423f491f8a76 0x1edc315891b1243 0x18dc31c88a511ce)) (q (w 0x2c423f491b923a 0x249624f836c9247 0x17642cf83b911d2 0x17dc31385531246) (w 0x248e3bb86a091d3 0x249e3b287670e2d 0x141c28f49298a3e 0x9a42e4492b82ae)))) (q (q (q (w 0x24ac3fc87870aea 0x185a496c7170e96 0x1fe43d4857505d6 0x24be2ba860e8c2f) (w 0x24bc44880f110b5 0x19ec09680e30636 0x141c49587150cba 0x19543b2861702ae)) (q (w 0x179a33dc8ff125a 0x112423f88ff810e 0x24ce47987149263 0x18d249ac92b0262) (w 0x24de32c877f8efe 0x24ee09889398d06 0x18d249ec1570a0e 0x1d8c49fc65d0eea))) (q (q (w 0x1ffc30b85031283 0x1d8a30bc93d0fe2 0x2ec30b49438eee 0x11fc47080a3006e) (w 0x24c429d85d908ea 0x23a448e891b077a 0x17dc31b85e90aa6 0x108c33d48e191ce)) (q (w 0x185c01b84030812 0x129c23c80a30176 0x1d943094617897e 0x211449682dd0caa) (w 0x244c497467b9182 0x24cc4954765925a 0x1d943ff890911d3 0x1ddc3ba467b8cf6)))))) (q (q (q (q (q (w 0x147c3b2c6350e2a 0x247644b85031237 0x156c496c8f10ec5 0x1afa498c575125e) (w 0xc3438a89458eee 0x251e28183270a3e 0x1f6a48ec9311239 0x2474448885b128e)) (q (w 0x50c0a2816b01c6 0x108c33d80b50282 0x247631b84030812 0x1e1a4a3c41d0f39) (w 0x15433d893d083a 0xfa41118207121a 0x18dc48e803707f6 0x19ee0f4837f06de))) (q (q (w 0x3ac04880950fc1 0x158415e830f01c6 0x194c32a86c10e56 0x140c31a87790ef6) (w 0x24c444b884b10c2 0x1a3a329c0a303d2 0x24760c686e10e26 0x2504309493d86be)) (q (w 0x252e28182dd1293 0x2112329c5e90ca5 0x194c46088911296 0x18dc2f486170cf6) (w 0xdfc1b7862b0c72 0x189c2cf85310b46 0xdb41dc8629097e 0xd4a30bc55306f2)))) (q (q (q (w 0x9740ab8613122a 0x211441687f905ba 0x195c39646539182 0x23ea4a5c5610cf7) (w 0x194c498883304ba 0x185c18d82050206 0xdbc31586370bd2 0x14c42d181e906fe)) (q (w 0xde41b683b90b3e 0xb3230bc6270aa6 0x8040de465383aa 0xb4c16681d50336) (w 0x23a6474812c91f7 0xdfc30b80bd11f5 0xdb41dc86270b46 0x227a30bc55306f2))) (q (q (w 0x176c30b88a51262 0xee42cf85310bb2 0xdbc1bf837906da 0x17a42a988e711c2) (w 0x17dc31386390c6e 0x241435045db8bf2 0x189e4a186b28c2f 0xb32350c3bd097d)) (q (w 0x7642c448e185aa 0x1ef405b884691cf 0x120424582dd08f2 0x23ee2ba892f0c22) (w 0x130a4a1c445097d 0xf5c46f494d8116 0x11fa4a8c405129f 0x250447d4953810e))))) (q (q (q (q (w 0x140c4a9837f117a 0x17a42f3894d1126 0x228431b88c70c52 0x1d2247dc5db0c72) (w 0x17243ba894d8eee 0x23ea4a9c5750c6a 0xd841e148fb8892 0x2c404284a70986)) (q (w 0x24d24aac47f08ea 0x2d43cf87fb02d2 0x140c1b684a70846 0x224c01b84090736) (w 0x255425f840707fe 0x11d423f84810146 0x23ec29e85d906fe 0x18dc2a985db1142))) (q (q (w 0x176e2fb86290c72 0x23ee211842706d9 0x24d605782910599 0xa442f3856905a5) (w 0x255e04585e692ab 0x1d02342c65b0d09 0x16b434589598ec2 0x16b44ac86de92b7)) (q (w 0x1c7433145ad86be 0x256610282508cc7 0xc624aec1a70471 0x9741a9495f851e) (w 0x504042813e92c3 0xd3c19387d292c7 0xa4c081831a92cb 0x25a605782cc92cf)))) (q (q (q (w 0xb4a4b5c0a30599 0x4ba4b6c561033a 0x25c60ab896f81e2 0xb2a4a8c951080d) (w 0x25ce0db856f03c6 0x25d628185070fe1 0x25d4445850b0fe5 0x25e60f9823a92ef)) (q (w 0x25ee0ab81530f2d 0x147c4bec60d0b91 0x1b3c38a874906a6 0x26061bf889092ff) (w 0x5024c1c4290809 0x1dbc356498582ea 0x63413f86870d5b 0x261e05f814284ff))) (q (q (w 0x180a4c4c2dd057d 0x15fc2e2498b855a 0xe6c23e425984b2 0x2534393498d8726) (w 0x23be19088ee929b 0x263e0a880a70261 0x8f24c8c9450d9d 0x1a044c9c6570d4e)) (q (w 0x1d8436f49958262 0x26660dc856c932f 0x4c24cdc6390f85 0x123a4cec35111ea) (w 0xc6a247c6450e06 0x2d409e4645866e 0x4fa4d0c7e7133f 0x5cc4cf49a380aa))))))) (q (q (q (q (q (q (w 0x269e4cf8976934b 0x26a640e80551075 0x1b544d5c71d0e35 0x1bce3a786f2935b) (w 0x1aa437ac71d0de9 0x195632a86b6935f 0x1c1235bc9330a39 0x24ce38a87058eee)) (q (w 0x214a4d8c7730d81 0x267a4d9c0fd01fe 0x1d1c34649b582d6 0x24e049818d0cce) (w 0x2002333c37f07fd 0x1dec31a49b78c72 0x13b4274836c9373 0x138c1db84c489d3))) (q (q (w 0x249624a892489db 0x26ee412805510f1 0x1b4a4dec6570d4d 0x10841b649939326) (w 0x2274281888e937f 0x229c28188989383 0x1ace3bb86b29387 0x1b3a4e2c6270585)) (q (w 0x19fa4e3c2c30d66 0x196c3a9467f8caa 0x1d3c3be49c98b92 0x1a9e31a86a71397) (w 0x196c35549cd847a 0x27460dc82d2939f 0x1a0a4e9c4e306d9 0x1afc18546598cb2)))) (q (q (q (w 0x2292341c6cf0cba 0x275641f86bf85ba 0x9324ebc0550285 0x192c35749d980aa) (w 0xd7a325c68d0502 0x22ec0cd46af8db6 0x634328869093b7 0xd7c14e891c8ca3)) (q (w 0xc7404583188d23 0x267a4eec1ff123b 0x154c2f149df8206 0x14724f1c54d13c3) (w 0x248c38a49e58eca 0x27a64d6835093cf 0x9224f5c44708f1 0x1bbc1fa49ed840a))) (q (q (w 0x8142d1465d8cba 0x197632e871493df 0x256c0c649f18a3a 0x27ce29d85a092b7) (w 0x1bba4fac1050279 0x27e638a89f78eee 0x179a4fdc7730e0d 0xde420249fd8a76)) (q (w 0x1a06379868093ff 0x123e1af848f0db9 0x942500c1b90add 0xc9c3f14a038372) (w 0xd444828774940b 0xc9c3ed49058c6a 0xc9c42f4a0790b6 0x15d42af4a098fbe))))) (q (q (q (q (w 0x283648781309417 0x283e44f85070ff1 0x1ff4508c5330ff5 0x285629988a09427) (w 0x284e50985071146 0x285e3fb85071139 0x28663ea80e91115 0x286e2a685530bc1)) (q (w 0x125450ec43f08f1 0x288614682cc943f 0x195c3a64a23815e 0x15441f085b8944b) (w 0xd8c1b38430944f 0x28ae12d83529453 0x28b612d899306a5 0x1d62517c433098d))) (q (q (w 0x1ddc3aa47598ece 0x63c0ca82f88eab 0x69c51687949463 0x140c43c89bb00a2) (w 0x22424ddc0370a0a 0x28b2519c83d034e 0x1dcc35a4a35834e 0x9cc18c4a378eae)) (q (w 0x4f251dc1e91473 0x25143b14a3d81ee 0xa94155831a947f 0x1a0e341834e9483) (w 0x290e43d85091115 0x1a1c522c76f0c7d 0x7d4523c18d000e 0x17ac30941f583da)))) (q (q (q (w 0x292e190831a9493 0x8fa3abc7730ead 0xb744634a4d83e6 0x8ec30b8350949f) (w 0x190431f800694a3 0x19064d887288c7f 0x189e16186270c29 0x1f02394c21f0415)) (q (w 0xc32529c2db05ba 0x7cc4194a559322 0xb7440e4a5790c2 0x20fc282883a94b3) (w 0x222428288a694b7 0x140c282887894bb 0xdbc23b4a439486 0x298617087a894bf))) (q (q (w 0x1b12531c27b061d 0x69c2b0465b8cb6 0x14fe2a6853e8d8b 0x101a532c6570d71) (w 0xb741a94a67877a 0x29ae2ba861494d3 0x1fba32bc6570da5 0x1fca536c5050a0e)) (q (w 0x29b6536887b0a1a 0x1a0a537c977077a 0x8141264683864e 0x195e32b874c94e3) (w 0x1eda341c27b0d05 0x1fa23a6c7a90a0e 0x175a539c83f0a0e 0x137c4e94a7584f6)))))) (q (q (q (q (q (w 0x131a4e9c4bf09bf 0x111c2634a77820a 0x22409e4a798212 0x29f623285fe94f7) (w 0x29fe49280b108ed 0x2a0641385070fcd 0x1fea541c1090985 0x1cf2542c8a10a0e)) (q (w 0x165c361873d8e9e 0x228c42a81f314c6 0x884113824c8e9f 0x2a260e9824c950f) (w 0x158415f8a650e59 0x15843208a6294cb 0x2a2e13d830a8c83 0xc2239cc7730e71))) (q (q (w 0x140c42a4a8d8cb6 0x4140818a8f90a6 0x227c28188909523 0x228428188929527) (w 0x1bf63b786fc952b 0x41444b4a978db6 0xde4248836c9533 0x11f254dc47f08f2)) (q (w 0x2a7e24b8a9d86f2 0x1caa550c445098d 0x14ac09e4aa38ece 0x194e32981bc954b) (w 0xdb2553c37f080d 0x118c1b64aa989b2 0xf7c4c684791557 0x2abe02a8402955b)))) (q (q (q (w 0x130a558c37907fd 0x4140a14ab387b2 0x2ade04284c2956b 0xdb2138c19504e1) (w 0xb4a55cc491092e 0x63c17d4abb84e6 0x2afe55c847c957b 0x2aa2560c45f06d9)) (q (w 0xfec0a04aa989ae 0x2b0e1fc847487f7 0x25362e4894d0abd 0x15b2562c73d0b29) (w 0x10944df4ac78376 0x26fe02a8406884b 0xb4a355c9c90d55 0x142444749c98ca6))) (q (q (w 0x291436d4ac990fe 0x291a36dc35f000e 0xac4301427584ea 0x14c42f146318c62) (w 0x2b2e14782d2948b 0x29aa566c28f063d 0x5d409f4a3f947e 0x14f62a6853c959f)) (q (w 0x2b464118505104d 0x13f24f4c9e90a35 0x147a27dc4fb06ce 0x1c743a844fd883a) (w 0x2b4e22284788ea3 0x130c56ac4690bc1 0xef41ff4ad78882 0x192e325818c95b3))))) (q (q (q (q (w 0x131a10ec21d1279 0xa3c2f34ab39566 0x2b762b4853e95b7 0x19f256fc2850599) (w 0x1d9428d467d8ee6 0x2b8e4fd877895c3 0x1b6a572c6350962 0x12fa1d6c3a7075a)) (q (w 0x17742ff46db8782 0xc142eb45dd8552 0x11c42364ae78b2e 0xe6400f4ae988e6) (w 0x1c1a576c1e115d7 0x265c37c467d8cfa 0xdb237cc41f06be 0x12d2252c4a50946))) (q (q (w 0xc62383c3ab01d2 0x4b24cbc2a90562 0x24a430a4aef81ce 0x258a494c5750916) (w 0x10ec1df4af182da 0x7c03d4af386da 0x2bde1bf847e95eb 0x9422edc5db0bc9)) (q (w 0x18e41a14a899512 0x193c36686ec95f3 0x207a1dac007076a 0x16bc2cf46ed851e) (w 0x50257ec3b915f7 0x2c060288aff82e2 0x178a38dc7510e35 0x9cc2f24751851e)))) (q (q (q (w 0x147c4fc83f09607 0x2c1e26787c8960b 0x207a581c5e91605 0xc8418e4b098636) (w 0x2c3620985c29617 0x147a587c40f0a3d 0x1dd43bb87150826 0x5443d54b118c6a)) (q (w 0x2c5649c89069627 0x1f223bcc7790c69 0x133c41a8b17866e 0x1b8e371835e9633) (w 0x119458dc0bd08f1 0x24de49b870a963b 0x156c31a89cb0e59 0x2dc3d5472d8aea))) (q (q (w 0x2c7414885e49397 0x2c7e0438478963b 0x2c862f984930bca 0x1ddc3b18a590c21) (w 0x1694298855b0e4e 0xdbc2dc8575044a 0x17a423285f708ea 0x1c9e41683671056)) (q (w 0x15d42ad892d0c29 0xb8423f836f105a 0x120424a87ab010e 0x178429885e5103a) (w 0x1df431a4b238e4e 0x1cb6396882c8efb 0x1c9c2f28b23163d 0x1c9e58e8b211066)))))))) (q (q (q (q (q (q (q (w 0x2a6a58ec6391069 0x51409e4b23810e 0xc3c32d8780964b 0x119458f4b278c6a) (w 0x1664594c5e10bce 0x1b6435e47278e4e 0x18d416087810d7b 0x2cb60b38ae09657)) (q (w 0x2ca2597c1730279 0x2b5a393c7270a76 0xe0423a4ad78116 0x1e2c02887e69663) (w 0x2cd605e82cc9667 0x20d259bc7730ef1 0x20ac393836d0b5e 0x2ce624084788e4f))) (q (q (w 0x1c9a59dc941125d 0x24cc28e47278892 0x3c40ab84b3167b 0x2d060ab87e6967f) (w 0xb325a1c5750ab5 0x18dc41a4b458112 0x1b7e36f835e968f 0x239e2b588e70ae1)) (q (w 0xc34360cb370d81 0x2d2630c8478966f 0x2ec0588b130fcd 0x2d2e0b4878a9627) (w 0xc3a5a6c7650a31 0x14c42ad4b4f81e2 0x2d4e07884b496a3 0x25441ff842300ad)))) (q (q (q (w 0x1cac2ad836f08ea 0x20ac31a877b0ece 0x11fc05a84a696ab 0x1cac2ad836f08ea) (w 0x2d5431a877b0ece 0xdb41dc859f0a62 0x129a5aac7271056 0x2d5e23a847f016e)) (q (w 0xd7a5aac50316a9 0x14c42f046e18dc2 0x1cac497855b0bd2 0x1dec3bb87670ec6) (w 0x180a395c5750eea 0x1d9e2f085e70552 0x209a3bac9410c29 0x1cac31a477b96aa))) (q (q (w 0x24aa395c503105a 0x2d43f3893f0e2a 0x129c395836f08fe 0x208c59884130902) (w 0x15d441385030ef6 0x18e44168b471066 0xeec4e9472b906a 0x1dec39588248ef7)) (q (w 0x1cae415836d106a 0x183a3bdc2190b59 0x5a4599492f924e 0x2c43d54b3382ae) (w 0x1204245847916ab 0x1f9c07b87c896b3 0x5140ab81611342 0x3a458b881e96b7))))) (q (q (q (q (w 0x2a5c1af4b1781e2 0x197632e851e952f 0x1caa385c71d0e15 0x2cec4164b219642) (w 0x2d7e04f846c96bb 0x2d8656884911661 0xc2a5b1c3bf0b3d 0xbac4e546c18d82)) (q (w 0xdbc39649cb94b2 0x14c4590883308ea 0x1cac41a85f70bc2 0x185448a834e96cb) (w 0x1eac19082eb02ce 0x120423189250c66 0x18e4413857516ca 0x1c9c41588350bee))) (q (q (w 0x2c84419872b06ce 0x20ac5914b65905a 0x29da591cb6106ce 0x2a042818825077a) (w 0x1da42ad4a77904e 0x15d41b785e90a62 0x11d44e585e50bce 0x29dc2488a9b1646)) (q (w 0xd9c4158b6516c2 0x20b459088330e56 0x18d457184b28e57 0x63c2c48ac68ed3) (w 0x17cc14982070522 0x81a53bc5e70bc2 0x29da571c3110442 0x18ec3b34a779056)))) (q (q (q (w 0x14ec4158a770c72 0x29de393872b13e6 0xd9c1df8ad70bcd 0x2c861bf847495af) (w 0x167c2f0846515ae 0x2b5e39587270a76 0x20428c8125160d 0x1ddc38a8b590116)) (q (w 0x239c1b788d90dde 0x208c209882b1066 0x1bbc30c8b1e8ddf 0x2b442f38ae30bc2) (w 0xf641dc83dd104a 0x209c56b836d0776 0x167c1d2882b14ee 0x1c9c39589f30a76))) (q (q (w 0x1cae1b783f48ddf 0x7a3bbc2db06a5 0x154c2ff401f83ae 0x18062a986008bff) (w 0x180a4c5c5531315 0x15442db46038aa6 0x161e2a785868b6f 0x16e22c4c54f0b11)) (q (w 0x15442da45b98aa2 0x29de2a98a7c8b6b 0x18c22eec5530bb9 0x60c0fd463188d2) (w 0x17be2a585ee83f7 0xeca1bbc35506ed 0x60c0fe43b386ae 0x16062a3858083fb)))))) (q (q (q (q (q (w 0xa022f8c54b0be1 0x61413e4281830a 0x6b60c081ac84fb 0x10e221bc359086d) (w 0x60c0fc443986b2 0x6c60c081b083f3 0xdd20d7c181035d 0x61c29b437586aa)) (q (w 0x14d60c385348a6f 0x263a29cc1870a71 0x2c450f498f8a0e 0x241e2858906943f) (w 0x9fa4b8c50712e1 0xd5c1da427f830a 0x25d64dd8974876b 0xeb20fac18303e9))) (q (q (w 0x141458243ad86ae 0x23a628388e89377 0x1a326c64d000d 0x190c003464f8c9e) (w 0x191e32380068c87 0x632003c649000d 0x1a240c646498d0e 0x1a26345818c8d0f)) (q (w 0x632345c68d0319 0x1b741af418d8d1e 0x18d63c0863486bf 0x19b233ac7730ce9) (w 0x1c7433b466d8e3a 0x199636c86648cef 0x19e2337c6d90cdd 0x1dbc39046798db2)))) (q (q (q (w 0x1a3e3b786e48d1b 0x19a232fc76f0cbd 0x1dbc34946698ede 0x1a663b786988d27) (w 0x190a34dc7710d35 0x1dc434346438ee2 0xd7e3b8835e8d0f 0x1a22323c7610c8d)) (q (w 0x1d8436f46898ec2 0x1e3a380068db3 0x1ba2345c7470d15 0x1c4c38046dd8e26) (w 0x1936389864c8dbf 0x1b2a370c7130dc1 0x1b3432746cb8d9a 0x14de1ad85368c9f))) (q (q (w 0x14e229ac35b0a69 0x151429b453986b6 0x14d62a285348a6f 0x150229cc5450a71) (w 0x11842ee45418a9a 0x18c62a986308bbb 0x2722366c327069d 0x88410446e58112)) (q (w 0x234374c31f0636 0x1c4e49f86ce8e03 0x11e238ec6570b8d 0x193435847218146) (w 0x1d8622487668e8f 0x179a3b7c45f15a9 0x4ba3b8c5e308c2 0xffa340c3f70d02))))) (q (q (q (q (w 0x193c39247738786 0x1c7638e83508f03 0xd4a53ec1cd0ca1 0x245430a4ad18e26) (w 0x6742b7491586a6 0xba413f4ad58ae6 0x29161398a4495af 0x2b8e14880b90599)) (q (w 0x130a582c27311c1 0x2482583c0e30866 0x4b2591c37f0176 0xfc25b0c77f0cb2) (w 0x2ec3f34b6586de 0x2da636b834e96cf 0xd3a5b5c70b0e5d 0x2e409e4b6d8e26))) (q (q (w 0x2dc609687e696df 0x10cc2558b6508e9 0xfee1fd847c8957 0x16945b2c2250b71) (w 0x2dd6139896a96e7 0x130c5bbc08508f1 0x2dee219847896f3 0x195e1a986570b91)) (q (w 0x48a372c08f0dc9 0x11fa5bec12700fe 0x20ac0cd4b7f86de 0x2e0e0b089e89703) (w 0x2b9254bca970871 0x441bb4ae58756 0x104c1f988d9170b 0x2e262098b4c970f)))) (q (q (q (w 0xdb25c5c0b508f1 0x12c25c6c4f309ea 0x155c2e14b8f8866 0x1d242c88b8711b2) (w 0x1dfc49f87390dea 0x1c9c41783ab0ef2 0x2d7a393c4870b4e 0x2e125c3c5f7087a)) (q (w 0xd7c1f983f10dce 0xd3a5c8c4870a22 0x2d6c3d54b9382ce 0x2e2428e848b172b) (w 0x2e525cbc4131066 0x2e6628f8b9582ce 0xb942ea8297069d 0x98c133818d0bda))) (q (q (w 0x144c25586e112fe 0x132c5cc8481090e 0x24fc2098b97099a 0x1b5c3bf89ab0dea) (w 0x20cc4dc87590c6a 0x12ae41488211006 0xdbc289c43308e9 0x6325cbc8d90962)) (q (w 0x22423a4b9b838a 0x193a5cfc47d173b 0xdf42b54ba1808e 0x1d945ad851c9747) (w 0x20cc24587ab0826 0x1bfe37f843896b7 0x14dc21c86df0e45 0xfcc5c283f0974b))))))) (q (q (q (q (q (q (w 0x2e9e5ca8ae0970b 0x14ec3b34b5b96b6 0xeac48f882e9753 0x15d44168b9106fa) (w 0x1bd451285c30ae6 0x1444393877f0efa 0x20a4243835f0dce 0x169c26584cd1042)) (q (w 0x2eae05a813a8e4f 0x20bc5d6c53b0b3d 0x20b45c883a50756 0x132c26688211052) (w 0x20844148a96975f 0x12dc011864e9763 0x23641f983731762 0x172410c88d50756))) (q (q (w 0x28945d785750b86 0x1dfc3be89fb0dea 0x1b8c28888030ef2 0x20a424386d90e82) (w 0x1c9c26584cd1042 0x2d6c41984ab1062 0x12ae1be847c8433 0xa7e30a829f0bdd)) (q (w 0x104c3bf89ab1731 0x178210cc2190e4f 0x2e662328b5b887a 0x183a5adc5f716b5) (w 0x2dc23e429f853e 0x2ec61be856e975f 0xb544e581b705a1 0xcec19c834f1702)))) (q (q (q (w 0x17645ab4bb38642 0xf3c1e583f0976b 0x2ee61ed83c0976f 0x130a13ec2b904f9) (w 0x1c3c26a4a7b94f6 0x10dc2e846d98db2 0xeec4928b768e1f 0x2eee41584bf0986)) (q (w 0x130a5dec447097d 0x2f062228bbf81fe 0x2ef25e1c3dd00e5 0x20a45c88bc5874a) (w 0x2e4626484831042 0x122c3d584471775 0x2e425ddc4c9104a 0x7e25c8c77f0dea))) (q (q (w 0x175434d818d04f2 0x1b9c36e8025041e 0x165421986070afe 0x170c2e383f3170a) (w 0xf1c1ea83cb0db6 0x20a45dd882f1722 0x144424383eb1006 0x1de439c89b90eb2)) (q (w 0x1df4512877f0dea 0x209426488330e4e 0xf543bd457f8432 0x1a6e2ba85c30b92) (w 0x20cc41088290b16 0x2e461b7847c8dbb 0x2eee1ea83cb0b21 0x170c2e485ab1735))))) (q (q (q (q (w 0x1c3c2f686070aba 0x2eec37086af0dfa 0x15fc36e882f0a66 0x2a8c3ac8739144a) (w 0x20a44dc87790efa 0x121c10c88031042 0x20cc39385110906 0x1b762228b788aff)) (q (w 0x120436e857f1061 0x86441284c90e4e 0x1c9e32887368aff 0x2e9a39bc37d08e9) (w 0x26b428d457f8afe 0x11d25e3c34f1737 0x1bbc1be891f0742 0x20942238b588ddf))) (q (q (w 0x866419857f0432 0x15b22bfc2a90bfd 0x8225acc571072e 0xc6a5e4c31f066a) (w 0xc9c5c14bcb8202 0x2f3615886029707 0x14ec5d683d916c5 0x2f4635b812c979f)) (q (w 0x17925e9c293063d 0xa242f14bd58c52 0x1b3c1a94bd78bf2 0x2f6e04582cc97b3) (w 0x1c025c7c3a5171d 0xdf45cf4701811e 0x2f7e224847897bb 0xb2a5f0c0a316f5)))) (q (q (q (w 0x2c744134be3851e 0x13841b642198432 0xf945b24be589ca 0x7ea5b2c59f0b4a) (w 0x130a34ec6890d3a 0x104c4f24be7888e 0x8625f5c4c917d3 0x5b453d4219968e)) (q (w 0xdc3954a7b81f6 0x253a395c14308fa 0x124c1b6494f88ba 0x160c2b54bed893a) (w 0x2e8e2c18ba297df 0x237e23183df11bd 0xb425f8c5af06d9 0x2bea2b3c47d0ace))) (q (q (w 0xd403a4afb8776 0x192434c81f897e7 0x26e43ac85d097eb 0x2fe62b9856a97ef) (w 0xb4a5fdc4331715 0x2ffe05e8bfd851a 0x1802600c43308f5 0xcec5c042b18562)) (q (w 0x10d41d64b818672 0x28c05f8b709807 0x15962b282d096e3 0x1592141c2830599) (w 0x80c18c45658c46 0x112c2f34c05851e 0x27dc3828b96980f 0x3026053812c972f)))))) (q (q (q (q (q (w 0x302e1f283db097d 0xc6a606c3df06d9 0xa242f24c0f851e 0xdfc2b54c118bea) (w 0x14458981409827 0x5440b287e70f16 0x11743504c15828a 0x30661dc836c982f)) (q (w 0xdb260dc225040d 0xdfc5cf4c1d943e 0x175c14c85f0983f 0xbc08e42998ba2) (w 0x2c4c23e4c2182ee 0xc6a589c55b06de 0x1c6c2e34c23810e 0x309e5f284c4984b))) (q (q (w 0x11fc051813116cd 0x1a1438284b10866 0x305428d871f0e2a 0xee401b89250f56) (w 0xdfc3338405074a 0x120410c88231056 0x30a61bc8b9e96cf 0x307a60bc463182d)) (q (w 0x2d9e10c882316ce 0x1f9c57b80a30261 0x108c028836d087e 0x18ca615c0371056) (w 0x2d5423e4c2d8bba 0x2d345aac4810916 0xdfc5b38409169b 0x20cc41382191046)))) (q (q (q (w 0x1eaa5b3c825168e 0x12042458c29183a 0x20d457e8b950a36 0x14fc10c88231056) (w 0x209c5b3877f1356 0x209a5b3cb471066 0xdfc5a38833169a 0x2d9c1de86670812)) (q (w 0x81a5a6c2191046 0x167c2d2822514f2 0x2d9c5a6853f077a 0x13125a6c2191046) (w 0x2d9e1de86a1011a 0x6ec21d80bd15ed 0x199c1d083b706da 0x2e560ec882b183e))) (q (q (w 0x12fa617c0990121 0xe844734c3187f2 0x304c4158c1f1867 0x249c28d4c3586fe) (w 0x86461a8822986f 0x30d65a68541168e 0xd7c00b86e706e9 0x106c20c85eb0aba)) (q (w 0x20a43968b5d0aea 0x2a8c41682191042 0x10cc23f4c399372 0x1b9c20c835e9877) (w 0x17141078592987b 0x1b840e3818d0b56 0x17ac2f686150aba 0x2d742ba841b0832))))) (q (q (q (q (w 0x14cc40188211052 0x2a8c49f87630e92 0x20b43bc87391372 0x1c5461c8518987f) (w 0xd7c3734c41927e 0x147461e83749887 0x15d42ae8b13002e 0x86441088290e5a)) (q (w 0x2a8c49f8715105a 0x120c24384811372 0x30f621988fc9627 0x20b42998b131881) (w 0x209c5a6882f186a 0x2c4e4188b471066 0x19425a6c36309f1 0x157261ac26304ce))) (q (q (w 0x156a2bec57d0346 0xf645554c4186de 0x1bbe22486ee988b 0x305448386ed0bc9) (w 0x2d5c3d587e70bee 0xe6c05180b7017e 0xdfc4138b2115ee 0x2b5656a86148ddb)) (q (w 0x2c6a5d3cba7104d 0x194c5654b1b8892 0x4242634653851e 0x2d1c4194c158896) (w 0x311e2408c1e968f 0x23f247cc3b911f1 0x120424587ab0892 0x2c4c4138ba7168e)))) (q (q (q (w 0x2d1e23783fe9627 0x304a5d3c3b907fd 0x1c7a624cb210bb2 0xf0c33349119222) (w 0xb8456a82c29897 0x241c3f380bf103a 0x2b561bf8af70146 0x2b02626c3790ee5)) (q (w 0x1b843ae4ac187b2 0x2c5c0788b08989f 0xff42604b0981c6 0x13245b34c5188fe) (w 0x31560fb859698a7 0x20ca62bc42711ad 0x2c6440f4c598c6e 0x11942cc8ad50c66))) (q (q (w 0xe6c4a888e708ba 0x1af434284c91056 0x20cc38b89130e3e 0x2c2256ac37f080e) (w 0x263c40f881d051a 0xd4258cc12f12de 0x18cc46b8c5b8642 0x14c42cc85d10bd2)) (q (w 0x11741b683a11826 0x14405d8af70866 0xdc3d58b190fce 0x307c20283b9124a) (w 0x1324413882b0cce 0xdfc41888351626 0x1eaa2ccc2191046 0xee44158ad5124a))))))))) (q (q (q (q (q (q (q (q (w 0x2c822e8c37f080e 0x5ac4d04ad58112 0x15c5148129094e 0x307c1cd85d11856) (w 0x1a143aa85990c6e 0x1f2438f87150dae 0x8644118b13099e 0x16664138835104a)) (q (w 0x24943d589391631 0x1441dc80370fce 0x1e2c3338c1f080a 0x166428f84fd0812) (w 0x864411837f1056 0x16664138835104a 0xe842e8c63711cd 0x16642a0856b183e))) (q (q (w 0x208c1bf88351056 0x21457b45998432 0x208c2cc8755811a 0x5dc09045998432) (w 0x4bc3d58b17012a 0xdc02887e71632 0xb84168881c9273 0x67416a89250f56)) (q (w 0x157c30a846d15d2 0x20cc5ae85750bd2 0xdb421f809b0c6e 0x10141dc836f06f2) (w 0x132441589390806 0x2c4c26787c9106a 0x1d8c41682191046 0x26e4551877f0cb2)))) (q (q (q (w 0x13f43c5851f0812 0x1e2e413893f0e2a 0x24e64138c3f18b1 0x18dc2e78c391065) (w 0xe9401284b7061e 0xdc00684030c9e 0x207c3f3812f120e 0x1e2c07e80f701c6)) (q (w 0x106c3718939105e 0x1c2c4d8851f0812 0x1dfc3bc87150cb2 0x200c4108829127e) (w 0x1f2426584cd106a 0x208c4138b13099e 0x209441885990432 0x18dc5aa88328b33))) (q (q (w 0x1a6a3c5c82706fe 0x1d2462c8511090e 0x162c3c5882d127e 0x209426588211052) (w 0x8644118b13104e 0xdfc5ee85d08f17 0x31622e8c4811056 0x20b429988350e5a)) (q (w 0x15d42898298903f 0x1d741ba80170aba 0xe1c35786e10d1e 0x2084414881f06de) (w 0x209c58984cb099a 0x1d5c29984810432 0x20b44dc8aa30ef2 0x1e2c41785410ba2))))) (q (q (q (q (w 0x20d410c88230b32 0x15aa289c8251062 0x24bc28f45999866 0x208c6298b128ba3) (w 0x2dc40dd478b8432 0x111c2618af701c6 0x1c54623851e903f 0x764204881f11e6)) (q (w 0x15046098571172a 0x1324413837f0f16 0x86441185131626 0x207e1bd8bee8f17) (w 0x2d9c4178c3f1235 0x86441186371066 0x144c58984c9104e 0x24be418878b106a))) (q (q (w 0x208a49cc3e106d9 0x2d524d0c21918a6 0x20bc299872d06de 0x20c431b88331342) (w 0x1e2c41688350a26 0x144e589892f104e 0x18cc1f083db0ccd 0x2d5c2ef89731702)) (q (w 0x20ac1b0836711ce 0x171a2efc37f0c6e 0x10f42d3836d18ae 0x28945d986ed0c66) (w 0x1c7c38c86d70d0a 0x177c62584090a3e 0x133c3e484c91056 0x20cc4138b13104a)))) (q (q (q (w 0x208c28986ef0c6e 0x239a2efc8350432 0xe7462446ed976a 0x1bb41b08c4b0736) (w 0x18dc41585df0bee 0x20d428986ef06fe 0xd4a1cec2191046 0x1b3c28f86150b82)) (q (w 0x26e449f89ab1226 0xe7452c85df8efe 0x20d431b8833104e 0x2cac1398b08873b) (w 0x2dc3f3881d16c2 0x1eac05180b51396 0xe74240848b08fa 0x209c10c882306fe))) (q (q (w 0x20d431b8833104a 0x1d744a0829e873b 0x1d9428f841b0dc2 0x144c2e588211052) (w 0x2c4c41284cb099a 0xe744168575104e 0x1bb641a86371066 0xd3c377c2a30c21)) (q (w 0x98c133865105ca 0x24fc48986cf12fe 0x144424386e31372 0x1bb42ba84cb099a) (w 0x18dc419839d105a 0x200c4108829104a 0xe7641a8b13104e 0x1a843aa853d12ad)))))) (q (q (q (q (q (w 0x2c4c26484450986 0x864411839d0a26 0x144e38d85c8873b 0x2ccc0ab8af10fcd) (w 0xe7458984cf0f92 0x2d2c10c8823104e 0x8664138825073a 0x5843e48a7b1681)) (q (w 0x2c4c264839d0432 0xe744138b4b104e 0xe761bf89828433 0x1bb618d80810241) (w 0x36238dc2930635 0x25400d872d8162 0xffc1dc85408f17 0x11d23d5c36111ce))) (q (q (w 0x8623f3c3ff0972 0xde44684219963a 0x208e1bc84749007 0x13f2414c49709d1) (w 0x502415c41d184a 0x3ac259482d80a2 0x24be29d88e6905f 0x7f24a0c9d50c21)) (q (w 0x1eb24b9c6490d32 0x55c0b387e9015a 0x213419b87ca9307 0xa7404949a1899e) (w 0x72410b80c708b2 0xd3c1a8810f021a 0xc9c38f86d70cf2 0x1c145fd84b28127)))) (q (q (q (w 0x116434840c78902 0x4340e4821707a6 0xd3c1a8810f821e 0x3ac06386cf0ce6) (w 0xe2c42088051072 0x1fa44c18a3c818f 0x5140b081570f96 0xf4e07b899e842f)) (q (w 0x126c23e445982d6 0x4f407b87ca8ce7 0x131a0afc14502be 0x19e6223847f07fa) (w 0x632348c2eb1095 0x193410d82e90536 0x5c1a883530b8e 0xfcc36b8a25005a))) (q (q (w 0x1c6411d823d07ea 0x147c49189f70e3e 0x20ec52d841312fe 0x143c42088051072) (w 0x2c523402d84ba 0x194174829b0042 0x84c1a8835300c6 0x8ec11e86d70cca)) (q (w 0x20ac27e89230e3e 0x2e20e825d12fe 0x11e423f839509bd 0x20f4082844718a2) (w 0x1443c6800b0a06 0x18dc4258217005a 0x201441c8843109a 0x2e05d80371082))))) (q (q (q (q (w 0x6a457e81f5108d 0x8f4426829b038e 0x273c1a883530476 0xdb449f86350d9e) (w 0x307c1bc88450a7e 0x210c3c6805b04b6 0x8c401b88411072 0x140c0a2843f08fa)) (q (w 0x4f42248447107a 0x2ec2408479011a 0x18dc42640218016 0x1996245884b005b) (w 0x4f401081710f5a 0x2c2408479011a 0x18e4426400b8176 0x2c38cc83f0043))) (q (q (w 0x133c1b789f08017 0x2343e5883d08fe 0x141401b80f7020a 0x2ec0af89a9082a) (w 0x2c40e804f0f1a 0x12041b7865c9057 0x1976282847908fe 0x20dc4c1c205063d)) (q (w 0x12cc1d580eb108e 0x1c544fb870507e6 0x267e28284cf0a3a 0x2c4d485050ec9) (w 0x1d94332851e8ecb 0x267c3e584590f5a 0x10cc0478447107a 0x10540af882b0cba)))) (q (q (q (w 0x1e344d480370a0a 0x2c40e80bb009e 0x14ec2d2400b8e32 0x1d96267871882bf) (w 0x20ae18681e90499 0x196c12e899f903a 0x20dc193825301c6 0x2140a0816d0f96)) (q (w 0x146a4d4c78d0016 0x40c4d4871f0cca 0x41441e85030eca 0x1eb44c2883f028a) (w 0x5040b687cb02e2 0x19963c6800b010a 0x140c3b28b391705 0x40c046883d106e))) (q (q (w 0x1f2c4c2883f020a 0x2c042814102da 0x212a332c6650f1a 0x41441e49a98c6e) (w 0x196c4cf49cb8a06 0x2e0c38f825304b6 0x14724cfc3270a36 0xc9c4cf80c70126)) (q (w 0x5fc41e88370eca 0x3dc08281030f96 0x38c0058841100a 0x272c287866500be) (w 0x24e38c800b12c6 0x24c07b815d0f95 0x2ec0a140938cca 0x193a049c00b0126))))))) (q (q (q (q (q (q (w 0x95c32440c781da 0x3bc326466584aa 0x13bc275836c8ecb 0xc8c171834e933f) (w 0x272e1dc890c85c7 0x27c618e82a7063d 0xc72514c8430335 0x81418e4a598202)) (q (w 0x29ee29d8b9894b7 0x2ba654481bf04a1 0x2b721dac0270769 0x1ca41284af18b96) (w 0x6d42b64729849e 0x2c4e04987e89613 0x101258bc16f027d 0xf5c1e14b1980aa))) (q (q (w 0x146c49984b09667 0x16841ed83be9683 0x313c14f4b4b8b4a 0x1dc0ee8aea853f) (w 0x15d448a4aeb80e6 0x24b42af491584ba 0x24b617585750c2a 0x2d565d6853b16e5)) (q (w 0xa2614485f50bc5 0x4ba5aec1b50491 0x168a5b8c0e90a16 0x29bc1b681e907ca) (w 0x14f4232830d0d42 0x1b3c2f385e5128a 0x285c341834f1146 0x11e43aa808b01c6)))) (q (q (q (w 0x111c042847f06f2 0xc9c3f9814914da 0x42442a80ff0faa 0x12843db4b7392ee) (w 0x2dcc5c0c2db13aa 0x25dc223808508f2 0x1ca45404b7394e6 0xff4532819d034e)) (q (w 0x29b4042847f06de 0x2a142998977097a 0xb8413d82fd14de 0x24943a68bed0ffe) (w 0x285c4bb8a6d076e 0x2a0c3f54a658a0e 0x25dc25e84bb14ca 0x255c3fe4a658a0e))) (q (q (w 0x29bc2aa853d14ca 0x12f62838977097a 0x29b425e87550ff1 0x2ab461844bd8a0e) (w 0x2142634a6588fe 0xdb421d8a65172b 0x2e6650b8a6d12ee 0xfe423a88df156d)) (q (w 0x10ec5368a651732 0x109c4bb8a1706da 0x1302213ca6d0846 0x274c40044c1810a) (w 0x29b45588977142e 0x109e4bb8447084e 0x130a532c4df0985 0x2ade1b68ab188c6))))) (q (q (q (q (w 0x248c2b7819d0479 0xd4c48a86cf0ff2 0x14c540816704ba 0x29cc1708951006e) (w 0xe843a687ff017a 0x11fc240849f17da 0xedc3f98a1708ea 0xde41b18977084e)) (q (w 0x2e664bb844714da 0x29aa5d9c08508fd 0x156c478876311c2 0x2d6c50988e18aea) (w 0x11e424085550a7a 0x1fe25dac9770876 0x1ffc5398bb506fe 0x22c23c8493097a))) (q (q (w 0x130c5d9836f010a 0x2e641b684df0876 0xedc53787f3142e 0x20045368977084e) (w 0x2e66551855c884f 0x130646f84c112ed 0x2e5423c4bb387fe 0x2ed62f48624972b)) (q (w 0x11d25f7c44712ed 0x30963508ad911be 0x2dda375c6890dd5 0x25dc25f84c3097a) (w 0x6741b7894c897b 0x29cc05b82d108fe 0xb5417582dd0e9a 0x17243a986d711d6)))) (q (q (q (w 0x10742ba816904d2 0x1e1c3f986370ffe 0x109e5f78801084e 0x304c2a0808717a9) (w 0x29cc25e84df0742 0x2bdc5908c25017a 0x1fe41bf87f3142e 0x2fbc4bb8a6d084e)) (q (w 0x67431344279002 0x12f62b585710ae6 0x12f42a080870bc9 0x124c3a688a505c2) (w 0x28c612849508ca 0x2c8405e8a730902 0x25dc213850706fe 0x12f65368af7142e))) (q (q (w 0xb84309819d1389 0x2fb41d088a50ade 0x17941db85e906da 0x29cc24080a31542) (w 0x1d340438755017a 0xdfc59084bd0162 0x285c4bb84270a0e 0x199a313ca6d15ee)) (q (w 0xe841b683b70982 0x12f431385410ad6 0xdfc57b8b21184a 0x12f64bb8a6d142e) (w 0x29b423a8bb308fd 0x1d8c53544c1942e 0x18bc45346278d66 0x9ec42a8a830636)))))) (q (q (q (q (q (w 0x21404386270582 0x120425e8a0f1146 0x2fb445282e10146 0x1d3423f80bd14e6) (w 0x29b426083b7124a 0x141c50b847512ee 0x11fc29e88ff084e 0x25dc5368a17184a)) (q (w 0x274c45344c1897a 0x141c50b8627876e 0x29b42608379084e 0x2ddc55048ff92ee) (w 0xdb44bb8a6f182e 0x29b4260837911fe 0x14f459449c5942e 0x285c47f836d138a))) (q (q (w 0x29b42608379097a 0x22c558847891ff 0x2ba454049c5810e 0x2a1442a80e70e9e) (w 0x109c2838a0f1426 0x316a3a7c31f14e6 0x2ac6127831b04a6 0x2ac442a80e714c5)) (q (w 0x15840ce81a71502 0x1cec36b865b1546 0x1d3c0f485970e7e 0x131c53983a507fa) (w 0x1f5404280bd028e 0xdbc23184e108f2 0x2a1421385071146 0x12f450788ff1426)))) (q (q (q (w 0x13044e28a1f0e9a 0x229239dc97714da 0x12045f6873f91c2 0x130c0428b7308f2) (w 0x25dc50b89c50e76 0xd9c213850706de 0x12f450788ff1426 0x305c5ca44bd8982)) (q (w 0x29b44bb84bd14de 0x12f4313836c897b 0x141c50b84c106f2 0x109e5368977084e) (w 0x109a25ec9cf0475 0x1aac11e442797de 0x189e5598ab68983 0x1aae23f8479072a))) (q (q (w 0x290c05d8447020a 0x1cee44e842700aa 0x290c3a6c0bb1569 0xd42470c4270e9f) (w 0x25de19388ff94aa 0x93c128825303d2 0x1cec3a749c5828a 0xa9c1a1474f884e)) (q (w 0x2ec21342a7844e 0x283c5488142941f 0xd4a509c4270e76 0x117c60649c7938e) (w 0x285e1c984c7098a 0x2ba40df818f0415 0x283c55a4a6d8e52 0x255a537c73b084e))))) (q (q (q (q (w 0x50c29e89578892 0x1cfa539c73b084e 0x11e4310836f0902 0x22c04682cd08fe) (w 0x29b453988a30a66 0x284c17e87551526 0x29bc45084270286 0x101239fc73b0e9e)) (q (w 0x24b44524a739666 0x5fc4e58bed1503 0xdbc24080d30f6e 0x2ba4166847f08f2) (w 0x3dc045808d1526 0x29bc3a7889d0eaa 0x67439f81410286 0x11f2542c73b084e))) (q (q (w 0x1eda4a7c405129e 0x67450f84931502 0x2532540c48106de 0x5fc13484a11202) (w 0x2a041b689cb0f2e 0x67439f81410812 0x11e43aa8a9301ee 0x23423f837906de)) (q (w 0x1cec2138143113a 0x5fa4a6ca6f0e9e 0x249401a801f00ea 0xde44a684030772) (w 0x904100847f08f2 0x50c54280f7011a 0x1cec3a7873f0282 0x1f5200fc427113a)))) (q (q (q (w 0x38c00f80f7138a 0x1cec21381430282 0x179c451401f9426 0x109c05d801e8e77) (w 0x1cfe05d89f4803f 0x2536521874f884e 0x11fc23c83950701 0x291a509c44713eb)) (q (w 0x299452e4a6f8422 0xe54282887f1486 0x4e4223847f08f2 0x7c21388e1026e) (w 0xb424a6c94d1486 0x1543a64a5d8372 0x1ed2540c427129a 0x18840698a99125a))) (q (q (w 0x2a4c0458ae9059a 0x120423f836f0eaa 0x27140ce808d08f2 0x1f4c08188530282) (w 0x7c2818a8101ee 0x253402a814301c6 0x6545f94a85884e 0x129c17d817f06ce)) (q (w 0x6cc31080d315da 0x28fc5314ab1859a 0x1ed454c889505c2 0x16744928bed0bce) (w 0x2ac441e8a6d0772 0x271454281e90482 0x40c42980e30282 0x1f4c3aa8a930116)))))))) (q (q (q (q (q (q (q (w 0x11fc1bc83f901ee 0x223c04684790902 0x109c4a680550286 0x90600f85031502) (w 0x26fc4c0836f1259 0x23423c84810482 0x109c4a680550286 0x2a0400f85030f6a)) (q (w 0x170c2ba8a9887f3 0x169c1f08a2517da 0x14fc531859f0d86 0x214c071888f112a) (w 0x180a361c4090206 0x176c496c4650c32 0x162c0c886c30bca 0x15441e8a6d037e))) (q (q (w 0x26fc1bf8aaf0206 0x2a62361c08d0116 0xb3431080d307f2 0x2a140ce81e90d86) (w 0x2343e98479138a 0x38c0a080f70116 0x1540a1810310a6 0x109c12089bf1302)) (q (w 0x253400f85031502 0x34e2f38894803f 0x7e21380bb003d 0x109c05d87550279) (w 0x7640dd42419486 0x14e20ddc56b0ae2 0x7c4006827b0f02 0xb0c15f856103e6)))) (q (q (q (w 0x1acc4788239047a 0x69c1a986cf1246 0x2e2c046813a87f3 0x1e543da8051016a) (w 0x11e209dc16902ce 0x269c25086c3811a 0xb743da8897016a 0x258a3c0c42705b6)) (q (w 0x11c4416494d92ea 0x25340b4813b0f2a 0x25d60b387b48277 0x11fa4a6c0b5129a) (w 0x253409e8981811a 0x290c21387810276 0x4ee1208a931116 0x2fc09e808b1391))) (q (q (w 0x90400f84270f03 0x253409d883c929b 0x69c169883e8277 0x1b3c491823d033a) (w 0x96c0ae832706a2 0x3dc04587970faa 0x4f401b80511522 0x90454980bb0282)) (q (w 0x140c4138a43084e 0xd4209dc01f0276 0x20fa120c32702ba 0x58c475494d9702) (w 0x96c0b183f891d7 0x2ec09e43f985b6 0x26fe1f285b8934f 0x27162d28c1b0b3d))))) (q (q (q (q (w 0x100a51fc37f0ae1 0xdb250bc407142e 0x1d3c09d4a6386fa 0x1d3e1bf81ba8277) (w 0x69c0f985330c81 0x6a40d08a468c83 0x190429e873a8353 0x7c4138a930b16)) (q (w 0x275434188a28e77 0x1cec45386370bb6 0x38c0a287d5107e 0x11fc1b7801f1392) (w 0x1cee09d8427026a 0x225c44a82dd0d05 0x5144e186370bb6 0x1a0e281813b01c6))) (q (q (w 0x162c320853d01a5 0x20943e9883d0d06 0x11fc1b7873b0a06 0x22c0468a931392) (w 0x4143aa8a9101ee 0x109c09a80e3003e 0xbac48a40d38276 0x1a0e34c86488c83)) (q (w 0x1cee1aa8c4306e9 0x8e2540c7570ba9 0x140c3ca4a85939e 0x140c3da4a918f2e) (w 0x140c4124a998f6e 0x9ec15f4825904e 0x109c5078142904f 0x304c45540d381a6)))) (q (q (q (w 0x1dda507c54d0a9e 0x140c41e477784ba 0x7c4124ab1907e 0x2a9c4a78af6904b) (w 0x11bc4a8494f86fe 0x185c11c4ab588ba 0x228c28188948c2f 0x1afc2818896956f)) (q (w 0x151452346bf85ba 0x140c4524aed86b6 0xdfc2b74b33912e 0x21fc282889c96e7) (w 0xe841cb847c96ef 0x2e5631b88889703 0x284a069c0d311c1 0x34c09d84270272))) (q (q (w 0x8bc2dc48e19486 0x2e462408b909767 0x11fc23c837d0c4d 0x23845eac4470c4f) (w 0x4e409b8a4316ee 0x238609d842701a6 0x290e0f4832114a1 0x29dc1ef85a30c66)) (q (w 0x20943d583b90b5e 0x1624223836d0322 0x15bc22e853b1702 0x2bdc507847d0ae2) (w 0xdc0a2855506fe 0x14446b86370272 0x4ec06988e1003e 0x2b644e047ab884e)))))) (q (q (q (q (q (w 0x2384028836d0862 0x4e423e847f08ba 0x10c609d842701a6 0x238457e84490a7d) (w 0x2ccc3208a9294a3 0x127c56c8a99104a 0x12045288431131a 0x4e40a2847f08fa)) (q (w 0x109c09d80d311c2 0x120432044318c6e 0x10fc50f84791532 0x109c09d8139028a) (w 0x1cc2320c0d3104a 0x168c2ad81e9097a 0xdb457e85af0a62 0x2ccc54985750c82))) (q (q (w 0x18dc01b89c1104a 0xdbc00f805111ae 0x1eac21883fd06f2 0x19e406988e1084e) (w 0x238409d8139026e 0x1502218c42701a6 0xdfc57b88e70892 0x51435f8a34897b)) (q (w 0x2a44412813b006e 0x109c06988e100a2 0x11e424089148c83 0x2724168808f05aa) (w 0x12f454986410016 0x19e44e088251666 0x4dc0a2801f0c6e 0x34c470813b0272)))) (q (q (q (w 0x1dca005c431084e 0xd844c683790cf2 0x4e409b84310016 0x238409d842701a6) (w 0x4e409b86788017 0x109c06988e10276 0x12f612d88248863 0x2e00584311385)) (q (w 0x10c61b0898d1899 0x34c02884bd1521 0xc6a320c8e1084e 0x2a3c35fc31f1486) (w 0x6ec29885d704f6 0x4dc0a2801f056a 0x2adc047843306fe 0x4e44708af70892))) (q (q (w 0x1a8c3ab813b084e 0x2c0ce8641047a 0x19060698037104a 0x2ac416682d51459) (w 0x51457b808f0c82 0x4e4005819d006e 0x14454888250276 0x190621380d311c2)) (q (w 0x158429989c51529 0x14fc1468a93033a 0xff41b78291156e 0x7044e4808f08fe) (w 0x4e4005801f0c82 0x34c470813b084e 0x273c25e823c803f 0x2094548801f0e62))))) (q (q (q (q (w 0x2c0ce8051006e 0x19e421380d311c2 0x34c09b813911c2 0x1312005c13b084e) (w 0xc6a00fc0fb09ce 0x21c16540d39792 0x227a09cc2d1026f 0x2242f2413b834e)) (q (w 0x109e0ce8aba8383 0x12f62d083db0b49 0x1722320c4130f25 0x12449d47ab882e) (w 0x4ee09d883e904b 0x21443f780e70fa1 0x24560538a0c91c3 0xc724c6c41307e5))) (q (q (w 0x270625e85a11766 0x1a7a4e1ca8d0c69 0x66a0fcc1f90c9a 0x1dc44c54a2d8fee) (w 0x1540de4a518bc6 0x22c5b741bd8282 0x14ec2b84a8d85a6 0x2a4629d856c951f)) (q (w 0x1792549c2ab0631 0x7541244a95811a 0xcd448e4a9983b6 0x2ade2d885a09563) (w 0x2a1c18e4abb8402 0xa945494b3383fe 0x2dde26787e29527 0x5025d9c10310a9)))) (q (q (q (w 0x6e402d4bc982e6 0x122c3d34bef93ea 0x122c3da4bf38fc2 0x10744944c0d912e) (w 0x133c3e6416582ca 0xeac1f84c1b90aa 0x30ae07b89a6984b 0x269a618c44913e9)) (q (w 0x91418f49a78206 0xf02619c28d05a6 0x304a61cc4c71566 0xdb2311cc1f0c46) (w 0x41c18e4c3f887e 0x2dde5bb88989887 0x2d2a624c5331089 0xd8c27f4b4b840a))) (q (q (w 0x2ddc4534c4b86c2 0x131c047831a989b 0x2a5438d4c4f8212 0x10ac216836c952b) (w 0x315e209851c98a7 0x97462cc5750b89 0x317e00d80d898bb 0x9f252cc33714b1)) (q (w 0x1a3c324427d852a 0x1dfc37a83f298c3 0x1fc2631c5090756 0xeac25a4c658756) (w 0x31a608084c298cf 0x247a635c381173d 0x1fca636c3a1072a 0xb8446c87a90936))))))) (q (q (q (q (q (q (w 0x1fa43be89490de6 0x1fc41d285090522 0x1d9c2d78afb175a 0x29ec24087f70ffe) (w 0x14ec2f385e10bd2 0x31c62c2856c98df 0x804639c589158d 0x29843084c75831e)) (q (w 0x24fc637876301ba 0xdbc2548509077e 0x17842f4837f0fde 0x1fc2530c7ff0a76) (w 0x78c0f28a610c4e 0x81c0da856d0ae6 0x298629d87f7145a 0x804563839718e9))) (q (q (w 0x21c3f48a61031e 0xa2c148808b0102 0xe5e149853b011e 0xe5c530c4490bcd) (w 0x21c31343978a76 0xdb43b884410116 0x1fdc1cb84bd06fa 0xe5c25e83bf0a76)) (q (w 0x2d521cbc37f0a76 0x31be29d836716b6 0x1d9a63bca510599 0x1fdc2248c6f17e2) (w 0xdf41cb8bad0a76 0x2fc622485e0872f 0xe5c637c6371001 0x31e62fa8bf0872f)))) (q (q (q (w 0x2fc42fd85f90ec1 0x1d8629d87f718f2 0x80453082910375 0x15c40ec8761145a) (w 0x1d861cb891f0a76 0x24ba5f8c75f0bdd 0xdb2497c3630be6 0x16c449787670b06)) (q (w 0x23c14585e1145a 0x247c2b881d90fee 0x1d8425e85a1072e 0x16c4301492f8a76) (w 0x17e42dc45b1945a 0xdb42c185b1032a 0x12f449785e30ee2 0x15c40ec87610b42))) (q (q (w 0x1fdc29d8397123e 0x160e1de8402872f 0x16c621480530805 0xcfe19f81950681) (w 0xd060b382db15a1 0x17e6299894b0ef9 0x2a323b0c48b0f51 0xeac464491f8172)) (q (w 0x7a401b8246925f 0x252e1cf801c848f 0x93a1cbc3970ff9 0x238a0ecc1df03b2) (w 0x3022546c3610786 0x5a43f94c09828e 0x20ea4bdc97b0f0e 0xf842d14c798826))))) (q (q (q (q (w 0x31f626c8ab898f7 0x193a63fc0491075 0x2d4a640c6e30082 0x14243834b538a16) (w 0x2e1e24a8b868e0f 0x1dfa4b7c50b12dd 0x5b44164c838a0e 0x2bb60c38aec905b)) (q (w 0x2a5a3b3ca1b0ecd 0x60c0fc4a9786b2 0x6a60c081a883f3 0x30a25c3c4f3170d) (w 0x14144c6449d893a 0x30a62828c56931b 0x2e2254ac2931529 0x14245724b898a0a))) (q (q (w 0x315e193890495cb 0x132112c2250b6d 0xf0a330c6470cc2 0x180c2f14c858976) (w 0x314c29746038ee2 0x322604286c2990f 0x24f2645c4c90985 0x14cc2ae4c8d8436)) (q (w 0x285e1de8a16991f 0x2d8a648c5a91279 0x23c4fa4c938aa2 0x325e1c0847c992b) (w 0xb4a64cc0f716dd 0x162264dc0b90522 0xb225acc56d16b2 0x15d44674c9d8146)))) (q (q (q (w 0x2f6c5b74c9f9186 0x14c2024ca18172 0x3296059813c9947 0x6b2653c2070b41) (w 0x1c9c2c04ca98d2a 0x1e5c20b887a8e4f 0x261602789849957 0x32b62d084bd0b71)) (q (w 0x32be45f85751195 0x32c645e8575118d 0x2f6a659c8b70335 0x2e44eb8bdb8172) (w 0x32de05f8a5c996b 0x37265cc3ab0b2d 0x26604c809108ba 0x11e222ecc370c29))) (q (q (w 0xa3c5284c3788c2 0x32ee2778ab894a3 0x180265ec54d0335 0x1a2c363446188c2) (w 0x1a2e1db8ab88c03 0x2472363c5750c21 0x3943274cbf840a 0x330608084c481cb)) (q (w 0x2b2a661cc350dc5 0x2f41694acb817a 0x11fc1ca8aaa998b 0x2141694aab88f2) (w 0xa3459a4cc78372 0x32b411585a09993 0x32a63438ca88457 0xb2a665c3a5098d)))))) (q (q (q (q (q (w 0x9ec1604ccd8372 0x2a4c54c8cbc999f 0x3346198831a9527 0x334e3bf86f507ed) (w 0x20ea66ac99b0015 0x1f4a66bc881034e 0x4bc4b78cd981ce 0x3376299889099b7)) (q (w 0x337e43d83ab1115 0x211a66cc0f119b1 0x2b82670c83703e6 0x21543d78ce38916) (w 0x338c3df4ce58016 0x1f12671c00b1146 0x1fba673c0eb01e2 0x1eea674c5090a16))) (q (q (w 0x1c1a675c1a7014e 0x22740cd4ced93f6 0x279e4f3823a99df 0xfca678c8ab0335) (w 0x18d2679c23b135e 0x69c4604a85950a 0x11143554cf59096 0x1a0628686808d57)) (q (w 0x8f411c802514dd 0x33e646a85c499ef 0x26242ae85e91489 0x244c32a8aa30c22) (w 0x2ade1018ab6948b 0x2946528861b0ea1 0x262a67dc61b0bc9 0x9741a84cfd88ca)))) (q (q (q (w 0xb6c0a7834e99ff 0xa440e082cc9a03 0x70604381c09a07 0x2652682c04910f5) (w 0xec5064d078092 0x1b400e4d0984b6 0x76c137439f873e 0x1cc0ee826e9a17)) (q (w 0x53c3fc41dd80ee 0xb745684d0d8f76 0x343e14785e495a3 0x2af258fc08f163d) (w 0xbac5c94195832a 0x3446611813c957b 0x7f2689cc350ebd 0x7a46564d15804a))) (q (q (w 0x8e468a823c9a2f 0x2c3e2438b0e9a2b 0x8e411d800f0361 0x3f4143831a8363) (w 0x346e00981ae9a33 0x34762b681d916b1 0x78c09bc13714b9 0x347e4cc81b916b2)) (q (w 0x6c632486930361 0x34862ba81a70ab9 0x160a691c4811255 0x112c5414d2580a6) (w 0x349e027813e8897 0x34a63248693035d 0x164a2d6c3d50b59 0x3b431f4d2b8e7a))))) (q (q (q (w 0x31c60da8c709a5b 0x34be283815716d9 0x93a698c3b90b45 0x2a431f4d33806e) (w 0x92e0f4824a9a6b 0x34de07680470c7d 0x330a69cca970965 0x6741244d3b8832)) (q (w 0x34fe267882e9a7b 0x19222f8c4530be1 0x133c4f24d418d26 0xb7c0cf82be9a87) (w 0x351e69686489a8b 0x270a28cc4870a31 0x1b7c21b49c383e6 0x3526367834c886f))) (w 0x17c62e985f10bad 0x1944346875f0a6a 0xd4b8c92 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741068806),(5,1835103),(15,1139531115805270173),(16,15100985398),(22,16711598134),(73,12215115830),(76,64382089098023535004270728),(99,123615100291544634567647238),(105,9335106446426121814170),(114,123615100178952994481725446),(135,212523165492200682788326650029407069528578917757329434),(155,1040432681274695846),(156,12349530278),(157,8486511180284925698087),(175,1094503917571096746),(178,36573806509522561362239505),(198,14905419600110310195234),(202,136351858401432),(212,255045873673483133110347685898),(214,10846928735012546469894),(215,10847144907794660253702),(216,411078048925814595148352666896638757109794),(221,1040455772025569454),(222,69520872336584250657857686),(224,16376553623),(236,128104850071694),(238,62870562861605474578579596),(250,264949393987766175309473579014),(252,19949416053143706691256326),(253,10994736874783114616842),(254,10994736881380184383498),(267,100062068129825),(268,11677712430),(270,18112759891526742782501742838389424141),(274,130307833036971),(277,1135036313881682090),(288,1441184319573041169),(291,792729752825061391),(293,792729752825872427),(300,1657391190573965353),(312,99517681959056),(314,16616688732438838669006218255830958086),(318,1378133375638200343),(319,34458075451054643992690728),(320,1378164162030895155),(321,842274297670443158),(324,1121529913046163637),(332,112443752355270242096283730),(335,62476170255734852596722090179832643650),(339,1135011021960126620),(344,1135041812513849533),(369,1441184319908610073),(415,138551150198940),(416,436900844592824345),(431,14499591248083033849922),(442,1468216364308684806),(443,1468229558448218118),(459,1058472916629209118),(462,1040455222873432206),(463,114910240563337),(470,247615514018881117783834509318),(473,12175256455500821782538),(474,32039412254177977467789318),(489,87971601817753),(508,2089261520731074994070952180129809),(509,7969934805974838927510),(530,1026944424327389391),(531,100615380688935),(536,1053962173465305238),(539,222657145110611),(540,185825116192851),(549,133605428519099),(556,10671595673),(558,299612925157463746132197179424),(560,1135041812513841332),(583,297135835857880420980431011864),(590,16711803081),(594,1026944424662892697),(597,127008090169494),(606,129207784546474),(608,3837283081693209870350),(623,1139536064883155144),(628,1139536065151606984),(630,1139531116141191322),(637,1135030266232520860),(638,12986944728738331623441),(640,827018907908573373639843987526),(649,194070782279728),(652,106389936675054052161749065),(666,194620672491619),(667,194621209362531),(668,194621209395299),(670,15705358563),(671,16242229475),(672,16242262243),(690,75264229494205337832972438),(691,8597223188622178967702),(702,13208413748962376736809),(703,1117027414004367539),(704,13282196222757367775272),(705,1058466322915647630),(707,128108541313192),(708,136355079848104),(716,9150625517433354133702),(726,269902968788200383292715319340),(728,1013423729169260689),(730,138554371817676),(731,130307833036972),(732,138554371571884),(744,299616552193190518950048956448),(749,9335146991469098057834),(750,136355885244595),(751,4464548966684518973472),(759,1675403390463148084),(760,112443752355270242096021554),(764,4243233078744483151910),(767,1117027414004367540),(768,11695686131284848214050),(769,9298276039463032750258),(779,1445681871819456550),(785,1121523315976560825),(787,8523422703179470684310),(792,136355885326525),(794,3539038),(799,1751936541212622854),(800,927820694585745424),(801,1769950939722104838),(802,1139513522008596634),(803,1787965338231586822),(804,14315123789751604543522),(805,282280554242613596177798856738),(806,1823994135250550790),(807,1842008533760032774),(808,15089887040847405711394),(809,8966153550553756844182),(810,3449143),(811,468418345470132256),(812,3514655),(813,3547451),(814,63474139989883294159470606),(815,3186959),(816,193138595101796550231355113478),(817,3514641),(818,14315123789751940145186),(819,127007553347786),(820,3186967),(822,3514649),(823,3547417),(825,123708346933398),(826,3416349),(827,3514653),(828,986402128183607439),(829,3481959),(830,2842911),(831,2547999),(832,23879015370781403396653070),(833,11031603344631304355874),(834,3547423),(835,14499591230488700059682),(836,14647165183078376472610),(837,8412728727938801459403),(838,3187043),(839,3187015),(840,1116992766971658265),(841,3186983),(844,3186987),(845,61146942240142593863819813062277922882),(846,2150183021712667094620374800023562),(848,1058466873409683663),(851,2482270),(853,1094500068474699926),(854,3186995),(855,14315123807345938333762),(857,3383607),(859,10588867999156358742048),(862,3547447),(863,56523849801454888566390798),(864,423371354281492506),(865,14496784534),(866,13208332681418425950255),(867,1693419988130259000),(869,3350845),(870,1441184320109936669),(875,3547457),(876,247616118703174372530829410332),(877,8634067138824709456076),(878,133605428519128),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(882,126457998663854),(884,1053945129088696474),(885,12212194965348715659298),(886,8117414171977224265882),(887,13872496536163193389109),(889,3481935),(890,3514703),(892,2028478670243140771177216585777168),(894,3187027),(895,219909976653907),(896,128657021952174),(898,3383643),(899,104576031414278396255133725),(901,3514715),(903,111838108835827811588194388),(905,2629726),(908,12214599734),(909,133603280773274),(910,486432744248049696),(912,14497234967),(915,2434149150677748454006948261855266),(916,1053944579131490446),(917,827009234103651465859982557263),(918,972865490711117960),(923,127008090243273),(924,3416427),(925,30226244894692669781499910),(926,3481963),(927,14698152095),(931,1382641371768242182),(934,14698143886),(935,1040455772629549230),(936,1099011914909311159),(938,15503843483),(939,3416435),(940,3449203),(944,5829855740962542395422),(946,122407096840658888262115334),(947,9298276039463033012434),(948,423388948615282714),(951,133605831188693),(952,133605831123122),(953,8634058125577939419334),(954,544992735825428536),(955,1441182120482701337),(956,3407966),(957,269902968788159846498022473777),(958,3473502),(959,3506270),(960,1035928531287408799),(965,7969898751339095335057),(981,1657381842778980369),(1011,8154447287659232092358),(1025,1094495120471482569),(1039,1121523315976560841),(1041,118761350357193),(1042,3468343696068628963350),(1043,11437499272096421175334),(1044,1139536065151607001),(1045,94907170881870340119027738),(1046,932332544577421457),(1047,104575551798932480008347677),(1128,133605361385670),(1129,1008901983707070513),(1130,1639370194860736556),(1131,11678122033),(1132,1504255607157899334),(1133,196819561537603),(1134,196819561537571),(1135,125359158403281),(1136,7600896314770914394139),(1137,113813011112078),(1138,136349106503729),(1139,9150625517433353994438),(1140,29319698112917294823981078),(1141,175925618745361),(1142,11142049619144025038865),(1143,102816283074587),(1144,3383655),(1145,3383583),(1146,2629919),(1147,11843233051280771596310),(1148,1058459725644046478),(1149,1026937277300465809),(1150,14497235097),(1151,2213875027614258954266),(1152,1117019166458323040),(1153,9150621011629736509529),(1154,51681073430560),(1155,10551947470165694996502),(1156,708176663915671796788658708502),(1157,103366643826839),(1158,932357836364963985),(1159,157783677075488),(1160,194067560792096),(1161,3449209),(1162,232749654376484134973912326158),(1163,3088753),(1164,8264979067335235330075),(1165,436900846807679008),(1166,12617998506),(1167,100616455323807),(1168,16309076118),(1169,3383599),(1170,125358889861273),(1171,3088737),(1172,299612622926008835875686055961),(1173,1585320401054597151),(1174,138554908549300),(1175,1135035755065368651),(1176,4464634540025912688710),(1177,2892123),(1178,133603012305049),(1179,2842718),(1180,1067478470241165512),(1181,423355959239426062),(1182,2028448957264014187371642338213922),(1183,3383390),(1184,931005871208383140415272714336),(1185,133605428519114),(1186,3383611),(1187,1035907085978312785),(1188,544999332895195192),(1189,114910240571529),(1190,1008925625757204537),(1191,1040456872140914830),(1192,8412692695292820635790),(1193,544992186069549104),(1194,8966158066798841749654),(1195,16309305499),(1196,1058448728514674830),(1197,269902968788123804504984715298),(1198,11142297321521979711530),(1199,1094478076094898346),(1200,175925618925600),(1201,10738720910),(1202,96722109052197495193927712),(1203,133603280773279),(1204,101167352135833),(1205,101167352135703),(1206,108205613165563492789141574),(1207,10551947470165694996494),(1208,10551974509357457203214),(1209,2150183023526277184971203076702218),(1210,981868288160776225),(1211,2176931996571732779034),(1212,11142315338119512449038),(1213,123155906691105),(1214,13577348622738778431536),(1215,124523823969273488976773152),(1216,13288824982),(1217,1058448728716075162),(1218,1013406134097330321),(1219,100615985512590),(1220,1396182408629731366),(1221,1135043461982617785),(1222,1504255607157899278),(1223,10551974489564368805902),(1224,2629947),(1225,1445681871819423758),(1226,232747236229651964539936358414),(1227,134702725243050),(1228,1044962122311065775),(1229,15100739608),(1230,28411970586423007132172302),(1231,1026944424931295389),(1232,57128644878783260614418486),(1233,932341340871843994),(1234,123705729695897),(1235,12550668447),(1236,139100435710006),(1237,3514721),(1238,2892097),(1239,2744623),(1240,3416379),(1241,86322065391674),(1242,87421711761561),(1243,15100788766),(1244,3440734),(1245,29319698112943136233275424),(1246,3481903),(1247,138554371711148),(1248,9298217483319410770074),(1249,3948026603128125538351),(1250,1058470170803519662),(1251,2066283060625804623894),(1252,1035928531555958934),(1253,1058459725644292241),(1254,423364756406321166),(1255,3547439),(1256,1040432131183337622),(1257,9335079442422691348680),(1258,1117015865104793657),(1259,932341340804694166),(1260,932341891634380959),(1261,138550546104488),(1262,103366643802285),(1263,102815075917977),(1264,133606032556210),(1265,16309330098),(1266,436900847076114464),(1267,1589797059895312398),(1268,29319919527920163138961440),(1269,14698610838),(1270,1058448728581857446),(1271,1062978718233223343),(1272,102816485294234),(1273,1094504467595583658),(1274,126457931743382),(1275,3383631),(1276,2892111),(1277,3416411),(1278,1094503917571162290),(1279,114363102470286),(1280,1044962120432017583),(1281,1040432130981970062),(1282,138548934582331),(1283,1035930179346415677),(1284,1089973374874959933),(1285,1612355193964904486),(1286,28411823012470417455759374),(1287,15369625702),(1288,8633787858466026315806),(1289,126458535723158),(1290,8634085096041432768608),(1291,8670996655768945770638),(1292,8265123215508995563547),(1293,16309330130),(1294,14497259670),(1295,1745049),(1296,102816686727318),(1297,102816686727321),(1298,3481969),(1299,138554371612844),(1300,819754099772031030),(1301,1441182670238515217),(1302,810742502202261534),(1303,120410080493651),(1304,136351858475181),(1305,8486484158686758821927),(1306,31131906138136776894717966),(1307,3039543),(1308,103366643761203),(1309,103366642786347),(1310,87971601817750),(1311,127008761307302),(1312,102816753819802),(1313,6973639401789924311054),(1314,1042418959786412277014991396902),(1315,247607957051759260403119505414),(1316,13872496542212319518776),(1317,102816283836477),(1318,11142315338119445266446),(1319,1117021357562339383),(1320,9298253512116429856951),(1321,136349642858551),(1322,1445688469694529562),(1323,9150422825756194070571),(1324,1139531114798727325),(1325,1058449279075868826),(1326,1040432681274695830),(1327,118761349890119),(1328,16309305522),(1329,1040456872476901575),(1330,9335079442422691332250),(1331,1058466322848465038),(1332,1441218404903419936),(1333,1693419987257720888),(1334,8634112156677162000526),(1335,2028404386888390116774549011906566),(1336,1058448728581857422),(1337,8634058125027915120782),(1338,13651108582383788974135),(1339,1117027414004408500),(1340,14698496187),(1341,1094503917571219669),(1342,123616539322239865447612450),(1343,1026936177453219993),(1344,1878064824006098994),(1345,120960977617083),(1346,423364756406353958),(1347,103915594293390),(1348,96218677321870),(1349,11585073225236054728730),(1350,1053962173465305230),(1351,1094503917571063974),(1352,1094503917638443174),(1353,8375664084311025746090),(1354,134156727582907),(1355,4206308054953573843016),(1356,101716571013289),(1357,8412728722990328021142),(1358,118761148981398),(1359,123708951306390),(1360,133605361270938),(1361,3449191),(1362,1013429223841546390),(1363,127007486197902),(1364,1026944424931451080),(1365,1026942225169875094),(1366,1026942225169916054),(1367,936862535503962271),(1368,139100771688618),(1369,120410617782426),(1370,1026940026213752974),(1371,1139539913509134509),(1372,125359426838732),(1373,1139539913509036205),(1374,1441218407722090521),(1375,1026944423790428310),(1376,1026942225236975816),(1377,972892982260392139),(1378,1914089222441615402),(1379,8560329705972183711912),(1380,125908712800351),(1381,133603213631654),(1382,1094477526070542490),(1383,1013397337668722830),(1384,544987235649716256),(1385,133605361385622),(1386,127008090218647),(1387,299615947582526593068041658412),(1388,1058466322915647686),(1389,1094498968359362743),(1390,133056142303399),(1391,101167352160406),(1392,436900847076180000),(1393,133603012305055),(1394,481935743771099215),(1395,7505387856700126030729720984199195),(1396,1035927981598785678),(1397,62871485144761566481203340),(1398,3652689537967054733318),(1399,86441664356061815668711446),(1400,124807925784691),(1401,8412665670396320243912),(1402,515043509127709532471063355532),(1403,127007687565462),(1404,1013413832088191132),(1405,1139539913509396685),(1406,1139539913509298381),(1407,716156463458951310),(1408,932332544308986001),(1409,133604756594739),(1410,100615380738099),(1411,120960976576539),(1412,1044962122311000233),(1413,102815746965565),(1414,1657384043480358991),(1415,106389936675054051289276448),(1416,436900846807670816),(1417,12214255646),(1418,3468397745861227175958),(1419,1013397337870123150),(1420,936862535235526815),(1421,16309223607),(1422,15100919854),(1423,1769651),(1424,127008090243279),(1425,133606166618271),(1426,87421510402081),(1427,423370803921633306),(1428,133605831123154),(1429,423369154989801494),(1430,436900847076179993),(1431,1013397337668788374),(1432,1035946675645563080),(1433,842269349196808334),(1434,12349530290),(1435,423371354281426970),(1436,14094090329),(1437,544999333499224152),(1438,12802477288001504935968),(1439,240188780772735499330029838367),(1440,240188780772735502628699062304),(1441,1612355193965133894),(1442,116010826260658),(1443,977397131576467658),(1444,136905641050262),(1445,8670987648019868377263),(1446,8265136760399987286172),(1447,11584965138294637936671),(1448,1612413468148555846),(1449,12765561280205473407007),(1450,9298253517067185127626),(1451,74961665912330613857763511),(1452,1117019716348870822),(1453,139104530219221),(1454,1040428282691272873),(1455,73752592536779443454320793),(1456,423355959239458838),(1457,8707921672962785788108),(1458,1135036313882042570),(1459,129207382008015),(1460,238048294404128),(1461,2941275),(1462,51681073496096),(1463,100616052662426),(1464,10551947455322220896270),(1465,127558852665510),(1466,101167351095319),(1467,1135026963334570077),(1468,120960977666258),(1469,14496743507),(1470,990895282853224588),(1471,14094090311),(1472,15638012054),(1473,29319919527920163071852573),(1474,827042477460491789297842208840),(1475,1139544310682984601),(1476,53332488683599),(1477,118761349963929),(1478,1139536064882999453),(1479,12766097270135124099163),(1480,10067058759),(1481,1441205211099496473),(1482,16711794766),(1483,1022603758023075036290379014218),(1484,1896072624640639014),(1485,11843246596168608317472),(1486,14497136791),(1487,1769670),(1488,123615579938415748407484426),(1489,136904701657289),(1490,513466439257718867),(1491,1058460275534569670),(1492,623996742166823858302160109778),(1493,720663361889706126),(1494,1094504467595583690),(1495,118760544854169),(1496,127558852616358),(1497,1008893738108059706),(1498,1121523865061097589),(1499,12322848430735546228806),(1500,130307833053387),(1501,1630361895557636173),(1502,14765744330),(1503,120960977617053),(1504,133605428519069),(1505,62871706699349633019265160),(1506,14765744203),(1507,29319919527920163139026976),(1508,1013397337601654926),(1509,986391685037965469),(1510,1135043461982617789),(1511,73450951463264434129682638),(1512,240188780772685932243049463830),(1513,133603213525146),(1514,1040456872946253974),(1515,1139544311555645621),(1516,226503153811488),(1517,101167351980187),(1518,15503917257),(1519,16309223574),(1520,14496194583),(1521,1094477526137757862),(1522,1026942225773822109),(1523,14765744282),(1524,436900847076106272),(1525,995348850271707168),(1526,136904500256972),(1527,63476206412576951104569487),(1528,1837532977048485940),(1529,9150287705671201398812),(1530,2028384577127457100133599765872650),(1531,522480785271013458),(1532,127008761233513),(1533,118757927362643),(1534,102816619479190),(1535,12550856870),(1536,118760544583763),(1537,2332724719933924086383570313297926),(1538,8966176069101918019757),(1539,133605831172274),(1540,86441664338046867269173273),(1541,130306826453197),(1542,9150566928848098377817),(1543,1094478076094898330),(1544,1121529911972421813),(1545,127558852821199),(1546,133605361270971),(1547,1058466323519676623),(1548,8670996651920655474888),(1549,8264979100320718872634),(1550,125358017413273),(1551,15503917263),(1552,56825896802486888877424785),(1553,103366643630231),(1554,100949253964441708053258310),(1555,8412701696994047139994),(1556,1585320401323024416),(1557,10738720925),(1558,76473708738656327737770163),(1559,7859258829188887683222),(1560,133606099501206),(1561,6899906538516784529551),(1562,1842027226665984034),(1563,134704671662230),(1564,1053962723422486682),(1565,13288783955),(1566,14496768083),(1567,125358487208136),(1568,1612398074985767010),(1569,986391685037899935),(1570,1026942225639629000),(1571,15503843417),(1572,8486321992267675230262),(1573,1135028616763613340),(1574,1135030266030686301),(1575,120410080772283),(1576,66499000698578620929720463),(1577,1026944424327389329),(1578,13355924648406880313355),(1579,423370803787333661),(1580,1657391190574424112),(1581,175934544412704),(1582,1657391190574424111),(1583,65289410570967669760229521),(1584,12064621012759039246370),(1585,481935193277063182),(1586,8043492043707663343646),(1587,104576031423286146071388186),(1588,990912328639144093),(1589,126458334396616),(1590,1094503917571219657),(1591,16711401502),(1592,1121523315976298665),(1593,74961924229792541808378024),(1594,614089292400864661346956189867),(1595,76171477315281164491440278),(1596,927841585306673206),(1597,1058460825156141226),(1598,1026944424931451097),(1599,7600878243190485016591),(1600,16617053857906804222925970538349322246),(1601,28723388447),(1602,1053963822531436699),(1603,68917073743777711762178193),(1604,1769627),(1605,120410617364573),(1606,18112759891526742782501747786997104674),(1607,13208386729564038815782),(1608,18112901908010467452966108524538298402),(1609,8671001163217602461900),(1610,126457663086742),(1611,1035946675377078422),(1612,100616052662429),(1613,133602945056927),(1614,828762948696850455),(1615,138555109982313),(1616,101167351988383),(1617,936862535235526801),(1618,824246703410593945),(1619,8707921672960638042284),(1620,2028374673607142817089751238328326),(1621,1008919575893114961),(1622,1135036313881641130),(1623,1117025763930816617),(1624,1117021365884239977),(1625,1116991675178483832),(1626,932346290217803935),(1627,1040432681274695839),(1628,13355924648408021327914),(1629,1026944424931434653),(1630,124806650757288),(1631,129205234262191),(1632,990912328102273181),(1633,247613398103517356856889974818),(1634,12282380454),(1635,1040432131183337627),(1636,12550865079),(1637,120410617364555),(1638,1040432681274720431),(1639,11437499272096421175318),(1640,1139513522210095258),(1641,423381800648753166),(1642,10201325592),(1643,8486430115490425069607),(1644,981870484633411611),(1645,708167594684214036332414230542),(1646,8486484121854260568154),(1647,8265123242997524987979),(1648,8633913996085943459883),(1649,73148276912643758413807648),(1650,67706708771828323725033504),(1651,711654509138894875),(1652,113260301639771),(1653,69518842685763405895426071),(1654,126034464712438064106168349),(1655,1008905284121591904),(1656,1035926881885814886),(1657,232756908816962640674497576974),(1658,9150620988537844391975),(1659,411077715929231053555777641852316439298054),(1660,111234605111670284833128492),(1661,1121529911972405426),(1662,1135043461982658745),(1663,175925887361056),(1664,1441184869798633497),(1665,134156727550135),(1666,8265069139324829949967),(1667,232756605441688001758707834902),(1668,28411823007966817828388881),(1669,101716705263788),(1670,1035914785915191329),(1671,1099011913835569335),(1672,846779545021571226),(1673,1679897640080646178),(1674,747805852612901954708832616486),(1675,1135036313881641003),(1676,103366643851421),(1677,10847144907794660253719),(1678,9150625516330419536014),(1679,1117019716348993711),(1680,13208413748962376736815),(1681,1585386372356243487),(1682,8670956117324985655441),(1683,788217906391629969),(1684,2069053383298060412922936460328966),(1685,1914089222441812010),(1686,117570471193471488694116358),(1687,53330340937759),(1688,1062978718568915114),(1689,96768768655375),(1690,117570471175457090184601610),(1691,963141229284199191599173033999),(1692,57491423260008848801965767422439391258),(1693,2028481146123219314910669719347234),(1694,96768768688167),(1695,104575662488404121520398365),(1696,10884029392041627942946),(1697,3579091738697773875229),(1698,11437526291494759424041),(1699,16616688732437931716369072554770653190),(1700,226503422312496),(1701,503637843795665278203456558679590902759458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565788,get4 s2565788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63429a85ed0ba5 0x10432647238e46 0x7ac11c4d4d808a 0x17141c685809a9f) (w 0x354610a821b0b8e 0x2fc6328845717e1 0x4da6a9c1f30611 0xba44ad41378372)) (q (w 0x185422b85ee9aab 0xe9420045ef8c22 0x355e024896e8803 0x1f2a6acc1b30271) (w 0x1d1c1404d5b85ba 0xc7c11083428e8f 0x19c407a4d5d8636 0x93c10c40f58c8e))) (q (q (w 0x94c01b819d046a 0x19c60c287468c8f 0xb643a3c26506a5 0x1806300832c9abf) (w 0x16cc2d14d61852e 0x358e16b86488b67 0x3d6021804701e9 0x15ba320c41d0c81)) (q (w 0x1143b2456f8b0a 0x359e135824c9acb 0x31fc3f44d6983fe 0x294c34887ac98ff) (w 0x35ae02481308d23 0x35b613681b3049d 0x34c26b7c25d1209 0x30642cf4d318b5e)))) (q (q (q (w 0xcd41988cee9833 0x27360d389cc9ae3 0x113c1e480451901 0x1a1425984b516e2) (w 0x18d457089fb0716 0x3a4267877913ca 0x2ac321866a9903 0x35d650d88b29ae7)) (q (w 0x35de3d182dd0f19 0x30a25dcc59b1771 0x2582289c4130a26 0x1b626bccc29135a) (w 0x13443714d7b911a 0xca41a74d7d89a6 0x1b8c19486509aff 0xb544b44d81869e))) (q (q (w 0x21e407587d09b07 0x361e0db81389b0b 0x36262a585470c1d 0xd4c0ce82d505a1) (w 0x9cc4b44d8b847a 0x1fa416e8b6c9b1b 0x19645b84b6d8ffe 0x27ec1e484b49b1f)) (q (w 0x3646266877913ca 0x20da6c9c02f0245 0xc408f4d9581e2 0x364e19d8d929b2f) (w 0x231a6ccc4cd1279 0x19ac0554d9b94ae 0xd541ab86808cd7 0x367e12e8ad09b3b))))) (q (q (q (q (w 0x1e126d0c27b0d81 0x14626d1c16102d2 0x300c2594519881e 0x28ec4c44c03896a) (w 0x356e6ad87e09477 0x369641d82dd110d 0x369e51482dd1965 0x315a6d4c1610fa1)) (q (w 0x219c49e4dab82c2 0x1da6d6c88d101a 0x1b8a6d7c253006e 0x8b408f4db18996) (w 0x3cc326422d867a 0xdbc5fc8b0c9b67 0x36d60eb80de97f3 0x1c1a5a7c1f3169d))) (q (q (w 0x12046004db7899e 0x3bc1d884b69803 0x87e10f819a9b73 0x36ee42e8db70f99) (w 0x21826dec1a7191d 0x231a6dfc85b0d8e 0x2dc26e0c86103e6 0x200235bc4cf0d6e)) (q (w 0x1faa5b8c86312de 0x1ada6e1c8510092 0x52c5774dc58826 0x55c0b387a89b8f) (w 0x5440a587a69b93 0x1ea40ad87c49b97 0x122c443415b9b96 0x1246e24dcb8f66)))) (q (q (q (w 0x373624588609b8b 0x66a6e7c48b0f05 0x122c4674dd18f36 0x37343d74dd38f86) (w 0x14742098dca9b9b 0x116c14f4dd58a36 0x4b402488e0853f 0x2dc444c4dd78262)) (q (w 0x37662b4847e96e3 0x376e43180f11131 0x129a6eec59908f9 0x10243334ddf86ce) (w 0xdfc5078ddc9bc3 0x218c0f988c89bbb 0x283c2cc8ad49bc7 0x377256ac55506fe))) (q (q (w 0xdbc61d4ddd8aaa 0x37962a7856a9877 0x1f826f3c37f08f9 0x371644388971b8a) (w 0x11e423f8395094d 0x37ae2ba87749bd3 0x214a6f6c37f12a1 0x30dc2ff4c1b9836)) (q (w 0x106c14f45ff94ee 0x2b8459d87630832 0xa7e2ba893f1236 0x29de3e680e910a5) (w 0x36a56fc0af15bd 0x30de05b89690102 0x1f4a6f7c3bd1389 0x66a6f8caef120e)))))) (q (q (q (q (q (w 0x10743c24df38fb2 0x37de67288609beb 0x4f40a0875500b5 0xfc4434df9817e) (w 0xf646424dfb8f46 0x34661978d18990b 0x34fa612c5091849 0x141c6e34d3f8a06)) (q (w 0x36e62858db89b8f 0x341a485c0871215 0x14145874d078a1a 0x1c9e2a38726961f) (w 0x16b25fac18317e9 0x219c6bd45ad8a92 0x34260a98d089af7 0x3542283c50717a1))) (q (q (w 0x61413a418b8316 0x2096286882484eb 0x334a35bc5030d6d 0x140c6404bd18a12) (w 0x178629d85e08a07 0x319a282c5050a31 0x52c35b45198a12 0x300e2848c028d6f)) (q (w 0x1e12281c14b0a05 0x1f8a633c795099e 0x327c3ba4c8181d6 0x32b61178cac99a7) (w 0x21524f6c1b313d9 0x1cea22ec86108ba 0x1f526a8c55d002e 0x2fcc3ea4147828e)))) (q (q (q (w 0x2b5656a8ddc9bfb 0xdb26eec0e70615 0x12045bd47378e6e 0x380626788969bff) (w 0x380e1b7819d1415 0xdbc2eb84270ac1 0x109e23c847d0866 0x13f2702c0eb0a31)) (q (w 0xdbc5a14e0782aa 0x382e1488b349c13 0x2f42f284651bd1 0x37a62248b1b0522) (w 0x8e2706c0bd13d5 0x59c3d74e0f84ba 0x384e0b68b6e9c23 0x385614680bd1391))) (q (q (w 0x2ef270bc04f15fd 0x386e1de8e1996ca 0x18f270ec08f05a5 0x23c46204e1f8a1e) (w 0x3886027817e9883 0x388e62e85a70c65 0x38961bc84ed06d9 0x388a713c28d0635)) (q (w 0x2b843a485e90992 0x388e190893f1676 0xd42714c93f12fd 0x2c5444846178c2e) (w 0x35ba715c85b0ff2 0x106c6d84e239c46 0x122c28f851b0c9e 0xb942a48c8c9b63))))) (q (q (q (q (w 0x106446d88dd05d2 0x25fc551896118ba 0x26e46b786cf0e92 0x121c2ba825d127e) (w 0x364a646ce230906 0x281c4f44e23971a 0x35ca716c4c909ce 0x25bc02280411b62)) (q (w 0x1dfc6c887150cb2 0x35ce0788b15127e 0x35a6d8c0b713d5 0x862717c09502ee) (w 0x251c7144c8d991a 0x1fe2714c25d1c26 0x204c15a8e291ae6 0x224442d88a910de))) (q (q (w 0x35cc5038d6e9ae7 0xbac0bb87ba9ae7 0x281c4a389610242 0x35bc48d86cf0642) (w 0x38b42618083127e 0x36c44814e2984ba 0x143c6b98e290902 0x86470a8e1f191a)) (q (w 0x48419c819a991b 0x6400d8b8d1b26 0x2bc7178d73812a 0x37244bd87f70f8a) (w 0x143c3ba82d516de 0x254c28b8575028a 0x5840ab8b6f0ff2 0x387c12e8c8d028a)))) (q (q (q (w 0x2144e44c8d8432 0x32366468d938116 0x132c6d8c65f0d5d 0x2b8427e804d0836) (w 0x24fc38a8b111236 0x241410d8c589c53 0x116c3718c350ca2 0x37ac59d82e905ca)) (q (w 0x1d242ba88db11ba 0x1d8c6c489b91546 0x34715445b927e 0x1fe4448896f1c52) (w 0x106c22d886f10b6 0x246c5708d890832 0x1dfc32c893f0ec6 0x344e68985ee91b7))) (q (q (w 0x13620d8db10099 0x2b8420c841b08b5 0x10f42f2445b9236 0xd3c16a8cc89b63) (w 0x24fc3678e270642 0x11f47018e1c9c53 0x116c24080bd1672 0x252222dc9b91546)) (q (w 0x2c9c05585cd05d6 0x1abc0128a970cd2 0x3cc2658971096e 0x236c4488e2b0002) (w 0x2b8442d88a910de 0x10643bf870b0cb2 0x63fc891b0836 0xde4000844714c9))))))) (q (q (q (q (q (q (w 0x275c2018405074a 0x10244a3888100a6 0x22ac118891b1622 0x472000c2b5017a) (w 0x30843ce40ab82ee 0x33c43ed82690642 0xbb469f8353069e 0x2244367870b05aa)) (q (w 0x24fc3bf81b3166a 0x10cc041808f088e 0x240c05b8b391c3a 0x38a422d885b0002) (w 0x66468e1f0a1e 0x3ce102828d063d 0x2ce459a82d50bbd 0x40458085011a))) (q (q (w 0x5840ab87c48003 0x19a60ab87ee88b7 0x28b246dc4e70985 0x127c0ab87f71c46) (w 0x6cc2af836f08fa 0x143c4bd8145033a 0x240e6e480b708b6 0xb424a3c1570ff1)) (q (w 0x37240578adf1206 0x2ce24b8c14516de 0x37ac4818c219c3a 0x2a8c4b882d505da) (w 0x372405785751372 0x2dbc4a3814516de 0x40a28c8d1c3e 0x23402a89f49207)))) (q (q (q (w 0x240c0a280bf0282 0x37aa4b8cc8d0002 0x2ce44a38dc91b06 0x25c40458085011a) (w 0x20aa481c0011206 0x15dc6cc482b8cb6 0x17244f284550af2 0x1d2438a841d09fa)) (q (w 0x295c67c4971927e 0x1d0c0c682390af2 0x36440208d4d0352 0x384c3ff80f112de) (w 0x21d440c89710f46 0x196449f8749116a 0xc9431a89cf0efe 0x36ac3f08d6f0646))) (q (q (w 0x25c6419825d10c2 0x25c444b84e717cd 0x9746d587e1119e 0x230470a88611066) (w 0xa5466149719206 0x3644360841b089e 0x350c69f834f15c2 0xc9c2678dab01d6)) (q (w 0x1dfc385893f0d9e 0x13620e804c889f 0x1f8252bc3250ca1 0x2e44eb4be789ce) (w 0x2b846ff84b2991b 0x156a678c77f0e16 0xc8c2e786510af2 0x2cdc5938439064a))))) (q (q (q (q (w 0x9c01286fd096e 0x13437186af0e76 0x2a8c3bf870b0836 0x14cc1da404d9372) (w 0x232c2198427096e 0x246c2408b1b08f2 0x3467884cb009a 0x1c2c3ab8aa312de)) (q (w 0x26e458a8d910cb2 0x21d440c877f0ef2 0x13607880bd116a 0x11fc1bc8a65119d) (w 0x1ffc0268897088e 0x8c445b83eb191a 0x11c1d643b5817a 0x1ffc1fa85010706))) (q (q (w 0x2e7c395836f0702 0x111c2408455112e 0x27d42098b111852 0x1c5437a83b5110e) (w 0x218405e893f0efe 0x206428789711c52 0xed648188c1116a 0x109e5b080a319e1)) (q (w 0x109c67880bf0ffd 0x1b040518b048873 0xc9c3ff8b611a5e 0x10e2280c8610fc2) (w 0x4243f08897099e 0xed448180e301fa 0xc9c2678bc68873 0x2f6c07b82d50fc2)))) (q (q (q (w 0x1cae6c983b48dfb 0x1ffc39582310099 0x27d424083eb0dfa 0x214460889708f2) (w 0x10e443083b5011a 0x3fc280404d9206 0x240c21c804d020a 0x1ffa026c3b501c6)) (q (w 0x5840ab87e11932 0x136481804d028a 0x28aa1dac16b1949 0x61c2eb44398e26) (w 0xba43a34501830a 0x1c4e0478b448dfb 0x1cae042808d1671 0x1d1e0b481670f05))) (q (q (w 0x32e2481c14516dd 0x1dbc27b49718a66 0x2c160ab87f69457 0x21e25a2c16f0281) (w 0x2f1e67487f10a1a 0x1eca652c6390015 0x149c2024ce9829e 0x2264285880099e3)) (q (w 0x222428488988a17 0x33e631d87668a13 0x1436400850d1111 0x1244238842507fd) (w 0x17dc6d84d438016 0x360e248898a8bef 0x34a530c29114c1 0x30fc54d40d3851a)))))) (q (q (q (q (q (w 0x2b0c25f4a9b953e 0xedc45d8a9a9587 0x30fc2908bbc987f 0x2f42238e0d13ea) (w 0x142c61fcca50016 0x2c7c4e44d93994a 0x2fc6468aa51b33 0x14ac0d981bc991b)) (q (w 0x22c23c89c905a6 0x2fc0058c8d011a 0x18e428441bd9b26 0x29aa6c9c00b191b) (w 0x23c42ba855f1722 0x23c636889130d9e 0x6f661f81bd1b25 0x264a509c0bd1425))) (q (q (w 0x8f24c9c96104ba 0x37942cc4c3f84ba 0x248605e89208b33 0x2ae45d388e70a82) (w 0xdfc60f8499092e 0x6f42aa800b141e 0x36c62238a8291cf 0x2c31c88e70a19)) (q (w 0x37fe12e85c49bcb 0x3832701c4db0a19 0x41405f800b154a 0x2c4738c8d1bca) (w 0x3796046813c91cf 0x239c00585271c19 0x307a5e3cbc71c2b 0x10842aa8a0f1572)))) (q (q (q (w 0x6f45e3800b11ce 0x37e40dc891e978f 0x2c248852918a6 0x2b240de8bc711ce) (w 0x2b266f28bc68a53 0x11e4564852d11cd 0x2f1c05f8e150a52 0xdfc55f45298016)) (q (w 0x2fc2948421141e 0x239c0de85550016 0x18e428641bd978e 0x111c5bc450d8016) (w 0xb740d389c68a53 0x2c45d868a91cf 0x271c5a384be938f 0x14a400586390a1a))) (q (q (w 0x2c45d8ab88a53 0x10ec45d8424938f 0x14a421089c71586 0x2c31c800b0a1a) (w 0x14361dc8ab8884b 0x2c31c84250a15 0x14a62d5893c884b 0x179a285c6390a15)) (q (w 0x380c212493d963e 0x22ec1b649c78016 0x14843f38379157f 0x2c26b84d909b6) (w 0x10923f3c425138e 0x10963f3800b0a46 0x1096212850b0015 0x1dbc3b38ac116c9))))) (q (q (q (q (w 0x2c295873e8a17 0x148e0058c8d084a 0x2afa09ac1350985 0x11e23f3c4d909ae) (w 0x4d62238425026a 0x148e291800b0a5e 0x148a4e3c1450e7d 0x148e652800b0fce)) (q (w 0x2cc23f3c0b51c2d 0x37945c54abf8892 0x148c6c94ac1816a 0xd9c22086da8a47) (w 0x5640b187848db7 0x239c05188f09587 0x275c0818a6c91cf 0x6f402a8b1908e2))) (q (q (w 0x239c4b048f1884a 0x109404981a704ba 0x2ec5ef48e7837a 0x14ac564c42514db) (w 0x31043674b478016 0x20d429988eb1632 0x239c46687c30f4a 0x18e421288c30aea)) (q (w 0x2c31c88c90016 0x307c5a388cf11cf 0x5cc0ba852b14a6 0x24c31c8523028a) (w 0x2c6600581bd084a 0x109405d87551549 0x112467c4b478016 0x2b242488b470a7a)))) (q (q (q (w 0x2de600586390a46 0x239a5e3cac10849 0x109404982dd1586 0x321420148e7837a) (w 0x233a561c425027e 0x3354561805111ce 0x18e4297899f178e 0x148c56a8b19084a)) (q (w 0x239e5bc85410016 0x2c31c8c9f0c29 0x1f0c47587a49587 0x25425e3c00b0c72) (w 0x1244212814108e2 0x1b5c5e34bdf8016 0x150456a8ac30eda 0x6f4212809314a6))) (q (q (w 0x20cc0b18a349587 0x2b0c3e087a31182 0x294c5ef803700a2 0x239c240849b11e2) (w 0x148c5bc854115aa 0x2c0de84250126 0x2c31c88bb1632 0x2bac41680349067)) (q (w 0x5d4028840508e2 0x20b6005849b084a 0xee4473c0bb1535 0x23c6212800b155e) (w 0x235c0a286bf1069 0x1442978b1f0206 0x100c4e28b65006e 0x2c31c84250772)))))))) (q (q (q (q (q (q (q (w 0x2a35fcc1f0a7e 0x23c435f842511ce 0x18e445d86bf9592 0x69c50348358016) (w 0x1b5c4e7834d047a 0x1e8c1fc88c091cf 0x36fc40c88750f82 0x17a4473876d0c26)) (q (w 0x269c07b808b0bca 0x235c212800b163a 0x14fc4d389c487f3 0x2a941b7846f07f2) (w 0x350c1ff803700a2 0x12042868bdf155e 0x126c5298b470a56 0x24c2918833106a))) (q (q (w 0xfe600581bd084a 0x1e6c3b686d711d5 0x1ee4507882d14d6 0xfe40cb8369116e) (w 0x20d4240849b14a6 0x6f400588330126 0x1dca0dec523084a 0x2c24b83790d7e)) (q (w 0x364c0de836506c2 0xfe62238c3886cb 0x4d21e0c3c10989 0x6f424b83650a4a) (w 0xd94212873f0016 0x6f61148034826b 0x4d21b2ca6311a1 0x2b0209ac00b0c76)))) (q (q (q (w 0xf0c20343ff8936 0x2c296873e8787 0x125e2848135084a 0x149c29680bb07f5) (w 0x125c09a800b084a 0x2262005c00b0c72 0x4d646488890a32 0x2db21fdcc811131)) (q (w 0x5243c244258016 0x2b943fd449782a6 0x12ca284c7f10fde 0x109a259c00b01e2) (w 0x19a443d442781e2 0x14b60ab88a08a47 0x1fea334c1570fe1 0x5243e9452d8a5a))) (q (q (w 0x53c3d346bf8fe2 0x1db60058ae08e7f 0x1e6e0a283d31c21 0x14ec1f2876f09fd) (w 0x29c47b482d979e 0x324a419c00b1a02 0xd8c27b48358a9a 0x10cc57248e786c2)) (q (w 0x1edc0b1879691d7 0x23ac59847478e8e 0x1a9c11f48f19112 0x222a353c00b034e) (w 0xf9451548f78cd2 0x4d2503cbcf0a76 0x9a43cf4a2b926e 0x1cde50d87368f3f))))) (q (q (q (q (w 0x2afa284c4b30a11 0x2d5251acc4b105a 0x298e0058ba9171e 0xdbc535c5311685) (w 0x2abe05a8c969537 0x180e0cc854d0c05 0x28aa560c00b13c9 0x2c264882d07f6)) (q (w 0x27ec53188c887f7 0x2c45d877915ca 0x1cdc219863b105b 0x13241fd84eb09de) (w 0x2d4a1fdc8991112 0x28ae0058157167a 0x2002531c00b172d 0x23241d58a2b14da))) (q (q (w 0xfec4538a070826 0xfee44c88890992 0x11d2515c937105d 0x10cc1d28b651536) (w 0x3c42598b53026a 0x27ec5518a6d1002 0x132446787791372 0x18ec00588c31132)) (q (w 0x2abc3e14a9b87f6 0x2c26489e502ce 0x2abc59f8800955f 0x229c59884130866) (w 0x22642648a9b11ce 0xfee00583fb1112 0xfea39fc1490e7d 0x13c4b14a9b8a42)))) (q (q (q (w 0x2b0e2098878955f 0x2b264458d570fe5 0x232429e88eb0ecd 0x55c22c88009633) (w 0x120426484a715c2 0x118c47388a709f6 0x2c760058a9b07f6 0x13242508b2d0f85)) (q (w 0xfec4538b1d0902 0x1f721fdc00b1536 0x27ec0058ae5105e 0x37c254dc00b0ef2) (w 0x10cc3fd84790146 0x27ec6738a9b0a32 0x2c3bf86590ef2 0x2c7631c83fa9537))) (q (q (w 0x2c4458c0d15c1 0x64c2a78ac6967b 0x2cb43d94b3f8a9a 0x2d1e70287d4965b) (w 0x1f425b6cbe91115 0x21ec5bcc8791a7e 0x30a45318714971f 0x25d64ba8b3c972f)) (q (w 0x22843ea87070fe5 0x2a6c3bc845b13f6 0x148c2274a9b8016 0x21f4432880b0fa2) (w 0x1fca59ec00b10f6 0x116e22d87d50292 0x21e254dca9b1679 0x132422d8a9b16da)))))) (q (q (q (q (q (w 0x2a6e0058a6d163a 0x228466f8b530fe5 0x1cdc29e893c967b 0x1de44fd85090866) (w 0x13cc27a84c90016 0x13ce54d8a6d07f6 0x21e4445866917d1 0x132458e8a6d09e6)) (q (w 0x24dc59e44f38016 0x25439645098016 0x24de3168bce8cd3 0xd3c14e82dd15ad) (w 0x19d436b820f021a 0x18d43608b37120a 0x1f5407583270ef2 0x132458e889b114a))) (q (q (w 0x12ca086c00b0b96 0x2d844fd80a316f6 0x29b43f980f10ef2 0xfec264810d09e2) (w 0x2d6c27c410d8016 0xa765e7853b07ca 0x43433ac6391115 0xd845a6410d87f6)) (q (w 0x2b5e49b83fa9537 0x1fba213c00b084d 0x27942138b1d8826 0x2c5f544278016) (w 0x2d361728648967b 0x13242138b3d10f1 0x1f52086c10d14da 0x18e4213c00b1456)))) (q (q (q (w 0x28ae2648b310866 0x24dc51586391535 0x24f2515c4f307f6 0x10cc23a836f16a2) (w 0x240453687f30966 0x1dfc4dc870b1546 0x28ac2788ad7113e 0x2c27983fb0992)) (q (w 0x172233ac3fb0cea 0x15d42418b0d0ef6 0x1f6c28284131712 0x2e3c3f087d70f9e) (w 0x1c543a4870b105e 0x2c287893f0efe 0x20be0b087d28ef7 0x117c27c83c70ef6))) (q (q (w 0x24dc54d8b310866 0x13cc086858b0992 0x13ce33a850f07f6 0x1dee5c68a6d1609) (w 0x372249ec25d0699 0x514536897b0f16 0x19d4279877b0a1e 0x2792086c3fb021a)) (q (w 0x432279c00b163a 0x6ea086c3fb0c6e 0x22ba0ddc53b06fa 0x19d643f8a1b11d6) (w 0x27ec4508b4710f5 0x132433a87791052 0x19d61fd810d0016 0x2c5708b891b51))))) (q (q (q (q (w 0x120426486750ef7 0x2c0c3604675821a 0x3ac19384331676 0x22943ea8427113e) (w 0x19d414e877b0016 0xfec29084810992 0x29740004427821a 0xb5416e883d016e)) (q (w 0x1c7c10c86d7069e 0xc9c5c1851b04ba 0x225c44587d302c2 0x148454d84a7084e) (w 0x43423184810992 0x2cac41f44278016 0x179405180bf04e6 0x252421985e91556))) (q (q (w 0x2274264850915ca 0xbac00588a110f6 0x227a284c8a50f6e 0xbac2848c6d1bd6) (w 0x22945c689250f6e 0x13c40868481113a 0x2c1fd842709ea 0x12045c48b2c8a13)) (q (w 0x2e2443f46758016 0x14242408675124a 0x109c27a810d0992 0x24944ba450987f6) (w 0x13d4284888f1116 0xfec264842709e2 0x280410c410d821a 0x14263488352884f)))) (q (q (q (w 0x4361fd86370219 0x1f121fdcced0ef1 0x19d639f87a902b2 0x2c46483fb1001) (w 0x269c26488890fc6 0x13ec292810d10c6 0x1f8c0a488008e7f 0x148451a873e8ef7)) (q (w 0x5243f144fb89f6 0x13ee27d88988e7f 0x1ffc42580e91811 0x23ae00587c10fc2) (w 0x1e32478c8f11191 0x2a5a4bac79d034e 0x12045fd4a1b8906 0x21746fb8ae115ca))) (q (q (w 0x28ae005885510a2 0x297a51ac2930dd1 0xbc1044a5f8866 0x2c0e07e8c0e95af) (w 0x21540ab879b0fd5 0x2cb607c89b48f37 0x13ac2778cbb0e6d 0x132441688888e6f)) (q (w 0x10cc27784eb105b 0x20b239bc54d0e6e 0x1cdc3b3843309de 0x3f438d473789d6) (w 0x13ec39b863c905b 0x2cf64978b968e6f 0x372417b801901c1 0x32f44538b3d12f6))))))) (q (q (q (q (q (q (w 0x20b408d8333022e 0x29b431d84c91822 0x46e43184491112 0x46c30c82930bc9) (w 0x15ba08dc8630892 0x31c40cd42f7836a 0x13dc1b4882d0666 0x218c08d876f0512)) (q (w 0x13ec39b863b021a 0x59c5cd87768237 0x2c43d883b0f66 0x2c20983f486d3) (w 0x1cde12e85128adf 0x28d259ec82d10c5 0x28d64318b3d0226 0x1edc12e80491229))) (q (q (w 0x2c41f894d0fe6 0x24563f987b7029e 0x13ec086811b1469 0x2c64444411b9132) (w 0x46c29e876f0992 0x229a3b7c63b1132 0x239c47884811712 0x132408d876f1112)) (q (w 0x434431411b9132 0x23c6005804c8edf 0x28d642a8e1119c9 0x2c6622f84631661) (w 0x2472598c0f917a5 0x2f4a59ec34f0642 0x81427d882d0226 0xf644f741138236)))) (q (q (q (w 0x44c3b749ef87ca 0x2cfc0dd850a8227 0x12461f41bb8a76 0x142e44387ff19ea) (w 0x34340a9878b0f39 0x2d942988d210ff2 0x46c27d8d9f077e 0x213400589b91546)) (q (w 0x8644cf8cbb09de 0x13ec08d81130376 0x26f410c850b0016 0x46c08981bb0efa) (w 0x32ec2928a6d0016 0xb74522411389f6 0x46c41a81128377 0x2c6a089c4fb09de))) (q (q (w 0x44c14786031976 0x1fe2089c76f09f6 0x18f2285c1a719d6 0x11a468741138226) (w 0x18ec089445f88be 0x50c08b890a88d3 0x8ea07cc0f9027e 0x7a407c803704ba)) (q (w 0x18d44e782191662 0x1244f340f98016 0x9746e484f31852 0x12841b480f9122a) (w 0x8642648abf0902 0x27bc2d1800b03d2 0xf9408984fb0ede 0x281c58c84f707b2))))) (q (q (q (q (w 0x3e623488e70236 0x2c6c31086191a05 0x3e608980f9022f 0x28ac3f541138c72) (w 0x1c2c42a81610e0e 0x2c428885d0efe 0x146c2058a1a8237 0x2e2c3f581570a3a)) (q (w 0x46c3e684f5124a 0x28d421987150a0a 0x13244308ae5127e 0x217442a885710b2) (w 0x172c31b800b10a2 0x434089885301f2 0x121c36b8d808237 0x1c7c13182670906))) (q (q (w 0x15d4614851308ba 0x214440384c9078e 0x584430884f10ae 0xa7442d88550f9a) (w 0x4fe005810d01f2 0xa7409f8b1909f1 0x46c08980f91536 0x434430883705ba)) (q (w 0xda649b80f8827f 0x36fc22ec2a30c01 0x99c36b8913069e 0x144c38f871704c6) (w 0x216c3cd85751852 0x214440384c906d2 0x44c42a811b10ae 0x434430883705ba)))) (q (q (q (w 0x3e431b813f0216 0x120c4fd8d388237 0x2b843bc8d910716 0x259a09fc00b13ca) (w 0x30ea234c0f90c5e 0x11a408d44f3816a 0x1fbc074813e88d3 0x21f443c88870fa2)) (q (w 0xfec3f9413f90f6 0x13d600587d51142 0x13d427bc00b17d1 0x191c09744f588b6) (w 0x1c6c14080e31312 0xc8419486490d5a 0xd4c1a7826304ce 0x1c7c36b86850d7a))) (q (q (w 0x1fc444582dd1852 0x223440687d3112e 0x13d4005845b0b96 0x1324234845b027e) (w 0x44c08d810d0b96 0x1c143838b12827f 0x211c0b08c290e2a 0x20f441d87cb107e)) (q (w 0x4fe08984c9027e 0x129a140c1610fb9 0x298c61284b109e6 0x30a438a89f70e0a) (w 0x11a600583ab0826 0x129e07c86390539 0x335c4b081bb0da1 0x13ce44085751076)))))) (q (q (q (q (q (w 0x13d63e2815d0f0d 0x13ce4438da509e5 0x240436881a70375 0xb746bc8961113e) (w 0x141605a8afe89f7 0x37ec2828dc50ffd 0x1c7c4e7823d006e 0x33d46bc8c2914a6)) (q (w 0x132412e84fb114a 0x1cda27dc00b09e6 0x212c41f88450aea 0x21ea279c4f309f6) (w 0x132427944fb9b52 0x5144d3845a89e7 0x13e44f7821909e6 0x129c0898a9b1632))) (q (q (w 0x4fe005811b027e 0x129e0058d9f1149 0x13ce45281570ffd 0x141641f81570fd1) (w 0x3e4289c3371059 0x1da208dc13f0236 0x31943fd413f8016 0x4f471081428a4b)) (q (w 0x3e431b811a8c07 0x21741fd87ea8237 0xfee00587cd10a2 0x11a438a846314c5) (w 0x2a6c0b083fb1852 0x13243e6863910aa 0x214c42883ab01f2 0x38421fdc10d10ba)))) (q (q (q (w 0x13428e837d175e 0x2c2098a630e2a 0x35e4213885a88c7 0xe543d782eb1252) (w 0x104c231849f0742 0x13c45c688550f36 0x218442e83ab07f6 0x132442c885310a2)) (q (w 0x2c08d80f9021a 0x18a42248d0e8743 0xe8608d80f90742 0x18e442a829d0099) (w 0x4341d0811b01f2 0xda402643fb8016 0x3e41fd84f110aa 0x2c08683a10236))) (q (q (w 0x37a405b8652809b 0x44c14e84f913de 0x1341d080f908be 0xcdc581410d8236) (w 0x3e408d804d021a 0x13d2026c0f90c6e 0x2c09640f9892e 0x44e0058130821b)) (q (w 0x146a08dc00b0a3d 0x2c097412d8016 0x4c60058132825f 0x12c2099c00b0969) (w 0x2c28e429d8016 0xe8600584b686d3 0xfca1fdc00b12fd 0x2c1fa43f38016))))) (q (q (q (q (w 0xfc600583f087eb 0x26721fbc00b07ed 0x2c49d44278016 0x118e005899488bf) (w 0x27a2234c00b1419 0x2c27e44978016 0x12d60058aee8963 0x24fa25bc00b1655)) (q (w 0x2c4a444f18016 0x13e6005863489eb 0x1de227ec00b1371 0x2c3bf451b8016) (w 0x147e005877c8a3b 0x2c9a310c00b1709 0x2c5b046298016 0x1ab60058bb68c6b))) (q (q (w 0x246a10cc00b0431 0x2c2fc47078016 0x1c5e0058bf68bf3 0x5922e8c00b0ba1) (w 0x2c1a041658016 0x1cde0058c568683 0x33ca3b4c00b1675 0x2c66d476f8016)) (q (w 0x1b0600586c08ef3 0x270a3bec00b15a1 0x2c482477f8016 0x1e6e0058a848f17) (w 0x191a3eec00b1399 0x2c6c846478016 0x239e0058b36906b 0x3752482c00b1a11)))) (q (q (q (w 0x2c6d549158016 0x24a60058d9e9237 0x368249bc00b1add 0x2c14f493b8016) (w 0x24fe0058cd2853f 0x1dd24a4c00b1bd5 0x2c6eb47758016 0x10e6005843892ff)) (q (w 0x2c42000c00b0001 0x2c2ef49958016 0x254e00589528bbf 0x35aa4cec00b1629) (w 0x2c70349b98016 0x113e005844e9387 0xe82005c00b1681 0x363c28e49cd81c6))) (q (q (w 0x279e385851c93cb 0xfc4f4c24d0431 0x93c10c49ef806e 0x28361db8666940f) (w 0x108c50dcbed183d 0x9a42134a2b8cce 0x18ec451403d807a 0x28d631b88cc884f)) (q (w 0x291624284890dc5 0x8624d6c9ad0235 0x2a1616a8a63826e 0x2cd254dccff069e) (w 0x2f450e4285850a 0xda41ea85c6943b 0x2afe20c87150e92 0xda2568cb0b19fd))))))))) (q (q (q (q (q (q (q (q (w 0x192570c40b099a 0xaa42304065883a 0x189431b82cd08f2 0x11865c085868553) (w 0x46a2c3c0e7025d 0x8e2572c8f30e2a 0x71c5374aef838e 0x8f411d80290026)) (q (w 0x1a144e78113025e 0x111c57b4a6f8536 0x2c2e31b88ca95ff 0x27d2588c9f906d1) (w 0x7cc46a4b158dca 0x1c9e0e787269633 0xd42577caef0361 0x29be36b835314de))) (q (q (w 0x2c9e36b89cf1b15 0x63416b83230699 0x6940f581f10c9a 0x273c11e823b033e) (w 0x28f43ef4b2b8dae 0x5140ab87fd02c2 0x59c3fe87bf016a 0x237c03d4a3d82ae)) (q (w 0x1a1427c4b3181b2 0x362098c131166f 0x18e4451439f873e 0x28f64668a3d1677) (w 0x14ba59fc2dd1091 0x34403d4b418936 0x13c46a44b47823e 0x2d8636b84f896a3)))) (q (q (q (w 0x228c5b2c6391199 0x18cc31b857e96db 0x2dee1028a888aff 0x18a24d6c4131359) (w 0x27e41fa4b8383e6 0x2b624fcc4130236 0x23b21cdc39b072a 0x21418f48ed84be)) (q (w 0x29cc2034ad9851a 0x2e1629988c694e7 0x4ba33ec67d0741 0x11e25c4c6f70d0a) (w 0x38c4eb4b8f8106 0x86c109830c972f 0x1dbe01f876e9737 0x17525c4cb8907e5))) (q (q (w 0x19f44b74bb797c2 0x22c0a14bc781e2 0x16e05c805b1392 0x1f525e7c4f117b1) (w 0x20ca5ecc8550d9a 0x20ce41f87b71432 0x28662cf83d716c5 0xda25efc75909f9)) (q (w 0x81459e4be98992 0x2fde134835097d7 0x171a5fdca250a3d 0x28944be4c0984d2) (w 0x359a4bec51f179e 0x2a0428d4c118402 0x2da65b484f89503 0x147a61dc3bd098d))))) (q (q (q (q (w 0x23d40864ac5958a 0x243e487812e91eb 0x147a620c095023d 0x6fc1244c578e7a) (w 0xe4422a821c98cb 0x171c1b4806303a2 0x2afc03284b10982 0x1aa44d58663083a)) (q (w 0x97c11e89230e92 0x19620e836880c7 0xafc0e8c2970c95 0x98c36b86bd069e) (w 0x8765e784f904ce 0x147208dc4130235 0xeac562425f8dea 0x44c05480e48723))) (q (q (w 0xcbc0cd40e5825e 0xeac1d044c18666 0x104420686e28c97 0x2b1604389828cc7) (w 0x291a640c15d0e6d 0x72c00482150542 0x44c06583530192 0x9841328b4c8013)) (q (w 0x3112064c351069e 0x32e2018405072a 0xd3a0e5c1490d99 0x23d41a740098012) (w 0x22429e8ada84c3 0x9961028be30372 0x1ca150c379133d 0xd61ec801b006a)))) (q (q (q (w 0x218247acc570b2d 0x287c27f4adb85ba 0x126c29782a107b2 0x14c20285b10c72) (w 0xd455442a18852 0xedc252852f09ba 0x14c13582a10852 0x1afc4b240358b62)) (q (w 0xf6460e42a190a6 0x8a468549658a5e 0x6c04a807301c2 0xd41fe89651896) (w 0x18e4214849b0a5e 0x342c0578a308453 0x13fa4b2c0e101b2 0x1ac4b2846b012a))) (q (q (w 0x18ec1ec8229080a 0x18e4214849b0a5e 0xff423a4229806a 0x2aa40de801b00e6) (w 0x129429784dd0972 0x6f62148229076e 0x14844b2807d171d 0x100c0358b410c76)) (q (w 0xd60de80350852 0x29520dec1490fc1 0x18a2114cbd9064e 0x1644438446b84f6) (w 0x1e6a27fc35706b6 0x148642f88c503e6 0x4ba4b2c3230319 0xb5c16c83251a8e)))))) (q (q (q (q (q (w 0x2f3c3c586850152 0x192252ac4f908be 0x4ac69a830b0646 0x12dc6968d62969b) (w 0x196c13a8b4d0c6a 0x10c023827589f2 0xd4c52a832505b2 0x295627886cf06a2)) (q (w 0x72415f82ff069d 0xf5c5e14b4d838a 0x2f0e053899c971f 0x317a622c4e71981) (w 0x10ec2364c5782ee 0x317e1de88e288db 0x321616d80a708d1 0x14c5ae853f1695))) (q (q (w 0x32365bd820504da 0x502649c0fd0239 0x242c0a14c97828a 0x32ee02483f6994b) (w 0xa0a660c03b08c5 0x974503428385da 0x15443194cd384a6 0x26344444cd58aa6)) (q (w 0x2e6427e4cdb914e 0xf60a9803c9733 0x1fca672c3210f15 0x33b66e487b7029e) (w 0x31ea50aca15113d 0x16ac5fa4c7b87ae 0x33ce2678ac097eb 0x32aa582cb051139)))) (q (q (q (w 0x8142d046418c82 0x33e659b896e9957 0x66a684c38d0e4d 0x18d2685c1d51482) (w 0x502686c45f1a6e 0x268e02a89a3010a 0xf5e20383d70809 0x2dd631a8b750d81)) (q (w 0xb4a490c37f1241 0xa3c0e08d031a16 0x2346078acd0442 0x19ec28f4d039a1e) (w 0x29442988b989a43 0x221c43d85750c72 0x340a69bc88111e2 0x67443f8d370c36))) (q (q (w 0x343c29d87009a6f 0xb1c14789d10ea2 0x25564aa847e8ea3 0x1c0614789d10e02) (w 0x80c602822f13e5 0x1d44156819b0e02 0x21fc16381d51a6e 0x24d467487ee8e03)) (q (w 0x86412e86170172 0xc8456c81e904ca 0xa3c38082cd033a 0xa3c38082cd1216) (w 0x32f44f042659596 0xa3c56682211a16 0x2942110c2ab03aa 0x185e14785e30c56))))) (q (q (q (q (w 0x194c4fe85690785 0xab465e85d9150e 0xb4c110810903aa 0x186c315898b06ce) (w 0xa3c166854d1a06 0x15c21487728787 0x2002380c9d113fa 0xd3c36788f3025e)) (q (w 0x5141cf852e8ea3 0x11941e180370ea2 0x40c03f863d1316 0x884315863101c6) (w 0x186c17d82d50642 0x7542a68d03055a 0x1fe14782d3059a 0x18f44c583670e01))) (q (q (w 0x116c4c942fb8c36 0xb5401b82fb0c72 0x864329856914e6 0x27744b38c050212) (w 0x32f403f8c0f1606 0x153468182ad0bb2 0xb4c16681d5033a 0x255c607407f851e)) (q (w 0xa3c166807f0c2e 0x303a03fc265017a 0xa3c16682d30442 0x89455885b68443) (w 0x34e08480d2844b 0x2992132c28d0595 0x14f2147c3630876 0xab660384451bb2)))) (q (q (q (w 0x2f2a165c8db08b5 0xbb456f42fb866e 0xf0e07b8e12873f 0x321201ac17d0069) (w 0xdac14745b7829e 0xdae094897e851f 0x16d22ecc1830d39 0x84c58c4225844a)) (q (w 0x113e0b0844e8b6b 0x2c5230bc60511e1 0x1814000461b817a 0x18c610289c08003) (w 0x32f2329c605127d 0x1fa234ec3350662 0x18bc18d470185ba 0x1d461298d328c5f))) (q (q (w 0x100a3b9c1050d55 0x1f52471c8e31272 0x28545cc493581d6 0x1eda49cc89f1146) (w 0x2d8a0a3c15b028e 0x29c41e415b8b72 0x8b409047b58f6a 0x1ebc1758860845b)) (q (w 0x2c240ef8b5c927f 0x21e4078885092cf 0x3c4325497f8fde 0x1de453b812e9327) (w 0x112414985e68ef3 0x336c49788989383 0x9a44be492f9112 0x2294480894093c3))))))) (q (q (q (q (q (q (w 0x29de38087fe9283 0x592565cadb106d 0x1ffc3d4878705c2 0x5963f987f90fd2) (w 0x245648a89ab0a39 0x4ba566c2690f0d 0x2c47174ad995ca 0x2b7e492866895b7)) (q (w 0x6cc4f681db17c5 0x2b9668287f293db 0x218a581c037131d 0x2a8c2b04b15940a) (w 0x9ec4664b1989fa 0x5743cb4b99861e 0x17620aecda30faa 0xc2c1848029041e))) (q (q (w 0x1ea417587fe9797 0xb541668969017e 0x43e1c5810e97c7 0x33b2602c63908b5) (w 0x2a6406b4c0f8c72 0x321604380810622 0x12da649c0951925 0x14f42f34cbd8146)) (q (w 0x336e14884491242 0x13a63fb84e91001 0x159e05b82f50acd 0x29a64238a69118d) (w 0x206443a8c91118d 0x151c2ba85790aee 0x1462648c5c90b8e 0xeac1f94ce993ce)))) (q (q (q (w 0x3a467387cc9a07 0x336666c885319cf 0x220a682c3270fa1 0x7cc4734d0f83e6) (w 0x34de0a9878c9a67 0x34e60458081023d 0x302269fcd951079 0x9742e34d43882e)) (q (w 0x35266a8855a9a8f 0x354644389951149 0x5846b1c6391149 0x2a86550804c9acf) (w 0x35ae075832711cd 0x35be3f0816d0f45 0x1b8a6c0c2eb0f4d 0x353c3244d8b870e))) (q (q (w 0x353e16b82d90cca 0xf261e483d10b21 0x363e0e781c70ab9 0x1f3c3eb87c700c5) (w 0x331e1488cc680c7 0x11e26c8c53b12ad 0x2ca26c9c43d092a 0x294c5c94b29887a)) (q (w 0x5843db4b938f82 0x5643ea47a78f4e 0x2174299885a9b2b 0x312662488469b3f) (w 0x25726d0c05515d1 0xe6c1b64da383e6 0x80c6854da9982e 0x1a7c0fe4dab863e))))) (q (q (q (q (w 0x375614989829b8b 0x166269bcd370fd1 0xdb26ebc56b0c3a 0x2efa53dca7b18da) (w 0xe82221c44317ca 0x2fec2e44c6d81e2 0x86c37583b29bcb 0x29ba1d9c549079a)) (q (w 0x2f3a1e6c25b0076 0xbac2ef46eb91ae 0xf361e684f891af 0x30ea640c2691901) (w 0x1f626f4c089010a 0x30723fbc7f70292 0x116c07c842d0856 0x4fa216c7f70cea))) (q (q (w 0x2340478d5d19b2 0x30dc17684330992 0x2dc55486bf08f2 0x10b431c87f70a5e) (w 0x116c0a286750936 0x312c1be8a1285db 0x14bc31c82ed06f2 0x10b405b86730936)) (q (w 0xbb633a845b028a 0x1f8a35fc9dd0431 0x277c3d347f78c6e 0x27a24eec14502ce) (w 0x2f3a60ec25304ba 0x6441384c3784ba 0x9744be870684e3 0xb543898d5a9bd7)))) (q (q (q (w 0x51409e845a9be3 0x37c63fb8df09bef 0x37e62b681e316b1 0xe8e1d181e50b11) (w 0x1fdc16a82d11ab5 0x37d44f085de8b13 0x1fdc3f0878502ba 0x258c22d4dfb8faa)) (q (w 0x25524b1c639028a 0x2c545b449558892 0x292e5b48a4b1c07 0x3816190831b1629) (w 0x330a6fdc7e71bf5 0x1f346738323106a 0x2da45e783210636 0x30dc3e48dfb0f8a))) (q (q (w 0x1f3c3e387d71be2 0x2c7c22387d3011a 0x121c0588b390a1e 0x1fdc3f08bf30906) (w 0x2345254bf38902 0x2cd405e82d508f2 0x242c3614a4b963e 0x380c5b483211c0a)) (q (w 0x1fdc58f8a4b1ab6 0x12045f987d50c72 0x2fce0468df69497 0x2fcc661c6390fc5) (w 0x292c24080b108f2 0x292c6618dfc9497 0x290406d4a4b8fee 0x2fce04680831aba)))))) (q (q (q (q (q (w 0x2fcc04880971ab9 0x40c6858bfc812f 0xc7a0caca21032a 0x40c6f9828d03fe) (w 0x2e41418a2105e2 0x2ff46d586e88507 0xa0c081828d1446 0x2582141c0b90fb2)) (q (w 0xa0c0ca42f1935a 0x65605c87f70fb2 0x4f431c81451c05 0x36040ca80b90c06) (w 0x1f6a0cac7f70fc2 0x22c4e882839292 0x1fdc3f08d81032a 0xa0a0cac0b91496))) (q (q (w 0x22c5ed89d105aa 0x2e452587f70fc2 0x5cc4ca87d48507 0x275c09e87d1028a) (w 0x2e452581950506 0x1e1403187d4832b 0x16240b88173033a 0x51461b8d8105ca)) (q (w 0x1f840a1813d006e 0x2f6a031c0b90fee 0x6543e4806305aa 0x13e44e78c3e80c7) (w 0xdc48f819d0507 0x18c61b81450282 0x18e05c81950f92 0x27743e68b2b09f1)))) (q (q (q (w 0x97461b8963006e 0x1f5c66187d50fc6 0x356c3e587cf0f8e 0x5720cac7f700c6) (w 0x6543e48145155e 0x292c3f087d50bbe 0x330c3fb80631ab6 0x65666187d480c7)) (q (w 0x292c3fb87e10bbe 0x297430b81948b13 0xb546c08d5b015e 0x6563fb87e10b12) (w 0x9742c4cb2709f1 0x37cc106818d1a9a 0xe7c05786171b0e 0x1f143e787c70fae))) (q (q (w 0xb946c082d500c6 0x1fdc6ad87e105d2 0x6543e48cc30faa 0x6560ca87c9186e) (w 0x116a1cec0530739 0x18e03181951986 0x17820caccad0b41 0xf5c1b646038c32)) (q (w 0x1f262508b8a8f8f 0x1e923fbc0a7120d 0x1546f6496384d2 0x283c3e349ad941e) (w 0x5bc64c47c786fe 0x28860ba8d2693bb 0x2052511c61710c1 0x292e0c181871972))))) (q (q (q (q (w 0x2abe4508ce910f5 0x2fba595c04f0499 0x2e45b48be3011e 0xc0c5958249049a) (w 0x7a412989d910c2 0x22925f9cd9b0ffe 0x541fa8415165e 0x1a4416b818d0c9a)) (q (w 0x212c45a88751032 0xafc16281c90146 0x38c12489ef033a 0x212c12989d9110e) (w 0x147c37984f90d7a 0x1ffc0f48b2a802b 0x349c0a2878a93df 0x38c3d189ef04a6))) (q (q (w 0x366c3ff88610606 0x58c05687c093df 0x2fca595c78b164a 0x27bc59580151206) (w 0x366c0fb81e90ffe 0xc1407188c703de 0x164a00ac8610606 0x32fa0c3c183030e)) (q (w 0x20c20cac205032a 0xbac0b38903986e 0x28d446549ef8f7e 0x103c37149ef93de) (w 0x29143b687070996 0x2cbe28e89ab15c2 0x95e12b82e7179d 0x109a173ca3d1205)))) (q (q (q (w 0xb9c17588cb13de 0x2b5c18e42e78f7e 0x109e0bb81010246 0x1204039811901c1) (w 0x2f943b688fb0036 0x285c21384c909c2 0x291a213c10102ee 0x160c06944e185b2)) (q (w 0x10246f58b0a81a7 0x138442480d31207 0x109c3ef832b119a 0xb5445182e71166) (w 0x30dc49b829b0642 0x22140228041006e 0x21cc27c8a6f0092 0x205c5b28a3d04ba))) (q (q (w 0x228a069c8311162 0x20c45b28a3d1206 0x14840e38a46884f 0xc9446684270b06) (w 0x24dc14d80d310be 0x1140208037186e 0x13e45378049110a 0x205c51e825d10e6)) (q (w 0x9fa069c8311162 0x14845a781c70576 0x267441888b1118a 0x351a213ca3d10be) (w 0x1d0c35788d50836 0x2d4c2658d4d0c7e 0x109c2c58403074a 0x1474385885f064a)))))))) (q (q (q (q (q (q (q (w 0x146c4d8851f144a 0xa6c45184f1157e 0x10401b8c37126e 0x29bc0248885008a) (w 0x28f412e887309f2 0x20c4458881716ca 0x6340e38d14884f 0x26f42c5864d0d3e)) (q (w 0x163c09944e18a3e 0x133c07482390b8a 0x63419681c7039e 0x1c2c45184e1118a) (w 0x147c4de8a250a3a 0x10461b89370536 0x21cc27c8a6f008a 0x205c5b28a3d04ba))) (q (q (w 0xbf436488311162 0x2540704427884e 0xdb43b6801b0902 0x1b8c018844d0996) (w 0x351c0bb841b03ba 0x834195821b0fbe 0xb9c45988b110e6 0x2afc28f8a25126e)) (q (w 0xb54451825d09e2 0x2d9451e8831186e 0x1043278895084e 0xdc0698d4d008a) (w 0x97443984f914de 0x205c41888b1147a 0x11341c786ae81a7 0x102447d8de50e0e)))) (q (q (q (w 0x114442863f01a6 0x2afc53780490082 0x205c12e84f109f2 0x20c445988b110e6) (w 0x34e5b28a3d1146 0x2d1a070c32116d1 0xb54070442782ee 0xfca070c0db0242)) (q (w 0x130c1d284c91622 0x2fa425f44e1898e 0x2e2447983a50e2a 0x138627080e3025e) (w 0x22c443988170799 0x34c3d08a3d1062 0xe3c0e7852881a7 0x147c5128de51a8e))) (q (q (w 0xb9c0b883d28a43 0x24da1e9c0d30ffa 0x232a294c831147a 0x16b4364c637090e) (w 0x2d9445188730436 0x240e22a8529119a 0x19425884550a41 0x10e412d841d157e)) (q (w 0x2822290c4f10e2a 0xb9c0b883d313be 0x34e29480d30ffa 0x231421c829b0a41) (w 0x20c44588873102e 0x14a45b28a3d1146 0x351a173c0d30f42 0x2b0438387491206))))) (q (q (q (q (w 0xb9c2c5841d09e2 0x228c51e80d30f42 0x2c2a069c83116ca 0xb9e20e870713c2) (w 0x1e821e9c48b11ad 0x307c49289cb05ce 0x18e44518a3d1166 0x1b0c070443981a6)) (q (w 0x28240bb80950162 0x1e8424084c9197e 0x104c17389951582 0x18e44518439110a) (w 0x3860698a3d0642 0x1efc51e83d31675 0x38631b88cb01c2 0x15d416e8d130ef9))) (q (q (w 0x13c43b188b1102e 0x205c1a28d1287a7 0xf444ad44399162 0x17142e482e90a43) (w 0xc94191843906a6 0x217a294c8b1102e 0x34c2ba8529197e 0x1d8c58583210b16)) (q (w 0x28f427886cf0e92 0xb02294c0e1117e 0x1af405386350602 0x5b4615483189f2) (w 0x21c62d83169167 0x38c01b824d04a6 0x13c431a845f0d9e 0x165218bc0a301a6)))) (q (q (q (w 0x13241d28ac10b7e 0x3a444a8a83098e 0xc8419b878b0fbe 0x18d439e88cd1846) (w 0x28c04280890a3e 0x1ff418b81e9118a 0x260a18bca3d0176 0x34c18b8087010a)) (q (w 0x235e16d8b68862f 0x2b405c87bf1092 0x1f7c19b88cc9207 0x136c466495b81d2) (w 0x4344ad88950986 0x147432c89030ffa 0xc8404480a3147a 0xc5c45180851846))) (q (q (w 0x2b408987fc862f 0x7342f748a38146 0x244c10a83230c92 0x205c27e877d16d2) (w 0x1722481c75b1162 0xba45e7495b995e 0x32bc1e9843904fe 0xc8c48986371196)) (q (w 0x239c27e8629064a 0x9fe45f88cd1162 0x33ca152c2a513a1 0x122c58543d382c2) (w 0x26c651e88cd0e0e 0x1bcc68180431741 0x1bcc6128d8b0a3e 0xe3c24749df8a3e)))))) (q (q (q (q (q (w 0xdfc45f855f1416 0x221427e8aa31362 0x2b0422a84cd13be 0x21cc4588a3d0e0e) (w 0x674539836f102e 0x277c44284a9049e 0x1f7c45987fd118a 0x2b0422a84cd099e)) (q (w 0x21cc4588a3d0e0e 0x221402980d3102e 0x21cc40b88c513be 0x133422a80d31162) (w 0x133c3ef88b30ffa 0x26c651e87071582 0x3c447380e104fd 0x93453881e910be))) (q (q (w 0x9fe0698a3d00a6 0x217c078852911cd 0x14a606981e9040a 0xdc09784ad1319) (w 0x9fc4428529049a 0x34c45987fd1362 0x147432c851f0de6 0x2b0426787df119a)) (q (w 0xb9c466427f947a 0x9fe13f87a1147a 0x2c32173c64f1489 0x16a43568bbb0aae) (w 0xfbc451847c8a53 0x28f42c6855b06de 0x217c68687fc8aaf 0x11f40518317016a)))) (q (q (q (w 0x1abc2ab88d906de 0x22fc6578529161a 0x2a8c4588873102e 0x1bcc278874909fa) (w 0x147432c851f0e7a 0x121c56084550902 0x1c1c465848b0f7e 0x240c10e4317947a)) (q (w 0x18844c6868f0c8e 0x147c37988b1102e 0x28f41fd8707090e 0x21245e282dd09e2) (w 0x34c18b85551a3e 0x23142a08ac10992 0x18dc465827f112a 0xb946bf4317947a))) (q (q (w 0x16a437086d9031a 0x32bc2e1826304ce 0xc5c4428ad512b6 0x205c31b88cb090e) (w 0x1d2436788b110e6 0x1c1c560845509e2 0x23142a0827f147a 0x2a6c59f427f919a)) (q (w 0x1a6c45f80e116d2 0x22c443986371196 0x13c43a486cf147a 0x9fc46686c90b16) (w 0x28f43838ac108aa 0x9fe09b861681c3 0x185a18bc2dd16d1 0xb54294c0b714ba))))) (q (q (q (q (w 0x34c3be8bcf1092 0x122c3df80e104a6 0x28d44658a3d0e0e 0x212429487be81c3) (w 0x28d4465877d05d6 0x28f45e782d501a6 0x28f405b8ce28a53 0x155e07085110a1e)) (q (w 0x6e470e8b390bbd 0x155c2ef458d8c2e 0x155e51e80d30b1a 0x34c2ab82d504fd) (w 0x170421c40d39196 0xb741a785c10dde 0x244c51e80d31092 0x38427886cf09fa))) (q (q (w 0x233431b88cb0a52 0x3862108ba681a7 0x922069c0d316d9 0x9fe0ca820515ba) (w 0x12da210c2271525 0x10e631a8b690602 0xc62294c60916d1 0x6e41248ccd0842)) (q (w 0x155e12e89788843 0x10cc26283a515cd 0x1e6a2c6c8db09ce 0x147c33d8c8f0b7a) (w 0x1bbe12482188d93 0x30da3d0c25f1849 0xb5409b47bf85aa 0x1ff658d80d28fbf)))) (q (q (q (w 0x4ca40bca8f01a5 0x1aba28ac3f10a2a 0x2baa424c4cb099a 0x108e21183d70062) (w 0x1edc6e48c2b0f4d 0x301c06947a7828a 0x11ac5838a8090bf 0x337c3b7487384f6)) (q (w 0x22843cb887b11a6 0x22923b7c2190c82 0x5563ff87a302aa 0x22162588c670259) (w 0x130a44ac0a71335 0x179c06948a389b6 0x22c6118874e8bcf 0x34a45fc7591a95))) (q (q (w 0x2345bf48c58bc6 0x232e10288c70bf2 0x3f416a82ed179d 0x93412987ff1992) (w 0x34c5ff819d1196 0x230408183eb00fe 0x133c3b648cb8eaa 0x126c48688a502aa)) (q (w 0x22dc23c8481124a 0x196447a88eb074a 0x2704069851d0a66 0x7a410288c70a7a) (w 0x21404681031182 0x42444b80fd0fc2 0x2cdc09741558eaa 0xdc4658ae8919b))))))) (q (q (q (q (q (q (w 0x38c28e8659025e 0x155408187ff010a 0x3f408187ff037a 0x232c3aa88c09197) (w 0x15408987fe9197 0x339448e48d3806e 0x1ffc124815304a6 0x2a2402987a300aa)) (q (w 0x233c19b87e091d7 0x2494559889713ca 0x1f0464280dd028a 0x20404788b7014e) (w 0x53406b87c081bb 0x1aec32c88d3028a 0x21c04080dd058a 0x2a6448e831f04e6))) (q (q (w 0x1e8c02a87ff006e 0x232c0eb819d00a6 0x23ac0d9884b1512 0x89c57b8c6481bb) (w 0xa34043808f1966 0x232c48e831f13e2 0x11945e640dd81ba 0x318c44b414d8c56)) (q (w 0x3744fa46bb918e 0x232e18f808f010e 0x27c418e83351965 0x2dec5998cb291a7) (w 0x233a475c20513e2 0x1e2a469c20511a6 0xc7c02c8087164a 0x94c475831d0642)))) (q (q (q (w 0x234c4658b5d04da 0x4ba469c20501ba 0x3f428e8659037a 0x40c3ff80e3006e) (w 0x105c35d41bd91a6 0x221c18d808f1872 0xc841348b2a91d7 0x154081803711d6)) (q (w 0x23ae02787a3037a 0x240e0de810907f1 0x233a4adcbd301a5 0x104c45289b18c72) (w 0x240c44380370d76 0x30c406946bb837a 0x17940a6890a9207 0xa4c224847508fe))) (q (q (w 0x1c6c3158bcc829b 0xa4c4ab85e30ee2 0xdfc29e89c08bc7 0x5360a686bb037a) (w 0xc6c190815317ed 0x2ffc0aa80530f46 0x23ac3ff84f10d9e 0x242e35d80dd048a)) (q (w 0x225c2578153025d 0x9cc04785d7098e 0x1d6432c83a51216 0x14cc27e851d11ea) (w 0x2ffc0aa8a3f1182 0x23ac3ff88c7006e 0x1e8c06e824503d2 0x150406986bb00a6))))) (q (q (q (q (w 0x4b20a6c1bd029a 0x2b345e741559672 0x277e0a480629217 0x1dee22d86390ef5) (w 0x1e0a4f7c0491199 0x1ea23c3c787029e 0x58e3c3816302a6 0x2f2a3c3cb4310b5)) (q (w 0x28260e4827b05ae 0x1ffa4f9c9f301a5 0x111406947618ec2 0xa2e14580d2888b) (w 0x34a2fac5f501a5 0x179406945fb8bf6 0x14ee29d80d28bcb 0x1502149c29301a5))) (q (q (w 0x10f406945418b96 0x110622080d2887b 0x34a224c44901a5 0xa4406945f38be6) (w 0x14fe2e5853e8523 0x34a3b3c76701a5 0x2ea406945db8bb6 0x28f65ad80d2946b)) (q (w 0x34a523cb8701a5 0x1dc40694a7195c6 0x2a3e5d680d28ee3 0x34a468c8d101a5) (w 0x200c0694a93982a 0x2a665e080d29007 0x34a566cb5501a5 0x172c15842898512)))) (q (q (q (w 0x1c6e38d80d28563 0x34a54aca9501a5 0x2b4c069495f92be 0x1aae35580d295a7) (w 0x34a56bcbd701a5 0x7040694a5194a2 0x57e0af80d28383 0x34a56ecc7701a5)) (q (w 0x172c2ff444b8896 0x17862f080d28bff 0x34a530ca6101a5 0x382c06945f78bee) (w 0x255e4ab80d295c7 0x34a026c04d01a5 0x1b6c069482d905a 0x250e4a180d28db7))) (q (q (w 0x34a1b2c36501a5 0x29b406941bb8376 0xaa62e582a894db 0x15fa573ccfb01a5) (w 0x172c646457f8b96 0x27f64fe80d295d7 0x34a548ca9101a5 0x884069407f80fe)) (q (w 0x24e62e589388443 0x34a156c2ad01a5 0x248406949e393c6 0x144e28980d29243) (w 0x34a36ec6dd01a5 0x172c5cc4aa19542 0x2c2e66d80d2960f 0x34a4e0c9c101a5)))))) (q (q (w 0x1dcc06949ed93da 0x2c6e6c880d28ee7 0x34a4aac95501a5 0x2c8c0694a7b94f6) (w 0x2c966ea80d29647 0x34a594cb2901a5 0x331c0694b2b9b26 0x45e08b80d29677)) (q (w 0x34a301c60301a5 0x172c13f4b3f9936 0x34e2f180d284ff 0x6342c0821312b9) (w 0xf541c786e10e6a 0x28944de8d470b92 0x97445a88751032 0xb97)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1035928527730122784),(3,1805979736741068806),(4,29233222134314316329596796922178171858345584148490),(5,29319845736440270149992480),(10,74962034730069009176444955),(15,1139531115805270173),(16,15100985398),(22,16711598134),(26,8412728721339046895761),(30,355817357991657489),(38,121510666289266),(45,8486430116046624252048),(49,1277980),(50,1585320401322639377),(63,102816619053134),(73,12215115830),(75,5111702066741042059649330885894294),(76,64382089098023535004270728),(85,56825306493165181198278796),(99,123615100291544634567647238),(100,960738189015586722443776229393),(101,8412710712440176369806),(105,136354609979506),(110,9150517408498885935224),(112,1058469621383405766),(114,8296213649545309759541139105619982),(121,1058448729051619482),(122,1825612478804273427332050008104975),(124,86871888756769),(134,1288047087694594070),(135,25942769225122153660669548427196984680334556897306),(137,1288047087694561294),(139,16711606386),(141,1585320401054588960),(150,1585320401323098144),(151,1288047087694594062),(152,17044175241230),(153,1558296054712582170),(154,104581381609640746623402010),(155,127005942538415),(156,12349530278),(157,8486511180284925698087),(159,50583642456090),(163,8264852999535111446559),(166,1116995523670302840),(170,12987453666283154538528),(173,76170997623369657875005612),(174,123155772473377),(175,1058472919582457970),(177,86871620321313),(178,614087780985137544553192095774),(195,199018853261347),(197,13578425000093626638381),(198,14905419600110310195234),(202,1135036313881764015),(212,255045873673483133110347685898),(214,10846928735012546469894),(215,10847144907794660253702),(216,411078048925814595148352666896638757109794),(221,127243907139973097386860582),(222,9150643509288452087928),(224,16375799922),(229,1441184320109928477),(232,282280554353321082217820389410),(236,128104850071694),(238,62870562861605474578579596),(250,264949393987766175309473579014),(252,19949416053143706691256326),(253,10994736874783114616842),(254,10994736881380184383498),(267,100062068129825),(268,1425454),(270,282280554242631612774928891936),(271,1026919682966642856),(272,842273745968218226),(274,130307833036987),(276,37222156796430232305682874114060296218),(277,1135036313881682090),(278,623988277582909994478114914452),(288,1441184319573041169),(291,792729752825061391),(293,792729752825872427),(299,25841274978329),(300,1657391190573965353),(303,335),(304,2213861508018545573910),(306,102816686727334),(312,12148154512),(314,1115127104275570395223909618900013957127421958),(318,1378133375638200343),(319,76170997501755423492268147),(320,1053928081825996833),(321,3154427918),(322,12349530293),(324,1121520564580032626),(325,12148170866),(327,139102919499930),(328,12282388594),(329,12550824050),(332,112443752355270242096283730),(334,1558296054712647754),(335,299615947693400735936191938592),(336,96722109187342873920225336),(338,8523229028602338467990),(339,1135011021960126620),(340,75264192533139554221342835),(342,8634062612682207576178),(344,1135041810500395123),(357,76472823218374094898806817),(369,1441184319908610073),(371,2028481147634192094949027329687558),(374,824245603696648223),(376,3579064710501329395744),(379,1121523314097250473),(381,1139531114798792861),(395,66524480462880),(415,138551150198940),(416,53330005327897),(431,14499591248083033849922),(434,69823878784449526273507442),(436,1585320401323032608),(437,708163969013839053447290413078),(442,1468216364308684806),(443,1468229558448218118),(456,486447589735653418),(459,1058472916629209118),(461,1058466323519627465),(462,1040455222873677969),(463,12282405017),(464,1558295504352788506),(465,16644907145),(470,247615514018881117783834509318),(473,2211005499581924213504224828604426),(474,824246153520562329),(480,8634067138824441004186),(481,100615985537169),(484,1630361895557537869),(486,30225580672271335360290833),(489,53332421509149),(491,113813212414094),(504,1504246261309063238),(505,1504246261309063182),(506,1504246261309030414),(507,1504245711217672206),(508,128657558978714),(509,15200662105623265411104),(511,123705796845721),(512,936862535235256395),(528,69823841746828046554751146),(529,62569475050789542951002254),(530,9150404802557564420126),(531,4462667441651053929332178511077516),(534,114909569581089),(536,1053962173465305238),(539,222657145110611),(540,2176968032515577339926),(542,14295916658),(544,120410819158130),(545,1026941125859541149),(546,14698569842),(548,1728626),(549,120960977428594),(551,30226724568579882954801181),(556,10671595673),(557,123155906789409),(558,289708194589033360018655952924),(559,17594266599438),(560,128108541051030),(561,14508844000472858901004302),(564,2066251526631850164238),(565,517946396431958042),(566,9003002020299303198868),(583,297135835857880420980431011864),(587,3579082729847909646368),(590,16711803081),(594,1026944424662892697),(595,9150593919656718098464),(597,127008090169494),(600,1585320401054203921),(601,12765561280206010277919),(602,10551803340134145040406),(603,30790016974870),(606,129207784546474),(608,1026924631440031901),(623,1139536064883155144),(624,542281209391555010140188172302),(628,1013431425616298014),(630,1139531116141191322),(632,413),(633,1117015863494377505),(634,66528238829624),(635,53332488609824),(636,432),(637,1008919576698273825),(638,420),(639,199027308986435),(640,203417369329699),(641,247617327665806394568661524509),(642,1008906382692761633),(643,29319845686869884500394006),(644,11807033199947459985440),(645,69519064483545852848431127),(646,8670996659068152176843),(649,139100771557490),(650,7018540696129529389610611375349786),(652,12765628834750780792858),(653,416),(654,428),(655,424),(656,269902968788146322503121567778),(657,1008919576832491553),(658,8634058098081557733406),(660,544999883388977184),(662,1053965468711075873),(666,194620672491619),(667,194621209362531),(668,194621209395299),(669,129208120270962),(670,15705358563),(671,15436898419),(672,15705333875),(683,1360145915297783822),(690,75264229494205337832972438),(691,9187528014428624052377),(695,1504255607157866510),(702,13208413748962376736809),(703,76473265944736565080514675),(704,13282196222757367775272),(705,1058466322915647630),(707,10551803340134145040398),(708,6752183897313234911246),(710,503678055741790088286143465109240276279323),(716,1117019716349272262),(726,32947139713123221101887532),(728,1013423729169260689),(729,1058458625931321514),(730,13429720619805338624043),(731,247724369865023502),(732,138554371571884),(741,578521232267584156467003282005768632918056),(744,36574286156395326617550880),(748,262473513392659557448776220682),(749,9334998371030180708458),(750,136355885244595),(751,544988887131815968),(752,1099007517198532722),(754,134154512908402),(755,124258908258418),(759,113652751966364216383176756),(760,112443752355270242096021554),(761,136905641074802),(762,136905640812658),(763,139102516559986),(764,517972787932479526),(765,134704470073458),(767,1117027409843110003),(768,247606446115881701997610811420),(769,9187537021627946123378),(779,126456119107681),(781,126457663119534),(784,100957333674368742474727496),(785,1121523315976560825),(787,8523422703179470684310),(788,32438948806682),(791,1139532214310420634),(792,9298217483319410811034),(794,17594266632214),(799,1751936541212622854),(800,123159127916625),(801,1769950939722104838),(802,1139513522008596634),(803,3288653839),(804,14315123789751604543522),(805,12765628834200420999194),(806,1823994135250550790),(807,1842008533760032774),(808,15089887040847405711394),(809,1135033558055452728),(810,3449143),(811,468418345470132256),(812,3514655),(813,3547451),(814,63474139989883294159470606),(815,3186959),(816,193138595101796550231355113478),(817,15052993570294656000066),(818,14315123789751940145186),(819,127007553347786),(820,972865490979594376),(821,1765440742353985542),(822,3514649),(823,3547417),(824,34456821090472030252384262),(825,123708346933398),(826,86871888822305),(827,3514653),(828,986402128183607439),(829,3481959),(830,1292583126337929242),(831,2547999),(832,23879015370781403396653070),(833,11031603344631304355874),(834,3547423),(835,14499591230488700059682),(836,14647165183078376472610),(837,8412728727938801459403),(838,3187043),(839,3187015),(840,136351656902713),(841,3186983),(844,3186987),(845,61146942240142593863819813062277922882),(846,1139535512979595432),(848,1058466873409683663),(851,463901001343385614),(853,1026941121899708530),(854,1504253408134668358),(855,14315123807345938333762),(857,3383607),(859,3579078221848289452046),(861,9150512904899258343544),(862,3547447),(863,103366643785774),(864,32989308665882),(865,14496784534),(866,13208332681418425950255),(867,1693419988130259000),(868,34760639186070445586989094),(869,3350845),(870,1441184320109936669),(875,3547457),(876,247616118703174372530829410332),(877,8634067138824910782578),(878,120960977666162),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(882,126457998663854),(884,1053945129088696474),(885,95667175751712),(886,8117414171977224265882),(887,96768433111086),(889,3481935),(890,3514703),(892,2028478670243140771177216585777168),(894,1441218403963764753),(895,219909976653907),(896,819742001720664094),(898,3383643),(899,53332220182560),(901,3514715),(903,111838108835827811588194388),(905,14161477815),(907,63779392733266),(908,12214599734),(909,103366643630194),(910,486432744248049696),(912,14497234967),(913,549957784193497929607120731413282958934050),(915,297137347494716231541116469282),(916,1053944579131490446),(917,1269849),(918,972865490711117960),(923,32438814507037),(924,3416427),(925,30226244894692669781499910),(926,3481963),(927,138548934352927),(931,123155504037921),(934,14698143886),(935,1040455772629549230),(936,96218407903247),(938,15503843483),(939,3416435),(940,3449203),(944,9150296712870456139806),(946,122407096840658888262115334),(947,9298276030116244635762),(948,66528238952536),(950,53332488683552),(951,579423646275164641214352588842),(952,124259109585010),(953,1026941122235252850),(954,66527433523256),(955,1441182120482701337),(956,86446239720617418101612558),(957,10604478497),(958,66524144861216),(959,481918149437308975),(960,1035928531287408799),(963,108207347195519275251580986),(965,4026925088),(973,26391433527334),(975,128652524994609),(976,481935193277063238),(979,123155503128600),(981,1657381842778980369),(986,8043600154838469697559),(991,12415524896),(995,8523350638987691802726),(996,136903291822233),(1006,463901001410535438),(1007,127005875363897),(1011,96217938993297),(1019,86441553675610017862246425),(1022,14497013874),(1025,986407079543119986),(1035,1058472919313989746),(1039,1121523315976560841),(1041,118761350357193),(1042,355810211233259542),(1043,11437499272096421175334),(1044,1139536065151607001),(1045,130872714015405558066536474),(1046,103366643654770),(1047,981870487184031777),(1048,18438295717155610491609113),(1049,4543799548086983461980589080707103),(1050,436899196801646618),(1060,117269494288334069109948482),(1071,124259512238194),(1081,66499000275189672045895722),(1090,106393515609144217955926048),(1098,1013393482733314071),(1105,1139534415481421978),(1112,1040455772629549103),(1113,10671595665),(1119,573055446647536724749984978595671617896482),(1122,134155586650226),(1125,74961887160650264221007992),(1126,17594266632206),(1128,120411020378226),(1129,9150643509288452178040),(1130,1639370194860736556),(1131,32989040082969),(1132,1504255607157899334),(1133,1139531116342124698),(1134,196819561537571),(1135,125359158403281),(1136,7600896314770914394139),(1137,8744783628215493673102),(1138,136349106503729),(1139,32989308600346),(1140,29319698112917294823981078),(1141,9150427329908194795640),(1142,1360112928807968785),(1143,102816283074587),(1144,136354878382177),(1145,3383583),(1146,58830449360938),(1147,1008926173902356513),(1148,1058459725644046478),(1149,1026937277300465809),(1150,14497235097),(1151,2213875027614258954266),(1152,1117019166458323040),(1153,126457662849138),(1154,252227419736555537),(1155,10551947470165694996502),(1156,708176663915671796788658708502),(1157,711647909720096798),(1158,932357836364963985),(1159,2066251526631850197006),(1160,194067560792096),(1161,3449209),(1162,9150512885652569948192),(1163,3088753),(1164,8264979067335235330075),(1165,53330273763357),(1166,12617998506),(1167,100616455323807),(1168,127007486042226),(1169,3383599),(1170,125358889861273),(1171,3088737),(1172,66524144853024),(1173,1585320401054597151),(1174,138554908549300),(1175,100954604150800158440407054),(1176,4464634540025912688710),(1177,2892123),(1178,8264843959346414444571),(1179,4026916896),(1180,70730646958599258543751206),(1181,517946946456313882),(1182,175925887434799),(1183,1116994972370288697),(1184,113648177664786774172270688),(1185,120960977551474),(1186,3383611),(1187,1035914782559707169),(1188,66527366414392),(1189,114910240571529),(1190,1008925625757204537),(1191,1040456872140914830),(1192,8412692695292820635790),(1193,66527366348848),(1194,127005875159154),(1195,15167873138),(1196,1058448728514674830),(1197,102815746965618),(1198,11142297321521979711530),(1199,846779546565165170),(1200,175925618925600),(1201,16912613425),(1202,122105197404644304371384354),(1203,1040455770481967273),(1204,101167352135833),(1205,101167352135703),(1206,108205613165563492789141574),(1207,10551947470165694996494),(1208,109412029908202684592807978),(1209,2150183023526277184971203076702218),(1210,8486322008206566809616),(1211,2176931996571732779034),(1212,11142315338119512449038),(1213,123155906691105),(1214,544984488548368416),(1215,8043708259925788049435),(1216,13288824982),(1217,1058448728716075162),(1218,1013406134097330321),(1219,100615985512590),(1220,1396182408629731366),(1221,1135043461982617785),(1222,1504255607157899278),(1223,10551974489564368805902),(1224,2629947),(1225,104576031409769848825667615),(1226,53332220174368),(1227,134702725243050),(1228,1044962122311065775),(1229,15100739608),(1230,409860003831472150),(1231,1026944424931295389),(1232,57128644878783260614418486),(1233,113811198836895),(1234,123705729695897),(1235,12550668447),(1236,139100435710006),(1237,3514721),(1238,69823472924549756986056806),(1239,2744623),(1240,16644841592),(1241,86322065391674),(1242,87421711761561),(1243,15100788766),(1244,10551893420373096783894),(1245,29319698112943136233275424),(1246,3481903),(1247,138554371711148),(1248,15168135282),(1249,1585320401054195729),(1250,1058470170803519662),(1251,14698143777),(1252,1035928531555958934),(1253,1058459725644292241),(1254,1558330689328922698),(1255,3547439),(1256,1040432131183337622),(1257,9335079442422691348680),(1258,1117015865104793657),(1259,932341340804694166),(1260,932341891634380959),(1261,138550546104488),(1262,123707340349597),(1263,10469253151),(1264,544984488548237329),(1265,15369388146),(1266,409845160357371918),(1267,347),(1268,96768432914478),(1269,14698610838),(1270,8670811988390866919538),(1271,355810211233259546),(1272,102816485294234),(1273,1062978720179241074),(1274,126457931743382),(1275,3383631),(1276,3579064710502268796942),(1277,3416411),(1278,1058472920119394418),(1279,114363102470286),(1280,1044962120432017583),(1281,1040432130981970062),(1282,138548934582331),(1283,96768164479022),(1284,52174531574135881641439197620817240110),(1285,1612355193964904486),(1286,1040451924406165709),(1287,15369625702),(1288,8633787858466026315806),(1289,126458535723191),(1290,8634112177563386011744),(1291,8670996655768945770638),(1292,8707921672962785812686),(1293,1121523316110778572),(1294,14497259703),(1295,1745049),(1296,1013406134097363089),(1297,9150620990741095915578),(1298,3481969),(1299,138554371612844),(1300,819754099772031030),(1301,9187519005579498045585),(1302,810742502202261534),(1303,120410080493651),(1304,136351858475181),(1305,8486484158686758821927),(1306,623996741871657937073956601970),(1307,3039543),(1308,103366643761203),(1309,93698687838145130294239270),(1310,139103389261938),(1311,127008761307302),(1312,102816753819802),(1313,6973639401789924311054),(1314,123314123386405014953541657),(1315,1139527814250438770),(1316,13872496542212319518776),(1317,1630431714076123171),(1318,11142315338119445266446),(1319,1117021357562339383),(1320,9298176929482153582706),(1321,136349642858551),(1322,2028436574840827119644608366379039),(1323,123616354679162591376637986),(1324,1139531114798727325),(1325,1058449279075868826),(1326,1040432681274695830),(1327,118757322809415),(1328,15168102514),(1329,127005942538286),(1330,9335079442422691332250),(1331,1058466322848465038),(1332,96723216208173269390852128),(1333,1612413469289406534),(1334,14496817266),(1335,8782530966338077492384473463119886),(1336,101167351980146),(1337,1053962173465280654),(1338,13651108582383788974135),(1339,1116992773749678110),(1340,14698496187),(1341,8671010171516301705330),(1342,123616539322239865447612450),(1343,1026936177453219993),(1344,63779392602162),(1345,120960977617083),(1346,127005874397230),(1347,103915594293390),(1348,96218677321870),(1349,11585073225236054728730),(1350,1053962173465305230),(1351,1062978720179503218),(1352,1058473471284396146),(1353,120410080764018),(1354,134153036587122),(1355,4206308054953573843016),(1356,120960977182834),(1357,1441278886632980512),(1358,118761148981398),(1359,123708951306390),(1360,995408780903792754),(1361,3449191),(1362,1013429223841546390),(1363,127007486197902),(1364,1026944424931451080),(1365,1026942225169875094),(1366,1026942225169916054),(1367,70730425516595134570651674),(1368,139100771688618),(1369,120410617782426),(1370,1026940026213752974),(1371,1139539913509134509),(1372,125359426838732),(1373,1139539913509036205),(1374,1441218407722090521),(1375,1855536377958367264),(1376,53332488618016),(1377,981897974974726225),(1378,1058448728514576535),(1379,8560329705972183711912),(1380,5801323809674264364125649811922976),(1381,1116994974383554617),(1382,9298217486069330952306),(1383,1013397337668722830),(1384,11806758473773254828064),(1385,120411019985010),(1386,136354945843407),(1387,1139534963089514610),(1388,29319698112917294823981070),(1389,828748653367795848),(1390,76171477238696330990370930),(1391,8412634119907006685320),(1392,12986944727088460570656),(1393,12349530226),(1394,8265069173412978876431),(1395,1121511768352768114),(1396,1035927981598785678),(1397,71032435525044950306791539),(1398,3652689537967054733318),(1399,411078048925822023393198867443441444667426),(1400,124807925784691),(1401,8412665670396320243912),(1402,515043509127709532471063355532),(1403,127007687565462),(1404,1013413832088191132),(1405,1139539913509396685),(1406,1139539913509298381),(1407,127008291545238),(1408,932332544308986001),(1409,10552181678238582693913),(1410,125909115060257),(1411,94909974516707936260407322),(1412,1044962122311000233),(1413,128656753483890),(1414,1657384043480358991),(1415,12987052816778052313120),(1416,1508759207657734176),(1417,12214255646),(1418,138550948626493),(1419,1013397337870123150),(1420,56631426072614),(1421,129208119681138),(1422,927828391167139870),(1423,1769651),(1424,127008090243279),(1425,127007485845618),(1426,1058448728514576498),(1427,130872972157180921396854798),(1428,15168348274),(1429,117108257243250),(1430,102815008792729),(1431,1010189298781438891347935494169),(1432,37887480728195765903539943364824760456),(1433,842269349196808334),(1434,12349530290),(1435,287),(1436,14094090329),(1437,1040432130981847154),(1438,1441254696504721440),(1439,100616455315570),(1440,1013430876397371545),(1441,1612355193965133894),(1442,1013397337870090382),(1444,136905641050262),(1445,8670987648019868377263),(1446,792375319070627035314632597536),(1448,4026990640),(1449,12765561280205473407007),(1451,74961665912330613857763511),(1452,1117019716348870822),(1454,1040428282691272873),(1455,73752592536779443454320793),(1456,321),(1457,8707921672962785788108),(1459,129207382008015),(1460,4026990624),(1461,2941275),(1463,100616052662426),(1464,86447494243346119557120014),(1465,127558852665510),(1466,55617339480852335115362330),(1467,1135026963334570077),(1468,856720401243413320762238025787),(1469,1058448728514699406),(1470,990895282853224588),(1472,15638012054),(1473,481917599077490714),(1474,9150638968851158327395),(1477,118761349963929),(1478,1139536064882999453),(1479,7564079388915934544008),(1480,10067058759),(1481,96723215838844014482128951),(1482,16711794766),(1483,932341340804661275),(1485,1414190210337841178),(1486,14497136791),(1487,1769670),(1489,136904701657289),(1490,513466439257718867),(1491,1058460275534569670),(1493,720663361889706126),(1495,118760544854169),(1496,127558852616358),(1497,1008893738108059706),(1498,1121523865061097589),(1499,13651563455843972562967),(1500,130305953980587),(1501,1630361895557636173),(1502,14765744330),(1503,120960977617053),(1505,3357573164031870754841),(1506,14765744203),(1507,27506087995559712257204238),(1508,1013397337601654926),(1509,52174349017582079009859655311515041832),(1510,1135043461982617789),(1511,3758489632),(1512,409871001766641678),(1514,1040456872946253974),(1516,96722330548270654896406560),(1517,101167351980187),(1518,15503917257),(1519,371),(1520,14496194583),(1521,1116993324847669278),(1523,9335169515515353694236),(1525,11806974655902626807840),(1526,136904500256972),(1527,63476206412576951104569487),(1528,289712427268387664956875931682),(1530,2211047596191724694479830755115018),(1532,111229698818180833809653831),(1533,369),(1534,102816619479190),(1536,108861718208595),(1537,57491443542417847953778846112267059206),(1538,139098825392161),(1540,202317387923473),(1541,130306826453197),(1542,9150566928848098377817),(1543,139098825359393),(1544,1058442131310518414),(1545,127558852821199),(1547,1058466323519676623),(1548,71335294353922738880110792),(1549,8265123232005697019962),(1550,11409670193),(1551,15503917263),(1552,100616455241817),(1553,103366643630231),(1554,12322906976431257542726),(1555,8412701696994047139994),(1556,1585320401323024416),(1557,10738720925),(1558,76473708738656327737770163),(1559,7859258829188887683222),(1561,6899906538516784529551),(1562,1842027226665984034),(1563,3758481440),(1564,1053962723422486682),(1565,1058466323049865370),(1566,14496768083),(1567,166029410222094),(1568,8117288054694580789388),(1569,986391685037899935),(1570,1139531115805499549),(1571,15503843417),(1572,8634112154473641828406),(1573,1135028616763613340),(1574,1135030266030686301),(1575,120410080772283),(1576,66499000698578620929720463),(1577,1026944424327389329),(1578,13355924648406880313355),(1579,65289410557456870878118033),(1580,1657391190574424112),(1582,1657391190574424111),(1583,1058466322848489614),(1584,12064621012759039246370),(1587,8043483056850581823504),(1588,990912328639144093),(1589,126458334396616),(1590,12765556771658043711519),(1591,16711401502),(1592,1121523315976298665),(1593,74961924229792541808378024),(1594,614089292400864661346956189867),(1596,927841585306673206),(1597,129206643695786),(1598,1026944424931451097),(1599,7600878300365559554063),(1600,3959660561),(1601,28723388447),(1603,68917073743777711762178193),(1604,1769627),(1605,120410617364573),(1607,13208386729564038815782),(1608,7464540823129261119710281981100076),(1609,6936818032816577257612),(1610,126457663086742),(1611,87421241901089),(1614,828762948696850455),(1615,138555109982313),(1616,101167351988383),(1617,936862535235526801),(1618,846779544954421390),(1619,8707921672960638042284),(1620,2028374673607142817089751238328326),(1621,1062978719843836079),(1624,1117021365884239977),(1626,932346290217803935),(1627,1040432681274695839),(1628,13355924648408021327914),(1629,12322780866295170981919),(1630,83016886444082),(1632,14508844000472858901004305),(1634,12282380454),(1636,12550865079),(1637,120410617364555),(1639,11437499272096421175318),(1640,1139513522210095258),(1641,11141234737),(1642,139103590645948),(1643,8486430115490425069607),(1644,8043618172539943247899),(1646,8486484121854260568154),(1647,8265123242997524987979),(1648,8633913996085943459883),(1650,12683968544),(1653,69518842685763405895426071),(1654,123155906756641),(1655,1008905284121591904),(1656,1013429227063132302),(1658,9150620988537844391975),(1659,411077715929231053555777641852316439298054),(1660,409860003831472142),(1662,1135043461982658745),(1663,175925887361056),(1664,1441184869798633497),(1665,12322906976431257542670),(1666,927827290380279867),(1667,23878056036510077672480790),(1668,297137347494756763937762803746),(1671,8634004010904221769771),(1672,846779545021571226),(1674,747805852612901954708832616486),(1675,1135036313881641003),(1676,12550840477),(1677,10847144907794660253719),(1678,9150625516330419536014),(1679,1117019716348993711),(1680,359),(1681,1585386372356243487),(1682,8670956117324985655441),(1684,2069053383298060412922936460328966),(1685,1914089222441812010),(1686,117570471193471488694116358),(1687,53330340937759),(1688,1139539912234213546),(1689,481918149437284378),(1690,117570471175457090184601610),(1691,819742003264143393),(1692,990890335050899596),(1693,2028481146123219314910669719347234),(1694,96768768688167),(1695,8043618185727237677083),(1696,10884029392041627942946),(1697,202317387915281),(1698,11437526291494759424041),(1700,7261360160768999016160686343028808),(1701,503637843795665278203456558679590902759458),(1702,14942159963120948469775),(1703,7870322672225898957079418149060642),(1704,9150593980134220038176),(1705,11585037196439035723823),(1706,2454441465010640245104871706296354),(1707,86441553765684210439553055),(1708,101167352111273),(1709,1116992773615460380),(1710,9298001285247925452954),(1711,1441182120080048145),(1712,247606446115877198397983440924),(1713,139104864895072),(1714,1002758937318736161087940681743),(1715,1139547053219913757),(1716,842269349196734606),(1717,50031738830877),(1718,824254950418817166),(1719,9150310227519171952656),(1720,9335061411529963667552),(1721,626466574553785706363132977289),(1722,15369650290),(1723,1116992772810154000),(1724,3579082724899838877728),(1725,65889888668765151050661916),(1726,123314123386407213708361757),(1728,702645112874147868),(1729,9298276040562477572281),(1730,8043708243427744768027),(1732,206716307021912),(1734,101167351930931),(1735,1612345298024603689),(1738,1008892084880678937),(1739,66498483964537087903039633),(1740,1035946673833361558),(1741,9150639005139001606187),(1742,2914887322415409610766),(1743,8634112156672665083962),(1744,8486434619096563007647),(1745,91277847448039477437923375),(1746,1117005969499996217),(1747,9150404814659709632569),(1748,8670996655769617293516),(1750,539769061058762446553242501160),(1751,7674566190327541407759),(1752,14765744315),(1753,122407096840672632358789126),(1754,65288783422209257534333078),(1755,104576031436796394391986205),(1756,12765628834200420605963),(1757,7018293135022669957784852675117087),(1758,108203104088588605979025455),(1759,113648177664765879021682744),(1760,9150639005135377129515),(1761,7600896314764337471503),(1762,14905446625006609326090),(1763,10551974491763392094230),(1765,9150512885652569923662),(1766,9150422813660022513722),(1767,5608458783281008812048),(1768,810742502202146832),(1769,1135043455740551257),(1771,127008761389254),(1772,1040456322586566806),(1773,1135026965347295259),(1774,11584825526706189361181),(1775,9150593986187239162008),(1776,127007486197841),(1777,1135035761440448555),(1778,6979977264),(1779,127008090218646),(1780,129207314800791),(1781,544988886594871328),(1783,8670987648569691291822),(1786,702640713217220636),(1788,1117019716349010086),(1790,9150593952648576835612),(1791,202317388120111),(1792,9150566911255912357917),(1796,1612398076126617698),(1798,14698610871),(1799,166029410254886),(1803,788217356233130129),(1804,1135036313882026186),(1805,1135036313882026191),(1806,116010759012502),(1810,76472970792327787375550618),(1811,103366643867802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc94183820f06a1 0xb6416b82b90c92 0x2fba183c65b0dae 0x2e402a82d10e26) (w 0x5040a28bce8bc7 0x50c5ed82d50172 0x8a43ea4b478172 0x2ecc07b81e905aa)) (q (w 0x514071810317b6 0x94c0a08143049a 0x2f3a114c0b9168e 0x2d3e3cb8b4784d2) (w 0x178c17a874705aa 0x253a114c229009e 0x380445245e380aa 0x2d6e6e988a696ab))) (q (q (w 0x9fa5b2c4451871 0x94c0de847f0c6e 0x50c5b4835105ba 0x51427886cf0206) (w 0x247419080bb134e 0x6f6081831f011e 0xb6c46387c90f79 0x23c0de8b6905ba)) (q (w 0x40c48e831f0642 0x22820dec9a7028a 0x11e4295836f0ade 0x1bd4441803708fe) (w 0x50c4d389d70a3a 0x6f410281030176 0x11e4067817e84ff 0x244157811515f2)))) (q (q (q (w 0xc843cf878a8a57 0x81413f808f0636 0x13c4d38145037a 0x6f608180bb0286) (w 0x1c6c22481ff0a55 0x269c0de895b0526 0x40c05d8143009e 0x45415780a0837b)) (q (w 0x11e404880cf08ce 0x2862c5892e8123 0xac438384810c49 0x18dc31d8641114e) (w 0x2da416a82dd0d76 0x10fc047831b0642 0x24418d40cf8892 0x1c1c44e84c08123))) (q (q (w 0x514250864102fe 0x1b3c59e41158902 0x23ac4c482dd0d66 0x674122891d022a) (w 0xa4c2a0856d1612 0x11e4552809104e6 0x5144eb80cf13ea 0x6f42c5804f134e)) (q (w 0x24608180bb0286 0x18ec28e86f50141 0xc8418b86bb0c6e 0x275c223808f0636) (w 0x50c01b89a7028a 0x1dd2050c1030176 0x120430e88eb05ba 0x40c2b9814308f2))))) (q (q (q (q (w 0x2ec0de80910142 0x50c61980928123 0x24608180910176 0x18a050c10517a9) (w 0x51461540cf82b2 0x6f624d86c2822b 0x4b4129882b0e3d 0x1a445e74245892e)) (q (w 0xabe31b869084ff 0x34aa158c27b096d 0x220c233c51f0a66 0x33742c9452b9102) (w 0x164e28f873d0722 0x9e46a982a31501 0x323a30ec4f90cb6 0x34242e246bb8aea))) (q (q (w 0x387423c46c38b8e 0x216c6de88368f3f 0x106c69d47c990ba 0x23ae0b387a69057) (w 0x104c4dd4aa599de 0x21544ca885095f3 0x2dfe13d8b8296db 0x12045c3c4c90ed9)) (q (w 0x210c414883f1713 0x52e0a58b129733 0x210c414883f1732 0x20f2414c7cb109a) (w 0x12043b684cf1b62 0x1f2c0a588290f96 0x1344415414b8e32 0x246c3b6870705ca)))) (q (q (q (w 0x58431b884b16d2 0x20144208639107e 0x1f2c19384811072 0x52e426814b106e) (w 0x48238cc3611bbd 0x4860a581010106 0x484414c3371099 0x5445c3814b18d2)) (q (w 0x8441f84810f5a 0xf7441481228243 0x249424f84e5184e 0x4840a581011086) (w 0x840ab883e8243 0x1e340188b7c8247 0x1db426489a11386 0x249428e89ab0246))) (q (q (w 0x20fc0a584811086 0x48e41e87e90042 0x177a272c6370e31 0x544240884b0d22) (w 0x20a6010883f0f5a 0x210c41484e517d9 0x484091884d0042 0x14c456a41218fd2)) (q (w 0x194437184510e2e 0x211441d8351064a 0x21043b4811b0b82 0x1b3c41b8839100a) (w 0x1db41e784f10e2a 0xe342408021107e 0x212c30482e905ca 0x1b8c52b83508247)))))) (q (q (q (q (q (w 0x183c2f5841b1056 0x177c17282e90246 0x20dc41c88051082 0x13c43b186cf1096) (w 0x8441f876d079e 0x29f45e741238902 0x14a430486e3064a 0x24aa272c5eb0bda)) (q (w 0x13c438a81570246 0x1fa4010883f0902 0x18e441f41218242 0x24c31c85048247) (w 0x1f2c0a48b128a53 0x3dc0a28baa8e2f 0x2b6c38b47698a0a 0x126c61585049053))) (q (q (w 0x1792495c717028a 0x28a252bc08d0116 0x362514c1db0556 0x5140568a7d812a) (w 0x321a5c3c7171256 0x1cb408cc09f0232 0x14140a288430e2e 0x47a396c92b170e)) (q (w 0x1c5c0a284eb010a 0x13ac056850489d7 0x13ae41480cd0e5a 0x2ac5188a2900f5) (w 0x1414042863b18a6 0x1c5c0a28843015a 0x20a439684eb019a 0x1c5c495814514fa)))) (q (q (q (w 0x2b610b883e8157 0x128c0938bcd14ad 0x14bc0688121084e 0x2b431d899f0126) (w 0x210c036806b00ce 0x6c38b8529028a 0xaac17c40678156 0x149c04280da80d7)) (q (w 0x2d02036c14500ee 0x444035806d00e2 0x51431d80670032 0x1c5c055801b133e) (w 0x344643406d9086 0x1c600d899f013e 0xc403784a50a5d 0x47a037c01b133e))) (q (q (w 0x1c4037812700da 0x1c5c0a28843133e 0x1c5a036c0ab0036 0x19e03680670ed2) (w 0x19e03380931a6d 0xc4252811901b1 0x1c613985e480db 0x1eb4049814f0fd1)) (q (w 0x1a44004406780ce 0x2b629d81948157 0x1f8200ac0150611 0x58442a40cd9ace) (w 0x368c46040d18f9a 0x27545ec411190c2 0x85e49a888a8233 0xaae1608d1b057d))))) (q (q (q (q (w 0x20dc41e8cf90fd1 0x109e24f8c5685f3 0x128e3d381671b29 0x1aaa165c8a30595) (w 0x129642f8957010e 0x1ca440e44eb9086 0xab4340803718fe 0xdb41db83bb1076)) (q (w 0x17941b7839508ca 0x22c3f4847f15a6 0x38c2258105010a 0x19c4a184c3074a) (w 0x1c21cac4451086 0x138c42640718bd2 0x1fa408680a31556 0x1a1422280e30126))) (q (q (w 0x31f441f812d0e3e 0x132424080671086 0x139c426444b872a 0x2c4c03384b50f96) (w 0x20dc22586ab0146 0x20fc096871f0d0a 0x1204033884318fa 0x2aa225c3950992)) (q (w 0x1eb408681130046 0x1aac5f689250146 0x201442084bb07b2 0x19bc34286d71072) (w 0x31f441f812d0e3e 0x132424080671086 0x2a4c04987e9072a 0x37a429e40ab8896)))) (q (q (q (w 0x2b4c27584451642 0x19c27b40ab8156 0x2ac41d83950992 0x20fc26d884c8157) (w 0x2fb2055c3950156 0x139422e43959086 0x13d40e68215071a 0x1a442848abd0eea)) (q (w 0x1b3c42589250f5a 0x13c43838395099a 0x2104240883d0eda 0x210c0338839100a) (w 0x8441f814b0216 0x1dd41c686d88897 0x20e442086911492 0x13f4489814b0216))) (q (q (w 0x20fc3b68707079e 0x212c03384810042 0x112c2548843124a 0x24c090438d872a) (w 0x8438c814b02ee 0x1c1c20e878d071a 0x20fc0338481005a 0x7640cd41218042)) (q (w 0x20ec4ca883e8297 0xc946a541d980ce 0xe5601f8b26871b 0xd3a225c0a3164d) (w 0xb54650445d85ba 0x9743c5893d028a 0x6640c989da88cb 0x119225dc639032e))))))) (q (q (q (q (q (q (w 0x3dc510446596c2 0xb545ba44e38432 0x278c0478d7489cb 0x210c1da87b889d7) (w 0x9ec0718167160a 0x1dfc699878b0fb2 0x86425d889d1236 0x12ec478889c8a0b)) (q (w 0x149e2a6854f1332 0x1df4294c82b1581 0xc8419186330992 0x154c2ef8b690906) (w 0x21b440885510a86 0x369c45b84bb113a 0x65c15a81930332 0x2a943f38dd08a87))) (q (q (w 0x6640c98169160a 0x19be25d889d032e 0x149a2a1c6370a85 0x19bc2a188430c6e) (w 0x18dc478452790b2 0x15543cd81a71086 0x7cc12e84bb113a 0x26bc61245438432)) (q (w 0x6741b784131c1e 0x283c2b6856b10fe 0x153444785431156 0x7cc25d889d0a9e) (w 0x139c31945438432 0x246c28287d90642 0x329c12e88af0a86 0x154c2a685270432)))) (q (q (q (w 0x12ec44e81970aa2 0x64c4ed84eb10b2 0x1f62275c1970332 0x58458287b9165a) (w 0x13ac25d889d02ce 0x141631b88ba82cf 0x6fc4218cd30ef9 0x374460980530002)) (q (w 0x153c614806510fe 0x320c4d58505116e 0x6640c98091145a 0x2274275854d032e) (w 0x2275c1670976 0xc845b48da71332 0x153c27584c919aa 0x65c0cc819302ce))) (q (q (w 0x22dc2a684bb113a 0x12ec282863d0a0a 0x22dc0008da689d7 0x120443f86251826) (w 0x154c2a6876d1852 0xb5425d889d0a9e 0x65c0cc8193186e 0x864278871502ce)) (q (w 0x18cc45d419389d6 0x24dc19081930992 0x154c0b384eb0432 0x107460441678aa2) (w 0x65e24d88948327 0x66631b8deb0ffd 0x12ee48380f10cf9 0x23b2203c037080d))))) (q (q (q (q (w 0x18dc43144eb9bc6 0x149e01b8a728a0b 0x25422a1ca77186d 0x11c60b38471092a) (w 0x17922a6c0891045 0x59c1b6454f979a 0x15460b3892486db 0x137a2a9c1671559)) (q (w 0x59c53f44df82ce 0x15b60b38ab88ad7 0x28d2337c16715e5 0x59c0cd467d82ce) (w 0x1a060b38bec8337 0x2e3238bc16711bd 0x59c4a7472d82ce 0x1e9e0b389d28ed3))) (q (q (w 0x189a3dcc16714c9 0x59c55a462782ce 0x20460b38c528fb3 0x1aaa40ec1671555) (w 0x59c60c46ab82ce 0x20a60b38c269047 0x1a2a421c1671c49 0x59c286468b82ce)) (q (w 0xd960b383648a1b 0x267a42cc1671551 0x59c515486d82ce 0x223e0b38b3090ff) (w 0x32a260c1670981 0x59c01a40cb82ce 0x87e0b3821e806b 0x238a44ec16711f5)))) (q (q (q (w 0x59c50b48ab82ce 0x1dce0b38772915f 0x110a45bc16714f5 0x59c6d4444382ce) (w 0x237e0b38a1a9177 0x2822f1c1670bc5 0x59c6b940a182ce 0x1be0b3806e91c7)) (q (w 0x2b7a036c16700d9 0x59c25248fb82ce 0x241e0b38c7c894b 0x2f3a0a5c1670295) (w 0x2b4442741678576 0x38c2cb81e903e6 0x1ce432c86cf025e 0xd5c35186a91246))) (q (q (w 0xc8449b46a386b6 0x21d2495c31d124b 0x38c46649358c6e 0x7a44bc884f1256) (w 0x23d2351c6a30476 0xd6c1ab821903e6 0xd6c53a492b909e 0x97c65d494f86b2)) (q (w 0xd641ab8c6c92a3 0xd5c1aa895092f3 0x2b4a4ccc86512a3 0x1294433499f8162) (w 0x154c0518506935f 0xe845cb87ec93a7 0x276e1ac835712f2 0x55c4f1c63910d1)))))) (q (q (q (q (q (w 0xd543624a0f8fda 0x28e44c44a1786b6 0x34444e688669437 0x283c1ac83571886) (w 0xb740a28b510642 0x21dc31b88751252 0x147447a870b03d2 0x273612e835b06ae)) (q (w 0x21da507c63b10d1 0x40c3f64a218c6e 0x18e418d886902ae 0x24a43ac85d704e6) (w 0x21d41ac835b09fa 0x28a41908b509453 0x97443a82dd10ee 0x25ca514c8211442))) (q (q (w 0xc8451d49738422 0x273c35e893d12ba 0x69c5a187310dae 0xb7412e835b06aa) (w 0x171448b86109457 0x2a4432485730546 0x2024435819d033e 0x74c0eb8078922f)) (q (w 0x15cc3c88a91158e 0x171c2e2840900c2 0x8f435c8037144a 0x14ec12e82b51436) (w 0x21bc4f985a7028a 0x7420e9c8211456 0x19543a482bf04b2 0x245c0e986a51246)))) (q (q (q (w 0x27cc0fe85a70d32 0x202443581e90422 0xb7412e82fd000a 0x20844388a2b10de) (w 0x7546da41d38642 0x30c5488ac70f62 0x184430985730902 0x28c13988c50bd2)) (q (w 0x14ec15a82c3057e 0x75632a8913028a 0x185443b851713c5 0x67454885730b92) (w 0x248c489874903aa 0x30c3d841d78d4a 0x11cc13980df0582 0x17a424085e1118a))) (q (q (w 0x244c32a86110c2a 0x1e42061c1450a76 0x1724204806100f2 0xe8c0ef80c30e96) (w 0x2a445ac8df90ae6 0x8ec0ce8037102e 0x9740e981d70472 0x28ac437853b05ba)) (q (w 0x514438882110ea 0x15cc1d180c280c3 0x67440b8a911bf2 0x1841a686d103aa) (w 0x21bc29d82dd04ba 0x21c441088751456 0x18641086051252 0x169c4f982030335))))) (q (q (q (q (w 0xa242b985850b8a 0x345c3cd40c38a76 0x2a44563819d031e 0x18443a86370186) (w 0x97415a84f10e92 0x186438853b1042 0x30e4378d21142d 0x20844e68a2900c2)) (q (w 0x38c567879080c3 0xe8401b803f10d2 0x1c2c3f683f711b2 0x147c28e89510de6) (w 0xd641ab835510ce 0x129429d80c281bf 0x24ac438882101be 0x2f7c4a740df80c2))) (q (q (w 0x18442780df03a7 0x74e0e9884e81bf 0x317c3d341d580c2 0x77e29d874e83af) (w 0xef43d3839b1005 0x77c0614239888a 0x219449581d510e2 0xad4410806101be)) (q (w 0x30e6f48ad280c3 0x219c06fc9e712f1 0x30e42780c303ab 0x1840618c891649) (w 0x96629e89c08187 0x96442784a503a9 0x30e06181d58a7a 0x176c2f289971259)))) (q (q (q (w 0x8145928293011a 0x270a12cc58b00c2 0x126427888690e2a 0x24c44e588750f22) (w 0x17941bc85e906da 0xd54042808b08fe 0x1204437806106b6 0x30ec22480c303aa)) (q (w 0x37c4338c170892 0x30c0ea8259109e 0x1c2c05d89da8187 0x213c3a688670a3a) (w 0x30c3f680550122 0x18dc0ca40c380c2 0x13fc5fa88f481bf 0x15e413b80df10e2))) (q (q (w 0x2d0c2ad85d710ea 0x147c55187590e7a 0xd5c1aa82fd09fa 0xd64002886b06b6) (w 0x14fc0e980610462 0x21d2002c86f0186 0x1bcc5a188d9141e 0xd5427e851f1546)) (q (w 0x14432835b06ae 0x18e443b400590de 0x104c0b08b108187 0x139c43487cf11b2) (w 0xd5c1aa84c909b6 0x2adc4b3819a83a7 0x14ec056820515ae 0x184c2f481c0815b)))))))) (q (q (q (q (q (q (q (w 0x219460f8af70902 0xd5431c886911b2 0x111400282dd06ae 0x13f437a8913126a) (w 0x2f7c2eb41c18a3a 0x1fb40a887f683ab 0x1ec44338869109e 0x299c2868ac50176)) (q (w 0x184553876908e2 0xdfc60f851d0cb2 0x15b20a8c0050eaa 0x270c43480e181c2) (w 0x15402987ed0f22 0x14744d5806102a2 0x1460f848106fe 0xdc4c787ec82a3))) (q (q (w 0xf5c43487b1135a 0x237c24c84a10926 0xdfc0a885410b32 0x1840028555183e) (w 0x21a212cc51d0cb2 0x1bd4144c8d90186 0xd5412c88650a3a 0x2c5c3e7425986ae)) (q (w 0xe843f680e301d6 0x26bc1ac835712f2 0x213c29d851d0e16 0x1840028259015a) (w 0xfdc46c803710d2 0xd5c1aa815110ca 0x32f2002c51d0dea 0x213c18289db05ba)))) (q (q (q (w 0x133c43287cf0a26 0x21d431c886911b2 0x219c1d0829d0c6e 0x21c447a88770382) (w 0x1bd43858259000a 0xd6c1ab83550a3a 0x2b4a002c06106b2 0x1860028839017a)) (q (w 0x1842b68b3b1565 0x1860028839088a 0x3fc02482ed1b39 0x4141db87ed10ca) (w 0x241c559894301c6 0x20e441084450ada 0x20e40308e0d000a 0x34845a14061800a))) (q (q (w 0xd6c1aa863b10ea 0x1ff2030c06110de 0x130c08287ed1a46 0x1c54209887703a6) (w 0x18443488d913ee 0x1441c835506ae 0x10244e94151888a 0x1c5409641c18992)) (q (w 0x4bc3fe88f30902 0x55c0e08583006e 0x132407181050fda 0x1441c86a11876) (w 0x2194222806110d2 0x5444328b0b02a2 0x1dca030c0051072 0x2f441c4151817e))))) (q (q (q (q (w 0x20e44aa81c1800a 0x23644f141d3800a 0x21bc5a1872f0dea 0xd6c1ab835503a6) (w 0x1fc43b8a2110ea 0x20e20e9c0051072 0x21ba12cc005022e 0x2d0c05b849b1bce)) (q (w 0x53c33d88690f62 0x25e45e3870902ae 0xd641ad835706aa 0x18443380051072) (w 0x21d443281d3109e 0x24844e4429d84b2 0x1fb405f80550522 0x1441c8037053a))) (q (q (w 0x2dac5a1429d90ca 0x1da4071886f0742 0xd5c1aa80bf130e 0x1441c835906b6) (w 0x21d4432806110ce 0x1da2176c29d04b2 0x19ec5a1886f017a 0xbb43f689790e12)) (q (w 0x219412c8875053a 0x1441c835b06aa 0x74c427806110ce 0x1c24379828884b3) (w 0x213c030886712f2 0xd5c1aa825903a6 0x9a436b82408513 0xe843e787910e1a)))) (q (q (q (w 0x504071816f02ea 0xd641ab80bf130e 0x18443381d3109e 0xa243f680051072) (w 0xe8407189868483 0x21a446c86f113f6 0xd641ab83550482 0x18443380051072)) (q (w 0x90614487ed04b2 0x1f3c071816f16dd 0x1fb41ac83a101d6 0xfdc37889fb12f2) (w 0xd5412c8241006e 0x213c030886706ae 0xa26002883903a6 0x23ac57c848b1269))) (q (q (w 0x21a443b89b50f62 0x3ac3f687cf0512 0x27ec1d0897901c6 0x90401b83f70de2) (w 0x219c0e9884f04b2 0xd641ab835500c2 0x3ae49a887680c3 0x3ac20a848b1375)) (q (w 0x26d43d8835706aa 0x4f40b68791028a 0x1441c80bf01ee 0x208412d858881d7) (w 0xdc075886500aa 0x5b43c88145130e 0x20e405f80f7027a 0x752075c869000a)))))) (q (q (q (q (q (w 0x5b6030835906b6 0xd5458c41d384e6 0x30dc41041d586b6 0x6740ea886f13a2) (w 0x74c16682d305aa 0x3ac3e78161017e 0x3ae43480051072 0x25b20b0c3271bb9)) (q (w 0x5b427e82731546 0xb54132884e83a7 0x55c3c58bcf0602 0x6740b688690fda) (w 0x3ac27e8aa30ac2 0xd541ad80051072 0x93c41041d590de 0x6740ea8253046a))) (q (q (w 0x18d455180370ac2 0xd6c1aa84fd08be 0x21a407587ed02ae 0x21bc0e980a310de) (w 0x1441c835b06aa 0x28c01b876883a7 0xd5c25d8bc703ab 0x3ac3f6815706b2)) (q (w 0xb3a120c1d310d2 0xdc5338af10f7e 0x3ac3f6815700c2 0x186002883910d2) (w 0x18409783011535 0x13e432c82730dae 0x1fb40ab8c8302da 0x21a4002883901d6)))) (q (q (q (w 0x186120886703a6 0x38c2648de10a0d 0x28c0448c3b0d42 0x3ac3f6815700c2) (w 0x219c1de81d310d2 0x9044338def0482 0x130a030c84f0462 0x26620b6c3bb0cde)) (q (w 0x18607587ed00c2 0x90607589510fd9 0x96660f87170ccd 0x219408483bd098a) (w 0x90603081d30482 0x1f3c43b833b0335 0x133c71381b71482 0x2ff41468b350eaa))) (q (q (w 0xd5c60f84810016 0x3ac3f6815706b2 0x1441c81d310d2 0x1245e8400b90ce) (w 0x3ac3f6835706aa 0x2192132c24110ce 0x18412082650016 0x974351400b8382)) (q (w 0x21a407587ed02ae 0x74c4388769006e 0x1fb44cc800b0382 0x1d44089400b81d6) (w 0x18636b868506a6 0x97c1ab835511b1 0x387457b40eb90d2 0x74c00588210372))))) (q (q (q (q (w 0x3ac43280051072 0x160028839017a 0x2e1bf8cf1183d 0x3ca002c0c30009) (w 0x16645cf40c38212 0xdb2075c63b0a76 0x14ec25e81c186fa 0x63c63941d381d6)) (q (w 0xff42dc822b049a 0x57c4f98291077e 0x1dc41b180eb097a 0x18e431d853b03a6) (w 0x74e1dc836c82bf 0x112433e424186f6 0x2c22126c6390c76 0x31d4103819b0296))) (q (q (w 0xa4c31d82910516 0xd9c3b88b6307fa 0x14ec547824d06c6 0x2b32075c15f01d6) (w 0x3ac2cd863906ce 0x4ba075c24d02be 0x57e021814b81de 0x81e57a822704dd)) (q (w 0x9361348153179d 0x9962ad8a5f0bad 0x14ba137c40b06d1 0x18e442a42899022) (w 0xb3625c881c853b 0xbb64ac8b7b037d 0x2dec59989f10335 0x28f41b64305840a)))) (q (q (q (w 0xd5621f8c2e8677 0x5a60b4891100c9 0xd5e00283490a51 0x98c1338601099e) (w 0xd6e05e8afe86b3 0x1b321b1c14f1001 0x2bec45b415982b2 0x12aa1bdc53b15a6)) (q (w 0x11e21cdc36d116e 0x6d40cd43a38892 0x21521dfcc75194e 0x2b0a20ac88b1ad6) (w 0x10fe3b68707099e 0x55224cc36118e9 0x1dac56189ab099e 0x10546a8860f0ba2))) (q (q (w 0x514315812500c6 0x66c0f281e301ae 0xefc54885730932 0x178414580810bd2) (w 0x11244e08a610bce 0xe8c38c848112ae 0xee41ee83d90c6e 0x12f42d781e9151e)) (q (w 0xdec1cd80eb06c2 0x19f206bc53b147a 0x55629d84491652 0x5541d184490c05) (w 0x369461b40d781ae 0x59c4208a6e82ab 0x2094024823d0302 0x1428f89bd09f2))))))) (q (q (q (q (q (q (w 0x30a422a85ca83c7 0x26c44ea8d510826 0x29dc049892905b2 0x30dc12e829b03c6) (w 0x24dc28e89ab0a3e 0x359408641e582aa 0x183a1bdc0050226 0xe6e2bd855b070e)) (q (w 0x2da21dfc53d0949 0x34d4424441589ca 0x1db432c840f02be 0x103e002851d0e0e) (w 0x144442483870f41 0x19fc0864499800a 0x2e045d844ab8582 0x307c2508ad48973))) (q (q (w 0x19a40f080da8977 0x5e604a849b02f2 0x78619982031239 0x80e5bd8aeb00b1) (w 0x160a272c2311391 0x14f445d86a107be 0x21442f8ad31206 0x92227fc08d0116)) (q (w 0x94c03d42498b3a 0x1bc036407b8812 0x141e0dc8b3e80db 0x33f2286c0bb01ad) (w 0x17942c581170bb6 0x29b453882911616 0x387432e45298892 0x1e403780768af7)))) (q (q (q (w 0x179201ac429006a 0x11243fe8ae31b06 0x1be31c863b0522 0x5e400e83990ce5) (w 0x1626058801d8cd2 0x1a0fac00503e9 0x143264007800a 0x166e002864e8b33)) (q (w 0x1b622d7c0050d35 0x1437045cb800a 0x176e00286ae8ba3 0xd7a2f0c0050dc5) (w 0x1431f435f800a 0x183e00286428c07 0x31a309c0050ec9 0x140fc40c7800a))) (q (q (w 0x6a600281a883f3 0x353231fc00519ed 0x1469a4643800a 0x193e0028d2c8c9b) (w 0x35f22d6c0050b59 0x14281465d800a 0x199e00286708a07 0x36ca07ac00501e9)) (q (w 0x1414f466f800a 0x113e002844e853f 0x2912338c00514dd 0x1413a4673800a) (w 0x39600280e484eb 0x2952004c0050011 0x1437c467d800a 0x123e002848e8cff))))) (q (q (q (q (w 0x1982331c0050cc5 0x144154661800a 0x43e002810e8d33 0x2cba1e6c0050799) (w 0x14424469b800a 0x1600282e68d43 0xb9e10c8253049d 0x12da351c44915ed)) (q (w 0x2da2038c4f500e2 0x4a40a344f591de 0x1abe0948cd8828f 0x18c235cc0bd12a9) (w 0x51c41946319576 0xd44181823a828f 0x1b5c4e7812f0607 0x1b6628e84f90cb2))) (q (q (w 0x6fa370c0e711cd 0x9a46bb41bf831e 0x1b5c371c78b069e 0x111426146f989f2) (w 0x1c3630185da8e13 0x1e9212fc25f125d 0x1cfc0a9886d0512 0x5141b187c30936)) (q (w 0xa261b383611002 0x20041448157114d 0x315c50f836c8513 0x200439f84790106) (w 0xa241b187c30aa2 0xa240a987a48513 0x23408f41539002 0x25245c88a0a8513)))) (q (q (q (w 0x164410981f886cf 0x8ea109c3ab1972 0x240a12dc25b007e 0x25b2294c0b90a52) (w 0x1c5e1488add0a62 0x1a521d7c3af18a9 0x1cbe0d687198c1e 0xc8c39fc6030c91)) (q (w 0x1b0415c86348e97 0x1d3e01285d88e9b 0x1faa3a8c7e70431 0x55c400476582ae) (w 0x1dc620984e08ed7 0x1ca2364c6c908cd 0x2820dfc20b037e 0xe3c39340a18176))) (q (q (w 0xd441a9811b0536 0x12aa105c6cf0e2a 0x2972393c2e1014e 0x9ec39342a5854a) (w 0x2a2c4c8845c8e4f 0x1e4632686a08ee7 0x19644d5815f161e 0x43a3d3c81b1172)) (q (w 0x2b04697878b0cee 0x4ba087cc830eda 0x59c32382bb09ea 0x2b020b3c51d0cb2) (w 0x1bd420583f30796 0x62419643cb8a3a 0x133433980050d96 0x1a3c2ed4189814a)))))) (q (q (q (q (q (w 0xfd41f98377074e 0x6241b4871513ee 0x3141a9834f04c6 0x57c4b78113014a) (w 0x122424286d70d0a 0x2c32052c4130d6e 0x99c13185810b5a 0x171c10d820a818b)) (q (w 0x3141a881898b92 0xddc47980030d9e 0x12b43478733025e 0x2b841b485db06be) (w 0x1d4c1fa83f31a06 0x121405286f70e3e 0x300a001c4130912 0xfda052c3691266))) (q (q (w 0x1a82062c04706e6 0x441c3832d8c06 0x57c25683f107e6 0xe9e307866a86d3) (w 0x193420784830bb5 0xfc628e865902be 0x30ea205c26b12f5 0x1792242c44701fe)) (q (w 0x1b9a27ac28b0bea 0x11242f245818c1e 0xd9c05182c28beb 0x674162466b834e) (w 0x13242368c4c8ce7 0x1da42388c1e88db 0x19de1f783a088e3 0x227a350c7290431)))) (q (q (q (w 0x1d9442a46b7928e 0x9440ed821e8d97 0xb2c0a9424f849e 0x33b4058844701fe) (w 0x1dac45342cb88b6 0x1ca600d88fa8e3f 0x111c33a849b11f9 0x1ccc26e8bbe8e67)) (q (w 0xb2e4e382cb088e 0x1c8c2cc81a51311 0x36244fa8d450aaa 0x1d8c24084a1019a) (w 0x1d6427c86bd09e2 0x7c458a821909fa 0x2dfc49d818303d6 0x38c05a846b04f6))) (q (q (w 0x8f2066c219011a 0x1bd44e783f500f6 0x66c019851d09f2 0x6740db80d506de) (w 0x247c650878116ae 0x5140668067073e 0x2d470b821901a2 0x125425084fb006e)) (q (w 0x1445c5849f0aa2 0xce251815d011a 0x1bd41fb83ab0501 0x2c6c23f836f0a3a) (w 0x14427d80331206 0x128c05a815d006e 0xce165882f011a 0x50203dcb151275))))) (q (q (q (q (w 0x128c05a81450066 0x33605a8c968067 0x240c58d8d331141 0x119403340d581c6) (w 0x33402880d51276 0x38c01987d5064e 0x57470b821901a2 0x51409e84a3016a)) (q (w 0x100a019c4a3016a 0x45401940cd913a 0x3460a283fe8067 0x266c0a28c2b019d) (w 0x1aa019c03301a2 0x1ae06d80d90032 0x54a067c0330859 0xd1c15880a30c72))) (q (q (w 0x204450f899a81a3 0x34406ac7eb029e 0x209c69e821881a3 0x456129834b04ba) (w 0xb7431c863b119d 0xc240f48115069a 0x1b3c35e865b01a2 0x35413d84f109f2)) (q (w 0x15b450e40d18066 0x8b206ac42b1022 0x179404d80850bf6 0x18e421e8479010e) (w 0x51402688110ada 0x136067842b0596 0x13406a80d100cd 0x19a40bc894a809b)))) (q (q (q (w 0x3e424d81450162 0xcc026809b82c6 0x27ec4c98800809b 0x3102067cc250de2) (w 0xdb2068c3df07c6 0x116c0a280d1143a 0x1341c9808d19da 0x238a06ac46f0066)) (q (w 0x1e8208ac669011a 0x148c16588f70812 0x4f6019804d06de 0x28642b48d3905a5) (w 0xf8c1f0813d0a5a 0x35423c85530aa2 0x116c6768145016e 0xe04019804d0596))) (q (q (w 0x23406840d58726 0x11ac07180d0827b 0x14ec2178c7b03d2 0x14b436581451432) (w 0x10241b780670f42 0xe4c1c088f70a46 0xcc0268ced08b6 0xf8421740d18596)) (q (w 0x1341c980d501a2 0x51409e847e81a3 0x2c4676855108b6 0xcc0268ced01a2) (w 0x4f621e847481ab 0x11f20a7c2670c91 0x33b406880d50162 0x1aa026c033009a))))))))) (q (q (q (q (q (q (q (q (w 0x1cb43198b5f0112 0x1b1c2d385e90e3e 0x13c43a487630b86 0x13cc4788a770aea) (w 0x33b404f897b028a 0x1ae35b815708b6 0x25ec44e8a1f19d9 0x26a04fc04d0066)) (q (w 0x27c02684290066 0x26e2a68a9e809b 0x126c04fc52f10da 0x5140b1897b01f2) (w 0x13a443689de81a3 0x1340a2852f0136 0x30f409f40d58066 0xb544b489d482a7))) (q (q (w 0x5e6029821882c7 0x58c5a8893d183a 0x1b04473827303d2 0x19fa0b1c4f10d9e) (w 0x25241e8838b08aa 0xd241a385c90b8a 0x17c1f5890102c6 0x54c44d84f10e92)) (q (w 0x13cc068815701e2 0x74c0df41538d6e 0x14c574806b0806 0x19ac4a482190a2e) (w 0x1fcc30b806714ee 0x13f435e8aa302a6 0x1b2c02680d109f2 0x1adc27982cb11ee)))) (q (q (q (w 0xe8a035c03301aa 0x19c16a81a7104e 0x2c404a8d9901b6 0x1ca206dc219028a) (w 0x35422d806b06c2 0xcc02680d1028a 0x2c2c2998b4280d7 0x35627e8aa30a5a)) (q (w 0x3541dc8a6b1389 0x12541b68b5706de 0x13cc27e8aa3093e 0xcc035849b0d6e) (w 0x7a429884bc81ab 0xdc1b786a70ac2 0x13f455188f9174e 0x36bc5264153834e))) (q (q (w 0x69c0a9852d1b46 0x13e44e780d500ce 0x1adc36581450432 0x127c24a836d0062) (w 0x126c22d804d01a2 0x18f206ac03300d6 0x102c5be819b0672 0x1cc03b80cb0032)) (q (w 0xc40a280d500a6 0x34424f849506da 0x1ac24d845b009a 0x12cc40040738066) (w 0x1474264872d0e16 0x10cc04a808d023e 0x23dc1b6803100e6 0x125424f845b0d96))))) (q (q (q (q (w 0xb2c0a2806b0936 0x1ae019804d01a2 0x81c0c8818f0679 0xc42118b7d00a6) (w 0x27a039c36109de 0x19d431c80730ada 0x514068806b19da 0xd8a035c04d0066)) (q (w 0x1ce676899b0c72 0xe6447d409f8066 0x31ac1b08c4b173e 0x51424d852f0c72) (w 0x27c035804d0596 0x1782068c63d0197 0x17b42f580d58ca2 0x19c13d857d0ba6))) (q (q (w 0x2d0c1b78371175e 0x237429985a90b56 0x152427e8aa30aea 0xe0408a847682a7) (w 0x5145b183610162 0x164208ac97b08b6 0x54e29983ab02a6 0x115c246835f0e05)) (q (w 0x103420889490c22 0x31642e1889b0696 0x14b408a85a7161a 0x14fc060857502a6) (w 0x1d8c3a484f311ee 0x146c3ab873909e2 0x1b2c06885230d6e 0xcc035809f0196)))) (q (q (q (w 0xa244fa41158596 0x1cb401880b1012a 0x34408a849f0aa2 0x514065845b12f6) (w 0x32e04f806b0066 0x32c068c0b11205 0x365a035c06b013e 0x287c23c836d011a)) (q (w 0x36a04fc0b1012a 0xf6448684f90d7a 0x315c1b68381013e 0x2c404a8a1f08fa) (w 0x25ec36586b70942 0x1ac31d8ced08b6 0x1c7a035c033028a 0x32e019886d0e5a))) (q (q (w 0xe842c884511749 0x146c38587390266 0xeac1f485a70a3a 0x155458d852d078a) (w 0x36e29188f701c6 0x19c4e8805d03b9 0xc840a2822f1276 0x1c2c28a8ae480bb)) (q (w 0x45628e8bd10dea 0x8644e8893b00cd 0x1741f483a5022a 0x11fc291836f01b6) (w 0x1d5419086cb11ee 0x126c071808d0116 0xc404f811f024e 0x514213836d0196)))))) (q (q (q (q (q (w 0x2c402680330596 0x17604a806b143e 0x1744bd849b0039 0x760588033028a) (w 0x18c297814909d1 0x7422d849b17ba 0x1ac0268033028a 0xbd42b382a8803b)) (q (w 0x74039404d816e 0xcbc08e401d8066 0xde41b64033813a 0xbc1998c9280bb) (w 0x116c676801d028a 0x76c447402f92f6 0x47c0cd801915b6 0x3f405880950066))) (q (q (w 0x116c676801d028a 0xd52019c02f12f6 0x641b6819b050e 0x3f4058809518ae) (w 0xcc018855111f6 0x33b422d897b005e 0x21b2017c01d028a 0x14bc06c80970036)) (q (w 0x2044046808f0106 0x5140588a1f08f2 0xbc24d8639003a 0xcc2c480f88067) (w 0x1cc01781450936 0x760a2801d134e 0xbe12e867109f1 0xce23e87d908fd)))) (q (q (q (w 0x1ae02a80890281 0x1ce31a8be1027d 0x1c544ce8ae107e1 0xfc431a409789e2) (w 0x196437a84cd06d2 0x104c28e84871582 0x22b440a8883132a 0x11c063409d803a)) (q (w 0x3660518ad28197 0x1d2430385ad0b85 0x1444241848709e2 0x209c2ac853481b7) (w 0x197426686010e1e 0x194436f85d10e4a 0x2edc16040f9831a 0x18440e680f904ee))) (q (q (w 0x1d8c456881501b6 0x1af428d875709e2 0x120c243848109f2 0x170430840db842a) (w 0x4542f68356822b 0x29a45b480db1582 0xad445688150906 0x181427887630d9e)) (q (w 0x3c00885f881b7 0xa401588f4801f 0x4ce0ff8218822b 0x86209fcb330431) (w 0xbdc10c415396f6 0x63e1928aee82c7 0x8620c8c32506a1 0x2b410c41b7860a))))) (q (q (q (q (w 0x7365f58218815b 0x28220e9c9191115 0x3b409841db868a 0x6bc34a860f0086) (w 0x9ec66782c505be 0x177a076c4f90d7a 0x1c1a098c7ff14ee 0x60411f41af8836)) (q (w 0x93c52e41dd8306 0x210414f884a83d7 0x293c42341ff908a 0xaaa103c8f5179e) (w 0x362445a422d9a82 0x6e415281ea845f 0x93e175815883d7 0x7aa140c0a301ad))) (q (q (w 0x4bc144c0a3006e 0xa9628e86590c6a 0xb2e24080b70f3d 0x218441b8b0f07e1) (w 0x14744d58ae110ae 0xb7e326849885a7 0x22d442588c7081e 0xbde28e865902be)) (q (w 0x1c32169c2d310a9 0x147432c815f1082 0x114400386fe860b 0x33e2003c9930a32) (w 0x9d2184c99d03aa 0x2a419281c503ee 0x1dcc3be846b104e 0x20ec6d2899d19f2)))) (q (q (q (w 0x21444bf88871106 0x1af4094887d1016 0xb2c6e5433989f2 0x1bf419289648597) (w 0x32630185990192 0xa9219ecc670f2d 0x196437a821906d2 0x265428e8deb1582)) (q (w 0x214443088550826 0xd1e4298857100e 0x8621a4c0f10549 0x3c41a4834b93de) (w 0x23a41448ad88693 0xd3605e81ea8513 0xd3401b80bd0af5 0xd7e20983558372))) (q (q (w 0x177a1a5c0f10696 0x6e444382cb0fbe 0x11417583a68597 0xbc61b899d0082) (w 0x202c44382cb0432 0xd2e15a834b10fa 0xd8e4f782a50431 0xd2e078834b10f6)) (q (w 0x86405b81b91841 0x104c4ca8deb181a 0xd2c43c88971116 0x9dc1ac40b7868e) (w 0x1df41698b69096e 0x20dc56588550906 0x201c5b6885110c2 0x1934324434790ae))))))) (q (q (q (q (q (q (w 0xc8c01282670697 0x19f467c899d064a 0x212c13d86c10c52 0xe2e07888b51032) (w 0x25e04b8487081d 0xe4e0bb8bdd013d 0x16b458685470759 0x10cc3d088d90a02)) (q (w 0x98c23e847906de 0x1d243ab80470146 0x121c241897d0dea 0x33e44ce8ac10902) (w 0x265428e84f10a36 0x1e421ccc38b0826 0x9a448781690072 0x2f7439683930f26))) (q (q (w 0x34144448481090e 0x1dcc2ef84ab0f66 0x20ec6d2827b0e4e 0xe6443e880b110e) (w 0x5a605b834701e2 0x10c1ccc26704e9 0xc940548cf90efa 0x229413d87730956)) (q (w 0x20fc4ea880f1136 0xd1c078816910f6 0x13241c94169816e 0x30341508795068f) (w 0x1b5c1348ac10902 0x1df4209899505ba 0x225c445883d09f2 0x4a405b816910f2)))) (q (q (q (w 0x5a631c8862816f 0x18e444442a1816e 0x2dc15083490727 0x22e41cc877c8543) (w 0xe66192884d1036 0x18e41cc893b1099 0xe2c67c8043008e 0x2dc150816901e2)) (q (w 0x2262150c0b70726 0x2dc15083998c72 0x9a420e83fa816f 0x24fc6e680088543) (w 0x117c01b84710f5e 0x1964336880710ae 0x2627c86d70a3a 0xbc10c805303d5))) (q (q (w 0x3bc00480a30256 0xa843c7880710ae 0x4ba004c86109e2 0x1964004863503aa) (w 0x932004c8550a3a 0x215c3c783cd150a 0x167450141d5900e 0x347c0298541073f)) (q (w 0xd458a43ad8b62 0xdc49f863902fa 0xeb410c802f186e 0x13e436b8a9b03aa) (w 0x214c004880710ae 0x14c1a64009816e 0x5f662385de806b 0x7560048309016d))))) (q (q (q (q (w 0x36b4449844d0481 0x106c0f984050806 0xba45778abf0812 0x30dc12e8deb006e) (w 0xc8c01a8219005e 0xa8454d8795064a 0x13e427886d7139e 0x2415a80b70aaa)) (q (w 0x222c44b888d101a 0x7541cc400983aa 0x177c42a40098012 0xc2401ac8611596) (w 0x2405b8c1f0902 0x906623803483ab 0x5f21d6c121183d 0x225c445883d05ba))) (q (q (w 0x75600480b703aa 0x38660f837f01c1 0x864126839d0f1d 0x20dc5658929079b) (w 0x2dc00481d51362 0x33e401b800a87bf 0x2e0ea80b707be 0x864126839d0f29)) (q (w 0x225c41e82dd1252 0x2dc00481d50016 0x25c4ce4009803a 0x104c10585c88017) (w 0x2de0f58218812f 0x756443834910c1 0x2b0434286f506d1 0xd8c27c851d132a)))) (q (q (q (w 0x215c40388550826 0x190c0c6420b8692 0x24dc17282e9064a 0xa9410c8c37073b) (w 0x202c428897f19f2 0x4a40ea820b10fa 0x265424087fc83ab 0x7560ea888b10f2)) (q (w 0x12dc241829706b1 0x2654169877d16d2 0x20dc430880710ae 0xbda105cacb10aa) (w 0x272152c8190502 0x292c21983051326 0xa9458780d708f2 0x20d4614848108aa))) (q (q (w 0x33e402380f1132a 0x13c438a899d0146 0x53a04ec51d0e16 0x2f3c32683250646) (w 0x226c4ea883f16d2 0x10c39c809d101e 0x82c67c899d0a36 0x198204ec00903aa)) (q (w 0x2a5c38588831b72 0x1474126800d0502 0x21f467c899d106a 0x121c24188511016) (w 0x21ec0aa8da50bbe 0x4a404e897f110e 0x1ab204ec00903aa 0xc9c23e8d7b06de)))))) (q (q (q (q (q (w 0x120424384830146 0x2b0421c8b690dea 0xb74429851d132a 0x225c445883d1586) (w 0x240ea809d10f2 0xd8c0788168813b 0x2741cc809d0726 0xaac0548718829f)) (q (w 0x98c13381d1096e 0x2b2c3be845d1252 0x1b5c42b8861106e 0x13e4342815f0d7a) (w 0x74628d87391496 0x11c00386391191 0x292c0e880f119f2 0x1c2c27c868502be))) (q (q (w 0x1e28d87390a3a 0xe4a0e8c3990139 0x3ac0a781d1000e 0x1e0048555013a) (w 0x366a04ec53b15a9 0x3ae01b80a303d6 0x2600380091241 0x9020a7c1f315dd)) (q (w 0x20dc5658929079a 0x746004800710c2 0x7460e88309000d 0x28c3ca80530ed1) (w 0x24a421c824d0432 0x214c44b883d05ba 0x74003800903a2 0x263be884c800f)))) (q (q (q (w 0x7ec0e8c5990d3d 0x1c8c51b82aa83ab 0x28c4f541eb8d2e 0x5b60b688288417) (w 0x37ac120c3550431 0x214442a841310c2 0x175421b81ea854b 0x2c3430380f9052e)) (q (w 0x1d5c13182670b5a 0x121c24187490d7a 0x146c560877d16d2 0x24a401a84f109f2) (w 0x104c430880710ae 0xa94565883710aa 0x162c00384a90aaa 0xe7c68f40f990a2))) (q (q (w 0x7ae01b80490432 0x13c4152c749012d 0xbde40c8555064a 0x16b42e580e71735) (w 0x46c1c7845507aa 0x28944d585c91852 0x1b3c36986d5128a 0x12a417b8a9b0e3a)) (q (w 0xbde20988b50b16 0xbdc12e835f0431 0x6e412484c485ef 0x132407182531a3e) (w 0x2b041b1897d0432 0xbdc20989951bd6 0x2da2124c0f9000e 0x1d5c0ed8d4b0646))))) (q (q (q (q (w 0x97413182670cb6 0x9ec33e84f90a36 0xbde45a88191096 0x1b9c43988050d0d) (w 0x10c02383770bb2 0xc8c2e583cb0d5a 0x18343038b690396 0x99c2d68b0d0a8e)) (q (w 0x1b3c3a486f504c6 0x121c241897d0992 0x37ac56084f10a3a 0x92417b8413132a) (w 0x1c2c584a90aaa 0xe74017424981f2 0x3fc0b64305986e 0x28c3e884b909ce))) (q (q (w 0x209c6678161033a 0x3fe13d86b3128a 0x5b62eb8433177d 0x14d415586b50eae) (w 0x1924273868d0d26 0x98c13383231a0a 0x3fc367835308ba 0xb2c41d8da504f6)) (q (w 0x202c44383050432 0x162c2aa824910fa 0x37aa07fc0f9000e 0x3fc31e42498826) (w 0xc2668f821881ff 0x175c0f58531005e 0x236c2738433098a 0x38c18088a70faa)))) (q (q (q (w 0x203c54d8363064e 0x7ae27886cf1136 0xc9419182670459 0x24a422e867d06ab) (w 0x7ac41f89d504f6 0x146c36786bd0eae 0x229443d84f109f2 0x3e407f880f1136)) (q (w 0xd9207cc0070aaa 0x14ec57d88b7147a 0x3e607c863d000e 0x99c021804704e9) (w 0x3fe33e845f04c6 0x64636781910549 0x217a0f5c0e311fd 0xa9629d80d7010e))) (q (q (w 0x3e41de82591779 0x9664d880f9800e 0xd8a1afc4db10c5 0x21441af84c501c6) (w 0x28c175826086bf 0x2ebc23e80e71336 0x241c1be8063162a 0x1c42c84dd09b6)) (q (w 0x3e412c835f177a 0x15b47064259800e 0x1c07c82590776 0x98616a8bce84b3) (w 0xbde44382f710c1 0x27aa0b4c16901f1 0xd7e05188950936 0x3e401082dd0562)))))))) (q (q (q (q (q (q (w 0x96417b8169000e 0x1a0b4c5550b16 0x3e40708169054a 0x3b602380ec81f3) (w 0x215207cc01d01f1 0x1f520b4c85109ee 0x9661b180e71852 0x1f444708d05021d)) (q (w 0x96443e880b10f6 0x5a409484f10e2a 0x2a2c42642598992 0x2da432d8d5b01ce) (w 0xbde26f8b1509f2 0x1f843e880ed0f95 0x371c22f836b0a02 0x11f423a80a30866))) (q (q (w 0x13f43ac851d0cb2 0x3b41be82f681db 0x1c5408c812d0902 0x9640b484f10d9e) (w 0x96626480070aaa 0x1c544448c29114d 0x1c12c84e709e2 0x139c45342598992)) (q (w 0x4a412c845b02ae 0x11cc70e4157800e 0x1f8413d816084b3 0x21320b0c8611096) (w 0x3ac18642f788ba 0x23cc4a28587096a 0x39c1938a9b0d9e 0x248c11d40eb90c2)))) (q (q (q (w 0x366c024825d0322 0x20644438861114a 0x92442a430d8432 0x97436c424990a2) (w 0x202c18243638092 0xd8e1b1830590fa 0x9221b5cae5005d 0x347c10c830d06c6)) (q (w 0x92607c85410aaa 0x354407f84810415 0x206444388611096 0xca461a420b916a) (w 0xf1c1e0430d8cba 0xc343e685cb1366 0x2c3c3be845d08aa 0x215441b8b6d02d2))) (q (q (w 0x12a442b880710a2 0xd8e27887150d9e 0x3b41b78bc511b1 0x120428e86f50aaa) (w 0x2fe435640ed932a 0x1524586437787aa 0x42c2e5438f8a8e 0x30a422a84a901da)) (q (w 0x1d241c789950e2a 0x2c3c614837709e2 0x1d2438a8541000e 0x3e428e86f509e2) (w 0xd4c13d835481db 0x369441d81551a5e 0x1b3c076887d1016 0x155427e865509e2))))) (q (q (q (q (w 0xd561aa845c81db 0x2754494877d04f6 0x3b4407889b107e 0x1b3c32a820b06c6) (w 0x155412484f109fa 0x740ab80f9000e 0x55e1ad800681db 0x3e4105c54115a9)) (q (w 0x139c54c40ed81da 0x1c07587e10c7a 0x3e409484f301da 0xc9c3a681ca81d7) (w 0x72e27886cf01ce 0x354407f848101b1 0x22d40768007110e 0x218409484f31032))) (q (q (w 0x1c2206cc0eb1096 0x1db431a84c901c6 0x11142408af70146 0x36400380eb983e) (w 0x3b409484f3114a 0x92607686b881b3 0x37321adc0a90225 0x1c01a8481133e)) (q (w 0x177a1b1c24901da 0x10e40518ad30902 0x1c1b180ab05ba 0xd8e12480d901da) (w 0x12942cc8531075d 0x2a439c8323031a 0x146c5b4826304ce 0x20fc4ea867d01fe)))) (q (q (q (w 0x2154407889b10f6 0x3e400383631142 0xd8e00e824901da 0x1c21bbc1811c1d) (w 0x120416e8af70146 0xd8c60f80ab088a 0x1c07680d90492 0x117c065863480e3)) (q (w 0x2ac054859a8157 0x366024802e8197 0x3b645a8819110e 0x215c4038dc3005d) (w 0x18e403842498252 0xe4e024888886c7 0xe4c097825d0605 0x347c10c824906c6))) (q (q (w 0x13e43678659139e 0x3e42a084f10a3a 0x136448383648493 0x262c167430389ae) (w 0x2f41488a57055a 0xd8c18186db0e12 0x1c124807101f2 0x21420abc157003a)) (q (w 0x117c31a880701ea 0x58207ac10b0562 0x3d2124cb1505ee 0x8446782dd06be) (w 0x1b3c32d83630492 0x1c25484f109f2 0x2b4a07ac15700e2 0x92605188950936)))))) (q (q (q (q (w 0x10e2156c36310c5 0x8446782dd0492 0x1c07a8363055a 0x82c07ac15700e2) (w 0x1a2c4a1415781f2 0xab616e88ce8493 0x55c60f83030491 0x7407a8071000e)) (q (w 0x21446dd8854800f 0x2abc445407190a6 0x55e2c9852a81eb 0x2a124c3270dc1) (w 0x34140c187d30fae 0x584545846b0396 0xad435780710232 0x147438584f10d9e))) (q (q (w 0x3582005c4f90cb6 0x25c42be84b7041e 0x367c169877d08ba 0x218442e8acb10b6) (w 0x214c42b880710a2 0x2a8c27886cf056a 0x1c28d873909fa 0x21e2005c00b0216)) (q (w 0x197413740718672 0xca40c686510ba2 0x9be12582188217 0x38c0738be70989) (w 0x39c2c687d48563 0x17b41ac42cf81c6 0x1df422e8dbf0906 0xb4e41b8acb006a)))) (w 0x13c436787630002 0x201c430885510a6 0xc00710ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,614085967375065184477615751199),(1,163352485807477868378934013755221728239630),(2,247617327592064447122667290630),(3,136354945515551),(4,1135007169776058400),(5,337598992448247219886595064587536698703903),(7,517972787932028935),(10,52177229451551811489398441050619756571),(14,33),(15,1139531115805270173),(16,15100985398),(22,16711598134),(23,3689560502618242146318),(25,113812742258830),(26,74961665795221622866001952),(30,355817357991657489),(38,9187518998980817264755),(45,8486430116046624252048),(46,116562125750471),(48,130872677081337733121826838),(49,1277980),(50,1585320401322639377),(51,12214255649),(53,950373332574011551),(54,68007981018575742337949837),(55,15100993650),(56,41210814492983770222041689563295121439),(57,7969407821038171185178),(61,76169189527141825707958298),(63,102816619053134),(72,12550791327),(73,12215115830),(75,68462706006793751885177676274103238688),(76,64382089098023535004270728),(77,123709555335369),(78,1117021915707990130),(79,66498889973052344076804241),(80,15503941791),(82,1282428977981034861928598644399261375155879942),(85,123615579906890551083130902),(86,1058472918575366190),(91,1040432129304018990),(97,1058466321506164911),(98,12322888955435275247623),(99,15089702383366206349318),(100,6490670684883363956996053751906310),(101,1012658830597341971164761939978),(102,954876934013198478),(103,5111558441514758478453476220780603),(104,126457662873714),(105,136354609979506),(106,247613398103517349159771635746),(107,129208119640178),(108,3689704624953277808671),(109,4746383463504526401792493467656224),(110,9150517408498885935224),(111,1121525514999652527),(112,129208120254671),(114,1012721392360838498943123038222),(117,69823546688956921161187359),(118,9150512868057027969055),(121,1058448729051619482),(122,70730425570698803507068954),(124,1117021915707818015),(127,247611886318976961277103169558),(133,3925067284006751415210772587647460635234795549),(134,1288047087694594070),(135,2028481148540296019733353320390682),(136,6125901788082387373775800200724527),(137,1288047087694561294),(138,58830448975883),(139,16711606386),(140,792356586808438597562869219360),(141,1585320401054588960),(144,119309226369078),(145,139100435513398),(150,1585320401323098144),(151,1288047087694594062),(152,74960116142571912452898846),(153,102815948431406),(154,104581381609640746623402010),(155,127005942538415),(156,12349530278),(157,8486511180284925698087),(158,118761551609970),(159,842268248410013742),(163,554663030772336848386302378015),(165,10551947455322220773387),(166,1116995523670302840),(167,3367558182780851589346452151154772564425146402),(168,120408805466226),(169,1058448728111824942),(170,9150512902143968927776),(171,579425459663894030720105799722),(172,1441184320109912089),(173,76170997623369657875005612),(174,123155772473377),(175,10551947481160811274251),(176,777501304935043455967577399327),(177,1121523314097201198),(178,614087780985137544553192095774),(179,56523849355593576647745559),(180,8265069188805873319968),(182,111833755868120268638273586),(188,113809185431598),(190,8523328073703642038304),(195,199018853261347),(196,560846487607654415443412557146536387297312),(197,13578425000093626638381),(198,14905419600110310195234),(199,3367551376800415157656411500290138221190660130),(200,8356649893145104130272396304465952),(201,202317388062737),(202,1135036313881764015),(203,1013429216861216791),(204,76470387698645734992904222),(205,12081004712),(212,31133529438104465258635274),(214,10846928735012546469894),(215,53332220125216),(216,411078048925814595148352666896638757109794),(219,1058448727105191982),(221,127243907139973097386860582),(222,123705461252246),(223,70730646787499311108546702),(224,127007821758663),(229,265742616732360733),(230,11806974655894640771104),(232,164379270135814),(233,8265123232001669980187),(234,32038231518424479794544646),(235,76473229046743719797670030),(236,1008919578443186230),(237,6368961373795883984928796530057262),(238,166029410197518),(239,8671010159969080557682),(240,129205167038621),(241,6714970653592272502815),(242,1117005969499742240),(245,5718760911266417819680),(250,32342455257719094366240774),(252,2140029502325308604422),(253,10994736874783114616842),(254,10994736881380184383498),(255,614087779435304764047528214560),(257,581897712522198554209873543283),(259,614088988361052308435596820512),(261,1117021365952176243),(265,7342497225312352008643822783381510),(267,8265123215508995792923),(268,1425454),(270,282280554242631612774928891936),(271,98967926169768),(272,842273745968218226),(274,130307833036987),(276,9187487455640946991200),(277,1135036313881682090),(278,421967084667289578646179748031015021772834),(279,206724829847640),(284,1139539913039536242),(288,69822218027968962157199392),(290,3549773284930045095102916887576602),(291,792729752825061391),(292,32438411845661),(293,792729752825872427),(294,3758350353),(295,1441218405171699737),(299,25841274978329),(300,116011832893606),(301,1360130521329647633),(303,9298212978622352441358),(304,12415533088),(306,7505377983706775189520537713655858),(311,792724803412148267),(312,12148154512),(314,136122750940485778154724214206602305159174),(318,1378133375638200343),(319,1116992773346951200),(320,129208119345175),(321,3154427918),(322,12349530293),(324,4685689757391997989963503994396698),(325,12148170866),(327,139102919499930),(328,12282388594),(329,12550824050),(332,112443752355270242096283730),(334,139100703948858),(335,36574212364917082023460896),(336,1855549573439946769),(338,129208120205426),(339,1135011021960126620),(340,75264192533139554221342835),(341,767611684168065468537604784168),(342,138555108565047),(343,139100435972153),(344,626472621359802223491958431771),(357,614088082552514174498726592544),(358,995415927863992470),(359,4126130632636845968780883073984488857063907355),(361,2305112768546397407355807678136475434323106026459488337952),(367,1193225997186932651774779505996663598293901322),(369,1441184319908610073),(371,91268994965550),(374,8671005645374336917646),(376,3579064710501329395744),(379,11807051214343889190944),(380,65893320177534707198853134),(381,1139531114798792861),(386,62264144173532449891155999),(387,71952335094390630085134960507564015639),(388,1117019716348993582),(390,247617327739620400158852005917),(395,66524480462880),(406,247617327739705974598079168518),(413,1139534964230520946),(414,8265123215512217296912),(415,138551150198940),(416,53330005327897),(419,8523368625895256498269),(420,69822218000946813294870559),(421,2028377149487147582856308617043978),(422,127005875363982),(426,29233489526837445885728162901104313353148679077920),(427,247617327702780955207162798114),(428,2028481148238950130156719084806178),(429,10551785325735635435527),(435,13208544363247510683686),(436,30512035821975053840924863109280808301809214152731),(437,4543769830270419407601442071248927),(438,14228750536),(442,1468216364308684806),(443,166029410254883),(445,1002817873374779577945752330262),(453,5030488228151931893005810797903903),(454,4125801216374089959042716460785138797541392418),(455,202316918300751),(456,486447589735653418),(457,1135020358949396495),(458,1072111387911765720222245584913),(459,1058472916629209118),(461,113652235457531251960594505),(464,1558295504352788506),(465,14496743538),(467,1992401495543645290502),(470,1040445325590814774),(471,13355924648407215857675),(473,2211005499581924213504224828604426),(474,824246153520562329),(479,128658297282674),(481,100615985537169),(484,1630361895557537869),(485,436892599731879950),(489,53332421509149),(491,113813212414094),(505,1504246261309063182),(508,128657558978714),(509,15200662105623265411104),(512,936862535235256395),(515,113813011087375),(522,6751778579393078878234),(528,69823841746828046554751146),(530,9150404802557564420126),(536,1053962173465305238),(540,2176968032515577339926),(543,8043708210992822616093),(544,120410819158130),(545,120410819068061),(546,14698569842),(548,1728626),(549,130872971697813208642543630),(551,3689785713937504026653),(556,10671595673),(557,123155906789409),(558,1441218405239021600),(559,17594266599438),(560,128108541051030),(561,14508844000472858901004302),(563,517973337956999210),(564,2066251526631850164238),(565,517946396431958042),(566,623995532539942390578665390173),(568,127007485796494),(578,129207314800797),(583,36271464338120168576712728),(587,3579082729847909646368),(588,960673812940915499691307376719),(590,16711803081),(594,15168397426),(595,9150593919656718098464),(600,1585320401054203921),(603,30790016974870),(605,127008761307289),(606,129207784546474),(608,103916399558813),(624,542281209391555010140188172302),(625,1013397337870049326),(626,1035928531555762223),(629,91283197593862222844780561),(630,1139531116141191322),(632,413),(634,136903292002418),(636,432),(638,420),(639,1035948321221492850),(640,203417369329699),(641,30226724568569435916591133),(642,16711630906),(643,1040432130981879922),(644,11807033199947459985440),(645,69519064483545852848431127),(646,129208119713906),(649,139100771557490),(653,416),(654,428),(655,424),(656,269902968788146322503121567778),(658,8634058098081557733406),(659,1053962173465280527),(660,126456119418994),(666,194620672491619),(667,194621209362531),(668,194621209395299),(669,129208120270962),(670,15705358563),(671,15436898419),(672,15705333875),(673,9150404802556692004894),(679,76171477175660780352585842),(680,14564294809),(683,1360145915297783822),(690,75264229494205337832972438),(693,115462412746905),(695,1504255607157866510),(702,13208413748962376736809),(703,76473265944736565080514675),(704,179772432924678),(705,1058466322915647630),(713,69521277926230652866912298),(716,222653386407942),(717,224852409663494),(726,4021867640762111950892),(727,7464226347673656477517067024203848),(729,1058458625931321514),(730,13429720619805338624043),(731,247724369865023502),(732,138554371571884),(741,30226576990133590396829724),(744,1824012830304206920),(748,262473513392659557448776220682),(749,1747451636638908488),(750,136355885244595),(751,544988887131815968),(752,1837523629186318408),(753,1040445325121413270),(754,134154512908402),(755,124258908258418),(759,113652751966364216383176756),(760,112443752355270242096021554),(761,136905641074802),(762,16376021106),(763,139102516559986),(764,517972787932479526),(767,1117027409843110003),(768,247606446115881701997610811420),(769,213857293385734),(777,14942272545964605792262),(779,126456119107681),(781,126457663119534),(782,4243233067197262110767),(784,100957333674368742474727496),(785,1121523315976560825),(787,1040451924539949206),(788,32438948806682),(791,1139532214310420634),(792,8670987630975357657242),(794,17594266632214),(799,50180385232885341968731617219062284294),(800,123159127916625),(801,1823983689890258959),(802,1139513522008596634),(803,3288653839),(804,14315123789751604543522),(805,12765628834200420999194),(806,14351814606019314769930),(807,14351832620417824284678),(808,15089887040847405711394),(809,1135033558055452728),(810,3449143),(811,468418345470132256),(812,3514655),(813,3547451),(814,15052993577442286829597),(815,3186959),(816,23575750736071234615853062),(817,1837523629186359375),(818,14315123789751940145186),(819,4206118886174890213382),(823,14942272559708702466054),(824,1072086298937728802744458010638),(825,1396207697397170198),(827,104575441073425443669098511),(828,986402128183607439),(829,3481959),(830,247611886318976968973818789919),(832,16711885004),(833,11031603344631304355874),(834,3547423),(835,14499591230488700059682),(836,14647165183078376472610),(837,1013430327245922507),(838,3187043),(839,3187015),(840,136351656902713),(844,30226724537062931430776866),(845,123314123386406114666217497),(846,1139535512979595432),(848,1053944578527313966),(849,127007485771890),(851,463901001343385614),(853,120406859235442),(857,3383607),(861,13208413755560050876454),(862,3547447),(863,103366643785774),(865,7464223872398003729398358012690466),(866,13208332681418425950255),(867,1693419988130259000),(868,4243233078741328805926),(869,1008908581716049953),(870,1441184320109936669),(875,3547457),(876,2176931999320511864846),(878,120960977666162),(881,11807033199946923212832),(882,126457998663854),(884,1053945129088696474),(885,95667175751712),(886,8117414171977224265882),(887,96768433111086),(889,3481935),(890,3514703),(892,1116992772810178592),(896,819742001720664094),(898,3383643),(899,53332220182560),(900,120960977158258),(901,3514715),(905,14161477815),(907,886441239605377300228549173318),(909,103366643630194),(912,14497234967),(917,1269849),(918,139103053611165),(919,16322195845417702990626822),(923,32438814507037),(924,3416427),(925,30226244894692669781499910),(926,3481963),(927,30225064149929771279663110),(931,123155504037921),(933,247606446152739159148584845318),(935,262473513392659557448776220687),(936,87421443252270),(938,15503843483),(939,3416435),(940,3449203),(944,9150296712870456139806),(947,9298276030116244635762),(948,127007485771918),(950,53332488683552),(951,579423646275164641214352588842),(952,66196436693304502038814734),(954,66527433523256),(955,1441182120482701337),(956,86446239720617418101612558),(957,10604478497),(958,66524144861216),(959,481918149437308975),(960,1035928531287408799),(963,108207347195519275251580986),(965,4026925088),(973,26391433527334),(976,481935193277063238),(979,583966414772609378673503750622413647503383),(981,1657381842778980369),(986,8043600154838469697559),(988,1139531116342476954),(991,12415524896),(995,8523350638987691802726),(996,7261682063565781206096727329161263),(1006,463901001410535438),(1011,96217938993297),(1025,986407079543119986),(1039,1121523315976560841),(1041,8707921672962383143112),(1042,355810211233259542),(1043,11437499272096421175334),(1046,103366643654770),(1048,18438295717155610491609113),(1050,436899196801646618),(1057,9335038906177552965786),(1068,123709890977992),(1071,124259512238194),(1078,123709890822301),(1087,1121523314701451409),(1090,106393515609144217955926048),(1098,1013393482733314071),(1102,116562259992721),(1105,1139534415481421978),(1109,1067469673812541582),(1111,1058466322848104590),(1112,1040455772629549103),(1113,10671595665),(1119,573055446647536724749984978595671617896482),(1125,74961887160650264221007992),(1126,17594266632206),(1128,120411020378226),(1129,9150643509288452178040),(1130,1639370194860736556),(1131,32989040082969),(1132,1504255607157899334),(1133,1139531116342124698),(1134,196819561537571),(1135,136904701501644),(1137,76470461755878696518033545),(1138,136349106503729),(1139,32989308600346),(1142,1360112928807968785),(1144,136354878382177),(1145,3383583),(1146,58830449360938),(1148,1058459725644046478),(1150,14497235097),(1151,2213875027614258954266),(1152,1117019166458323040),(1153,126457662849138),(1154,252227419736555537),(1156,708176663915671796788658708502),(1157,711647909720096798),(1158,932357836364963985),(1162,9150512885652569948192),(1165,53330273763357),(1166,12617998506),(1168,127007486042226),(1169,3383599),(1170,12683960352),(1171,3088737),(1172,66524144853024),(1175,100954604150800158440407054),(1179,4026916896),(1180,70730646958599258543751206),(1181,517946946456313882),(1182,175925887434799),(1183,1116994972370288697),(1184,113648177664786774172270688),(1188,66527366414392),(1190,1008925625757204537),(1193,66527366348848),(1195,15167873138),(1196,1058448728514674830),(1197,102815746965618),(1198,11142297321521979711530),(1199,846779546565165170),(1200,175925618925600),(1201,16912613425),(1203,1040455770481967273),(1205,101167352135703),(1207,10551947470165694996494),(1208,109412029908202684592807978),(1209,2150183024433192946639856491315210),(1210,8486322008206566809616),(1211,2176931996571732779034),(1213,123155906691105),(1214,544984488548368416),(1215,8043708259925788049435),(1216,13288824982),(1217,1058448728716075162),(1218,1013406134097330321),(1219,100615985512590),(1220,1396182408629731366),(1222,1504255607157899278),(1223,10551974489564368805902),(1225,104576031409769848825667615),(1226,53332220174368),(1229,15100739608),(1230,409860003831472150),(1232,57128644878783260614418486),(1233,113811198836895),(1234,123705729695897),(1236,139100435710006),(1237,3514721),(1240,16644841592),(1243,15100788766),(1244,10551893420373096783894),(1246,3481903),(1247,138554371711148),(1248,15168135282),(1249,1585320401054195729),(1253,1058459725644292241),(1255,3547439),(1258,1117015865104793657),(1259,932341340804694166),(1260,932341891634380959),(1262,123707340349597),(1264,544984488548237329),(1266,409845160357371918),(1268,96768432914478),(1270,8670811988390866919538),(1271,355810211233259546),(1272,102816485294234),(1274,126457931743382),(1275,3383631),(1276,3579064710502268796942),(1278,1058472920119394418),(1279,114363102470286),(1280,1044962120432017583),(1281,1040432130981970062),(1282,138548934582331),(1283,96768164479022),(1285,1612355193964904486),(1286,1040451924406165709),(1288,8633787858466026315806),(1289,126458535723191),(1290,8634112177563386011744),(1297,9150620990741095915578),(1298,3481969),(1299,138554371612844),(1303,120410080493651),(1305,8486484158686758821927),(1310,139103389261938),(1311,127008761307302),(1313,6973639401789924311054),(1315,1139527814250438770),(1320,9298176929482153582706),(1321,136349642858551),(1323,16375832690),(1324,1139531114798727325),(1325,1058449279075868826),(1329,127005942538286),(1332,96723216208173269390852128),(1334,14496817266),(1337,1053962173465280654),(1339,1116992773749678110),(1340,14698496187),(1344,63779392602162),(1345,120960977617083),(1346,127005874397230),(1347,103915594293390),(1348,96218677321870),(1350,1053962173465305230),(1354,134153036587122),(1355,4206308054953573843016),(1357,1441278886632980512),(1358,118761148981398),(1360,995408780903792754),(1361,3449191),(1368,139100771688618),(1369,120410617782426),(1375,1855536377958367264),(1376,53332488618016),(1377,981897974974726225),(1380,5801323809674264364125649811922976),(1381,1116994974383554617),(1386,136354945843407),(1392,12986944727088460570656),(1395,1121511768352768114),(1396,1035927981598785678),(1398,3652689537967054733318),(1400,124807925784691),(1403,127007687565462),(1406,1139539913509298381),(1407,127008291545238),(1408,932332544308986001),(1409,10552181678238582693913),(1411,94909974516707936260407322),(1412,1044962122311000233),(1413,128656753483890),(1414,1657384043480358991),(1415,12987052816778052313120),(1417,12214255646),(1418,138550948626493),(1422,927828391167139870),(1423,1769651),(1425,127007485845618),(1426,1058448728514576498),(1427,130872972157180921396854798),(1429,117108257243250),(1434,12349530290),(1435,287),(1436,14094090329),(1438,1441254696504721440),(1441,1612355193965133894),(1442,1013397337870090382),(1443,3758358545),(1444,136905641050262),(1445,8670987648019868377263),(1446,792375319070627035314632597536),(1447,1008885487811100704),(1449,12765561280205473407007),(1450,9150593986731289845789),(1453,1135043460572840025),(1454,1040428282691272873),(1456,321),(1458,1053962723153625202),(1459,129207382008015),(1460,4026990624),(1462,8265069188805604884512),(1464,86447494243346119557120014),(1465,127558852665510),(1467,1135026963334570077),(1468,856720401243413320762238025787),(1470,990895282853224588),(1471,4243233054552609906714),(1473,481917599077490714),(1474,9150638968851158327395),(1476,121510598287392),(1479,7564079388915934544008),(1481,96723215838844014482128951),(1482,16711794766),(1486,14497136791),(1487,1769670),(1489,136904701657289),(1498,1121523865061097589),(1500,130305953980587),(1501,1630361895557636173),(1502,14765744330),(1505,3357573164031870754841),(1508,1013397337601654926),(1509,52174349017582079009859655311515041832),(1511,3758489632),(1512,409871001766641678),(1516,96722330548270654896406560),(1517,101167351980187),(1521,1116993324847669278),(1528,289712427268387664956875931682),(1533,369),(1536,108861718208595),(1538,139098825392161),(1541,130306826453197),(1543,139098825359393),(1544,1058442131310518414),(1549,8265123232005697019962),(1550,11409670193),(1551,15503917263),(1553,103366643630231),(1554,12322906976431257542726),(1556,1585320401323024416),(1557,10738720925),(1558,76473708738656327737770163),(1562,1842027226665984034),(1563,3758481440),(1564,1053962723422486682),(1567,166029410222094),(1570,1139531115805499549),(1571,15503843417),(1572,8634112154473641828406),(1574,1135030266030686301),(1575,120410080772283),(1576,66499000698578620929720463),(1579,65289410557456870878118033),(1580,1657391190574424112),(1582,1657391190574424111),(1584,12064621012759039246370),(1591,16711401502),(1592,1121523315976298665),(1596,927841585306673206),(1599,7600878300365559554063),(1600,3959660561),(1605,120410617364573),(1608,7464540823129261119710281981100076),(1610,126457663086742),(1614,828762948696850455),(1615,138555109982313),(1617,936862535235526801),(1618,846779544954421390),(1619,8707921672960638042284),(1620,2028374673607142817089751238328326),(1621,1062978719843836079),(1624,1117021365884239977),(1626,932346290217803935),(1627,1040432681274695839),(1629,12322780866295170981919),(1632,14508844000472858901004305),(1634,12282380454),(1636,12550865079),(1637,120410617364555),(1639,11437499272096421175318),(1640,1139513522210095258),(1643,8486430115490425069607),(1647,8265123242997524987979),(1648,8633913996085943459883),(1650,12683968544),(1653,69518842685763405895426071),(1654,123155906756641),(1658,9150620988537844391975),(1660,409860003831472142),(1663,175925887361056),(1664,1441184869798633497),(1666,927827290380279867),(1667,23878056036510077672480790),(1671,8634004010904221769771),(1674,747805852612901954708832616486),(1676,12550840477),(1678,9150625516330419536014),(1682,8670956117324985655441),(1684,2069053383298060412922936460328966),(1687,53330340937759),(1688,1139539912234213546),(1695,8043618185727237677083),(1697,202317387915281),(1700,7261360160768999016160686343028808),(1701,503637843795665278203456558679590902759458),(1703,7870322672225898957079418149060642),(1704,9150593980134220038176),(1706,2454441465010640245104871706296354),(1707,86441553765684210439553055),(1708,101167352111273),(1709,1116992773615460380),(1710,9298001285247925452954),(1711,1441182120080048145),(1713,139104864895072),(1716,842269349196734606),(1718,824254950418817166),(1719,9150310227519171952656),(1720,9335061411529963667552),(1723,1116992772810154000),(1724,3579082724899838877728),(1728,702645112874147868),(1730,8043708243427744768027),(1734,101167351930931),(1735,1612345298024603689),(1743,8634112156672665083962),(1744,8486434619096563007647),(1745,91277847448039477437923375),(1746,1117005969499996217),(1752,14765744315),(1755,104576031436796394391986205),(1758,108203104088588605979025455),(1759,113648177664765879021682744),(1760,9150639005135377129515),(1762,14905446625006609326090),(1766,9150422813660022513722),(1767,5608458783281008812048),(1771,127008761389254),(1772,1040456322586566806),(1773,1135026965347295259),(1777,1135035761440448555),(1778,6979977264),(1781,544988886594871328),(1783,8670987648569691291822),(1786,702640713217220636),(1790,9150593952648576835612),(1791,202317388120111),(1796,1612398076126617698),(1798,14698610871),(1799,166029410254886),(1804,1135036313882026186),(1805,1135036313882026191),(1806,116010759012502),(1811,103366643867802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2565788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba181c8f11095 0x30a458784830826 0x211441d884103b2 0x1d2438a83030c2e) (w 0x221a194c00709e2 0x192219cc8970716 0x4a44bf864f071e 0x4bc123846a86bf)) (q (w 0x60400981c506be 0x10e41918325033a 0xb7422e898904a6 0x79410c83390efa) (w 0x1b3c19482b504f6 0x147432c84f10e92 0xd9a123c4fd0caa 0x3874389819d05aa))) (q (q (w 0x2d342ec432993ea 0x11ac3be85ed041e 0x28c194883f1282 0x21ec564899d02be) (w 0x74c44d88a5113e 0x1b3c09482471116 0x147432c84f10ec6 0x1c27e8aa30caa)) (q (w 0xc1c4b081fa848f 0xc942cc86030d3e 0x212c235893b004a 0x3c467c800d11e2) (w 0x22d440c88971212 0x13c436784f90252 0x35220fdc51d0cb2 0x132c2e785cd0736)))) (q (q (q (w 0x945a983a10c52 0x1c2c2788763004e 0xd7e27e8aa30a3a 0x317419183251aa9) (w 0xd7c3308937186e 0x267441a82a1001a 0x20f469f857519f2 0x1d244228841100a)) (q (w 0x19221afc00709e2 0xd8e078864f111a 0x11ac01b823504dd 0x4c0e28363025e) (w 0xc8c192819d0302 0x11744c482530872 0xd7c13d877d05ba 0x13c436781fb0c2e))) (q (q (w 0x13f432a851d0cb2 0xb42009c3eb000e 0x282c0ce864704c2 0x13f4551803306de) (w 0x99c3a741fb806e 0x11ac49485ed04c6 0x7ec41f89410efa 0x227c67c899d0146)) (q (w 0x222c0e9889b114a 0x13c43b182470026 0x6000858b000e 0x19343278043025d) (w 0x2a45b483230c92 0x3fc0ed826304ce 0x3b4478884b0cfa 0x218440c88b5110e))))) (q (q (q (q (w 0x13e432d851d0cb2 0x7a423583028027 0x4c1de85a50562 0x162c29f8861114a) (w 0x120c24385ae8027 0x5a44ca80ed8e92 0x2144209885709e2 0x216c00080130b16)) (q (w 0x10246924261800e 0x1d2415085c30f1e 0xef42cf85a709e2 0x216c2ba82611bde) (w 0x1c00080130a7e 0x37ac209830484c3 0x2a41918d2884df 0x11744c4826304ce))) (q (q (w 0x211413d877d01fe 0x1b3c44088a91026 0xac627e865509e2 0x30a458784830b5d) (w 0xb461c78413132a 0x121c1ab86990b5d 0x11742ef83230906 0x21f441d8da50efa)) (q (w 0xac42ba88dd05a2 0x4c2c5826f0c2e 0x1d2438a86cf0002 0x98427e8aa309e2) (w 0x38c457426f800e 0x21143ce846b00a6 0x14c2738df48607 0x170c204858316ce)))) (q (q (q (w 0xa8430b83030aea 0x16942d381e90492 0x9bc6f783bd0b3e 0x14fc13084f10e92) (w 0x14e00380010026 0x226c407812906d5 0x169c33185c284c3 0x17ac1908633186a)) (q (w 0x117427385e90bda 0x20fc08c89410efa 0x226c407887b1426 0x4009889f0aea) (w 0x13c43b187490d9e 0x2d9a009c00700a6 0x7a412487d509ce 0x215400983bd0b4a))) (q (q (w 0x4003853f00a6 0x4e00388f08003 0x20da029c33910c1 0x2aa005c0010016) (w 0x176c2f0872f0c9a 0xebc2ad8bbb06e6 0x15d4299818104ce 0xac435d897d0906)) (q (w 0xe3c20989951852 0x14c587800b048e 0x1c5400981e500e2 0x13f455184f10e92) (w 0x1c000851b0e72 0x218416988528017 0x1d8c3678857100e 0x357c13a405389e2)))))) (q (q (q (q (q (w 0x11ac0f781f70cc2 0x3c467c80a916fe 0x225c46389091096 0x1b3c09488b51032) (w 0x1c628e865909e2 0x2ae5a1836f0a4d 0x4a44228c4905f2 0x14c03884fd1546)) (q (w 0x400583eb0026 0x7dc33041ef800e 0x36c1b1846b025e 0x177c19181810152) (w 0x2624160826304ce 0x1df416e892908ba 0x1c415081ef04f6 0x2c1f5801300a6))) (q (q (w 0x147432c84f10d9e 0x1c00084fd0caa 0x180c21a85da8017 0xebc4c983711776) (w 0x1474385887b01ea 0x226c40788a11116 0xdbc00b803714e6 0x227c5a18cf90d76)) (q (w 0x74c4508855114a 0x2a8c0058a151116 0x428d873909fa 0x42c2e5400b800e) (w 0x11742be848304c6 0x2db45878bbb0efa 0x367c4288169106e 0x201c430885d10b6)))) (q (q (q (w 0x13c438a86cf10ae 0x1c42038c4fd1546 0xebc5dd84d50196 0x14cc61484550396) (w 0x231c4438d511096 0x13c438a88191182 0x99c00b872e8197 0x104c6f28b43075e)) (q (w 0x211c41d8c490d76 0x2a8c2ba88dd0e72 0x14cc13240f589fa 0x28c24080db0217) (w 0xb7416080db8bbe 0xac42ba80f504f6 0x4c0f280710196 0x13f43ac8aa30caa))) (q (q (w 0x1c000851b0e72 0x53a038c00b0952 0x32e45e88a91026 0x98c1518c6106e9) (w 0x11746df8487002e 0x1e1c35d857d0efa 0x367c41b8acb006a 0x201c430885d10b6)) (q (w 0x13c43b186cf10ae 0x5b207ac4fd1546 0x584299827b09ce 0x1d6446088c71096) (w 0x53e27c865b09fa 0x1df416e892906a9 0x22a4409884504f6 0x13f432a84f10d9e))))) (q (q (q (q (w 0x121c5dd873a82c3 0x22743838ac1089a 0xeca0b4c3eb0812 0x68447a83230082) (w 0x338449b802f18ba 0x5c0b48ca30432 0x312435d8b4306de 0x1d2442388410f1a)) (q (w 0xa841f5851b0e72 0x5842ba88dd09e2 0x5a600384fd1546 0x9ec16e80db0871) (w 0x53c0b0857502d2 0x1c41f5801301ea 0x427e87591546 0x4e00584a9000e))) (q (q (w 0x17242cb82530495 0x9841f683ef0432 0xdc278874910f6 0x67405180370066) (w 0x240431a812f06de 0x227c1678b430d76 0x28544508855114a 0x1d6439c800b0026)) (q (w 0x13f428d86591546 0x600380010a3a 0xc940128b4d0695 0x213422e8b070646) (w 0x2dc44ce86170012 0x22646ed88b91036 0x196427886cf0252 0x196c27e86550a3a)))) (q (q (q (w 0xb444448e1b09f2 0x233c27887150e92 0x218c2c5853f1186 0x44538001000e) (w 0x4e30b88ce8017 0x175c2ef80a31801 0x213413d82dd096e 0x14cc5a1836f0026)) (q (w 0x2a8c46188cf1192 0x1c43184fd0eb2 0x4453800b0002 0x3401385988003) (w 0xbfc31a812f11ea 0x6343af85f10602 0x196419183250ca2 0x2e27e87590a3a))) (q (q (w 0x333a009c9b10001 0x86c2904071912a 0xba41a28c590b92 0x206dc57505ca) (w 0x7ec19440f58c72 0x213470680bd16e2 0x147432c812900e2 0x218c27e8aa30caa)) (q (w 0x49a038c4811186 0x2540368c5710da 0x4ba036c17b015e 0x209c0d586470c9e) (w 0x1924038806d109a 0x93413384810f4a 0xc9406d8bcf0ca6 0x1d241908b150646))))))) (q (q (q (q (q (q (w 0x195428e865909e2 0x22e4461886309fa 0x1f0a036c58b1036 0xba44268bcb1b1a) (w 0x24dc16a82e505d6 0x1b45b4878b08ba 0x1b3c00980010b16 0x1c27c865b09e2)) (q (w 0x1b607a88b910c6 0x6b44f784eb083d 0x1a5432785a9070a 0x192462c85c90df6) (w 0xba41a286510d0e 0x273c278874905ba 0x232440d88b909f2 0x218c1928323002e))) (q (q (w 0xf242d485c280e3 0x115c1c385e0812b 0x2f3c32986c7186a 0x13c43b1832300e2) (w 0x1aec40d88b910c6 0x230c46485331686 0x32a2038c4fd1546 0x24dc17282e904c6)) (q (w 0x1c45b4878b08ba 0x1aec5a18017012a 0x327c03688c90a66 0x3d446188b91036) (w 0x1b3c3a48aa30e72 0x1c27884fd0a36 0x600980010a1e 0x30a2009c5d10e85)))) (q (q (q (w 0xd6200bc41306d2 0x1df422e8dbf0546 0x120c30b88371596 0x21844038857053e) (w 0x1d8c367885310b6 0xa74003800109e2 0x68c4c4406d9bb6 0xc8c18080a906c6)) (q (w 0xb7422e8439042a 0x1b3c078880d0efa 0x1c627e865509e2 0x224403886171a7d) (w 0x30da038c0f1112e 0x74a057c93701b6 0x376c03680710c72 0x30a4428406d800e))) (q (q (w 0x234414784c91086 0x215c14f84810e12 0x1c5414e886310c2 0x1c431885b09e2) (w 0x139c38440718002 0x39c07188cf0fc2 0x228c46d87d481eb 0x13743844127888a)) (q (w 0x200c3e8414f914e 0x13243b68c290902 0x111438488db0f72 0x1c407384f10e2a) (w 0x49c000806d01c6 0x1b4071807101ce 0x2c435541278002 0x230c287829f16b6))))) (q (q (q (q (w 0x49c3f1814f1172 0x1b403880e701ea 0x1b60718001000e 0x1c64318a230539) (w 0x99c13182a317e1 0x1df45b489491b7e 0x1d8c03888371596 0x201c42b800109e2)) (q (w 0x1c6003885b10c2 0x39e20e82690cad 0x3d644e89ff06d9 0x2584093c1bb0da1) (w 0x19443af85ee829f 0x5b64788d6282d3 0x10c133826304e9 0xae4126417b8cfa))) (q (q (w 0x23e40f487a30c52 0xcc1bc836d1a62 0x193418341a18146 0x18d427c824d0072) (w 0x2e3c4ab88e2835b 0x291c01b80f5019a 0x6b43d18177110e 0x5ec44381a10a7a)) (q (w 0xdc3f087c1148e 0x33e40e58bc30152 0x225c0b6884b0c6a 0x1c45a8819119e) (w 0x5b6038806d0002 0x20ea0d0c639113d 0x6ee41e88470c96 0x240a01cc0390191)))) (q (q (q (w 0x1c59b810d0146 0x5b2064c00100da 0x227a0f7c0070c2e 0x7bc31c80a303f6) (w 0x147431a8659025e 0x324036816d000e 0x1eec59580f483df 0x21143ce80a711f2)) (q (w 0x2bf419d42478146 0xa841238b430a62 0x13c4019836f06f2 0x4bc01b84fd1546) (w 0x18d4051851d0cb2 0xf640bb8b7c848f 0x1f6c3dd832107ba 0x72c053845d019a))) (q (q (w 0x13c436788450f3a 0xa7c24083a28493 0xdbc1248b430a8a 0x2a8c218803306da) (w 0xa84051803709fa 0x91c29e8a3d09e2 0x324038816d0002 0x147432c812f0c6a)) (q (w 0x91e036800703de 0xaf433080250c51 0x2d0c2a28123035a 0x8c4019836f1416) (w 0x3401b80a307d6 0x1964097857511ba 0x13f455186350a3a 0x86449481228493)))))) (q (q (q (q (q (w 0x7bc12381a10492 0x1c403680070192 0x10cc33b40c982da 0x147438589f50e2e) (w 0x33e444484fd1546 0x230c31a80a31132 0x28c44c8cf903f6 0x1c40b688c30c6a)) (q (w 0x324003800100da 0x22e40bd88888247 0x68644c8cf91036 0x1e4018801b06d9) (w 0x5dc0d0889d00ee 0xe43e187a51656 0x72c05382530fc6 0x28c091884d0012))) (q (q (w 0x18d401b800d0d9e 0x206c44c8cf909e2 0x40b680c91172 0x27d2004c07100da) (w 0x13fc355401b888a 0x4bc01b86350146 0x4003851d0cb2 0x1b72000c00900da)) (q (w 0x46c61484810992 0xcc595805c8013 0x2dc408680370146 0xdb2019cddb0252) (w 0x2b0201cc551153a 0x176278899501da 0x1b61ae83cf0b5d 0x18dc000c01d0001)))) (q (q (q (w 0x273c0ee867080e3 0x33e4006817a80ef 0x222c41f80ff00f3 0x2154407889b10f6) (w 0x1c441e584d48193 0x11c19680a481db 0xe24480030086 0x2222052cbfb071d)) (q (w 0x99c1a940ff8826 0xc02687c28247 0x22e440d82890902 0xe07885550c0a) (w 0x355c479881b0321 0x1814001821904ba 0x222443188990aaa 0x18d2001c8a701fe))) (q (q (w 0x206c4268ddb00f2 0x222443180a51132 0x403880030192 0x13620988508007) (w 0x1e643183491111 0x2262064cb611535 0x1e6000863700f2 0xd6a091c2d90245)) (q (w 0xdbc067416d808e 0x128423c847d0866 0xa0405388c90f86 0x2224094899d0146) (w 0x18dc07f8863109a 0x400186371132 0x431b88a700f2 0x33e1b98cba80f3))))) (q (q (q (q (w 0x240a0d0c2ef0509 0xe0c1c041dd817a 0x34002847d091e 0x57c24084cb0146) (w 0x2b044ce8cf9106a 0x147420986590e0e 0x181431b88b91036 0x1e45ca850501e2)) (q (w 0x18dc44c40058002 0x66a002c0050002 0x229a03ccc111ada 0x7be00080f18c6e) (w 0x111c3b84005800a 0x4de30f813683f7 0x172445c80770ea5 0x862123c04904ba))) (q (q (w 0x15cc2098247026e 0xdc27041378002 0x6e4500834d04b2 0x86402481fa848f) (w 0x1c409b8413048e 0x4de0008b95000a 0x284a0fdc2f31ab1 0x4de0f78005026e)) (q (w 0x2e2ad85790015 0x13c43a481890f15 0x5ec063812e8313 0x31e28e865902da) (w 0x5ec063845501d9 0x1c5405289951852 0x19640b681cb09e2 0x12a4431881b0a3a)))) (q (q (q (w 0x140388889109a 0x12843e14071826e 0x11f421d81c0814b 0x102438340c788f2) (w 0x1ed44b787ae81db 0x307c3b484a1006e 0x1f1a0bdc0a3014e 0x7062aa8c1f0926)) (q (w 0x147422f865902f5 0x22404385e682f7 0xa8c2bc873e83df 0x2a8c18585d304ca) (w 0x13e432d84fd0eb2 0x15f446742478146 0xa8c1238649014a 0x7dc2e9864d0a96))) (q (q (w 0x9ec23585330422 0x13f43ac8aa31276 0x29631a80a70152 0x6ac22f80111415) (w 0x4627e8aa30152 0x1b620c806d1581 0x60c012821103a9 0x756006893b08d6)) (q (w 0x7de59588f901e9 0xdd20d7c487035d 0x199a123c0a90b02 0x11416282c3052a) (w 0x3712011c023034e 0xa410782498b32 0x2a409586a70fba 0x13c43a4806c8497)))))))) (q (q (q (q (q (q (q (w 0x4bc015898c80db 0x2e7401c402b8086 0xe61b683790aa2 0x44a021cafd147a) (w 0x1a1435e810d0046 0x96617086148047 0xef4035805503ad 0x1874257830e80d7)) (q (w 0x6a427c865b04f2 0x119c2cb85ab0762 0x146c39c88411892 0x1f9c32041d7908a) (w 0x2db2130c9151582 0x111c47e426f9b9a 0x132c0d78d4884eb 0x221c2998575099a))) (q (q (w 0x2a8c440887d10f2 0x1a3c310427989fa 0x1bd43f885250932 0x2d52140c7f50a3a) (w 0x14744d58c290012 0x120413a87608513 0x2ddc6144295932a 0x70214ec51d1356)) (q (w 0x96443042b1893a 0x332c47a42598f5e 0x13f43ac85d70866 0xb3e1c380d48573) (w 0x9ec66780a304c9 0x2a8c27c86bd1422 0x862132c4fd0eb2 0x80410c41b38366)))) (q (q (q (w 0x81610282188403 0x82202bc23100ad 0x94410c42098462 0x6e60dc821884a3) (w 0x862027c04f0431 0x90c10c405580aa 0x6d60da82188487 0x862136c26d0431)) (q (w 0x2a1c10c426b84d6 0xb86486821885a7 0x862175ca890431 0x2ba410c42f39396) (w 0xc065ae821885f3 0x862181cb4b0431 0x275c10c430592b2 0xc2e65a8218860f))) (q (q (w 0x862187ca030431 0x32dc10c432d930a 0xcee1188ca68673 0x1b921a4cd690431) (w 0x8c43c0434d8462 0xd661188dee86ab 0x862079c0f30431 0x8c4374435b98e2)) (q (w 0xd7e118861a86bb 0x8621b1ca5b0431 0x8c402d43659306 0xd9e318821880b7) (w 0x8621b4c9d90431 0x2c2410c436b9956 0xde64b3821886eb 0x1baa1c0c9ed0431))))) (q (q (q (q (w 0x368410c43838462 0xe2e5928218870b 0x1dba0cac1950431 0x234c10c43998462) (w 0xe7621082188737 0x8621cfc8cb0431 0x37410c414d829a 0xe8668e821881bb)) (q (w 0x862122c2450431 0x8a410c43a38bc6 0x24604882188453 0x8620efc23103bd) (w 0x18410c40df81be 0x30e061821880c3 0x862118c2ed0431 0x141c10c42038406))) (q (q (w 0x6fe0df821885db 0x8621d8c9a30431 0x98410c406b80d6 0x1e603c821884c3) (w 0x8620fdc1fb0431 0xa8c0c642198596 0x117403685d104c6 0x121c1a981230c22)) (q (w 0x1b3c3b1801d0906 0x1fd43f284f11292 0x1fe415a8a770aea 0x162c00087f30ffe) (w 0xb2e00e805c80db 0xef42cf862d1779 0x14c42a43c18a7e 0x69c02a8a0680a7)))) (q (q (q (w 0x1af41298989033a 0xad427c877d02c2 0x1b415a805304f6 0xb9a029c3c1003a) (w 0x1af44138bcf033a 0x5ac1d842e789f2 0x1541738a5302d7 0x12c2d381928793)) (q (w 0x940f4865f0b42 0x25741628d4f001a 0x9744b081a70fba 0x1b3c13d83eb0792) (w 0x1af44e784f10e92 0x113c3f0801d09f2 0x206445a88971182 0xf040298861114a))) (q (q (w 0x14e29f806d0002 0x216c02682cb10a1 0x1e4a165c85710aa 0x9a42a5879700ba) (w 0xb9c02786410d8e 0xad40f2877d02c2 0x13c43b182dd0b16 0x1b42c582cb003a)) (q (w 0x13c3d1405d80a6 0xb2e5e782e704d2 0x171c19285770b59 0xf060ed878b1bca) (w 0x354456084550596 0x22d42c582b503ca 0x229444384131182 0x13e432d84f10e92)))))) (q (q (q (q (q (w 0x14c02e8861003a 0x1d443c7405380da 0xa846e6892900bb 0x21542788949003a) (w 0xad4565886110b6 0x964493812c8793 0x22cc3a88c1b1b9a 0x39c3c7823910aa)) (q (w 0xad4565885500a6 0x1b442d88610aea 0x9660a283b081cf 0x53a073c06d01ce) (w 0x21842ba82b51596 0x216c073801d034e 0x120453640e780a6 0x1b402982dd0bbe))) (q (q (w 0x98c1918168829f 0x1df45b4876304ce 0x24040b4c2dd09e2 0x53c133c80f1136) (w 0xf2e00e80e700a6 0x1b341348d6f0761 0xf3627886cf179e 0x1be444b817100d5)) (q (w 0x5ac3f08327089e 0x206415a83cd14a6 0x39c0368259116a 0x12a035c3cb114a) (w 0x1d0400685b50326 0x353c34482c50cbe 0x1af419282ff03e2 0xb5c3a48abf139e)))) (q (q (q (w 0x24dc3ee879b05b2 0x97461b84f109f2 0x22d440c83eb0002 0x23040358cf5003a) (w 0xad407383cb114a 0x1ae19380628097 0x14c0a7826710a9 0x22cc3d140e7803a)) (q (w 0x86c2d6414f8fc2 0x1eac6a186f90aee 0x11540a7805f04d2 0x354456087490512) (w 0x221c209858b09e2 0x1b415a8053114a 0x74073804b1182 0x7a412983688097))) (q (q (w 0x12e025863c80a7 0xee402fcb2b0071 0x39e07b830680db 0x281462684810489) (w 0x38c07b810514da 0x53e02a80bb060e 0x5c600089b70095 0x9420f8c6390095)) (q (w 0x138c3c7421b833a 0x5a402782e6848b 0x206c45c8c9f0f4a 0x2da41348b15048a) (w 0x7c402582dd0efa 0x12e00e892902e2 0x12e02581f1119d 0x12a0b8c1d5025d))))) (q (q (q (q (w 0x944b941d58c6e 0x201c42d87dd12ba 0x152c2a285d283e3 0x60c1088248848b) (w 0x209c1618025001a 0x9260d387dd12ba 0x209c191819f1a95 0x216c409827b064a)) (q (w 0x67e12e893d0492 0x24dc09182d703e1 0x1b3c42b8c3704ba 0x7c627c89cf09e2) (w 0x157c54085731769 0x11f423c836f0866 0x13e435e82c50146 0x218a124c4fd1546))) (q (q (w 0x193c0b8425983aa 0x85419180a90c92 0x1a146978bcf0872 0x13f43ac824509f2) (w 0x193c31a417184f6 0x92432482bb0356 0x1f0c3c584a1064a 0xb5416d82d703b6)) (q (w 0x229c461812302e2 0x1d6412288011036 0x13e427e86cf0cb6 0x754025858b09e2) (w 0x2c520b8c25904f6 0xb6c3e1878b02d6 0x162c02a82e703b6 0x13e432d817103aa)))) (q (q (q (w 0x9ec27e8759048a 0x13c3d2421584b2 0xf045e782e704d2 0x104c4ca8c2908aa) (w 0x85445388c31112 0x1d2432d8759048a 0x13c427c84fd0e2a 0x96413d81d50b16)) (q (w 0x1284124417182e2 0x230c3e181a7042b 0x1b3c61b877705aa 0x5c40f8827b09e2) (w 0x740ea804b0b16 0x1f8a0b8c04b0c76 0x92640081cb090a 0x28c3d281f70f85))) (q (q (w 0xdc31a81ad1786 0x22e45b88ddb1132 0x5c40ea88011036 0x75412484f90d0a) (w 0x2444441f784b2 0x9262788715114e 0x7dc12480051001 0x12c31d817103aa)) (q (w 0x15408288ae83ef 0x7dc0b881d50492 0x9640a788a684cf 0x9660fb817103aa) (w 0x1f0c45989630681 0x30a4626828988b2 0x13c438a88a71112 0x7dc0ea826704b2))))))) (q (q (q (q (q (q (w 0x1f741b7840684b3 0x2a8c461825d0d8a 0xef4298826789fa 0x92412c81d506b2) (w 0x99a124c17103aa 0xb1429c80a300da 0x353c3e182ff0d1a 0x383c61b8777126e)) (q (w 0x206c45c88c3034e 0x273c27886cf0b16 0x1e92036c4f90d7a 0x1f743f1803f1166) (w 0x9744448899089e 0x1b440d88b91186 0x96445381f10492 0x7dc0b881d50b16))) (q (q (w 0x12e00e804b0c76 0x18616d80a700c1 0x209c19281a30ca1 0x1a6c16d88d705c6) (w 0x13e435e84f10d9e 0x9ec27e8759048a 0x5c61a087c280db 0x1f0c16d88311a01)) (q (w 0x68e27886cf1002 0x1f0c0eacb1511ad 0x1fca0b9c17302de 0x2ec1d141318262) (w 0xad460f84810262 0x1720f8c04b01f2 0x218401a826f13c2 0x1fac026c855009a)))) (q (q (q (w 0xd1c3e241f781f2 0xc9c56084810ec2 0x109458e81311216 0xad43ff87010fe6) (w 0x373a124c04b01f2 0x1a4413f82cb04d2 0x22cc15a870708b2 0x9644ea8b4e84b3)) (q (w 0x96615a88b30c82 0x2b0419e8c8100c5 0x1a4417342678c82 0x464133804f0ea2) (w 0x28427886cf04b2 0x7c415a81f70492 0x3e44db41f18096 0x5bc61541f78096))) (q (q (w 0x2c541568b6882df 0x7c40fb863902de 0x7140c0822c83e3 0x2f3c41383250646) (w 0x91427c86bd16d2 0x71613d84fd0eb2 0x30da0f8c01d03e1 0x24a443041f7803a)) (q (w 0x7c2124c1f1045b 0xc9445f42599252 0x24dc27e82d905ae 0x96440c88b5186e) (w 0x7c402585550b16 0x7c600e824904f6 0x12c07c850d072d 0xdc15840f983e2))))) (q (q (q (q (w 0x12c15a800302f6 0x18dc07c400381f2 0x1c546148bd882f7 0xacc27882d50d9e) (w 0x110c444846d067e 0x31c2fe808700fa 0x745d1868106da 0xcec1ad819b1c36)) (q (w 0x12c07c817b0b72 0x7c41dd8e1883e3 0x38c51741f182f6 0x1d6413d846b0bae) (w 0x1c43f5424989fa 0x158c23a425990aa 0xb542f484330c4a 0x9ec66785d30bae))) (q (q (w 0x1d6427c86bd0a62 0x28412c426789fa 0x237c00e81f104ce 0x3e434080c70146) (w 0x9740c440a18096 0x7a42ce8248818f 0x1b2c12c42498a62 0x5ec124886284df)) (q (w 0x2841dd81f10b46 0x9ec08282588493 0x131427e87590bae 0xf9400e8a0d0866) (w 0x12c1248a271816 0xeec0f8853102f6 0x237c07c40a18142 0x1c8413341058096)))) (q (q (q (w 0x14c42eb84330d02 0x12c27e875904f6 0x218c0bd815b01f2 0x416082817b0142) (w 0x284001c0031001 0x15415840a182f6 0x28602580f90142 0x25ec3a3816b02b9)) (q (w 0x28608282f30142 0x76c40d8191114d 0x71432d8759048a 0x13c427c84fd1112) (w 0x218c2aa810584f6 0x3e4302804b0b16 0x286050801d02f6 0xe320adc17b10c5))) (q (q (w 0x30dc49b812305ae 0x1d6413d82451036 0x162c27884fd0d9e 0x12c0ad86050aaa) (w 0x56e00e817b01f2 0x16cc46f40a18142 0x80407c804b077a 0x15400140a18142)) (q (w 0x5ec07c804b0562 0x412001c15b0142 0x206c4448413018e 0x155430288630b16) (w 0x12c07c817b0006 0x18ec00e817b114e 0x7bc06b400381f2 0x12c00180a18a76)))))) (q (q (q (q (q (w 0x12042ba82648007 0x1fe43f58a770262 0xc15a80010ffe 0x68c25082748097) (w 0x31e02585050c6e 0x12a07cc6370095 0x376c052404b8a0a 0xc46488c31036)) (q (w 0x200407c804b018e 0xf22025c01d01f2 0x296431804b0c6e 0x38c07d806b1275) (w 0x333c05a82ae818f 0x11ac07183070146 0x1af415a838503d2 0xb4445e40f989f2))) (q (q (w 0x1c5445088c71106 0x130a082c4f10e92 0x1d642eb8433018e 0x2302063c27b09fa) (w 0x98408c415b82c2 0x14cc06384c909ce 0x1b3c15a810502b6 0x12c05280f909e2)) (q (w 0x1d2a063c6370006 0x2da40c081ab04c6 0x13e435e8827179e 0x13f43ac827b048a) (w 0x46627886cf0246 0x225c24783710f41 0xebc08c860b05b6 0x1c5413c811b0826)))) (q (q (q (w 0x175c229824509e2 0x9ec27e87590ba6 0x14cc28d87391776 0x46e13082b502b6) (w 0x21ec08cc3af0231 0x56c299811b13aa 0x146c39c82b5020a 0xc07c80c70c6e)) (q (w 0x1ea063c0a50096 0x19ca03dc0e301f6 0x15418386a10146 0x322c61440f98006) (w 0x175c21984f10e2a 0x9ec27e87590a66 0x3e446488c31112 0x12c03d84f90d7a))) (q (q (w 0x29400180c704f6 0xe1203dc0c7114e 0xc15a8055037e 0x1f0a07dc04b01f3) (w 0x226414e806d08b2 0x12c40d88c31112 0x294063807b01f6 0x12e00e80c7114e)) (q (w 0x1ee431806d8c72 0x2002052c63b0001 0x1b4025863b0002 0x22241568118818f) (w 0x3ee299851b0e72 0x1b406381730761 0x5449d40c78096 0x196c27886cf08ba))))) (q (q (q (q (w 0x5613d800309f2 0x18ec15a80fb02b5 0x1b406388c90096 0x12e00e807b0006) (w 0x30fc707800f03e9 0x30dc0d3857905ae 0x215c42d87c910ba 0x2a8c27c89cf056a)) (q (w 0x1b6025800309fa 0x1ef40d382d50429 0x13c436788bd033e 0x1d6413d82450d7a) (w 0x273c27e804b00da 0x231c302800309f2 0x13c436789290eee 0x209a03dc0030096))) (q (q (w 0x1dfc0d38da3068a 0x18dc0ad40c784f6 0xad4036807b018e 0x12c27c86bd139e) (w 0x1ee431806d803a 0x3ee03680031191 0x1ec07d80c71185 0x273c35e804b00da)) (q (w 0x18e4026404b89f2 0xad400387eb15aa 0x13602580030a82 0x12ec0e08b030f5d) (w 0x12c2a087eb04b2 0x215400184f90d0a 0x13631b804c80db 0x29dc19384590fc1)))) (q (q (q (w 0xad4003801514a6 0x1e2aa81c505ba 0x25340bc84b10f05 0x307c25d81c10902) (w 0x18dc00340159746 0x13600e804b009a 0x1504137881f00d9 0x12c3f580010006)) (q (w 0x229a036c7eb014a 0xad400a880100e2 0xc27887150a82 0x15540e282db009a) (w 0x18ec025806d000e 0x1b6025806d000e 0x258a03dc04d10c5 0x22243e181910ea2))) (q (q (w 0x13c440d80c7914e 0x540e282db05ba 0xb6c2788715056a 0x1c2a08555038a) (w 0x1b4001804d0096 0x18ec003401580f6 0x74025807b002a 0x560c18376800f)) (q (w 0x1b3c4b086371595 0x1c15a886309e2 0x1b612e8a68809b 0x25c0ce8a3f02a9) (w 0x25844948e0f13aa 0x1d24367855504ba 0x13e44e7801509e2 0x7cc15a8937064a))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c2a082b500da 0x18e431b807b89e2 0x13400180070096 0x5c425d888881f7) (w 0x229c03d8605012e 0x1d2402585550a82 0x543bf832509e2 0x3ec464827b04ba)) (q (w 0xc27c89cf009a 0x18ec156404b800e 0x1b3c07d89610096 0x1e00e800709e2) (w 0x1fac150805d1b99 0x21540008861006a 0x18e415a863709e2 0x218c31b822d10c6))) (q (q (w 0x105c2c783f2806b 0x12e12d8d43007e 0x5a201ac01d0069 0x1f943fa804d8aea) (w 0x231a02ec7f90ffe 0x22b440a8cb102d2 0x1e643c4804c80f7 0x1363be82690f3a)) (q (w 0x1f546fe87d7053d 0x1343a888b30fb6 0x13c436782dd0d9a 0x123c1348340809b) (w 0x1e8445983710f46 0x104c57084cb0fc2 0x225c4438261089e 0x230440c88a51aa2)))) (q (q (q (w 0x129407c804d116a 0x17403d84f10e2a 0x1c01a80010a7a 0x974088404d8006) (w 0xd4003892900f6 0x13400184f9139e 0xa54140404d803a 0x2f3c3f78b1d06ae)) (q (w 0x6bc62384830646 0x29dc3ff87e50fea 0x1fcc3fd8131084a 0x155400080350006) (w 0x177a02ec2b5009a 0x22cc3cb87830916 0x1b34134806308b2 0x13c436782dd0efa))) (q (q (w 0x22cc472850880f7 0x1d445c9409788b2 0x25c3f083270df2 0x229427886cf056a) (w 0x17602e803500f6 0x81c08a866f0765 0x69415b85371706 0x383c361818d0e4a)) (q (w 0xb5c19286510322 0x48c45a88a51b82 0x24a461b893700da 0x1d244e7801504ba) (w 0x17427884f90d9e 0xd40038003056a 0x13600e804d0aaa 0x307a02ec4811385))))) (q (q (q (q (w 0x18dc026407b8942 0x13240bb809e812f 0x6b403983610f4a 0x376c44c8b710066) (w 0x1c02684a50942 0x206c27c86850a7a 0x68c0e587e31172 0xc04b80350252)) (q (w 0xcc25280048067 0x16001853d000e 0x200401a8007029d 0x27e04b80050067) (w 0x1c25282890539 0x1440080030a7a 0x1604b809f1112 0x4a4038807b0345))) (q (q (w 0x25c002804d006a 0xce04b8033000f 0x206c06388b303a9 0x64413487a509e2) (w 0x1c40080331112 0x25c01a881b09e2 0x142aa804d0c0a 0x230a002c097114e)) (q (w 0x273c12e88c91b46 0x1404b803509f2 0x1ec44440038006 0x13c440d81710322) (w 0x1343028097006a 0x1412e80030aaa 0xf5c01b85b68007 0x237c1bf87c31002)))) (q (q (q (w 0x229a002c07b1646 0xe00e80970006 0x5bc58a40078c72 0xab4400800316d2) (w 0xc31d80070002 0x9544ae4003803a 0x185c3f9400783da 0xc3f480338ffe)) (q (w 0x1ac5b440358002 0x23c416a885501ee 0x24c05f83070616 0x213201ac003006a) (w 0xc049404d8006 0x1fcc542817c80d7 0x400187e90ffe 0xc1d64097806a))) (q (q (w 0x31e05f80b6813f 0x154063806b012d 0x13201ac035012e 0x25e01a804d8c6e) (w 0x66c100822b13d1 0x2262063c6370342 0x31a07cc03719f2 0x200428280f90a7e)) (q (w 0x18dc29f8e1b03f6 0x5fa063c097006a 0xc2c17a82ef00f2 0x25c05f814101ce) (w 0x1e601a80c700aa 0x229a063c6370069 0x1a041db840301da 0x25c01a8e0d0902)))))) (q (q (q (q (q (w 0x14cc46440ed818e 0x10541b7800a81f7 0x22e45b88ddb0a4e 0x13f455184f90d0a) (w 0x230c46480fb1036 0x31c431860501da 0x2e01a8079012e 0x111c7068b8918a1)) (q (w 0x229c05180e301f2 0x2c01b845f025e 0x31c43184f90d0a 0x2e0638801012e) (w 0x2c543c5805311cd 0x2fc4c380e701c6 0x2c31b886300aa 0xd408b8097006a))) (q (q (w 0x14e04f800b812e 0x281c10f82ef14c5 0x1e60dc81fb061e 0x28fc5b980bd0ac9) (w 0x2c02981b9183e 0x2c04b8921006a 0x2c4c052800b803a 0x26dc00540358006)) (q (w 0x18ec00540538002 0x24fc5a3405380a6 0x93c46740978f1e 0x1b5c4cd863900c6) (w 0xcb404b8b4509f2 0x15400580bf1792 0x2c31d803500a6 0x5e4503400b803a)))) (q (q (q (w 0x13c43a480da806b 0x2114029c937186e 0x210403380559096 0x162c0058003100a) (w 0x1fd402987f8813f 0x14e00087ff0fca 0x2fc4c3808b09c9 0x2c2c5809f00a6)) (q (w 0x97405c8b268117 0x14c27c808b006e 0x74005858b013e 0xa84459878c80a7) (w 0x21343e58639107e 0x1fa449b84f1064e 0xc41b80671096 0xca033c00b0002))) (q (q (w 0x19c00088010c72 0x22b405788bc8117 0x273c00a84f10e92 0x1cdc6c0409f89f2) (w 0x5d404b825d0706 0x2960a08b451792 0x139407182731705 0x155a057c0bf130e)) (q (w 0x27c46340bd806e 0x294059893e813f 0x2bc4308855186e 0x2c029809f11e2) (w 0x2c9a052c0670116 0x2f412e80970166 0x273c052803700a2 0x19c04f808b09f2))))) (q (q (q (q (w 0x14600e800b00a6 0x37fc6f283d10b69 0x1d1429a85d30c12 0x6c432882ff0e4a) (w 0xba43a489cf0eb2 0x13e427e8323064a 0x97449b8c3709e2 0x1fd42c5839700a7)) (q (w 0xc00585550fca 0x402887ff0fd6 0x273c191818e8117 0x97427c8937186e) (w 0x1fd43f28555013f 0x2c04587fb03e6 0x43f5800300a2 0xeb40ef408b803a))) (q (q (w 0x144052c00b0006 0x2cc580878e818f 0x30dc383893f083a 0x1440058c4710aa) (w 0x5402940b38116 0x13e43b189cf045e 0xc623858b09e2 0x2cc02885550016)) (q (w 0x2740284053818e 0xed412b87c0813b 0x1d6417f80f71a96 0x27c19183250fc2) (w 0x97449b891b09fa 0x14c45a8819114a 0x155400580030166 0x22c028809d0b16)))) (q (q (q (w 0x1441058053818e 0x14e02980671616 0x14c010c0030041 0x144070805280cf) (w 0x2c2c028820b00a7 0x14600e806700a6 0x142029c003005a 0x141402840678c6e)) (q (w 0x1a041a684788117 0x18d43d280a311f2 0x2dc46ed80370076 0x144029851d0cb2) (w 0x2004005853f06b2 0x45c029403b80ce 0xee01d809d80a2 0xac41dc887f00ad))) (q (q (w 0xec028800b11be 0x27e31d80508077 0x1e6a01dc01d0075 0x10445c8de30352) (w 0x218c36c83250196 0x24dc61b89cf0536 0x2c12e800309f2 0x2ce01d80671002)) (q (w 0x15c26480310249 0x237c041812d0642 0x2bdc3bc81d31536 0x44c07180a315fe) (w 0x19644d586cf025e 0xdc61f86a91246 0x28fc0e08481033a 0x1442a0881f183e))))))) (q (q (q (q (q (q (w 0x14c01d80b30016 0x2cc49080528077 0x27c0288c6f0076 0x15dc009403b803a) (w 0x1946f288d50996 0xf0c3d2841d0326 0x33fc55f8325162a 0x22e412e88991186)) (q (w 0x1b3c28e89ab0076 0x229c00584f10e92 0x2c1ac858b0116 0x14402986370a7e) (w 0xe9400f883c8027 0x1e6c47a87cb03ae 0x3384423825d0e6e 0xec0018c49109a))) (q (q (w 0x2f4057401f8016 0xec27c89cf1192 0x22c009801f0016 0x112427a401380ce) (w 0x4e009809c803f 0x2f6c4c34053814a 0x15e59382d5006e 0x2e427c825d186e)) (q (w 0x2e01d80530016 0xec00183ad1645 0x2fc57b40538026 0x1504311871280cf) (w 0x2c0298b0b00ce 0x18ec01d80510026 0x23c2005c01d00a2 0x1fbc3f984130482)))) (q (q (q (w 0x2c00180010fd2 0x1c441f40138c6e 0xee00580030fd2 0x4c00581371001) (w 0x104c0cc40138076 0x4c09b87f30fde 0x4dc400803b0016 0x1eb2009c00b0076)) (q (w 0xa84245878d0ea2 0xc42584f103b2 0x86201dc0130016 0x11fc240836f13f2) (w 0x2dc70e803708f2 0x2c47880bf0372 0x4a01dc0130076 0x1e92028c0030126))) (q (q (w 0x2f3c58a82690786 0x120415482d516d2 0x7ec23080bf0e0e 0x4c05f803b0c6e) (w 0x27e4444405380a2 0x11e423f848106de 0x6e403c8e1d006e 0xec31b800b00a6)) (q (w 0x3fc0288013017e 0xee01d86370016 0x20fc0058329113d 0x13c5a740538006) (w 0x14c19c80b705aa 0x8a445284fd1546 0xec001883f017e 0x15c27c403b8026))))) (q (q (q (q (w 0x4c02880bf186e 0x214201dc03b04ba 0x23fa027c00b1a1e 0x21446c2804f1a0a) (w 0x2de442840538016 0x26ac23c8c290866 0x1b3c36a84810e0a 0x313458a8cff092e)) (q (w 0x62202bc25d0016 0x104c12e8deb1032 0xec294805080cf 0x14417680718026) (w 0x792028c0130076 0x1e60058003005a 0x6a041c05111e2 0x222200dc00b017e))) (q (q (w 0xf0c3d284f9072a 0x2c31b80bf00ae 0xec03c80830036 0x6e028825d0026) (w 0xc63c8deb1095 0x7ac35540798016 0x19041e180531a0a 0x2144443804f1bd6)) (q (w 0x2fc06b825d0016 0xec009805100f2 0x155402880670036 0x136026804f8036) (w 0x24ba029c00b1729 0x1e9401f8b270dee 0x14c31b80570786 0x13405f815101ae)))) (q (q (q (w 0x144009804f04ba 0x6e01d801b0016 0xf0c3ea821712ed 0x35c45081f30732) (w 0x14412e80bf02a2 0x6c41f885500e2 0x2c00180130076 0x40018b128027)) (q (w 0x44db80128007 0x56413487848003 0x26944cd8097179e 0x1c4c04689dd05aa) (w 0x4c05f89f5065a 0x13e436b80010006 0x18ec00940038016 0x4a001c0030037))) (q (q (w 0x6c00040218042 0xec0ba83548077 0xfe00980030042 0xc01d800b00b5) (w 0x322001c03f0042 0xc4ee8639162a 0x6c009800100d6 0xe17e8001803a)) (q (w 0x13441c4860d091d 0x30a4060838f09a6 0x356c58688d9132a 0x7346d2869113aa) (w 0x1b3c38a87490de6 0x116c00084f10a3e 0x169c52c83a5077a 0x14fc1b581950b4a)))))) (q (q (q (q (q (w 0x3692005c001040a 0x7344ea82390012 0x1b3c1028a5908b6 0x2c00084f10e2a) (w 0x2600080c30c7a 0x4004853f01bd 0x2e1c580008013 0x2600080090212)) (q (w 0x13b42ee82250c65 0xcdc17d84e711b6 0x2e7a009c0010202 0x15fc264876d0902) (w 0x1a445b483210636 0x13b414788430072 0x427682250002 0x6e00080090212))) (q (q (w 0x2d0c2f583870e75 0x25040088949012a 0x22844ea8901142a 0x1fcc452889f1136) (w 0x1d241f5801b107e 0x1cf433d84f10ec6 0x197200dc0090a3e 0x8661483ef01ca)) (q (w 0x1174587830d1851 0x30b201dc8810efa 0xbec27388db1772 0x40808337188a) (w 0x9cc31784c4807f 0x447a82b9074a 0x14cc01d88c0809b 0x140402685451892)))) (q (q (q (w 0x1c543678c390866 0x42427e875909e2 0x401f806303d2 0x17ac19582ce8077) (w 0x252404a855b0bda 0x28544a0812308ba 0x226c40789d51202 0xec41f88a5113e)) (q (w 0x6c082803f00c6 0x13c43b187490d9e 0x2428f873d0cf6 0x116c009803e8037) (w 0x86a009c0090036 0x211c3c686bb02f2 0x275416e82a1108a 0x13c436780dd167a))) (q (q (w 0x422d851f0cf6 0x19744028c348037 0x6bc16e82e507f6 0x3244460403b89e2) (w 0x307416b878b0656 0x115401d814d1096 0x2654614838f0826 0x18c59e89d51b4a)) (q (w 0x4c52c845b0036 0x13c43a487150d9e 0x82009c0010012 0x152442688011036) (w 0x119c44488f51686 0x1a1427887150a66 0x6bc28f867b09f2 0x4c31e40219186))))) (q (q (q (q (w 0xa64326875a8027 0x12fc07184330c6a 0x115447a83a5098a 0x30a401585330992) (w 0x206c44488c3132a 0x1a142788715109a 0x1d6428f86f309f2 0x23c61c403f89fa)) (q (w 0x4a026c001063e 0x14cc461404f8c6e 0x7a453c83a511ea 0x13c00488c90002) (w 0x1461438000809f 0x2029c3310001 0x8140004057865e 0x19e149800080b7))) (q (q (w 0x2035c1090001 0xc540004071820e 0x20e081800080f3 0x2045c0fd0001) (w 0xc7400040958632 0x27618d8000812f 0x204fc3370001 0xc0fe40a5863e)) (q (w 0x2ce0998000815f 0x205bc28d0001 0xcd400040b98622 0x2fe1998000817b) (w 0x2060c3130001 0x2a0c00040c39342 0x3264ad8000818f 0x7e2065c91d0001)))) (q (q (q (w 0x1c6c00040d78006 0x386181800081bf 0x9f2072ca950001 0xc1400040e78006) (w 0x3de09f800081db 0x207ccc230001 0x313c00040fb92be 0x3fe0018d1481fb)) (q (w 0x2080ccd10001 0x294400041038d7e 0x42668c8000820f 0x2088c0030c01) (w 0xd2400041139ae2 0x4666648000822b 0x208dce270001 0x20b400040f381e6))) (q (q (w 0x4b66ae80008253 0x2098c35d0001 0xd94000413386c6 0x4fe1b38000826f) (w 0x8720a0c4c10001 0xdac000414f8006 0x54e0a9800082a3 0x20aac1cd0001)) (q (w 0x36c40004159844a 0x1fe03f800082b7 0x20aec69d0001 0x8840004161994a) (w 0x5ae558800082d3 0x20b7c9c10001 0x65400041718702 0x5d61cd800082e7)))))))) (q (q (q (q (q (w 0x2069c0d30001 0xe7c0004177873a 0x5f64f8800082f7 0x20a6c14d0001) (w 0x144c00040dd81ba 0x60e376800082ff 0x2048c0910001 0x29e400040ad815a)) (q (w 0x63e11880008313 0x20c8c1b70001 0x80c000419583c2 0x67e00182128333) (w 0x20d1c6450001 0xc125400182ce 0xe001802282cf 0x66a011c6371191))) (q (q (w 0x8443c541a585d6 0x6a601280d7041e 0x117c07180a30cf1 0x1a1417c8037025e) (w 0x3dc0d241ab89f2 0x200402781aa81ef 0x35a0d2c0130c6e 0x6a401f41ab804a)) (q (w 0x18dc30288a71192 0x13e4342812f001a 0x200402680e30c6a 0x4c0278637034a) (w 0x2d92009c01d0012 0xefa01fc85f00f2 0xb22009c0130012 0x2da426382d50112)))) (q (q (q (w 0x23d40ce8321074a 0x240450a8939013a 0x23c405b806b1142 0x13e0f483eb00fe) (w 0x331413980790571 0x7a450a8939033a 0x23c4480803f1142 0x4c004853d009e)) (q (w 0xfe03580a48013 0x260098009016e 0x66a027c1b30271 0x7ec05980898342) (w 0x2dc01f80130012 0x2da2004c01d0026 0x2acc166401393aa 0x21c04780fd018e))) (q (q (w 0x31e5c288c0807f 0x59434885df028d 0x25ec23d856b0902 0x27c1fe808f010e) (w 0x4dc2d281790642 0x12f40ba81910266 0x1d207ec53f00b6 0x33407a889d07ba)) (q (w 0x5e405880190132 0xd3c37182d50d22 0x27408083210336 0x6605984f90dae) (w 0xf9c17081251109 0x1324319815907b6 0x1d627887150eda 0x25344528949113d))))) (q (q (q (q (w 0x2c7c2ff848100ea 0x2e402880870102 0x7400480fd0032 0x2c7c02e8d768033) (w 0x1c54028821f04da 0x2754190809d09e2 0x1b5c1a9878b14ee 0x17600c825309f2)) (q (w 0x116c04f872d0305 0x90c546805d028a 0x6600480fd0032 0x6404b809f0035) (w 0x225a00cc00901fa 0xe3c2098c290076 0xd3c6ad8da51b6e 0xc8404f8013084a))) (q (q (w 0x1d2438a84f90dae 0x41428e870b09e2 0x27407c8c948037 0x6429f80e10036) (w 0x211200cc01d0012 0x18f200dc6bb1312 0x25c446140198032 0x164c24183d50b96)) (q (w 0x22244ca8c29035e 0x1cf42788715048a 0x233c27e87590a3e 0x213409181108077) (w 0xec14b81850b56 0x13e436b802105ee 0x23240ab8549119e 0xee19080968043)))) (q (w 0x30c02ec0e9021d 0x2014420883d0f96 0xc8404f845d084a 0x37c03ac4f90dae) (w 0x133 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6567288609662730231831),(1,1072090532207275337998464704534),(2,76171514154715666390114352),(3,11142315362309238022189),(4,1035951074295660590),(5,129202951962670),(7,517972787932028935),(8,4464575966838048153607),(9,9150593966938469662752),(10,20267261987),(11,3925385819705525377156455075451391926396510235),(12,614087780985137544553326075950),(13,7261870230451604735226345251291174),(14,33),(15,16711590002),(16,2810231494007428457511008860060558303160516640),(17,16712024170),(21,100955857912324294663462923),(22,16711598134),(23,3689560502618242146318),(25,9150621011631817343006),(26,932341891030196270),(28,116562125750425),(29,11409768509),(30,355817357991657489),(31,120409141174426),(33,9335110971468171911282),(37,111233499189733038693408785),(38,1053962723153756314),(39,101167352061998),(40,1482931),(41,16980091061),(42,5030607089133721492664278495543328),(43,12685058205),(45,15771983918),(46,2028481148541439834960613202976797),(47,932357283320610930),(48,130872344540039350153633817),(49,1277980),(50,1585320401322639377),(51,1466482),(53,1794203),(54,96723216208173269390843936),(55,15100993650),(56,14698143899),(57,7969407821038171185178),(58,5132063713876789023874158493966368),(59,130869909538296972857040910),(60,12013887643),(61,136904701501593),(63,12281856078),(65,1302683),(68,136901479989416),(69,1286299),(72,1302574),(73,12215115830),(74,12617924778),(75,12617859226),(76,42041865944076539177931050846090174496),(77,123709555335369),(78,12617924762),(79,16980091037),(80,15772475506),(82,11946770586),(85,886435798332492460422089949199),(86,129208119345198),(87,1342130966025822218),(89,11611234350),(91,1499315),(94,16980091053),(95,12684992669),(96,12684976283),(98,12322888955435275247623),(99,9150639029324633497699),(100,11409768562),(101,1540266),(102,954876934013198478),(103,100949106322925775902466055),(104,126457662873714),(105,16644849778),(106,247613398103517349159771635746),(107,207189775000616966),(108,3689704624953277808671),(109,911160442831256894226009890850),(110,1117006518450847790),(111,12617728114),(112,1058470171877425198),(114,16376103026),(115,168229104672791),(117,69823546688956921161187359),(118,129203757498414),(120,16711942240),(121,129204898447406),(123,810741401750978606),(125,103366375325810),(127,91284894117780385517895718),(128,139100369076378),(129,12617883694),(130,74962034928284578324758560),(131,1135031363327942770),(132,1482909),(133,7505377983706775189522187048247346),(134,1288047087694594070),(136,30225396227354094496661532),(137,1139533863711998048),(138,95117487751214),(139,16711606386),(140,1507511),(141,12617965722),(144,119309226369078),(145,175925551767584),(147,97020761649607368019206182),(148,12617752690),(150,1135006074090520730),(151,1288047087694594062),(152,128654807089199),(153,129205233991726),(154,104581381609640746623402010),(155,129204562903086),(157,8486511180284925698087),(158,118761551609970),(159,1058470168857100334),(160,12684951709),(165,10551947455322220773387),(166,136349039394862),(167,34458075460063491642376224),(168,129758144512046),(169,129203958825006),(170,1441281077133295648),(171,579425459663894030720105799722),(173,1802459),(174,139103456174248),(175,10551947481160811274251),(176,103364764582030),(177,1121523314097201198),(179,262474420197709230964178378775),(180,100615649935474),(181,16979959978),(182,10551893424771143294983),(183,1851506),(184,1058446529088340014),(185,138554237534254),(187,8523418179786486661166),(188,113809185431598),(189,9150620981943056924718),(190,12148097178),(191,16979828850),(195,199018853261347),(196,1794250),(197,13578425000093626638381),(198,14905419600110310195234),(199,1058472368484237358),(200,129202952192046),(201,202317388062737),(202,15772000413),(203,1013429216861216791),(204,71032435610610043953504302),(205,12081004712),(207,896300930824261719804348547078),(209,139100167577754),(213,207189775000657926),(215,66526963638304),(218,127004935774254),(220,127005875298350),(221,856725237389638863758578597914),(222,123705461252246),(232,164379270135814),(236,1008919578443186230),(238,126457663119474),(239,8671010159969080066095),(241,6714970653592272502815),(242,1117005969499742240),(250,32342455257719094366240774),(251,458799),(253,136901479964718),(255,614087779435304764047528214560),(260,128654404575279),(290,203417369485362),(291,193140409412957761349448032266),(294,3758350353),(296,93469629595694),(303,9298212978622352441358),(309,97318390079534),(310,97318121644078),(312,12148154512),(319,1116992773346951200),(321,3154427918),(322,12349530293),(325,12148170866),(328,12282388594),(336,1855549573439946769),(338,129208120205426),(339,1135011021960126620),(341,767611684168065468537604784168),(344,136904701501582),(360,911230258850755473722701373472),(361,103915459821614),(367,1193225997186932651774779505996663598293901322),(376,3579064710501329395744),(379,11807051214343889190944),(380,1035927981263011886),(384,1040428282355720238),(388,1117019716348993582),(395,66524480462880),(416,53330005327897),(421,2028377149487147582856308617043978),(429,1121523315976249390),(431,126457663119407),(438,14228750536),(442,1044962122310950958),(444,1040455770146414638),(445,1002817873374779577945752330262),(455,202316918300751),(456,486447589735653418),(457,1135020358949396495),(464,9150625516329815359534),(467,1992401495543645290502),(489,53332421509149),(491,113813212414094),(508,128657558978714),(512,936862535235256395),(530,9150404802557564420126),(543,8043708210992822616093),(544,120410819158130),(546,14698569842),(548,1728626),(549,130872971697813208642543630),(557,123155906789409),(558,1441218405239021600),(559,17594266599438),(561,14508844000472858901004302),(564,2066251526631850164238),(568,127007485796494),(583,36271464338120168576712728),(588,960673812940915499691307376719),(590,16711803081),(594,15168397426),(595,9150593919656718098464),(603,30790016974870),(632,413),(636,432),(638,420),(641,30226724568569435916591133),(645,69519064483545852848431127),(646,129208119713906),(653,416),(654,428),(655,424),(669,129208120270962),(670,15705358563),(671,15436898419),(672,15705333875),(673,9150404802556692004894),(679,76171477175660780352585842),(680,14564294809),(695,1504255607157866510),(717,224852409663494),(749,1747451636638908488),(751,544988887131815968),(754,134154512908402),(760,112443752355270242096021554),(761,136905641074802),(762,16376021106),(763,139102516559986),(764,517972787932479526),(769,213857293385734),(777,14942272545964605792262),(779,126456119107681),(787,1040451924539949206),(794,17594266632214),(799,50180385232885341968731617219062284294),(801,1823983689890258959),(803,3288653839),(806,14351814606019314769930),(809,1135033558055452728),(810,3449143),(812,3514655),(816,23575750736071234615853062),(818,14315123789751940145186),(829,3481959),(832,16711885004),(833,11031603344631304355874),(834,3547423),(837,1013430327245922507),(840,136351656902713),(845,123314123386406114666217497),(849,127007485771890),(857,3383607),(861,13208413755560050876454),(862,3547447),(868,4243233078741328805926),(875,3547457),(887,96768433111086),(889,3481935),(890,3514703),(901,3514715),(905,14161477815),(917,1269849),(926,3481963),(927,30225064149929771279663110),(938,15503843483),(939,3416435),(940,3449203),(944,9150296712870456139806),(947,9298276030116244635762),(948,127007485771918),(954,66527433523256),(957,10604478497),(958,66524144861216),(965,4026925088),(976,481935193277063238),(979,583966414772609378673503750622413647503383),(991,12415524896),(1041,8707921672962383143112),(1042,355810211233259542),(1050,436899196801646618),(1068,123709890977992),(1098,1013393482733314071),(1105,1139534415481421978),(1109,1067469673812541582),(1112,1040455772629549103),(1113,10671595665),(1126,17594266632206),(1142,1360112928807968785),(1144,136354878382177),(1146,58830449360938),(1148,1058459725644046478),(1150,14497235097),(1152,1117019166458323040),(1153,126457662849138),(1154,252227419736555537),(1169,3383599),(1170,12683960352),(1172,66524144853024),(1179,4026916896),(1184,113648177664786774172270688),(1193,66527366348848),(1195,15167873138),(1198,11142297321521979711530),(1200,175925618925600),(1205,101167352135703),(1208,109412029908202684592807978),(1210,8486322008206566809616),(1213,123155906691105),(1216,13288824982),(1220,1396182408629731366),(1223,10551974489564368805902),(1226,53332220174368),(1229,15100739608),(1236,139100435710006),(1243,15100788766),(1244,10551893420373096783894),(1246,3481903),(1247,138554371711148),(1255,3547439),(1258,1117015865104793657),(1266,409845160357371918),(1268,96768432914478),(1271,355810211233259546),(1274,126457931743382),(1275,3383631),(1278,1058472920119394418),(1283,96768164479022),(1285,1612355193964904486),(1290,8634112177563386011744),(1298,3481969),(1305,8486484158686758821927),(1310,139103389261938),(1313,6973639401789924311054),(1321,136349642858551),(1323,16375832690),(1337,1053962173465280654),(1339,1116992773749678110),(1355,4206308054953573843016),(1360,995408780903792754),(1361,3449191),(1376,53332488618016),(1377,981897974974726225),(1386,136354945843407),(1392,12986944727088460570656),(1395,1121511768352768114),(1398,3652689537967054733318),(1400,124807925784691),(1403,127007687565462),(1406,1139539913509298381),(1422,927828391167139870),(1423,1769651),(1429,117108257243250),(1434,12349530290),(1436,14094090329),(1441,1612355193965133894),(1444,136905641050262),(1458,1053962723153625202),(1460,4026990624),(1467,1135026963334570077),(1487,1769670),(1511,3758489632),(1512,409871001766641678),(1521,1116993324847669278),(1538,139098825392161),(1543,139098825359393),(1551,15503917263),(1554,12322906976431257542726),(1556,1585320401323024416),(1563,3758481440),(1567,166029410222094),(1572,8634112154473641828406),(1574,1135030266030686301),(1582,1657391190574424111),(1591,16711401502),(1596,927841585306673206),(1599,7600878300365559554063),(1614,828762948696850455),(1632,14508844000472858901004305),(1634,12282380454),(1643,8486430115490425069607),(1647,8265123242997524987979),(1650,12683968544),(1653,69518842685763405895426071),(1654,123155906756641),(1658,9150620988537844391975),(1663,175925887361056),(1667,23878056036510077672480790),(1688,1139539912234213546),(1704,9150593980134220038176),(1724,3579082724899838877728),(1735,1612345298024603689),(1746,1117005969499996217),(1755,104576031436796394391986205),(1758,108203104088588605979025455),(1771,127008761389254),(1772,1040456322586566806),(1781,544988886594871328),(1791,202317388120111),(1796,1612398076126617698),(1799,166029410254886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2565788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x27c3f084cf00b9 0x37c40c88b50642 0x17604c87ff112e 0xd205cc17f08b5) (w 0x2f3c3cb819d04a6 0x203c4ea824d029e 0x17441f87f31136 0xd600c80b90012)) (q (w 0x17600c80090131 0x5c61482df0c69 0x354444388970056 0x22d440c87ff1096) (w 0x1a1438a86f500ba 0x13e4278851d020a 0x7402d80350012 0x48c1518aec80bb))) (q (q (w 0x20fc009801102be 0x1a1436b889f114a 0x250405c809989f2 0x23d427885ab0ec6) (w 0x22844458cdf0722 0x16c02e87f310f6 0xd400c800903d2 0x116c03a817a8033)) (q (w 0x6404b8009013e 0xc8404f845b0026 0x4e31e8019012e 0x177a00cc38f10f9) (w 0x4ba01ac2dd0e56 0x1fa44228c490156 0x147c33d84f90d0a 0xd602d80e3006a)))) (q (q (q (w 0x6000836f0bf1 0x212c463863514e6 0xd43ff814d1182 0x4c03c80e30012) (w 0x3824539403580b6 0x4bc46180370a66 0x147c33d84f90d0a 0x14f40b7405d9002)) (q (w 0xd405cc05b0157 0x1d40654035803a 0x5cc07ac0dd0187 0x17446440f98a7e) (w 0x38c00480f901ea 0x17601a80dd0026 0x1d407ac0670129 0xd402e800901ba))) (q (q (w 0x20ea01ac01d0c7a 0x176422883d12e2 0x2b042f484c90c65 0x1d8c2de85bf0c22) (w 0x1df416e85a709e2 0x221c4b8889681f3 0x55c02e80f91182 0x16c0608021020a)) (q (w 0x147c39e801303d2 0x67a02ec0350012 0x225c31a80a90056 0x1ffc4258887018e) (w 0x1a1407181050186 0x1cf428e86f509f2 0x14fc070805d0a3e 0x1760048013006a))))) (q (q (q (q (w 0x35c107821106a1 0x18d409780a9004a 0x174400884d0042 0x13e436b868501c2) (w 0x4c07180090a7e 0xb444224021806a 0x162c0aa8da505ba 0x1d2438a84f90dae)) (q (w 0x5340c7402589e2 0x176a012c035004a 0x120c32686610752 0x61c2ca85df004e) (w 0x147c39e80f905ba 0x3427882a1035e 0x9c13181aa804f 0x2a5a013c00d0efa))) (q (q (w 0x20f40dd8483106a 0x18d4097802703b2 0x147438584f90d0a 0x6bc27887490032) (w 0x3e42ba85c2804f 0x9c3f487f9163a 0x13c43a4810500ea 0x30a401582de804f)) (q (w 0x354444388970c6a 0x9c40c87ff1096 0x1c543a486f50032 0x13c428e81050d0a) (w 0x94010803509f2 0x86004801301c6 0x226444487a70269 0x233c31a851d0e16)))) (q (q (q (w 0x940108801109a 0xd400980e30012 0x191c5054021803a 0x29cc4ea836f179e) (w 0x19ec0978037031e 0x2427c851f0d0a 0x227c45287f301c6 0x9600e80210026)) (q (w 0x25041318099033d 0x1d8c39e835302be 0x444ea86d70d0a 0x228427c84f10a3e) (w 0x222c44f88a5107e 0x674076401190f6 0x19ec097855d006e 0x14c427c851f0d0a))) (q (q (w 0x227c071801101c2 0x1fcc012801d1202 0x4600480130042 0x2c7c00040138c6e) (w 0x23243e184a108fa 0x117c4c780018146 0x14fc0b984f90d0a 0x198425680648043)) (q (w 0x2324299800f11ea 0x7a427887151036 0xfac010803705f2 0x2264077853f02e6) (w 0x2010c8c3109a 0x434461884d014e 0x5cc27c86850042 0x4400488010a7e)))))) (q (q (q (q (q (w 0x2d2452b40018026 0x21402d80c9011a 0x44000805b0192 0x1582000c0010156) (w 0x18d424782bb070e 0x30a457080170996 0x22644618889132a 0x1c5427c86851036)) (q (w 0x147c33d851d0dea 0xb6c27887490032 0x14c427c86d702aa 0x4426860502e6) (w 0x5e00880090026 0x5b461486030931 0x2324444899502be 0x1c5427c86851036))) (q (q (w 0x226427887490032 0x44008017109a 0x600e80090026 0x600080f10021) (w 0x2a43238613025d 0xaac16089890d2e 0x4635e868505ba 0x230c4648533033d)) (q (w 0x1a140af851f0e7a 0x185c06e401389f2 0x54a00bc05b01c2 0x5cc08989e5006e) (w 0x25422d87d50a7e 0x407980b70116 0x2444587f300b6 0x4004853f002e)))) (q (q (q (w 0x3840ae863c802f 0x1fc0b880fb07d6 0x4004805b002e 0x117c16a8c9c802f) (w 0x1e5c4bd80b7049a 0x674539803702f2 0x19ec5a186bb06de 0x285445087f30a3e)) (q (w 0x5c478889f114a 0x5ea00cc0010012 0x36dc0f487e10116 0x225c44388c712e2) (w 0x147438587ff1182 0x2430b851f0e7a 0x8600c80170002 0x67c023837317a1))) (q (q (w 0x337c43d801d02be 0x227c44588a1142a 0x1a1439e80210fe6 0x5c00c84f90a3e) (w 0xfac0ee40178012 0x400b801980fe 0x8631b8172802f 0x222011c53f0046)) (q (w 0x960fd8179022a 0x16ac6c7829b0221 0x64c126878b07a6 0x206c3d28269083a) (w 0x147c33d84f10e92 0x64c3cc40278a66 0x18dc01280270a92 0x18dc44c84f10e92))))) (q (q (q (q (w 0x200431b88c30046 0x400b801d0c6e 0x5c31b88a70012 0x66c05e81028047) (w 0x1e841b98012804b 0x232444c88890826 0x2431b88011186 0x5c29f80210046)) (q (w 0x14cc062819e8027 0x1bd439e815f0756 0x21ec28e851f0cb2 0x1fcc44f888b1142) (w 0x84011801d0026 0x6400b80090a7e 0x2162000c0910002 0x6240ad868b0136))) (q (q (w 0x16c1fc40098002 0x56c45189be8027 0x1340a8813f088e 0x2429f80010026) (w 0x135c22084c28013 0x1d9c005853c802f 0x400b84451146 0x5e0be80f68017)) (q (w 0x5ca004c0090015 0x2005c53f0c72 0x117441e40198c72 0x8e17b88ce8043) (w 0x13c4367809d0642 0x12042ba810a804f 0xb740c086530022 0x233c426801b0efa)))) (q (q (q (w 0x21c0cd81c31192 0x2264013827300a2 0x1af400c80b31002 0x1d6428f867b09f2) (w 0x24000800b09fa 0x5ec01d82f68013 0x2431c84f10d9e 0x32405c80098002)) (q (w 0x6f444a40098012 0x38c00086350146 0x2400c8801109a 0x7a404b4009803a) (w 0x431d80088017 0x13c0cd40098122 0x15c05f8b6905aa 0x46004811b0642))) (q (q (w 0xb5405b82850259 0x46c190801916d2 0x4600e80110012 0x1964097800d0c69) (w 0x2ce4329400d8a3a 0x2cd416a82c7011a 0x4403c8009198a 0x25200cc019119e)) (q (w 0x25ac31a401b8642 0x1b5c1a782d517c6 0x44071801b09f2 0x4200cc0090032) (w 0x26dc0a480630116 0x2405b80010032 0x604880010c76 0x4dc004c54115aa))))))) (q (q (q (q (q (q (w 0x18f431585f48023 0x12442a74019813a 0x6431c8c1f0892 0x460008011013a) (w 0xdc0a689e50041 0x6d400980630742 0x408081a30336 0x13e436b85410166)) (q (w 0x4dc0088321084a 0xac0b6873e8037 0xb5c13188b51032 0x11744ea8da50392) (w 0x6c4268b690f16 0x1bd432c8321084a 0x4427c86d70a3a 0x18e40114011813a))) (q (q (w 0x4427c86d70642 0x4600c801d013a 0x740088639004d 0x16c0044011814a) (w 0x15bc31c89d48033 0xdbc24087751b4a 0x2c7c2b98037029a 0x6d41ba83a10ae2)) (q (w 0x2cc00080510336 0x16c28e86f50a82 0x225424d8b1e8037 0x200442682dd096e) (w 0x6400d863d119e 0x44033801104e6 0x9b457b80588037 0x64400080250602)))) (q (q (q (w 0x6c043817d011e 0x23c57b40218022 0x37643774023810e 0x23c099819b044e) (w 0x840b9808702fa 0x8600080110036 0x164010826d0601 0x4400081910046)) (q (w 0x66a004c0090036 0x532008c16b02fa 0x25c00b832105ee 0x13e436b801b0022) (w 0x94413680588023 0x2400881b50602 0x2600e801b0002 0x26004801b0191))) (q (q (w 0x16ec1c8401180d6 0x21ec4458615184a 0x18e46a888a113aa 0x13c43b1851d0dea) (w 0x229c0cb8634802f 0x48421f80171002 0x18c23c836f0902 0x214045808d08fe)) (q (w 0x6400481e901c6 0x6600e801100b6 0x2200dc08b08b5 0x5a010c0010eaa) (w 0x11fc240836f087e 0x214046806308f2 0x2406081e90252 0x4400c802100b6))))) (q (q (q (q (w 0x13e4030884c802f 0x18f424d899b1002 0x23423c847f0ad2 0x40048957010a) (w 0x5e00e80170032 0x54a00cc7550001 0x96180826d00b2 0x44070815d0195)) (q (w 0x400b8021004a 0x94401b88cc804b 0xae0428980804f 0x38c013803595e2) (w 0x5c01080e11002 0x4601280110012 0xde40cd80530195 0x5c0b580010a82))) (q (q (w 0xc8406540118022 0x27a40a6884d062e 0x233a012c011002e 0x94129884d0efa) (w 0xaa008c01d0022 0x9637789570ad2 0x240008011002e 0xa2c6728094804f)) (q (w 0x94c136826b0336 0x460088017004e 0x6d40cd82d30195 0x164013827104a2) (w 0x5c00080210022 0x44045877a8023 0x2dc0bb40098012 0x24184854100b6)))) (q (q (q (w 0xa4466240118002 0x400481b90022 0x46eb8b9e8013 0x41bf805b0a82) (w 0x1ca009c0130023 0x10fc561848101d2 0x5e40088a71582 0x18c0088013189a)) (q (w 0x144080863b0212 0x16c2a0835b0336 0x7405980010012 0x5a009c06b0023) (w 0x22c0318c4d0eaa 0x4431d86370026 0x18ec00d80090002 0x189a008c0090022))) (q (q (w 0x40528087011e 0x8c09b40138022 0xdfc6eb40178002 0x5c2a08001183e) (w 0x6540cc819a802f 0xde40a080968037 0x44000801b0a82 0x11fa00dc0170026)) (q (w 0x21c15386ef15e2 0x5cc09b8133011e 0x6c00880090c6e 0xb4c01b825e8037) (w 0x25c00486370336 0x44000854106f2 0x4e00980170036 0x5f4009863b0011)))))) (q (q (q (q (q (w 0x4e00c80118022 0x4bc01b803501d9 0x2004071851d0cb2 0x4d200bc63702e6) (w 0x18ec28e870b189a 0x1ac045801701c6 0x2431b80110026 0xdfc0b14011803a)) (q (w 0x47a009c0010012 0xc40f38a0700d2 0xf43d2401784da 0x1f400b88011112) (w 0x17cc23c836d0146 0xdf42f28ae70c32 0x58c31b8aa10892 0x40048585036a))) (q (q (w 0xd0c0098b65078a 0x18dc06f80670642 0x2cc0cd8011015a 0x4406480010012) (w 0x2345a480e48027 0x4400480c1010a 0xd0c07a40178026 0x601280008033)) (q (w 0x6400082270205 0x4c00486370116 0x2400f8011002e 0x12da000c0910022) (w 0x13f432a82bf0a16 0x301449b80008013 0x22008c321013e 0x48457e85510d22)))) (q (q (q (w 0x14fc0008b1f13ea 0x274047808704e6 0xfc04e40098022 0x442009c01d124a) (w 0x28cc09d829b0a06 0x383c00a8c37038e 0x147c4de8543126e 0x51408e845a802f)) (q (w 0x8241068223002e 0x2741398081048a 0x1d5c00980110c72 0x7a400080090a36) (w 0x233c494884c8013 0x260048001003a 0x4622f8167025d 0x24000803b126d))) (q (q (w 0x3fa004c637003a 0x230a009c2110d06 0x147c4de825d12ba 0x213449b83210016) (w 0x9dc16b82be8017 0x4004800a802f 0x19343324009803a 0x4400b82c30082)) (q (w 0x206c45c82dd0efa 0x195428e8659119e 0xb0a005c1a709fa 0x5c3be86650c9a) (w 0x19546d2887d1016 0x46020804909fa 0x6600a88b50c7d 0x258416c80131c1d))))) (q (q (q (q (w 0x26a2009c25d126e 0x100447a401b81b6 0x254c11b836f0812 0x147c33d86bb1686) (w 0x26f411d401f806e 0x74405740218a3e 0x22ac41140238052 0x11e434084930772)) (q (w 0x162c005849d011a 0x4bc01b86350146 0x4071851d0cb2 0x974091863e8017) (w 0x21f4405801719fe 0x3446181a70016 0x24071853f13de 0x147c4de84f10d9e))) (q (q (w 0x200400084fd0caa 0xaec31f400b909a 0x33fc12e812305ae 0x204c454802592c2) (w 0x9740918018804f 0x18dc49b80171252 0x1b3c0068027034e 0x195428f89bd09e2)) (q (w 0x4005863509fa 0x4a00cc00901c6 0x26f432a8029802e 0x13c428f84fd0d9e) (w 0x69c3fa87e50b16 0x6600080190ff2 0x1d2461b801b126d 0x2104402858b09e2)))) (q (q (q (w 0x640058001108a 0x17e42bb82468017 0x9c00040199b7a 0x660d380188037) (w 0x5400c88ad0051 0x4bc020801b034e 0x38c31a89ef001a 0x1a144e784f10d9e)) (q (w 0x13f455184f90d7a 0x73c0fa400d8002 0x36f40078233179e 0x5c36484fd1546) (w 0x30fc27c86bd034e 0x1fec0d384f9139e 0x2400687f90fea 0x17c2006c00b0002))) (q (q (w 0x974073829b003e 0x13c43678961126e 0x211462484fd0eb2 0x1ac44f7883b108e) (w 0x4bc31a86430eba 0x13e4342800901c6 0x1fa4402800b0002 0x21f40124009801a)) (q (w 0xdc31a80a30ed2 0x13c43678049008a 0x2e27c89cf002a 0x3639a818b0319) (w 0x8d43be400f8c26 0x4602488870022 0x200bc2350585 0xa0c00040199162)))))))) (q (q (q (q (q (q (w 0x6c15d89608037 0x6e22f84f10d9e 0x18dc2a1401f8002 0x4400f80258002) (w 0x4631b8001004a 0xdc2388a53186d 0x9400480010036 0x5a008c6370022)) (q (w 0x294c27c827f0d7a 0x20140178000802f 0x1fa40008c7f1082 0x48460f80110037) (w 0x78a008c0090022 0x7c400402584ba 0x83c011401f8022 0x2011c23d047e))) (q (q (w 0x7e008801f0726 0x7c008c0111001 0x9e2a08018803f 0x10cc2eb82bd0045) (w 0x5400c8af70a62 0x1d6405180a9025e 0x13f422f8659139e 0x162c000851d09f2)) (q (w 0x11c400b4019804e 0x2400f80010562 0x4005812b006e 0x44004801f0032) (w 0x48460f801b0023 0x2092004c0090022 0x4602484f90896 0x4200bc7bf0231)))) (q (q (q (w 0x5c000401184ba 0x1a6c1d340098012 0x37fa00bc0ef0b36 0x2200cc5470a92) (w 0xdc0104009803a 0x6e04b816103d2 0x258400fc2db0f85 0x8e0f280008043)) (q (w 0x24dc190825d0035 0x2404180090002 0xef40c44009803a 0x33b431b80228037) (w 0x14ec06940278c72 0x1d8417840298012 0x38c0b4402b8fe6 0x44dc812f0146))) (q (q (w 0x4024800900fe 0x20ea018c00900fe 0x28201ac7b305b6 0x30dc000403b8012) (w 0x201fcced007b 0x1fa2012c035004a 0xfc01287a905b6 0xc27c402599da)) (q (w 0x27f40838712806b 0xfe00482910a76 0x2134023c2db186d 0x9c012899b0002) (w 0x2f8c0154025803a 0x2403f82910c6e 0x428e86590062 0xc4400802519da))))) (q (q (q (q (w 0x33b4012851d0cb2 0x1fc0088000804f 0x2403740118012 0x1432012c027004a) (w 0xdc52140278012 0x40a1809d014a 0x9401389028057 0x9e01280bb0012)) (q (w 0x2894459804b0f49 0x23245bb892313ee 0x25846bc86cf0da6 0x1c45b24031803a) (w 0x7e00f80308097 0x1eca018c0470f6d 0x12c018801f0682 0x7412e86370126))) (q (q (w 0x240138001004a 0x1a440fb8000803f 0x9c31d801f004f 0xc61af8000803f) (w 0x12e00f86370052 0x13600080830261 0x2400f8291004a 0xa44026404b8096)) (q (w 0xfc018404d8012 0x7c012804b009a 0xfac03f8026803f 0xf2012c009003e) (w 0x7c1f5807f0d22 0x9e60786370012 0x13e43a4801900ed 0x24002403189e2)))) (q (q (q (w 0x241f5807f109a 0x9c00f800104ba 0x14f400484a4800b 0x11c01a87ba807b) (w 0xfe42680090002 0x11e3d480470fd1 0xa6c67582d90c7d 0x11400c8015109a)) (q (w 0x24dc0188749139e 0xfc27884f9186e 0x2400f83eb00fe 0x4023800104ba) (w 0x2400f83eb00fe 0x740128005004e 0x9616b8012800b 0x24c27886cf0041))) (q (q (w 0x400483eb00fe 0x1631b801f000a 0x1fc0028691186d 0x7c000800907d6) (w 0xd40004005803a 0x24152401f8012 0x26f436780248043 0x1400480d0804b)) (q (w 0x222200dc01b0042 0x8645c881b01b2 0x147c61b81a70049 0x32012c7f909e2) (w 0xaec0d38a3306f6 0xb5c00c80150026 0x1b3c3a489bd05b2 0x147c61b89370cb2)))))) (q (q (q (q (q (w 0x18142c5851d09e2 0x18dc00d884d0002 0x943f4400d8076 0xec00687e50fea) (w 0x792006c58b0002 0x34004800103be 0x33d468388868027 0x1acc66b82c2804b)) (q (w 0x258423486cf0092 0x9612e802505ba 0xdbc2a8813d0071 0x1e8c01b856111f2) (w 0xc66084630e62 0x1400088c119ea 0x17dc01c40038012 0xb044ba827311f2))) (q (q (w 0x1b3c01b86b30586 0xb744b0890508d2 0x9402185310006 0x24000825d000a) (w 0x91c01b814a8007 0x15741b7857707ae 0x1aa455186590ac2 0x33d444b895d0d4a)) (q (w 0x961f588c11032 0x23b401b80cd12e9 0x1b3c4918e0f0476 0x7a401282dd12c2) (w 0x17c2988d310772 0x28c59580230086 0x6c00280090006 0x412e8013001a)))) (q (q (q (w 0x201442080548007 0x4c000858b0006 0x15d40934003801a 0x1fe43ff8961034e) (w 0x2400187e914ee 0xe0008013001a 0x21340008929119d 0x45a001c00d0006)) (q (w 0x44019400d8012 0xe001800d0052 0x24002844911f9 0xc009c0050936) (w 0x1ec0104003803a 0x6e31b8001000a 0x5446181a70c7d 0x1d244de80450032))) (q (q (w 0x147c01882d905ae 0x97461b893709e2 0xb400d86370002 0x3ac0f2401b98de) (w 0x425380090002 0x114007800a8043 0xbc091889705ae 0x24dc2aa8929186e)) (q (w 0x13c43a480190d9e 0x428f89bd002a 0x1a8a005c01b0042 0x31e400280090162) (w 0x2c41f884b1bd6 0xf4005c0010036 0x1c1a5400f8006 0x230416b8041003e))))) (q (q (q (w 0x24a461b802f0246 0x1b3c0368019002a 0x147c4de84f10e92 0x6c00580030002) (w 0xeac0678016800f 0x31fc41d812f08be 0x147c3798841100a 0x120c2d580d4802b)) (q (w 0xb940d781ff18ba 0xe461b83c705d2 0x140048a3d002a 0x211c42088050a7a) (w 0x1d24422883d1096 0x147432c800109e2 0x2c0018007107e 0x2132001c00f0036))) (q (q (w 0x2001c003000e 0xe00d80030a86 0x2c746f540078022 0x2403f83eb0ffe) (w 0x1c3f9800d0002 0xe009801d0006 0x2d403380830055 0x412e80050012)) (w 0x1d0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2565788 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3980 u62 62),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1053,(R Z2006 u111 111),Z3016⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z4108,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R Z1260 u9 9),Z2223,Z3464⟩,⟨Z654,Z1453,Z2384,Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u67 67) u97 97),Z2671,Z3886⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1107 82),Z2039,(R u128 Z3116 128)⟩,⟨⟨(R Z511 u66 66),Z4136,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1305 18),(R u107 Z2259 107),Z3536⟩,⟨Z720,Z1500,(R u128 Z2473 128),Z3765⟩,⟨Z924,(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨Z314,Z4042,Z314,Z314⟩,Z1156,Z2096,Z3318⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3591⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1550 u96 96),(R (R Z2539 u81 81) u97 97),Z3813⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z1901 u69 69) u97 97),(R u56 Z2878 56),Z3938⟩⟩,⟨⟨⟨Z362,Z4063,Z362,Z362⟩,(R u32 Z1196 32),(R u98 Z2151 98),Z3385⟩,⟨Z617,Z1404,Z2362,Z3639⟩,⟨(R u32 Z793 32),(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3989,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1072 u69 69) u81 81),Z2011,Z3086⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z4113 u62 62),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,Z1268,Z2241,Z3489⟩,⟨(R u73 Z663 73),(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3738⟩,⟨(R u18 Z887 18),(R u34 Z1802 34),(R Z2699 u120 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2046,(R u128 Z3215 128)⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,(R u82 Z1323 82),Z2276,Z3542⟩,⟨Z724,(R u32 Z1512 32),Z2479,Z3786⟩,⟨Z936,Z1855,(R u56 Z2756 56),Z3919⟩⟩,⟨⟨⟨Z320,Z4047,Z320,Z320⟩,(R (R Z1177 u95 95) u119 119),(R u107 (R u73 Z2106 73) 107),Z3323⟩,⟨⟨Z588,(R Z4161 u62 62),Z588,Z588⟩,(R Z1388 u95 95),Z2329,Z3603⟩,⟨(R u32 Z780 32),(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3943⟩⟩,⟨⟨⟨Z384,Z4085,Z384,Z384⟩,(R u56 (R u32 Z1202 32) 56),(R u98 Z2160 98),Z3422⟩,⟨Z622,(R u32 Z1412 32),Z2367,Z3649⟩,⟨(R u32 Z797 32),(R u98 Z1740 98),Z2636,Z3862⟩,⟨Z1023,Z1955,Z2965,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),(R u56 Z2017 56),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u73 Z455 73),Z4127,(R u73 Z455 73),(R u73 Z455 73)⟩,(R u73 Z1277 73),(R u107 Z2250 107),Z3496⟩,⟨Z703,Z1478,Z2446,Z3749⟩,⟨(R u82 Z907 82),(R u34 Z1815 34),(R (R Z2721 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z288,Z4031,Z288,Z288⟩,Z1129,(R Z2063 u120 120),Z3222⟩,⟨⟨(R u107 (R u73 Z542 73) 107),Z4147,(R u107 (R u73 Z542 73) 107),(R u107 (R u73 Z542 73) 107)⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3560⟩,⟨(R Z749 u31 31),Z1533,Z2488,Z3792⟩,⟨Z941,Z1872,Z2788,Z3926⟩⟩,⟨⟨⟨Z335,Z4053,Z335,Z335⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3328⟩,⟨Z606,(R (R Z1392 u95 95) u123 123),Z2342,Z3616⟩,⟨Z784,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u18 Z986 18),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨Z398,Z4093,Z398,Z398⟩,(R (R Z1234 u96 96) u120 120),(R u107 Z2205 107),Z3445⟩,⟨Z634,Z1428,Z2371,Z3682⟩,⟨Z808,Z1752,(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨Z1037,(R Z1979 u55 55),(R Z2991 u62 62),Z3971⟩⟩⟩,⟨⟨⟨⟨Z184,Z4013,Z184,Z184⟩,(R u18 Z1089 18),(R u56 Z2025 56),(R u128 Z3109 128)⟩,⟨⟨(R u73 Z489 73),(R Z4132 u62 62),(R u73 Z489 73),(R u73 Z489 73)⟩,(R u18 Z1297 18),(R u107 Z2255 107),Z3517⟩,⟨Z715,(R (R Z1495 u95 95) u125 125),(R Z2456 u64 64),Z3761⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z2732,Z3910⟩⟩,⟨⟨⟨Z302,Z4036,Z302,Z302⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2088 u9 9) u43 43),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u73 Z550 73),(R Z4151 u62 62),(R u73 Z550 73),(R u73 Z550 73)⟩,Z1344,Z2307,Z3577⟩,⟨Z755,Z1545,Z2513,Z3803⟩,⟨Z961,Z1881,(R Z2805 u120 120),Z3933⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4058,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u56 Z1189 56),(R u34 Z2132 34),Z3337⟩,⟨Z613,(R u32 Z1399 32),Z2357,Z3620⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1668 1) 34),Z2598,Z3837⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z2946,Z3954⟩⟩,⟨⟨⟨Z404,Z4104,Z404,Z404⟩,Z1242,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3458⟩,⟨Z647,(R Z1442 u96 96),Z2377,Z3691⟩,⟨Z816,(R u107 Z1777 107),(R u56 Z2654 56),Z3882⟩,⟨Z1044,Z1985,Z2998,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3981,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1058,(R (R Z2008 u111 111) u119 119),Z3017⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z4109,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,Z1262,Z2235,Z3465⟩,⟨(R u73 Z656 73),Z1455,(R u63 Z2385 63),Z3726⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2681,Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2041,Z3117⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R u18 Z1306 18),Z2262,Z3538⟩,⟨Z721,(R u32 Z1501 32),(R u128 Z2475 128),Z3773⟩,⟨Z926,(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨Z315,Z4043,Z315,Z315⟩,Z1158,(R u73 Z2097 73),Z3319⟩,⟨⟨Z572,(R Z4157 u62 62),Z572,Z572⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1552 u96 96),Z2541,Z3816⟩,⟨Z970,(R (R Z1903 u69 69) u97 97),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3939 u62 62)⟩⟩,⟨⟨⟨Z377,(R Z4064 u62 62),Z377,Z377⟩,(R u56 (R u32 Z1197 32) 56),(R u98 Z2154 98),Z3397⟩,⟨Z618,(R u32 Z1406 32),Z2363,Z3641⟩,⟨(R u32 Z794 32),(R u98 Z1736 98),Z2623,Z3858⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),(R Z3960 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3993,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1074 u69 69) u81 81),Z2013,Z3087⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4124,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u73 Z1271 73),Z2242,Z3491⟩,⟨Z671,(R (R Z1470 u31 31) u61 61),(R u63 Z2398 63),Z3739⟩,⟨(R u18 Z890 18),(R u34 Z1810 34),Z2700,Z3900⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4027,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2052,(R u128 Z3216 128)⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4142,(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,(R u82 Z1325 82),Z2281,Z3543⟩,⟨Z735,(R u32 Z1514 32),(R u128 Z2480 128),Z3787⟩,⟨Z937,Z1866,(R u56 Z2757 56),Z3922⟩⟩,⟨⟨⟨Z322,Z4048,Z322,Z322⟩,(R Z1178 u119 119),(R u73 Z2109 73),Z3324⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,(R (R Z1389 u95 95) u123 123),Z2330,Z3604⟩,⟨Z781,(R u32 Z1623 32),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u18 Z982 18),(R u34 Z1910 34),Z2912,Z3944⟩⟩,⟨⟨⟨Z385,Z4087,Z385,Z385⟩,Z1211,(R u98 Z2161 98),Z3424⟩,⟨Z628,(R u32 Z1413 32),Z2368,Z3665⟩,⟨Z804,(R u98 Z1742 98),(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨Z1025,Z1958,Z2968,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),(R u56 Z2019 56),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4128,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u73 Z1280 73),(R u107 Z2252 107),Z3498⟩,⟨Z707,Z1481,Z2448,Z3756⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z289,Z4032,Z289,Z289⟩,Z1132,Z2064,(R Z3228 u125 125)⟩,⟨⟨Z544,Z4148,Z544,Z544⟩,Z1337,(R Z2299 u61 61),Z3572⟩,⟨(R Z750 u31 31),Z1534,Z2499,Z3794⟩,⟨Z948,Z1874,Z2789,Z3928⟩⟩,⟨⟨⟨Z336,Z4055,Z336,Z336⟩,Z1182,(R u34 Z2125 34),Z3331⟩,⟨Z610,(R (R Z1393 u95 95) u123 123),Z2344,Z3617⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u82 Z997 82),(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z401,Z4097,Z401,Z401⟩,Z1235,(R u107 Z2211 107),Z3451⟩,⟨Z638,Z1429,Z2374,Z3684⟩,⟨Z810,Z1765,Z2647,Z3875⟩,⟨Z1038,(R Z1982 u55 55),Z2994,Z3972⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4015 u62 62),Z185,Z185⟩,(R u18 Z1094 18),(R u56 Z2028 56),(R u128 Z3110 128)⟩,⟨⟨(R u73 Z492 73),Z4133,(R u73 Z492 73),(R u73 Z492 73)⟩,(R u18 Z1299 18),(R u107 Z2256 107),Z3519⟩,⟨Z716,(R (R Z1496 u95 95) u125 125),(R Z2458 u64 64),Z3762⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1836 98),Z2736,Z3911⟩⟩,⟨⟨⟨Z308,Z4038,Z308,Z308⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2091 107),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u107 (R u73 Z551 73) 107),(R Z4152 u62 62),(R u107 (R u73 Z551 73) 107),(R u107 (R u73 Z551 73) 107)⟩,Z1349,Z2311,Z3578⟩,⟨(R Z772 u111 111),Z1546,Z2525,Z3805⟩,⟨(R (R Z964 u67 67) u81 81),Z1886,(R u56 Z2871 56),Z3934⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4059,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u32 Z1190 32),(R u34 Z2134 34),Z3339⟩,⟨Z614,(R u32 Z1400 32),Z2358,Z3632⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3842⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z2947,Z3955⟩⟩,⟨⟨⟨Z405,Z4105,Z405,Z405⟩,Z1248,(R (R u107 Z2220 107) u123 123),Z3460⟩,⟨Z648,(R Z1446 u96 96),Z2378,Z3696⟩,⟨Z818,Z1778,Z2655,Z3883⟩,⟨Z1046,Z1991,Z3001,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3983,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1064,(R (R Z2009 u111 111) u119 119),Z3071⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z4111,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u73 Z1264 73),Z2236,Z3467⟩,⟨(R u73 Z657 73),Z1464,(R u63 Z2390 63),Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2682,Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2042,(R Z3121 u123 123)⟩,⟨⟨Z517,Z4139,Z517,Z517⟩,(R u82 Z1316 82),Z2267,Z3539⟩,⟨Z722,(R u32 Z1502 32),(R u128 Z2477 128),Z3774⟩,⟨Z934,Z1852,(R (R Z2752 u119 119) u125 125),(R Z3917 u62 62)⟩⟩,⟨⟨⟨Z317,Z4044,Z317,Z317⟩,Z1167,(R u107 Z2102 107),Z3320⟩,⟨⟨Z575,Z4159,Z575,Z575⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨Z777,(R u32 Z1617 32),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u18 Z971 18),(R (R Z1904 u69 69) u97 97),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3940⟩⟩,⟨⟨⟨Z378,Z4079,Z378,Z378⟩,(R u32 Z1199 32),(R u98 Z2157 98),Z3399⟩,⟨Z620,(R u32 Z1407 32),Z2364,Z3642⟩,⟨Z795,(R u98 Z1737 98),Z2624,Z3860⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u56 Z2014 56),Z3091⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z4125,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u73 Z1273 73),(R Z2245 u43 43),Z3493⟩,⟨Z694,(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3741⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2706,Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),Z2055,(R u128 Z3217 128)⟩,⟨⟨(R u73 Z539 73),Z4143,(R u73 Z539 73),(R u73 Z539 73)⟩,(R u82 Z1329 82),Z2285,Z3553⟩,⟨(R Z747 u31 31),(R Z1525 u62 62),(R u128 Z2481 128),Z3789⟩,⟨Z938,Z1867,(R Z2778 u62 62),Z3923⟩⟩,⟨⟨⟨Z323,(R Z4049 u62 62),Z323,Z323⟩,(R (R Z1179 u95 95) u119 119),Z2117,Z3325⟩,⟨⟨Z594,(R Z4166 u62 62),Z594,Z594⟩,(R (R Z1390 u95 95) u123 123),Z2331,Z3613⟩,⟨Z782,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),Z2922,Z3945⟩⟩,⟨⟨⟨Z386,Z4088,Z386,Z386⟩,Z1214,Z2166,Z3437⟩,⟨Z632,Z1423,Z2369,Z3670⟩,⟨Z805,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨Z1027,Z1965,Z2969,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),Z2020,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u73 Z486 73),Z4130,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u18 Z1290 18),(R u107 Z2253 107),Z3500⟩,⟨Z709,Z1490,Z2450,Z3758⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4033 u62 62),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1135,Z2070,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4149,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1341,(R Z2300 u61 61),Z3574⟩,⟨Z751,Z1535,Z2511,Z3799⟩,⟨Z950,Z1875,(R Z2800 u120 120),Z3930⟩⟩,⟨⟨⟨Z346,Z4056,Z346,Z346⟩,(R u32 Z1184 32),(R u34 Z2128 34),Z3333⟩,⟨Z611,Z1394,(R Z2354 u62 62),Z3618⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),Z2594,Z3833⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨Z402,Z4099,Z402,Z402⟩,Z1236,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3452⟩,⟨(R Z643 u9 9),Z1430,Z2375,Z3686⟩,⟨Z812,(R Z1768 u43 43),(R u56 Z2652 56),Z3880⟩,⟨Z1039,(R Z1983 u55 55),Z2995,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4017,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1095 18),(R u56 Z2031 56),(R u128 Z3114 128)⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,(R u18 Z1302 18),(R u107 Z2257 107),Z3521⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),(R Z2459 u64 64),Z3763⟩,⟨Z917,(R u98 Z1837 98),Z2745,Z3912⟩⟩,⟨⟨⟨Z309,Z4040,Z309,Z309⟩,(R (R Z1154 u31 31) u55 55),(R u107 Z2093 107),(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩,⟨⟨(R u107 (R u73 Z554 73) 107),Z4153,(R u107 (R u73 Z554 73) 107),(R u107 (R u73 Z554 73) 107)⟩,Z1355,Z2320,Z3579⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1548 u96 96),(R (R Z2537 u81 81) u97 97),Z3806⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,(R u56 Z2872 56),Z3935⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4060,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u56 (R u32 Z1191 32) 56),(R u98 Z2145 98),Z3341⟩,⟨Z615,(R u32 Z1401 32),Z2359,Z3633⟩,⟨(R u32 Z791 32),(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z2948,Z3956⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4106,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R Z1256 u9 9),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3462⟩,⟨(R u73 Z650 73),Z1447,Z2379,Z3697⟩,⟨Z821,(R u107 Z1780 107),Z2656,Z3884⟩,⟨Z1048,Z1997,Z3007,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3985,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1070 u69 69) u81 81),(R (R Z2010 u111 111) u119 119),Z3085⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z4112,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u73 Z1267 73),Z2240,Z3488⟩,⟨Z660,(R Z1468 u31 31),(R u63 Z2392 63),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R Z2696 u120 120),Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4025,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2044,(R u128 Z3214 128)⟩,⟨⟨Z518,(R Z4140 u62 62),Z518,Z518⟩,(R u82 Z1319 82),Z2275,Z3540⟩,⟨Z723,(R u32 Z1503 32),(R u128 Z2478 128),Z3784⟩,⟨Z935,Z1854,Z2753,Z3918⟩⟩,⟨⟨⟨Z318,Z4045,Z318,Z318⟩,(R Z1176 u95 95),(R u107 (R u73 Z2103 73) 107),Z3321⟩,⟨⟨Z581,Z4160,Z581,Z581⟩,Z1375,(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨Z778,(R u32 Z1618 32),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u18 Z972 18),Z1905,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3941⟩⟩,⟨⟨⟨Z380,Z4083,Z380,Z380⟩,(R u56 (R u32 Z1200 32) 56),(R u98 Z2158 98),Z3417⟩,⟨Z621,(R u32 Z1411 32),Z2365,Z3644⟩,⟨(R u32 Z796 32),(R u98 Z1739 98),Z2630,Z3861⟩,⟨Z1021,(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3999,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),Z2016,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z4126,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z1274,(R Z2247 u43 43),Z3495⟩,⟨Z695,(R (R Z1473 u31 31) u61 61),Z2435,Z3745⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2710,Z3902⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R u82 Z1120 82),(R Z2058 u120 120),(R u128 Z3219 128)⟩,⟨⟨(R u73 Z541 73),Z4144,(R u73 Z541 73),(R u73 Z541 73)⟩,(R u82 Z1331 82),Z2294,Z3559⟩,⟨(R Z748 u31 31),Z1532,(R Z2483 u111 111),Z3791⟩,⟨Z940,Z1868,Z2787,Z3924⟩⟩,⟨⟨⟨Z334,Z4051,Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3327⟩,⟨⟨Z604,(R Z4167 u62 62),Z604,Z604⟩,(R Z1391 u123 123),Z2333,Z3614⟩,⟨(R u32 Z783 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),Z2932,Z3947⟩⟩,⟨⟨⟨Z392,Z4091,Z392,Z392⟩,(R (R Z1230 u96 96) u120 120),(R u107 Z2198 107),Z3439⟩,⟨Z633,Z1424,Z2370,Z3680⟩,⟨Z807,Z1746,(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z1032,Z1971,(R Z2990 u62 62),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R u56 Z2021 56),(R Z3097 u64 64)⟩,⟨⟨(R u73 Z488 73),Z4131,(R u73 Z488 73),(R u73 Z488 73)⟩,(R u18 Z1293 18),(R u107 Z2254 107),Z3505⟩,⟨Z713,(R Z1494 u95 95),Z2453,Z3760⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨Z300,Z4034,Z300,Z300⟩,Z1141,(R (R Z2086 u9 9) u43 43),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u107 Z548 107),Z4150,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1343,(R Z2302 u61 61),Z3575⟩,⟨Z752,Z1536,Z2512,Z3800⟩,⟨Z952,Z1880,(R Z2802 u120 120),Z3931⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4057,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1187 32),(R u34 Z2131 34),Z3335⟩,⟨Z612,(R u32 Z1395 32),Z2356,Z3619⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1666 1) 34),Z2597,Z3835⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z403,(R Z4101 u62 62),Z403,Z403⟩,Z1239,(R (R u107 Z2218 107) u111 111),Z3456⟩,⟨(R u73 Z645 73),Z1440,Z2376,Z3688⟩,⟨Z814,(R Z1770 u43 43),(R u56 Z2653 56),Z3881⟩,⟨Z1043,(R Z1984 u55 55),Z2997,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4018,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1103 82),Z2033,(R u128 Z3115 128)⟩,⟨⟨Z498,Z4135,Z498,Z498⟩,(R u18 Z1303 18),(R u107 Z2258 107),Z3524⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),(R Z2460 u64 64),Z3764⟩,⟨Z922,(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨Z310,Z4041,Z310,Z310⟩,(R (R Z1155 u31 31) u55 55),(R u107 (R u73 Z2094 73) 107),Z3317⟩,⟨⟨(R u107 Z557 107),Z4155,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1549 u96 96),(R (R Z2538 u81 81) u97 97),Z3809⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1900 u69 69) u97 97),(R u56 Z2875 56),Z3937⟩⟩,⟨⟨⟨Z353,Z4062,Z353,Z353⟩,(R u56 Z1192 56),(R u98 Z2148 98),Z3382⟩,⟨Z616,Z1403,Z2361,Z3635⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z2958,Z3958⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4107,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R Z1259 u9 9),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3463⟩,⟨(R u73 Z651 73),Z1452,Z2380,Z3703⟩,⟨(R Z829 u96 96),(R u107 Z1789 107),(R u56 Z2665 56),Z3885⟩,⟨Z1051,(R (R Z2005 u111 111) u119 119),Z3015,Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
