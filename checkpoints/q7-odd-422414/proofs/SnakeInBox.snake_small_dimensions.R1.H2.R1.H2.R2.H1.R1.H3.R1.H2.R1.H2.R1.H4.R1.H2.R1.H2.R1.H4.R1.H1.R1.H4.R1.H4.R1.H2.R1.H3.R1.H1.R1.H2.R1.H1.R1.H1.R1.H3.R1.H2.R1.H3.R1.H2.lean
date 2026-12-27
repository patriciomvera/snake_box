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
private def s2460996 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12482797626) (lf 548871) (lf 548871)) (lf 7315234859) (lf 1744981) (lf 3219847)) (node (lf 1728667) (lf 12685090997) (lf 990912328639266970) (lf 3440961)) (node (lf 14698373275) (lf 21475295264) (lf 133056612303075) (lf 3441009)) (node (lf 319523) (lf 6241755211) (lf 7315529777) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 15704342595) (lf 5033287691) (lf 5033287691)) (lf 26941189316623) (lf 16443482325) (lf 3293467)) (node (lf 1252030384833748998) (lf 101167352135846) (lf 6241755165) (lf 3342667)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 128108608643271) (lf 3506553)) (node (lf 56628540203047) (lf 44535523139599) (lf 134156727894226) (lf 10603487262))) (node (node (node (lf 81605370723237347941498886) (lf 133055537627226) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288670225) (lf 66526963769417) (lf 3211559)) (node (lf 48932092846101) (lf 66524279021593) (lf 6510338079) (lf 3539291)) (node (lf 1318945) (lf 5973352521) (lf 8121032745) (lf 3506559)) (node (lf 7046832169) (lf 53331750412361) (lf 134706483601589) (lf 12482723875))) (node (node (node (lf 114908697043081) (lf 133056342933606) (lf 114908697043081) (lf 114908697043081)) (lf 133603213615283) (lf 123709622395033) (lf 3359031)) (node (lf 50031738724379) (lf 103916399648939) (lf 123709890961569) (lf 3424615)) (node (lf 2214797329) (lf 58829979639883) (lf 129758144512170) (lf 136349106503696)) (node (lf 32438747504683) (lf 123709085524113) (lf 16712016089) (lf 15369355310)))) (node (node (node (node (lf 4764852231) (lf 12483076154) (lf 4764852231) (lf 4764852231)) (lf 11879686315) (lf 6241853525) (lf 3326211)) (node (lf 1243039680132481045) (lf 9002857885867424759956) (lf 120410617757850) (lf 3547567)) (node (lf 103914386186389) (lf 581699) (lf 893029) (lf 3539313)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 202317387923504) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 123159127523406) (lf 95118293082253) (lf 95118293082253)) (lf 97318524510375) (lf 14564352151) (lf 3359007)) (node (lf 100615985504407) (lf 100617260679318) (lf 123709890977949) (lf 3490127)) (node (lf 17044242358287) (lf 56630151012359) (lf 127558852821190) (lf 3375485)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 133605831098546) (lf 10603749406))) (node (node (node (lf 113811198828687) (lf 126458870415456) (lf 113811198828687) (lf 113811198828687)) (lf 97318524493969) (lf 12691900403601361141784) (lf 3244331)) (node (lf 119307280490633) (lf 136901614297257) (lf 12913153249393756454942) (lf 3318163)) (node (lf 53328528793629) (lf 14027399367) (lf 1049465172316979368) (lf 86871082516496)) (node (lf 11879653543) (lf 5436465169) (lf 1117027413064843444) (lf 1876003))) (node (node (node (lf 7674638247921714299016) (lf 136355683172466) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16308953267) (lf 51133398278219) (lf 3506487)) (node (lf 50031738707979) (lf 103366643826858) (lf 123709622460577) (lf 3178857)) (node (lf 88521357631641) (lf 99740291179273090748661770) (lf 1941613) (lf 95667712540696)) (node (lf 58827831861259) (lf 63228026200147) (lf 1121530463204868280) (lf 136351119769646)))) (node (node (node (node (lf 22541666230281) (lf 133053390143546) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 7852433429) (lf 3514795)) (node (lf 14295474325) (lf 31339772698647) (lf 6510321755) (lf 3293509)) (node (lf 121506572181645) (lf 630857) (lf 1941733) (lf 3309941)) (node (lf 1482925) (lf 13758980237) (lf 64329148424243) (lf 119857237147676))) (node (node (node (lf 112161730035853) (lf 128656685744206) (lf 112161730035853) (lf 112161730035853)) (lf 96768768688270) (lf 118761350283414) (lf 3522847)) (node (lf 1302679) (lf 3825655833) (lf 123709890863261) (lf 3277139)) (node (lf 88521357615255) (lf 127007486189767) (lf 127008761233574) (lf 3473789)) (node (lf 100067236446375) (lf 113813078204559) (lf 66528306159669) (lf 10604027934))) (node (node (node (lf 113261375897743) (lf 15436914790) (lf 113261375897743) (lf 113261375897743)) (lf 63225610018867) (lf 15101272265) (lf 3408175)) (node (lf 7969714099905612644488) (lf 1116994424628740264) (lf 53332555735073) (lf 3490145)) (node (lf 2214846481) (lf 14564335817) (lf 1630362445917470794) (lf 9664225296)) (node (lf 12416589993) (lf 5436416017) (lf 66528305946681) (lf 16643981347))) (node (node (lf 1237141) (lf 7852171315) (lf 12765570287955625000986) (lf 3391803)) (node (lf 102815008792731) (lf 103916399665309) (lf 1859683) (lf 3359083)) (node (lf 123705863954585) (lf 129207314784459) (lf 7315742797) (lf 113259898847256)) (node (lf 129204361732267) (lf 16309199059) (lf 25502318684) (lf 119858981978166)))) (node (node (node (node (lf 109962438312073) (lf 15033172035) (lf 109962438312073) (lf 109962438312073)) (lf 15906349229) (lf 14295916693) (lf 3490065)) (node (lf 1237015) (lf 1396146124410372118) (lf 6510321749) (lf 3342663)) (node (lf 8117288054694580748428) (lf 1876169) (lf 1612345848116297798) (lf 3408249)) (node (lf 1368103) (lf 15906611405) (lf 1666395641519685682) (lf 126454307012636))) (node (node (node (lf 43433863553039) (lf 14630559834) (lf 43433863553039) (lf 43433863553039)) (lf 3288719377) (lf 1777753) (lf 3260709)) (node (lf 31337759301653) (lf 8120639541) (lf 995415378645057692) (lf 3359067)) (node (lf 87971601793174) (lf 1646665) (lf 7047274537) (lf 3383707)) (node (lf 1384489) (lf 113813011087502) (lf 8121131061) (lf 133051511095326))) (node (node (node (lf 79724190736521) (lf 16242221170) (lf 79724190736521) (lf 79724190736521)) (lf 11289920813158069854242) (lf 14564270233) (lf 3162419)) (node (lf 7969822190145161560200) (lf 172627285393450) (lf 12986944728738600452128) (lf 3309923)) (node (lf 2214830105) (lf 15638012041) (lf 130307900334283) (lf 15369109520)) (node (lf 15637881001) (lf 123709085573321) (lf 1693419988130136120) (lf 113261375242286))) (node (node (lf 1269911) (lf 11363716797751741530132) (lf 121510733439131) (lf 3522875)) (node (lf 120409073885339) (lf 103916332482716) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 123705863938193) (lf 128657491853515) (lf 130307900154029) (lf 15369175064)) (node (lf 128654538801323) (lf 16309248211) (lf 2031840) (lf 126456051843126))))) (node (node (node (node (node (lf 548875) (lf 113262180548666) (lf 548875) (lf 548875)) (lf 3288702989) (lf 5973385299) (lf 3227907)) (node (lf 1728691) (lf 16443187381) (lf 120960977617050) (lf 3473729)) (node (lf 1286173) (lf 21475229728) (lf 1876069) (lf 3457393)) (node (lf 352291) (lf 6241787981) (lf 7047094321) (lf 86871887822876))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417126) (lf 14832803989) (lf 3375389)) (node (lf 10671562903) (lf 101167352135830) (lf 105180088500219139439820828) (lf 3359055)) (node (lf 1302559) (lf 1630279) (lf 128108608643239) (lf 3539321)) (node (lf 56628540137479) (lf 43435743043599) (lf 134156727894194) (lf 95668115193886))) (node (node (node (lf 96217938927759) (lf 136354072559706) (lf 96217938927759) (lf 96217938927759)) (lf 401449) (lf 53332287234073) (lf 3326247)) (node (lf 48932092911641) (lf 94300641405253634983526424) (lf 6376087631) (lf 3244381)) (node (lf 18144022470681) (lf 7047094345) (lf 108807751456828358694338600) (lf 3539327)) (node (lf 7046897705) (lf 5436465225) (lf 136905641074869) (lf 13825064995))) (node (node (node (lf 114910844559497) (lf 136354877866086) (lf 114910844559497) (lf 114910844559497)) (lf 16308936883) (lf 9150593986187708924056) (lf 3408183)) (node (lf 32437673615371) (lf 103916399583387) (lf 15101305041) (lf 3457383)) (node (lf 53328528744465) (lf 50033081278475) (lf 129758144315562) (lf 85772107743256)) (node (lf 58827831877675) (lf 1008921229322191048) (lf 16712016057) (lf 126455514972206)))) (node (node (node (node (lf 2617434119) (lf 15369453626) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 7852466261) (lf 3350935)) (node (lf 10537345173) (lf 1499191) (lf 1810525) (lf 3178821)) (node (lf 121508719730843) (lf 614467) (lf 958565) (lf 3359091)) (node (lf 1417385) (lf 14027432139) (lf 202317119488048) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 13825253454) (lf 112710479126669) (lf 112710479126669)) (lf 97318524510351) (lf 14564253847) (lf 3408159)) (node (lf 10671562903) (lf 1515577) (lf 121510733455517) (lf 3539279)) (node (lf 10551960966121102983190) (lf 12027628456416746422278) (lf 127558852821158) (lf 3391869)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 2007157) (lf 113260301500446))) (node (node (node (lf 95668115996815) (lf 128657893703776) (lf 95668115996815) (lf 95668115996815)) (lf 97318457409704) (lf 15101272277) (lf 3309867)) (node (lf 119309428072601) (lf 136901614297241) (lf 1843297) (lf 3375457)) (node (lf 18144022437905) (lf 14564270279) (lf 1117020815994978472) (lf 95667175669776)) (node (lf 12416524455) (lf 6510223437) (lf 2039929) (lf 15435874339))) (node (node (lf 7674638256168252850316) (lf 16308986035) (lf 51133398212635) (lf 3522871)) (node (lf 10404368998033204142090) (lf 103366643826842) (lf 15101272225) (lf 3211625)) (node (lf 88521357631633) (lf 99740291233316286277107722) (lf 893035) (lf 100065759117336)) (node (lf 90067113590792198824411146) (lf 1522266157712302146) (lf 7852630109) (lf 102266795671606)))) (node (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 14564368595) (lf 3547567)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 53332555816989) (lf 3342661)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 2007269) (lf 3342709)) (node (lf 1876141) (lf 14832771277) (lf 63228563054643) (lf 123155772080156))) (node (node (node (lf 1171471) (lf 133054732320846) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 14497235094) (lf 3178789)) (node (lf 1499287) (lf 8120639543) (lf 1008927827197329612) (lf 3293523)) (node (lf 88521357615247) (lf 15503794375) (lf 1908841) (lf 3506557)) (node (lf 126455515512999) (lf 114363102478534) (lf 7852679253) (lf 15369224222))) (node (node (node (lf 1187857) (lf 15704342629) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 16711950553) (lf 3457327)) (node (lf 7969822190145161576596) (lf 1116994424494424216) (lf 53332287299617) (lf 3514795)) (node (lf 53328528793617) (lf 15638077641) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 11879653513) (lf 6510223377) (lf 66527500640313) (lf 100067235512366))) (node (node (lf 1269909) (lf 3825639445) (lf 12765570287955624935450) (lf 3440955)) (node (lf 120407194837147) (lf 103916399599773) (lf 63229100089443) (lf 3391851)) (node (lf 123705863954577) (lf 129207314800843) (lf 7315742765) (lf 119856968712216)) (node (lf 129205167038635) (lf 1745107) (lf 25502253148) (lf 123157516910646)))) (node (node (node (node (lf 1006739467) (lf 827459) (lf 1006739467) (lf 1006739467)) (lf 1433647) (lf 14832836821) (lf 3277077)) (node (lf 17044108140551) (lf 101717107957927) (lf 6510321741) (lf 3195211)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1612345848116297766) (lf 3424633)) (node (lf 30239724216359) (lf 15906480269) (lf 1666395090623021106) (lf 128653330300956))) (node (node (node (lf 43432789794827) (lf 15369715802) (lf 43432789794827) (lf 43432789794827)) (lf 401455) (lf 66526963769429) (lf 3309861)) (node (lf 48930482233367) (lf 3825541145) (lf 1008927826794610844) (lf 3391835)) (node (lf 87971601793166) (lf 5436416071) (lf 66527500755017) (lf 3408255)) (node (lf 3825541159) (lf 1712209) (lf 112434528969722038816768052) (lf 136350046027806))) (node (node (node (lf 88520417992841) (lf 16643981413) (lf 88520417992841) (lf 88520417992841)) (lf 12282405043) (lf 16711884953) (lf 3277107)) (node (lf 1269787) (lf 172627285393434) (lf 12986944728738332016672) (lf 3342691)) (node (lf 2214830097) (lf 1663051) (lf 130307900137643) (lf 126453501706256)) (node (lf 15637749897) (lf 114912858284177) (lf 1693419987324829752) (lf 119858445107246))) (node (node (lf 1466519) (lf 12416622771) (lf 121510733373595) (lf 3350935)) (node (lf 12550660251) (lf 103915929829532) (lf 133606435250403) (lf 3285391)) (node (lf 123705863905425) (lf 128657491869899) (lf 130307833233580) (lf 126454038577176)) (node (lf 128655344107691) (lf 1794259) (lf 3162371) (lf 128655075131446))))) (node (node (node (node (node (lf 1161964990027087878) (lf 119859250413626) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 7315267629) (lf 6241820755) (lf 3260675)) (node (lf 945853788618670228) (lf 12685058197) (lf 120960977551514) (lf 3506497)) (node (lf 10478164982626875818004) (lf 175925618933792) (lf 827491) (lf 3482023)) (node (lf 417827) (lf 7315529805) (lf 202317388120144) (lf 10469269532))) (node (node (node (lf 5033385995) (lf 16643981379) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3490077)) (node (lf 12282175639) (lf 828762948696850582) (lf 123709890978005) (lf 3408207)) (node (lf 18144022454295) (lf 56630151028807) (lf 128108608413863) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 12322848423588720623686) (lf 134156727763122) (lf 100066161770526))) (node (node (node (lf 113810124972175) (lf 15033213024) (lf 113810124972175) (lf 113810124972175)) (lf 401425) (lf 66526963769369) (lf 3424553)) (node (lf 101715094462613) (lf 101717107974297) (lf 6376087583) (lf 3342685)) (node (lf 18144022470673) (lf 7047159881) (lf 136904835915977) (lf 83572547584016)) (node (lf 7046766601) (lf 6510223439) (lf 1117027414004498612) (lf 14630469667))) (node (node (node (lf 6493974569610265067656) (lf 133056611369066) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 1794139) (lf 3424567)) (node (lf 50029859659787) (lf 102816351084699) (lf 15101304993) (lf 3506535)) (node (lf 6509830169) (lf 58829174300683) (lf 1062978719843958954) (lf 86871619387416)) (node (lf 32438747488267) (lf 941365585509941392) (lf 16711884985) (lf 128654538260526)))) (node (node (node (node (lf 4764917767) (lf 126456320278586) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 5973385237) (lf 3449251)) (node (lf 12147957909) (lf 31339772796967) (lf 53332555817045) (lf 3195205)) (node (lf 103914654638229) (lf 680003) (lf 1876195) (lf 3391859)) (node (lf 1482921) (lf 14832738507) (lf 1990771) (lf 10469531676))) (node (node (node (lf 112711552868493) (lf 15369617486) (lf 112711552868493) (lf 112711552868493)) (lf 96218744414351) (lf 14161600663) (lf 3473695)) (node (lf 12282175639) (lf 3825655861) (lf 121510733389981) (lf 3162451)) (node (lf 10551960966121102983182) (lf 12027736542807803314182) (lf 1044962122311188646) (lf 3416479)) (node (lf 127005875314855) (lf 114912858300615) (lf 8121131123) (lf 119857371365406))) (node (node (node (lf 113260302041231) (lf 133055940280416) (lf 113260302041231) (lf 113260302041231)) (lf 1466419) (lf 16711885013) (lf 3326251)) (node (lf 119309428007049) (lf 136901614280857) (lf 53332690018385) (lf 3408225)) (node (lf 2214846489) (lf 15638012103) (lf 1925227) (lf 100065222246416)) (node (lf 11342766217) (lf 5436448785) (lf 66528306077785) (lf 15704342563))) (node (node (lf 7674638256168252850312) (lf 1482805) (lf 50033349713947) (lf 3211577)) (node (lf 10404369013426366930954) (lf 103366643761306) (lf 15101206689) (lf 3309929)) (node (lf 123705863954589) (lf 120410416455883) (lf 7315742797) (lf 102264782405656)) (node (lf 90068884478223274941366282) (lf 1522279351851835458) (lf 208914994790492) (lf 12214362166)))) (node (node (node (node (lf 110511187435657) (lf 13825065027) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 14832804051) (lf 3383707)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 6241869909) (lf 3162439)) (node (lf 121508719730829) (lf 1679561) (lf 1892455) (lf 3252619)) (node (lf 1876149) (lf 15906513101) (lf 1666395641519816786) (lf 10469810204))) (node (node (node (lf 43431850270727) (lf 136353267253326) (lf 43431850270727) (lf 43431850270727)) (lf 96218677297294) (lf 14497136790) (lf 3195173)) (node (lf 12282224791) (lf 66524279136281) (lf 1008927827197329564) (lf 3342675)) (node (lf 88521357582479) (lf 15503843527) (lf 8121032807) (lf 3539325)) (node (lf 126456052383911) (lf 114363102478478) (lf 7852679221) (lf 126454441230366))) (node (node (node (lf 82209907429036952849072140) (lf 15705350250) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878470707) (lf 15101272217) (lf 3506479)) (node (lf 7969822186296669536392) (lf 1531963) (lf 12986944728738600517712) (lf 3539297)) (node (lf 6509830175) (lf 14027399305) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 15637815465) (lf 123709085573325) (lf 1693419988130267224) (lf 102266258800686))) (node (node (lf 1466517) (lf 7852204085) (lf 12765570287405265141786) (lf 3473723)) (node (lf 12550643867) (lf 103916332548268) (lf 106993846205060452603936802) (lf 3441003)) (node (lf 88521223381137) (lf 119860593524939) (lf 893005) (lf 123155503644696)) (node (lf 129205167055019) (lf 133605361361107) (lf 3129438) (lf 12214640694)))) (node (node (node (node (lf 1812062219) (lf 1876035) (lf 1812062219) (lf 1812062219)) (lf 26941189349415) (lf 16443449557) (lf 3211543)) (node (lf 30238650343447) (lf 101717107859607) (lf 6510321693) (lf 3244363)) (node (lf 8117414157133615939724) (lf 1876173) (lf 1612345848116068390) (lf 3449251)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 134706483716307) (lf 133051376877596))) (node (node (node (lf 43432789794823) (lf 126458467762266) (lf 43432789794823) (lf 43432789794823)) (lf 3288719377) (lf 53332287332377) (lf 3326245)) (node (lf 48932092846103) (lf 8120639529) (lf 6510338139) (lf 3473755)) (node (lf 87971601760398) (lf 5973286983) (lf 66527500754985) (lf 3441023)) (node (lf 7046766631) (lf 53331750412365) (lf 136905641320661) (lf 11677319203))) (node (node (node (lf 97316511015049) (lf 16644874360) (lf 97316511015049) (lf 97316511015049)) (lf 133602945179827) (lf 123709622493337) (lf 3391797)) (node (lf 32437673631771) (lf 172627285327898) (lf 12986944727638820388896) (lf 3359079)) (node (lf 53328528777233) (lf 50033081294923) (lf 129207851638955) (lf 128652524994576)) (node (lf 8560118009301034123400) (lf 123709085573265) (lf 16712114393) (lf 123156980039726))) (node (node (lf 1728663) (lf 12685058227) (lf 120410684874907) (lf 3375425)) (node (lf 14698143899) (lf 3825606689) (lf 128658297356515) (lf 3375473)) (node (lf 1008894837821505688) (lf 1679437) (lf 130307430383788) (lf 128653061865496)) (node (lf 1417261) (lf 1990867) (lf 3187075) (lf 133053121708086))))) (node (node (node (node (node (lf 1543626759) (lf 123157785346106) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 7852433491) (lf 3293443)) (node (lf 29139004497941) (lf 16443220149) (lf 990912328639266970) (lf 3522881)) (node (lf 10478164982626875817996) (lf 175925618933792) (lf 860261) (lf 3506545)) (node (lf 811043) (lf 5436448781) (lf 202317388120112) (lf 95667980976156))) (node (node (node (lf 5033517067) (lf 119860592590926) (lf 5033517067) (lf 5033517067)) (lf 1360113478899384334) (lf 14564352199) (lf 3522845)) (node (lf 1253527) (lf 101167352037526) (lf 123709890977997) (lf 3457359)) (node (lf 18144022421519) (lf 56629748359175) (lf 127008828350631) (lf 3219847)) (node (lf 88859811120682653817520134) (lf 12322848423588720623630) (lf 1099011914909499570) (lf 102265185058846))) (node (node (node (lf 113811198713999) (lf 15369764960) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 66526426767385) (lf 3162411)) (node (lf 119307817394325) (lf 136901614297269) (lf 6375989279) (lf 3211615)) (node (lf 2214846493) (lf 7047028745) (lf 136904835915945) (lf 85771570872336)) (node (lf 89464347826477860678582280) (lf 53331750412305) (lf 1103514964915290292) (lf 15033172003))) (node (node (node (lf 7674566190327676371080) (lf 136355146301546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213631667) (lf 52233044189267) (lf 3473719)) (node (lf 50031738740763) (lf 846779546229620890) (lf 15101272273) (lf 3539303)) (node (lf 6509830161) (lf 58829979607051) (lf 129207784521898) (lf 10200834072)) (node (lf 58827831894059) (lf 1728595) (lf 136904835801273) (lf 133052584837166)))) (node (node (node (node (lf 4765048839) (lf 128655343566906) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 7852499029) (lf 3482023)) (node (lf 14295441557) (lf 31339772796951) (lf 53332555817037) (lf 3227973)) (node (lf 121508719763613) (lf 811075) (lf 1908965) (lf 3424627)) (node (lf 1876137) (lf 15906480331) (lf 64329148555315) (lf 113260167282716))) (node (node (node (lf 94568470151309) (lf 126457662455886) (lf 94568470151309) (lf 94568470151309)) (lf 96768768688294) (lf 14497235142) (lf 3490079)) (node (lf 12282224791) (lf 3825655849) (lf 123709890928797) (lf 3195219)) (node (lf 10551960966121102950414) (lf 13893181639) (lf 127558852591782) (lf 3441021)) (node (lf 127005875364007) (lf 114912858267791) (lf 66528306159701) (lf 123155906297886))) (node (node (node (lf 113261375783055) (lf 136354475212896) (lf 113261375783055) (lf 113261375783055)) (lf 32439284441139) (lf 14564368537) (lf 3359023)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 53332555800657) (lf 3440993)) (node (lf 53328528793625) (lf 13490512009) (lf 58830516477995) (lf 102264245534736)) (node (lf 15637749927) (lf 6510223433) (lf 66528306077753) (lf 16241279011))) (node (node (lf 7674638256168252833928) (lf 3825639475) (lf 12765570287955625001034) (lf 3359035)) (node (lf 10671595675) (lf 102816283967642) (lf 1013430876934635680) (lf 3342697)) (node (lf 88521357598865) (lf 129206509478091) (lf 7315742765) (lf 10201096216)) (node (lf 102816082665643) (lf 14698586323) (lf 25502318700) (lf 113261912113206)))) (node (node (node (node (lf 109962438246537) (lf 14630469699) (lf 109962438246537) (lf 109962438246537)) (lf 12684992653) (lf 16443416787) (lf 3244303)) (node (lf 954862087519273109) (lf 1396146674501730326) (lf 6241869853) (lf 3211591)) (node (lf 6936696433977169445004) (lf 1745097) (lf 57731273482279) (lf 3375481)) (node (lf 125356406571176) (lf 14027432077) (lf 1666395641519816754) (lf 15369207836))) (node (node (node (lf 43432789811215) (lf 123159932829786) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 14094483606) (lf 3227941)) (node (lf 1253401) (lf 3825639449) (lf 1008927827197264028) (lf 3211609)) (node (lf 720663361889681550) (lf 126457663258823) (lf 7047274569) (lf 3359103)) (node (lf 126456052433063) (lf 114363102445710) (lf 8121131093) (lf 128653464518686))) (node (node (node (lf 82209907429036952849072136) (lf 16241279077) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11289668611578937106466) (lf 16711885001) (lf 3522863)) (node (lf 7969822190145161576584) (lf 32439015923739) (lf 12986944728738600517664) (lf 3162467)) (node (lf 18143888220177) (lf 15638143177) (lf 1630361895557480490) (lf 123154966773776)) (node (lf 12416524425) (lf 114912858316945) (lf 1693419988130267192) (lf 11677491246))) (node (node (lf 1728661) (lf 7852171285) (lf 121510733439179) (lf 3506491)) (node (lf 14698127515) (lf 103916332548252) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 123705863938201) (lf 128656686547147) (lf 892973) (lf 10201374744)) (node (lf 102266259734699) (lf 14698586323) (lf 2040033) (lf 15369420854)))) (node (node (node (node (lf 2885804043) (lf 15435874371) (lf 2885804043) (lf 2885804043)) (lf 26941189349391) (lf 14564368533) (lf 3244315)) (node (lf 30238650327047) (lf 828762948696850582) (lf 6241820701) (lf 3293515)) (node (lf 8117414155484147122316) (lf 1876181) (lf 1612345298024710182) (lf 3473785)) (node (lf 30239724199943) (lf 1695823) (lf 133605898215603) (lf 136349911810076))) (node (node (node (lf 43433863667727) (lf 128657491050586) (lf 43433863667727) (lf 43433863667727)) (lf 401453) (lf 66526426865689) (lf 3162407)) (node (lf 48930482233365) (lf 8120639513) (lf 6510338127) (lf 3490139)) (node (lf 87421510402190) (lf 7047028807) (lf 8121032777) (lf 3473791)) (node (lf 3825606697) (lf 5436465229) (lf 136905641320629) (lf 12214255651))) (node (node (node (lf 114908697059465) (lf 128658296356966) (lf 114908697059465) (lf 114908697059465)) (lf 12550840499) (lf 136903762026649) (lf 3522869)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 15101305049) (lf 3408231)) (node (lf 6509830173) (lf 58829174317131) (lf 129758144512202) (lf 133050571571216)) (node (lf 1400875) (lf 123709085556881) (lf 16712114361) (lf 11677769774))) (node (node (lf 1466523) (lf 16443154611) (lf 120960977617098) (lf 3408193)) (node (lf 120409073901723) (lf 21475295280) (lf 133056343867619) (lf 3408241)) (node (lf 1008894837687255184) (lf 5436448843) (lf 7315726385) (lf 133051108442136)) (node (lf 3288703019) (lf 16309248211) (lf 3195139) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2a435c3f9085d 0xe92436c2450476 0x1462437c3c5097e 0x146a438c309061e) (w 0xc82439c181030e 0xff4217487586a2 0x21b42c54877865e 0x21ee39c86dc90f3)) (q (w 0x19f4314c7390c51 0x10ca43fc12b10fb 0x14d44274881814e 0x1ce433e48839092) (w 0x221e073812a910b 0xed2444c07905d5 0x1c7a445c04707ae 0x223637185d70c1e))) (q (q (w 0x1a12343c6130d0d 0x223e31783050c22 0x1a04448c71d0e35 0x1c6c38e87009127) (w 0x225e1228304912b 0x14a244cc0e7100d 0xff421b489b89f6 0x227e22c8320913b)) (q (w 0x1b3a450c7390c9d 0x136a367c71b0e3a 0x1752451c1550982 0x39c40648a58a6a) (w 0x1ec2d448a7907a 0x22ae31486ca9153 0x18443a0c7410be9 0x22be09788ad8c5e)))) (q (q (q (w 0x22c630a87370be9 0x1ce438b48b38e2e 0x22de45588a2916b 0x1b2c45cc7390e6d) (w 0x136c45ec5f51177 0x230643d8716917f 0x230e29a88a50a32 0x1d22462c7390cdd)) (q (w 0x1b2431d48c787a6 0xc4c464c1890d22 0x233645985d89197 0x147c467c60f0dc5) (w 0x234e0e582a291a3 0x1c5a45bc8b70255 0x221432748b99172 0x22d645a86608c9f))) (q (q (w 0xa8a46ac37308fd 0x73c2a548d78556 0x236e1fc847e91b3 0x21d246ec07f0905) (w 0x23861db88df8716 0x1cdc471c7390df9 0xf5c1ed832091cb 0x29413482a291cf)) (q (w 0x16a429382a891d3 0x1fc2d448eb84d2 0x18c6309863091db 0x8d230cc6d30c31) (w 0x68411148ef83ea 0x23ce13382a291e3 0xc1247ac8a10df9 0x1e409d48f78476))))) (q (q (q (q (w 0x3ec17548f9827a 0x7d43d348fb84d6 0x29415148fd8f46 0x240604c82a291ff) (w 0x240e28f81990551 0x554482c0e70259 0x238647083b8920f 0x1eb243cc53510f1)) (q (w 0x1eba484c4bd0982 0x242e4848837098a 0x24360aa81510ead 0x136c2e9c5d30b15) (w 0x19f436586fd060a 0x244619a883c921f 0x4f2489c3dd076d 0x1c9432c491582e6))) (q (q (w 0x9660c482590c66 0xa4a32cc0b5027d 0x10742d049178566 0x172248cc3f10866) (w 0x193c17f491b8506 0x17ba48ec23b0446 0xd4421a491f8b72 0x238c36e49218692)) (q (w 0x161a492c5851247 0x14d4493c5db112a 0x27409749298ad6 0x231433e492b829e) (w 0x183c3298226925b 0x1b0c38a868e925f 0x14aa347c4a30626 0x21f409746c3835e)))) (q (q (q (w 0x1cb436649318606 0x1adc22449338e56 0x2ac09c46018c02 0x4ea49bc7a3126b) (w 0x5c449a49398092 0x24f649a890a9277 0x24fe3e980490fdd 0x1a144a0c6d30da1)) (q (w 0x251638286a69287 0x1992354c6d30d51 0x22ac26c49478c1a 0x1cac396867e9293) (w 0x1ae24a6c3031297 0x2546365894f8e72 0x18ac4a9c72d0ce1 0x3d407b880492ab))) (q (q (w 0x25660b4893492af 0x18e24adc94f0e51 0x2240c4861b0df6 0x186e30586928113) (w 0x17d231cc3350765 0x113c44f495d8e7a 0x1f6c0248826913f 0x2586307865292bf)) (q (w 0xc82497c92f0d05 0x1ce4330496387aa 0x259645a82968cc3 0x19f24b3c8930bb1) (w 0x93416d49698cc2 0x162c309870892d7 0x25be382873e92db 0x194e11385f50ca6)))))) (q (q (q (q (q (w 0xaa24b8c6130cad 0x1cb43954973835e 0x1846308862e92eb 0x19f430a866f05b5) (w 0x213a337c3030c5f 0x18d24bbc7f30566 0x25e60c4866d0e4e 0x8c24bdc049027d)) (q (w 0x1a2c189497d8092 0x624305863c92ff 0xc4c13988c88c17 0xbb403f82e88c7b) (w 0x1eea4c0c1ef1193 0x3ec49a49838bee 0x261e28985a2930b 0x22f426c49898a1a))) (q (q (w 0x263645086ca9317 0x10ca4c7c9430605 0x7d4117499187f6 0x185435183a89327) (w 0x158a4cbc67d132b 0x2654365499983ea 0x198e4a98662932b 0x13724cdc29905b6)) (q (w 0x17dc3c0499d9266 0x268627d8560933f 0x4e24d1c92f0605 0x1ce435149a581fa) (w 0x1aea4d4c6cb134f 0x13ec2d449ab8e5a 0x26be19783b6935b 0x18b22c9c5930a3d)))) (q (q (q (w 0x1804346462d928a 0x12c1db46018626 0x1f6426387a29363 0x26d60d782349367) (w 0x17d418188850e6d 0x1eec2628842910b 0x26e629a851c936f 0x26ee3dd84c71069)) (q (w 0xb0a447c88f025d 0x1ed24bcc85b12f2 0x1eda4dec8490982 0x27063dc89bf89e6) (w 0x21344e1c4f31095 0x211a4e2c9c10982 0x20da4e3c7b30982 0x16824e4c79301be))) (q (q (w 0x10ca4e5c50d0a26 0x273e22789cd87e6 0x274605282650545 0x20da4e9c60f0e05) (w 0x158a4eac793092e 0x15f24ebc20b0432 0x1bc24ecc511072a 0x277638b89db8e72)) (q (w 0x277e11c892f0609 0x161a4f0c3e70911 0x1c7438748f591ea 0x1c2e39c870a8e1f) (w 0x278e0c5819105a1 0x1140d089df0ea9 0x12fc25e882712be 0x252c18049e58066))))) (q (q (q (q (w 0x12744f4c5f113cf 0x27b60d089de93d7 0x1ca24f5c15f13d5 0x27c62a889ef93b6) (w 0x4e24f9c70b0df9 0x231438b49f581de 0x9ec14082ea93ef 0x27ee4ba871893f3)) (q (w 0xc024fec5d70bda 0x130c41b462f8c5e 0x1c942fd49ff9052 0x62400286331403) (w 0x281622285d89407 0x1c32503c5ad0f75 0x66428f470d8e5a 0x282e15988669413))) (q (q (w 0x2836112864f0605 0x93414f4a0f8472 0x17ec0024a118332 0x1bc42a945fb8bfa) (w 0x25d437f45fd8c2a 0x1bfe2d685988de3 0x198e16c86630531 0x22d614b88b50bb5)) (q (w 0x1e02509c20903f5 0xb7250ac2b10566 0x79c3f44a17925a 0xacc3e94a199026) (w 0x1e3c15989ea9437 0x20ca50ec5ad097e 0x1fba50fc84d097e 0x20d2510c7f3097e)))) (q (q (q (w 0x209a511c84f097e 0x27fe4ff84bd097e 0x1d92218c3230861 0x95416f4a25856a) (w 0x184e3098678944f 0x2812514c49d0be1 0x68428f4a05856a 0x13fe28684fe9457)) (q (w 0xb6c516c8c50e51 0x199e3078666945f 0x3bc4ea8a2f0be1 0x242c07d880704aa) (w 0xdcc1dc4a2f81b6 0x28ce29a85da9463 0x1a0a471c8e30d45 0x13043d5460f8c1e))) (q (q (w 0x131c3d74a35897e 0xdcc51aca351052 0x7d41184a379216 0x183e30787029473) (w 0x18ba381c589060a 0x13043ba4a3b84aa 0xcc1124a3d8eca 0x1fcc26087a4947f)) (q (w 0x290e12a859a9483 0x892522c0fd0911 0xfec24448f591ea 0x1f409c4a478202) (w 0xc044b482949493 0x1f7426087a29497 0x293e0808482949b 0x294642584c10f6d))))))) (q (q (q (q (q (q (w 0x19d437bc7050ded 0x79c513855714a7 0x8c252ac84d100e 0x8c252bc20b0422) (w 0x199c37141c98392 0x296628f82930ccf 0x1bca52dc25505b5 0x294c2a946f38e5a)) (q (w 0x184c16c4a5385ba 0x1834332829294bb 0x12f4403460d849a 0x3f407d8665900a) (w 0x212425e883c94bf 0x212c25e883e94c3 0x1ab639286ac94c7 0xc4c1f58a658d16))) (q (q (w 0x29a607e884294cf 0xc82535c56b0be5 0x10dc219832f0896 0x29be197843494db) (w 0xfe42444a7188a2 0x29d62b5858894e7 0x4e253bc71d0dc1 0x234c0d94a7989d6)) (q (w 0x29ee19a83b891a7 0x11fa53ec4a70641 0x106c1904a7f894e 0xe4c49084331503) (w 0x2a0e02483b49243 0x120a542c32f0765 0x3f409f4a87871a 0x2a2e03c84829513)))) (q (q (q (w 0x2a3622584510641 0x10d2547c18b05a5 0x10541904a91951a 0x2a56022886c9527) (w 0x4e254bc4a514f9 0xebc09e4a9989ca 0x2a6e1d6842e875f 0x199e28e8667052d)) (q (w 0x248e2c589230a39 0x15524f8c9f10be5 0x6c42954a9d8dee 0xf661ec8962953f) (w 0x195a4b1c0490771 0x234c154465792da 0x20b4261883a92db 0x2a8e39485f29543))) (q (q (w 0x280434546158c2a 0x280a345c313000a 0xa1c2e44a01849e 0x20d42618842954b) (w 0x1fc426187ee954f 0x294e0f38a529553 0x2aae3b884c30ee5 0xbba556c2670551)) (q (w 0x27dc5194aaf84ce 0x1f4c158876893ef 0xac40d0877a9563 0x2ac614a82991562) (w 0x13f2559c1730275 0x12fc3ee44fd8a1a 0x263c26b4ab58fb2 0x12d418d84b6956f))))) (q (q (q (q (w 0x12de1e984da896b 0x10ca55cc6d30e0d 0x10842d04abb87f2 0x2afe1fa8483157b) (w 0xeca560c1711309 0x81c4654ac386e6 0x4ac45584d6958b 0x29cc23f80db0916)) (q (w 0x2a1c24448ab87f2 0x2b1e13385a8950f 0xa8a564c52709fd 0x1cb43154acb84b6) (w 0x2b3e2d688cc959b 0x1cea568c8bd09ad 0x17d42378ad39356 0x1a2a56ac4bd0922))) (q (q (w 0x11fa1b1c35d06c6 0x259c1804ad786ee 0x185630a86b892cf 0x15ac2a846b988de) (w 0x2b6e1a7801895b3 0x2b3435d4add83ae 0x39c23988870d77 0x118422e8320959b)) (q (w 0xd8406f847288c3 0x9fc14382e895bf 0x2b8e06e812a95c3 0x2b9619083ef06e9) (w 0x5163a281450ec5 0x10da573c01900dd 0x12442394ae9866a 0x7260e4823495d7)))) (q (q (q (w 0xda4304867b0d41 0x5bc09e4aed800a 0x2ae655c86d095df 0x168a578c2430b0d) (w 0x9d41804af384ce 0x161257bc5ef15eb 0x2bc257cc537079e 0x9342d24af18a82)) (q (w 0x136c4d483a495f7 0x2bfe249878695fb 0x1612580c5ab15f5 0xf0426d4b03878a) (w 0x1b2c1e284da960b 0x2c1e2fa87370e72 0x221a584c14f0ed1 0x1b3426b48ad915a))) (q (q (w 0x2c3639d85f49617 0x2b42587c49d15a1 0x1cb439d4b118922 0x1cee2fa872b8e56) (w 0x1a4c1894b138bda 0x2c5606987688d27 0x107458bc0b30865 0x17d44b786e29633)) (q (w 0x1da24b7c5350a32 0x9a42d24b1b815a 0x5545884b199632 0x1ec2194b1d897a) (w 0x1134590c5a5163f 0x286c2eb4b238b7a 0x2c9e39c8717164b 0x159c27885190dba)))))) (q (q (q (q (q (w 0xc8c2be8535041e 0x1f842d5841d085e 0x176a594c7e30636 0x1f8c29a85191182) (w 0x252e4a585f29657 0xad421b83231655 0x10e4227876900f6 0x168427885a50fa6)) (q (w 0x1cfc2fa4b2d9652 0x25be4b787e2965f 0x2ca42d28b2d163d 0x2c6658c8b230fd2) (w 0x29b2492c9250a31 0x50409c4b2980f6 0x17d439585f2965b 0xb7c30987429663))) (q (q (w 0x107458f42df8bea 0x1564599c5a10b52 0x22542c245599632 0x1a1c1804895914a) (w 0x19aa59ac6d51633 0xa543a1866b8d12 0x1cac2f74b378bea 0x2ae426a472b8bea)) (q (w 0x5c409c4b398b0a 0x156427d8b329677 0x2cf603f8abe8ab3 0x10ba59fc337085d) (w 0x12f45984b418872 0x2cc1514b438922 0x2d1e3968b0c968b 0x16225a1c5691685)))) (q (q (q (w 0x9ac0fb4b49878a 0x131454a87a29697 0x1bf439f85870bea 0x1b7437187390e0a) (w 0x17dc3f485350a32 0x1f8c5a5856709e2 0x1c5c1508b24952b 0x14640d986dd0e72)) (q (w 0x246c2e48535031a 0x16ac27885f70fd2 0xc8c54a85a50b52 0x1f8c3f083b3076a) (w 0x2a5621c84328dbb 0x26439c87170bb6 0x286c2fa8b370e6e 0x472592c5350fa6))) (q (q (w 0x39c3c387a302d6 0xb6c436849701b6 0x1ca433c85870be6 0x1d0c39c86890dfa) (w 0x1f5417a85f50e6e 0x14d4592825d04ce 0xe6c12685f70fd2 0x1b743ec84c30fc6)) (q (w 0xe542bc8b430fba 0x1f84190838f0732 0x1cda12ec5690ab2 0x14d42d585f5164e) (w 0x2c9645988a48cf3 0x63433c81b30541 0x17dc3f4891b0b92 0x1f64261825d0b4a))))) (q (q (q (q (w 0xe541c785690dba 0x156419087e30af2 0x9765a187dd0fc2 0xe3c12e847f0fb5) (w 0x1f842ac83210732 0x16a45a5856684bb 0xe3c2bc825d09f6 0xff43f085590642)) (q (w 0x156647285f484bb 0x146233cc17b0ed1 0x1f415146dd8a6a 0x2c9e2fb87dc91cb) (w 0x236629488d90a61 0xb74338cb470ce1 0x2d1e2ee84329687 0x2d3613480b30b4a))) (q (q (w 0x1d2c0228b1d0f45 0x13541dd83d3076a 0x17d439b87390d96 0x2c761b784bd0922) (w 0xcc02288af0f45 0xf4c26983b50e96 0x2c243d144d38776 0x1364584c0b1014e)) (q (w 0x1cdc39c86cb09a6 0xdbc25e84910bea 0x2c7421c84330132 0x2c7645e84d489a7) (w 0x1f641e284bd0922 0xc842698b3f0872 0x2743b444d38fc2 0x10e422d87d31156)))) (q (q (q (w 0x29342198b4d0292 0x132c07e80790f46 0xdc423f84ad0f0e 0xc8426987db150e) (w 0x29fa269cb270fc2 0x2c9e3ed88ab86e2 0x12a5a6c0e708e5 0x10bc47083b307ae)) (q (w 0x1c7437085190646 0x2d3e3f085f50e7a 0x10bc21b80ab08c5 0x1c7437085190646) (w 0x13c45a785f50e7a 0x1f84190836f0abe 0x2b42314b4f84ba 0x2d3a5a8c42f086e))) (q (q (w 0x1f743f48535097a 0x16940c885c8969f 0x2a1c080807f03ee 0xdbc2b18b4f0fb6) (w 0x2d3e3f0832104ba 0xc94348c6910625 0x13c431d85190d92 0x16e40df85a10312)) (q (w 0x176c2c585ab0b6e 0x1c843728707114a 0x13542bb86d10da6 0x1b461e285351672) (w 0x12443ed837108fd 0x2cfc21c86d10916 0x1f745a787d9156a 0x1f8c3ef87bd0fae)))))))) (q (q (q (q (q (q (q (w 0x1fa43f0832106fa 0xafc3b446d189a6 0x10e422a8b2b0e0f 0x1c863d180b10866) (w 0x1f6a59cc4c50be9 0x1cfc3908b3914fe 0xc8c28c86e30e0a 0xf542af83b309e2)) (q (w 0x1b8e3f1853506de 0xad459c88b90bb5 0x22e627885a08e43 0x16842d4827f0b91) (w 0x1fa415f8b2a94ff 0x2cae3f08a7f09e2 0x694189861b0c85 0x176c28d85b70582))) (q (q (w 0x1c7438b86e1114a 0x2ce439b873d0e72 0x1ef43eb87a30e42 0x13c43f485350fbe) (w 0x176a160c7e114fe 0x1f4c15a861b9166 0xca421b82c1016a 0x130c5958323064a)) (q (w 0x2c9c3f187e90a6a 0x2cfc21c84550ed2 0x97436886e30fb2 0x1fa43f0832106fa) (w 0x56418042c189a6 0x1752321c2bf09a7 0x29c3b446cf8d9e 0x1b4621c84450866)))) (q (q (q (w 0x24dc3d180ef0f0d 0x1b860a0815502be 0x136a371ca650625 0x1b4c35f4721932a) (w 0x1cde59182c08d7f 0x1f5239ec41b08fd 0x77c06d82e505be 0x1f5612685630912)) (q (w 0x22ce23f8373167d 0x2cfa49bc0950849 0x299655a89958896 0x157a591cb3509ad) (w 0x1cbc2f84b2786ea 0x19c416d4b2b8922 0x16a4278896e8ce3 0x112c2178323163e))) (q (q (w 0x25be39b87e90582 0x227c3b481651621 0xc6c3f08b210872 0x2c864b787dd0582) (w 0x286e50d82bf1635 0x176438d871d1655 0x107421986d11436 0x25bc3ee8b210b56)) (q (w 0x1c6e39b87e90582 0x2372449c8930601 0x1c6c3ed8b3f0836 0x1f524b7c5a50582) (w 0x1f6c12e896f06e6 0x22ca3eac5a50e36 0x1f6c3ea841d0842 0x2ca238dc2c10e36))))) (q (q (q (q (w 0x1f56532831b0fc2 0x12f43ed83731489 0x1462459c7dd149a 0x16ac278888d911a) (w 0x16a429a832312df 0x1f542178a1b0b4a 0x2994459844b14da 0xb0418d87e10e36)) (q (w 0xb063f187370fd2 0x124459c88bb09b1 0x17d456984708e37 0x62c2a58a9e8e6f) (w 0x16f413581f704d2 0x7da3eac5a90b42 0x1f52459c2e10416 0x17dc53f47d58fc2))) (q (q (w 0x268427d87e10faa 0x16a23eac25d0582 0xc6c1ba88bb967a 0x2b4e19a842e948b) (w 0x157c2d0841d148a 0x2916160825d09f6 0x1d426a811f15fd 0x1ce436586d100fe)) (q (w 0x2364191886f0d46 0x1f641e287e10fd2 0x1a8c2ee8b1e8d47 0x1a8e2d488b30b42) (w 0x1a8a39cca2d0be1 0xdbc1c887db156a 0x29141908371071a 0xd6c3f087d50fba)))) (q (q (q (w 0xb044d084fb0abe 0xdc096425d84ba 0x1a8e19183a88583 0x26438284350d4e) (w 0x1a9e2fa88af0e7e 0x62382c2b10609 0x144c2e3473f839a 0x171628985c48b8f)) (q (w 0x17223eac5131235 0x143c2a445c98a26 0x152e287854a8a93 0x15ea2bec5110af9) (w 0x1084552457b8a22 0x7b60c181ec9167 0xdaa196c3090659 0xc2c1b4436b8616))) (q (q (w 0x150e283854286d3 0x95a2ddc50b0b75 0x6040d24257830a 0xfae18683ea834b) (w 0x7aa1f6c30d07d9 0x6040d341eb8306 0x69e184832a8303 0x13d2195c18709ed)) (q (w 0x61c27c44f5830e 0x13e6260892a89ef 0x221a48dc0a7139d 0x12f45754887898a) (w 0x241e26089069257 0x25e212cc18504b1 0xc2c57649798fa2 0x24264f28908939f)))))) (q (q (q (q (q (w 0x2bf21b1c30b06c5 0x12f458849e5897e 0x22de26088b6948b 0x1238dc4c10e35) (w 0x182400246078c0e 0x17fe2ff80048c13 0x12301c6030009 0x18cc0c440058c0a)) (q (w 0x18ce31a81888c0b 0x62231ac6370311 0x19140e341898c76 0x18de32e8278838f) (w 0xc4a13cc65f04f1 0x1b1c26443138d1a 0x17d63a185f48993 0x71a31bc72d0c6d))) (q (q (w 0x1b4c31241c78e3a 0x189e34486268c4b 0x1b5a13cc68904f1 0x1c9434a463b8e4a) (w 0x18fe392863e8c8b 0x1a6a323c7250c8d 0x1c9c357465d8e4e 0x17fe39385fe8cbf)) (q (w 0xc4a319c7270c65 0x1c5430143138e4e 0x18d638a86348c07 0x1882002c6fb0009) (w 0x1b2434f46218d92 0x1a3636486b28d13 0x1a42303c6c90c0d 0x19ec32646918d92)))) (q (q (q (w 0x182633d86088c9b 0x13d2195c30f0655 0xc3c27b44f5861e 0xcae282832a89ef) (w 0x13da27ac50509e9 0x143428044f78a0a 0x19ee28988b28a03 0x21e234ac4c51599)) (q (w 0xeca34dc3bb07be 0xff412e469f8646 0x1abe07082da84bb 0x1f4c391866b1561) (w 0x286c05a80ab0bae 0x131448c87a30132 0x16ac29a856b0e56 0x16a42d087e9049a))) (q (q (w 0xc843f184fd0bee 0x9743f287db0fc2 0x1ace3f0832107e2 0x22ea363ca2d0bdd) (w 0x1f8419086b307ea 0xc02359c25d09fa 0xafc18246c9857e 0x1b5e03e896c8da7)) (q (w 0xbbc175820b03f1 0x19f237dc08103f3 0x15642c447159162 0x1c9630785888e3b) (w 0x10ca393c4290545 0xff453f472d8132 0x13f43f085f70e87 0x1ace359831b04ba))))) (q (q (q (q (w 0x16a2459c4151579 0x4b245dc5a3082e 0x4ea48cc3ab0c5a 0xde41d94aa581b6) (w 0x2ad656987d89563 0x1f9456c86f7165d 0xfc456b87da957b 0x2b4a566c7d90986)) (q (w 0x2bb61f88aeb8896 0x1f6c278836113e1 0x15ac24584a51166 0x16842d5872a95fb) (w 0xd8455e8aff89e2 0x2bf42b58ad70fb6 0x1f943f083210fb2 0x1f8419083f104ba))) (q (q (w 0x2c6e43683029623 0xc843598aed1621 0x2bf45664aed8fc2 0xfc457587e50fb2) (w 0xc84359825d15da 0xc8c46c4acd8fc2 0x2af435484f1074a 0x2b7a575c7e10e82)) (q (w 0xf9c45c4aed892e 0x2bf64e985889173 0x154419184f111b1 0x1bf44d389db074a) (w 0xeec1ef886d0b12 0x276c27885509623 0x17cc1f3872914fe 0xc6c3f0848b0d72)))) (q (q (q (w 0x125c30a8ade9643 0xf2438146158f0e 0x1da43a5886d057e 0x1c0e0a0817702f2) (w 0x1cd40b986871635 0x185424b85f30f46 0x13bc0a087030f0e 0x1fa42b58b111642)) (q (w 0x1acc3f083610bee 0x185612e87e5159a 0x1c0e1ea838d0c71 0x11c450d83e715d1) (w 0x1ca4343894f0602 0x125c06f85f30e6a 0x26c256fc7e90f0e 0x1e8c56f8179066a))) (q (q (w 0x252c18149b18282 0x5b44368787092e 0x13bc0a089b102e6 0xf542fb856b0e06) (w 0x2b3435986150fb2 0x16a230ac25d0fca 0x1c408c470389e2 0x182436d494b8272)) (q (w 0x1c9639283029363 0x1f6256fc7150609 0x2c461ad83610c72 0x13c457f842711b1) (w 0x1f942b587e1157a 0x29e257fc7e51622 0x2bfa588c0ef0162 0x185435985f709ce))))))) (q (q (q (q (q (q (w 0x182435a461584ba 0x2c861f385a495ff 0x1c0e12683e70e05 0x2cc2594c1e31195) (w 0x28b416e4b2b8ad6 0x9a405782a2945b 0x1c762b5871c9663 0x5343c380f30f45)) (q (w 0x2cd615f830102b2 0x29fc1ad84f11579 0x9743f083f908fe 0x18543ed84a70636) (w 0x227212ec5f7159a 0x1f643d183350162 0x18563ed84c3098a 0x11fc1b680fd1365))) (q (q (w 0x185425383f9150e 0x9763598acd04ba 0x18563a086110255 0xd8e261836308e5) (w 0x1b7a359c3230749 0x1cec2f84acd92ea 0x16b459ec48b1673 0x2d4e12e87e7169f)) (q (w 0x131453680b10f45 0x1f6c20a8b5314ca 0x1fa43f08321094a 0x1f9c5a787e894cb) (w 0x130c55a4b4f84ba 0x106c5328b4f0fb6 0x1f8419084a5082a 0x15ac1b086b894cb)))) (q (q (q (w 0x29962fb8a648d73 0xc02372c6bf0dc9 0x1a1c1834ab58e2a 0x164423843078e6a) (w 0x17c25a7c5f10d5e 0x2bc09c4b538b22 0x125c4a685f096ab 0x1acc217494d8b5a)) (q (w 0x17ba359c3e708d2 0x13c45938b578ad2 0x17c25acc4650b2a 0x1c343548b590d66) (w 0x22c458687410e52 0x9743f385ad0fb2 0x1ace53284ef0776 0x25321d7c3af0869))) (q (q (w 0x83c2be4b5982b6 0x157c5aec56716b7 0x2b4c1d684ff16bf 0xafc58a4b61885e) (w 0xbfa50dc2ab1436 0x106450d8b158e2a 0x1acc1ee886d16c2 0x29943f0832109de)) (q (w 0x1da220cc7e904ba 0x1cd40bd86870d92 0x125c4a685f110da 0x2b7a359c1410b5a) (w 0x5dc4368769057e 0x504359878702f2 0x9743f387e90832 0x1ace04c84348833))))) (q (q (q (q (w 0x1caa50dc36115d5 0x1fa412e87e70b5a 0x106620c87e50ad6 0x1062575c24d1201) (w 0x10663f083210896 0x2b62376c6910dd9 0x16b427988a513ba 0x2cd638a8b3493bb)) (q (w 0x120c5b0c0790865 0xc845b2c3ef16c7 0x1caa5b3ca650fc2 0x1f6a5b4c7e50ad6) (w 0xc84225841916ce 0x2c421944198fc2 0x1f6c26287a316cf 0x10642258b6507e6))) (q (q (w 0x106653287e10642 0x29962bb85751195 0x16125b5c5590b09 0x184c3574b6d8ad6) (w 0x2d7e1b98b5e96df 0x2d3a5b8c3e70865 0x162a5a7c49701c2 0x2dd61828b738c1e)) (q (w 0xc0a5bbc5f70831 0x20c36b4b7396e6 0x21b436987688daf 0x1b4e0bc814102ee) (w 0x47609080730239 0x2ada5bcc323086d 0x1b8c1f64b7b82be 0x2df6004832c8dc7)))) (q (q (q (w 0x2c725bfc94109a9 0x2ac2194b1d878a 0xe9434b8b7c9703 0x11042678313074e) (w 0x2e0e0b2830096fb 0x15042c581bf0bad 0x2e1e2b585ec970b 0x2e260b286e10ed1)) (q (w 0xf9c2174b8b89b6 0x2e36437846f0646 0x10d45c7c07d085d 0x2e4e27885969723) (w 0x13625cac3330a51 0x1da41e288bd0dc2 0xfb2370c7e9088a 0x1a3436c46b18d62))) (q (q (w 0x2b421f6c32b07da 0x1b86370868d9712 0x4da5cbc4fb14fd 0x13ec2af4b998156) (w 0x1b8624886e09737 0xf143a089411715 0x10741f885a09717 0x2e7e0568434973b)) (q (w 0xe9401080070c11 0x9345c94ba18752 0x2e8e1f585949727 0x227c5b04ba58e16) (w 0x1f8423f848306e2 0x2ea61fd847e974f 0xfe45d5c0f70905 0xe94010836a975b)))))) (q (q (q (q (q (w 0x122c5d640218752 0x2ea25d7c49d0f0e 0x1f5c3ef8b7d06b6 0x2e9a5bec48b0876) (w 0x2df427987e507f6 0x1f6c24584450ed2 0x1c3c3548ba30936 0x25fc356895d0e82)) (q (w 0x1f5c3ef849b0b5a 0x10d25bec43b0882 0xe042a84ba78646 0x1b845be43818712) (w 0x2d8a5bec7e91716 0x2df43f34bb187f2 0x122c5c584391762 0x1bba5bec6e10fb6))) (q (q (w 0xccc21746ef8c16 0x1a365be868c9717 0x17c4499c93309ad 0x2ece4a184d696fb) (w 0x1b843ed83fb0da1 0x2e8a346c7e90d1a 0x2e2426c46d195fe 0x2bfe3a089410dc3)) (q (w 0x14aa5c3c5ad170d 0x17225dac531069a 0xe345934bb7850e 0x4aa5dcc4fb1736) (w 0x9ac17749499292 0x2ef633e83049777 0x1e45dfc07f0545 0x169406d896a9783)))) (q (q (q (w 0xaf417f4bc38906 0x17442f84bc58486 0x1bee04186fa978f 0x1e1a383c707159d) (w 0x56c58d4bc98c86 0x19e258dc74b0f0e 0x1f9233ccb1b1792 0x1f8c2c4889b0ad6)) (q (w 0xd4c1a4887910da 0x2c6e12e83bb07c2 0x29925e4c24305fd 0x17c42dc85b7178a) (w 0x1b4c33c4bcb8be6 0xd5c1a984ee8cf3 0x157c1ca84ee86a7 0x16543b484f108aa))) (q (q (w 0x22ac24283e7166a 0x257438785ad06e2 0x14a42788594966b 0x21e421787e307ce) (w 0x13bc1dd83e10692 0x2cd420c8a8d06a6 0x1a1c38789d30cf2 0x1f842fa895d165e)) (q (w 0x1f9c2d6868d0fba 0x115438343538fd2 0xd4c5b444198872 0x2cf43f487e70b5a) (w 0xd4e3f487e70b5a 0xfa4236846906c5 0xe9429f8595006a 0xc8c2c584f10752))))) (q (q (q (q (w 0x2e443a5886d0abe 0x1f7c1ef83950716 0xeec3ed87e70f7a 0xd8e1a48b90806b) (w 0xd43f18a1b0fc9 0xeec1b18b770d36 0x1aa44e9867909de 0x1064343870f1356)) (q (w 0x25745868741165e 0x16b434687dd0bea 0xd4c3ed87e90fce 0xd4e1998b90806b) (w 0xd234dc9750be1 0x1fa43f385ad167a 0x15662ac8b1a806b 0x156427787150cf1))) (q (q (w 0xd412e84510fd2 0x10ca2acc68d0fba 0x25d45e5467987fa 0x1c1e2fa8b0d0d0e) (w 0xce43de87d70fbe 0x156412e87e90916 0xd634687dd006a 0xa822acc09916e1)) (q (w 0x114412e468d84ce 0x12b425583208e97 0x1e1c079893490f3 0x286e0a087a302be) (w 0x157c2b3839916b5 0x18d432481ec9637 0x2cd61fd84828c93 0x136424e878701e6)))) (q (q (q (w 0x1e8c1e287411282 0x5045848138967b 0x2c263d18b3d01fa 0x122c59ec3c51315) (w 0x1da2584c7dd1612 0x1f7458481651436 0x1bb42a14a1b8fb6 0x7041a284990936)) (q (w 0x16142c484d909b6 0x2cbc3a089d31282 0x10d401986a28383 0x104c46f46a3827e) (w 0x53c22d87688ddb 0xc8246fc43909b6 0x10ba584c457089a 0x14a25adc32307f6))) (q (q (w 0xc841918bcd8a8a 0x157c1ad837110de 0x2f3c27886d0979f 0xf426c84990bd6) (w 0x25144a085690076 0x1d040e086a70e1e 0x14542e5895d165e 0x15145ca46a7878a)) (q (w 0x1f845b286a68da3 0x1f9c3de87d70fbe 0x1f7401a87db1436 0x2d961b88ba88d4f) (w 0x1f840aa86a71612 0xd43ed8a1b0fba 0xd6c5ad83a48d4f 0x14e411f860a96b7))))))))) (q (q (q (q (q (q (q (q (w 0x2bdc2c285890d26 0x1ef43eb87df15f2 0x15a45ad855e95ef 0x136424c849b15ee) (w 0x2514586897502aa 0x1d044a08b2f13a6 0x237c1e285f50d0e 0x286c3ee8035078a)) (q (w 0x1d044a084ff0fb6 0x21d2353c6a70fc6 0x262a43ac41b0726 0x1f741e2848b02aa) (w 0x702353ca1b0d4e 0x172c3eb87df02aa 0x149415341c18a2a 0xfec5d54525886a))) (q (q (w 0xf142b581c091bf 0x165a0e0c7e5006a 0x182c0f585b504a6 0x1ef63de87df0c9a) (w 0x1a4c24c85b30bd9 0x16240ff85390f7a 0xd7c57c85530b0a 0x2af41e2856b06ca)) (q (w 0x1bf427987d70fbe 0x257438788b10e52 0x1f8c3f28b0d0de6 0x286c3ee87e70382) (w 0xc403441c18d4e 0x1ef62c085f28d4f 0x1f7e302864703d5 0x1f8e4ae870f0b29)))) (q (q (q (w 0x7060e085f70069 0x2e023f2c5330a51 0x9941544a1b87ce 0x2bfa57bc0b3157b) (w 0x70457fc491078a 0xa1c2e341c18fba 0xc5c18d8b7696b7 0xd42fb81c0972b)) (q (w 0x179c29182a68383 0x2f3e2488b1c8a47 0x2f4613381f305d1 0x2e325e9c3ff0b51) (w 0x11fa5c6c9a7129e 0xc825eac399071e 0x99c1754bd78726 0x10e45e787dc97b3))) (q (q (w 0x1f745d78b1c979f 0x7045e787db0872 0x2f3e1e28b6c975f 0x2f6e2df82610b49) (w 0x1f72370c3c50dc1 0x1b843ee4aff95fe 0x2ec2370c8b10d96 0x2bfc3ed86e10916)) (q (w 0x1b420e0c1c1175e 0x17dc0e046e189f6 0xd6c34f4035806a 0x1a7e19a85288383) (w 0x7da57fc41311a9 0x246c1904baf841e 0x2f7e19a8b9097bb 0x136455185810605))))) (q (q (q (q (w 0x17d445886870d96 0x17a2551c7dd1712 0x2f862d58b898556 0x2e425f1c8790909) (w 0x106c57f4be5865e 0x2354040848495ff 0x23c0424be786e6 0x2fa62d685f0811f)) (q (w 0x23625f5c3ad08fd 0xc4c34b4bed86ae 0x8fc121860a8d2f 0x14f40ce851a97df) (w 0x2fc613782588a7b 0x16ea5f9c35b0769 0x1692388c6910e22 0xff458b48dd91ba))) (q (q (w 0x99c4698aac962f 0xffc080848891a7 0x2fde21c8bde97eb 0xeca5fcc4270765) (w 0xde431c4bfb86de 0x29c1fe8ae897fb 0x2a4e1c68a9297ff 0x168a12bc65b04ad)) (q (w 0xec4240465b849a 0x122c46f4c01886e 0x12443ed849d0f0e 0x292a46fc7dd1546) (w 0x1f45694a4b84aa 0x20403c8ae89547 0x2fb65f685289807 0x2f32367c6cf09b5)))) (q (q (q (w 0x160c1824bcd8662 0x224433e84db0bb6 0x1d044ae88b11282 0x244e19a8912980b) (w 0xbaa603c5ad12cd 0x29c0684c0984d6 0x303604580151817 0x237c2fb84190fd1)) (q (w 0x12c45f28b768833 0x2e541ec841909de 0x237c3f080350fb2 0x21dc3a588de8833) (w 0x10643f3825d0e97 0x106646f80350fb2 0x1fa420c87150da5 0x10ba20cc8df0bee))) (q (q (w 0x2ce2369c3b308ee 0x10643c387db092e 0x237c2fb87e90b5a 0x2ddc19884fe8833) (w 0xdcc25383b31636 0x16b420c8b6917ce 0xf642c685f70fd2 0xd43ec88df172a)) (q (w 0xcbc43544198fc2 0xd43a587d88e2b 0x237c20c87e704ba 0x1066197842e806b) (w 0x4f23a5c66b052d 0x77c2a947e1808a 0x16e42db8a6491bf 0x2dde070847096d3)))))) (q (q (q (q (q (w 0x1daa5cac4fb11b1 0x5540b287a50146 0x304624585f0981f 0x30420682730111) (w 0x41c08281bf0406 0x1a1c31383010606 0x286c23840898daa 0x18f2060c439129e)) (q (w 0x6fc1018387081a 0xc0c101c107020a 0x30433e86230602 0x1fd43df87ed01c2) (w 0x303c4fa40c18682 0x57c0aa87890f4a 0x3bc49a42738282 0x10d2311c169081b))) (q (q (w 0x1a1c181462788aa 0x286e24e8b228c7b 0x2c8e2d585a50ff9 0x1e22607c2391109) (w 0x5040ae813901de 0x10dc1d884889827 0x1fc407e8c1587f6 0x13c6098c0f097a)) (q (w 0x305e058821b00a6 0x2ada60cc2bf0ffd 0x5ac3c4849d0476 0x3bc58787889837) (w 0x28841398c1b0272 0x2c460b874d008a 0x303c3a64c178996 0xfec3f884bd0282)))) (q (q (q (w 0x10e421980810272 0x1362607cc170162 0xf1460dc63d0daa 0x1fbc3c484930476) (w 0x12f4607804502d6 0xfec09c87f10282 0x305c21c84330102 0x2d643f84c0f8162)) (q (w 0x1e241fe83fb0ffa 0x5cc0b684330e9a 0x1ffc058813914f2 0x2c8c4f44c178bee) (w 0x56415f894d1647 0x10cc24b84550ed6 0x1fc04087890fe2 0x8ec60b80ef01fa))) (q (q (w 0x303c3f985f70ffe 0xc8c3904c0f8162 0x12fc21984370872 0x30760fa82ee8e43) (w 0x303c49f84bf1179 0x307e24884d8917b 0x1c841fd87f1117a 0xcc25f83c71826)) (q (w 0x2c4021874d127e 0x305a45ecc0f0fa6 0x1d3445e87f3048a 0x22f660787d30086) (w 0x56c1818323132d 0x2043c48aa9086e 0xf2445e80ef01fa 0x1243a680b1048a))))) (q (q (q (q (w 0x303c3e9893f0086 0x124460d48bd8066 0x265e27d8566927f 0x1f4c16e81df0461) (w 0x36c309823b181f 0x304e45e87eb046e 0x17ca60bc49d09b1 0x1fcc60dc581093a)) (q (w 0x4f40b58789122a 0x1cd43a688bd00f2 0x304c36a8c171826 0x3f43f884bd01f6) (w 0x1e2448a87f30282 0x22f403c813d02d6 0x2a545bd4c138e9a 0x2043f884bd092e))) (q (q (w 0x1e2448a87f301fa 0x22f403c813d02d6 0x1fc2609cc130e9a 0x303a60bc4bd01fa) (w 0x1b5411b82390c26 0x13625bdc4d716f6 0x125c5bd80c10112 0x1e240bf87f10fd6)) (q (w 0x1efc07780fd01f6 0x14c06d88bd0fea 0x23e460b84cb1826 0x15045324089917a) (w 0xafc59140c18a7e 0x2040b8876b16b2 0x1e2424b88f900fe 0x17dc3ff88bd01de)))) (q (q (q (w 0x2243f98c13048a 0x1e22044c0fd0fe2 0x304c04480ef02b6 0x2c8e058813e8113) (w 0x29d2044c8bd0112 0x38c3044b7b8c1e 0x304e15c8300981f 0x305e18082750be1)) (q (w 0xc82610c0e50c0d 0x222a611c4b1095e 0x9f41774c2586de 0x1fdc0cb4c2785da) (w 0x30ae03f85a49853 0x106c20e841311b9 0x2ffc23148dd9562 0x237618d88dc97ff))) (q (q (w 0x13c43f24bff97fe 0x30b60fa82ec8fcb 0x2e72617c09915d1 0x6d411a4b9d89f6) (w 0x16345644c318392 0x8cc50982349867 0x30d60d5852a9427 0x4ea61bc0890f49)) (q (w 0x1241db4c3982da 0x30f61c583789877 0x159c2b0838f06e9 0x31064d483a6987f) (w 0x19c03581d315b5 0x2306460851c95b7 0xafc29a8c438bb6 0x2e6c27d8b5c988b))))))) (q (q (q (q (q (q (w 0x9842df85a296bb 0x22e645c8ad8988f 0xc82624c1ab045d 0xe642b143318662) (w 0x235451b832103be 0x231427e841d05ba 0x213433e85a90b4a 0x36c4e38a3b0602)) (q (w 0xcbc2198c0300fe 0x28d41fd8079086e 0x3dc3c987af028e 0x28ee4858101100e) (w 0xac44bb845b0ee9 0x1e42198a3b1897 0x28ee520890b07f6 0x158c2f881df1459))) (q (q (w 0x2932516c4fd0b56 0x29640cc81a11426 0x1e421b83230762 0x13cc485847d146a) (w 0x95416a8a3714a2 0x28f458487bb056a 0x242c51a836d113e 0x1e9a52cc4c1138e)) (q (w 0x11f423d8a59149e 0x1ee252cc4c11216 0x145427e8a5911da 0x1304485847d146e) (w 0x296460187b494b3 0x28d252cc4c1146a 0x24845f54c4d9806 0x1e42444beb886e)))) (q (q (q (w 0xc841f78beb189f 0x31464e38a351216 0xeb421788751515 0xfbc51a8beb18a2) (w 0xf6c48589c70642 0x12021edca3507ae 0x313c4854a8b80f2 0x13344924beb8866)) (q (w 0x14d42798a071186 0x1cf45f544cd8f76 0x1cf64e3890b0642 0x294a492c47f1215) (w 0x1fc3d385a9138a 0x153406d890b0202 0x26f42a6856b09fa 0xb742d5873894a7))) (q (q (w 0x40403f87a70b4a 0x2c6c2b184ff03be 0x122406d8a5314a2 0x2934492848b0732) (w 0x18e4485873d1116 0x28d45428a3507b6 0x1ca4514473987b6 0x169416e85ab118a)) (q (w 0x1cf62b184ff03be 0x1ce648583fb0e71 0x281c15182ab13d5 0x28a620d848293d7) (w 0x6342e44a538642 0x14bc28081b10b4a 0x1c5c5024a858a52 0x2fae03c8436940b))))) (q (q (q (q (w 0x21ec38b88d71465 0x1ee246bc5350a32 0x10cc2d48b09099a 0xfec2b5807900fe) (w 0x120c24589f0899b 0xfec2668abf138a 0xcbc4de84fd0642 0x1ebc4e38323066a)) (q (w 0x28d4485836d06b6 0x1ce451b8a510ad6 0x27742d487b8899b 0x10e4584807b0f76) (w 0x2afe1fd842f086e 0x2afa628ca770a35 0xd6c4e3851509fa 0x294451a890b06da))) (q (q (w 0x2afe2668739146e 0x23745ff83571509 0x2cc03d8bed0a02 0xfec5ef84371612) (w 0x28d44e383b7008e 0x2afc4de48dd9216 0x28dc1b684cd11ba 0x242c51a83db0e72)) (q (w 0x133660387b887b7 0x1eec21c84fd0b52 0x227c51e81631612 0xf6c3a489c7085e) (w 0x290415a807b0f5e 0x227c51e84370166 0x271c2178b090f76 0x1ce6545890a82c7)))) (q (q (q (w 0x1ce20b1c51502c5 0x23761d9873990ea 0x10bc21b816306da 0x58e4858a35138e) (w 0x26761e9899d14d5 0x1ca4154887b1411 0x122c4ce8a509413 0xcbc43c878302ba)) (q (w 0x271c4858a3502c6 0x24941ed87490f5e 0x313c219415d8872 0x576485815d07b7) (w 0x22cc4e2856b13e1 0x145427e8a510916 0xcbc1b6832106b6 0x58c485815d138e))) (q (q (w 0x27ac5204925946a 0x22ec5848a590f72 0x1e403f87830866 0x1ebc492848301ee) (w 0xdb4190851509fa 0x242c0ae89c7065e 0x16120aeca3502c6 0xfec0ae416393e6)) (q (w 0x16ac2f4415d9216 0x26761fd890a924b 0x23545618875085d 0x2f5439e855e93d7) (w 0x10cc3d3841b0642 0x1e0c03c810100fe 0x36c4f5832f10f2 0x28dc4ce88d50912)))))) (q (q (q (q (q (w 0x242c51a89c702ba 0x1a720aec5150f5e 0x15a42c446358c6a 0x14045848bec8d3b) (w 0xcd44e38a3706da 0xfe451a815d0f6a 0xad43a5473d9216 0x2cc2ea8a410e46)) (q (w 0x1eec5038a3d0132 0x1cf4584889f15d2 0x14cc0cc8b910872 0x1ee428085290a62) (w 0x5743da8335138e 0x28d4485836d146e 0x19842d58a048e7b 0x66403d82970b4a))) (q (q (w 0xc8415a83570a5e 0x1eec51e841b1482 0x227c24180990166 0x21ac5748beb1612) (w 0x271c1b6873d07f2 0x1ed419a87af1216 0x120239eca3502ba 0x271c5c8887507f6)) (q (w 0x28d419a86391216 0x5743da873d189a 0x14cc0cc88b482bb 0x169239ec5290a62) (w 0x1cf4280874b80f6 0x113451e884f056a 0x2644f5844f083a 0x2b4c0598a410872)))) (q (q (q (w 0x242c0ae84c1066a 0x1cf651a8ae9138e 0xad42ec819912c9 0x2c241ab884f0a5e) (w 0x16941b685ab0642 0x290421c809914e6 0x28f403d8c030166 0xcd4569873d014e)) (q (w 0x271c485815d0982 0x18e245aca3515d2 0xd5c190836d0e72 0x1cf445a85010a52) (w 0xcd45748ad313d6 0x1ce64858a35138e 0x28d421788dd086d 0x2774426473d938e))) (q (q (w 0x27ac5288739137a 0x2c24427835b0872 0x242c51a873d06da 0x57426089c7085e) (w 0x27ac21b84fd1152 0x1ce44858a35138e 0x16a451685a48e7b 0x122c080807f100e)) (q (w 0x2a1c5ea847f01b6 0x1ce40ae84c106da 0x29ca454c90b146a 0x242c51b8aff16c2) (w 0x1cf419788a90642 0x2cca45ac9c7146a 0x22a419088b509fa 0x1cf41978739138e))))) (q (q (q (q (w 0x28a421948a9946a 0x293245ac07b00fe 0x201c06e8a551862 0x13044de89c514a2) (w 0x23761778a4102ba 0x293411982370605 0x29dc28f81990342 0x155c37c86f50d0e)) (q (w 0xd6c1d888dd03be 0x2cc0a184891482 0x12ac219879300f2 0x57426083230836) (w 0x26f445489c514a2 0x22d448d8a3d0e72 0x23764858a350e7a 0x2c2446bc8d7109d))) (q (q (w 0x1e451d84330872 0x271c45a88dd0906 0x57426083231216 0x26f445489c50636) (w 0xf6a45ac73d0e72 0x242c45a8a3715fe 0x2c6c46a43db946a 0x282453548b586da)) (q (w 0x122c03c807f1476 0x2944191848908fe 0xc841b688b5138a 0x271c39e832f07b6) (w 0x242c27f815d0982 0x1ce44de88a9146a 0x195c113415d933a 0x195e5438a5287b7)))) (q (q (q (w 0x1ce621b84330696 0x27fc05883fb01fa 0x1cf6423815d0092 0x27fc454c0b11511) (w 0xc0a46ec15d116b 0x8d411b81df142e 0x22d2485c1410466 0xbea45ac15d0e7a)) (q (w 0x2676108896584fa 0x4fa4dec0b102b9 0x57439e89bd14be 0x121420a8bd6938b) (w 0x7ea4e3c3490912 0x284c61881b50316 0x5744de8a8893d7 0xff447649f18e7a))) (q (q (w 0x57409f84fd11db 0x10e446b49f38e7a 0x10dc21985e50646 0x13cc03f80810546) (w 0x29844f589f3109a 0x4fc4e282d51806 0x22d44f8884b02ba 0x30f41db48d78e7a)) (q (w 0x2816622884e93e7 0x1dd40bf8c251612 0x10cc19184390196 0x298461882a3086e) (w 0x300c077807f0102 0x4fc4f888b5108e 0x5740cc88d7027a 0x1bb421a4a098e7a)))))))) (q (q (q (q (q (q (q (w 0x28143ba46ed876e 0xc8c0cc891b089a 0x220c4914a058872 0x1d5c0bf824508b6) (w 0xeec5028321184a 0x3bc0cc88d7027a 0xc8c2198c0314c2 0x211c0408437065e)) (q (w 0x22d439e815d027e 0x1a40bf492393e2 0xdbc44f80310e7e 0x10cc1978923076a) (w 0x20411481f1086e 0x4f409f8a0901de 0x211c39e88b511ae 0x4f406d890b02ba))) (q (q (w 0x271439e815d027e 0x1cf62b985ee80d3 0x1a60ae80b100d1 0x57439fc0b11349) (w 0xcda46bc9ff116b 0x248e21b84330696 0x116c51149a587f6 0x120a4e2c17f143a)) (q (w 0x27fc50f89c510f2 0x10cc1a584bf105a 0x4cc09a83fb086e 0x1a40ae88dd0086) (w 0x294a46bc8d713fe 0xfec39c49c58696 0x10dc4e2843293e3 0xfe44168a870162)))) (q (q (q (w 0x1a425f89ff11ae 0x3f40ae48d782ba 0x2dec18149c593fe 0x271446b4a05848a) (w 0x20b44e289f091af 0x235c51080b513fe 0x235e03484bf02ba 0x22a24e2c1af054d)) (q (w 0x27c60ae88d70092 0x32c5348c450ee5 0x1fc61882a30bca 0x10dc1918c0314c2) (w 0x66404084330872 0x3ec402813d1216 0x36c03484bd13e2 0x57446b8049027e))) (q (q (w 0xc6c0c886a69413 0x2b7423182d302fe 0xa8c0d485e50196 0xad44fb8a268d4f) (w 0x16a43b98a691082 0xdbc2ae889f1612 0x8a435387f113d6 0x4f44858a0903be)) (q (w 0x1fc07d880501b6 0xeb40778c0314c2 0x10cc21c8437065e 0x12409f883b0102) (w 0x12f44f8815d11ae 0xc8c62243ad80d2 0x10e41d689631222 0x12409f80810866))))) (q (q (q (q (w 0x12f43b9815d11ae 0x29a2353c9f100d2 0x274c58485850a6a 0x157c33a8569072a) (w 0x20ec42084ff144e 0xeec07d880501b6 0x10742ee85c893ef 0x6344fb85a5143b)) (q (w 0x1243f889eb036a 0x258c19a8a8301f6 0x29a24fbc08100fe 0xa8c2f280cb0d4e) (w 0x28240cc81df13ee 0x1fc04084331216 0x3ec40280db027a 0x258c4888049027e))) (q (q (w 0x12f44f8815d075a 0x57405888d700d2 0x2c4601813880d3 0x6c2065c9ff02ba) (w 0x6c62948531039e 0x1c12a89b109ed 0xa4c28f81e703ca 0x21ec1118227052e)) (q (w 0xc1433e88a10cc2 0x20409b43ad8342 0x1dcc02280ab1702 0x19860b381650eaa) (w 0x116c353c0810865 0x1dcc42180ab127a 0x235e0ae82b10566 0x1f82484c90911f1)))) (q (q (q (w 0x59c33087550856 0x5943b946619212 0x242605589091217 0x4e4488c081086d) (w 0x57446b86611212 0x32c530883713fe 0x4e403f896c8cc3 0x1a40ae88d7816a)) (q (w 0x19843f849098196 0xaa43f946619212 0x228411381990342 0x8e40ad83030cfa) (w 0x3bc03f87570f26 0x4f409c8033008a 0x5740658a610162 0x198425e87dd13fe))) (q (q (w 0x56c18140cb80d2 0x242662587f28cc3 0xeb249ec161112d 0xeb6158823902c2) (w 0x157a4b1c0b10271 0x14c24d8c567175e 0xc8c28f49f1866a 0xee44e383b493ef)) (q (w 0x28261998320938f 0x6c2065c8b50195 0x2b342f848b5866a 0x169427885ab0a3e) (w 0x2e41494a1f8b52 0x18944a38775020a 0x213c33b867308b6 0x9542d686af1336)))))) (q (q (q (q (q (w 0x125c50f884d145e 0xc8c21980db0282 0x32c0ae8131086e 0x1a43ee81a1106e) (w 0x25b453087930fe6 0x32c0ae813100d2 0xd0c0e188ca8173 0x9dc2088387040e)) (q (w 0x137414985f10be6 0x1ca428e8105020e 0x233c3128941128e 0x19d433b8673118a) (w 0x287c420825505b6 0x32c06d8141093a 0x68440b87c51072 0x1fc403484bd0fb6))) (q (q (w 0x10e405c84bd0f22 0x25b421b84330646 0x3bc03f808114c2 0x1a407e8c0314be) (w 0x2e6065815d0262 0x69a103c4f30b29 0x16620d3c3090d2e 0x25c411142778e1a)) (q (w 0x1d5c25e875489bb 0x1f7425e87da8ce7 0x1a5e12a82928ceb 0x2e40ae89bd027d) (w 0x143c34f88508173 0x8ec38246af8a1a 0x1fcc25e87f08e0b 0x19d603486748fbb)))) (q (q (q (w 0xcd453d86ed15d1 0x104c21388e08ddb 0x193e32782228827 0x266e42684bd1081) (w 0x211a4dec3350a5d 0x10d250fc82d097e 0x2372510c357069a 0x4d44d240b98172)) (q (w 0x27fc05c80cb02ba 0x288e10c857c91bb 0x175a513c439174d 0xccc32b4a298b5a) (w 0xfec32bc4370866 0x27fc50f88dd145b 0x57405c81350266 0x77c50648dd8196))) (q (q (w 0x287e1fe850093ff 0x32c09a81331829 0x28be0ae80b911ba 0xc0a51ac2390ce9) (w 0x6844d14a378cfa 0x19d406580330282 0x23740228673146a 0x28ee517815d0172)) (q (w 0x13fc21b83b11361 0x25b413282690106 0x1a45308a3b117a 0x57446e80cb026a) (w 0x17e251ec0b9145e 0xcd45ef852f0bc2 0x14c251ec8dd147a 0x287e19a8ae9143e))))) (q (q (q (q (w 0x99433281e7141d 0x298451d88bd12da 0x19cc51e8a63143e 0x5040348a2f0cea) (w 0x11406581350066 0x22f60ae80b911ba 0x283e1f9841b0865 0x2e40228a350ce5)) (q (w 0xbba50fc8dd02ba 0x95433289ff93fe 0xa2c0d884f10b36 0xcd4099814100d2) (w 0xff44cd808307ce 0x57409a88dd15d2 0x89c328870d0196 0x19d445e8199143e))) (q (q (w 0x277a328c0b90066 0x19443ee82a30556 0xcc0a08ae90106 0x32c09a88bd0332) (w 0x237402286730cea 0x298a328c15d0172 0x66428f84f31362 0x266c27f826514c2)) (q (w 0x10dc1d8832304d2 0x19440db896d0106 0x57409a88bd00d2 0x1a605c88dd0196) (w 0x1b9c4b88a35044d 0xcc33a867300d2 0x237445e8199008a 0x237460a815d0172)))) (q (q (q (w 0x57405c8133026a 0xeec5f940698196 0x32e0ef8a3e8173 0xa9c099c07b0541) (w 0x5764fd85ee826b 0xb620dbc07d0b49 0x63400b4651849e 0x19ce2d688408ccb)) (q (w 0x159a33ac4f30b2d 0x23d21c7c561071e 0x26cc01a45678476 0x22f61e287528fbb) (w 0x22ba46ec3c90b15 0x310426d48f5807e 0xfe42d0499b878a 0x223e04e888e93bf))) (q (q (w 0xbb24fdc3c5074d 0x287e1c785611446 0x192a511ca5d0be9 0xbba517c1eb0c0e) (w 0x3f449a4a3581fe 0x1ecc4c081969477 0x28fe3d98196947b 0x56c24b830714d5)) (q (w 0x29060408922860f 0x1f52526c15d0bad 0x6ca528c5a31176 0x2d520d9c13d0092) (w 0x14c2529c2a900fe 0x13ec2954a5589f6 0x297614082e894b3 0x8ba52fc0810b49))))))) (q (q (q (q (q (q (w 0xbb2530c1d10396 0x2cd2531c1ef14ae 0x9ec52e4a698916 0x2a1607d880694bb) (w 0x13a544c1710279 0x2afe4918a8b835e 0x2b3642184450ee5 0x2b7630586db0655)) (q (w 0x258a59ac3610749 0xff44914b6181de 0x258e07d8962975f 0x994154822d05dd) (w 0x1224543837697af 0x2ffe1f9832097d7 0x1e422ccc70b0b31 0x20ca61ec491093a))) (q (q (w 0x16b44324c418b5a 0x312e2d6875e988b 0xc2626c4f30ff1 0x196032806d072e) (w 0x2c8261fc1f5187d 0x29245f54b218b56 0xc5418b84b89493 0x275661e89d498a7)) (q (w 0x122462ac08305d5 0x297c6044c578202 0x316e2b587b698b3 0x31761ef83e10641) (w 0x298262fc3c509b1 0x161a630c18b03f6 0x319611d8c638a6a 0xe9a633c01501a1)))) (q (q (q (w 0x130c1b087410d52 0x31ae1b0847298d3 0x2daa636c3371721 0x12443d64b6b8ad6) (w 0x2e743d98a7e98df 0x6ac4d84b9d89f6 0x16a42df826b147e 0x14aa638c4fb0b42)) (q (w 0x152c54f4c738a8e 0x31de0c581f118eb 0x1c5c06a8a250bad 0x1eac26188b1173a) (w 0x13ec2d085ab066a 0x195c3d64a258f76 0x14cc0ec81db144a 0x28fc0fb81ab0a56))) (q (q (w 0x31da512c4fb0f66 0x62c0f88a9f069a 0x1d403d87a5144a 0x20c131826900fe) (w 0x16a2512c26b09f6 0x13ec5128b9d87fa 0x1fc03d8656944b 0xccc19088bb07ea)) (q (w 0x13ec3d98a25071e 0x13ec512838f06ea 0xc6c5ae4a25866a 0x31ee52882a298f3) (w 0x1ecc1fe8c7914fd 0x14aa512ca2509f6 0x83c51f854718e2 0x83e51284fb1736))))) (q (q (q (q (w 0x151c29581ab1695 0x2d2e51284fb147e 0x21bc3c18b6f0d55 0x1fc03a87af023e) (w 0x9343d583230bee 0x2d2c10581f30f4e 0xdc41c683910f5a 0xc841c7820f06b6)) (q (w 0x16fc2de83350f66 0xccc27d85a9144a 0xff42d0411f87fa 0x47e27d811f041f) (w 0x83a512c5f700d1 0x17043a14b4b8b7e 0x13ec3d98b4b041e 0x2e7413481b0841f))) (q (q (w 0x73c1078a3f03e2 0x47c44d84fb0a62 0xc5c2de8b94841f 0x29fc2a283208e87) (w 0x1ecc04185a10e86 0x83c1c7811f1136 0x6442be474389f6 0x22ec19085450b92)) (q (w 0x15841c787430b46 0x13ec08f889b041e 0xdcc1da411f8f66 0xf7402383b4841f) (w 0xbdc0c882f88a8b 0x13cc4688b2e85ef 0x1d0e0578a5285f3 0xda2468c6fd0b09)))) (q (q (q (w 0x94c13c43698c6a 0x18d61aa801684f3 0x8ca529c11f0f71 0x19620e7c1d5039e) (w 0x6ac0cb4b4b81f6 0x27525b7c50d09fa 0x6025cec48b0906 0x1bac31f83130002)) (q (w 0x141c0de85430dd2 0x1d240b387ae8003 0xf143f74181921a 0x18fe1ca8562837b) (w 0x1fba374c4a71519 0x13145a646eb807e 0xb0626382c0921b 0xd8a576c4c315d9))) (q (q (w 0x1314482436386a2 0x2d362608740920b 0x29fa3f0c16b0fc1 0xc343714a7f9396) (w 0x1c4628587108dc7 0x2922517c183145d 0x14245324a4981fa 0x24fe25e893e94cb)) (q (w 0x2da2060c5070181 0x115c5f24b698a12 0x27ee25f89fa88af 0x316262fc4bf18bd) (w 0x12fc4cd4c5984d6 0x2c7625f8b1c9337 0xc1a35cc4c30d71 0x185c0204307848a)))))) (q (q (q (q (q (w 0x11ec1bc4c718c06 0x22ec2e485a298f3 0x31fe62e84ee98fb 0x146a640c0790d4d) (w 0xdcc4e34c8389e6 0x15b62b688ca938f 0x2c9a465c38b06e9 0xcdc21a4c858a22)) (q (w 0x1b344ba8a6a990f 0x322e0778b549913 0x2ed62958bb50a95 0x32360578bbf16a9) (w 0x1582647c047076d 0x19040d24c9183ee 0x150e3778542834b 0x19063ab83c91051))) (q (q (w 0x1d92377c0431229 0xe3c2be4915815a 0x14d44344c938ac2 0x14d44334c9590c2) (w 0x21740cb4c9790be 0x2efe0578bbe9933 0x1a7264dc0af12f6 0x2d44e2469d93a6)) (q (w 0x327e1b08556993b 0x29422d3c5ab0b4d 0xfbc56b4a5184ce 0x328e2588a8c9943) (w 0x329642e85ad10b1 0x14340cb4ca7832e 0x105e20b85c69953 0x171e3af83c91065)))) (q (q (q (w 0x32ae3cf84971085 0x1ffa656c3f90f71 0xdb45464caf8b5a 0x40462a8a4e9963) (w 0x32ce29a85d698ab 0x317a65ac1f51191 0x26c3044c899912 0x29ac3788a748137)) (q (w 0xb9e07a82e68de3 0x2ab265bcbef0d25 0x2cc1544aad8166 0x10dc1a58a809973) (w 0x4043d64a818866 0x6bc03c82a89977 0x32fe1328b44997b 0x1582660c0790545))) (q (q (w 0x122210acc93042a 0x6bc1504cc386b6 0x331e39d8be8998b 0x2c862388b210be1) (w 0x1d0445886bf0e52 0x332e08f87b69993 0x32a2666c2550529 0xeaa667ca5d14c2)) (q (w 0x1b4a668c7410d52 0x1294190832f151a 0x334e3bc8069094e 0xe3454980b11501) (w 0x8e45ac4cd58ef2 0xc843bf84b10ec6 0x2c42198a0f07fa 0x1da419780450e8a))))) (q (q (q (q (w 0x1de454183b3076a 0x137c3b984c50eca 0x1a46698a250f02 0x33540588a70941f) (w 0x1dcc2628765141e 0x2dca507c06919a6 0x283a5acc15b048a 0x1a2507c06909c6)) (q (w 0x10b454c4cd389c6 0x11e403484c70eca 0x2a6650787711556 0x2a3454c80b10869) (w 0x1a43bc8aab094e 0x283c3b884c70eca 0x129c3b28a8d16ce 0x283c3b88aab098e))) (q (q (w 0xbfa507c77900d2 0x21540cb492f925e 0x2d9e06e87909533 0x33564148361106d) (w 0x199a5b3c0e716cd 0x39c3c146678342 0x13143d54cd781c2 0x211c0cb4cd98986)) (q (w 0x26364c6822499b7 0x155266ec851032d 0x13742fa4cdf86b6 0x1ffc0d0886289bb) (w 0x1ce61fc873899c3 0xd361a6835710d5 0xd3419084210e95 0xfe42418a870e72)))) (q (q (q (w 0xd5e2638918869b 0x246652885df15e5 0x1f52528c5df0b49 0x8ec1814ce3883a) (w 0xac40a6830099cb 0xb6c01181ec99cf 0x6dc1514ce985b2 0x1ec0db4ceb84d2)) (q (w 0x33b601f8828836f 0xd561aa805f002d 0x92a677c1d10495 0x74e035806703a6) (w 0x33c63bd814d0f69 0x169256fc2b315bd 0x20c58f4cf384ce 0x2a3e0c88a8e99eb))) (w 0x13ba67bc4990d21 0x337a67cc48b0872 0x11c11883b503be 0x19f7))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(2,1805979736741068806),(16,6775141880085588885621298107613254),(26,11677712430),(50,53199082463666751791022216),(52,1835103),(68,12215115830),(71,7859258829188887683222),(77,123615100178952994213257226),(92,113808983597131),(96,36574027906474746008993826),(101,1360181105307025455),(142,990895282853224588),(143,1094503917570736158),(153,101167352037527),(154,12349530278),(162,5756068777307792465944),(174,25300992108),(177,203966655561808),(192,123155906691105),(196,14905419600110310195234),(210,14462490573459618586630),(211,30226244894692669781499910),(216,1040455772025569454),(217,69520872336584250657857686),(219,16376553623),(222,927841585306673206),(224,114363101438023),(227,127243279689435022388150280),(228,96218677321870),(231,128104850071694),(233,62870562861605474578579596),(245,10994520702001000833034),(246,10994736874783114616842),(252,1053945129088696474),(257,25942769225122153660684405521057138665577108447258),(259,13651113095330943262802),(263,1058466322915647630),(266,129207784317098),(299,1801471740409708595),(300,34458075451054643992690728),(302,1094498417932353582),(313,100062068129825),(315,1878064824006098994),(316,130870500135855105277075476),(352,10551893412126692425745),(367,423370803921633306),(371,846779546229620893),(379,12685099164),(380,4243233078744483151910),(387,481935191666040849),(393,14499591248083033849922),(405,194621209362531),(406,1468229558448218118),(408,8523422699330979070151),(422,1094502817858281626),(425,15503917257),(426,114910240563337),(427,23879015370781403396653070),(433,1712329),(436,17614299378252118969355661541422415882),(437,12175328519691929477130),(448,1630361895557636173),(455,129207784546474),(470,2089261520731074994070952180129809),(471,7969934805974838927510),(492,1026944424327389391),(493,3837283081693209870350),(501,185823505580115),(502,513466439257718867),(518,87971601817753),(521,1026940026213752974),(523,134706416476340),(524,118761350357193),(536,118761349890119),(555,16711803081),(560,1026944424662892697),(602,123160135155868),(603,12986944728738331623441),(612,14462679751585358790686),(614,73145841802796294469845022),(617,175925618778137),(622,423364756406353958),(634,194620672491619),(635,194621209395299),(636,10551974489564368805902),(638,15705358563),(639,16242229475),(640,16242262243),(657,75264229494205337832972438),(658,8597223188622178967702),(670,13208413748962376736809),(673,2434149150677748454006948261855266),(674,1013423729169260689),(676,128108541313192),(677,136355079848104),(684,14496194583),(691,486445937515118606),(694,18112901908010467452966108524538298402),(701,15906717868),(702,15906472108),(713,108203104070562660382826534),(716,1860050425496617010),(723,1094498968359288949),(733,13724918087124272185396),(738,136355885498548),(739,1089984369185931345),(740,136355885252788),(745,13577348622738778431536),(762,3539038),(765,1751936541212622854),(766,1860046026913366058),(767,1769950939722104838),(768,297135835857880420980431011864),(769,1787965338231586822),(770,14315123789751604543522),(771,1823994135250550790),(772,1842008533760032774),(773,15089887040847405711394),(774,1896113853172211750),(775,3023169),(776,3514655),(777,3547451),(778,423355959239458838),(780,3514641),(781,544992735825428536),(784,3318043),(785,10671595673),(786,3514653),(787,123708346933398),(788,3383583),(790,2744607),(791,265743167696142362),(792,3547423),(793,14499591230488700059682),(794,114910240571529),(795,15385107005820423782420),(796,127007553347786),(797,3187043),(798,29058531360),(799,1058460825156141226),(800,1008919575893114961),(801,175929980854297),(802,3187015),(803,3186987),(804,2150183021712667094620374800023562),(806,3350827),(807,1445681871819456550),(808,1414162722278776874),(809,423364756406321166),(811,8523422703179470684310),(812,100615985512590),(813,134156727894067),(814,3219787),(815,3219795),(816,175925081907217),(817,2176963526167842045974),(818,109963310661769),(819,31435871654542306642878486),(821,3547447),(823,265739869027041306),(824,51681006338074),(825,1089990964712218714),(826,13651113095330943262770),(828,16309223574),(829,136355885326525),(835,3547457),(836,3318091),(837,247613398103517356855681695750),(838,1094477526137757862),(839,2028478672963555933725056765018140),(840,14942313105852063088706),(841,15052993570294320398402),(842,27808651491856696322809878),(843,11437499272096421175334),(845,27985346652),(846,233662126358576),(847,127558852821199),(849,827009234103651465859982557263),(851,14496784534),(852,3514703),(854,3187027),(855,15369625702),(856,219909976653907),(857,14497136663),(860,481935743771099215),(861,2842911),(863,3514715),(865,1044962122311065775),(867,21140242540),(868,175929980878873),(871,299616552193190518950048956448),(872,136904701657289),(873,8154447287659232092358),(875,126457998663854),(878,1612355193965133894),(880,1121529913650503881),(881,4206308054953573843016),(882,2941275),(884,1026944424931451097),(885,7600878243190485016591),(886,1040456872140914830),(887,1013406134097330321),(888,58830046756912),(889,3416427),(891,3481963),(893,128657021952174),(895,1666398390298755122),(897,133597307232307),(898,1441182120482701337),(899,36573695815546221785268258),(901,3383667),(902,3416435),(903,3449203),(904,297140974714950986839901093940),(906,1094495120471482569),(909,436899197002973215),(910,58830180974640),(912,63474139989883294159470606),(914,59378997002272),(915,977397129965658290),(917,7785513054),(918,14497234967),(923,423388948615282714),(924,1094500068474699926),(925,3121246),(926,208914994782253),(927,14698152095),(928,3506270),(929,100616455323807),(933,134156727763095),(990,208913383956529),(1002,136355885252793),(1006,113261375897646),(1007,2028384577127457100133599765872650),(1008,932332544577421457),(1009,522480785271013458),(1010,127006881423459),(1077,133605361385670),(1078,11678122033),(1079,1504255607157899334),(1080,196819561537603),(1081,196819561537571),(1082,125359158403281),(1083,133605159985353),(1084,1026942225773822109),(1085,3383655),(1086,2629919),(1087,11843233051280771596310),(1088,14497235097),(1089,1117019166458323040),(1090,6308626464),(1091,10551947470165694996502),(1092,103366643826839),(1093,932357836364963985),(1094,36574286156398625823440952),(1095,232749654376484134973912326158),(1096,3449209),(1097,25300500512),(1098,36574286174413574424428624),(1099,175925618802705),(1100,8264979067335235330075),(1101,1094503917638443206),(1102,16309076118),(1103,125358889861273),(1104,3383599),(1105,1585320401054597151),(1106,1693419988130259032),(1107,8486484160886587252763),(1108,14698143886),(1109,1058469622188753101),(1110,3468397745861227175958),(1111,423355959239426062),(1112,3383390),(1113,133605831188693),(1114,1040455772629549230),(1115,29319698112917294823981078),(1116,13356541721272637874250),(1117,133605831123122),(1118,927820694585745424),(1119,436900846807679008),(1120,1697914241036107814),(1121,4464634540025912688710),(1122,3383611),(1123,711647912471961630),(1124,12617998506),(1125,119860794867915),(1126,544999332895195192),(1127,3481959),(1128,226506643931216),(1129,8966153550553756844182),(1130,1058466873409683663),(1131,1035928531287408799),(1132,9150625517433353994438),(1133,133605428519114),(1134,1657381842778980369),(1135,1630397080600928354),(1136,8412692695292820635790),(1137,3023183),(1138,116010826260658),(1139,1026937277300465809),(1140,133603012305049),(1141,8966158066798841749654),(1142,16309305499),(1143,1058448728514674830),(1144,11142297321521979711530),(1145,1094477526137757846),(1146,3468343696068628963350),(1147,175925618925600),(1148,10738720910),(1149,133603280773279),(1150,8670739917045080899614),(1151,101167352135833),(1152,101167352135703),(1153,108205613165563492789141574),(1154,10551947470165694996494),(1155,10551974509357457203214),(1156,1008925625757204537),(1157,981868288160776225),(1158,12765561280205473407007),(1159,124523823969273488976773152),(1160,13288824982),(1161,1040455222873432206),(1162,824245603361079320),(1163,1396182408629731366),(1164,1094498966815842487),(1165,1745049),(1166,30789480038438),(1167,208915330334773),(1168,1026942225169916054),(1169,126457931743382),(1170,1121523865061097589),(1171,4464598511777978187824),(1172,4464594007628595003440),(1173,1558298803491651610),(1174,2629947),(1175,252227970566242318),(1176,3468204076233776087054),(1177,14056855885013754511392),(1178,87971601793177),(1179,73752592536779443454320793),(1180,932341340871843994),(1181,123705729695897),(1182,175925618745361),(1183,436899197003104288),(1184,3514721),(1185,2892097),(1186,3481935),(1187,3449143),(1188,240188780772685932243049463830),(1189,8117288055794293751948),(1190,4464630029825859649565),(1191,3383643),(1192,2892123),(1193,3416379),(1194,2580767),(1195,86322065391674),(1196,87421711761561),(1197,3121499),(1198,3440734),(1199,8043496567099238236206),(1200,3481903),(1201,12550668447),(1202,103915862720668),(1203,544999332492279840),(1204,2629943),(1205,172635338530842),(1206,1035928531555958934),(1207,74055081818198237516447800),(1208,3547439),(1209,1040432131183337622),(1210,3416445),(1211,1117015865104793657),(1212,614054529363309102598229131288),(1213,932341340804694166),(1214,932341891634380959),(1215,14315123807345938333762),(1216,103366643802285),(1217,123705662308382),(1218,102815075917977),(1219,133606032556210),(1220,16309330098),(1221,436900847076114464),(1222,1589797059895312398),(1223,23689822240),(1224,14698610838),(1225,1058448728581857446),(1226,8486515700934635012296),(1227,1094503917571096746),(1228,1062978718233223343),(1229,3579064710502537232398),(1230,103915862761628),(1231,123705259655192),(1232,1094504467595583658),(1233,216198623187435534),(1234,126458535723158),(1235,3383631),(1236,2892111),(1237,3416411),(1238,1094503917571162290),(1239,114363102470286),(1240,1058470170803519662),(1241,927837191353917486),(1242,1040432130981970062),(1243,1117012564959494239),(1244,1612355193964904486),(1245,1117005967889727583),(1246,127558852665510),(1247,8633787858466026315806),(1248,8929278060856559296542),(1249,8634085096041432768608),(1250,1040432681274695830),(1251,8670996655768945770638),(1252,8265123215508995563547),(1253,16309330130),(1254,14497259670),(1255,32039412254177977467748358),(1256,102816686727321),(1257,3481969),(1258,123159933321309),(1259,129206173802669),(1260,15906513068),(1261,3383659),(1262,4464630038625644118090),(1263,134156727894235),(1264,120410080493651),(1265,136351858475181),(1266,29319698112943136233275424),(1267,25568935968),(1268,63777848885280),(1269,8634112156677162000526),(1270,31131906138136776894717966),(1271,3121515),(1272,127008761307302),(1273,8634058125027915120782),(1274,87971601817750),(1275,1612398074918617126),(1276,102816753819802),(1277,1504255607157899278),(1278,4464634542775094444088),(1279,56523849801454888566390798),(1280,16616688732438838669006218255830958086),(1281,247607957051759260403119505414),(1282,58829241057297),(1283,1116979576859156510),(1284,1040456872476901575),(1285,1117021357562339383),(1286,216198623455870990),(1287,121506236194840),(1288,828762946816860199),(1289,1053944579131490446),(1290,136349642858551),(1291,176475576025114),(1292,9150422825756194070571),(1293,3579091737046895820829),(1294,16443449524),(1295,1058470169796755610),(1296,15638012054),(1297,51681006338090),(1298,2039903),(1299,10067058759),(1300,1693419988063158328),(1301,13208332681418425950255),(1302,1040456872946253974),(1303,19949416053143706691256326),(1304,1058466322848465038),(1305,1693419987257720888),(1306,986391134678106271),(1307,27649245216),(1308,1058448728581857422),(1309,120407261962393),(1310,56826413414915290053197854),(1311,810742502202261534),(1312,126457662890134),(1313,13651108582383788974135),(1314,53332421574688),(1315,14698496187),(1316,1053962723153674399),(1317,4243016880121228558358),(1318,544999333834850360),(1319,120960977617083),(1320,1121529911972405426),(1321,1058472916629209118),(1322,1094503917571063974),(1323,103915594293390),(1324,1094503917638443174),(1325,1414193508872806426),(1326,102816753819818),(1327,134156727500955),(1328,101716571013289),(1329,842269349196808334),(1330,32946327961798488759795746),(1331,30226466282647000619483202),(1332,14698102877),(1333,25502244956),(1334,8412728722990328021142),(1335,118761148981398),(1336,123708951306390),(1337,133605361270938),(1338,202317320814640),(1339,3449191),(1340,1013429223841546390),(1341,127007486197902),(1342,8412728729038447345864),(1343,1117026313418997970),(1344,1026942225169875094),(1345,936862535503962271),(1346,1008893738108059706),(1347,120410617782426),(1348,1013397337601654926),(1349,8523323604193573470351),(1350,125359426838732),(1351,136351858401432),(1352,1026944423790428310),(1353,1026942225236975816),(1354,14094090329),(1355,1026944424931451080),(1356,1053941280395296874),(1357,972892982260392139),(1358,1914089222441615402),(1359,8560329705972183711912),(1360,125908712800351),(1361,127008090218647),(1362,87971601694747),(1363,1117012568180719711),(1364,981897980679020598),(1365,981897978665754648),(1366,133603213631654),(1367,1094477526070542490),(1368,8634058125577939419334),(1369,1013397337668722830),(1370,6308692000),(1371,3579091739248066691104),(1372,3023201),(1373,133605361385622),(1374,102816619479190),(1375,63476206412576951104569487),(1376,123707608785049),(1377,1058466322915647686),(1378,18112759891526742782501742838389424141),(1379,1094498968359362743),(1380,133056142303399),(1381,101167352160406),(1382,9150566928848098377817),(1383,544998783139381304),(1384,436900847076180000),(1385,127008090243279),(1386,53332421525578),(1387,8634067138824709456076),(1388,199018786078794),(1389,62871485144761566481203340),(1390,282281160255261575416230772770),(1391,544987235649716256),(1392,134702725243050),(1393,86441664356061815668711446),(1394,8412665670396320243912),(1395,515043509127709532471063355532),(1396,127007687565462),(1397,101167351095319),(1398,12765628834200219279389),(1399,716156463458951310),(1400,202318260568105),(1401,1099011914909311159),(1402,175929712615456),(1403,12550856870),(1404,1657384043413250121),(1405,134156727762995),(1406,233653469315120),(1407,1058466323519676623),(1408,133604756594739),(1409,1657384043480358991),(1410,106389051217824415813804064),(1411,436900846807670816),(1412,136904500256972),(1413,15348127970173423124512),(1414,3407966),(1415,436900846807285789),(1416,123709622050973),(1417,63778922938460),(1418,6308692016),(1419,16309223607),(1420,29058596896),(1421,129207784677578),(1422,53332488683599),(1423,14497235123),(1424,940939010906204986586681794586),(1425,10671571086),(1426,544999333499224152),(1427,8707921672962785788108),(1428,145657470096019569166547312004427082432546),(1429,7181418588),(1430,87421510402081),(1431,3473502),(1432,133603012305055),(1433,133605831123154),(1434,100949253964441708053258310),(1435,423369154989801494),(1436,7785398364),(1437,1013397337668788374),(1438,436900847076106272),(1439,1035946675645563080),(1440,14094483545),(1441,51681006272538),(1442,12349530290),(1443,136905641050262),(1444,1657384043010449456),(1445,102816619421838),(1446,28723388447),(1447,940939013525358918276846411805),(1448,74961665912330613857763511),(1449,1711431086494081075),(1450,100616052662426),(1451,25503309940),(1452,57179973591057),(1453,134706416484541),(1454,1094503917571113162),(1455,1058470171944542412),(1456,10738720925),(1457,120960977666258),(1458,129207382008013),(1459,981870484633411611),(1460,36574323072387726801436706),(1461,58830852178000),(1462,202317321011280),(1463,8634098642579275219111),(1464,14496743507),(1465,57179973746720),(1466,468418345470132256),(1467,104575551798932480008347677),(1468,14094090311),(1469,176478797561904),(1470,4280081525947692154912),(1471,15827743316089871466576),(1472,118761349963929),(1473,175928370462745),(1474,13873608934620693921833),(1475,1711434386572664924),(1476,1121530463204868153),(1477,127008090243273),(1478,1022603758023075036290379014218),(1479,14497136791),(1480,1769670),(1481,1666456668710273139),(1482,74962366992199753001402566),(1483,74962366992199753001500882),(1484,720663361889706126),(1485,1094504467595583690),(1486,1008921775722152029),(1487,118760544854169),(1488,8296332500252484433236495423520791),(1489,111838108835827811588194388),(1490,124834061396685075216285780),(1491,14496743495),(1492,14765744330),(1493,120960977617053),(1494,133605428519069),(1495,133606099501206),(1496,133605428519128),(1497,11843246596168608317472),(1498,1117019716348870822),(1499,136355885252797),(1500,73450951463264434129682638),(1501,133603213525146),(1502,226503153811488),(1503,101167351980187),(1504,12349530267),(1505,94909679945352030904270907),(1506,21475827753),(1507,1711434385029013561),(1508,21475295273),(1509,940931148387020655640126701602),(1510,1121523315976560841),(1511,1657383493724545103),(1512,8966176069101918019757),(1513,133605831172274),(1514,130306826453197),(1515,6899906538516784529551),(1516,1094478076094898330),(1517,1121529911972421813),(1518,125358017413273),(1519,15503917263),(1520,1121523865060548665),(1521,8412701696994047139994),(1522,14497210569),(1523,129207382008015),(1524,208915330392156),(1525,1053962723422486682),(1526,9150625517433354133702),(1527,1842027226665984034),(1528,34458075464566542386429992),(1529,114363101986891),(1530,133605361270971),(1531,15503843417),(1532,977397131576467658),(1533,1058460275534569670),(1534,8634116677870720508108),(1535,125358487208136),(1536,66499000698578620929720463),(1537,15503843483),(1538,4464548966684518973472),(1539,544998782736465952),(1540,133603280773274),(1541,972865490711117960),(1542,7969898751339095335057),(1543,123615100291544634567647238),(1544,25503178868),(1545,175929981050912),(1546,986402128183607439),(1547,1711543786435682336),(1548,1116992766971658265),(1549,1711421190150955037),(1550,1058448728716075162),(1551,12986944728738533343264),(1552,122407096840658888262115334),(1553,1026944424931295389),(1554,1058459725644292241),(1555,102816485294234),(1556,819754099772031030),(1557,134156727763099),(1558,1058449279075868826),(1559,127007687565335),(1560,1035927981598785678),(1561,124807925784691),(1562,1044962122311000233),(1563,12214255646),(1564,1013397337870123150),(1565,936862535235526815),(1566,119857237205085),(1567,8670987648019868377263),(1568,1089984367642452046),(1569,36573843430029008950460454),(1570,1089999760805240938),(1571,1121529913046163637),(1572,1040428282691272873),(1573,1089950282781990928),(1574,8486321992267675230262),(1575,120410617757847),(1576,1896072624640639014),(1577,121510666248348),(1578,120960977436859),(1579,120410080772283),(1580,134156727582907),(1581,128653464543262),(1582,1026944424327389329),(1583,1585320401323024416),(1584,1053944579802652841),(1585,1657391190574424112),(1586,1657391190574424111),(1587,65289410570967669760229521),(1588,481935193277063182),(1589,104576031423286146071388186),(1590,126458334396616),(1591,981871586695684126),(1592,193138595101796550231355113478),(1593,1121523315976249510),(1594,74961924229792541808378024),(1595,614089292400864661346956189867),(1596,1053963822531436699),(1597,9150679559526484951190),(1598,1117026313418735794),(1599,68917073743777711762178193),(1600,1769627),(1601,13208386729564038815782),(1602,8671001163217602461900),(1603,1035946675377078422),(1604,481938492617252896),(1605,100616052662429),(1606,101167351988383),(1607,936862535235526801),(1608,8707921672960638042284),(1609,129207784276138),(1610,1117025763930816617),(1611,1117021365884239977),(1612,1116991675178483832),(1613,932346290217803935),(1614,1040432681274695839),(1615,13355924648408021327914),(1616,8634067138824910782668),(1617,1026944424931434653),(1618,136355684065397),(1619,9150675030637351862389),(1620,124806650757288),(1621,1117012564825276509),(1622,986404327475003422),(1623,1116992770998689846),(1624,8412728727938801459403),(1625,1693419988130259000),(1626,129205234262191),(1627,247613398103517356856889974818),(1628,12282380454),(1629,842260002139488286),(1630,1040432131183337627),(1631,12550865079),(1632,101167352135835),(1633,120410617364555),(1634,1040432681274720431),(1635,66528171769948),(1636,8965919312239735300122),(1637,1094501713648107550),(1638,11437499272096421175318),(1639,8375664084311025746090),(1640,423381800648753166),(1641,14832771167),(1642,8265123242997524987979),(1643,711654509138894875),(1644,113260301639771),(1645,1008905284121591904),(1646,1035926881885814886),(1647,1630414672786972714),(1648,9150620988537844391975),(1649,136355885293753),(1650,21475221536),(1651,175925551685657),(1652,94911671576630320557309996),(1653,134156727550135),(1654,8265069139324829949967),(1655,101716705263788),(1656,1035914785915191329),(1657,1099011913835569335),(1658,1769651),(1659,122407429021696242095816770),(1660,1013424276105830489),(1661,896331460222980056011221336171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460996,get4 s2460996 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460996 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262a67ecbef0e25 0x126434947bd8f7a 0x33f42dd4cff8936 0x77c6494cfd84ea) (w 0x2c162208b049a03 0x2b7267bc49b19ed 0xbaa56ec5ad0b72 0x2712681c0f504be)) (q (w 0x2ed40ec81338266 0x17ba682c6c3035e 0x146a683c5870b9e 0x299a684c5350342) (w 0x293a233c467080a 0x10c09d4a6787fe 0x343637b85529a17 0x343e30486990659))) (q (q (w 0x344621d844114c9 0x31ca689c0e30bf5 0x34345974c738356 0x55455a4d158ad6) (w 0xcf428c4d178982 0x346e1dd8a829a33 0x2c8268ec24511b9 0x8ca590c9751356)) (q (w 0x6643314d1f8066 0x198e118823303be 0x17ea60fc3d3183d 0xf42fd4d21813e) (w 0xd043454d2381c6 0xe1c00d8411000e 0x4ac26b84d90be2 0x1ca40838105025a)))) (q (q (q (w 0x231431286111282 0x37424e82db0cee 0x12444a4401b8982 0x32da082c4c101ce) (w 0x66411741078796 0x10462498b76870f 0x146a5bbc4931315 0x66c5004d2589ee)) (q (w 0x349e0f081e5033e 0xbfa694c44109a9 0x16c42cb4d2b8cfa 0x34b636c818909ea) (w 0x25ac24880e71641 0x79c16c4d2f81ce 0x34ce5f882d89a63 0xdac19283c10749))) (q (q (w 0x33a21b5c6a10d26 0x6bc0994d3584a6 0x34de0cc82a48267 0x34e613e82810541) (w 0x221269dc3250a31 0x2a45444d3d8476 0x34fe1348bd28153 0x1e726a0c1a90269)) (q (w 0xacc3c44d438b5a 0x351e24888429a8b 0x352617882f31851 0xbac177820b05f5) (w 0x180c30f80ec9a97 0x884119803481db 0x187e11b80330332 0x158a6a6c4910be1))))) (q (q (q (q (w 0xab430245798af2 0xec01e80ec9a9f 0x22f61e988bc9aa3 0x2ce26a9c5470a5d) (w 0x91c1184b398922 0x1e926abc1ef1aab 0x30643b546eb8dd6 0x1f140764c19942a)) (q (w 0x356601f812e81db 0x356e12481a90465 0x1d32329c1a10ca5 0x2d226aec7610566) (w 0x2ae462f4b498476 0x12443aa4d5f9692 0x317c4a188f69ac3 0x205c35c88209287))) (q (q (w 0xaac47f4d63861a 0x359e12686709acb 0x2d0c308821f1209 0x35a60738741110a) (w 0xc140cc82ab054d 0x93447f4d6b844e 0x1e941598ab49adb 0xdfc2394d6f8f76)) (q (w 0x123c586898b1356 0x35ce07387ea9ae3 0x219a6bac02b0231 0x18740504a199432) (w 0xc2418583568143 0x35de1a187108c3b 0x19c26bcc23b15bd 0x59c3a34d7b84aa)))) (q (q (q (w 0xf046944d7d82be 0xbcc1788a3e9a53 0x36062b588309aff 0x20d26a2cd450f3d) (w 0x32626c1c7ef0566 0x3626c2cc290566 0x57c3c74d87812a 0x362e0af88849b13)) (q (w 0x4626c6c491107d 0x181a10bc2f5042e 0x13ec5934d8f81d2 0x364e0e680d69b23) (w 0x11d2243c48b090d 0x65a1b3c0e506ce 0x32cc43342098412 0x32cc4094d9590be))) (q (q (w 0x5943b24d97901a 0x111441a4d9982aa 0x20ec0cb4d9b8ee2 0x1db422288129b3b) (w 0x367e6c085f2888b 0x10d26d0c527086d 0xfc4cd4da397da 0xcd43578da29337)) (q (w 0x1abc5f68aa29b47 0x368a551c515066a 0x143c2944da38a2a 0x369e19a84349b4b) (w 0x23826d4c5350c35 0x17ac4684dab866a 0x14d45928b1d1162 0x29456548d1878a)))))) (q (q (q (q (q (w 0x23fc03a80d29597 0x15ac6314dad815a 0x31162b58c449b5f 0x2c4a6d8c3d314e9) (w 0x1e5c0cb4db38ad6 0x36de1e987469b6b 0x2d526dccc03009d 0x36e409e4dbb81fa)) (q (w 0x31e26dcc0b50272 0x143c1a64c79871a 0x36f61788d02869b 0x104259ac4c31669) (w 0x13141b34411897a 0x222603d888886cf 0x307a582c4bf1609 0x141c2a14c1f897a))) (q (q (w 0x1f7e0c187de8a87 0x119a56ec18715b9 0x6146934467861a 0x3b640b80ec9a4f) (w 0x6a260c4c11291 0x614500401b8292 0x23d626388f48293 0x34ba4a4c4c319a1)) (q (w 0x13ec2d04a01897a 0x34a625f8d2899a3 0x2b72635c4c318d5 0x12f459c4add8a16) (w 0x286e0af8a1a897b 0xe9a1b5c4bf06d5 0x15ac42544bf878e 0x34be0a587469673)))) (q (q (q (w 0x34ba0a2c1450ec9 0x324a0a1c1450286 0x6a44c94d2f8432 0x36fe2d68c949327) (w 0x1a4212bc00504ad 0x3c0d343d187a2 0x14d466e41a78a36 0x1aca6e0cca70bae)) (q (w 0xf341e846b38646 0x22ac5468b3e879b 0x29942f743d187f2 0x2a8e5518da29b87) (w 0xc826d1c0dd05b5 0x125c4134b8b9716 0x1e0c0ab87489b8b 0x18da0a1c143028a))) (q (q (w 0x54c25b4145810e 0xecc19186dc82a7 0x371e0f7819682af 0x26426e4c2691689) (w 0x8ec1114dcb8166 0x37360b2876c8447 0x25b26e7c16b16a9 0x26126e8c2650166)) (q (w 0x20845324dd382de 0x10c5774dd58f9a 0x375e58d8ba895df 0x17441804dd986e6) (w 0x376e04182a88ba3 0x5fa6eec4cb0bf1 0x9941754ddf8086 0x193e32783029bc3))))) (q (q (q (q (w 0x378e0458175019d 0x32fa6f2c3f10b49 0x5d408b4de78556 0x7d413282ee9bd3) (w 0x57c0aa87829bd7 0x37be0aa87aa9bdb 0x2a526f8c1550f69 0x9bc65b4a959bb6)) (q (w 0x35c433883cf0806 0x2ddc208830115a2 0x19f42498d8b01c2 0x10463a086bf1162) (w 0x1ca444284910f79 0x2bc4bd47bd9162 0x6140c3859a96ef 0x19f42e885ec9b17))) (q (q (w 0x20c47245d18e52 0xd2c1a780d491cb 0x37d6245847e9be7 0x59e0b381650e89) (w 0x37de3db8c6b0f55 0x12ca6fcc14116a9 0x5543d94dfb9166 0x34de1558d369bfb)) (q (w 0x1ce2500c9531401 0x5b409e4dff8166 0x1eb426388269c03 0x131c4164cd999b2) (w 0x131c4174e038f66 0x5343b84e058f6a 0x382627383b69c0f 0x8cc11a81d11b8d)))) (q (q (q (w 0x1d9426387709b8f 0x20f426287b49c17 0x1ecc262883a9c1b 0x20f4261882e9c1f) (w 0x384e26187549c23 0x19ce62084c30ce5 0x2c5a70ac5f714fd 0x34fc27e88ab151a)) (q (w 0x385e1fc89cb00d2 0x1e8e3ed84c50f45 0x112c21583d90765 0x13143b24e1980d2) (w 0x1a1c17f4e1b8ee6 0xc8c46189b69c3b 0x10e422985ab09e2 0x2c5c2d285a9086e))) (q (q (w 0x387e034826907fa 0xf541ec83f114d9 0x2cc70f8e0c9c43 0x112c3ea4e179c2e) (w 0x2c5c59885a51c3f 0x388e034826907fa 0x385e70b80690bee 0x38963da89dd0f71)) (q (w 0x29b65388bff14d9 0x175419183e71681 0x1c2c44886dd040e 0x13cc394872f10f6) (w 0x2a6c23f4b418a6a 0x21544ee885c9537 0xdb4536885110b2 0x137c5d44bff86b6))))))) (q (q (q (q (q (q (w 0x248c21c845317fe 0x1a405983fb1b96 0x13144204bff9c2e 0x389670689dd1c4a) (w 0x1b7467d84f30ebd 0x91443d89db0f46 0xc8c38b82370476 0xafc1d98a331252)) (q (w 0x11547128e1b06b6 0x15ac66c8e0d0872 0x33ec625492980d2 0x225c18285d7046e) (w 0x21ec34386f30e2e 0xaac28e86e70dbe 0xa8c19181410332 0x2e4427782a912da))) (q (q (w 0x385c2b5892919ea 0x383c0598a6d07aa 0x383429a806919b2 0x20fc26287b68dbf) (w 0x21ec0a185d0912f 0x5c28e8c4301a2 0x222c0cc81a90556 0x25b415482a300ee)) (q (w 0xecc67a84330646 0x12c41c684e509be 0x383429a86df0916 0x2cc53683d514e2) (w 0x15ac0348cd91c1e 0x26da2e8cbff112e 0x1a45ff85d10bee 0x22ac5af89228ba3)))) (q (q (q (w 0x13fc03480b307f6 0x1d5236fc5d11c2e 0x50c12284cd098a 0x11542758119124e) (w 0x10cc03f80750872 0xa9c6ed82a90556 0x159c3d18c25045a 0xe642fb89b70a6a)) (q (w 0x77c01985690736 0xdbc1c783b50abe 0x383c0598a6d07aa 0x174436f8e0d19b2) (w 0xe6e70b84ff00d2 0x2174266cb41170d 0x214442c8855194a 0x21745a085ec8acf))) (q (q (w 0x17462b58859194a 0x20c22f6c4c71065 0x1ee236fc7b7098e 0x16b426645ed8bda) (w 0x249e15f89e8899b 0x1ee2494c45117c9 0x230a5f2c841098a 0x329427989dd0382)) (q (w 0x22520e0c85910aa 0x14d442a8ca50ad6 0x15ac0b18206912b 0x81e05a89a482c7) (w 0x1b5c6e584e11801 0x3f44bd813f0272 0x81c1cd8069016a 0x33d44b642078736))))) (q (q (q (q (w 0x2d45bb8a7909c3 0x13ac0d481b293bb 0x1fc219896d0552 0x2d403489dd0102) (w 0x23042eb41b38736 0x10d433985350646 0x1a42fb84eb154e 0xaa41558b550332)) (q (w 0x248c04188e50102 0x81c0d98e11016a 0x26920d9ce170736 0xafc60342078166) (w 0x130c402439b8bda 0x125c2f948c19006 0x89a4d2c8270f1e 0x36945f649dd8476))) (q (q (w 0x2276059889c96ef 0x2a345fd88d90a02 0xcd45ef845308a2 0x6cc28a80690d5e) (w 0x293e1fd8a4e97db 0xfe4213850111b1 0x200c26387a697ff 0x1a42758dca9887)) (q (w 0x92c57381429b4b 0x2a3c0d681af0736 0x10dc15182a911d6 0xe44059807f01ee) (w 0x382c5ff848308fe 0x10e422a8451151a 0x380c0d98da509de 0x50e0348bed1376)))) (q (q (q (w 0x36942778b651519 0x2fb470180690286 0x274c11d85868287 0x14a439889b30a66) (w 0x14042b58b871a0a 0x17b44dd81b30dbe 0x1c2c39485f08737 0xe6c58d84f10b2a)) (q (w 0x17b41f384770b5a 0xc84199886b085e 0x122c25384a5151a 0x1a470189bb0286) (w 0x372a0a1cbed0366 0x3f405a806914f2 0x50e03485f70286 0xe6e26183c90ea9))) (q (q (w 0x1f663ec84c30fb5 0x26924d9ce130ea5 0x2a2c15449a59b02 0x2d40408cf50cb2) (w 0x1a40b984eb0866 0x50c66c80b50366 0x79c48e4a8b97da 0x130c41f88050fb6)) (q (w 0x2b240fb838f134a 0x25d421b8199035e 0x204077874312c6 0x2a342ec8a8f0e32) (w 0x4e4155843908aa 0x19cc5458c8d09de 0x6cc66c80b51542 0x2fb40a185f7154e)))))) (q (q (q (q (q (w 0x1a42fb8e2300d2 0x24765f6814319b2 0x10cc4d2c0810271 0x2d448e84df09ca) (w 0x2fb4034814319b2 0x1e3c26187908287 0x1a42738dca923b 0x2a3e66c8a8b8286)) (q (w 0x14543578a8d17bd 0x2a3c034814307aa 0x6bc3a14a8f8366 0x112c2748c5d1b72) (w 0x6cc547814300d2 0x269454744e99542 0x2d94276814296cb 0x2d454584e90866))) (q (q (w 0x2a42274c069151e 0x13a41ea86af066a 0x6cc28a8069016a 0x1fba0a1ca8f0286) (w 0x6ce0a187a5098e 0x382c15a815d0bb1 0x10e40d9806908aa 0x26ec2d686df0ad6)) (q (w 0x14cc0cc852c82bb 0x13a64f385ee898f 0x13a2296ca4f1885 0x16b40ae84ef0282) (w 0x1a42fb89bb0566 0x17b436f856b0366 0x1c5c1f3859882bb 0x10e454685d91156)))) (q (q (q (w 0xf9c37f459980d2 0x26433e84330e16 0x13bc0a08a4b0602 0x16b403482550b32) (w 0x26ec0ae852d0566 0x17b470180690bee 0xfec5b1415d8366 0x57403484e70a5b)) (q (w 0x166644a885082bb 0x32c442881c110b9 0x140455180690872 0x279e5fc847e912b) (w 0x57403485f7112a 0x2b0c21388d4912b 0x14b6296815d112a 0x21745af8aa30b31))) (q (q (w 0x10e42298a8d0a1a 0x14d40b1459980d2 0x2174652885510a2 0xf9c1f783d910b2) (w 0xfbc28683d882c7 0x22561ea88d516be 0x17dc55181631535 0xeec2cc88950a02)) (q (w 0x1a40ae852d07aa 0x1e9426287f082bb 0x2d042f741638286 0x3364551856b1c1a) (w 0x225c5f289b70b5a 0x2a32296c50102ba 0x18e45ef859986de 0x8dc117489580d2))))) (q (q (q (q (w 0x25d45ab855e9517 0x10e42cc88a50e32 0x1c6666c8e0f00d2 0x229640284c50f4d) (w 0x224e15988930bad 0x14d438c84ef0282 0x1a444a8e0d09fe 0x16b40b18e0f19b2)) (q (w 0x5742968be5136e 0x383c54680688a5b 0x1c645ef8cd88e33 0xacc0b14a8f82ba) (w 0x1d5426287489523 0x274c2c58245098b 0x14d415985d70e3e 0xf741ea8a8f1c1a))) (q (q (w 0x26dc2d6852d0776 0x58c5f28cd900d2 0x57603485f702ba 0x22442ec85ab1855) (w 0x382c15a84390dea 0x2b640d9806908aa 0xfe4241847f06b6 0x29fc2788b6302ba)) (q (w 0x1b7c4dd8ad70636 0x2d8a296c15d07f2 0x272c034852d1962 0x28940ae83f908fe) (w 0x22ac5468b628a5b 0x57403483f91396 0xff4617452d8a5a 0x14cc2978199052e)))) (q (q (q (w 0x1bd433588910bb6 0x13c456c83350df2 0x18e419a8b7706b6 0xff453f452f8872) (w 0xad429784fd0deb 0x336422a844b1c36 0x26dc44b815d02c6 0x14be29680690bee)) (q (w 0x13f41fe8cf50b51 0x57466c852f17be 0x9342d3452f8a5a 0x224415982950bae) (w 0x161438487010cd6 0x17dc2b589b70a6a 0x2645698e0d09fa 0xf647108a8d07e2))) (q (q (w 0x225c29783bb07aa 0x58c7078cd900d2 0x29fa297c15d0a5a 0x1c5c43d86dd09e2) (w 0x383419184271466 0x386c31c83b3056a 0x10e422a844b0b32 0x14bc4db815d02c6)) (q (w 0x1a466c8e0f0bee 0x25bc2d445a78a5a 0x2a44219807b036e 0x169c5ef8e0d0a6a) (w 0x1a42fb89b702ba 0x14b466c83b30646 0x1e8a37cc15d07fa 0xec42ae86671862)))))))) (q (q (q (q (q (q (q (w 0x26421785a90646 0xdbc53683fd19ea 0x2f7c70685350df2 0x17dc4db85a71522) (w 0x58c707814300d2 0x14b466c852f02ba 0x17dc54889b68a5f 0x13122d3c52d00d2)) (q (w 0x3364034852f07ba 0x5845ba44c58a5a 0x131405382451c36 0x17dc4db85350b4e) (w 0x1c641f88ad31c1a 0xeec1ea83d91c42 0x14b466c8e0f0a5e 0x26ea0aec06902ba))) (q (q (w 0x6cc03485f70566 0xa5c26385d6898b 0x1cd4397866b1122 0xccc21a8b870132) (w 0x1b7c0d9815d0916 0x133470244c78b5a 0x13142fb89bb098e 0x17b424585010dbe)) (q (w 0x12942538321151a 0x131e701806902ba 0x1654385872917d1 0xf9c23b8b1b09e2) (w 0x380c546848b085e 0x57403485ad094e 0x310c60e87dc8a5b 0x19ac04c8ccd0cce)))) (q (q (q (w 0x11ec3918a8100f6 0x14d458d85d708ee 0xc8c1998e0509fe 0x17dc4dd85ad0a5a) (w 0x6cc19084c7098a 0x12942538e030bda 0xc8223dc06902ba 0x1316229845110ba)) (q (w 0x50c3f48ce11345 0xc845af8566898f 0x1b4c5ef832f09fe 0x129c24585f709be) (w 0x57423d8069094a 0xa5458085d688f7 0x1b9c43d866b0e2e 0xacc29a84f10a32))) (q (q (w 0x38142fb89bb14fe 0xc8443583230666 0x26425281b3151a 0x57403484a71502) (w 0x6ce23d83f91396 0x272c54687150641 0x129c23d81b307f2 0x6ce034815d094a)) (q (w 0x6cc03484e302b9 0x2a8c2668e0c8367 0x26dc24588970a02 0x6cc0ae8cd917ca) (w 0x5741c68b1a88f7 0x307466688a4899b 0x199c39187a30cd6 0x1ec15980790bae))))) (q (q (q (q (w 0x2a0421780990646 0x13341908a8d082a 0x225470684ff0a6a 0x57470785ad02c6) (w 0x3364494847b136e 0x138c0d98be500d2 0x57223dc15d00d2 0x1bd2266c06909be)) (q (w 0x13345ef84fd1166 0x6cc23d8cd902ba 0x29fc5498b1a8a5b 0x137c034452f9166) (w 0xc8c2d5888c8b4f 0xff467a842f0b4a 0x383429a84cd0566 0x57429784f109f6))) (q (q (w 0x11ec4db81631c1e 0x21da0aec1b30a5a 0x11ec034815d08a2 0x1a42fb81b319b2) (w 0x58e339896682bb 0x16242f9839b1b89 0x11ee2b58dd48367 0x9142db85b90366)) (q (w 0x91457e44cd9366 0x310462586830792 0x572296c9670602 0x5640b145ed9492) (w 0xac077894a8ccf 0x199c36fc91d0da7 0x1c8c343893d1366 0x10e40ae86730bb2)))) (q (q (q (w 0x2a8454684551556 0x2c4448e46f580d2 0x17642a0853f099a 0x25d444889d30bb6) (w 0x24f433f86810d06 0x2aac21c815d1366 0x29e2266c06908aa 0x16ac05883fd1856)) (q (w 0x10e40ae815912ce 0x13ac37a84551556 0x2a3426686df00d2 0x28542f68aa1154e) (w 0x5740a1808909d6 0xba266c06908aa 0xbe2b1839d041a 0x57403484eb0e7d))) (q (q (w 0x2e5c213889a841b 0x2a84225843902c6 0x1a422a8aab056a 0x384455381431552) (w 0x22442ed8a330a66 0x10e40ac83010d02 0x1a422a8aab056a 0x17b655381431552)) (q (w 0x28cc70883fd172d 0xad4550844b0872 0x2aa403484551556 0x26ca36fcaa70286) (w 0x1c8c343893d0da6 0x1bd42f6891d0dbe 0x2aac54682b509d6 0x8345548aa1154e)))))) (q (q (q (q (q (w 0x11540ae8143099a 0x130c41f420d80d2 0x17b66c0856b099b 0x20c2106c5a70419) (w 0xacc04444cd899a 0x14b22d3c15d0286 0x5cc0a08967188a 0x2192296c06902ba)) (q (w 0x1ab42b584f51746 0x14d44bf84e90c76 0x161231dc5070b9a 0x175c62285ad0b8e) (w 0x15d4410863a8b8f 0x171c2e684e90ad6 0x1a0c385889113a6 0x1194180867d0d02))) (q (q (w 0x504296843f088e 0x14b6034815d02e6 0x15ac2e3c5ad09d1 0x504296877d0efe) (w 0x14b6034815d02e2 0x120a31dc3c916f5 0xfe455d81318262 0x57403484ef0a5a)) (q (w 0x4e2296c20d0b4e 0x1de40558b8108f2 0x32944f4814102b2 0x1434289879713be) (w 0x129c25284a90642 0x574034852d0916 0x29f223cc20d0b4e 0x5c406984ef0846)))) (q (q (q (w 0x1a41558c190156 0x14b642e815d0286 0x1d8418082450c75 0x1a4277814102e6) (w 0x219c2968a9702ba 0x1a423c883510ba 0xdc40174479841a 0x5740988432805f)) (q (w 0x13bc31dc3fb0263 0x1b7e10680690da7 0x27a437ac1410e7d 0x1be6190815d194a) (w 0xfe44e58b97167d 0x122c25384a50df2 0x169c23c80690dbe 0x1a7401746df841a))) (q (q (w 0x9141e483210d06 0x4c43b083ef0602 0x13bc0a0816d02e6 0x14b442e815d00d2) (w 0x1b7c41a885d152e 0xbe106806908f2 0x210453282510289 0x125c2a088170f8a)) (q (w 0x17c42eb843f088e 0x19fc4ba867302c6 0xacc18086811122 0x196a098c1431552) (w 0x38442e4863709f6 0x30429a826d010e 0x17ac40b87c50bae 0x21e5538497093e))))) (q (q (q (q (w 0x14f40cc8a591c21 0x4427b854b038e 0xf3453286d90372 0x3042ed8b59088e) (w 0x2aa415988150f86 0x142444882450286 0x16dc2c685ed0ad6 0x3020a2caa70b72)) (q (w 0x130c68e88170f8a 0x2a9c2db85b9028a 0xc6c6c88e10828b 0x17c42eb80870a6a) (w 0x15a42f68131028a 0x25d444889d30366 0x19fc340868310f6 0x26cc18082450cfa))) (q (q (w 0x5c40b9891d1556 0x1a4277814102da 0x50c55482b302ba 0x21e017820d154e) (w 0x974098c0ab15dd 0x56c11d8aab1366 0x1a1c18082ff02b2 0x5740348a6b0e6a)) (q (w 0x2ac57787d8828b 0xbfc55589b30476 0x27a4343815902b6 0x51453586730e6a) (w 0x2aa4159815d099a 0x24742458aa70286 0x2a8403480871846 0xff459f4145805e)))) (q (q (q (w 0x83429784fb02c7 0x5140178aa1010e 0x2ac4d28b80828b 0x5040ac8aab04db) (w 0x24740a2867313d2 0xacc043848b1846 0xbc5548aa1154e 0x5740a18069041a)) (q (w 0xc6c1fa8ad6805f 0x516183875a810f 0x8360ac81610e8d 0x312c43283071081) (w 0x27a41e6cd430b5a 0x25ec07d89ea88f3 0x50c0248c3b0856 0x5143cc44cd82ba))) (q (q (w 0x2c433c4145907a 0x13ac29ec15d0a5b 0x125c23c454180d2 0x15ac1e68a4c88f3) (w 0x20fa0a2c1450a6a 0x5160a2879b08f2 0x219c3cf83070ec1 0x15040a283079086)) (q (w 0x5cc2758a1517be 0xbc0a0816d02e2 0x1a40a1815d0112 0x2c46018a78879b) (w 0x385223cc06902ba 0x112c23c84fd07fa 0x1506034802f0a7a 0x5122f5c26d02b9))))))) (q (q (q (q (q (q (w 0x57404482b3041a 0x31e41da41458286 0xc1a31bc15d0276 0x18dc50a8045028a) (w 0x13bc61185eb141e 0xf340a1815d0112 0x1404034802f1546 0x36fc2ed41458a82)) (q (w 0x21b417f43078bb2 0x4f421588e08bd7 0x18de034844b02ba 0xc1c39186870bd5) (w 0x22450a85011546 0x27b2183c14302ba 0x1d8443187e902c2 0xcc02283070f02))) (q (q (w 0x11542668a150c6e 0x140455181450872 0x574044802f0a82 0x5161e680690286) (w 0xc1e29e84271395 0xc1c2b38cf90381 0x21743578bfd1562 0x1a41e68145063a)) (q (w 0x1f840184145805e 0x1141db842b15b6 0x1a422a815d02e6 0xf360588a6c860f) (w 0x5740348a8306de 0x27fc2e387e6899b 0x33d407d886d0282 0xcc022856909de)))) (q (q (q (w 0xed42af89b11636 0x13fc034815d06de 0xf34034454197be 0x150426343cd82ba) (w 0x114560886d142a 0xdbc1da89b10066 0x50c04484cd079a 0x10cc04081390282)) (q (w 0x2f7c29e84ff0162 0x25321e6c06902ba 0x20ec42e885910da 0xf344bd81730f2e) (w 0x20409c814102da 0x57429e80b10866 0xeb443144c780d2 0x1f4441287810ec2))) (q (q (w 0x387439185d91b2e 0x258c03f85a50b56 0x21b40ae806904ba 0x13fc4b189b0875b) (w 0x29e41918427075a 0x2a0c70c83b3008a 0x13ac21c85990c6e 0x131c22a8a1508f2)) (q (w 0x574044802f028a 0x24f21d6c0690286 0x28cc3ac87230d0e 0x21743bc86af060e) (w 0x28541d68193063a 0x224263843908aa 0x5740a18069028a 0x2a5c3694145805e))))) (q (q (q (q (w 0x2e92183c069028a 0x329438b840909e6 0x37042e881c110b2 0x36144ef8a990d3e) (w 0x143c42e86af16be 0x63c2898193063a 0x197c0a181950a1a 0x132c1cf84650992)) (q (w 0x7060ae812300d2 0x2a5c1838cb113cd 0xbc03481450382 0x440ce81c6805f) (w 0x20cc26188408023 0x1a42288352828b 0x445b4419d805e 0x20543e185d70366))) (q (q (w 0xe6c4ba889113a6 0x91433f86810d06 0x2aac4d9830116b2 0x5b40b88173123a) (w 0x2aa40ae80690282 0x14f2008c5350286 0x17b20d9c06908a2 0x19cc27f89fd1636)) (q (w 0x13bc24583750366 0x67470885350022 0x2a9c2d38339062a 0x46034802f08a2) (w 0x114419783cd1561 0xbc18c831500d2 0x91437840118022 0x6ce1fd8bea833b)))) (q (q (q (w 0x114400884e50c75 0x57439f8069005e 0x84c01840118022 0x706033806d005f) (w 0x15520e3ca0910d5 0x29ac40743078ad6 0x1a42fb80108737 0x13a21d6ccd30023)) (q (w 0x115413643b382b2 0xf36058815c84db 0x11e600b80ab01ad 0x14f21bcc3790771) (w 0x130e034801109ce 0x128438584670dfd 0x249c33e84470a12 0x56418086670766))) (q (q (w 0x95433982b5123a 0x23040a18aa9028a 0x31740b089b28767 0x1a421c844b180e) (w 0x2aa415a8aa10022 0x36c4a544678286 0x58412283970cde 0x2aac00889b307ca)) (q (w 0xf96034815d02da 0x3bc67a80910109 0xf9462e83cd07e6 0x1a41d9846706c6) (w 0x2a9c550801102ba 0x2aac261814504aa 0x23040a18aa9075a 0x1cfa0a1c0690bee)))))) (q (q (q (q (q (w 0x440ae806909da 0x13b44b141438286 0x50c0ae801100d2 0x13b405883ae8287) (w 0x44034815d09ce 0x5c413640118286 0x46008815d00d2 0x11c4034ca6b107d)) (q (w 0x50e00889751356 0x1d1a0a2c0111add 0x1de20aec151028e 0x1eda1b1c7f7013a) (w 0xeb63d687ab0d72 0xebe00880e708e1 0x20a21d9c0b5190d 0x55442543cd9bde))) (q (q (w 0x1d5c320819c87cb 0x256c535419d9096 0x212c66a87af121a 0x2dc40a14467906e) (w 0x5543d641438132 0x131e1f287b68987 0x13261558c8d1211 0x13363d681470f21)) (q (w 0x2caa274c14d0ec5 0x2dfc39944ed8022 0x4403483c50a7b 0x159e0088ad08a83) (w 0x441e2853d14d5 0x14f62658567098e 0x10360a0840d1b99 0x169e0088d671991)))) (q (q (q (w 0x13ec1cc88b30971 0x27443f45c79772 0x32122e8c01119ce 0x25ac59045eb8a1a) (w 0x18de00888848bdb 0x18ee18a83170965 0x34c42ab870308dd 0x253c462836103ce)) (q (w 0x1ae232dc01113b6 0x5843ab465f87ce 0x2f1a0b3c1670eea 0x2c345688d1712ea) (w 0x15c437146678022 0x130c41b45719a52 0x13ec1cc8dfa8cdf 0x23142f646739772))) (q (q (w 0x169a2f6c67d0cfe 0x15c42f9469d81ce 0x12f44ba89410b6e 0x16345868741075a) (w 0x1eec00887b70f62 0x9143ae45718f5e 0x14b427687b68da7 0x272c5c546df8916)) (q (w 0x122c34e86de8df3 0x308c19c8bca8dbf 0x1c0e39d80688e03 0x1c26008848b0dbe) (w 0x2daa385c0e10b4d 0xf1458e8db30b9a 0x1c043c747158022 0x2c34385868712ea))))) (q (q (q (q (w 0x2054415848b0bea 0x20d4008882d0f86 0x314c2e381628e03 0x299238fc7090e33) (w 0x207c3e58c230672 0x13dc36e472390a2 0x2f2c30583250db6 0x1c8c29a887310e2)) (q (w 0x15dc284848b178a 0x15a42dc85b71772 0x163424585f30be2 0x25d42fa86870a9a) (w 0x444ae8a77161a 0x1c0638f87090e02 0x169c073852d0f75 0x17b2380c48b0e02))) (q (q (w 0x2ac64345ed8022 0xda63e183688e3f 0x1f2c391cd2916d1 0x68c4dc472f9092) (w 0x34a41928d8f0fe6 0x14d44398b690312 0x11bc18583690e5e 0x3a41d98b3f07ce)) (q (w 0x15d42bb85b90a12 0x1e8439140e98022 0x3a43d587af0f52 0x17cc2f88bc501ce) (w 0x26ac2fa86870b4e 0x1d044a08b0d12ea 0x3a6008895d14ee 0x5943dd871f0f01)))) (q (q (q (w 0x4458687bd1402 0x18ec33980e9109e 0x1c242a6848b0e02 0x6542868c7c81d3) (w 0x1a24192802086d3 0x16e45dc8189107a 0xc441e185690aee 0x2f145e585f30be2)) (q (w 0x1d0434389750d52 0x153424585f5161a 0x209c3e28839102e 0x3a438488430022) (w 0x19cc2888c2281d3 0x1b7c5dc86e10b8e 0x1a743d543b381d2 0x1c441a28d3a8d13))) (q (q (w 0x13c40ef82d904e2 0x12f4205855f0ac6 0xd6c1ae8399163a 0x12cc3da87a90f5e) (w 0xf9c20a83af08de 0x2cfc00885cb0916 0x17dc31d852d0d12 0x184c4d58a770dbe)) (q (w 0xecc2fa8b0d12ba 0x44074858d0916 0x29ac32d872886bb 0x3a62fb80e88767) (w 0x15445e783230fc9 0x269c4ed89d3166a 0x15ac1e287290e62 0x23fa25ec36114d6))))))))) (q (q (q (q (q (q (q (q (w 0x256c635465b8596 0x2804315468994d6 0x317c29684c28dbf 0x19cc03487331282) (w 0x209c24580e9106e 0x444c546e186ba 0x130c38f890a8e03 0x18ec370848b0e02)) (q (w 0x209c0748837078a 0x445c640e986ba 0x13a60a384e886bb 0x119a370c4df01d1) (w 0x36c2d344678a7a 0x5a4055853d8272 0x1eac1e686668e13 0x1c7e41a88290e12))) (q (q (w 0x15c62d380e70ae1 0x1eec50081551615 0x1c242b845a7909e 0x19cc25a848b0e3e) (w 0x1b8431d841b08c6 0x130c333457181d2 0x210c41b86230f5a 0x12d424584630ae2)) (q (w 0x1b84074841b0c76 0x367c0b289328ae3 0x199e00888290ee2 0x25d42f98b1d1671) (w 0x212a384c011161a 0x59449f471f8766 0xecc3be83c50476 0x150441b43b38e3e)))) (q (q (q (w 0x5ac0218aa48a83 0x6760ce884b0d12 0x1b5434382b11705 0x12f43be83c509aa) (w 0x179464e8089033a 0x119c2a083b3006a 0x19cc2b8845b0cce 0x3a425a84390916)) (q (w 0x14f20cec0110dc2 0xece0b480ab0916 0x1eac1e68a011615 0x4424588290766) (w 0x106c31184628767 0x135634e87ae88cf 0x37c229ec0110b4d 0x14f426a8a4511a2))) (q (q (w 0x122c1d984670022 0xece20d84630872 0x20dc31184c315a1 0x10e424584630766) (w 0x3a420d863b096a 0xece008819d0dc2 0x199c21c848b0e11 0x10e437083b308b6)) (q (w 0x1592231c48b01d2 0x248c15181df0b3e 0x8143f78d33016a 0x17cc15582b10576) (w 0x1a1c30989751706 0x135c55b86d50d9a 0x20a4415877102ca 0x34ca15dc0110b1a))))) (q (q (q (q (w 0x90c11f83010562 0x17d444289530d0e 0x158c0ef8011161a 0x116c3ba88450b1a) (w 0x135602188f888cf 0xd411d84c91629 0x119c0a0816709aa 0x2c72233c01108b6)) (q (w 0xaec23384390916 0x118c245843908b6 0xe641c6819d0766 0x3a420d86e10966) (w 0xc041558dc8833b 0x5342e885ed0fe6 0x20dc3d7877501ce 0x2b4215dc45b0916))) (q (q (w 0x116c0ce82bb1b32 0x1b8421c848b0766 0x209a074c01101d2 0xd8456c419d878a) (w 0x63c2878a9e8577 0xd7436543b38a1a 0x51c3d7446398be 0x302a233cded0f26)) (q (w 0xf143d544c98116 0x15060af87908a7b 0x262a2b2c23b05fd 0x6c22b8c0110a7a) (w 0x21520d8c4fb0666 0x169e41689cb0cbe 0x29fc2f6c4f10575 0x1ca41f3862393b6)))) (q (q (q (w 0x200c407839b0d72 0x4460c8ab48737 0x1d940ac87828cbf 0x1ae43cd44e989d2) (w 0x26ac23880df0f1e 0x199e00883ad161a 0x137c34ecb170cbd 0x258c27446e1896a)) (q (w 0xe6c25a84e50dc2 0x367a370c48b01d2 0x1852384c0110e76 0x50e0088b0d0286) (w 0x50c06f8b2b0f35 0x50e2458011028a 0xaa421a852718f5 0x11540a18267015a))) (q (q (w 0x199a0a1c4b51582 0x314c0a18b3f07ce 0xe6c3708ac108aa 0x50e24584b501d2) (w 0x440a38b2b0f6d 0x1bcc2d588b88ccf 0xd845868db30d72 0x199c3c7879b0e3f)) (q (w 0x149c19b46678022 0x2b0433381428e47 0x3a4245839b0dc2 0x1d2c5404143896a) (w 0xc7c18d84150842 0x10544ca41438286 0x137c38c8142863f 0x26143b94143896a)))))) (q (q (q (q (q (w 0xe6e0a381590f5a 0x50c333c48b0e05 0x50469e46e18022 0xe6c69e47038022) (w 0xe344cc825d0e06 0x171c18f84b90732 0x50c40287910dc2 0x4425a8c5301d2)) (q (w 0x976008871e8287 0x50e25a85f70285 0x10c20fcc26b03f1 0x10343d3431f87ce) (w 0x212a1cdc80702aa 0x3c44ac440d8d72 0x12c465186f88863 0x1c1c43344b5895e))) (q (q (w 0x1ae441087cd10a6 0x143461183390e12 0x171e00883e70916 0x308a370c48b0e11) (w 0x215237cc4df06a6 0x1b8637086f90d72 0x171e28685c70969 0x29fc1f3848b0dc1)) (q (w 0x30222e3c4af0b8e 0x171c2fc46e181ea 0x12f440345c78286 0x1f7a25ec803101e) (w 0x154c156823f01ca 0x276c18083030256 0x1ca40dc86870c62 0xbcc6cf8ca90e6a)))) (q (q (q (w 0x2f6c21980990dc2 0x20c441584f10436 0x17f2381c0111b02 0x367c177872903be) (w 0x1c0c2cf86e10216 0x36043f783cd0f56 0x12f429684f11062 0x29aa2fec48b0bee)) (q (w 0x1c0e42582bb13de 0xcc2d58dc70bd1 0x18c44ba812f1a9a 0x1edc62f86d50d9a) (w 0x44286846306c2 0xb3c00980d888c7 0x1c0c23181811b32 0x44c179810f1952))) (q (q (w 0x26437085270a42 0x122c5ed8433085e 0x17f429684f10bee 0x122c2fb84bd07fa) (w 0x177413585a48227 0x17dc25e83fd0226 0x177c34641138916 0xff40898cf3035e)) (q (w 0x44e24585f7097a 0x65a231c1ab1aa5 0xc7437082f318e6 0x44c4598c470966) (w 0x17dc074848b097a 0x1c12089c1430b8e 0x1fbc3b881651766 0xd7218ec0111052))))) (q (q (q (q (w 0x357c37e8dcd08b6 0x8ec1e2856b14ea 0x203c403803506c2 0x1b841aec0111006) (w 0x7e225ec48b0bee 0x17dc1ae84bd0216 0xfc44741f98916 0x24243d787750476)) (q (w 0x1dd40a680110fe6 0x44c0fc435d8f5e 0x44e0a180e90b8e 0x7e641d83fd0969) (w 0x7e441b87151085 0x237a0fcc83f0916 0x31cc4ed822f09e2 0x367439482370356))) (q (q (w 0xbc417980690de2 0xf1441f856b0dc2 0x130c218890a896b 0x20dc25a87db1abe) (w 0x20fc2b581f90bee 0x122c0898827100a 0x203a089c14301d2 0x7e624588030d72)) (q (w 0x22cc53f83e70dc2 0x3a40a1811309fa 0x1f345b48866896b 0xce40dc85f30be2) (w 0x308c0cb89750d72 0x169c58687091ac6 0xf9c24582f105e6 0x4427e88b314fe)))) (q (q (q (w 0x29fc1f381f9096a 0x3a408984fd1166 0x199a0fcc5f90286 0x7e60fc84b58022) (w 0x200c407848b04b9 0x7e62fb81f8897b 0x130e370810f12c5 0x10e412e8b1d1095)) (q (w 0xf941e2871a84bb 0xf9c20683ad0d72 0x18ec261825d167e 0x3a425e81f90e12) (w 0x44e24581430226 0x12d20fcc48b09d9 0x377440341138226 0x20243e0870684bb))) (q (q (w 0xce400888131002 0x202c0a1848b1846 0x976074825d01d2 0xeb620a841b167d) (w 0x2eea1f2c0f11775 0x7d40a186e10216 0xe344cc410b8226 0x42c12e440d8732)) (q (w 0xecc0d8852e8217 0xfc4ee41b189f6 0xece41a87bb19c2 0x33c40a88c0d0eb5) (w 0x2c6c2788d090f6a 0x44c0a18d7906ea 0x1056008895d14ee 0x1fb43df87f51795))))))) (q (q (q (q (q (q (w 0x328c258848b082a 0x25d401a8c230672 0x6c4458867d161a 0x440a181130216) (w 0x2cbc4b080350766 0x44089810b0362 0x50c65184e50a5a 0x50c25881130bd6)) (q (w 0xda46518b168217 0x9740a1810b04ce 0x6c62fb810b8bf2 0x22c4365839b18bd) (w 0x3a42458803100e 0x3a600881b10286 0x4ec09f810f1111 0x8ec11240f181e2))) (q (q (w 0xf940ef80f10066 0x442fa8971006a 0x43e01f898c81e3 0x4ee0b282b11285) (w 0x36642b8810f18bd 0xc74078835d0476 0x122c0b1843908b6 0x158c00881df006a)) (q (w 0x42c0a180e9081a 0xeb4259838d0732 0x6c431d81130ce6 0x17942ee8cea81d3) (w 0x42c07480f1962e 0x42e0088b3c81d3 0x1de2087c15f0f35 0x56c3a44113926a)))) (q (q (q (w 0x362441441438f06 0x213c0aa87ba82c7 0x1fcc0aa87a48363 0xc76008873684bb) (w 0xd7609c8ddf027d 0x18ba0a1c15d0285 0x271415482ab049a 0x44095415d835e)) (q (w 0x4be008812e8257 0x135a1b4c01109b5 0x44096439b8022 0xece0088472825b) (w 0x11ba1f2c01108e1 0x4426c440d8022 0x11be0088474882b 0xe9a238c011121d))) (q (q (w 0x441d443a78022 0xe9600883a48753 0x24c21d5c0110755 0x4445744738022) (w 0x12ce00884b688eb 0x2b8a25ac011159d 0x4459b44b78022 0x130e00888b0897b)) (q (w 0x1caa26bc0111199 0x442fa44d98022 0x1396008895c89b7 0x1d022b8c0111619) (w 0x4459745a78022 0x8600880208b8f 0xb7a2f2c0111741 0x4430a42df8022))))) (q (q (q (q (w 0x17d60088b4e8bd7 0xd22fec0110d45 0x4445f40358022 0x18be0088a228c2b) (w 0xbe231dc01116d5 0x443f142f98022 0x19ce00886ce8ccf 0x2c4a351c0111649)) (q (w 0x4466346cf8022 0x19c600886708de3 0x2b7a381c0111991 0x4468a47078022) (w 0x1c56008871c8e13 0x2c8238cc0111a79 0x4426e471d8022 0x194e008865289bb))) (q (q (w 0x187a38fc0111435 0x446b8461f8022 0x1cbe0088b428e57 0x35e2398c0111ad1) (w 0x446bd47358022 0x1cee0088da88e6f 0x186a25fc011097d 0x44587461b8022)) (q (w 0x1d060088b7c8e7f 0x30123d1c011160d 0x4445647bd8022 0x1f660088d588f97) (w 0x10420a9c01102a5 0x1afc2d340118022 0x1f6e11880348823 0xd23eec0330072)))) (q (q (q (w 0xdc09747e18466 0x1f961b686388fc7 0xea23f4cb0917bd 0x91423946b38d66) (w 0x110c3494473806e 0xc8c1d4443d887a 0x21b609980348887 0x21c667283010556)) (q (w 0x273212dc25b1689 0xe242c448738166 0xf2c36586fd082a 0x221601f83a890ff) (w 0x105a02bc3d300ad 0x17a4151843304fe 0x105e510854884ff 0xda22a4c0dd0259))) (q (q (w 0xf14444c6290d96 0xfec574488d8fb2 0x2c0118608911f 0x1f640968227044a) (w 0x2e01f86291142 0x150a44ac9a90829 0x25c46b548978386 0xab417f489b8d0e)) (q (w 0x7840f286070312 0x89c112819b033e 0x3420cdc68712e2 0x27d43ce419f80be) (w 0x5040aa87b902be 0x5943dc877f0156 0x21d406c41e182aa 0x34443a806e83cb)))))) (q (q (q (q (q (w 0x22b608a806e914b 0x342457c63109b5 0x1ca45e5435586aa 0x22c626d84c30d0e) (w 0x122c3e7882310ae 0x56c3ce8c230672 0x21a40f0884d10b2 0x784426875f0bee)) (q (w 0x89c69b87fc9167 0x1a1c4b8819b05fe 0x1f9c408823b09b6 0x2bbc07d807f0066) (w 0x215c051813d0272 0x50445987cf1046 0xce445888689167 0x51c3ce8c230bee))) (q (q (w 0x215c42c88b30f72 0x78442687cf1046 0x25d42b848b38916 0x22fe22a84ee9173) (w 0x78442688b30282 0x4e4039819e9183 0x3420cfc0a3027a 0xa042e248cd80f2)) (q (w 0x1e404080d3084a 0x25446680610242 0x171403e8424919b 0x18406c80d10502) (w 0x233404a811b0232 0x67c3dc81470f3a 0x50446084e718ba 0x213442c88b30bee)))) (q (q (q (w 0x324037419f83c2 0x130c69545c58232 0x5444ac87b890b3 0x67c3af815b0f3a) (w 0x230634384da9167 0x1ee43ce80ef1165 0x67c3af815102b6 0x8ec26a8034833f)) (q (w 0x17dc43482bf10b2 0x1ee40b0875f0282 0x21340cf877f029a 0x7d40e4419f83c2) (w 0x135636284a283c3 0xf141b489a90751 0xd441a58ac29167 0x2336248840c86a3))) (q (q (w 0x2346132807905dd 0x2faa46fc9f30771 0x12fa485c10100fa 0x12fe1e384151352) (w 0xdd235dc6bb08dd 0x18c4096490d871a 0x1dc219490f8d56 0x249e06d897a923b)) (q (w 0x2412487c90f074d 0x2ef235dc0e70d76 0x255416e49298986 0x157c1c58b269263) (w 0x24d638784e49267 0x174249ec48b0829 0x914181494b829a 0x25564e985c6929b))))) (q (q (q (q (w 0x171c49489d30ba5 0x1c2e24b870a8ba7 0x355238ec4970e39 0x9dc2b8495b83e2) (w 0x257658c84da84ef 0x171a4b3c3730911 0x12c46ba496b953a 0x262e248839a92df)) (q (w 0x4624c6c87d0255 0x1bdc2e349958116 0x26a62b584d8934b 0x2b124d8c1b5045d) (w 0x1540e283470812 0x12cc1ed8589082a 0x18641e9887f00ae 0x228437e86551282))) (q (q (w 0xcc202ac23d044e 0x239c1da83b706da 0x7161e9841480af 0x36c211ec3c506d1) (w 0x1aa42d34331848a 0xf6e1b0896a868f 0x65a30cc4910e01 0x11ba32ac2f305e2)) (q (w 0x22e42f9487f86c2 0x1c0f18a0292d7 0x17ac09682dd003e 0x15c44a985a70c22) (w 0xf0c1df86929367 0x26de03d8c1c877f 0x18da4ddc49d0e01 0x16b436749cb82b6)))) (q (q (q (w 0x27360a383008d9f 0x2b1a4c6c98d0601 0x1a340d7807d09fa 0x51c31b468d83ea) (w 0x279e1978c2293b7 0xe3400a803100cd 0x155e4d2855693d7 0x12e24f6c2b31025)) (q (w 0x13bc4f3838d1236 0x11c1db854508aa 0x27ac54b49e787ba 0xdb423084ef0952) (w 0x11c12389e707ba 0x133418049e78a8a 0x13bc1c68bdc93d7 0x3641098cee93df))) (q (q (w 0x314c00a808b00ce 0x13bc4f383b113de 0x278a109c3dd08aa 0x3640688cef014a) (w 0x108c04584b881b3 0x84c1db805d01b2 0x115427785f7071a 0x10ba109c9e707ba)) (q (w 0xbc00a80670762 0x13bc2548477152e 0xf74109836d08c2 0x364038891c805f) (w 0x17445f85f709be 0xbc4f383dd076a 0x19e0a3879e805f 0xb7a06cca170601)))))))) (q (q (q (q (q (q (q (w 0x25a4180421384aa 0xc3c2a8882085bf 0x103c2dd44238616 0x130c394896b0bde) (w 0x12e63078b4888ef 0x353a2ddc12905b5 0x16ec2f584bd1a26 0x16ee26d86130292)) (q (w 0x3392221c4430869 0x5d463344b98972 0x312427f8c3e8c1f 0x7840fa8249008e) (w 0x25a607a8116923b 0xeaa4f3c1410279 0x8ec3f049ef807e 0x314427249f3846e))) (q (q (w 0x11ce0a8847293eb 0x1eba4fec3c50e29 0x280e6cc8775029a 0x1eaa4e1c9c31091) (w 0x29d2504c7b7179e 0x316c2c34a0f8476 0xc61c88030942f 0x20fa1c8c38b0c7d)) (q (w 0x15bc3ef463f8cea 0x19d663787ae8adf 0x18b63ec862d13dd 0x19023eccdfd108d) (w 0x19d43804641917a 0x286e0fa8560917b 0xea2510c8af1209 0x27e40cb4a238792)))) (q (q (q (w 0x2a2c01a4a258396 0x17aa519ca0f14ea 0x1612524c4751a46 0x4f2526c33b067e) (w 0x24e6024893900f2 0xe2e1dc838b076d 0x353253ec0db0231 0x19c21d7c3af0b22)) (q (w 0x22722c8c5eb15d6 0x2894154489d866a 0x82c13381b719d6 0x33cc0408bd9155e) (w 0x2a2e46785c69503 0x14d448c84f113e9 0x2a02547c82f106a 0x6644168a8f0bbe))) (q (q (w 0x33cc27d86fa951f 0xa74133897315e6 0x1bec47584369523 0x268237dc26712e6) (w 0x1bec0f98bd10432 0x2a3c5488283032e 0x1bee416829d0396 0x2bc4748e070f55)) (q (w 0x1a3401a823b0c9e 0xa8c0cc88d103be 0x193e55682670df6 0x82c5128ca9130d) (w 0xa040e58267155e 0x26b429383788d1b 0x32a42ce8a5711a6 0x1a3408081cb0506))))) (q (q (q (q (w 0x177c3ea831b0552 0x99c151850d1502 0x12c1ee8ab086f3 0x1e0a025c973135a) (w 0x18a409687ad0e3a 0x1bee180867d0cfe 0x1bec0a0835509dd 0x1f5420e83790066)) (q (w 0x40407d80730bf2 0x1a3433d82f301b6 0x32a42ef82d30556 0x72c2868a810506) (w 0xd5613382a90546 0x17e43ea831b0095 0x234c29388df0bbe 0x260447d8bd10202))) (q (q (w 0x1674654835517b2 0x72c2868a810506 0x246413382a90546 0x193c05982670546) (w 0xaa43468bd88097 0x3282141c2670546 0x13f21aacc5d07ba 0xde65e983f91b42)) (q (w 0x13122cec3bb0751 0xb1456544c58896 0x193e0778dce8bbf 0xba33dc17912dd) (w 0x5044b1402f82f6 0xeb618b83ac82f7 0x42324c1830c91 0x172c6ee401182be)))) (q (q (q (w 0x1bee15987a48d1b 0x1ee2468c2371a3d 0x255c3c548d38de2 0x1194245849d090a) (w 0x21344e189f491d7 0xf9c1f248fb9092 0x1b7e36f890687cb 0x13a2483c57d164d)) (q (w 0x1fc248cc1410236 0x46a4abc773013a 0xafc4094217842e 0x754624496f8eda) (w 0x24fc3d641d5986a 0x209c0738802930f 0x39c43f49ad8f56 0xff413585a890ff))) (q (q (w 0x212c59c83da93eb 0x174a540c8371052 0x1bec3dd4a8f848a 0x27b64f687ea9523) (w 0x2a4e3da8cb30f75 0xc022e4c41d0b91 0x2a6e4218a998566 0x261c54ec2450e91)) (q (w 0x2226444812c930f 0x1322550c0a71bc5 0x22f43d74aa5913e 0x2aa61228636954f) (w 0x13e2555cced0f5d 0x29c0424aad8066 0x2ac62488826955f 0x2ad62728a770a3d)))))) (q (q (q (q (q (w 0x2436277890d0abd 0x35f43c9815b0ead 0x2b1601983aa956f 0xe6c1b483c119fd) (w 0x2b2e0ff8648958f 0x2b3e16d82d90046 0x2b463b282bf0f75 0xaac15188ff016a)) (q (w 0x245605a891495af 0x28fa101c3410405 0x33a56fc2470492 0x1ec03a82e114c2) (w 0x2b8e0098aa085c3 0x119c57182cf0bf1 0x72c0f2811a95c7 0x1ecc11980f50116))) (q (q (w 0x19456f801300da 0x19656f80130316 0x22c33d84610991 0x62c3d982fb01ea) (w 0x337c62b406d8026 0xf6c2b887ad0de6 0x316c02381df0f56 0x32d403288c90f6e)) (q (w 0x1960a08ae300da 0x1d4367848b1231 0x3d437082eb0f72 0x17dc62d84e90f76) (w 0x307430684e480db 0x1e9407a81990562 0x86c47e8993045e 0x316c2a941e585aa)))) (q (q (q (w 0xbbc0ef89f51382 0xbcc5b787b701ea 0x6ac3da85710de6 0xa4c12682f11afe) (w 0x1e9415884e5128e 0x2b7c0f281990352 0x18363b28d7f05e2 0x26a411f8add0aa5)) (q (w 0x1eec15f82ff18b6 0x1edc0dc85150bee 0x15c4379822f03be 0x1a3a0dcc4c30cfa) (w 0x327c223843f0712 0x270425a8be90aa6 0x1edc3d887a90f72 0x77c3b282bf13ea))) (q (q (w 0x6e43da84fd1306 0x1eac2b886f312ea 0x18341178233008e 0xbc46bf8adf03ca) (w 0x280c26584e902b2 0x280c03681b98eca 0x1b407a8c2c80db 0x352a036c4e90372)) (q (w 0xa6c14e81af1482 0x1c7446941b993c6 0x36c08087ad092e 0x251c149824d1a96) (w 0x1e94548857109ca 0x11c0cc81b913a2 0x17dc6ab822f0f76 0x119c51f81ef0f06))))) (q (q (q (q (w 0x16943dc41b980da 0x125c35c86f107ce 0xa6e3788cac83cb 0x12141bb83df117d) (w 0x4045f5829b0916 0x1eec3db81e50f5a 0x234a14dc7ab0bee 0x1eb404084970b4a)) (q (w 0x1eec14d8c1d0202 0xc4035429b8bee 0xf742a28047053b 0x64413e82870536) (w 0x1b423387830372 0x355c14e41918282 0x6e61ee8545008e 0xc6018802d06ed))) (q (q (w 0x541bd8a9718a9 0xa6e65a87b300de 0xc414d83df06ed 0xd52018ccb50372) (w 0xf7c3d983e1152e 0xa6e24b84ec8373 0x315c65a87ad0f6e 0x119c3c181910062)) (q (w 0x192018c14100da 0x22fa032c06d031a 0x6e445c85f30916 0x1edc62d829b0f5a) (w 0x165c2fb8a068323 0x9843dc85710e1a 0x324c17484f1049a 0xb5410d819111fa)))) (q (q (q (w 0x21620c8cadf048e 0x8a42fb8d391522 0x79465d41b9846e 0xbbc3db85f70f76) (w 0x1ecc01787ab0372 0xbe56f828704fa 0x30743788a5f0f71 0x6e424b8cba8373)) (q (w 0xbc60e85f70f76 0x2b7c0c8827d050e 0x1b43c184670062 0x340a017c0650282) (w 0x28f401780651afe 0xc601780651afe 0x16a2032c08b12d1 0x9a41fe889d09fa))) (q (q (w 0x64654e863680db 0x308c01a80470286 0xb2c29241b98f66 0x7e466541e5815a) (w 0x17dc37887ba8453 0x8a4130c7b90916 0x6840dc83b68453 0x1e9436e851b0646)) (q (w 0x1e9c025853509e2 0x1c2c1cf87bb0a5e 0x2a5c3d680e90bee 0x8a43da8c230f06) (w 0x9843d985c7119e 0x6e40fc87b68373 0x15b443341b989c6 0x14e429b87d1104a))))))) (q (q (q (q (w 0x162c2c485070a6a 0x9861b083a68453 0x201406f8cd70f15 0x79c397428796ce) (w 0xa760a8874c8537 0xdde03f80750231 0x1e621c4cd730fe1 0x2a421dbc79f0d46)) (q (w 0x1622292cd45028e 0x69c28c452f8476 0x151653980e8834f 0x15422b6c2bf0ec5) (w 0x146a1bfc37f070a 0x1520ddc1c30376 0x1563c687950f0a 0x23b21c2c2691979))) (q (q (w 0x113c219460d89f6 0xfc4599471d87e2 0x1d8c0af877491a7 0x24660ac879291fb) (w 0x25a640784f31019 0x30c24c1cc4d0ff5 0xd4419049938092 0x9ac60e435195fe)) (q (w 0x8c194868a9383 0xdfc19d83e9193e 0x1ae42798c6b0756 0x1bdc4a2836104c2) (w 0x1a2e2d386bf0b8e 0x28f63388d270e5d 0x2dda14ec29d0f49 0x2eaa2f0c5290bc2)))) (q (q (q (w 0x11ba1fbc3f710f2 0x25542c54a4181ce 0x212c4e18ad894bf 0x2a4e5038a9295bb) (w 0x21844348daf10c9 0x1e040a687ba95bf 0xc0443e888695c7 0x1f403c896690fb)) (q (w 0x1ecc0a3879695d7 0xf841ef8bdc95fb 0x2bf427484670286 0x352c143831c9603) (w 0xf9c24580810106 0x13342198dad058a 0x2bf427780ad152e 0x50427484551602))) (w 0xccc10342c588ce 0x13bc162832f18a6 0x2c04056862708aa 0xb1627484670282))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(2,1805979736741068806),(5,8377647825138995449960361045000223),(8,30226724568579882954801181),(13,247617326743437667335059791901),(16,827043686533867342118183862342),(23,56523739139064225023139870),(24,6899870500373311791134),(26,1425454),(37,133603213631566),(42,3164296074255051769996589505060878),(43,69823878784447326914224270),(50,6936818032816577257612),(51,1116978477548183583),(52,1711496515891724378),(54,133606367944887),(67,8966171583096624423118),(68,12215115830),(71,7859258829188887683222),(77,123615100178952994213257226),(80,1765440742353985542),(84,1013410532143865998),(92,113808983597131),(96,36574027906474746008993826),(101,1360181105307025455),(108,265743167159271450),(116,133605495619790),(118,65889777844154731103076358),(120,16712097975),(130,29319808793396580555415574),(131,2028481146123219314910669719347234),(133,53332488609824),(135,1053928081825996833),(137,1031412286269636632),(142,990895282853224588),(143,1094503917570736158),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(152,96217938993297),(153,127005942538415),(154,12349530278),(157,3579082724899771768857),(161,86871888756769),(162,1116992773749473310),(164,2028404386284037923462673126735878),(169,1585320401054195729),(171,108206535633400155970789474),(174,69822218379288214656778266),(177,1008919576698273825),(179,123155504037921),(189,12550660129),(192,123155906691105),(196,14905419600110310195234),(200,86871082532894),(205,8782530966338483356790589680271374),(206,981897974974726225),(207,16241279009),(210,14462490573459618586630),(211,7261360160768999016160686343028808),(216,1117015863494377505),(217,128657558978714),(219,16376553623),(220,1013431425616298014),(221,1612345298024603689),(222,927841585306673206),(224,62871669612204502599975048),(226,1585320401322639377),(227,73450766964291902237212876),(228,96218677321870),(231,128104850071694),(233,62870562861605474578579596),(234,1040455770481967273),(240,1058448728514699406),(242,9187528014428624052377),(245,10994520702001000833034),(246,10994736874783114616842),(252,1810539),(257,3166841946426044148030950625025317933238427674),(259,126458535723191),(260,1026919682966642856),(262,85771570913305),(263,1058466322915647630),(265,517946396431958042),(266,129207784317098),(267,66497783078335928956305556),(273,166029410254886),(276,7464540823129261119710281981100076),(286,1585320401054588960),(299,163425616602537183590800769030),(300,34458075451054643992690728),(301,12349530293),(302,1008906382692761633),(304,12322906976431257542670),(310,123705796845721),(313,100062068129825),(315,63779392602162),(316,130870500135855105277075476),(319,75264561540096214703726742),(321,1094477526070411414),(323,8043618172539943247899),(333,58827831894042),(334,819742003264143393),(349,1630361895557619791),(352,10551893412126692425745),(354,824245603696648223),(367,20871315488),(368,467997858736663329068067004552),(371,846779546229620893),(379,12685099164),(380,517972787932479526),(387,199018785882154),(393,14499591248083033849922),(398,50583642456090),(399,118757322809415),(405,194621209362531),(406,1468229558448218118),(408,202317320953873),(419,335),(422,133606300934298),(424,8670996655769617293516),(425,15503917257),(426,579424855459301748013618790545),(427,23879015370781403396653070),(430,67706302975003145121497238),(433,1031424380426772503),(435,12765628834200420605963),(436,1585320401054597152),(437,4549806655356813774617112663118893514687528970),(443,990890335050899596),(444,8966171582544116768918),(447,1630361895557537869),(448,1630361895557636173),(450,1094501715326394523),(451,96768768688167),(452,8043618185727237677083),(453,113813212414094),(455,129207784546474),(456,129206643695786),(461,1585320401323098144),(466,1504246261309063238),(467,1504246261309063182),(468,1504246261309030414),(469,1504245711217672206),(470,126458669998286),(471,7708172338655016640902271565455391),(473,1558296054712582170),(475,9150620974243925131292),(479,15052993570294656000066),(486,1008919576832491553),(488,601709891971126391396179230920),(492,1026944424327389391),(493,486447589735653418),(498,1558361475721682970),(501,185823505580115),(502,513466439257718867),(507,1026941125859541149),(518,1558296054712647754),(520,347),(521,1026940026213752974),(522,1585320401323032608),(523,128108541051030),(524,118761350357193),(529,199027308986435),(536,102815008792729),(542,123314123386405014953541657),(545,12323397901226233946126),(546,9150422813660022513722),(555,16711803081),(560,1026944424662892697),(561,1121523314097250473),(563,123155906789409),(567,1558295504352788506),(568,15200662105623265411104),(569,43432789852177),(570,17594266599438),(571,1675405039730786356),(572,534850550051423522049271996560),(573,8633567165039774171176),(579,986403780672307293),(601,1585320401054203921),(602,66528171720760),(603,10551803340134145040406),(604,486442091371946016),(606,30790016974870),(607,29319845682389374684241934),(608,29319845686869884500394006),(609,413),(610,123709622419576),(611,1053965468711075873),(612,972865490979594376),(614,981871590655082529),(617,175925618778137),(618,123313975794438577060413468),(619,66528238829624),(620,950380),(621,432),(622,26391433527334),(624,1035946673833361558),(626,420),(628,86871888822305),(630,876636),(634,194620672491619),(635,194621209395299),(636,10551974489564368805902),(638,15705358563),(639,16242229475),(640,16242262243),(657,75264229494205337832972438),(658,9150404802564007075873),(662,16309223583),(663,202317387923503),(670,927828391167139870),(672,981870487184031777),(673,297137347494716228791800496162),(674,1094496219311980698),(676,10551803340134145040398),(677,136355079848104),(683,58830449360938),(684,14496194583),(690,21475295279),(691,53332488683552),(694,702645112874147868),(695,2211047596191724694479830755115018),(696,416),(700,1058458625931321514),(701,15906717868),(702,15906472108),(712,6789226010294664552474),(713,108203104070562660382826534),(716,8670996659068152176843),(718,1504317179809021966),(723,428),(733,1115127104275570395223909618900013957127421958),(738,36558171682005433899783182154179158156),(739,424),(740,136355885293748),(744,247715573772009497),(745,544984488548368416),(751,12282405017),(752,127008761389254),(754,1012735900393213761054998544407),(757,17594266632214),(758,1630427866859266127),(762,114860719424482289627127837),(765,1751936541212622854),(766,100953275647418391828496463),(767,1769950939722104838),(768,297135835857880420980431011864),(769,1787965338231586822),(770,14315123789751604543522),(771,1823994135250550790),(772,1842008533760032774),(773,15089887040847405711394),(774,133606435250331),(775,65289410557456870878118033),(776,3514655),(777,3547451),(778,53332220182560),(780,53332421509152),(781,66527433523256),(782,2914887322415409610766),(783,3288653839),(784,3318043),(785,1022613434816612712475255332943),(786,3514653),(787,123708346933398),(788,3383583),(790,23879015370789649801011222),(791,3959832618),(792,3547423),(793,14499591230488700059682),(794,114910240571529),(795,393248),(796,127007553347786),(797,7181500496),(798,29058531360),(799,916146359274931756155043266610),(800,123159127916625),(801,175929980854297),(802,3187015),(803,3186987),(804,262473513392659557448776220682),(806,3350827),(807,100615985537169),(808,1414162722278776874),(809,463901001410535438),(810,1026924631440031901),(811,8523422703179470684310),(812,100615985512590),(813,136901480038553),(814,3219787),(815,136351656902688),(816,175925081907217),(817,53199193063013068401164310),(818,109963310661769),(819,63779392733266),(821,3547447),(823,1008926173902356513),(824,3959832602),(825,36574286156395326617550880),(826,1008926173902381086),(828,16309223574),(829,8301958157414907936913),(835,3547457),(836,481935743771074586),(837,19109822912281631034617071769791774734),(838,991329),(839,2028478672963555933725056765018140),(840,14942313105852063088706),(841,15052993570294320398402),(842,27808651491856696322809878),(843,11437499272096421175334),(845,27985346652),(846,1117026312747417632),(847,127558852821199),(849,66528238952536),(851,14496784534),(852,3514703),(854,3187027),(855,15369625702),(856,219909976653907),(857,12323397862743259406350),(860,481935743771099215),(861,27506087995559712257204238),(863,3514715),(865,1044962122311065775),(867,21140242540),(868,175929980878873),(871,66528171884636),(872,136904701657289),(873,128652524994609),(875,126457998663854),(878,1612355193965133894),(879,8965554519018435764238),(880,133603280773277),(881,4206308054953573843016),(882,2941275),(884,1026944424931451097),(885,7600878300365559554063),(886,1040456872140914830),(887,1013406134097330321),(888,8121114716),(889,3416427),(890,14698143777),(891,3481963),(892,1040456873349456029),(893,819742001720664094),(895,1666398390298755122),(896,53332488618016),(897,1094472572160663578),(898,1441182120482701337),(899,66524144861216),(900,7181451306),(901,133596770164765),(902,3416435),(903,3449203),(904,297140974714950986839901093940),(906,7181303856),(908,385056),(909,436899197002973215),(910,133604958216342),(911,53332219985949),(912,63474139989883294159470606),(913,1022430378534166695),(914,59378997002272),(915,977397129965658290),(917,436899196801646618),(918,14497234967),(919,3959767066),(920,409860004838113311),(922,66524144853024),(923,63225878470682),(924,1094500068474699926),(925,66527366414392),(926,208914994782253),(927,53332219789341),(928,522470889263661088),(929,100616455323807),(933,134156727763095),(977,53332220174368),(990,544988887131815968),(997,409860003831472150),(1002,136355885252793),(1004,125909115060257),(1005,96768432914478),(1006,792726998207307791),(1007,247605539200129040543652315146),(1008,96768164479022),(1009,10551893412126692392977),(1010,1040451924406165709),(1012,1121523316110778572),(1068,458800),(1077,133605361385670),(1078,127005942538286),(1079,1504255607157899334),(1080,175937364090912),(1081,14497259703),(1082,125359158403281),(1083,133605159985353),(1084,1026942225773822109),(1085,3383655),(1086,3357573164581626568726),(1087,104576031409769848825667615),(1088,14497235097),(1089,1117019166458323040),(1090,12322785372643577421855),(1091,10551947470165694996502),(1092,29319698112917294823981070),(1093,932357836364963985),(1094,29319698108421941600968726),(1095,127008291545238),(1096,3449209),(1097,544999333566013472),(1098,1508759207657734176),(1099,297137347494716231541116469282),(1100,8264979067335235330075),(1101,130872972157180921396854798),(1102,133606166618295),(1103,125358889861273),(1104,3383599),(1105,1585320401054597151),(1106,37887480728195765903539943364824760456),(1107,8486484160886587252763),(1108,14698143886),(1109,1058469622188753101),(1110,547232368480420023590592848008),(1111,287),(1112,4464562476382815797282),(1113,3579064710502268796942),(1114,1040455772629549230),(1115,29319698112917294823981078),(1116,381),(1117,133605831123122),(1118,67707889390457443955507230),(1119,1013430876397371545),(1120,321),(1121,4464634540025912688710),(1122,3383611),(1123,711647912471961630),(1124,12617998506),(1125,119860794867915),(1126,1558298803491717194),(1127,3481959),(1128,96218407903247),(1129,16309305557),(1130,1058466873409683663),(1131,1035928531287408799),(1132,9150625517433353994438),(1133,133605428519114),(1134,1657381842778980369),(1135,1053962173465280654),(1136,8412692695292820635790),(1137,3023183),(1138,14161477815),(1139,1026937277300465809),(1140,133603012305049),(1141,8080583733670604152890),(1142,16309305499),(1143,1058448728514674830),(1144,11142297321521979711530),(1145,1094477526137757846),(1146,355810211233259542),(1147,175925618925600),(1148,10738720910),(1149,73148646198862627717513254),(1150,1008892088638775320),(1151,101167352135833),(1152,101167352135703),(1153,108205613165563492789141574),(1154,10551947470165694996494),(1155,8670987648019868516524),(1156,1008925625757204537),(1157,1053962723153895575),(1158,4787230566592869173743951543910560),(1159,24181431311140196295327758),(1160,13288824982),(1161,1040455222873432206),(1162,100615447625752),(1163,1396182408629731366),(1164,1008892084880678937),(1165,1745049),(1166,73148683038287243408384145),(1167,208915330334773),(1168,1026942225169916054),(1169,126457931743382),(1170,1121523865061097589),(1171,932341340804661275),(1172,3758489632),(1173,1558298803491651610),(1174,2629947),(1175,252227970566242318),(1176,157783878352922),(1177,8707921672962785812686),(1178,371),(1179,73752592536779443454320793),(1180,113811198836895),(1181,123705729695897),(1182,1585388571379499040),(1183,436899197003104288),(1184,3514721),(1185,3579082724899838877728),(1186,3481935),(1187,3449143),(1188,409871001766641678),(1189,30238650351641),(1190,21475098641),(1191,3383643),(1192,2892123),(1193,3416379),(1194,369),(1195,8043600154838469697559),(1196,87421711761561),(1197,1058442131310518414),(1198,458784),(1199,8043496567099238236206),(1200,3481903),(1201,12550668447),(1202,103915862720668),(1203,1058466323049865370),(1204,8634112156672665083962),(1205,884828),(1206,1035928531555958934),(1207,1116994972370288697),(1208,3547439),(1209,1040432131183337622),(1210,3416445),(1211,1117015865104793657),(1212,614054529363309102598229131288),(1213,932341340804694166),(1214,932341891634380959),(1215,14315123807345938333762),(1216,103366643802285),(1217,8634112154473641828406),(1218,102815075917977),(1219,65892286988696260264067102),(1220,16309330098),(1221,1585320401255989280),(1222,252219173399379990),(1223,23689822240),(1224,14698610838),(1225,8486434619096563007647),(1226,8117288054694580789388),(1227,1094503917571096746),(1228,1062978718233223343),(1229,29319698108436786014584863),(1230,103915862761628),(1231,123705259655192),(1232,1094504467595583658),(1233,216198623187435534),(1234,363),(1235,3383631),(1236,950379),(1237,3416411),(1238,8043708259925788049435),(1239,114363102470286),(1240,8486322025807343861928),(1241,17780452848009533727281872568123121690),(1242,1040432130981970062),(1243,1058448728514576535),(1244,1612355193964904486),(1245,53331682918429),(1246,127558852665510),(1247,8633787858466026315806),(1248,1094503914618085530),(1249,8634112177563386011744),(1250,1040432681274695830),(1251,8670996655768945770638),(1252,8265123215508995563547),(1253,3221463057),(1254,175925618794525),(1255,32039412254177977467748358),(1256,102816686727321),(1257,3481969),(1258,123159933321309),(1259,129206173802669),(1260,15906513068),(1261,3221479453),(1262,166029410222094),(1263,134156727894235),(1264,120410080493651),(1265,136351858475181),(1266,29319698112943136233275424),(1267,87421241901089),(1268,63777848885280),(1269,11806898078764768116792),(1270,1116994974383554617),(1271,12322780866295170981919),(1272,127008761307302),(1273,11141234737),(1274,16309305531),(1275,1612398074918617126),(1276,102816753819802),(1277,1504255607157899278),(1278,58830382293040),(1279,56523849801454888566390798),(1280,15385678985515638415391),(1281,123155906756641),(1282,58829241057297),(1283,1116979576859156510),(1284,111229809408600771780157470),(1285,1117021357562339383),(1286,216198623455870990),(1287,202317320814639),(1288,828762946816860199),(1289,1053944579131490446),(1290,136349642858551),(1291,13577857567431432994846),(1292,9150639005139001606187),(1293,1062978719843836079),(1294,16443449524),(1295,1058470169796755610),(1296,409860003831472142),(1297,1504245710948802574),(1298,8412557572458243481754),(1299,10067058759),(1300,1693419988063158328),(1301,13208332681418425950255),(1302,1040456872946253974),(1303,19949416053143706691256326),(1304,1058466322848465038),(1305,1657418132501651536),(1306,986391134678106271),(1307,27649245216),(1308,1058448728581857422),(1309,120407261962393),(1310,30225580726326076767526938),(1311,810742502202261534),(1312,12765556771658043711519),(1313,13651108582383788974135),(1314,53332421574688),(1315,14698496187),(1316,963141229284199191599240175638),(1317,4243016880121228558358),(1318,202317387866183),(1319,14765744315),(1320,1121529911972405426),(1321,1058472916629209118),(1322,1094503917571063974),(1323,103915594293390),(1324,1094503917638443174),(1325,1414193508872806426),(1326,102816753819818),(1327,6979977264),(1328,101716571013289),(1329,842269349196808334),(1330,32946327961798488759795746),(1331,133605428519099),(1332,14698102877),(1333,25502244956),(1334,1026944423991804054),(1335,118761148981398),(1336,123708951306390),(1337,133605361270938),(1338,202317320814640),(1339,3449191),(1340,1013429223841546390),(1341,127007486197902),(1342,8117288054694178029595),(1343,1117026313418997970),(1344,8634085152673193787434),(1345,936862535503962271),(1346,1008893738108059706),(1347,120410617782426),(1348,1013397337601654926),(1349,359),(1350,125359426838732),(1351,544984488548237329),(1352,1116992773749678110),(1353,113648177664750485791768606),(1354,100616455241817),(1355,1026944424931451080),(1356,175929981067296),(1357,11807033219734508593184),(1358,86871082672158),(1359,8560329705972183711912),(1360,828748653367795848),(1361,136354945843407),(1362,8412634119907006685320),(1363,8265123216607433457694),(1364,262161),(1365,8265069173412978876431),(1366,10552181678238582693913),(1367,945853788618694804),(1368,981897974974750798),(1369,1013397337668722830),(1370,56631426072614),(1371,123155772473377),(1372,3023201),(1373,133605361385622),(1374,102816619479190),(1375,63476206412576951104569487),(1376,123707608785049),(1377,1058466322915647686),(1378,1504280895925338182),(1379,1010265461218782103974638534688),(1380,133056142303399),(1381,262473513392673069347169959946),(1382,9150566928848098377817),(1383,6368939089060275454118814315561000),(1384,1116979579207491614),(1385,127008090243279),(1386,53332421525578),(1387,1116993324847669278),(1388,199018786078794),(1389,62871485144761566481203340),(1390,109416420787301503696896074),(1391,111230326079606212130652208),(1392,134702725243050),(1393,1116979579208007713),(1394,8412665670396320243912),(1395,515043509127709532471063355532),(1396,127007687565462),(1397,129207314800791),(1398,12765628834200219279389),(1399,788217356233130129),(1400,202318260568105),(1401,1099011914909311159),(1402,175929712615456),(1403,12550856870),(1404,1657384043413250121),(1405,134156727762995),(1406,125904685858849),(1407,1058466323519676623),(1408,114909569581089),(1409,1657384043480358991),(1410,12987052816778052313120),(1412,136904500256972),(1419,16309223607),(1420,29058596896),(1423,14497235123),(1425,10671571086),(1427,8707921672962785788108),(1428,145657470096019569166547312004427082432546),(1430,87421510402081),(1432,133603012305055),(1434,12322906976431257542726),(1436,128657893728352),(1437,1013397337668788374),(1439,1035946675645563080),(1442,12349530290),(1443,136905641050262),(1445,102816619421838),(1446,28723388447),(1448,74961665912330613857763511),(1449,1711431086494081075),(1450,100616052662426),(1453,134706416484541),(1454,1094503917571113162),(1456,10738720925),(1462,202317321011280),(1465,57179973746720),(1467,1117019716349272262),(1468,14094090311),(1472,118761349963929),(1473,175928370462745),(1474,13873608934620693921833),(1476,1121530463204868153),(1479,14497136791),(1480,1769670),(1481,1666456668710273139),(1482,74962366992199753001402566),(1483,74962366992199753001500882),(1484,720663361889706126),(1485,1094504467595583690),(1486,1008921775722152029),(1487,118760544854169),(1491,14496743495),(1492,14765744330),(1493,120960977617053),(1494,133605428519069),(1495,133606099501206),(1496,133605428519128),(1498,1117019716348870822),(1499,136355885252797),(1501,133603213525146),(1503,101167351980187),(1504,12349530267),(1505,94909679945352030904270907),(1506,21475827753),(1508,21475295273),(1509,940931148387020655640126701602),(1510,1121523315976560841),(1511,1657383493724545103),(1513,133605831172274),(1514,130306826453197),(1515,6899906538516784529551),(1519,15503917263),(1520,1121523865060548665),(1521,8412701696994047139994),(1523,129207382008015),(1525,1053962723422486682),(1527,1842027226665984034),(1528,34458075464566542386429992),(1529,114363101986891),(1530,133605361270971),(1531,15503843417),(1533,1058460275534569670),(1536,66499000698578620929720463),(1537,15503843483),(1540,133603280773274),(1541,972865490711117960),(1543,123615100291544634567647238),(1544,25503178868),(1545,175929981050912),(1546,986402128183607439),(1547,1711543786435682336),(1548,136351656902713),(1549,1711421190150955037),(1550,1058448728716075162),(1551,1585320401255530513),(1552,122407096840658888262115334),(1553,1026944424931295389),(1554,1058459725644292241),(1555,102816485294234),(1556,819754099772031030),(1558,1058449279075868826),(1560,1035927981598785678),(1561,124807925784691),(1562,1044962122311000233),(1563,12214255646),(1564,1013397337870123150),(1566,119857237205085),(1567,8670987648019868377263),(1571,1121529913046163637),(1572,1040428282691272873),(1575,120410617757847),(1577,121510666248348),(1580,134156727582907),(1581,128653464543262),(1582,1026944424327389329),(1583,1585320401323024416),(1584,1053944579802652841),(1585,1657391190574424112),(1586,1657391190574424111),(1588,481935193277063182),(1589,12765628834750780792858),(1590,126458334396616),(1592,193138595101796550231355113478),(1593,1121523315976298665),(1594,74961924229792541808378024),(1595,614089292400864661346956189867),(1597,9150679559526484951190),(1599,68917073743777711762178193),(1600,1769627),(1601,13208386729564038815782),(1604,481938492617252896),(1605,100616052662429),(1606,101167351988383),(1607,936862535235526801),(1608,8707921672960638042284),(1610,1117025763930816617),(1611,1117021365884239977),(1612,1116991675178483832),(1613,932346290217803935),(1614,1040432681274695839),(1615,13355924648408021327914),(1617,1026944424931434653),(1618,136355684065397),(1619,9150675030637351862389),(1621,1117012564825276509),(1623,1116992770998689846),(1624,8412728727938801459403),(1625,1693419988130259000),(1626,129205234262191),(1627,247613398103517356856889974818),(1628,12282380454),(1631,12550865079),(1632,101167352135835),(1633,120410617364555),(1634,1040432681274720431),(1638,11437499272096421175318),(1639,8375664084311025746090),(1640,1099011915513651410),(1642,8265123242997524987979),(1645,1008905284121591904),(1646,1035926881885814886),(1649,136355885293753),(1650,21475221536),(1652,94911671576630320557309996),(1657,1099011913835569335),(1658,1769651),(1659,14942313113000029519938),(1661,896331460222980056011221336171),(1662,297140974715023048830978760738),(1663,15052993577442286829634),(1664,129207784276011),(1666,1117019716348993711),(1667,14021182887209833275440),(1669,788217906391629969),(1670,1914089222441812010),(1671,30830265051111517839245318),(1672,299614436314715732124461498402),(1673,117570471193471488694116358),(1675,6510018591),(1676,13208337187768711716937),(1677,932356185285451857),(1680,117570471175457090184601610),(1682,108211921663782136115421222),(1686,549957784193497929607120731413282958934050),(1687,1067482319471222954),(1689,6368958896100904042723409526079528),(1690,777516413888008653463013933100),(1695,133605831172279),(1696,101167352111273),(1697,1089956879851757596),(1698,1116992773615460380),(1699,1117012562409168989),(1700,6973711533059362496566),(1701,842272098311438490),(1704,1825612478804273427332050008104975),(1707,842269349196734606),(1709,824254950418817166),(1710,1116992772810154000),(1712,981863890114289680),(1714,100617260572729),(1718,101167351930931),(1722,66498483964537087903039633),(1723,2434178864865653283477311055216692),(1728,128656685768782),(1729,1117005969499996217),(1730,9150404814659709632569),(1731,65289853400915678606860424),(1733,203417369329699),(1734,1053962166686457949),(1737,65288783422209257534333078),(1738,113648177682804466787369016),(1740,86871619936289),(1741,9150512885652569923662),(1743,1711496515086417998),(1744,1040456322586566806),(1745,1414162721943052317),(1747,127008090218646),(1749,8523422702080093708430),(1754,810742502202245148),(1755,702640713217220636),(1757,120408805474463),(1758,12550840477),(1761,940869491805035133013149941794),(1763,68915671633582329186009230),(1764,16308961463),(1765,14698610871),(1768,126456388051118),(1769,102815008759953),(1771,129207784661194),(1772,129207784661199),(1773,116010759012502),(1774,2031713),(1776,103366643867802),(1778,134156727787698),(1779,12550856761),(1780,56825306493165181198278796),(1781,1058448729051619482),(1784,1035914782559707169),(1785,7416487435122425118868),(1786,120410617757789),(1787,856725236946700783730016108570),(1788,100615985512481),(1791,1094500068474937498),(1792,1013397337870090382),(1796,1013429227063132302),(1807,1117027412863557817),(1808,8966144564246968131734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460996 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25aa583c9810069 0x2c2e31b87010b02 0x119a586c5f70f26 0x2e74586814116aa) (w 0x2c365e088e50bee 0x1cdc3ce8a010ae1 0x17dc3c98791050e 0x48c16a8b0d0f12)) (q (w 0x29c22d8aba961f 0x2c343c4894b0ec6 0xd342f4494b961e 0x2a1c25d841b0842) (w 0xffc4a580db0906 0x198a1a6cb0f0bee 0x1814524878f008e 0x1e143ca8a4b055a))) (q (q (w 0x1e243ce82550f1a 0x116c4c843ff961a 0xffc04c809d0ec6 0x8dc5868789069a) (w 0x8ec01a823f0486 0x18dc58782450e8e 0xb7406d8b22869b 0xac4180867d118a)) (q (w 0x77c47c816f0ec6 0xd43a380430462 0x1e2411b823b048a 0x18dc1a68783161a) (w 0x1cc22d80d2869b 0x59447e80a30272 0x1e4c1a6814108ce 0x261447e40738bee)))) (q (q (q (w 0x1c821a6c14102ca 0x8ec1e289ff0106 0xcc02280350f1e 0x5fc058813f06ba) (w 0x1e4c1a680fb12c6 0x37cc332435d8bee 0x33d403b8d4b01aa 0x374c22d84351702)) (q (w 0x1e2c07d835d0146 0x9144c7435d80e6 0x293c61e43ff8e8e 0xffc20a841b8916) (w 0x17dc23387931b6e 0x17dc20d879287ff 0x17dc23387930e02 0x1086039878b06ba))) (q (q (w 0x198e60e89651859 0x298c33184ed0f35 0xd420d83ff008e 0xf143c784670e32) (w 0x1e2c21085f70f26 0xeca1ffc35d00e6 0xed41ad85a70d7e 0xf146db878f008e)) (q (w 0x1c6401a871b0776 0x1e444ea85f70f26 0x119c1ff80db0202 0x1e2c2fb835d0f06) (w 0x8ec3ed407380e6 0x346c3c7435d846e 0x1a144a08c5f082a 0xaac2fb87930602))))) (q (q (q (q (w 0x17dc3c9834d00e6 0x1e242e8876287ff 0x27e416382cd01b6 0x29ac3cd441b80e6) (w 0x19fc4eb89750843 0x1cc15583011302 0x17462fb83ff08ce 0x371c04e803308e9)) (q (w 0xb3c0e587890ec6 0x106c2e88db50592 0x1e5c1ff878308ce 0x1082167c0730bee) (w 0x77c46482fb13ae 0xeec1da8033044a 0x22844ba8941082a 0x1e3c33e867f0d0a))) (q (q (w 0x17dc3c9894311ee 0xd411d80730556 0xd3423343ff859e 0x17dc3c983ff069b) (w 0x6644de879887ff 0x1e3c450822311e2 0x594382813b0cfa 0xb340ef87890ec6)) (q (w 0x8ec1ff8a5d058e 0x17dc3c982cf006a 0xd209dc0730bc6 0x77c0198047044a) (w 0x36dc2c08563076a 0x1e6c2b4878f0776 0x29ac2f98c5f082a 0x1a1445089751282)))) (q (q (q (w 0x1e4c180867d0cfe 0x88e03982ab0bee 0x36c11d8a3d125d 0xcc0218139006a) (w 0xb2c3c488f90146 0x119c0b28ab711fa 0x4ec3c582230282 0x17dc3c9878d0f2a)) (q (w 0x30f209dc0730556 0x122c2fb87931752 0xaac58c413b8276 0x1e4a111c4db00e6) (w 0x24a2112c5f7069a 0x89411142cd8476 0x1144fd878e844b 0x6dc33c42cf8066))) (q (q (w 0xffe155895c869b 0xd4355823b0335 0x23e45778033059e 0x59455b88fd0146) (w 0x1e24111814108ce 0x1e4c3c687850f2a 0x1e2c09d835b0bee 0x23045c1413b844a)) (q (w 0x1e4c09d82cb0ec6 0x1ce03982ab0bee 0x4ee11d85d30c29 0x16ac26b843919e9) (w 0x35141fe85a10b52 0x16a413480730f3e 0x7645da422387fa 0x76c2a541d98a56)))))) (q (q (q (q (q (w 0xa9c6a241db86b2 0x1e3a112c0730556 0x52451742cf808e 0x245c14b8783013e) (w 0x1d1c3c48d450086 0x8fc122835d035e 0x283c38a81990f0e 0x1e7c3c687951466)) (q (w 0x35121acc1df00e6 0x106e155856d11d2 0x32da210c0730f3e 0x186c2db85b90682) (w 0xdfc42c858309b2 0x1e343c2879506b2 0x130c37e80730f3e 0x2b6401384e5128e))) (q (q (w 0x15ac2e386f70aa6 0x130c37e842115e2 0x1e7c2a6856b09fa 0xd0611184f100e6) (w 0x1e1c3a383bf059d 0x161412289f317de 0x1e143ca858718ca 0x1cc3cf85350f1a)) (q (w 0xb3c5e48a64859f 0x32cc205833d0b72 0x1e7c3c687850e76 0x1c5c37e867d00e6) (w 0x146c0cc841b0986 0x14d42728a770dba 0xd043cd84fb0f32 0x88c27880730f3e)))) (q (q (q (w 0x33d41ff8b448447 0xb3c6a2895c859f 0x2f146e142cf80e6 0x1e7c6a1878d0f0a) (w 0xb3a1a0c22300e6 0x35942eb42cf8872 0x94c20480c10f12 0x1bc42f7824d04aa)) (q (w 0x10cc1f38d430dfe 0x10e43c68785014e 0x1c3c26187290e2e 0x1e2c039879f09ca) (w 0xd021acc2230f3a 0x136c33e872904f2 0x350c3ce878b0986 0x111c039879f0446))) (q (q (w 0x15b43b1843f017e 0xb3c039879f06b2 0xb3c0bd84e8817f 0x34c1058a2484f3) (w 0x20403b82ef05d6 0x175c3cc85330a56 0x1e0c1628d451966 0x199c12684f11582)) (q (w 0x29c21983e70dfe 0xb3c0a084390f2e 0x1c3c26187171a86 0x1e7c111879d09ca) (w 0xd0605f827900e6 0x1dc6a589f901a5 0x2346a543598102 0x17ba046c359010a))))) (q (q (q (q (w 0xdfe17f83598afe 0x5041a0898508cd 0x2fe05f8279059e 0x2bc09c814112b9) (w 0x9e6039879f0ada 0x25cc167c73b0f31 0x1e7c2b6827900fe 0x9e605780bf00e6)) (q (w 0x2efc4b982ab059d 0x2fc039879f00fe 0x1e8c3c942cf815e 0x4e43c7814102e2) (w 0x2fc13c82cf12f6 0x1543c94279815e 0x5bc0b881990e8e 0xb342b682b9044a))) (q (q (w 0x4fc09c80330282 0x15605780730f3e 0x1e1c02a82ab177d 0x25c44ee405584f2) (w 0xcc3a1819909b6 0x1541668141027a 0x15605782790f0e 0x1cc0b8c4b50f3d)) (q (w 0x89605f82230f3a 0x1e720cdc19b09b5 0x351405f822302e2 0xeda02ac07300aa) (w 0x351405289c51a86 0x1e7c11282ab0ada 0x5c605f822300e6 0x1e1a112c89b09b5)))) (q (q (q (w 0x35120b8c1710e32 0x5c40398783058a 0x11c489405580aa 0x1e7c02a84b482e3) (w 0x2fc111879d00e6 0x1ce1378d2c80ab 0x26ca05fcd2f0ac1 0x60c14787f50fda)) (q (w 0x19c42f5824104de 0x88e31b895d0e5e 0x3342120c0db1659 0xe2c19042798bba) (w 0xd0622d8b80859f 0x36aa1dbc09d110d 0xb3a205c6af0092 0x1032167c3350d5e))) (q (q (w 0x5b4645441b92a2 0x10fe0b98d0a8843 0x1f32223c8e311b9 0x152e0c18187193e) (w 0x15b642586891051 0x163c23bc71308ed 0x19442a9862f17de 0x184c2e386f70ad6)) (q (w 0x11da2e8c9a909b6 0x49414a447797de 0xab412783010ce2 0x49626d866b0d0e) (w 0xf3c6d180e70945 0x1b14349825514b6 0x136c3098bef08ee 0x128e092896b0706))))))) (q (q (q (q (q (q (w 0x17442c78d770b0d 0x274c32885530c5e 0x136c30985c70dee 0x25ac1c189a9081e) (w 0xd0c594458f8ad6 0x161c15783830b1e 0x171c4e982ff0e2a 0x26a420784db0d0e)) (q (w 0x20d21a1c56b12d6 0x1aa42a783a51546 0x2b6423483ea8a9f 0x14dc431854f0b36) (w 0x216c4128693067e 0x1c342e386f70b4e 0x25ac4d4840f0ae2 0x150a234c6b50ad6))) (q (q (w 0x11a4188838109e6 0x25ac2e386f70b06 0x8fc2b5847717de 0xc4642d82430fa2) (w 0xefc3dd897d1069 0x1404188863b0946 0xd40ef858d04aa 0x8ec2e88bef08ee)) (q (w 0x20943e88343046e 0x25ac4d4840f10b6 0xc4640988670ad6 0x1eec120c0990481) (w 0x49418082950ce2 0x1a1c18882ad049e 0x49640984db0cd6 0x2afa127c0430461)))) (q (q (q (w 0x2bc4ae8ad70106 0x25f4127822f0462 0x28643dd81df046e 0xf1c59d884e8623) (w 0x624303800d0752 0x20943e88c19055a 0x6fc04c87ff10b6 0x1f740cc82930532)) (q (w 0x25f441a80db045e 0x136c33587ff046e 0x93a234c5c7128a 0x18da127c7bb03be) (w 0x93c11b8d0b0282 0x28643dd80db0ec2 0x5840518780849f 0xc42251c637165a))) (q (q (w 0x93c25184691bf2 0x28640f481df0f76 0xb5c06d886703c6 0x344433941e99026) (w 0x2572127c57f0b02 0x1b0c3fe83118566 0x8ec2998c950fce 0x153428087150c76)) (q (w 0xefc419446990d2 0x1d7c26c8cfb0b6e 0x8ec1228bef0fce 0x215c41187cf046e) (w 0x32d226cc3bb0ad6 0x1f9a05fc1f5017e 0x17122a1c19f0e32 0x22541d3454f82ea))))) (q (q (q (q (w 0x1224241835b0916 0x1b2c49e847e8b1f 0x4b4487862906b6 0x28ea2c7c58f01b6) (w 0x67c31b45c582de 0x257431282028ba3 0x12742d3873f1376 0x178e053877e8ba7)) (q (w 0x29aa328c2b112b9 0xad42f146638916 0x1dfa15ac099052e 0xad43fe80a50d92) (w 0x174411b82330332 0x19ac261867d033e 0x1ee215ac54309b6 0xad401984750162))) (q (q (w 0xad64348099033e 0xaac15981330ff9 0x26ea2f1c54312ba 0xacc6994665878a) (w 0x19e612c8ace8ce7 0x186213dc27b12e5 0x9d44ae46ab833e 0x33fc35acbef1352)) (q (w 0x1c0430a86c5868a 0x1bf453a863b1046 0x215c0cf88650986 0x2bd438846c98f9e) (w 0x19f42e883590b9a 0x185420484c30e52 0x67c38088230936 0x7d40808a1e86b3)))) (q (q (q (w 0x33a4099881109fe 0xaac156826f0ffa 0x254c0cf821b12ba 0x2fbc2a1854d0ae2) (w 0x16142c582050b9b 0x33dc67f864b06b2 0x1bf442b88230f9e 0x21040cf87010986)) (q (w 0x21821acc6c90d56 0x8428c883317be 0x1c4636d86a109ee 0x814388864d0b99) (w 0xcf41a285850b16 0x215c3e7849b06b2 0x130c37e84e514ee 0x185421c85c7128a))) (q (q (w 0x1b242a6819f0e02 0xc021acc6ab1082 0x1aae15985cd833e 0xf4c4198c8f0ebd) (w 0x1b261dd8543078a 0x11da388c1af1579 0x17343fe82ad0bc6 0x66428e8861035e)) (q (w 0x1d7c19180470466 0x16042c186c91066 0x174411b83c507a6 0x67c2a188570f9e) (w 0x130c33e84e514ee 0xf545fd435986b2 0x7d4564822e87ab 0x178c43445cd817e)))))) (q (q (q (q (q (w 0xd64426819f0bee 0x178e62486548ba3 0x11a2364c211199d 0xd64426819f0bee) (w 0x130c33e86aa88d3 0xd6442685f710d2 0x1f8c01b86b28d57 0x11a626c84688e27)) (q (w 0xa8c323824d19d2 0x2f1411f82ab0c0a 0x215c3e786370602 0x136c30985430436) (w 0x304c15a85c70dee 0xd6442685f710d2 0x1ff4261867d033e 0x11a456f42b58d56))) (q (q (w 0xad440880bf10ca 0x150c2fb88691826 0x13fc1ac884d033e 0x1bdc26186fd0cfa) (w 0x25720cfc5d10b8e 0x1b2417442b58b9e 0xd660d7822f198a 0x1a8a223c4471445)) (q (w 0x13663c084698b5a 0x171c27888cf0a31 0x14d426c819f14fe 0x18e419184270ef6) (w 0x2a3421c836f17f6 0x114c3c0844b0ef2 0x1b460c44d98ee2 0x114c3c084390e76)))) (q (q (q (w 0x55a2a1c77b0ee2 0x1dc41ec85c7119e 0x114c3c0844b0ef2 0x1746117803482af) (w 0xcec1148237043a 0x15440ef82010332 0x69c2ab851b0dba 0xd6c37e88cf0dee)) (q (w 0x130c2e385b10b5e 0x13cc29a86a302ae 0x1ddc3bd8543033e 0xdf422987810872) (w 0x55e3be8779151a 0x1bdc5bb84f115b1 0xcd43be84530b8e 0xf640ab863906b6))) (q (q (w 0x13643bc87710896 0x112c3bc877107b2 0x1e04234819e82af 0x23cc2148cf2834f) (w 0x93439385a4843b 0x8743b680e705b6 0xaac60c8c8d0eca 0x1a8c39d86130b56)) (q (w 0xf443b984eb09b6 0x1de42288439034e 0x1e043bd8157073e 0x1a4403941a788a6) (w 0x17bc24a85770182 0x1ddc3b787670be2 0x1c3c26187290b5a 0x1ce29f81c309ca))))) (q (q (q (q (w 0x109c2ca84f116ed 0x1cc3b988ab07ce 0x139438b870f0baa 0x67c2d684b50986) (w 0x1de4546837d0872 0x1e040d385150a9a 0x109c5cb40c188a6 0x114c3bc80c1172a)) (q (w 0x3060d3844b08a2 0x2cd20d3c3f91785 0x70e2e38323128a 0x17b210ec3c911b2) (w 0x8762e3821d0dee 0x17841918ac515b5 0x251437b82bb09e2 0x8a601585c706c2))) (q (q (w 0x1ca41f38623033d 0x125c53586b90d9e 0x8743a242bb8ad6 0x114415d87630452) (w 0x1e042258779151a 0x13ac273815708a6 0x26a210ec0c10efa 0x26942a842298b5a)) (q (w 0xfe41ad8a7f09e2 0x1dcc114819f11b6 0x112c26f856b043a 0x3043be84530f02) (w 0x1a4c5f78c62843b 0xf0c37e82750b6e 0x18ec261861b0d46 0x1ddc3b787670ad6)))) (q (q (q (w 0x1de4546837d0872 0x14d406081570efa 0x8743bd84530f02 0x55e1268cc48183) (w 0x1dc210ec3471669 0x14d40198049088e 0x1dec2fb87811696 0xc8c3a282450e22)) (q (w 0x1dac05a84350dde 0x285442c42bb8182 0x1d1412285f70576 0x374215dc0b10dde) (w 0x1dea1e8c04f17be 0x8ec0278bdf0ca6 0xf443b580330ed2 0x2c402980fb027e))) (q (q (w 0x258a029c0c10576 0x14e029874502e6 0x1ddc3b787670335 0x2f7c0b9804e8337) (w 0x1dac21986d70272 0x14c3b680c10336 0x13e10d80330162 0x198433e89a70bf9)) (q (w 0x1dc40b683c90ec6 0x10fc4bd81390e8a 0x2c4060804f006a 0x2c4122813f009f) (w 0x4dc11d804e80a7 0x1d1437781730ed2 0x1a9a027c0b100a6 0x13e02780c10162)))))))) (q (q (q (q (q (q (q (w 0x14e12281510c6d 0x2d12099c2ab0265 0xaac60c8137849a 0x1c6431b895d159e) (w 0x1e045e287771826 0x175c17e858a8337 0xdfc039868e8577 0x100415d85350a7e)) (q (w 0x51c27783bb18ba 0x17bc2ba819b0282 0x1c5c39489530916 0x1bc44e987450cfa) (w 0x171c02984c30ae2 0x17dc3c082290b5a 0x1de43bb876f033e 0x13c3b280c10996))) (q (q (w 0x167c15040738eda 0xc8c28d842f0332 0x13dc3bd86dd0a6a 0x77c36d89a10ac2) (w 0x1ddc3b38d330c16 0x15dc155877d0b1a 0x285415c8d070ad2 0x274c3c082fd1832)) (q (w 0xd320cdc5c7119e 0xa862bf85d70b56 0x13bc1268de518b9 0x247c24585ab159e) (w 0x8ec150896b0bde 0x1cc3bb819b05fe 0x1c5c2b8897512a6 0x136c3438bc50986)))) (q (q (q (w 0x5042fb87810eda 0x1d940a887450ef2 0x19c20cdc04f0182 0x317407383f115f6) (w 0x122c0d384ef0ee6 0x66c4d48a6b0b56 0x1cc2b8895312ea 0x5443a287790282)) (q (w 0x1db402780c10eca 0x17dc06080730d3a 0xd408089c080e7 0x19f45358ce50efa) (w 0x4ac315862912ea 0x2aec254809909d2 0x1cc02787650182 0xf9c58f419b8916))) (q (q (w 0x66c3b9831d0e06 0x267a0cdc48b0182 0x69e0cf848b0de2 0x21dc074419b8336) (w 0x3043bc84a91846 0x2c7c60e890a8543 0xd6c3b8862d006a 0x29cc191832f0132)) (q (w 0x21ac1fc8abb152e 0x1d8c27480df0ee6 0x1cc02787650ef2 0x69c15080c101b6) (w 0xc8c5c8419b8336 0x1dc41aa8773043a 0x66c3bc83dd07be 0x67a0d3c54d0182))))) (q (q (q (q (w 0xd5611482a1962e 0x69c27781410cbe 0x17dc3c080c10336 0x10d458b8ac8834f) (w 0x2fc0fa80b3045e 0x18dc11b823b006a 0x1cc0a0865f07a3 0x69c3be85f70182)) (q (w 0x21cc60c885887b3 0x8bc3918b90888f 0x8ec01a80bf03ea 0x31741f08447046e) (w 0x1df41ec84ef07ba 0x1cc0608779034e 0x161a0d3c5f70336 0x1a0c2f789d3056a))) (q (q (w 0x1df215ac3031172 0x50432f83d106aa 0x1cc0d383bb09de 0x17dc3c080c10336) (w 0x1dac6f389288183 0x5443c082450e0e 0x1cc2fb80c10e8a 0x67a039c04f0eca)) (q (w 0x13441d940c194aa 0x123c4bf419b874a 0xac56d41a7891a 0x23f21aac3d70716) (w 0x5043ba8d9916c2 0xf5e5e9819e87a3 0x1fba1ecca01033d 0x1ca01bc74d006e)))) (q (q (q (w 0x16a40cf4447813a 0x5260a482d888a3 0x2de2234c5a3033d 0x7d443382f90102) (w 0xaac1628928891b 0x8dc3dd8cbf01ea 0x2bdc0cc848d0462 0x3ec1cf804b033e)) (q (w 0x4b2246cc0310c6 0x123461844cb915e 0x169c308812d0066 0x3ec3dd807901b6) (w 0x3ec3dd80670a2a 0x300c431448d81ea 0x4bc3dd448d891a 0x18da268c0330092))) (q (q (w 0x8bc0a884d9846e 0x11c3b080490f76 0x351c2b344df8392 0x227c22a8a87109e) (w 0xb8406a81410872 0x20c42e809d0f02 0x33c3c040d580ea 0x184426881410296)) (q (w 0x1d406a82990cd2 0x2324177824d00f6 0x1d8402487bb14c2 0x12340e68199008e) (w 0x137c0d487ff0392 0x84457489b0819f 0x99403d80831932 0x123446482ef184e)))))) (q (q (q (q (q (w 0x31a442140cf819e 0x33c49140d590ce 0x52e177808300f6 0x32641798cab0be1) (w 0x1a420e6cc2705da 0xeac1d3837d0676 0x67c1ad83750b66 0xb8610c89a113ae)) (q (w 0xeac19d800d0659 0xb8443380d506c2 0xabc30281890c8a 0xa6414981cd04ea) (w 0x130c354866b0e52 0x216c41285a709b6 0x145406788350fa2 0xbbc126884303fa))) (q (q (w 0x1ffc0cc8a630066 0xbb4108822f035e 0x7845318c98839b 0x195a0fec1f5184e) (w 0x32640e6807b0106 0xbbc613814b10ba 0x2cb431b41cd83ea 0x7f4177804d00f6)) (q (w 0x52c6248249046e 0x7360fa80cf039a 0x169c30880670259 0x1eec06d803301ea) (w 0x3520e6c1cd01f6 0x91425141fd8792 0x8be021876101f6 0x9d60e681010365)))) (q (q (q (w 0x73441a803303f9 0x2eec0cf41fd84ea 0x52c2f188c885c3 0x3d42b583db03be) (w 0xdf63dd885d00ce 0x19c12f82f105cd 0x8ac12382491932 0x219a033c22f0f76)) (q (w 0x210c41a822f06fa 0x1d8403381cd04ea 0x2ebc0cf406783fa 0xcb428a868b03fb) (w 0x2643e8885b104a 0x171c4a283ab001a 0x25fa123c83506c2 0x1a641238383092a))) (q (q (w 0x3407285fb0c12 0x18441d5812d0676 0x171c2d38475128a 0x1f4442d882501aa) (w 0x20d4433884306c2 0x734019827500ce 0x3022033c22f0f76 0x23b42d188bb176e)) (q (w 0x5444a640d584d6 0x130c33e80470ec2 0x736033822f0f76 0x91e5488a9d1251) (w 0x19c418e872916a5 0x51c02a42758986 0xcb62fb846685cf 0xae415e8a651a0d))))) (q (q (q (q (w 0x1154233433b85fe 0x2fbc19d437d89d2 0x14fc2c2433b8d26 0x1284277833b0776) (w 0x1bf43948a6b0916 0x130c2db85b90cfa 0x1ec43db8c5b1352 0x2ec21c1c7a10f52)) (q (w 0xaea246c339152e 0x13bc19d83bb0b72 0x2f2c24584a1093e 0x19f437e8729091a) (w 0x50427284c31122 0x14d43d087a90f62 0xdf41c1811f0f6a 0xcb43dd8afd0282))) (q (q (w 0x47e02a846705ce 0xbfc1e1804b0a49 0xd429f823b14be 0x19f4394802f1796) (w 0x125c38584c30f4e 0x1e843dd811f099a 0x15417387b10f52 0x132a017c143065a)) (q (w 0x5343a2411f807e 0x5443b2432d8e92 0xb6a196c32d02c2 0x1b74406433b81ce) (w 0x9541568ace86fb 0x26840cf4383837e 0xfe61fc819e8787 0x67a131c263033d)))) (q (q (q (w 0x17040cf448d8b7e 0x12862d0819e893f 0x67a251c5a5033d 0x9ac0cf44cd89f6) (w 0x13462c6850084d7 0x67a26fc59f033d 0xfd40cf43f187e2 0xff61fe819e87eb)) (q (w 0x67a133c267033d 0x9a40cf44eb8b7a 0x13ee539819e84d3 0x67a27fc58d09fd) (w 0x2e5c0cf450194fe 0x14fe598819e8a4b 0x67a2a1c8bb033d 0x21ac0cf45779736))) (q (q (w 0x167e5fa819e8b17 0x67a2d0cbad033d 0x311c0cf45a396ba 0x16a62c68b5a8b4b) (w 0x67a2d8cc09033d 0x277c0cf45bd98b2 0x17062c68ca48b7f 0x67a2f1c58d194d)) (q (w 0x2aec0cf45ed95e6 0x186e39c819e8bfb 0x67a0dbc1b7033d 0x31ec0cf4623932e) (w 0x194e533819e8c8b 0x67a334ccd1033d 0x37240cf46839a7e 0x1a3e710819e8d17))))))) (q (q (q (q (q (q (w 0x67a348cdff033d 0x3a40cf469991da 0x1a76370819e81d3 0x67a043c087033d) (w 0x71c0cf46ab91b6 0x14b6296819e838f 0x67a13fc58d04fd 0x163448e46c994a2)) (q (w 0x1b8652c819e8daf 0x67a025c04b033d 0x163447d42838506 0xde61bc819e8e07) (w 0x67a385c989033d 0x2ec40cf4711913a 0x15162a2819e8e37 0x67a036c06d033d))) (q (q (w 0x1b7c0cf472393ea 0x1836306819e8dbf 0x67a393c74b033d 0x27040cf434d869a) (w 0x1d2e469819e8e73 0x67a38ec71d033d 0x3c40cf4385870a 0x9e613c819e81e3)) (q (w 0x67a2c6c58d0b99 0xbc0cf40d581aa 0xa9c4728abe805f 0x24a20cfc0af0092) (w 0xaac057813d0282 0x1736057813f177e 0x2a140ef82ab01b1 0x8c40a080db177e)))) (q (q (q (w 0x173411b813d027e 0x91449440d9815e 0xaac3afc7570b9b 0x10c0cf82cb02ce) (w 0x335456e40d981b2 0x1a2624b8688833f 0x10da3b1c3f917d5 0x19f418182370b1a)) (q (w 0x2c44b181410986 0x163607d82ef0106 0xac443383410ef9 0x20c2c6895d0566) (w 0x258c0a080fb05de 0xa1408682fa8683 0x1b4c31b458d810a 0x5041a081f50da7))) (q (q (w 0x2c409f804312c6 0x7bc2c6434181f6 0xb8413585b107fa 0x3ec05889630682) (w 0x43414280968683 0x10cc04280c7083e 0x25e320863a810b 0x16a430a84390bd1)) (q (w 0x19c2fb86411502 0x77c4ae82ab0566 0xfcc04182ef05d6 0x31e2a683fb07fa) (w 0x1952042c08505d5 0x19040bf8615108e 0x43621c814108b6 0x8bc48b82b305bd))))) (q (q (q (q (w 0x66411688c9021a 0x9ac268852b186a 0x10cc53c8085049a 0x5044bd80c71246) (w 0xd042a6804312c6 0x21607d80b1027e 0xc4403385f7012d 0x10c4b1814112f6)) (q (w 0x14cc07d80b1027e 0x222033c341010a 0x19c058813f17ae 0x3f4516406781f6) (w 0x25e0ac8054810b 0x1a9a063c14116c1 0x83402780fb88aa 0x4f402180c7156e))) (q (q (w 0x13e0a080b10272 0x3432086c2550979 0x20c409fc5c709e6 0x14d4641420d905e) (w 0x8be6ed8432845b 0xf42083c3cf020d 0xb7e66d828582ca 0xd0640387a31005)) (q (w 0x107e21c848b0acd 0x1cfc60c84550fe5 0x1ffc3c48439096a 0x10e40af873e8b1b) (w 0x5642c645a98f12 0x1fcc229845500e6 0x1fba2c6c7890b52 0x115460c45a98f46)))) (q (q (q (w 0x1a9e21c85cb096a 0x1a9e35384530ffd 0x10e43ff8c190969 0x1d9611487fa8e7f) (w 0x130c33e85830605 0x16bc08383028b07 0x1ef415c85830baa 0x1ffc3f687bf0fea)) (q (w 0x1fcc26187170cfa 0x55445184390d4e 0x1fcc21c84c30d96 0x30da2c1c7a50d4e) (w 0x361a2d7c789028e 0x2e623b4cc5d09ce 0x1dfe12e80ef0282 0x9723c2caa10b5d))) (q (q (w 0x16bc0a0845516c2 0x20403f84a28f0f 0x7441408c288f23 0x1e7604580d08f2b) (w 0x16bc3c381410146 0x2540888c7e8f73 0x1fdc2d78c0b0223 0x1e1c3dc825d0282)) (q (w 0x12bc03c81188f73 0x972257c5af0282 0x3143dc84af0146 0x1e5403744af8f0a) (w 0x17dc62e8de913c6 0x1fdc051825d00f2 0x12bc06285af0282 0x5043ce87850f72)))))) (q (q (q (q (q (w 0x1fca062c5af0f0e 0x2edc3c8425d84e6 0x160c2a7845d0242 0x308c04484ef0192) (w 0x17402c825d0bee 0x16bc0a087f700be 0xb4202cc0c5002a 0x1e4069405d8502)) (q (w 0x1ae0a0806b09ce 0x1740358063117d 0x17dc02c80130212 0x31400a8c230282) (w 0x31fa02ec7f70b5e 0x5461180950192 0x18423084ee80c7 0x18600a8c230056))) (q (q (w 0x184090805d0231 0x5043fb8c2300c6 0x17606280150b5e 0x17402c877f0b5d) (w 0x164044829c80b3 0x118408880d080b3 0x934251405d8056 0x2240a687a480d7)) (q (w 0xc0202cc0590ed6 0x352461640959832 0x16404a40c583c2 0x42602c895c8193) (w 0x44604480530f49 0x29c069806301ad 0xaac088874d1832 0x17dc3ff8caf1966)))) (q (q (q (w 0x130c38b86a70fee 0x25343a6425d8ff2 0x130c33e825d02f2 0x9c412b425d80b2) (w 0x1b6427a85950b36 0x394006846d1842 0x288c5108261074e 0x1d3401b87e30582)) (q (w 0x1fbc02c87ed0f7e 0x1c3c2d386a90c22 0x95c37f403789ca 0xe9c072800d08da) (w 0x11d4510812d0752 0x1fc402c87ed0f7e 0x1c3c2d386a90c22 0x1cbc3f5426189ca))) (q (q (w 0x15f42b1899903be 0xd6c1b087fb12b6 0x9c45d383a484e3 0x9c601980990252) (w 0x6243fd823f0e29 0x1fac06d8c21018a 0x1f4c13887cb0bd6 0x98401986eb007a)) (q (w 0x1ffc6578b851826 0xeec01b85f707be 0x1643f687bf0fea 0x97428a86a70f4a) (w 0x1bf433e87f10fde 0x169c35484c30e2e 0x1be427740c58112 0x97435387f702f2))))) (q (q (q (q (w 0x1d341e4803684c3 0x31413040378fde 0x2243d287f1006e 0x2a3a01bc25d0a2a) (w 0x1d343ff84b50792 0x5dc0bc85f71832 0x1fbc353805909de 0x1d32062c0370952)) (q (w 0x2243d280590e26 0x98635486110fde 0x98462e83e107ed 0xdc35387f70b4e) (w 0x1a9c5ef80c50776 0x269c389403784ba 0x12a407440c58c52 0x308c19c88b084bb))) (q (q (w 0x5dc1ee84ef0916 0x984029874c84c3 0x1fb43df87f508aa 0x1ffc04487a50fee) (w 0x17dc02c865f0bee 0x9c60ef835c84c3 0x241401986370e5e 0x2243d2805901ce)) (q (w 0x12a42d042738fd6 0x9ce13987f1006e 0x1da40ef805f06b9 0x91411f874d0ce6) (w 0x5dc12e845509de 0xc0c06482ab057a 0x18a44a9867d0602 0x1fdc3fa82730c56)))) (q (q (q (w 0x17dc3ff803700b2 0x2fa02fc7eb04c2 0x6ac4f9425d899a 0x1ffc02c8d49056a) (w 0x1612130c05f0bee 0x16dc2e787ef077e 0x25744d480470d6a 0x15ac34e82610c6e)) (q (w 0x1efc3fa825d0ff6 0x17dc3ff80590fda 0x1bf43fc81110e9a 0x44601b805f0986) (w 0x1f4c130c23b0c79 0x44602c84db0222 0x98626d805904c1 0x352139c0590605))) (q (q (w 0x9cc11b8a3909fa 0x35460e84fc84e7 0xcc096826b01b6 0x19f413087d304e6) (w 0x14542d384c30c22 0x2243d280590222 0x17e01b805f0bee 0x201a06ac1e905b1)) (q (w 0x183a088c78b02be 0x59448c41e988b2 0x5643cb426187a2 0x56c3cf41598ef2) (w 0x1ec30d415b8ec2 0x1fdc139c3d70d32 0x1bac50987d2853b 0x1fbc1bc83570066))))))))) (q (q (q (q (q (q (q (q (w 0x1074190836d06e2 0x17f425183230696 0x1e403f87a5086e 0xd6c06d865301fa) (w 0x1fdc02c86ab0906 0x16ac03542c187f2 0x1643f5874105b6 0x1b5430983f901b6)) (q (w 0x1fdc37487f30736 0xb04245843900b2 0x2c2444f80c880d7 0x1a1c1fc806b150e) (w 0x1ba43f9839b0daa 0x122c21c80590fee 0x227c04a406b8582 0x1b54343838d1612))) (q (q (w 0x1fdc37487f30736 0xb04245843900b2 0x13f2035c06b0b3e 0xa741fc8ad315d6) (w 0x17f204ac06b0bfa 0x42a064c06b00f2 0x1fbc160848b00b2 0x1a6c315410b812a)) (q (w 0x1f4c39c87eb096e 0x1fcc02f87890c5a 0x128c3d285ab0216 0x13ec1ad807b0162) (w 0x122c1fc80590192 0x2642c583230582 0x2543f7806b0bfa 0x1ccc4a08c5e8193)))) (q (q (q (w 0x1fbc24580590be2 0xccc54b87f3012a 0x1ac2c5829d09fa 0x30da085c2c10fee) (w 0x16ac251824d0036 0x1efc3fa87eb0216 0x21e43c483f90fda 0x13f41998a970fe6)) (q (w 0x1fdc035858b053a 0x32448580c90582 0x6e04a806b0bfa 0xdb42c684ad1751) (w 0x25607b848080d7 0x1cfa064c7f71611 0x32606487f7113e 0x1fc4064806b0b51))) (q (q (w 0x1fcc21c8059148a 0x73c0cb406b8d4e 0x1fbc3d187f28193 0xd84421410b80b2) (w 0xa760a08300839f 0x4fa160c35b0749 0xaac646434b8ad6 0x19f431b85650282)) (q (w 0x322a1abc23b0986 0x272c31b87970282 0xd43778759048a 0x21621dfc0b506ae) (w 0x93423443c98556 0x39c289850d0ce2 0xf86114885487a3 0xf4439781df0ac2))))) (q (q (q (q (w 0x1444286880b01ce 0x21741df8a3f1076 0x6540c781930bee 0x144450d8dd087a3) (w 0x1de220ec50d07a2 0x10e422a85db057e 0x13cc36e83231722 0x217429a841d10aa)) (q (w 0x139453b88910bee 0x143428983d10bda 0x6540c7819319ba 0x89c0cc852a87a3) (w 0x1076287850d007e 0x258420e869f1059 0x1b0c01a823b0b8e 0x14341df8a3f07a2))) (q (q (w 0x64c0ca818f0a1e 0x6542fb8d8487a3 0x34a20ec193031e 0x115414e843300ee) (w 0x19ac14b809906c6 0xb4420e84db0d0e 0x63c1e887f70bee 0x17041a6429d832a)) (q (w 0x337439d8cb30872 0x63c28681950a56 0x66428781930a26 0x107442e84e51122) (w 0xa7614e83d10bee 0x1cdc666824112b9 0x19ac14e87b3083a 0x202c1e887f709b6)))) (q (q (q (w 0x8ec0bd87068483 0x1fdc1208067006a 0x1ecc1e885f710ba 0x3bc21f417b853a) (w 0x107442c823b006a 0x90614e87b307a2 0x63c18c845508f1 0x1de40b085cc8633)) (q (w 0x5b412087590632 0x6540c782d1083a 0xa743d983d10bee 0x1a1c20e830082c3) (w 0xb461e8824189b6 0xb440ac84550a59 0xa743d9817b02c2 0x17dc188885c82b3))) (q (q (w 0x5841df87f682c3 0x217453486f082c3 0x143428985bf0bee 0xaac2c8417b82b2) (w 0x5ec4ae80db053b 0x63c4058161147e 0xf820b0c193032a 0x18dc11d80351436)) (q (w 0x5842fb885d0a22 0x14340ac85130b7e 0x49c2ce41618482 0xc8c254829709de) (w 0x14a451f8afd0332 0x1abc027882d0a56 0x5840a0850f10a2 0x107425a84390fee)))))) (q (q (q (q (q (w 0x217428685130b7e 0x64c0c781590bee 0x224420e8cb3032a 0x171c4a284e5128e) (w 0x143428985bf0bc6 0x63c0ac8193032a 0x13ba027c5f710ba 0x14d422a82bb0776)) (q (w 0x2bf40a684a90ef2 0x1b0c66e83bf147e 0x17dc2f1885d009e 0x171c44889d30b7e) (w 0x143c289850d09ca 0x5040c98195031e 0x2162027c15902c2 0x13c01a823b083a))) (q (q (w 0x5646dd8afc824f 0x27420bdc1610282 0x3dc04582170792 0x36ec51f814d0ef2) (w 0xd411d81610282 0x12a40c98195031e 0x13c0ac812702f6 0x49e2df883a809f)) (q (w 0x1e5c3ec895905bd 0x9d40088b0b01b6 0x20743e485030922 0x64c405804f108e) (w 0x1f62008c195031e 0x211c0a081650226 0x29a45854113809e 0x44e02788470226)))) (q (q (q (w 0x1de45c182ab1981 0x19c43fb824d0cb6 0x17e408980db0e6e 0x130c33e804f108e) (w 0x46008883b1016 0x15ac35a8af919fd 0x211c40e87c90a06 0x34043174113809e)) (q (w 0x13b4248812682b3 0x13c42385130a1a 0x9340ac41278022 0x4409388550e16) (w 0x4640581930a1a 0x1f643bc84310f2d 0x13c423816502be 0x1b145e741278022))) (q (q (w 0x140c4fe87a318be 0x13c423881d0f92 0x18da0acc4c30dfa 0x13b426186fd0226) (w 0x49c0ac882d0d5e 0x19c51f8b4d1282 0x211c0c98195031e 0x143450d8855009e)) (q (w 0x1c62008c0110a22 0x460088035024e 0x1052027c455088d 0xeec2c441138836) (w 0x1d5c6b08414824f 0x29d455c8c1e82b3 0x113c470416187a6 0x10620b2c0110856))))) (q (q (q (q (w 0x2edc251417b80fa 0x64e0088320831f 0x24820cac011113d 0x4454642418022) (w 0xaee0088ae484eb 0x65a168c0110a49 0x4458441978022 0xc66008887485bf)) (q (w 0x1bb2190c01110f1 0x4432b434d8022 0xefe008841286c7 0x186a1e4c01118b9) (w 0x445f143d18022 0x104e008868e87c3 0x1a4220dc01114d9 0x44658441d8022))) (q (q (w 0x10c600885988857 0x2a5a0e3c011038d 0x44651445d8022 0x11b60088c2288c3) (w 0x195223cc0111149 0x4410444818022 0x12be00888e68413 0x271a02bc01100ad)) (q (w 0x441fb44e78022 0xd46008835087ef 0x1fa227ac0110df1 0x4404245038022) (w 0x18e0088062810b 0x172030c01100c1 0x44552405d8022 0x9ce00882728a1b)))) (q (q (q (w 0x322287c0110dd1 0xd6c54140118022 0x18dc2078cfc8193 0x103e4d484ed12ba) (w 0x155a288ca9d0605 0xc3c185803503ce 0xc3c52145139002 0xd1c4f74525861a)) (q (w 0xc341858a40868f 0xc2c18483468a53 0xc3c2d68666868f 0xc2c466452b861a) (w 0x9cc40b454f861a 0x90404c84c08ac3 0x11bc49387a88983 0x160e186830b0a52))) (q (q (w 0x163618783091455 0x16462e386f715b1 0x20622cac30f0616 0x14ac41245998bee) (w 0x1dbc50187048a57 0x207c5ef845b08a6 0xd1c53b88150b1a 0x1ea4261867d09ca)) (q (w 0x32c273459d8fae 0x205c40a80ff146a 0x17dc40c854f10de 0x251435f859b049a) (w 0x171c2d3870f12e2 0xc2c18484e509b6 0x14ac2ce830d061e 0x1f5c2ca88210476))))))) (q (q (q (q (q (q (w 0x1b9c34385648197 0xacc18783090dba 0x1dbc0e58d9281ff 0x10e405d86e1153e) (w 0x16ac2eb85d90a66 0xa4c04c824d08d2 0x504266828b052e 0x1dba0e5c9471122)) (q (w 0x93406b82950176 0x10e43348469085a 0x251c2eb85db0b56 0x76c0a084cd1122) (w 0x30437081d90a66 0xbfc34081cb0332 0x207c26682b30476 0x20843eb882501fe))) (q (q (w 0x2ee3eb85cb0e6a 0x15a41e181f3032d 0x169429985470b0e 0x340426e40c1899a) (w 0x1b8454f81990316 0x1bf405d88250182 0x1f5c11d828b0986 0x163205dc821099a)) (q (w 0x2ec060c81f1516 0x2ee3eb85950196 0x32e41282b310b1 0x206406d8ab30ea1) (w 0x21bc23780330072 0x251435f87a90756 0x205c2e385a7068e 0xe6186830b0612)))) (q (q (q (w 0xe413984cd0181 0x2ec28988210fae 0x3fe49a85248073 0xe605d88010072) (w 0x2ec0e5c0ff1001 0xa4e2298bde83b7 0x208406084cd1169 0xe440a851303b6)) (q (w 0xe614587d70176 0x14a205dcaeb0bf9 0x76e40b80c18822 0x1ce205dc8010176) (w 0x2ee01c80bb1902 0x76a14ac4fd0e45 0x13f414a880104e6 0x287205dc0bb03b7))) (q (q (w 0x9ac04084a315c2 0xa5601c81f50e72 0x130c40c86cb02a5 0x3094412875108a6) (w 0xcbc2d581931186 0x1e403f84370946 0x207c01c830f0612 0xff405d81db0872)) (q (w 0x205c57f83fd12ce 0x76c14a88010182 0x2c42c140bb8176 0x22a440b85a70d7e) (w 0x1ea402480671002 0x155a05dc0390176 0x2fc41084230ade 0x14642cd853904a2))))) (q (q (q (q (w 0x171c53b870f0dee 0xc2c18482d509ca 0xc34001881b061e 0x13fc0e580390436) (w 0x2092001c81f0176 0x251436e886f0b32 0xc2427285c714ee 0xc40a830f0616)) (q (w 0x24d42cd4003903e 0x1ea40a783b68177 0x1dbc40b88191002 0x28c421889b70162) (w 0xe453d834d02ca 0xcd45ef85a70c22 0x9d2060c0031806 0x54c40c814f87aa))) (q (q (w 0x12402387a90ea2 0x169c4a080390182 0xc5ef8439066a 0xcc27c87a88183) (w 0xe2c40c876f0816 0x140c229845b089a 0xcd406084d116ee 0xe4001851517be)) (q (w 0x20820a9c5a70c22 0x1bdc187816595b2 0x32a0e5c30b0b8e 0x72c51c82370bee) (w 0x3fc01988191002 0x54c40a83ab10de 0x1aa401c830b0612 0x30e43c640cb8b4e)))) (q (q (q (w 0x11bc3d480db01c2 0x1584186830b0a52 0x200426685a70d7e 0xe400180cb04ba) (w 0xeac43780331032 0xc2c18480c1102a 0x2082001c5a70d52 0xc3c18580030b22)) (q (w 0x1fb405985fc8007 0xe1454340398006 0x1fb41fc803904ea 0xb1430e40398006) (w 0x1ea440a80f7007e 0x1aac06d80fd06da 0xfe413a850f150e 0x372c00187ed0fae))) (q (q (w 0xe600187ed0072 0x1b72060c5f71049 0xc242fb88251516 0xe601c881f061e) (w 0xc3f684cd0d05 0xc10387ec8197 0x32c0b240ff873e 0x1a94379830f01fe)) (q (w 0xc2c01c881910de 0xeec26040cb8612 0x1b2c1cd40ff8916 0x4b415086290872) (w 0x55407f820f0066 0x122c06d80fd0f52 0xc3f688d512ce 0x20541fc80391032)))))) (q (q (q (q (q (w 0x32c40a806d0196 0x44a01cc0030fda 0xa14248830d0616 0x12c2fb8819078a) (w 0x99c01c88170cb6 0x2082036c0030fda 0x1b7456c881f099a 0x11bc35e88cf0dee)) (q (w 0xc24141864501b6 0x99c186830f0616 0x1b441280030fda 0x2572065c039102e) (w 0x1dbc3d482bf029a 0x1fb406580ad016a 0x1b603688250006 0x32e00180f10fd9))) (q (q (w 0x2b422a8da7103d 0x233c40c876f0dba 0x1aec35e8155029a 0xc3c18583090a52) (w 0x205c00187ed061a 0x205403688010072 0x25b207fc0cb104a 0x2d402482690e22)) (q (w 0x1fb401980ff0f52 0x1b7207fc8150006 0x36c40f846f0dca 0xc2405a8659069a) (w 0x1fb4186830f0616 0x205401c88170006 0x44e07f80cb104a 0x1b7440f80b30699)))) (q (q (q (w 0x1ea429486bd119e 0x32c41280ff0226 0x1fb41878309102a 0x200401c88170006) (w 0x77c16e40cb80da 0x1b0430980e7136a 0x1af44a289ef0fae 0x200401c88170a52)) (q (w 0xc2c18480cb00da 0x30207fc0030fda 0x206407f881f0dba 0x1af44a288cf10de) (w 0xc3c18583090a52 0x1b44008039102e 0x1a1c33040c18196 0x1e343a886c1048a))) (q (q (w 0x36c0b6817308de 0xc2c05a8659027a 0x1fb401c8817061a 0x3fe06087a90006) (w 0x26ac23780db0cb1 0x3fc40c886f0d4a 0x1fb4186830b0612 0x32c01c88170006)) (q (w 0x2d52060c0c10f52 0x3843c680db02da 0x14a43d4830d08de 0xcc1d586a51356) (w 0xc2c18480cb0182 0x1b44008039102e 0x2062036c0030fda 0x1a944d5806d0a9e))))) (q (q (q (q (w 0x32c06080330756 0xc2c1848039102e 0x12441fd88168073 0x12fc4f284390866) (w 0x5040b58751078e 0xc2432c81390066 0xc3f680b50616 0x8e4112406d81de)) (q (w 0x1b440a80490fae 0x1d440a086590066 0x2d4077813902d6 0x1b640c80030fda) (w 0xe4186830f0175 0x2ad2060c24d0177 0x1f5a065c30f0612 0x32c40f8973059a))) (q (q (w 0xa8c15482ab0332 0x1e340af80b50182 0x206400187ed00da 0x93453b890280db) (w 0x18da05dc0bb09ca 0x1b440c87a902aa 0x88411987d68183 0x147c0cc80c1046e)) (q (w 0x139423a8a770066 0x1ea40aa830f0612 0x26440f881900da 0xc3c184881f0176) (w 0xd3205dc0030fda 0x21c2060c0990066 0x38626d80cb8d0e 0x1fb403687a902aa)))) (q (q (q (w 0xe05d88190006 0x1b61b882bb0905 0x2ee5ef83190c71 0x18c418288d1025d) (w 0x38245ef40ff8d0e 0x17dc2954113866a 0x2e42001c0030072 0xe62fb84cd16ee)) (q (w 0xe3c0a9c3330325 0x31d20afc039099a 0x15f410a82310316 0xf0c13483750762) (w 0xc5c01c838f0c46 0x17dc266815f0a86 0x17dc1fe82d082bf 0x65c0088c3482cb))) (q (q (w 0x9a41318c7703ee 0x2c9c1d8826b0bee 0x59418b831b0a86 0x57c01c84cd0aee) (w 0x156c18d85a28023 0x460b2815f0022 0xe601d80e50259 0x343a04dc0030135)) (q (w 0x2224006833f004a 0xfc4cd888d1166 0x92a006c003078a 0x24a20afcae70422) (w 0x166a0a8c24502a2 0x120a0b2c519063e 0x6d20b9c3ef075a 0x7020e5c8ef03c2)))))))) (q (q (q (q (q (q (w 0x309c0cb417d82fa 0x7060fa81e114c6 0x23a0edc37309f5 0x24c4095408f87e6) (w 0x1ebc029875683ef 0x89646389868443 0x9d2118c0b3111d 0x8e61fc871b1156)) (q (w 0x672125c3fd0865 0x9462b386150926 0x13341fe874b05a1 0x92c1fe827884cf) (w 0x360c166426784ce 0x146419e85d484f3 0x13f413942838a76 0xa5614e895c850b))) (q (q (w 0xf0401c8d21034d 0x169c30a85670c22 0xcf410e42978006 0xa7600184cf034e) (w 0x2a8a151c4030819 0x34a15dcbdf08b6 0x11540bb84c903ae 0x7cc46441d78116)) (q (w 0x1b5c02641f385e6 0xe4c10741e183c2 0x7f427e835111aa 0x1fc03c83d70bfa) (w 0x534525420f8102 0x1ba162c2b1013a 0x172037c3bb046e 0x2c4133405d80c2)))) (q (q (q (w 0x5ae0b58d0a80c3 0x9a425180f119c5 0xb461fe852d0a7e 0x10ca184cddb0e41) (w 0x387c251430b88aa 0x9a41fe82a10d16 0xc3e27188ac861b 0x75c00b834f0c4d)) (q (w 0xc5e05380178992 0x1218cc0030c05 0xc30340058006 0xc7e00186088637) (w 0x1a4a1a3c00312fd 0xc18943518006 0xdd600185fa8627 0x17921c2c0030bfd))) (q (q (w 0xc532438b8006 0xeb60018c0e871f 0x33da1d8c003145d 0xc67f43b78006) (w 0xdae001836a8783 0x344a1e1c0031a41 0xc6a843d58006 0x102e001843c8807)) (q (w 0x26ca005c0030015 0xc2dd440d8006 0x108e00186008823 0x41a218c00318e1) (w 0xc10141078006 0x10f60018ac68407 0x93a1a1c0030685 0xc12b424f8006))))) (q (q (q (q (w 0x114e00185d284af 0x69a0a4c0030291 0x18a409640038006 0xa1e0918286834f) (w 0x6d2234c0dd0e5d 0x9146ae41b58316 0x1d32249c6370602 0x1d3225fc7fb140a)) (q (w 0x219a260c7f3038a 0x1e0a267c7fb1532 0x120a26ec7af1376 0xdd41a344f987f2) (w 0x1cec51389b889f7 0x154410083b08a27 0x2fc2100c361193e 0x240a28fc1bf03fe))) (q (q (w 0x1496134864509e2 0xb6a294c3750c09 0x17aa011c2d90046 0x1d4a295c671051e) (w 0xd2296c0430092 0x5543d341318262 0x14ee1e2858e8a73 0x6d60fd81b51425)) (q (w 0xbe20fdc4530c6d 0x2c404242f98332 0x114e1a28896810b 0x271228bc5170b2d) (w 0x24b454c427b84f6 0x1894101454394b6 0x159c3808d170c6e 0xf412b4203969a)))) (q (q (q (w 0x184401c84750f96 0xca41d542578b4e 0xdd40014329807a 0xe941d38009067a) (w 0x282001c03908d6 0x221c01e80a1870a 0xd1a1bac039120a 0xe41e182970876)) (q (w 0x259a1c2c5a70c22 0x128a1d2c3fb01ee 0x152131c263091a 0xa621d3c6f1092e) (w 0xedc0c4448d8332 0xe8e1d1846e876f 0x21222a7ca130069 0x14e4403455b9be2))) (q (q (w 0x8d40e882088a73 0xfec04a42338466 0xc8400a850c812b 0x9f410b4561895a) (w 0xfec55785610236 0x119c50181410116 0x3de23380f70302 0xfec27484551101)) (q (w 0x46c2548baa8237 0x3de37a80f707f6 0x89a08dc0db0e6d 0x1aa44b883a900de) (w 0x65c01685a709b6 0x6640d680cd0646 0x1d0c64688d716a2 0x50408d80590bbe)))))) (q (q (q (w 0x2ac57780350222 0x113c22d81630066 0x1145c08459032a 0xb61308ab70102) (w 0x1aa41d58361021d 0x183421b83230b4e 0x1140b1802d03fa 0x9840558ab70066)) (q (w 0x4f407b85410102 0xb613080ab0282 0x212a037c0ab13cd 0x36c0fe860d0536) (w 0x1cdc1ab8058819b 0xb40378045019a 0x2bbc01a811101b6 0x4e413080ab156e))) (q (q (w 0x31c13080ab0282 0x1160a0826c805b 0x1cc0a08b61012d 0x2c04016c02d008a) (w 0xf2448d8072808b 0x1a5a037c7a7029a 0xd411b82fd070e 0xd204bc52f0b12)) (q (w 0xbf411d8697070e 0x158c09240ab846e 0x2ac17f82b30bee 0xb640ef80970ad2) (w 0x19f437e866b0c26 0xeec12a84c309b6 0x37c02d00de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,30512035821975053840924863109280808301809214152731),(2,220454363152390),(5,1022662088029581465168818470943),(6,2129905577471137720512482541568031),(8,1058472921126355058),(11,68010047067424995914465424),(13,120408737988662),(16,827043686533867342118183862342),(17,172627285393419),(22,12483551265),(23,86871888511009),(24,6899870500373311791134),(26,1425454),(27,1013409982253522998),(28,10551947481160811274251),(34,114911448629281),(37,102816619053134),(39,1013429216861216791),(41,253969),(42,1277980),(43,8523382166934332252302),(44,12214255649),(46,68007981018575742337949837),(47,123707273224246),(48,129208119713906),(49,68007981018575742270840969),(50,6936818032816577257612),(51,12550791327),(52,1711496515891724378),(53,119309226369078),(54,71032509456153477933236378),(55,557136191505818343110645047329),(57,15100739608),(66,15503941791),(67,8634067138824910782578),(68,12215115830),(70,534846620821112814623561818262),(71,959364587500806294),(74,120960977551517),(77,15089589791725851959306),(80,1992401495543645290502),(84,1013410532143865998),(92,113808983597131),(93,127008425763018),(95,129207784399023),(96,127007484731407),(98,124829560228981707861385233),(100,936862533691891787),(101,238059771060256),(103,9150517408498885935224),(106,6369290704535133238451407776104475),(108,9187487455640946991200),(112,15503646752),(116,121510666289266),(118,65889777844154731103076358),(120,16711606386),(123,14698364961),(125,123705461252246),(127,130872677081337733121826838),(130,29319808793396580555415574),(131,30226724537062931430776866),(132,12214272054),(133,1008919578443186230),(134,517946396499173398),(137,127008694198414),(141,85219869155383),(142,990895282853224588),(143,355810211233259546),(146,1117021362931564599),(147,202324166148144),(149,1288047087694594070),(150,1288047087694594062),(151,1288047087694561294),(152,87421443252270),(153,127005875363897),(154,12349530278),(155,12349530163),(157,544988886594871328),(159,517973337956999210),(161,86871888756769),(162,1116992773749473310),(164,6368924221388166768519781139169286),(165,74961887160650264221007992),(167,1058469622054510790),(168,3758350353),(169,127007821758663),(171,1040432681274695731),(172,106393737249296278226206736),(173,1116978479159509025),(174,69822218379288214656778266),(175,4219236430703426800712575876210828),(176,3948040130968699535377),(178,7505377983706775189520537713655858),(179,123155504037921),(181,788217356501598353),(184,1040455222873677969),(185,1035948325114331290),(189,118761148981399),(190,4543774795935363567277036937527432),(192,123155906691105),(196,14905419600110310195234),(199,9150539939142346096754),(200,86871082532894),(201,14228750536),(202,14564294809),(203,12081004712),(205,7018540696129529389610611375349786),(206,981897974974726225),(207,7342811701981790002521733363228768),(210,14462490573459618586630),(211,1860004240370647054),(216,1117015863494377505),(217,128657558978714),(218,70730646787499311108546702),(219,16375799922),(220,1013431425616298014),(221,1612345298024603689),(222,927841585306673206),(224,1058448728514576526),(225,896275155826376783),(226,1585320401322639377),(227,8523382169133691535474),(228,96218677321870),(229,8671005645374336917646),(230,1116995523670302840),(231,9150566911256583331915),(233,62870562861605474578579596),(234,1040455770481967273),(235,1013402835428253846),(236,1117019716349010086),(237,1058466322848104562),(240,581897712522198554209873543283),(242,9187528014428624052377),(244,7416298266895443984529),(245,10994520702001000833034),(246,10994736874783114616842),(249,129205167038621),(251,2176904969476343283734),(252,1810539),(253,3689785682599610654746),(254,126457662849138),(256,7342497225312352008643822783381510),(257,247617327702555759281466220570),(259,126458535723191),(260,98967926169768),(262,70730646877534465519370282),(263,1035948321221492850),(265,517946396431958042),(266,129207784317098),(267,66497783078335928956305556),(270,481935193277063238),(272,123155906691168),(273,55010072661427373574668305),(274,8043492064049836064798),(276,8121114731),(278,13208413755560050876454),(279,118759538081942),(280,127008291545271),(281,833264898855452814),(284,1058469622255935602),(286,1585320401054588960),(288,121510129442966),(291,9150404802563201564702),(293,14496743538),(295,2454458797077773816584460008964128),(296,8043708210992822616093),(299,1845894884780926354546068421861398),(300,34458075451054643992690728),(301,12349530293),(302,1058472918575865970),(305,136903292002418),(307,129208119640178),(308,12282388594),(309,12550824050),(312,9529860139),(313,15168397426),(314,15101272268),(315,63779392602162),(316,9150512902143968927776),(317,1040432131384664214),(319,75264192533139554221342835),(321,113652235457531251960594505),(322,128658297282674),(323,981886983817388059),(329,136904701649103),(330,824191169549557786),(331,16617317566374689056132723329823137815),(333,58827831894042),(334,960673812940915499691307376719),(336,14497013874),(337,12765561280206480253002),(346,66527701631008),(349,127008761307289),(352,1504313881341321286),(354,517946396431867929),(358,3758481440),(359,8523350638987691802726),(360,12282224754),(367,16711885004),(368,102815746965618),(371,10469253151),(379,12685099164),(380,752164366870962246),(387,199018785882154),(388,453136230334423302986317168654),(389,123709152239766),(390,136354542837874),(391,557139817803616813334603636872),(392,8120623136),(393,1769969634775760968),(395,8302007698660277821584),(396,218255339896838),(397,222653386407942),(398,50583642456090),(399,224852409663494),(400,121510733349021),(404,12322888955435275247623),(405,194621209362531),(406,86871620321313),(408,202317320953873),(413,1414180314733232159),(416,8265069188805604884512),(417,297137951883780514666198204450),(419,1747451636638908488),(421,63229100089386),(422,127007485771918),(424,1837523629186318408),(425,15503917257),(426,62569475050789542951002254),(428,69823841746828046554751146),(430,11409670193),(433,1040451924539949206),(435,12765628834200420605963),(436,1585320401054597152),(437,555396320233986056471815510634630555992074),(442,5800994475609989576861643159363608),(443,990890335050899596),(444,8634062612682207576178),(446,108207347195519275251580986),(447,1711543788046721080),(448,1630361895557636173),(449,6368961373795883984928796530057262),(450,1349331213576606419231832020547063060069867543),(452,8043618185727237677083),(453,123624987840968476691021847),(455,4021768550023289962530),(456,129206643695786),(461,1585320401323098144),(465,104575441073425443669098511),(466,129207314800797),(467,85770028081243),(470,15089702383366206349318),(471,7708172338655016640902271565455391),(472,2140029502325308604422),(473,1558296054712582170),(475,247617327739620395210714185762),(479,119311173279886),(480,1837523630058872904),(481,14351814606019314769930),(484,123709286916241),(486,1008919576832491553),(488,120406859235442),(490,14351832620417824284678),(491,124259512238194),(492,15385098021163707621407),(493,486447589735653418),(496,986399382491603098),(498,1558361475721682970),(501,185823505580115),(502,513466439257718867),(504,14295916658),(506,120410819158130),(507,120410819068061),(508,14698569842),(510,1728626),(511,1515552),(513,222853085496281290389990891535),(517,15052993577442018426905),(518,2170465433432160292279460772962330),(519,4427732046878395875360),(520,136122750940485778154724214206602305159174),(521,1013424829016227954),(522,1585320401323032608),(523,128108541051030),(524,118761350357193),(525,123708951330966),(526,120408805425266),(527,121510598287392),(528,123707340349597),(529,36271464338120168576712728),(533,1013430327245922507),(536,23575750736071234615853062),(542,123323420558933362301591584),(543,1013406134097363089),(545,12323397901226233946126),(546,9150422813660022513722),(547,1013393482733314071),(552,124258908258418),(553,297137347494792792734781767714),(555,16711803081),(558,123709890977992),(560,123709890961565),(561,1121523314097250473),(563,123155906789409),(564,32438411845661),(566,123709890822301),(567,1558295504352788506),(568,15200662105623265411104),(569,43432789852177),(570,17594266599438),(571,36271980932531419846418466),(572,4482848325663525781442146834940040),(573,8633567165039774171176),(576,103916399558813),(579,986403780672307293),(582,1396207697397170198),(585,1441288232415395872),(591,134704470073458),(592,134155586912370),(593,134154512908402),(599,116562259992721),(601,1585320401054203921),(602,66528171720760),(603,10551803340134145040406),(604,486442091371946016),(606,30790016974870),(607,8633895960798457937952),(608,106393737087166692446355488),(609,413),(610,123709622419576),(611,1053965468711075873),(612,972865490979594376),(613,17594266632206),(614,129208120270962),(615,11807033228536776048672),(616,15705333875),(617,175925618778137),(618,123313975794438577060413468),(619,66528238829624),(620,1450016),(621,432),(622,8264852999530279600158),(623,124808731189362),(624,1035946673833361558),(626,420),(627,1058466322848104590),(628,86871888822305),(629,136905641074802),(630,876636),(634,127008694313117),(635,194621209395299),(636,120960977158258),(637,30226244885683268952866822),(638,15705358563),(639,15436898419),(640,1117016966630621298),(641,136904701501644),(646,918822295451148424),(647,123709890978009),(648,1441238751841091614),(649,13208544363247510683686),(651,111829918476949987696984103),(655,34458075464566542386470955),(657,75264229494205337832972438),(658,108208011264811073905942598),(660,30225064149929771279663110),(661,2176972536115204710426),(662,788217355561451536),(668,1008908581716049953),(669,66196436693304502038814734),(670,927828391167139870),(671,101167351980146),(673,4464630012234143367194),(674,995408780903792754),(676,10551803340134145040398),(677,1630431714076123171),(679,1053944578527313966),(683,58830449360938),(684,14496194583),(685,1035951070201561121),(690,21475295279),(694,70730425516595134570651674),(696,416),(700,1058458625931321514),(701,15906717868),(702,15906472108),(709,120411020378226),(713,108203104070562660382826534),(723,428),(728,103366643630194),(734,134153036587122),(738,120407194804369),(739,424),(740,136355885293748),(744,96768433111086),(751,12282405017),(752,127008761389254),(757,17594266632214),(762,114860719424482289627127837),(766,120411019985010),(770,14315123789751604543522),(773,15089887040847405711394),(774,129208119681138),(775,65289410557456870878118033),(776,3514655),(777,3547451),(778,53332220182560),(780,53332421509152),(783,3288653839),(784,3318043),(788,3383583),(791,3959832618),(792,3547423),(793,14499591230488700059682),(794,114910240571529),(795,393248),(797,7181500496),(799,916146359274931756155043266610),(800,123159127916625),(801,175929980854297),(803,3186987),(804,262473513392659557448776220682),(806,3350827),(807,100615985537169),(808,3691249689),(812,100615985512590),(814,3219787),(815,136351656902688),(817,25503178859),(818,53331615809565),(819,63779392733266),(821,3547447),(823,1008926173902356513),(824,3959832602),(826,1008926173902381086),(828,427413596501821668989769849068161033666600),(829,8301958157414907936913),(833,124259512279154),(835,3547457),(836,481935193209544730),(837,12349530226),(838,991329),(842,27808651491856696322809878),(843,11437499272096421175334),(844,15167873138),(846,103366643654770),(849,66528238952536),(852,3514703),(853,120960977551474),(854,3187027),(856,219909976653907),(857,12323397862743259406350),(858,15089918592433411866656),(860,481935743771099215),(863,3514715),(865,1044962122311065775),(867,21140242540),(868,1121511768352768114),(871,66528171884636),(872,136904701657289),(873,128652524994592),(878,1612355193965133894),(879,4206294548001371447310),(881,4206308054953573843016),(887,1013406134097330321),(888,8121114716),(889,3416427),(891,3481963),(893,819742001720664094),(895,1666398390298755122),(896,53332488618016),(897,70730646958599258543751206),(899,66524144861216),(900,7181451306),(902,3416435),(903,3449203),(904,127007486042226),(905,827030392408090240864179445777),(908,385056),(909,120960977666162),(910,117108257243250),(911,53332219985949),(913,15168135282),(914,59378997002272),(915,134154512687218),(917,436899196801646618),(918,14497234967),(919,3959767066),(920,409860004838113311),(922,66524144853024),(923,63225878470682),(924,1058448728514576498),(926,208914994782253),(928,522470889263661088),(943,1008885487811100704),(945,1053962723153625202),(946,1053942376483938358),(968,16375832690),(977,53332220174368),(990,544988887131815968),(997,409860003831472150),(1002,136355885252793),(1005,96768432914478),(1007,247605539200129040543652315146),(1008,96768164479022),(1010,1040451924406165709),(1068,458800),(1078,127005942538286),(1080,175937364090912),(1081,14497259703),(1085,3383655),(1086,3357573164581626568726),(1087,104576031409769848825667615),(1088,14497235097),(1089,1117019166458323040),(1090,12322785372643577421855),(1091,10551947470165694996502),(1093,932357836364963985),(1097,544999333566013472),(1100,8264979067335235330075),(1101,130872972157180921396854798),(1105,1585320401054597151),(1107,8486484160886587252763),(1111,287),(1113,3579064710502268796942),(1115,29319698112917294823981078),(1118,67707889390457443955507230),(1122,3383611),(1125,119860794867915),(1127,3481959),(1130,1058466873409683663),(1135,1053962173465280654),(1138,14161477815),(1141,8080583733670604152890),(1143,1058448728514674830),(1146,355810211233259542),(1151,101167352135833),(1152,101167352135703),(1154,10551947470165694996494),(1155,8670987648019868516524),(1156,1008925625757204537),(1158,4787230566592869173743951543910560),(1160,13288824982),(1162,100615447625752),(1165,1745049),(1169,126457931743382),(1170,1121523865061097589),(1172,3758489632),(1173,1558298803491651610),(1177,8707921672962785812686),(1179,73752592536779443454320793),(1180,113811198836895),(1181,123705729695897),(1183,436899197003104288),(1184,3514721),(1186,3481935),(1188,409871001766641678),(1191,3383643),(1193,3416379),(1194,369),(1195,8043600154838469697559),(1197,1058442131310518414),(1198,458784),(1199,8043496567099238236206),(1201,12550668447),(1204,8634112156672665083962),(1205,884828),(1207,1116994972370288697),(1209,1040432131183337622),(1210,3416445),(1211,1117015865104793657),(1212,614054529363309102598229131288),(1213,932341340804694166),(1214,932341891634380959),(1217,8634112154473641828406),(1221,1585320401255989280),(1222,252219173399379990),(1224,14698610838),(1225,8486434619096563007647),(1226,8117288054694580789388),(1230,103915862761628),(1233,216198623187435534),(1235,3383631),(1236,950379),(1238,8043708259925788049435),(1239,114363102470286),(1242,1040432130981970062),(1244,1612355193964904486),(1245,53331682918429),(1246,127558852665510),(1247,8633787858466026315806),(1249,8634112177563386011744),(1250,1040432681274695830),(1252,8265123215508995563547),(1254,175925618794525),(1255,32039412254177977467748358),(1257,3481969),(1258,123159933321309),(1260,15906513068),(1261,3221479453),(1264,120410080493651),(1268,63777848885280),(1269,11806898078764768116792),(1270,1116994974383554617),(1272,127008761307302),(1273,11141234737),(1275,1612398074918617126),(1277,1504255607157899278),(1278,58830382293040),(1281,123155906756641),(1283,1116979576859156510),(1284,111229809408600771780157470),(1285,1117021357562339383),(1286,216198623455870990),(1288,828762946816860199),(1290,136349642858551),(1291,13577857567431432994846),(1296,409860003831472142),(1300,1693419988063158328),(1307,27649245216),(1309,120407261962393),(1314,53332421574688),(1315,14698496187),(1318,202317387866183),(1319,14765744315),(1321,1058472916629209118),(1323,103915594293390),(1325,1414193508872806426),(1329,842269349196808334),(1333,25502244956),(1335,118761148981398),(1336,123708951306390),(1339,3449191),(1342,8117288054694178029595),(1344,8634085152673193787434),(1347,120410617782426),(1348,1013397337601654926),(1352,1116992773749678110),(1353,113648177664750485791768606),(1354,100616455241817),(1356,175929981067296),(1357,11807033219734508593184),(1358,86871082672158),(1360,828748653367795848),(1361,136354945843407),(1363,8265123216607433457694),(1364,262161),(1365,8265069173412978876431),(1366,10552181678238582693913),(1368,981897974974750798),(1371,123155772473377),(1377,1058466322915647686),(1381,262473513392673069347169959946),(1382,9150566928848098377817),(1383,6368939089060275454118814315561000),(1384,1116979579207491614),(1386,53332421525578),(1387,1116993324847669278),(1388,199018786078794),(1389,62871485144761566481203340),(1390,109416420787301503696896074),(1393,1116979579208007713),(1396,127007687565462),(1398,12765628834200219279389),(1404,1657384043413250121),(1409,1657384043480358991),(1410,12987052816778052313120),(1411,103366643785774),(1413,6510313504),(1436,128657893728352),(1439,1035946675645563080),(1443,136905641050262),(1462,202317321011280),(1465,57179973746720),(1476,1121530463204868153),(1479,14497136791),(1480,1769670),(1481,1666456668710273139),(1487,118760544854169),(1492,14765744330),(1499,136355885252797),(1503,101167351980187),(1510,1121523315976560841),(1511,1657383493724545103),(1514,130306826453197),(1519,15503917263),(1520,1121523865060548665),(1523,129207382008015),(1525,1053962723422486682),(1527,1842027226665984034),(1529,114363101986891),(1531,15503843417),(1536,66499000698578620929720463),(1537,15503843483),(1544,25503178868),(1545,175929981050912),(1546,986402128183607439),(1547,1711543786435682336),(1548,136351656902713),(1549,1711421190150955037),(1550,1058448728716075162),(1551,1585320401255530513),(1554,1058459725644292241),(1555,102816485294234),(1558,1058449279075868826),(1560,1035927981598785678),(1561,124807925784691),(1563,12214255646),(1567,8670987648019868377263),(1572,1040428282691272873),(1575,120410617757847),(1577,121510666248348),(1581,128653464543262),(1583,1585320401323024416),(1584,1053944579802652841),(1585,1657391190574424112),(1586,1657391190574424111),(1589,12765628834750780792858),(1590,126458334396616),(1593,1121523315976298665),(1601,13208386729564038815782),(1604,481938492617252896),(1608,8707921672960638042284),(1611,1117021365884239977),(1613,932346290217803935),(1614,1040432681274695839),(1628,12282380454),(1633,120410617364555),(1638,11437499272096421175318),(1658,1769651),(1661,896331460222980056011221336171),(1666,1117019716348993711),(1669,788217906391629969),(1675,6510018591),(1676,13208337187768711716937),(1682,108211921663782136115421222),(1690,777516413888008653463013933100),(1696,101167352111273),(1698,1116992773615460380),(1701,842272098311438490),(1707,842269349196734606),(1709,824254950418817166),(1718,101167351930931),(1722,66498483964537087903039633),(1728,128656685768782),(1729,1117005969499996217),(1733,203417369329699),(1734,1053962166686457949),(1738,113648177682804466787369016),(1741,9150512885652569923662),(1743,1711496515086417998),(1744,1040456322586566806),(1745,1414162721943052317),(1758,12550840477),(1765,14698610871),(1771,129207784661194),(1772,129207784661199),(1773,116010759012502),(1774,2031713),(1776,103366643867802),(1781,1058448729051619482),(1786,120410617757789),(1787,856725236946700783730016108570),(1792,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460996 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c1e4827510e5 0x1e424f8216812f 0x10cc03d84a30122 0x3a41e4827507e2) (w 0x1141ef80f70282 0x25c0378058808b 0x11607b88cb008a 0x29c26481d70c69)) (q (w 0xcb40a184550282 0x116016804500df 0x2461c983971329 0x50404888730325) (w 0xd240408a0308ce 0x25e213802d008a 0x3dc33783bb0439 0xb40228323079a))) (q (q (w 0x149c1bb82a88157 0xe5405584c71266 0x10cc1208195072e 0x280c0a080ad012e) (w 0xb402280f708ce 0x24204bc349066e 0x36c04840ab8102 0xf8c1c881df0426)) (q (w 0x14e40a08933099a 0xc8c02c821d098e 0xcdc33783cd0776 0x11450184670692) (w 0xf8a048c0f7005a 0xd2404b8091072a 0x2ac21b4091808a 0x280c0ca84670282)))) (q (q (q (w 0x1145018091014e 0x29c21a4097805a 0x1145018091012e 0x246c5014045805a) (w 0x1140168181095e 0xf74016806e8123 0x29c2022c091008a 0x13bc236806f82f6)) (q (w 0x6040a184550123 0xb9a04bc141065a 0x13bc03781b908da 0x2ae01680450282) (w 0x31e15588ff12ed 0xd74066c0470069 0x77c06388590aca 0x19f4338872f049a))) (q (q (w 0x25c0aa80e70986 0x43e6ee87ae818f 0x19bc29c8045018e 0x2ae01680ab01ee) (w 0xaac0d086970495 0x22c27080d300b2 0x31e01a8141014e 0x2ae05584550bf1)) (q (w 0x57c0c6818b05e9 0xac1aa811d008e 0x242088c3150962 0x280c274811104ea) (w 0xb40a080970156 0xafc25a4091808a 0x13bc0fc8d94812f 0x1c5c04b84390186))))) (q (q (q (q (w 0x2ae0a085ad0986 0x13bc22583fd0a01 0x3dc27e80ab01d2 0x280c0a0804500e6) (w 0x2ae0168ae30122 0x7f408e8bb7036d 0x13bc22582750056 0x11404880f701d2)) (q (w 0x280c19684e90282 0x15a436740c3805a 0x10e4277890d0916 0x2ac06184ff012e) (w 0x504501807315c6 0x244022802d01ee 0x2e441a7850c812f 0x13bc636831518a6))) (q (q (w 0x11407b814108aa 0x2462fc80970122 0x35d204bc60b06a1 0x246c21981930102) (w 0x31a055c0a70116 0xe3444584db0cd6 0x183c0c983370156 0x29c045891b086a)) (q (w 0x60429c855b08b6 0x2442fb8a0308ce 0x131a048c02d0282 0x65c10586b90ac6) (w 0xf9c04081170502 0x132421980d30026 0x19bc04580a70282 0x30e01683cd01ee)))) (q (q (q (w 0x30c22d86f10361 0xe641c680bb01d2 0x3dc23681930056 0x122c048891b005a) (w 0x154420283ec8187 0x1afc37983b308de 0xe742b485a70ae2 0x1834263837b06c2)) (q (w 0xf3433780db0a2a 0x25cc02881d2818f 0x50410c873700b2 0x1afc0cd8aaa81d3) (w 0x5362d389490d52 0xd44b9873700b1 0x3a41ce835b029a 0x10dc1e68323018e))) (q (q (w 0x1fc60185390cde 0x48422a80db0102 0x30c01580ab0232 0x3dc0a081e90326) (w 0x246c0538045005a 0x5a02cc08b0122 0x50402c818108aa 0x6e200bc0a7005a)) (q (w 0xd4c02a84ef028e 0x50400b846708aa 0x5e0488045005a 0xd4c27a82e70371) (w 0x114016814109de 0x79413f40598122 0x15ea03fc0ad0596 0x441bd839d0432)))))) (q (q (q (q (q (w 0x44408e82bf096a 0x2b8c21c84610056 0x1cc2fb805904ea 0x5c50184e9065a) (w 0x3dc01680450122 0xbc408b40178282 0xbcc032402d8126 0x280c00b81410052)) (q (w 0x11e2014c18108ce 0x65c0098aa103a2 0x29c045802d0232 0x280c00b814101ea) (w 0xb6014818108ce 0x64c0cb825f011d 0x29c045860f0026 0xac0ca850d01ea))) (q (q (w 0x119c0c08029005a 0x4e00b81411406 0x344046801508d9 0x204041807709de) (w 0x29c48d84330792 0x4c22a80170282 0x5418b8142802b 0x56009814108aa)) (q (w 0x13bc014c48b0de1 0x10cc1fe83f30792 0xc3c1158050805b 0x454037834f15b6) (w 0x10bc17784ef08da 0x33d4175802d00fa 0x17dc571801701ea 0x13a419680130282)))) (q (q (q (w 0xdfc2eb4045802a 0x25d433e871700a3 0x10942d585710986 0x306402284e30792) (w 0xb403880b300fa 0xcb40a085f715c6 0x135a016c013002a 0x128c2d68439057e)) (q (w 0x1d46de85c900ee 0x3d401682750cf6 0x17dc5718073002e 0x54196801309d2) (w 0x4e0a0801712c6 0x5621a83bf086d 0x5e2f585590639 0x123c00183850bd5))) (q (q (w 0x110438086110d52 0x20c43d183c50b4e 0xb600988530f9a 0xd2022c03d0759) (w 0x298c01a405983de 0x1be231803480cb 0xd203ac1c10069 0x1ab41a3407784ba)) (q (w 0x23e44c8836811b 0x2463dd8a910f79 0x1d52049c7a3105d 0xc02061c7ad00a6) (w 0x130c33e86370706 0x1c64063c57112a6 0x3a611989c481a3 0x137207bc6751615))))) (q (q (q (q (w 0x103c3fd41118a7a 0xd208ac7f50f7e 0x9ec074411782ba 0xe841d940e9835e) (w 0x264133411d8e02 0x26401980e88243 0x169c30885eb025a 0x10e4056822e8287)) (q (w 0xa5c1e1829c829b 0xe442d87ff10ce 0x4720aac5a70c22 0x169c308812d0922) (w 0x57e21c8712823b 0x184401c87f509f5 0x296c3ff41638b4e 0x62e3fa8aca82f7))) (q (q (w 0x1ac20c6c09902b9 0x31ac2028005800a 0xaac0ab419b90fe 0x18ac4a9887d0676) (w 0x55e073818d110e 0x28820c6c0c1110d 0x1fba060c7cb0182 0x366a0d0c8351532)) (q (w 0x55c01a414d829a 0x63448241ad8e62 0x39c0bd86770c22 0xd4001814282f7) (w 0x4ec38086110d52 0x201c1e287a30b4e 0x20243e088031026 0x47c01a418d900a)))) (q (q (q (w 0x6de07381570363 0xc220dcc0b301d1 0x6bc0dc80330166 0x6c607381b1078a) (w 0x20d40a681330f79 0x1c6401a4133835e 0x4ce0d88133029b 0x6c608f81430069)) (q (w 0x4ce07381331052 0xd405681af1529 0xf143d1813b159a 0x4cc4138843106e) (w 0xf1430c4133831a 0x636401813b900e 0x1ffa0dcc3c30c09 0x2aa0e0c0e70e6e))) (q (q (w 0x472055c17506a6 0x47607385a70d7e 0x47441a85430fdd 0x476099818d01ce) (w 0x4743f98543109d 0x476099818d01ce 0x27ac3aa848b0155 0x9143808439159a)) (q (w 0xf143d182b30d0e 0x20dc3f884db0e0e 0x4cc08e88271086 0x13c468240ab8246) (w 0x23d412b80350b2e 0x2e4c4b9411d8516 0x26438c80351a0a 0x1c342d68c13023a))))))) (q (q (q (q (q (q (w 0x204c26d85710d0e 0x4760d687c11006 0xe9a099c9ed12b9 0x39c0e08737006e) (w 0x2ae055811d0266 0x1a1c0708a990fe1 0x2ae055884309b6 0x47612283d308e1)) (q (w 0x201a0bacbf70f79 0x63640989ed0f7a 0x2ac5ef84390182 0x2fdc0c641c181c2) (w 0x74e0358bde83a3 0x20dc3f882b302e9 0x38405581c11086 0x5ee0bd881282eb))) (q (q (w 0x53e5ef8335029d 0xd40a881710e9d 0x1fac4f687350383 0x2ac070817502f6) (w 0x2884019811282f7 0x44e0ba80ab02f6 0xd40a881710ea9 0x210c3f882b30e6a)) (q (w 0x2ac07081750226 0x3a401a40ab8026 0x20d40db881281d3 0x18c435480028227) (w 0x136c2d387a30e02 0x1f0440383c50362 0x5320b8c1b71012 0x48c0b889ad0286)))) (q (q (q (w 0x1e8c21c82a08287 0x50e0a18837104e 0x5563e8812102a9 0xf9c0b1887f0059) (w 0x2c1413384330a96 0x317c21c840902aa 0xf407387a30e56 0x1b2c3e580991442)) (q (w 0xb62d386bf0986 0x1bcc016897712b9 0x2ac0a1813b0ae2 0x20c41b38430805b) (w 0x1c09086e30d7e 0x1f2c39585a702a2 0x200c3e1882b1442 0x360c3de84410876))) (q (q (w 0x26b441a882904f2 0x2ac0a18123005a 0x210c18887f0805b 0x2ac0a1802d0277) (w 0x137c18582d2805b 0x9ec4b981d918c2 0x18da0a1c1af138a 0x304c19586db17de)) (q (w 0x2024407836115b2 0x14540d8854b01ce 0x54600884db0d0e 0x1bcc0a881ad1005) (w 0x2ac01685710226 0x4405981428227 0xfc0f38a0c8287 0x20fc0a180350476))))) (q (q (q (q (w 0x440898827100a 0x1faa089c0ab005a 0x66c26741439532 0x4cc0738a21007a) (w 0x18c434380390a96 0x1bcc2d386bf09b6 0x44c09d41518ae2 0x5540a881a082ab)) (q (w 0x4408984db0d0e 0x1c42008c0ab005a 0x742016c0110156 0x1fac4f687350382) (w 0x2ae01680111026 0x4ec05580c10021 0x1052008c013005a 0x10f2016c3bd0936))) (q (q (w 0xb415b860b0816 0x192a060c9790157 0x57a089c1ed0636 0x169c30a86310d52) (w 0xf8209dc3c709b6 0x3443ff406d80da 0x341401a415190b6 0xec01e841082ab)) (q (w 0x18dc23a823f0486 0x99c03d83d682bf 0x2ec5d44163899a 0xdc42628dca8177) (w 0x5d66e5801082e3 0xd433e803f034d 0x36c214815d10e2 0x5d4287848508fe)))) (q (q (q (w 0x17e441a881302e2 0x36c0d841718022 0xa64018029090a 0x1cc04c82bf1319) (w 0x1545cf843501ba 0x1174254850f0666 0x5c40148ba90022 0x372a014c0110bf2)) (q (w 0x17e4014837104ea 0xaac49440298022 0x5d60a8881282e3 0x15220bdc0290265) (w 0xae430886490076 0x169c397823f0486 0x47c3fa86370212 0x66e02a80dd0a86))) (q (q (w 0x26422384551321 0x66c01b82b3021a 0xde00885f90a9a 0x20ac3f78279018d) (w 0xa40ba817b006e 0x58c00840298a9a 0x4c2fc814f0052 0xde2168dda8053)) (q (w 0x43628385091605 0x27320b1c2310021 0x130c33e80dd0a56 0x5ee04f812e82eb) (w 0x11623a80450bd5 0xa42688d050299 0x129c28781c6829b 0x1f54152419b894a)))))) (q (q (q (q (q (w 0x2cc134879106f2 0xa40cd808709f2 0x4c008814d0bf2 0x21e099801182c6) (w 0x1fd43df826f0819 0x6fc06e81751b46 0x184c4ae86371a8a 0xc4409240dd89b6)) (q (w 0x21c06e805f029b 0xa4261867d099e 0x15a008c0110bf2 0x10ac3554047808e) (w 0x204c114880e80af 0x3761598124810f 0x20da008c0130021 0xaac28941638ada))) (q (q (w 0x248c6ed88e50332 0xf5441c86048337 0x5c415341a781ce 0xc8c4dc81990c3e) (w 0xcc2728a77002a 0x19f454c87f882e3 0xebc19d41ad8986 0x19fc462894f12ea)) (q (w 0x35b43ba41b18cfa 0xaac15c82bf159e 0x25743f986130486 0x14d444984db0c6e) (w 0x213c42487190b5a 0x15346ee8807108a 0x15cc2a941c18022 0x2be41e041d183c6)))) (q (q (q (w 0x76635a856b03af 0x1f44431886714d6 0x130c39486fd10b6 0x8a43e6824e83cb) (w 0x7942d68c130bde 0x1ca431b8301037e 0x70400884c30cfa 0xe04202809683cb)) (q (w 0x304c141873d037e 0x29dc379895d0de2 0x199c33e87170e52 0x130c27285710c6e) (w 0x211442788490b5a 0x7944e1884b0f8e 0x154a04bc0110382 0x44a0e0c1e3040a))) (q (q (w 0x87c0ff801f000e 0x11a425b85490306 0x692089c5a70c22 0x8ec31986dd001e) (w 0x1dec279822d0382 0x3e3be87770ece 0x216c15b8137159d 0x6fc26d86131026)) (q (w 0x4de2a6895d0556 0x174338848b14f9 0x2940458253182e 0x5e409b878112f2) (w 0x44c06380550ffe 0x1d8438c885b0a9a 0x130c394867d00a6 0x18dc11f895d037e))))) (q (q (q (q (w 0x293428c405d9026 0xe042d983510a6e 0x13cc27689a90d6a 0x1bdc02e88670ad6) (w 0x171c31b89d3119e 0x17642d87d110c6 0xf9c4dc8a110dfd 0x2b45cf84330646)) (q (w 0x175c15589ed12de 0x10e438b8a770e1e 0x1a8c26184e50a6a 0x2b3a045c5ad101a) (w 0x15402f87191ada 0x6fc26d86130226 0x257415c82b30556 0x130c39485ef0a12))) (q (q (w 0x15ac31b805d0b5a 0x1ca415f85ef00e6 0x22c2d684c312ba 0x176008809700ba) (w 0x22e33882530819 0x64a04bc0a707a1 0x1042052c4af135e 0x18dc01d8243047e)) (q (w 0x4de04c81fc8227 0x248c29283e70745 0x139453b85a70d7e 0x26410783d082f3) (w 0x69609680330bd6 0x1c6a0e0c0990255 0x8f462f84390916 0xc04155868a83c7)))) (q (q (q (w 0x79642783d90cfe 0x9bc11f824304b1 0x254c33e833b0606 0x21f4443862b0c52) (w 0x44145813703cf 0xe7c409884310b6 0x14ac4ae413780ba 0x147c18141e98ffe)) (q (w 0x19f419d82dd0602 0x39c315862912a6 0x7960f2884283db 0x104c1da836f0835) (w 0x4b401981e503df 0x20d40f3809903da 0xa2c42d805d026e 0x204c42180e703d2))) (q (q (w 0x7960598170826f 0x79e346830d011d 0x4b20f4c68d011d 0x17ac308809902f2) (w 0xe7c40688050b4e 0x17409b81e7052a 0x79409641798022 0x203440185a70c22)) (q (w 0x79c0bc829503ce 0x5e602e81370022 0x130c33e8a990711 0x130c33e814283cb) (w 0x1cbc15e818a8287 0x50c31b83011532 0x304c2a6811f0076 0x79409684c30cfa)))))))) (q (q (q (q (q (q (q (w 0x5e42d38611026e 0x104c30c8806823f 0x64c1b783b50776 0x1fac04e876d0e3a) (w 0x26400a832f100a 0x1efc00f80a0802b 0xc0454c872f057e 0x1c08f81a1002a)) (q (w 0x7942f5812d0066 0x130c2d3867d0c22 0x5609b805d02f2 0xf6c11f82430fbd) (w 0x202438c856b18c6 0x304c37e880f101a 0x39440984c30cfa 0x33ec3a740a1900a))) (q (q (w 0x8dc12280350776 0x14d46318c650b0a 0x48c05089ad0ad6 0x1bf4407880d1026) (w 0x125400240a18986 0xec1b08c6b08de 0x184409680070d7e 0x200a002c5eb0b4e)) (q (w 0x4b404c800502e2 0x184437980a10bd6 0x201440785a70ae2 0x443e08813101a) (w 0x30a002c05d002a 0x5dc06980d700c6 0x7a4143812308aa 0xaac15f8773015a)))) (q (q (q (w 0xa54073884312ba 0x10e400b4005800a 0x4ca031c491148a 0x39c54d40a1800a) (w 0xdd43f840d38712 0x61400f80070862 0x1cbc096829b0a56 0x34c11185eb0ce2)) (q (w 0x2841808c19016e 0x19f426785a70c22 0x1600280150986 0xf44056896f12b9) (w 0x69402e800501b6 0x1402e85a70c22 0x36c20e40158022 0x142c28485ee8143))) (q (q (w 0x1402e80a0815b 0x6fc0ff80c08143 0x1b2c16d830304de 0x18ac31489530cfa) (w 0x216c095898d03ee 0x26449140b78fa2 0xfe4145839f016e 0x10e42d58740816f)) (q (w 0x23542fe87910916 0x1a0c27e80b303b6 0x2de1fc80b7106a 0x13f42d58c110471) (w 0xb6c12683d70946 0x3061fc895312ea 0x20d2069c39f1245 0x17f428780d300ae))))) (q (q (q (q (w 0x304315812b0132 0x15e1fc80b7109e 0xae40ff80ad04b1 0x19c439781bf0e52) (w 0x15c31b84c312ba 0x4400a80a10516 0x11d200ac00500ba 0x1f0425d81030806)) (q (w 0xdf202bc8030132 0x2a64191867d10f6 0x5cc02b850f0b16 0x2a1c27884fd03b6) (w 0xfe413983d109f2 0x17400284650022 0x36c00a87eb1026 0x12b43c540578bd6))) (q (q (w 0x201c1b8871f0d56 0x1db421c8455032a 0x15c04c809d0bfa 0x174008827309fa) (w 0x544f687eb000a 0x14ac06d809680af 0x257460c895d0036 0x174002801500ae)) (q (w 0x6545378192800b 0x36c01984e6802b 0x41405c869480af 0x16e4028405d8922) (w 0x4c00240518572 0x28840038112800b 0x20a441b87f302be 0x25e40387c7108a)))) (q (q (q (w 0x21c2050c9550219 0x2de4018ab10362 0x20da060c19d078a 0x34e4038829036e) (w 0x1b5206bc2430609 0x201424884150196 0xd411d893e8197 0xf4097410382ae)) (q (w 0x26e07183ad0136 0x102c04d81c102b9 0x20e43e2807f0ee6 0xcfc1e0407f8872) (w 0x8ec005888516e6 0x1054016807f006a 0x18a44d389411146 0x20e4438867d0d0a))) (q (q (w 0x2e06581030f8a 0x30400580b7104d 0x95419d400b81a6 0x136c1e286131006) (w 0x201203fc1bd033a 0x253c1f2409b8c32 0x26403586cb0866 0x12440828737082a)) (q (w 0xab40d340b781ce 0x2574121823f013e 0x1fc439b863702be 0x26c05080b70f8a) (w 0x30405b88268183 0x2c04b807f0136 0xf14401400b800a 0xd145b6802080ff)))))) (q (q (q (q (q (w 0x2de32e8313067a 0x3061e28ab11615 0x5ea065c2af01ad 0x30430c403d807a) (w 0x20e43e2815e8183 0x103c41f40d3900a 0x142e580d30242 0x209c3f888390f8a)) (q (w 0x306070800b0182 0x484069c40f1095 0x1f1c42288370f96 0x172c00580c1100e) (w 0xb1c12d40c1800a 0x40e05981fc81af 0x18a082c07f0c31 0x416082811f81ce))) (q (q (w 0xdac19e838b0089 0x1adc07180ab0892 0x2dc14a8243047e 0x172c31b8301005a) (w 0x1c0420488390f8a 0x15342d386a90c2a 0x130c37e86cb0cfa 0xc042998be0808b)) (q (w 0x20fc090c63b1352 0x185433e8439008a 0x20f40ce88270986 0x140608105100a) (w 0x18c4359812e808b 0x30636589a70daa 0x4164ad8d5b032d 0x1140478295100d)))) (q (q (q (w 0x4de03f809a808b 0x44c221411f823e 0x27c21c86a90132 0x1fc430a85a702be) (w 0x1f1441c819d104e 0x25c0228137023e 0x8ec5b94045808a 0xde01b8530812f)) (q (w 0x81a08fc2c91a81 0xb6a0a1c04501c2 0x9342d580db0d8e 0x55e22884a10906) (w 0x57631b82710695 0x28da0b8c853018d 0x4b2062c245018a 0x184401e8113075a))) (q (q (w 0x157462741738b4e 0x10bc0198c33046a 0xfec268853b0866 0x5e63f7806b02ef) (w 0x317c1a284990001 0x30400689a30aea 0xfc04b823b0972 0xc841f1817c8003)) (q (w 0x29c2418a870032 0x14ec219803300f2 0x1b44639812307f6 0x401a8179001b) (w 0x1ac0de80c50e9a 0x1142e587ef0f7e 0x600281430a2a 0x1c6421c81770069))))) (q (q (q (q (w 0x2e244ae40198682 0x37d201fc42f0a42 0x10e416f839b06e2 0x166c2d583e7007e) (w 0x130c36582550b2e 0x134427884e50e1e 0xfc00c8802807f 0x10e400680348033)) (q (w 0x641a087190e9e 0x4002813b008a 0x153405080d0801b 0x1c6409081708033) (w 0xfe1e284c30cfa 0x60c0c387090f99 0x1e8c21c803e812f 0x400680198032))) (q (q (w 0x41c090400d800a 0x12643b882ad08b6 0x34458586370602 0x20ac40187c3058a) (w 0x4261867d001a 0x36c0364001800a 0x112412983390ce2 0x1adc05587fb0586)) (q (w 0x1e24245823f0cda 0x126405b81bf0242 0x19945858637005a 0x1ac0858109037a) (w 0x1fbc3fa87eb0f7e 0x1b2c33e84650b96 0x169c35484c30dfa 0x27457c8422801b)))) (q (q (q (w 0x36c2af85eb0ad2 0x1bf459f806d08fa 0x108a01fc4390986 0x203a036c4090ca2) (w 0xce429b863b007e 0x1e2c245840900da 0x1fc332802d18be 0x172c404880d0682)) (q (w 0x13fc00684c30d96 0x75a00cc00d0032 0x76431b403f8d6a 0x1f0c06880a19616) (w 0x64417882b1006 0x3626186fd001a 0x50c02280050002 0x71c03c8a868003))) (q (q (w 0xfe42fe872709d6 0x27406d88b68033 0x116c16f876d150e 0xfe403f80190872) (w 0x43408940198036 0x184401e853b012e 0xfe426185a70dfa 0x103c418407f899a)) (q (w 0x6403f882b0f86 0x172c00d8273099a 0x140008143008a 0xda44c5819c8033) (w 0x10d41f7815280ff 0xeec30a40a78866 0x255c482876c8157 0x2f7c1a6845b0066))))))) (q (q (q (q (q (q (w 0xb3a05bc099013a 0x30628a8bdf089a 0x169c23a8611016d 0x1f403d8450816f) (w 0x3461f38486818b 0xb5c1ad859b14d6 0x1fe44c1834b15b2 0x126c046410b81b6)) (q (w 0x166c2038a6b07d6 0x1ca412a84f30c7e 0x39c41c84e50e1e 0x130c37e856b15f2) (w 0x39e031883c811b 0xf0462f81c50081 0x10618c831f0c2e 0xec096802513f5))) (q (q (w 0x6545c78014804b 0x1c0200ac193065e 0x2b0c1dd8be70916 0xeec064892a8077) (w 0x1d3a064c8050136 0x1d22089c805183e 0x22f2090c7ad183e 0xfec440413b8a7a)) (q (w 0x5de22b80c082a7 0x1d3c3c583d31375 0xf9c661855682f3 0x5ee272870f0b36) (w 0x16b434b85170bad 0x2640b2417d84aa 0x19ac4df8255199a 0x13943878a7709b6)))) (q (q (q (w 0x204c2fa884282cb 0x61e0d480348307 0xd20c5c1f10069 0x8d401a419583ea) (w 0x6960d780348343 0xd2021c0430069 0x6ac01a40498092 0x6a61248034834f)) (q (w 0xd20d5ca570069 0x72401a41af9116 0x6de61280348363 0xd20e0cc310069) (w 0x30fc01a41c59892 0x7264778034838f 0xd20ebc97b0069 0x26d401a41d99936))) (q (q (w 0x79e377803483cb 0xd20f4c6c30069 0x33ec01a41ed993a 0x7d610d8c9083e3) (w 0xd20fbcd570069 0x31cc01a41f99bd6 0x81e6858034840b 0xd2105cc2d0069)) (q (w 0x25f401a420f983a 0xc60188034842f 0xd20eac1d50069 0x1ce401a42199326) (w 0x2fe05f80348437 0xd210ec43f0069 0x52c01a421f86b2 0x7360e680348297))))) (q (q (q (q (w 0xd2067c0cf0069 0x19c01a40d981b2 0x3fe07f803480cf 0xd20e5c1cb0069) (w 0x5ac01a41e183c2 0x6d60da803482d7 0xd2111c27b0069 0x14b401a42279272)) (q (w 0x41608280348457 0xd208fc11f0069 0x11c01a40c98192 0x11e0b48226806b) (w 0x85a098c1310e9d 0x52116c1df046e 0x3bc0eb40158e3a 0x8c60098310845f))) (q (q (w 0x124c32f80a303cd 0x8ce261867d0516 0x1d840f380790439 0x3bc0ad421d848a) (w 0x285405181e70272 0x8cc0a0821d05fe 0x1c62051c4c30cfa 0x17e405180ef8026)) (q (w 0x28e11880050f76 0x4e628585050b2d 0x139c04d83d30861 0x17ac01980db003a) (w 0x1f0414881a308ea 0x24920a0c39f101a 0xf9c28e82770a66 0x26421a84330646)))) (q (q (q (w 0x29dc26d866b0532 0x1004211415b89ca 0xf2c0db80a5148a 0x26c0898805079e) (w 0x17ac01980db09ce 0x5040ad828f08ea 0xaac158876d08b6 0x172c3d380011a2e)) (q (w 0x169c4a088071012 0x89a052c80d0146 0x11c0bc814182de 0x28ec0b4878a82b7) (w 0x56c40181370cca 0x2944ae82b10eda 0x4e406340a5900e 0x1534063c4e50e1e))) (q (q (w 0x1c64052815b84aa 0x29605185f70026 0x1e2c06d88eb0405 0x20243e083a503b6) (w 0xa8a0b4c0a506e6 0xed42f9838f06b6 0x12441dd83cf182e 0x20140668619148a)) (q (w 0x1afc3e081690226 0x32c39485a71282 0x4da0b4c4c30cfa 0x25040b4880303c6) (w 0x29440387a70b4e 0x14ac02b847482d3 0x1ebc4fb803a80af 0xa3414780570f6a)))))) (q (q (q (q (q (w 0x2b40df82ad159e 0x376427886370602 0x130c394867d0a9a 0x139453b84db0c26) (w 0x26004851c8077 0x2aa423b84310afe 0x11d4295801d114e 0x2b431b84e514ee)) (q (w 0x19f418082ad0e52 0x3dc3d7401d8986 0xa34147801d00af 0x6fc1568acf030a) (w 0xec31b8301015a 0x2942e5854d073e 0x130c394867d02d2 0x7605184db0c26))) (q (q (w 0x10c42bf8009105d 0x29dc029847702be 0x1ca4056863709ca 0x14ac0718475055a) (w 0x614261867d0602 0xab4567828f051a 0x18dc0df84db0c26 0x1ca4056867d0602)) (q (w 0x78c3d540098986 0x1b2c2a680090f5e 0x4ec3d740098986 0x24029c0450077) (w 0x29405185cb003a 0x28c2fb871902d2 0x12407e84e68013 0x201c0f18802803b)))) (q (q (q (w 0x1dea071c4c30d96 0x13dc28d875b0b8a 0x11dc5f7857f0db6 0x139453b854d048a) (w 0x3de2618729015a 0x3da0b4c0db03f5 0xab45678185051a 0x18dc18080ad055e)) (q (w 0x153400e80e30ca2 0x19f400480a50b96 0x136c30984c30e52 0x5043b6401d8146) (w 0x201c4ae81130562 0x7426186cb0012 0x36c05881d681c7 0x8dc10b81df0e5e))) (q (q (w 0x2600480e30c6e 0x20f2071c137100d 0x13dc28d88490c32 0x2fbc2c0857f0db6) (w 0x18dc2728a7708ee 0xa342618729015a 0xabc1568acf030a 0x38c31b8301015a)) (q (w 0x1ca4309801d0012 0x153426184db0cfa 0x1c6405280a30b96 0x2600980a30bee) (w 0x76158809d01fd 0x17636f803300b9 0x1eba04ec255018d 0xa2c09940918122))))) (q (q (q (q (w 0x25741598150814b 0x4c2a680a50516 0x3de07983e0818f 0x24014806114a5) (w 0xcc0bb4029818e 0x24145800b016e 0xffc144400b8052 0x1ec03883f705ee)) (q (w 0xb7c0c980a70b86 0x8140cb80130da2 0x24014857d03ea 0x1841b88dd680c3) (w 0x166c06d89e080c3 0x139438782550426 0x201c00087a6816f 0x17a4290842e818f))) (q (q (w 0x166c15585ab07ce 0x13c412a8ccd0b2e 0x139438784db0cd6 0x3fc04280c681ff) (w 0x264281801300c2 0x2401482df014e 0x77c2ae80b6814f 0x3f40eb40b789e2)) (q (w 0x4de29c80c68267 0x2405383710175 0x199407b878a8177 0x2dc4038803018e) (w 0x1842b180bb0026 0x2de0538371062a 0x166c12a80fd018d 0xf9c24284e50e1e)))) (q (q (q (w 0x2f541cc80130fca 0x13c400480b713b2 0x186053837100c2 0x29e00485030051) (w 0xf9c16f872d01fd 0x1c3c12a84f10b36 0x241c014800909ca 0x4c053806101c6)) (q (w 0x2c11287ae814f 0x18405381b70017 0x2dc0248176816f 0x2ada05bc0090052) (w 0x2dc0c08167008e 0x38a023c0a7036e 0x4c04ec54d013a 0x11e0778061008e))) (q (q (w 0x241b985790a05 0x11e023818b0052 0x5dc02480cd0015 0x3bc02380290012) (w 0x3cc0b5874e8017 0x18dc3c5823b048a 0x201c4018665018e 0xd4419e8020808f)) (q (w 0x1c640ad40218d42 0x272023c00b008e 0x4c00580470e32 0x99a005c0290bee) (w 0x2c014c4cd018a 0x14d40b240098012 0x1e9c54880910872 0xa2c00287bb0f6a))))))))) (q (q (q (q (q (q (q (q (w 0x3340e0400b8012 0xcc40ef874f008f 0x203440788070696 0x2426186fd0516) (w 0x24622d815280c3 0x25ac3bd803f0ee9 0x5c42b586510c6e 0x95409c84c30dfa)) (q (w 0x24404b84e50e1e 0xfe005800900c2 0x1352030caf9076d 0x5cc2cd835f080a) (w 0x20a44e18add12d6 0x340ba87c71672 0x11942b886f30516 0x139438782550272))) (q (q (w 0x14dc036400d8012 0x282458587a3005a 0x343da87af0f56 0x172c26186fd0d96) (w 0x1c3c12a81390016 0x5c4004813709ca 0x2e004803f026e 0x26c56c80cd0171)) (q (w 0x25a440788070226 0x15c437984c30d96 0x1cda006c00b0012 0x39a01fc009011a) (w 0xfe01f808d914e 0x5c401f833b106d 0x2c00484db0c26 0x2c02b800d04aa)))) (q (q (q (w 0x2e009800b00a6 0x1d3c0ef80430381 0x203c40383310696 0x130c37e828b101a) (w 0x218a006c00b0012 0x264246403f835a 0x2402481d70a9e 0x166c1ad80d080a7)) (q (w 0xfc0be81248123 0x130c38b828b01ba 0x139438784db0cd6 0x16d4030403f8012) (w 0x165c0e8856b1616 0x15c437986fd09e6 0x139438782550272 0x186261867d0196))) (q (q (w 0x2f3c04dc23f08a5 0x24c4178a37055a 0x1bf404b806112ba 0xfc2e581710986) (w 0x46c26d866b00a6 0x3400482550016 0x2b74048896a807f 0x46c01f8b391386)) (q (w 0x15c437984e50e1e 0x14e00682550012 0xa2c02481b50431 0x67a005c00b0012) (w 0x14c0058171007e 0x242b886f3001a 0x17dc002400b8026 0xfe004814c801b))))) (q (q (q (q (w 0x19f454c80d50e6d 0x2426d86130986 0x17dc01f405384aa 0x1c64009800b007f) (w 0x2ab43b6400b8026 0x1e9c06382bb0182 0x136c318800b09a2 0x14a030c8070012)) (q (w 0x12cc3a240118022 0x30421c8909019a 0x14e3688bdf0576 0x10e41c181c30869) (w 0x1b2c1e2823d146e 0x4dc5e680608123 0x1e9c002800909a2 0x1863d3800d0016))) (q (q (w 0x6e2049c3450781 0xd0c0af823f0046 0x2c00c87c71052 0x95409c84db0c26) (w 0x8f200cc4e50e1e 0x1eac31b8a090136 0x145400c87af0f42 0x130c37e86cb0016)) (q (w 0xabc15682b30012 0x1b2c268828b00a6 0xac400481710986 0x2c030801112ba) (w 0x2c03080110bee 0x3f406480e28033 0x1db40b7820701b6 0x257419882b10e9e)))) (q (q (q (w 0x1afc26186fd100e 0x2440780190b4e 0x14c2fb80a480a7 0x199404880ea80a7) (w 0x1884021822b0eae 0x9140ef81890fb6 0x1cdc0118237047e 0x130c04b86370c5e)) (q (w 0x4e409184db0c26 0xab4272870f04aa 0x24058895d055e 0x4200cc0530032) (w 0x2c02980190bee 0x2e00987190026 0x1e9c08e81310889 0x201c0028813031a))) (q (q (w 0x172c20740118986 0x17dc40487c10022 0x203c00580a50516 0x4600987190012) (w 0x12ac22f83f5126d 0x147200cc03509d6 0x15fc42f81a3064e 0x1264324814908f6)) (q (w 0x2c2c11f8477081e 0x29dc26d8613012e 0x1ca4056863709ca 0x19f418082af055a) (w 0xa3469240358986 0x8c2bf86db10be 0xd423b8bef081e 0x29dc26d8613012e)))))) (q (q (q (q (q (w 0x1ca4056863709ca 0x130c33e8301055a 0x172c00480110016 0x846c040118146) (w 0x1df43ae86150032 0x126c2c08d8d0f36 0x103c24e84990922 0x2c2c554847717de)) (q (w 0x1aa431b85cb012e 0x130c39480ad0b4e 0x2c328895d055a 0x4600880a30012) (w 0x443e3884501a5 0x28c2e580090016 0x89a004c0130e32 0xfc004400b82da))) (q (q (w 0x1242a740098026 0x66002810e8023 0x6404483ff03b1 0x124458540198012) (w 0x8e00487f30fe2 0x74a01ac0090111 0x3764011403f8012 0x35c082405389fe)) (q (w 0x130c3658113019a 0x62c10a87da80c3 0x30a048c0d7032e 0x25e01980cd1442) (w 0x18404b84ff0121 0x13fc6ec811f00ae 0xa5202bc0530032 0x15c40387af011e)))) (q (q (q (w 0x15e27f80531bb2 0xb2c163810502fd 0x2d409e822f03b2 0x6402b804900a6) (w 0x42c0dd808a80a7 0x1efc3d280230212 0x1ca44c187fb0fea 0x243f587f90986)) (q (w 0x1bcc272870f14ee 0x2404480530ae2 0xed411b81268047 0xd6c3a780cd0fb6) (w 0xd2c56c833103be 0x203440389690ad6 0x1bcc26186fd101e 0x2ac11040578ae2))) (q (q (w 0xb7c1b681af076a 0x8c00c8dcb0872 0x5746c68b0a80c3 0x574425408b811a) (w 0x14c030808b1092 0x372c20f8c0080c3 0x26406d809707f6 0x33423a812d0442)) (q (w 0x136c31880610066 0x186029802300ae 0x1ec43d780a10f6d 0x1bf403087b50f42) (w 0x1cba030c0530986 0x196406d8637045a 0x2bc099408b8092 0x14c0458056811b))))) (q (q (q (q (w 0x1daa011c02300c2 0x130405e81b7002a 0x19fc36683011316 0x17424883d90132) (w 0x1fcc011801b0fe2 0x45400487eb0f4a 0x2401180190b96 0x6401180f0802b)) (q (w 0x12442f94015802a 0xcc43aa40538ad6 0xd400a4057907e 0x56011801505a2) (w 0xb1c4364023807e 0x47c0f287e10412 0x2cc291403f834a 0x6945ef89f1137a))) (q (q (w 0x8e00c80150046 0x243a683d3097d 0x174066817680bb 0x5401180290fe6) (w 0x1c4200cc0090032 0x4c00a80190046 0x2461b800d002b 0x4142ef8ad08033)) (q (w 0x136c34385111526 0x6400284c30e2e 0xa606685108047 0x1426d86870046) (w 0x1762fb80148047 0x90c33c40238046 0x1c5c3948051047e 0x130c31b86870c26)))) (q (q (q (w 0x1eec3d387b109b6 0x2401185f7000a 0x60a011c0150a9a 0x1ca403980550c86) (w 0x130c34386130d7e 0x380404684db0b4e 0x12400a80b51512 0x542fb80190046)) (q (w 0x8c02480b503de 0x8e00980150032 0x320c0cc80290a9d 0x139429a868714ee) (w 0x1eec3db87b509b6 0x542fb8023000a 0xafc054800e8053 0x60c31b81bf0572))) (q (q (w 0x1bcc02a808712ba 0x184c35f872914ee 0x169c26184e50ae2 0x2c046805d09b6) (w 0x5400480290092 0x7c2005c0230032 0x1bcc0c882370776 0x14d431b8c5b0c76)) (q (w 0x1eec3db87b50ae2 0x542fb8023000a 0x2e00c800b05a2 0x3e29a8a9d142d) (w 0x52005c0130015 0x1f82011c00b029e 0xad411b8a9d019a 0x69400287bb18b6))))))) (q (q (q (q (q (q (w 0xa4c011800b0032 0x8c008800b002a 0x4c0058019034a 0x14fa005c0130e32) (w 0xff413140118556 0xcc5df8658802b 0x11200cc89b0556 0x1fca00dc7a50036)) (q (w 0x2c00487a50002 0x182c3268d348003 0x126c121823f0042 0x18644a289530812) (w 0x15c430a87010c6e 0x1eac3d783c50b8e 0x31c0a187a10f62 0x86000854d0016))) (q (q (w 0x6e00580090035 0x294c011c00b0205 0x8400d800b0286 0x1ad404940218e32) (w 0x1ec43d087a30c76 0x316c6448725078a 0x1ebc3d583c50f6e 0x400580210286)) (q (w 0x6c00581428003 0x45c27e40298002 0x13e40ab80db0166 0x3224245867507f2) (w 0x1eac3d787b718b6 0x2c01080290f4e 0x638c80010036 0x9fa00dc0090112)))) (q (q (q (w 0x2d430a843907fe 0x377408f84170043 0xa600d8001016a 0x22cc11b893f12bd) (w 0x62c21c83230ba2 0x65c0428433086e 0xfc1118ddb0066 0x377408f8029034a)) (q (w 0xa600d8001016a 0x193c32c81690f1d 0x19043e1882b0086 0x40058029078a) (w 0x190401040298036 0x105c04086590086 0x2c6ee811f1246 0x8600d8001016a))) (q (q (w 0x7a401b85e70865 0x2d401081a503da 0x13446ee801b0002 0x66c42440218052) (w 0xa600487f30016 0x3a415580430ebd 0x139453b802903da 0x1fcc05a80d9109e)) (q (w 0x8600080210012 0x2d4166801909b5 0x8411d80010036 0x64168801a8033) (w 0x2461b40018002 0x233c0cd4019800a 0x1ed43dd80190b8e 0x2a4a00dc0050016))))) (q (q (q (q (w 0x1c5c00d8915057e 0x6400287bb0986 0x134c12287468037 0xaac49d80731252) (w 0x79c47280810842 0x6400080b51246 0x2c26d86870036 0x662fb80008017)) (q (w 0x343d2400b8016 0x8a000c0010012 0xd4000c0010016 0x2c008895c801b) (w 0x638c8001001a 0x1400480e10f49 0x38400040058002 0x4c00c8005006a))) (q (q (w 0x2fa002c2d50003 0x2004c00109fe 0x24080800b8436 0xd2c431400d8002) (w 0x325c5058a288023 0x130c38b87fb10ce 0x212459c813e8033 0x20bc33287988037)) (q (w 0x20c5f540218696 0x1062011c00105de 0xfec1b6832105be 0xa60008a47149e) (w 0x1e6c31b8c1b1375 0xa626187290052 0x130c3948663149d 0x17e400680290002)))) (q (q (q (w 0x6e00d884a8053 0x3400d80130051 0xbc4000402983be 0xde0ca8000806b) (w 0x201fc26b0001 0x3e400040438202 0x1261728000808b 0x2028c0f50001)) (q (w 0xbb4000405d85d2 0x216175800080c3 0x7aa043c2ef0001 0x1640004089800a) (w 0x22e132800080b3 0x2046c2f30001 0xb84000408f85c6 0x24e00283b08123))) (q (q (w 0x204bc5b10001 0x16f4000409b838e 0x2860e48000813b 0x2032c0650001) (w 0x36f400040a3960e 0x29e00280ec814b 0x2054c1f70001 0x7e400040ab9bc2)) (q (w 0x2c634e8000815f 0x2059cd4b0001 0x83c00040b58416 0x2e62408000816f) (w 0x2025c04b0001 0x1c8c00040318062 0x2f605f80008177 0x205fc21f0001)))))) (q (q (q (q (q (w 0x309c00040c18296 0x3160e680008187 0x2063c0cf0001 0x1dc000406780ce) (w 0x3260e5800080ef 0x203ac0750001 0x78400040cf83e6 0x1600282008003)) (q (w 0x1b404a83250581 0x122c4dd802d0f36 0x214c3d18c5f078a 0x1fec425883110be) (w 0x171c4a284c30d96 0xa42fc85cb001a 0xd6c245809481a3 0x15ac106855518be))) (q (q (w 0x1bdc26186cb0042 0x34400d80218b8e 0x4c01481df001a 0x2560d881968053) (w 0x7c04981ff0c6d 0x36c04c8c14803f 0x704019812d08ea 0x252049c4db0c62)) (q (w 0xa4049406580ca 0xcc402387488127 0x1bf404987af0f6e 0x11e00680290986) (w 0x24e3cd86651061 0x7e049801f0041 0x7c3c9835d13b5 0x4b40038033008a)))) (q (q (q (w 0x36c2f584db0c62 0x4443d740078046 0x11c0118045000e 0x1e009800d0052) (w 0x1d8a00fc30710cd 0xa12010c3d70092 0xa7a003c007001a 0x257424482ab00fa)) (q (w 0x1c0c2ab819906b6 0x10c42588831386 0xe7c0258ddd0116 0x1240bd402383be) (w 0x1c0c0cc8cb9049a 0x8442581df1386 0x13f40118ddd1106 0x21a010c007001a))) (q (q (w 0x8404580238086 0x61c09a4021800e 0x11606b81968053 0x1c010811f00b2) (w 0x4c003808b0046 0x861a587f8800f 0x20aa011c0cd0769 0x18643f84047821a)) (q (w 0x73c4334049837a 0x2a0203ec01f106a 0x2ea049c1df006e 0x34601b809589fa) (w 0xa02ec03f00b9 0xf143d18c5f0a96 0x130c36584db0c62 0x171c37b85a70d52))))) (q (q (q (q (w 0x130c37e80470007 0xf4c4dd80a681a7 0x4b423a8755013e 0x9c0e08033019a) (w 0x13cc1a58ad903be 0x18c43f8883d107e 0x2f42e386f709b6 0x13b44e7402789fe)) (q (w 0x10cc1f38ad51b16 0x291424883cb0872 0x11d404c809f0c32 0x394272870f073e) (w 0x2b542c98298813f 0xed4020835b0346 0xeec1e787cd10a6 0x7040ef86190696))) (q (q (w 0xcc09488df0646 0x1b2c26d866b013e 0x2f42e388cf0986 0x10601380e509fe) (w 0x130c394805310bd 0xeec011874c80a7 0x2b6430c8c1f06b6 0x14c02087fb1306)) (q (w 0x171c37b84c30d96 0x18c01384ff017a 0x3345f94023804e 0x4844df83bb0aa2) (w 0x1ed455387b718b6 0x171c37b84c30d96 0x1c01184ff017a 0x4b401980c88047)))) (q (q (q (w 0x2045a38790804f 0x24403c80370122 0x2542fc8023006e 0x191c04440238046) (w 0x126457c81ff068e 0x941a5856b13fa 0x20f441f802d18be 0x136c31888271072)) (q (w 0x1aa426186fd0d96 0x34c6cf40258b4e 0x130c39484ff017a 0x9601280630922) (w 0x10627f813b017a 0x317c03683451a31 0x1b2c413883d005a 0x1bf402385c7119e))) (q (q (w 0x36c00540538986 0x1b2c03f805300c6 0x172c05e84f10986 0x1c01180410092) (w 0xcc03a400b8bf2 0x106095812f01b6 0xb42b58af900d9 0x20f441f87a318be)) (q (w 0x11c36585cb104e 0x367a016c4c30dfa 0xb430c8491078a 0x2c02484c30e52) (w 0x17e400380230276 0x27dc21a400b8026 0xc0404c89090522 0x1a1c31888cf0082)))))))) (q (q (q (q (q (q (w 0x2f427884db0b8e 0x2c42487af0fe6 0x29ac235812c8047 0x2b740ef81c10066) (w 0x1ebc05d884b0036 0x1ca431884fd106e 0x136c2e386f70986 0x4c00580070046)) (q (w 0x6e27f809a8017 0x40a011c32305f1 0x682016c04b073e 0xd6c0ef83b90046) (w 0x15c56c834b019a 0x8e41e883f09e6 0x2b541f481070c6d 0x3341dd83b506b6))) (q (q (w 0x36343698701182e 0x136c34387cd10a6 0x171c37b80230e52 0x13fc05e84c30dfa) (w 0x33405480448083 0x12442764045823e 0x1bf42e386f70046 0x10427f80bd0986)) (q (w 0x1d5a011c0070026 0x4c01180451552 0x4ea011c00b0bf2 0x2f40118007004a) (w 0xca4002402589fe 0x1bdc01c836109e6 0x169c2e386110d52 0x212441b884b1052)))) (q (q (q (w 0x8c00980250f5e 0xb400384ff017a 0x2a4a002c0670016 0xdc0d940078df6) (w 0x8e06180648017 0x963da834b0f6d 0x77c00c82290021 0x8a400c40118012)) (q (w 0x4600480110182 0x316c1ed401981a2 0xb63db87ab0f5a 0x1fec3c48aed0fdd) (w 0x24201cc7f100be 0x1fea008c0110032 0x3ec22340198042 0x14010c5eb0132))) (q (q (w 0x77c01b801901b6 0xdc0ef8011004a 0x961b285288033 0x42020c7650ffd) (w 0x1c3dd40458086 0x3340968246800f 0x169c30881c10066 0x6600c801101b6)) (q (w 0x36c00280210071 0x6c2d386bf0022 0x1c5c00380450032 0x36c01340078986) (w 0x1e9200cc8af0022 0xdc06380190622 0x13f400380ba8033 0x1e40fe40198032))))) (q (q (q (q (w 0x6400380110037 0x1eec018800e800f 0x4c003400f8f6a 0x1e03380050bee) (w 0x1c1cf80090095 0x4605780068013 0x3404d84ff0035 0x65a004c0110012)) (q (w 0x2344ae82ab0052 0x3600380ab006a 0xaac045825b0165 0x4c006800712ba) (w 0x2b5c48085ea801b 0x136c34383010556 0x46003800d01b6 0x51c02a80510019))) (q (q (w 0x130c37e8011001e 0x17dc003808b0012 0x2a8c002c067000a 0x2605b800789a2) (w 0x2f7c1fe844b031d 0x1400480850bf2 0x7c01e80248013 0xab411f885b0fa2)) (q (w 0x18dc54c8d831416 0x51402080cb12ba 0x1a1c2d3861103be 0x242e386f709b6) (w 0xe2006c013016e 0x1bdc3b1807d1532 0x136c2e386bf0d0e 0x17e405b81df0b4e)))) (q (q (q (w 0x4c004800d028a 0xdc0034009810e 0x111c22a8cf4800f 0xb401c82b3097a) (w 0x17e40418beb00fa 0x169c2e386bf0dee 0x240ef824d000e 0x36004803f006e)) (q (w 0x3e03d808315d1 0x65c1088da10ba1 0x1ec0618083016a 0x14004800d017a) (w 0x440d481c48023 0x1403a800f009a 0x102004c00d0012 0x3401180c51532))) (q (q (w 0x4c00484db0d0e 0x2400680908013 0x1e2406f86888013 0x1e943fd87ef0fe2) (w 0x1e0c24b89e8801b 0x4654887ad140e 0x17aa00cc0430011 0x9440168093009e)) (q (w 0x154219843900d6 0x36c03c80510102 0xdc003800903be 0x119a003c0130032) (w 0x300c004401b80a2 0x74006401f800a 0x1154039802d09b6 0x10cc21b85270bf2)))))) (q (q (w 0x2c434c80790102 0x2404781df0086 0x1c00f8005006e 0x300c00240078026) (w 0x68401984ca803b 0x8e03c89108043 0x36c01080259866 0x14400f809b0022)) (q (w 0x4600c8009000e 0x31402883110019 0x4400380090fb6 0x1e7a010c019003e) (w 0x219c42188350d12 0x8dc028800d0e0e 0x4400f80190042 0x36009800901b6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,71032435610610043953504302),(1,579386165110126555680758554651),(2,1884206),(3,1116992774622920750),(4,1116992773750472750),(5,986401579568676910),(6,1116992773750153262),(7,15503843507),(9,33),(10,16711590002),(11,7969407821038171185178),(13,123155906781217),(14,13892804654),(17,1622171),(18,124805778202739),(22,8634058124475138129950),(23,86871888511009),(27,15771983918),(29,8265123243000947015710),(31,1466482),(33,1794203),(40,1286299),(42,1277980),(44,11611234350),(46,12617859186),(48,12617859226),(49,436899193781739546),(51,1302574),(52,1711496515891724378),(55,1121523314097201198),(59,129208119345198),(67,11946770586),(69,1499315),(71,12684976283),(72,11409768562),(73,8265123243001819955246),(75,12617728114),(78,16376103026),(80,129203757498414),(81,12617883694),(82,1482909),(86,3113061),(90,129205233991726),(91,129204562903086),(92,12684951709),(94,15772434478),(95,8523418179786486661166),(97,12148097178),(103,15772000413),(119,47),(150,1288047087694594062),(170,1117019716348993582),(172,106393737249296278226206736),(176,3948040130968699535377),(177,70730425570698803507068954),(201,14228750536),(203,12081004712),(206,981897974974726225),(210,127005875298350),(211,127004935774254),(212,97318121644078),(213,103915459821614),(234,1040455770146414638),(258,1121523315976249390),(296,8043708210992822616093),(308,12282388594),(433,1040451924539949206),(510,1728626),(569,43432789852177),(593,134154512908402),(609,413),(616,15705333875),(620,1450016),(629,136905641074802),(674,995408780903792754),(723,428),(744,96768433111086),(752,127008761389254),(776,3514655),(800,123159127916625),(844,15167873138),(863,3514715),(868,1121511768352768114),(896,53332488618016),(914,59378997002272),(945,1053962723153625202),(1008,96768164479022),(1184,3514721),(1230,103915862761628),(1252,8265123215508995563547),(1258,123159933321309),(1273,11141234737),(1358,86871082672158),(1443,136905641050262),(1480,1769670),(1519,15503917263),(1537,15503843483),(1561,124807925784691),(1628,12282380454),(1728,128656685768782),(1743,1711496515086417998),(1787,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2460996 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x174434c85270045 0x1400680070023 0xba003c4d90012 0x34004800700a2) (w 0xdc04580be800f 0x14003815509a2 0x241348cb88013 0x1e0028007034a)) (q (w 0x134400285e11721 0x260028335006e 0x37c00b400b8016 0x1c04128819d0872) (w 0xdc0ef802d0126 0x2400589d5001b 0x65c2fb80a500aa 0x1c01b84d1040a))) (q (q (w 0x260098059000a 0x300c006400b8086 0x2c028805513aa 0x1c00280090bee) (w 0x1c00485f70036 0x1ec04183628013 0x2e0048005010e 0x1edc3d681610e91)) (q (w 0x2da006ca9d0f5e 0x1782007c005001e 0x13440028bdf066a 0x40cb400f801e) (w 0x2e40304001819e 0x1400084d103aa 0x6007800b0012 0x26742e88c33086d)))) (q (q (q (w 0x2dc05a808300f6 0x5e0008009017a 0x1a405680031391 0x65c0d58033025a) (w 0x1ca42d386111b3e 0x18401d89d50986 0x1426881d50002 0x2c00780170012)) (q (w 0x42fb80068003 0x74000c0090186 0x1e0c24b8df68007 0x9405040098f5a) (w 0x169c308812d0066 0x17dc05e803b01b6 0x1c04031819c8017 0x36c2fb89d502c6))) (q (q (w 0x36c2d386bf0012 0xc02180510016 0x600980070002 0x14003833500dd) (w 0x1f8402d81188007 0x260d4802b03ba 0x1a14239894102b1 0x27cc39283031b02)) (q (w 0x24026800d0c82 0x10cc0c9809900e2 0x128c36485dd09d6 0x17dc2a283fd0666) (w 0x1c2a381a700de 0xc3b1837b000a 0x1dc04b803f05f6 0x1402c81970002))))) (q (q (w 0x272001c0010122 0x23c03c8081168e 0x260018001000e 0x12005c2fb00b9) (w 0x84405140058022 0xc028800b000a 0x5400980010012 0x3bc0338001000e)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h95 h96 h107 h123 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2460996 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4051,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1083 18),Z2117,Z3320⟩,⟨(R u73 (R u65 Z450 65) 73),(R u82 Z1325 82),(R Z2324 u111 111),Z3616⟩,⟨(R u73 Z663 73),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z2539 u81 81) u97 97),Z3828⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R u56 Z2875 56),Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4093,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1135,(R u98 Z2160 98),Z3447⟩,⟨(R (R Z536 u9 9) u43 43),(R (R Z1389 u95 95) u123 123),(R u62 Z2349 62),Z3670⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2623,Z3863⟩,⟨Z935,Z1962,(R (R Z2959 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨Z323,Z4130,Z323,Z323⟩,(R u32 Z1199 32),Z2240,Z3500⟩,⟨Z581,Z1414,(R u63 Z2392 63),Z3741⟩,⟨Z777,(R u34 Z1810 34),(R u56 Z2665 56),Z3885⟩,⟨(R u18 Z983 18),Z2016,Z3001,Z3985⟩⟩,⟨⟨⟨Z392,Z4155,Z392,Z392⟩,Z1268,Z2267,Z3572⟩,⟨Z628,Z1478,Z2474,Z3787⟩,⟨(R u32 Z794 32),Z1866,(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨Z1025,Z2055,(R u128 Z3114 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4057,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1103 82),(R u34 Z2128 34),Z3327⟩,⟨(R (R Z483 u2 2) u9 9),Z1337,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z703,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3944⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,Z1156,(R u107 Z2200 107),Z3460⟩,⟨Z544,(R (R Z1393 u95 95) u123 123),Z2359,Z3686⟩,⟨Z735,Z1765,(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨Z948,(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨Z346,Z4135,Z346,Z346⟩,Z1214,(R Z2247 u43 43),Z3521⟩,⟨Z606,Z1429,(R Z2404 u43 43),Z3756⟩,⟨Z781,(R u98 Z1826 98),(R Z2696 u120 120),Z3897⟩,⟨(R u82 Z997 82),(R u56 Z2021 56),(R Z3017 u126 126),Z4002⟩⟩,⟨⟨⟨Z402,Z4165,Z402,Z402⟩,(R u73 Z1277 73),Z2281,Z3578⟩,⟨Z638,(R (R Z1495 u95 95) u125 125),Z2479,Z3793⟩,⟨Z804,Z1875,Z2753,Z3922⟩,⟨Z1043,Z2070,(R Z3121 u123 123),Z4032⟩⟩⟩,⟨⟨⟨⟨Z158,Z4062,Z158,Z158⟩,(R u82 Z1113 82),(R u34 Z2137 34),Z3337⟩,⟨(R u73 Z492 73),Z1349,(R u62 Z2332 62),Z3639⟩,⟨Z715,(R u34 Z1719 34),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z2922,Z3951⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4109,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1179 u95 95) u119 119),(R (R u107 Z2218 107) u111 111),Z3467⟩,⟨(R u107 (R u73 Z551 73) 107),(R u32 Z1400 32),Z2370,Z3703⟩,⟨Z751,Z1778,(R (R Z2646 u119 119) u123 123),Z3877⟩,⟨(R (R Z964 u67 67) u81 81),Z1997,Z2969,Z3973⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4142,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1239,(R u107 Z2254 107),Z3538⟩,⟨Z613,(R Z1442 u96 96),Z2450,Z3762⟩,⟨(R u32 Z785 32),(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨(R u82 Z1007 82),(R u56 Z2030 56),Z3087,Z4013⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u18 Z1297 18),(R Z2299 u61 61),Z3591⟩,⟨Z647,Z1532,Z2488,Z3801⟩,⟨Z810,Z1886,(R u62 Z2761 62),Z3928⟩,⟨Z1053,(R u107 Z2093 107),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4085,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1120 82),(R u98 Z2152 98),Z3397⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u62 Z2341 62),Z3651⟩,⟨Z719,(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3859⟩,⟨Z917,(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨Z310,Z4125,Z310,Z310⟩,(R u32 Z1190 32),Z2223,Z3493⟩,⟨Z568,(R u32 Z1407 32),(R Z2380 u126 126),Z3733⟩,⟨(R (R Z773 u95 95) u111 111),Z1799,(R u56 Z2654 56),Z3881⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),(R u62 Z2978 62),Z3978⟩⟩,⟨⟨⟨Z380,Z4148,Z380,Z380⟩,(R Z1259 u9 9),(R u107 Z2258 107),Z3553⟩,⟨Z617,(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2459 u64 64),Z3773⟩,⟨(R u32 Z789 32),(R u98 Z1841 98),Z2732,Z3911⟩,⟨(R u82 Z1011 82),Z2042,(R (R Z3094 u59 59) u64 64),Z4022⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1311 u30 30),Z2309,Z3596⟩,⟨Z654,(R (R Z1550 u96 96) u126 126),Z2513,Z3809⟩,⟨Z818,(R (R Z1903 u69 69) u97 97),Z2789,Z3933⟩,⟨(R (R Z1072 u69 69) u81 81),(R u107 Z2102 107),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4053,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1088 18),(R u34 Z2119 34),Z3321⟩,⟨(R u73 (R u65 Z452 65) 73),(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨Z671,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2541,Z3829⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R u56 Z2878 56),Z3940⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3451⟩,⟨(R u73 Z539 73),(R (R Z1390 u95 95) u123 123),Z2351,Z3680⟩,⟨Z724,Z1746,Z2624,Z3864⟩,⟨Z937,Z1971,(R (R Z2960 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨Z334,Z4131,Z334,Z334⟩,(R u56 (R u32 Z1200 32) 56),Z2241,Z3506⟩,⟨Z584,Z1418,(R u63 Z2396 63),Z3745⟩,⟨Z778,(R u34 Z1811 34),Z2671,Z3886⟩,⟨(R u18 Z985 18),(R u56 Z2017 56),Z3007,Z3993⟩⟩,⟨⟨⟨Z398,Z4156,Z398,Z398⟩,(R u73 Z1271 73),Z2275,Z3574⟩,⟨Z632,Z1481,(R u128 Z2475 128),Z3789⟩,⟨Z795,Z1867,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨Z1032,(R Z2058 u120 120),(R u128 Z3115 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R u34 Z2131 34),Z3328⟩,⟨(R u73 Z486 73),Z1341,Z2329,Z3632⟩,⟨Z707,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3945⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,Z1158,(R u107 Z2205 107),Z3462⟩,⟨(R u107 Z545 107),Z1394,Z2362,Z3688⟩,⟨(R Z747 u31 31),(R Z1768 u43 43),(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨Z950,(R Z1984 u55 55),Z2965,Z3969⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4136,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1230 u96 96) u120 120),(R u107 Z2250 107),Z3524⟩,⟨Z610,Z1430,Z2435,Z3758⟩,⟨Z782,(R u98 Z1827 98),(R Z2699 u120 120),Z3900⟩,⟨(R u82 Z998 82),(R u56 Z2025 56),Z3071,Z4005⟩⟩,⟨⟨Z403,(R u73 Z1280 73),Z2285,Z3579⟩,⟨(R Z640 u9 9),(R (R Z1496 u95 95) u125 125),(R u128 Z2480 128),Z3794⟩,⟨Z805,Z1877,(R u62 (R u56 Z2755 56) 62),Z3923⟩,⟨Z1044,(R (R Z2086 u9 9) u43 43),(R u62 Z3194 62),Z4034⟩⟩⟩,⟨⟨⟨⟨Z184,Z4063,Z184,Z184⟩,(R u82 Z1114 82),(R u98 Z2145 98),Z3339⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2333,Z3641⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),Z2932,Z3952⟩⟩,⟨⟨⟨Z300,Z4111,Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3488⟩,⟨(R u107 (R u73 Z554 73) 107),(R u32 Z1401 32),(R Z2376 u126 126),Z3704⟩,⟨Z752,(R u107 Z1780 107),Z2647,Z3878⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),(R u62 Z2971 62),Z3974⟩⟩,⟨⟨⟨Z353,Z4143,Z353,Z353⟩,Z1242,(R u107 Z2255 107),Z3540⟩,⟨Z614,(R Z1446 u96 96),Z2453,Z3763⟩,⟨Z786,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R u82 Z1008 82),(R u56 Z2031 56),Z3091,Z4017⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u18 Z1302 18),(R Z2300 u61 61),Z3593⟩,⟨Z648,Z1534,Z2499,Z3803⟩,⟨Z812,Z1892,(R u62 Z2762 62),Z3930⟩,⟨Z1058,(R u107 (R u73 Z2094 73) 107),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4087,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1129,(R u98 Z2154 98),Z3417⟩,⟨Z517,Z1369,(R u62 Z2343 62),Z3663⟩,⟨Z720,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3860⟩,⟨Z922,(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,(R u56 (R u32 Z1191 32) 56),Z2235,Z3495⟩,⟨Z572,(R u32 Z1411 32),(R Z2381 u126 126),Z3735⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1800 34),Z2655,Z3882⟩,⟨(R u18 Z972 18),Z2011,Z2989,Z3979⟩⟩,⟨⟨⟨Z384,Z4149,Z384,Z384⟩,(R u73 Z1264 73),(R u107 Z2259 107),Z3559⟩,⟨Z618,(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2460 u64 64),Z3774⟩,⟨(R u32 Z791 32),Z1852,Z2736,Z3912⟩,⟨(R u82 Z1012 82),Z2044,(R (R Z3096 u59 59) u64 64),Z4024⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1316 82),Z2311,Z3613⟩,⟨(R u73 Z656 73),(R (R Z1552 u96 96) u126 126),Z2525,Z3823⟩,⟨Z821,(R (R Z1904 u69 69) u97 97),(R (R Z2801 u120 120) u126 126),Z3934⟩,⟨(R (R Z1074 u69 69) u81 81),(R u107 (R u73 Z2103 73) 107),Z3317,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4055,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u18 Z1089 18),(R u34 Z2122 34),Z3323⟩,⟨(R u73 Z455 73),(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R Z694 u30 30),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4099,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1153 u31 31) u55 55),Z2166,Z3456⟩,⟨(R u73 Z541 73),(R Z1391 u123 123),Z2356,Z3682⟩,⟨Z725,Z1752,Z2630,Z3866⟩,⟨Z938,(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨Z335,Z4133,Z335,Z335⟩,(R u56 (R u32 Z1202 32) 56),Z2242,Z3510⟩,⟨Z594,Z1423,(R u63 Z2398 63),Z3749⟩,⟨Z779,(R u34 Z1813 34),Z2681,Z3895⟩,⟨(R u18 Z986 18),(R u56 Z2019 56),(R Z3013 u126 126),Z3997⟩⟩,⟨⟨⟨Z400,Z4159,Z400,Z400⟩,(R u73 Z1273 73),Z2276,Z3575⟩,⟨Z633,Z1490,(R u128 Z2477 128),Z3791⟩,⟨(R u32 Z796 32),Z1868,(R Z2751 u125 125),Z3919⟩,⟨Z1037,(R Z2060 u120 120),(R u128 Z3116 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),(R u34 Z2132 34),Z3333⟩,⟨(R u73 Z488 73),Z1343,Z2330,Z3633⟩,⟨Z709,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z2912,Z3947⟩⟩,⟨⟨⟨Z289,Z4107,Z289,Z289⟩,Z1167,(R u107 Z2211 107),Z3464⟩,⟨(R u107 Z548 107),(R u32 Z1395 32),Z2364,Z3697⟩,⟨(R Z748 u31 31),(R Z1770 u43 43),(R Z2644 u123 123),Z3875⟩,⟨Z952,Z1985,(R u62 Z2966 62),Z3971⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4138,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1235,(R u107 Z2252 107),Z3525⟩,⟨Z611,Z1436,Z2440,Z3759⟩,⟨(R u32 Z783 32),(R u98 Z1828 98),Z2700,Z3901⟩,⟨(R u82 Z999 82),(R u56 Z2027 56),Z3085,Z4007⟩⟩,⟨⟨Z404,Z1288,Z2294,Z3582⟩,⟨(R Z643 u9 9),(R (R Z1497 u95 95) u125 125),(R u128 Z2481 128),Z3799⟩,⟨Z807,Z1880,(R u56 Z2756 56),Z3924⟩,⟨Z1046,(R (R Z2088 u9 9) u43 43),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨Z185,Z4079,Z185,Z185⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3341⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),(R u62 Z2335 62),Z3642⟩,⟨Z717,(R u98 Z1735 98),Z2594,Z3854⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z307,Z4112,Z307,Z307⟩,(R (R Z1181 u95 95) u119 119),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3489⟩,⟨(R u107 Z557 107),Z1404,(R Z2378 u126 126),Z3706⟩,⟨Z755,(R u107 Z1789 107),(R u56 Z2652 56),Z3879⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),(R u62 Z2972 62),Z3975⟩⟩,⟨⟨⟨Z377,Z4144,Z377,Z377⟩,Z1248,(R u107 Z2256 107),Z3542⟩,⟨Z615,Z1447,(R Z2456 u64 64),Z3764⟩,⟨(R u32 Z787 32),(R u98 Z1838 98),(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨(R u82 Z1009 82),Z2039,(R (R Z3092 u59 59) u64 64),Z4018⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u18 Z1303 18),(R Z2302 u61 61),Z3594⟩,⟨(R u73 Z650 73),(R (R Z1548 u96 96) u126 126),Z2511,Z3805⟩,⟨Z814,(R (R Z1900 u69 69) u97 97),(R u62 (R u56 Z2767 56) 62),Z3931⟩,⟨Z1064,Z2096,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4088,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1130,(R u98 Z2157 98),Z3424⟩,⟨Z518,Z1375,(R u62 Z2345 62),Z3665⟩,⟨Z721,(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3861⟩,⟨Z926,Z1955,Z2946,Z3958⟩⟩,⟨⟨⟨Z318,Z4127,Z318,Z318⟩,(R u56 Z1192 56),Z2236,Z3496⟩,⟨Z575,(R u32 Z1412 32),(R u63 Z2385 63),Z3738⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1801 34),Z2656,Z3883⟩,⟨(R u18 Z974 18),Z2013,Z2994,Z3981⟩⟩,⟨⟨⟨Z385,Z4150,Z385,Z385⟩,Z1265,Z2262,Z3564⟩,⟨Z621,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2461 u64 64),Z3784⟩,⟨Z792,Z1854,Z2745,Z3913⟩,⟨Z1021,Z2046,(R u128 Z3109 128),Z4025⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1319 82),Z2320,Z3614⟩,⟨(R u73 Z657 73),(R u32 Z1623 32),(R (R Z2537 u81 81) u97 97),Z3826⟩,⟨(R Z826 u96 96),Z1905,(R (R Z2805 u120 120) u126 126),Z3935⟩,⟨Z1076,(R u107 (R u73 Z2106 73) 107),Z3318,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1095 18),(R u34 Z2125 34),Z3325⟩,⟨Z471,(R u82 Z1332 82),(R Z2327 u125 125),Z3619⟩,⟨(R Z695 u30 30),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3943⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4104,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1154 u31 31) u55 55),(R u107 Z2198 107),Z3458⟩,⟨(R u107 (R u73 Z542 73) 107),(R (R Z1392 u95 95) u123 123),Z2357,Z3684⟩,⟨Z729,Z1756,Z2636,Z3868⟩,⟨Z941,(R Z1982 u55 55),(R Z2962 u123 123),Z3965⟩⟩,⟨⟨⟨Z336,Z4134,Z336,Z336⟩,Z1211,Z2243,Z3517⟩,⟨Z604,Z1424,(R u63 Z2402 63),Z3752⟩,⟨(R u32 Z780 32),(R u34 Z1815 34),Z2682,Z3896⟩,⟨Z995,Z2020,(R Z3016 u126 126),Z3999⟩⟩,⟨⟨⟨Z401,Z4160,Z401,Z401⟩,Z1274,Z2277,Z3577⟩,⟨Z634,(R Z1494 u95 95),(R u128 Z2478 128),Z3792⟩,⟨(R u32 Z797 32),Z1872,(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨Z1038,Z2064,Z3117,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3335⟩,⟨(R u73 Z489 73),Z1344,Z2331,Z3635⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z2921,Z3949⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4108,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1177 u95 95) u119 119),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3465⟩,⟨(R u73 Z550 73),(R u32 Z1399 32),Z2368,Z3699⟩,⟨(R Z749 u31 31),(R u107 Z1777 107),(R (R Z2645 u119 119) u123 123),Z3876⟩,⟨Z961,Z1991,Z2968,Z3972⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4139,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1236,(R u107 Z2253 107),Z3536⟩,⟨Z612,Z1440,Z2446,Z3760⟩,⟨Z784,(R u98 Z1829 98),Z2719,Z3902⟩,⟨(R u82 Z1000 82),(R u56 Z2028 56),Z3086,Z4011⟩⟩,⟨⟨Z405,(R u18 Z1290 18),(R Z2297 u61 61),Z3589⟩,⟨(R u73 Z645 73),(R (R Z1499 u95 95) u125 125),(R Z2483 u111 111),Z3800⟩,⟨Z808,Z1881,(R u56 Z2757 56),Z3926⟩,⟨Z1051,(R u107 Z2091 107),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4083,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1119 82),(R u98 Z2151 98),Z3385⟩,⟨(R Z511 u66 66),(R (R Z1366 u31 31) u59 59),(R u62 Z2339 62),Z3644⟩,⟨Z718,(R u98 Z1736 98),Z2598,Z3858⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨Z309,Z4124,Z309,Z309⟩,Z1182,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3491⟩,⟨Z565,(R u32 Z1406 32),(R Z2379 u126 126),Z3726⟩,⟨(R Z772 u111 111),(R (R Z1795 u67 67) u97 97),(R u56 Z2653 56),Z3880⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),(R u62 Z2977 62),Z3976⟩⟩,⟨⟨⟨Z378,Z4147,Z378,Z378⟩,(R Z1256 u9 9),(R u107 Z2257 107),Z3543⟩,⟨Z616,Z1464,(R Z2458 u64 64),Z3765⟩,⟨Z788,(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3909⟩,⟨(R u82 Z1010 82),Z2041,(R (R Z3093 u59 59) u64 64),Z4020⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u18 Z1308 18),Z2307,Z3595⟩,⟨(R u73 Z651 73),(R (R Z1549 u96 96) u126 126),Z2512,Z3806⟩,⟨Z816,(R (R Z1901 u69 69) u97 97),(R u62 (R u56 Z2768 56) 62),Z3932⟩,⟨(R (R Z1070 u69 69) u81 81),(R u73 Z2097 73),(R u128 (R u127 Z3296 127) 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4091,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1132,(R u98 Z2158 98),Z3445⟩,⟨Z529,(R Z1388 u95 95),(R u62 Z2348 62),Z3668⟩,⟨Z722,(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3862⟩,⟨Z934,Z1958,Z2958,Z3959⟩⟩,⟨⟨⟨Z320,Z4128,Z320,Z320⟩,(R u56 (R u32 Z1197 32) 56),Z2239,Z3498⟩,⟨Z578,(R u32 Z1413 32),(R u63 Z2390 63),Z3739⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1802 34),(R u56 Z2664 56),Z3884⟩,⟨(R u18 Z981 18),(R u56 Z2014 56),Z2995,Z3983⟩⟩,⟨⟨⟨Z386,Z4153,Z386,Z386⟩,(R u73 Z1267 73),Z2265,Z3570⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),(R u128 Z2473 128),Z3786⟩,⟨(R u32 Z793 32),Z1855,(R (R Z2747 u119 119) u125 125),Z3915⟩,⟨Z1023,Z2052,(R u128 Z3110 128),Z4026⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z660,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z2538 u81 81) u97 97),Z3827⟩,⟨(R Z829 u96 96),(R u34 Z1906 34),(R u56 Z2872 56),Z3937⟩,⟨(R u18 Z1077 18),(R u73 Z2109 73),Z3319,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
