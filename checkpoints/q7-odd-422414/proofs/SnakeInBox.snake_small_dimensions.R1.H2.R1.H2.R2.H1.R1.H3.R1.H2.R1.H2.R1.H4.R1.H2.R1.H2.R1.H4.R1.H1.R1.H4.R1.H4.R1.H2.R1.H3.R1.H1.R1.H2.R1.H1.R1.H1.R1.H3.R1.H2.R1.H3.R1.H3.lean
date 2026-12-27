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
private def s2565266 : Store4 := (node (node (node (node (node (lf 548875) (lf 1515577) (lf 1612345848116297766) (lf 128653061865496)) (node (lf 1237015) (lf 58829174317131) (lf 8121131093) (lf 128655075131446)) (node (lf 6509830161) (lf 16309199059) (lf 3522863) (lf 6509830161)) (node (lf 129205167055019) (lf 990912328639266970) (lf 3408241) (lf 129205167055019))) (node (node (lf 5033385995) (lf 102816351084699) (lf 8121032745) (lf 16241623154)) (node (lf 84628054252200188107210760) (lf 7315628109) (lf 16711884985) (lf 827459)) (node (lf 811043) (lf 14832836821) (lf 3195205) (lf 811043)) (node (lf 1360112928808026126) (lf 123709890928797) (lf 3449251) (lf 1360112928808026126))) (node (node (lf 81605370723237347941498886) (lf 1876169) (lf 129758144512170) (lf 11677319203)) (node (lf 120409073885339) (lf 114912858267791) (lf 3285391) (lf 15369715802)) (node (lf 88858040197222780681601030) (lf 53332287332377) (lf 3359067) (lf 88858040197222780681601030)) (node (lf 97318457409704) (lf 12986944728738600517712) (lf 3473791) (lf 97318457409704))) (node (node (lf 7674638256168252833928) (lf 5973286983) (lf 1990771) (lf 119858445107246)) (node (lf 10551960966121102950414) (lf 5436448785) (lf 3522847) (lf 16242221170)) (node (lf 12416524455) (lf 123709622395033) (lf 3359079) (lf 12416524455)) (node (lf 31339772796967) (lf 106994141352965631956762658) (lf 128652524994576) (lf 31339772796967)))) (node (node (node (lf 2617368583) (lf 66524279136297) (lf 127008828350631) (lf 1277987)) (node (lf 12282175639) (lf 58829979607051) (lf 1103514964915290292) (lf 13825949774)) (node (lf 88521357598865) (lf 16309248211) (lf 3359031) (lf 88521357598865)) (node (lf 11879686315) (lf 1810525) (lf 3506545) (lf 11879686315))) (node (node (lf 112161730035853) (lf 12550750362) (lf 1049465172316979368) (lf 100066161770526)) (node (lf 7969714099905612644488) (lf 13758980237) (lf 958573) (lf 16241279043)) (node (lf 1876137) (lf 16443416725) (lf 3293511) (lf 1876137)) (node (lf 96768768655502) (lf 1008927827197264028) (lf 3187075) (lf 96768768655502))) (node (node (lf 113811198828687) (lf 1630279) (lf 893035) (lf 13825064995)) (node (lf 14698373275) (lf 114363102478478) (lf 3449251) (lf 136354072559706)) (node (lf 127005875364007) (lf 66526963769369) (lf 3490139) (lf 127005875364007)) (node (lf 12282405043) (lf 15101305049) (lf 10470162448) (lf 12282405043))) (node (node (lf 1728661) (lf 7047159881) (lf 1666395090623021106) (lf 126455514972206)) (node (lf 720663361889681550) (lf 114912858316945) (lf 3326245) (lf 133056342933606)) (node (lf 11879653513) (lf 51133398278219) (lf 3506535) (lf 11879653513)) (node (lf 1396146674501828646) (lf 133056612303075) (lf 86871619387416) (lf 1396146674501828646)))) (node (node (node (lf 4765048839) (lf 8120639513) (lf 127558852591782) (lf 1278019)) (node (lf 12282175639) (lf 129207314800843) (lf 66527500640313) (lf 1876154)) (node (lf 123705863938201) (lf 1744981) (lf 3522871) (lf 123705863938201)) (node (lf 1433647) (lf 6241869909) (lf 3424627) (lf 1433647))) (node (node (lf 25840603766799) (lf 175925618933792) (lf 1630362445917470794) (lf 119857371365406)) (node (lf 1269787) (lf 15906480269) (lf 2040033) (lf 13825253454)) (node (lf 125356406571176) (lf 14161600663) (lf 3457359) (lf 125356406571176)) (node (lf 3288719401) (lf 6510338079) (lf 3416479) (lf 3288719401))) (node (node (lf 44532435656719) (lf 12027736542807803314182) (lf 130307430383788) (lf 15435874339)) (node (lf 990879889489084564) (lf 53331750412365) (lf 3383707) (lf 128657893703776)) (node (lf 126456052433063) (lf 14564368537) (lf 3440993) (lf 126456052433063)) (node (lf 12550856883) (lf 15101272273) (lf 12483428368) (lf 12550856883))) (node (node (lf 1466523) (lf 13490512009) (lf 134156727894194) (lf 12483739702)) (node (lf 87421510402190) (lf 123709085556881) (lf 3162411) (lf 136355683172466)) (node (lf 15637749897) (lf 12765570287955625000986) (lf 3359083) (lf 15637749897)) (node (lf 101717107859607) (lf 893029) (lf 12483493912) (lf 101717107859607)))) (node (node (node (lf 109962438312073) (lf 136901614297241) (lf 7047274569) (lf 1278053)) (node (lf 12282224791) (lf 1679437) (lf 1693419987324829752) (lf 16644522104)) (node (lf 1008894837687255184) (lf 14564368595) (lf 3506497) (lf 1008894837687255184)) (node (lf 25841409253391) (lf 123709890977997) (lf 3252619) (lf 25841409253391))) (node (node (lf 43432789794827) (lf 811075) (lf 130307900334283) (lf 126454441230366)) (node (lf 102815008792731) (lf 12322848423588720623630) (lf 3195139) (lf 133054732320846)) (node (lf 56628540153895) (lf 14497136790) (lf 3195219) (lf 56628540153895)) (node (lf 401449) (lf 12913153249393756454942) (lf 3359103) (lf 401449))) (node (node (lf 114908697043081) (lf 15503843527) (lf 202317388120144) (lf 100067235512366)) (node (lf 1302559) (lf 6510223439) (lf 3244315) (lf 15436914790)) (node (lf 3288670217) (lf 16711885001) (lf 3539297) (lf 3288670217)) (node (lf 12416622771) (lf 1013430876934635680) (lf 123154966773776) (lf 12416622771))) (node (node (lf 10537345173) (lf 15638143177) (lf 2007157) (lf 123157516910646)) (node (lf 2214846481) (lf 63228026200147) (lf 3408175) (lf 2214846481)) (node (lf 1342130965958639626) (lf 121510733439131) (lf 3506539) (lf 1342130965958639626)) (node (lf 101167352135830) (lf 1941733) (lf 123155503644696) (lf 101167352135830))))) (node (node (node (node (lf 1161964990027087878) (lf 3825655849) (lf 1612345848116068390) (lf 133051108442136)) (node (lf 30238650343447) (lf 58829979623499) (lf 13724918087124272316500) (lf 133053121708086)) (node (lf 88521357631641) (lf 1745107) (lf 3162419) (lf 88521357631641)) (node (lf 102266259734699) (lf 120960977617050) (lf 3441009) (lf 102266259734699))) (node (node (lf 5033517067) (lf 102816283967642) (lf 108807751456828358694338600) (lf 16644276344)) (node (lf 101715094462613) (lf 14027432139) (lf 136904835801273) (lf 1876035)) (node (lf 160535408869410) (lf 16443449557) (lf 3293509) (lf 160535408869410)) (node (lf 96218744414351) (lf 123709890863261) (lf 3473785) (lf 96218744414351))) (node (node (lf 96217938927759) (lf 1745101) (lf 129758144315562) (lf 12214255651)) (node (lf 12550660251) (lf 113813078204559) (lf 3293443) (lf 126458467762266)) (node (lf 88859811084653856798556166) (lf 66526426865689) (lf 3391835) (lf 88859811084653856798556166)) (node (lf 1466419) (lf 12986944728738600517664) (lf 3506559) (lf 1466419))) (node (node (lf 1237141) (lf 7047028807) (lf 1666395641519816786) (lf 123156980039726)) (node (lf 88521357615255) (lf 6510223433) (lf 3178789) (lf 16643981413)) (node (lf 11342766217) (lf 9150593986187708924056) (lf 3408231) (lf 11342766217)) (node (lf 31339772796951) (lf 133606435250403) (lf 133050571571216) (lf 31339772796951)))) (node (node (node (lf 4764852231) (lf 66524279136281) (lf 127558852821190) (lf 11678220334)) (node (lf 1253527) (lf 120410416455883) (lf 1117027413064843444) (lf 14631256154)) (node (lf 123705863954585) (lf 1794259) (lf 3408183) (lf 123705863954585)) (node (lf 15906218155) (lf 53332555817045) (lf 3539313) (lf 15906218155))) (node (node (lf 1171471) (lf 102816283967642) (lf 1117020815994978472) (lf 12483543070)) (node (lf 7969822190145161576596) (lf 14832771277) (lf 893021) (lf 16643981379)) (node (lf 1482925) (lf 14564352199) (lf 3342663) (lf 1482925)) (node (lf 96218677297294) (lf 995415378645057692) (lf 3219847) (lf 96218677297294))) (node (node (lf 95668115996815) (lf 56630151028807) (lf 7315742797) (lf 14630469667)) (node (lf 121506572181645) (lf 114363102445710) (lf 3482023) (lf 15033213024)) (node (lf 100067236446375) (lf 12691900403601361141784) (lf 3211615) (lf 100067236446375)) (node (lf 12550840499) (lf 123709890961569) (lf 86871082516496) (lf 12550840499))) (node (node (lf 1269911) (lf 14027399367) (lf 134706483716307) (lf 128654538260526)) (node (lf 87971601793174) (lf 123709085573321) (lf 3162407) (lf 136354877866086)) (node (lf 15637815465) (lf 51133398212635) (lf 3539303) (lf 15637815465)) (node (lf 1396146674501828630) (lf 1876069) (lf 10200834072) (lf 1396146674501828630)))) (node (node (node (lf 92919001391241) (lf 66524279021593) (lf 127008761233574) (lf 13825704014)) (node (lf 12282224791) (lf 119860593524939) (lf 1693419988130267224) (lf 15436562534)) (node (lf 123705863938193) (lf 5973385299) (lf 3350935) (lf 123705863938193)) (node (lf 26941189349415) (lf 6510321749) (lf 3277173) (lf 26941189349415))) (node (node (lf 43432789811215) (lf 581699) (lf 1630362445917470762) (lf 123155906297886)) (node (lf 50029859659787) (lf 1695823) (lf 2031840) (lf 15369617486)) (node (lf 1368103) (lf 14497235142) (lf 3490127) (lf 1368103)) (node (lf 3288719377) (lf 6376087631) (lf 3441021) (lf 3288719377))) (node (node (lf 79724190736521) (lf 13893181639) (lf 7315726385) (lf 15704342563)) (node (lf 990879889489084556) (lf 5436465229) (lf 3244303) (lf 133055940280416)) (node (lf 1384489) (lf 15101272265) (lf 3473761) (lf 1384489)) (node (lf 133603213631667) (lf 123709622460577) (lf 9664225296) (lf 133603213631667))) (node (node (lf 1728667) (lf 14564335817) (lf 134156727763122) (lf 12214362166)) (node (lf 1318945) (lf 123709085524113) (lf 3309867) (lf 1318945)) (node (lf 1400875) (lf 12765570287955624935450) (lf 3391851) (lf 1400875)) (node (lf 100617327796375) (lf 958565) (lf 10201096216) (lf 100617327796375)))) (node (node (node (lf 1812062219) (lf 136901614280857) (lf 7047274537) (lf 1876124)) (node (lf 48930482233367) (lf 5436448843) (lf 16712114393) (lf 13825065027)) (node (lf 319523) (lf 14832804051) (lf 3522881) (lf 319523)) (node (lf 1360113478899417126) (lf 123709890977949) (lf 3375481) (lf 1360113478899417126))) (node (node (lf 25840603750407) (lf 11953940565911115726914) (lf 130307900137643) (lf 128653464518686)) (node (lf 120407194837147) (lf 12322848423588720590862) (lf 3219847) (lf 136353267253326)) (node (lf 56628540203047) (lf 14094483606) (lf 3277139) (lf 56628540203047)) (node (lf 401425) (lf 1843297) (lf 3383707) (lf 401425))) (node (node (lf 7674566190327676371080) (lf 126457663258823) (lf 202317388120112) (lf 12483674158)) (node (lf 17044242358287) (lf 53331750412305) (lf 3359007) (lf 15704342629)) (node (lf 7046832169) (lf 14564270233) (lf 3162467) (lf 7046832169)) (node (lf 16443154611) (lf 1859683) (lf 9664503824) (lf 16443154611))) (node (node (lf 14295441557) (lf 15638012041) (lf 8121131123) (lf 12214640694)) (node (lf 6509830175) (lf 1522266157712302146) (lf 3440943) (lf 6509830175)) (node (lf 102816082665643) (lf 121510733373595) (lf 3539307) (lf 102816082665643)) (node (lf 828762948696850582) (lf 2007269) (lf 10201374744) (lf 828762948696850582))))) (node (node (node (node (lf 1006706695) (lf 3825655833) (lf 1612345298024710182) (lf 136349643374616)) (node (lf 30238650327047) (lf 58829979639883) (lf 136905641320661) (lf 136351656640566)) (node (lf 88521357631633) (lf 133605361361107) (lf 3277107) (lf 88521357631633)) (node (lf 128654538801323) (lf 120960977551514) (lf 3457393) (lf 128654538801323))) (node (node (lf 95118293082253) (lf 12550815914) (lf 136904835915977) (lf 10603487262)) (node (lf 119307280490633) (lf 14832738507) (lf 1121530463204868280) (lf 15435874371)) (node (lf 1417385) (lf 16443482325) (lf 3342661) (lf 1417385)) (node (lf 96768768688294) (lf 1008927827197329612) (lf 3506553) (lf 96768768688294))) (node (node (lf 113810124972175) (lf 1876173) (lf 129207784521898) (lf 1523747)) (node (lf 14698143899) (lf 114363102478534) (lf 3326211) (lf 128657491050586)) (node (lf 100617059377319) (lf 66526963769417) (lf 3440987) (lf 100617059377319)) (node (lf 168228903346210) (lf 12986944728738600452128) (lf 3539327) (lf 168228903346210))) (node (node (lf 1269909) (lf 5973352521) (lf 1666395641519816754) (lf 11677769774)) (node (lf 88521357615247) (lf 6510223377) (lf 3260709) (lf 16644874360)) (node (lf 15637749927) (lf 1794139) (lf 3424615) (lf 15637749927)) (node (lf 31339772698647) (lf 128658297356515) (lf 136349106503696) (lf 31339772698647)))) (node (node (node (lf 2617434119) (lf 3825541145) (lf 127558852821158) (lf 12215091254)) (node (lf 100615985504407) (lf 129206509478091) (lf 2039929) (lf 15033909344)) (node (lf 123705863954577) (lf 1990867) (lf 3424567) (lf 123705863954577)) (node (lf 11879686285) (lf 53332555817037) (lf 3359091) (lf 11879686285))) (node (node (lf 17043571204107) (lf 466993) (lf 1925227) (lf 10603749406)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 208914994790492) (lf 119860592590926)) (node (lf 1876141) (lf 14564352151) (lf 3359055) (lf 1876141)) (node (lf 1450033) (lf 6510338139) (lf 3375485) (lf 1450033))) (node (node (lf 113261375783055) (lf 56630151012359) (lf 893005) (lf 15033172003)) (node (lf 720662262378037388) (lf 113813011087502) (lf 3514795) (lf 15369764960)) (node (lf 126455515512999) (lf 15101272277) (lf 3318163) (lf 126455515512999)) (node (lf 133603213615283) (lf 15101305041) (lf 95667175669776) (lf 133603213615283))) (node (node (lf 1466519) (lf 14564270279) (lf 133605898215603) (lf 133052584837166)) (node (lf 87971601793166) (lf 114912858284177) (lf 3309863) (lf 133056611369066)) (node (lf 12416524425) (lf 50033349713947) (lf 3309929) (lf 12416524425)) (node (lf 1396146674501730326) (lf 827491) (lf 95667712540696) (lf 1396146674501730326)))) (node (node (node (lf 110511187435657) (lf 136901614297269) (lf 1908841) (lf 14631010394)) (node (lf 1302679) (lf 128656686547147) (lf 1693419988130267192) (lf 15704997994)) (node (lf 123705863905425) (lf 6241853525) (lf 3375425) (lf 123705863905425)) (node (lf 26941189349391) (lf 6510321741) (lf 3309941) (lf 26941189349391))) (node (node (lf 43433863553039) (lf 614467) (lf 1630362445917274154) (lf 10604027934)) (node (lf 155037179535370) (lf 43435743043599) (lf 3162371) (lf 126457662455886)) (node (lf 30239724216359) (lf 118761350283414) (lf 3539279) (lf 30239724216359)) (node (lf 401455) (lf 6376087583) (lf 3473789) (lf 401455))) (node (node (lf 97316511015049) (lf 127007486189767) (lf 7315529777) (lf 16241279011)) (node (lf 990878240020267148) (lf 53331750412361) (lf 3490073) (lf 136354475212896)) (node (lf 3825541159) (lf 16711950553) (lf 3490145) (lf 3825541159)) (node (lf 16308953267) (lf 15101272225) (lf 113259361976336) (lf 16308953267))) (node (node (lf 1728691) (lf 15638077641) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 2214846489) (lf 1008921229322191048) (lf 3326251) (lf 2214846489)) (node (lf 58827026554891) (lf 12765570287405265141786) (lf 3441003) (lf 58827026554891)) (node (lf 828762948696850582) (lf 1876195) (lf 113259898847256) (lf 828762948696850582)))) (node (node (node (lf 2885804043) (lf 136901614182553) (lf 66527500754985) (lf 15436316774)) (node (lf 48932092846103) (lf 6241755211) (lf 16712114361) (lf 14630469699)) (node (lf 352291) (lf 16443416787) (lf 3547567) (lf 352291)) (node (lf 1360113478899417102) (lf 121510733455517) (lf 3408249) (lf 1360113478899417102))) (node (node (lf 43432789794823) (lf 1679561) (lf 129207851638955) (lf 133051511095326)) (node (lf 12550643867) (lf 12322848423038629232654) (lf 3227907) (lf 123159932829786)) (node (lf 56628003266567) (lf 1777753) (lf 3342675) (lf 56628003266567)) (node (lf 97318524526737) (lf 53332555800657) (lf 3408255) (lf 97318524526737))) (node (node (lf 7674638256168252850316) (lf 1646665) (lf 202317387923504) (lf 11677491246)) (node (lf 10551960966121102983190) (lf 5436465169) (lf 3473695) (lf 15705350250)) (node (lf 7046897705) (lf 16711884953) (lf 3309923) (lf 7046897705)) (node (lf 16443187381) (lf 63229100089443) (lf 15369109520) (lf 16443187381))) (node (node (lf 99516339658901) (lf 1663051) (lf 66528306159701) (lf 15369420854)) (node (lf 2214797329) (lf 1522279351851835458) (lf 3457327) (lf 2214797329)) (node (lf 129204361732267) (lf 120410684874907) (lf 3285391) (lf 129204361732267)) (node (lf 101167352037526) (lf 1892455) (lf 15369175064) (lf 101167352037526))))) (node (node (node (node (lf 1543626759) (lf 8120639543) (lf 128108608643239) (lf 10604478494)) (node (lf 10671562903) (lf 50033081278475) (lf 136905641320629) (lf 1523779)) (node (lf 123705863954589) (lf 14698586323) (lf 3309875) (lf 123705863954589)) (node (lf 128655344107691) (lf 120410617757850) (lf 3482023) (lf 128655344107691))) (node (node (lf 112710479126669) (lf 12550815898) (lf 136904835915945) (lf 95668115193886)) (node (lf 6789122479188201341064) (lf 15906480331) (lf 7852630109) (lf 15704342595)) (node (lf 1482921) (lf 14832803989) (lf 3211591) (lf 1482921)) (node (lf 96768768688270) (lf 1008927827197329564) (lf 3539321) (lf 96768768688270))) (node (node (lf 113811198713999) (lf 125358554317000) (lf 1941613) (lf 548899)) (node (lf 120409073901723) (lf 936862535504150670) (lf 3350935) (lf 133055537627226)) (node (lf 127005338443943) (lf 53332287234073) (lf 3473755) (lf 127005338443943)) (node (lf 168232929878050) (lf 12986944728738332016672) (lf 83572547584016) (lf 168232929878050))) (node (node (lf 1466517) (lf 7047094345) (lf 1666395641519685682) (lf 15369355310)) (node (lf 88521357582479) (lf 123709085573325) (lf 3309861) (lf 128658296356966)) (node (lf 12416589993) (lf 52233044189259) (lf 3457383) (lf 12416589993)) (node (lf 30239992635415) (lf 133056343867619) (lf 10470227992) (lf 30239992635415)))) (node (node (node (lf 4764917767) (lf 8120639529) (lf 1044962122311188646) (lf 1523868)) (node (lf 10671562903) (lf 129207314784459) (lf 66528306077785) (lf 1523813)) (node (lf 88521223381137) (lf 16309248211) (lf 3473719) (lf 88521223381137)) (node (lf 15906250925) (lf 6510321755) (lf 3391859) (lf 15906250925))) (node (node (lf 43431850270727) (lf 401441) (lf 59930564976683) (lf 113260301500446)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 3129438) (lf 123159127523406)) (node (lf 1876149) (lf 14564253847) (lf 3408207) (lf 1876149)) (node (lf 3288719401) (lf 6510338127) (lf 3391869) (lf 3288719401))) (node (node (lf 1187857) (lf 12027628456416746422278) (lf 130307900154029) (lf 1876003)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3547567) (lf 126458870415456)) (node (lf 126456052383911) (lf 16711885013) (lf 3375457) (lf 126456052383911)) (node (lf 16308936883) (lf 15101304993) (lf 100065222246416) (lf 16308936883))) (node (node (lf 1728663) (lf 15638012103) (lf 134156727894226) (lf 136351119769646)) (node (lf 87971601760398) (lf 123709085573265) (lf 3326247) (lf 136355146301546)) (node (lf 15637881001) (lf 12765570287955625001034) (lf 3342697) (lf 15637881001)) (node (lf 1396146124410372118) (lf 860261) (lf 100065759117336) (lf 1396146124410372118)))) (node (node (node (lf 109962438246537) (lf 136901614297257) (lf 8121032807) (lf 15033663584)) (node (lf 1499287) (lf 128657491853515) (lf 1693419988130136120) (lf 16241868914)) (node (lf 1008894837821505688) (lf 7852466261) (lf 3473729) (lf 1008894837821505688)) (node (lf 26941189316623) (lf 123709890978005) (lf 3342709) (lf 26941189316623))) (node (node (lf 25840603750411) (lf 680003) (lf 1630361895557480490) (lf 15369224222)) (node (lf 10671595675) (lf 12322848423588720623686) (lf 3187075) (lf 128656685744206)) (node (lf 56628003282983) (lf 14497235094) (lf 3162451) (lf 56628003282983)) (node (lf 3288719377) (lf 6375989279) (lf 3539325) (lf 3288719377))) (node (node (lf 114908697059465) (lf 15503794375) (lf 7047094321) (lf 16643981347)) (node (lf 990879889489035404) (lf 5436465225) (lf 3522841) (lf 15435874405)) (node (lf 3825606697) (lf 15101272217) (lf 3514795) (lf 3825606697)) (node (lf 16308986035) (lf 15101206689) (lf 119856431841296) (lf 16308986035))) (node (node (lf 945853788618670228) (lf 14027399305) (lf 133605831098546) (lf 119858981978166)) (node (lf 53328528793625) (lf 1728595) (lf 3359023) (lf 53328528793625)) (node (lf 1342097980609806346) (lf 121510733439179) (lf 3457387) (lf 1342097980609806346)) (node (lf 101167352135846) (lf 1908965) (lf 119856968712216) (lf 101167352135846)))) (node (node (node (lf 2885902347) (lf 1116994424628740264) (lf 8121032777) (lf 15704752234)) (node (lf 48932092911641) (lf 7315529805) (lf 16712016089) (lf 15033172035)) (node (lf 417827) (lf 14295916693) (lf 3178821) (lf 417827)) (node (lf 1360113478899384334) (lf 121510733389981) (lf 3424633) (lf 1360113478899384334))) (node (node (lf 43433863667727) (lf 1745097) (lf 129758144512202) (lf 136350046027806)) (node (lf 14698127515) (lf 114912858300615) (lf 3260675) (lf 14630559834)) (node (lf 56628540137479) (lf 66526963769429) (lf 3211609) (lf 56628540137479)) (node (lf 97318524493969) (lf 53332287299617) (lf 3441023) (lf 97318524493969))) (node (node (lf 7674638256168252850312) (lf 5436416071) (lf 202317119488048) (lf 113261375242286)) (node (lf 10551960966121102983182) (lf 6510223437) (lf 3490079) (lf 16241279077)) (node (lf 11879653543) (lf 123709622493337) (lf 3342691) (lf 11879653543)) (node (lf 1499191) (lf 106993846205060452603936802) (lf 126453501706256) (lf 1499191))) (node (node (lf 117108525703317) (lf 50033081294923) (lf 7852679253) (lf 126456051843126)) (node (lf 6509830169) (lf 14698586323) (lf 3506479) (lf 6509830169)) (node (lf 129205167038635) (lf 120960977617098) (lf 3375473) (lf 129205167038635)) (node (lf 100617260679318) (lf 1612345848116297798) (lf 126454038577176) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1732379c3090665 0xada37ac1bb036a 0x91a37bc2d9075e 0xc3419946f984e6) (w 0x1bd422f46fb84a6 0x1bfe018819c8dfb 0x136a380c5bb0ac1 0x22c19b44db8b76)) (q (w 0x1c1603582268e07 0x11c383c2e90591 0x125426585a28e13 0x133c28d470b8ace) (w 0x8c426685188a37 0x2c4113470d89be 0x1c462d0859e8e1f 0x1c4e2cf85a10b05))) (q (q (w 0x102a38ac1bb0461 0xc3419d471787c6 0x1c6e1ad82468e33 0x124a27bc5bb09ed) (w 0x1b423b471d882e 0x1c8626d854e8e3f 0x13342e1c5c3095d 0x12ba391c0e109be)) (q (w 0x166c392c4d10b72 0x1ca62dd859a8e4f 0x153c395c5bb0b71 0xf1c397c4af0e5b) (w 0x1cce380859a8e63 0x1cd620b871d07fe 0x48c291854d09cd 0x1c9c24b47378476)))) (q (q (q (w 0x1cee26585668e73 0x5840fc473d880a 0x1cae395859a8e7f 0xdfa394c7290a11) (w 0x59421547418522 0x1d16184837e8e87 0x1be23a3c0710705 0x1d2e16587498546)) (q (w 0x16e43a6c5bb0afd 0xba417682468e9f 0x2240ea81f885db 0x11dc20481fe8ea3) (w 0x1c423b475383aa 0x138626784e08eab 0x7e23abc13b0335 0x13dc2bf475983a6))) (q (q (w 0x1d760e982248eb7 0x89a3afc1b50461 0x1d8e0eb87618186 0x7fa3b2c08903f1) (w 0xb323b3c4050266 0x105c37e474b8e96 0xeb41d886308dfb 0x1af41da86328ed3)) (q (w 0x3e42ec47698ed2 0x124422f476b81f6 0x15fc11883c70923 0xb2a3b6c5150a9e) (w 0x434077476f85de 0x140e2d485028ee3 0x7a23b9c09901e1 0xc8c2374775840e))))) (q (q (q (q (w 0x122a3bbc301066e 0x108422d477983ba 0x9cc19c41b18362 0x1c4c22d477b84d6) (w 0x112420b877d8932 0x3dc04180e08eff 0x184c148861e8f03 0x13f40cf47838c2a)) (q (w 0x52420647858996 0x12ec29f834a8f0f 0x12ee04780ea8697 0x124076453f8c4e) (w 0x196402486748f13 0x1e362ab85548f17 0x161c298478f8a32 0x14ce2ab85328f23))) (q (q (w 0xf12264c4c90a19 0x16ec2a0450d8e42 0x12ea390c54f0a83 0x131c29247938206) (w 0x1e5e12c82c48f2b 0x1c6a3ccc5bf095d 0x132c27e471b86a2 0x1e163c285168f37)) (q (w 0x14223cec2e7048d 0x1ca40f645098b76 0x1e862c385c08f3f 0x67c27ec4af09fa) (w 0x133e26785008f47 0x16ba280c14903fd 0x133426f47a58b62 0x137e10386d4899b)))) (q (q (q (w 0x12407847a78cf2 0x71c26085048f53 0x147c11d44c189ca 0x48c26384e88f57) (w 0x8a40388224898f 0x12ea3d6c17b09d3 0x1cbc1e247af8186 0x1ece27b854e8f63)) (q (w 0xaea3dac30b066d 0x110a268c4d10a5a 0x13442a747b78302 0x1ee61f1844089a3) (w 0x14b23ddc0c501d5 0x1efe2a787bd8b76 0x11da2a1c5b10a85 0x94c16547c187c6))) (q (q (w 0x1f163c884dc8f87 0xd2e11d834b0a41 0x189a3e3c04b0595 0x6aa3e4c65f076e) (w 0xed436447cb8292 0x105c20147cd8c7e 0x18fc1db86ba8f9f 0x1c3638680e08fa3)) (q (w 0x1f4e36783b10c71 0x1b423eac3dd0c75 0xec436647d787ba 0xfec23747d98c6e) (w 0xc0c19b47db87ea 0x7440fc47dd86a2 0x132c2c247df8112 0x15c62dd85708fc3)))))) (q (q (q (q (q (w 0x1e1411847e38b36 0x1d6c22d47858366 0x16462d085908eb7 0x87a2c6c5bb0b19) (w 0x1b0a3f2c1250256 0x1e123f3c6770276 0x16342bf47858276 0x163c2d8850a8fd3)) (q (w 0x1fae0e182248a17 0x2dc07547ed82e6 0x1fc60ec82268fdf 0x125425687a50b39) (w 0x1abc1d986bc8b3b 0x1fd62d484b48fe7 0x1fde091800309c6 0x1142e847f982ea))) (q (q (w 0x18fa3fdc6890c56 0x16c42c747fd88f6 0x119428581ea8b1f 0x1ffe10386ee8a17) (w 0x7d609981c303e9 0x12d625b84b50005 0x126225bc47b08cd 0x61a394c1ed0e52)) (q (w 0x81c30248018312 0x81c32c4803840a 0x201e1d78612900b 0x1fcc1d683af0d59) (w 0xcd612483348fe7 0x1012404c291087d 0xfd41f3480b8276 0x2036265850e87cf)))) (q (q (q (w 0x14b2407c4170931 0x132c28b452d8e9a 0xebc1d8862e8997 0x1abc1db86328e9b) (w 0x132c2c2474d8e9a 0x161622e82310997 0x20462f483b10bf1 0x18a2409c02b0339)) (q (w 0xe1a40ac6790762 0x1d6c0ce4817818a 0x32418583868eb7 0x206e03780ea9033) (w 0x207633183b10c4d 0x18ea40fc0c90705 0x15da410c6d10762 0x57c0d345778b0e))) (q (q (w 0x203640685669047 0x1a322b9c5b10ae5 0x30c412c68b075a 0xeb43614827818a) (w 0xeb436248298d9e 0x16a429b482b8da2 0x94c1a682468a6f 0xce2416c33b066e)) (q (w 0xe1a417c35304a6 0x112422e48318612 0x20d62d085649067 0x53241bc3d501d5) (w 0x964166473f8e7e 0x20ee1cc83849073 0xdfa41ec399048d 0xc84123483f8732))))) (q (q (q (q (w 0xaac3bd83371083 0x210e02482c88ef7 0x3c2422c2a50705 0xd4c1234847818a) (w 0x212e19c8849869a 0x1bd2426c31b048d 0xe5c41e484f808a 0x21461e780ea907b)) (q (w 0xcca160c2c101dd 0x20340f64853857e 0x15dc21a480d8806 0x215e0a5840c90ab) (w 0x7fa175c2eb0f39 0xecc360479d8e7e 0x1fd428f48598d66 0x1b2228fc23b0006))) (q (q (w 0x19d23fac6bb0766 0x17da42dc6770766 0x7fa42ec5f50766 0x8142f6485f83a6) (w 0x4ec2ff48618cb2 0x7ac0f78861040a 0xf961fa83e490c3 0x218e32f83af0cc5)) (q (w 0xe9e1d382430751 0xcda1d4c5570b11 0xc9423748658612 0x21a6182838310cf) (w 0x173a435c2910589 0x1304091486d8062 0x211642283868983 0x1ce2437c40907cd)))) (q (q (q (w 0x1cbc1e1487188f6 0x21d62a185bc90e7 0xe3c43bc4af06de 0xa1c28f4879875a) (w 0xa541bf427f84fe 0x147e2248430850f 0x91a43dc2710031 0xa4a1afc36106be)) (q (w 0xcea1b0c24705fe 0xe3c1b9487d84b2 0x208e41181aa90ff 0x114440c10901dd) (w 0xea61d485549107 0x106c442c1b908b5 0x148c2a684e70246 0x16b425683170476))) (q (q (w 0x74c23848878afe 0x106417184589113 0x221621088849117 0xada446c1c308e5) (w 0x2232447c3c70f7e 0xb6422c488d88f2 0x153c16c83c69123 0x224e25785b90b76)) (q (w 0x182a44ac0f70bd9 0x16f4257489781aa 0x226e1c788729133 0x12bc2d785b10b79) (w 0x149411d45af895a 0x16c605585ec8a4b 0xc8c2dec097066d 0x12bc3d08566913b))))))) (q (q (q (q (q (q (w 0x17b23d0c41707fe 0x754239489f8122 0x3ec44d489d913a 0x1b419b48a1875a) (w 0xd3c452c4731147 0x201424a4485890a 0x22a62dd859b114f 0x11141ed83ff0ac2)) (q (w 0x92422884170316 0x199c23c83230666 0x1262455c6690486 0x19a420b83ff0e66) (w 0x82c19d8249115b 0xcf41a885ed00da 0x11bc1ed84730cb2 0x170425748af9156))) (q (q (w 0x1e863d086689163 0x22ac23988af1145 0x227644e84850cde 0x228a455c06d1059) (w 0x22be23784770646 0x116221cc89d0872 0x144244ec71d0e26 0x7ac2e285118a3a)) (q (w 0x89432d48b3895e 0x10e41f188ae916b 0x21a603888688873 0x225a45bc25b0665) (w 0x189a44bc07100ce 0xcca45cc5cd008a 0x25c0fc48bb867a 0x11cc23c85ae917b)))) (q (q (q (w 0xac41578447112e 0x10e4123838f075a 0xb6422e48bf8cce 0x230e0eb81829183) (w 0x12bc1da884f0c4d 0x161c2bf85c108b6 0xffc2b085670b76 0xf6c258866f082e)) (q (w 0x213e33488c3088a 0x16ec2cd81f7114d 0x49c1ff814d0ac2 0x19bc3bc848b082e) (w 0x11dc23c83db0962 0xb24124884f08e6 0x15863348667058a 0x166c24c833d066d))) (q (q (w 0x22cc2dc80810b76 0x105c32c8805095e 0x213c0e9865a909f 0x19a40e184b10cde) (w 0x198c2b0865f0766 0xa9c156844f117e 0x111c21c8667048e 0x12bc45485b8909f)) (q (w 0x1c72453c41708f2 0x5340fb48a98e4e 0x1de42458127114e 0x213c23984b10cde) (w 0x111c2b0865f0766 0x19a422782ad054e 0x198c3338439048e 0xdfc3304127917e))))) (q (q (q (q (w 0x91c15782a7024e 0x1112093c6670872 0x49c1f184771186 0x10e412382a7089e) (w 0x182a093c30d0cce 0x10e607980b101a2 0xffa227c74f095d 0x1bc0fc4561882e)) (q (w 0x213e25886628e9f 0x1d0e20587430825 0x189a453c49b066d 0xb242e680451142) (w 0x153c1e082cf05ca 0xe3c25785b90b76 0x189a450c28d075a 0x173401580450e46))) (q (q (w 0xb3c17283bf0592 0x22c44a8626877f 0x153c1df83c5012a 0xe3c25785b90b76) (w 0xcdc040828d075a 0xf021dfc8a1067a 0xeb41c788958e5e 0x22dc19e865f05b2)) (q (w 0xefe3338247077e 0xa3c1bf839f0c15 0x199c12383bf0cc2 0xa3c41f43bf909e) (w 0x12a450c661109f 0xccc3a582c505d2 0x16842b283ff0492 0x22fe33384af0b7e)))) (q (q (q (w 0xccc19d808f06c5 0x16842b283ff0492 0xf6c45f84af0b7e 0x199c123828d087e) (w 0x19bc20b83ad024e 0x4ac24543638cc6 0x324038818308e6 0x110c1b18661108a)) (q (w 0x199c1238127051a 0xd8e291823a8257 0x139c1ff854d0496 0x55c237812307b6) (w 0x126422f84790902 0x16942b485890e3a 0x105c1e085550aae 0xa3c1bf452385b2))) (q (q (w 0x148c1c4838f0cc2 0x197c43188b7067a 0x190432e86630256 0x91c14c86690cca) (w 0x4ae1df866f0cce 0x22b4291c2110bd9 0x25419b833d06ae 0xed425745558c4e)) (q (w 0x15a441f86608ad3 0x159c2c385c10aaa 0xb141ed824907fe 0x105c14682e7087e) (w 0x1cac24c45558cd2 0x11ba2b3c20b0ad2 0x76c24545a587b6 0x22b2395c46f08ee)))))) (q (q (q (q (q (w 0x1cac1ed866f0422 0x1e54277483f8cce 0x120410981410476 0x159438e84990802) (w 0x16fc2dd85a10b36 0x189c2b385690b72 0x105c33286410cba 0x199c39583db0cde)) (q (w 0x84e39384988283 0x50404c86590416 0x924125824d0676 0x19bc20b83b3107e) (w 0xd5c2f688a10cd2 0x155432f88b7067a 0x91c14c81270256 0x4ae1df866f0cce))) (q (q (w 0x50607d81011171 0xd2419b808b0bd9 0x2dc30543bf867a 0x3cc07d853f0c4e) (w 0x134626883c689df 0x4aa29fc5570a91 0x88432d4485890a 0x22da110c443070e)) (q (w 0x22da2a4c37f0522 0x10fa2aac863069a 0x10e443f45658526 0xe3c2a885450786) (w 0x15161ed87a08873 0xccc12488a308ee 0x1214337812b069a 0x17b407f889a8acf)))) (q (q (q (w 0x199c452833d0e36 0x159c331812b0486 0x2014108889e8b73 0xb3c0a082c88b77) (w 0x10e41e083c304fa 0x125c2cf85a10aa2 0x22dc19b83bf0b76 0x11e41918329064a)) (q (w 0x159c331838f0b72 0x506242866f0256 0x198445b83210e8d 0xca6239812b0282) (w 0x49c19482910441 0x88623981410cc2 0x88419183250a91 0x50609581410cc2))) (q (q (w 0x155412186671155 0x198414888168443 0xc96331881d075a 0xf6c194c70b07fd) (w 0x105c124843988f2 0xccc2dd847308ee 0xc941a6882d0442 0x90c33381410aaa)) (q (w 0x19a4242866f0256 0x15a439683c48257 0x21d41b84141871e 0x21a423b4221895e) (w 0x12161218293064b 0x12142a4c2590665 0xf8c21f846f0646 0x11da242c12b024e))))) (q (q (q (q (w 0x91c15282a9112e 0xf8c21f8667090a 0x37a095c1270256 0x92415d42a98066) (w 0x2042c383390a62 0x121625787230b82 0x1222298c2050461 0xfec3bc448987f6)) (q (w 0x122e1fd848a8aa3 0x10aa214c3f70851 0xfe4228442b87ee 0x946119825088a3) (w 0x108a0bcc11d02f1 0xfcc241442387de 0x71e08f81c68907 0xbea0e2c11f0389))) (q (q (w 0x8dc17e42fb846e 0x5de08e817685fb 0x93a0a1c11b0285 0x4841f0424f8466) (w 0xf7e09083de87c3 0x1f722aac3b10f01 0xeb443f45678116 0x161e08e87f88ad3)) (q (w 0x223a13fc23504fd 0xeb444d459f875e 0x5061d881408b43 0xa261c4c30005) (w 0x12e400144c5898a 0x12f625e80028973 0x48a001c4bf0005 0x139409144bf89c6)))) (q (q (q (w 0x48e273812289c7 0xee211dc5210475 0x171425743b98a96 0x13562ab84d4895f) (w 0x156a26bc51d09ad 0x16a427544e58b52 0x13ae2d484f089cf 0x12e2278c5ab0a71)) (q (w 0x16ac11d44b98b56 0x12f62cc84bc8477 0x138a001c57d0005 0x153429444e38afa) (w 0x130e2a684c28a3b 0x13d21b1c54d06c5 0x144c26244f58a26 0xf8611c83e0898b))) (q (q (w 0xf821efc23907bd 0xfb41ef43e187da 0xfa61fa83e887bf 0xfb616782f10df9) (w 0x4aa289c2490589 0x8b424a4521861a 0x1c943f0859b08b6 0x1444430422d9162)) (q (w 0x23c24a86590b4e 0x189c04085bb0132 0x112411683b50eee 0x19bc0e18479082e) (w 0xf94258847708de 0x198433382470cd2 0x91c18085210cd6 0xc1419245298cce)))))))) (q (q (q (q (q (q (q (w 0xf9433382470a52 0x84411843258a42 0x14e6037879c8a53 0x14522a5c073044d) (w 0x1c3c1b8454d8e4a 0x11722abc8990a86 0x130c283455b889e 0x12c4186872a8a0f)) (q (w 0x90c29083e50cce 0x2e40684325864a 0x166618d88668afb 0x16a6238831d08ed) (w 0x16ae15e87c501bd 0x22c22dcc2970589 0x16fe335851f0aee 0xecc18082870cc1))) (q (q (w 0xd342a445c18cbe 0x182a385c3010b8b 0x7cc206470f8742 0x22cc1168659082a) (w 0x11bc23c81c30102 0x16ec2df83db0b52 0xa1c3308285066e 0x1c3c22484b10cde)) (q (w 0xc9433382470cbe 0xc041a685210cd6 0x11720f9c667048e 0x1c9e16782ef0dea) (w 0x11e41168421098d 0xf6c1f0846f0abe 0x1cb623086410cca 0x91c192870b03e5)))) (q (q (q (w 0x1c3c2e041f38cce 0x14840f983010b8a 0x7ce3338247064a 0xf6c15b82490e85) (w 0x199c2e185bf0a66 0x108420f87368b83 0x169617b85a48b8b 0x10c412483db0e85)) (q (w 0x15fc3de8571056e 0xb3c17886f508ba 0x1d1e1d1860a8e17 0x1bd410882dd0b09) (w 0x44408985ed0b9a 0xf64305858581e6 0x19bc224870b0e8e 0xc9433382850962))) (q (q (w 0x1c2e290866b03e6 0x1d1e17382a50f2d 0x182c08982590f8d 0x1de6083860a8eef) (w 0xb9c3a383d90eee 0x7cc192870b0cbe 0x3ac03180ce8e17 0x1e062a682308e8f)) (q (w 0x9f414287970cbd 0x1cb419587428f2b 0xff433385bf07b6 0x1e54337866b0892) (w 0x25441b472d8cd6 0xf443964795816e 0x148438583250962 0x1316262853c8e17))))) (q (q (q (q (w 0x1cb60ea809303f1 0x196a2adc4490ab5 0x16fa3d0c60b0182 0xdfc395827d07b6) (w 0x90c29086670612 0x7cc38586610732 0x25438c45218962 0x197c313870b84b2)) (q (w 0x1f1633083b3076a 0xdfc14580c50f91 0x1f141cc8309108a 0x7ce19281f30a42) (w 0xc962e184cd01b9 0x14861d9827f06e5 0x91a3e2c249056d 0x119a387c6670e1e))) (q (q (w 0x22642ab858f0386 0x1f7604980ea8f8f 0xbdc1b487c50665 0x11440c588b48f8b) (w 0x118c0e183db0aca 0x12523fcc36508ce 0x12b42dd844d0b8a 0x1fe417b87c5066e)) (q (w 0x166c2d6858f0a66 0x197c39288990b86 0xc44320865d0cca 0x19b423d8667048e) (w 0x1c3c1ec82cf03e6 0xb0616083388b8b 0x11143e2c18b08a1 0xf9c402c43f0ff3)))) (q (q (q (w 0xafe1998549057e 0x8042dd82110b61 0x196c2be86268b63 0x16c42a6823101f2) (w 0x1bd430582bf063e 0xf642e282ef0b9a 0x7cc3878667048e 0x8443c042bf8cde)) (q (w 0x44c08886f50bda 0xafc18fc0f30c16 0x20419c42bf8cde 0x16c614285c08afb) (w 0x105c39386690cbe 0xb3c392822d0afe 0x19b423d870f07b2 0x19ac224866f03e6))) (q (q (w 0x1ddc32f45c1857e 0x105c30586690b0a 0x17041eb822d0ef2 0xafc335847b0892) (w 0xd340f9866d0cde 0x15b215fc667048e 0x1f8c28f456d86c6 0x161623d83dd0e3a)) (q (w 0xe0c2e0c06b066d 0x91c393c2ff0b8b 0xafc330870f0cce 0xafe3338247069a) (w 0x189c3bbc095066d 0x1c9c1818661076a 0x199c12382bf069a 0x113439b42bf8e1e)))))) (q (q (q (q (q (w 0x1de622784588e1f 0x20123f1c44908b1 0xbdc19b48178522 0x8c4265845e903b) (w 0x20fe25882be8997 0x17b229cc0750a71 0x3cc08886f50a52 0x19406945298226)) (q (w 0xa1443b406581ae 0x946005825090c3 0xcda431c2d91129 0xbdc1b74867811e) (w 0xadc293825090d3 0xd141de823b0572 0x117c0ab849490eb 0x112425641578842))) (q (q (w 0x3fc27785ec90ef 0xcca447c3c710ff 0x1bdc1b7824905ee 0xce40378332912b) (w 0x226e1ed8464912f 0xf1244fc2570815 0x17b416c872f09de 0xbf2277c66f0692)) (q (w 0x94415b42fd8a76 0x21fc43942518572 0x1caa277c4ef0a77 0x23c07448a187c6) (w 0x22961f1843e81d3 0x223a277c38f09dd 0x223e16c85c30f1a 0x226a455c0910671)))) (q (q (q (w 0xbec231489b8386 0x1702456c58d05f7 0xdfc1c1828f0e36 0xc2c1bf45c18cce) (w 0x22e605f8382916b 0x22fe30583890612 0x199443a827d1169 0x21d61c4833f0cba)) (q (w 0xf74335830b0b81 0xe241a485ed10ea 0x14cc17d83950cc2 0x14dc3cc85c30b22) (w 0x19941ca847b0f56 0x14de19f83450cba 0x10c22e0c2490671 0x14da14ec2a1053a))) (q (q (w 0x14de337888f09de 0x19b243ac3090b89 0x223c19e88750a6e 0x14de27786610712) (w 0xcca2b7c4c70add 0x14dc29d488f84ae 0x230e3c783c28a6f 0x199c450823f0255)) (q (w 0x198418583be918b 0xefe337853709de 0xf12262c4c505f5 0x170c3c684ef90fe) (w 0x231e23d88768a6f 0x49c0c5823d08a1 0x49e1f188a5088a 0x2326209826f0819))))) (q (q (q (q (w 0xf8c45282a50ac9 0x143628680dc9197 0x8c2466c1d70455 0x1c40fc48cf8a2a) (w 0x234e17b872a91a3 0x2314434c27d10d1 0xf6c4694127824e 0x152e03a854a918b)) (q (w 0x19aa291c52310e1 0x19a422e87170892 0x9d413586fd0dea 0x1c5e0f982cf05e6) (w 0xa1443088c50a3d 0x182a462c8990ae6 0x9d41ec48d38a52 0x113422c427584f2))) (q (q (w 0x1e841c2444d85a6 0xf6c23147a1851e 0xccc33482f70816 0xb3c179826b0dfa) (w 0xafc424827507b2 0x16443f088d30f42 0x12bc3cc88b10a36 0x11ec1df86630cce)) (q (w 0x148a13ac66f0cda 0x942291c33d06ae 0x30428e838504fa 0x107c167865b0246) (w 0xf6430584170842 0x148c22488d3045a 0x12bc2e1851b0a66 0x190433282750cd6)))) (q (q (q (w 0x19b423d83bf0cc6 0xe6c30542758cde 0x9d61df866304ea 0xbe41b683690a41) (w 0xadc20f8463005e 0x92422f83db0576 0x225c2e686f5087e 0x199417882ad0546)) (q (w 0xb3c330866d0c82 0xab61358896805f 0xbc33485b10cd5 0xb3c156883f07da) (w 0x14cc3f088d307b2 0x148c28d85910a86 0x1e6444c85c31162 0x11ec1df8663095e))) (q (q (w 0x9d4330866f0cda 0xab612b8896805f 0xafc15683e70ac9 0x19ac30584470746) (w 0x148c3d288c7095a 0x9d401783891132 0x19bc159866d08f6 0x1c5a017c3bf0cc6)) (q (w 0xc7c1ec4275889e 0x7cc1a9866f04ea 0x9d61df8663005e 0x1cac12482570a89) (w 0x19bc33383090de6 0xafe0f98353047e 0x221a18fc30d066d 0x16ec24c84950952))))))) (q (q (q (q (q (q (w 0x19a420b844d063e 0x150c3f0866b024e 0x22c439288c50e22 0x199433387991132) (w 0xe2412e86410cba 0x19bc15f8661047e 0xbc13a81f306a6 0x2072017c3bf0cc6)) (q (w 0xf7c23141278102 0xafe1a981f284eb 0xda61cf839d048d 0x189c30580bb0975) (w 0xabc3e243bf81e6 0xe0a1f6c43f088a 0x189c30580bb0616 0x147616c87b0889f))) (q (q (w 0x113e331844f0712 0x113c07f83bf0bd9 0x108a1dfc6610cc6 0x9a41c983950ada) (w 0x11741e283c702b6 0x170c3f0878d08b2 0xc643a4444f9162 0x3dc1ae85ec8a43)) (q (w 0x91a07bc33d078e 0xcca2a2c359069e 0x102a2b6c2490616 0x91c12485b1884a) (w 0x10fc13e828f0dee 0x16ec1ed84c48b77 0xf41e28393094e 0x1e443c684470072)))) (q (q (q (w 0x170c22784850b22 0xff424687991162 0x109444f448585b2 0x199c3938484884b) (w 0x19b4320865d0cca 0x198c0178661077e 0x129e14788b4890b 0x199c07d84850a8a)) (q (w 0xbc33083bf0cc6 0x9f42b682b6890b 0x15b620d84c6898b 0x199444584590a4a) (w 0x10fa2ddc6410cba 0xe542dd8447098a 0x1e4407d83c50726 0x170c3c688b10fc2))) (q (q (w 0xbc16c80f705b2 0xf9c33083bf0cc6 0x121433485c30f1a 0xc8415586f881ef) (w 0xe2407d87b0890b 0xefc07b866305b2 0x199407d844e81ef 0x113e1fe848d0cba)) (q (w 0x113a262c30b1171 0x19ac01782d90892 0x190433284c6889f 0xe4c23f84ac8b77) (w 0x116420d85bb0a4a 0xb6422482811116 0xf7432e86650b7e 0x19ac39285ad0afe))))) (q (q (q (q (w 0x198c336844f0cd2 0x5da07bc0f7077e 0xefe25f828189d6 0x113e3cc859108c5) (w 0xba2ddc0330e19 0x7fa07bc0f70962 0xb6429b45bf83a2 0x198c07b8537871e)) (q (w 0x8fc121883e81ef 0x1be61ed84408b9b 0x3de01784b101ed 0x7f213fc2f904fd) (w 0x218a203c4a3080e 0x5fc11246fd871e 0xc3c23b471783a6 0x1ef42a088948e4f))) (q (q (w 0x1e8615582468e93 0x198a3e2c1d3044d 0x218a37ec33d0dfa 0x198419e8663117e) (w 0x1f8a37ec0f70dfa 0xb6427747e385b2 0x14de29b866289df 0x1c942a784ef0cc5)) (q (w 0x13bc1c4887489df 0x3dc37e85370cc2 0x144a017c02f0962 0x41407640f784fa) (w 0x96420544ef808a 0x14de18c87408a27 0x1bf6331833d0a75 0x91a0c5c18b0305)))) (q (q (q (w 0x96444b481d8ace 0x227e0368226912b 0xdcc17b80b1066e 0x196c254827d0f8e) (w 0x111c224866b087e 0xf1417182df110e 0x168439285430a9e 0x225433483e71132)) (q (w 0x190432e866510fe 0x1bf4331802f0cbe 0x152232dc6610cda 0x202433547c78616) (w 0xb7c44384470892 0x21cc2a783c505c6 0x199433483e70e4a 0xbc32f86410cba))) (q (q (w 0xbc32f887f0f8e 0x196e37e86630cb6 0x225a37ec3690709 0xc8429b47c784a6) (w 0x1d0403983848a6f 0x1ec03b48098522 0x1ee13c874280ef 0x131a11dc23b0a4d)) (q (w 0x4e4200487f8372 0x78424a441d883a 0x22fe13e82c8910f 0x120a095c2530255) (w 0x198a2cac3630b2a 0x225432f453b8a76 0x1652462c33d005e 0xc342de4595862e)))))) (q (q (q (q (q (w 0x16562ca84ac8b7b 0x1cfe0e9873f10bd 0x197c186812b0665 0x14ec19e865b005e) (w 0xc3c06483868257 0x164c20d84e291a7 0xc5c16f848308b2 0x16b444584ad0b2a)) (q (w 0x19ac22487250afe 0x199446286690256 0x118433186410cba 0x2252095c53b0cb6) (w 0xa3438344e3867a 0x17b418687028b27 0x14ec095833d0692 0xb12095c65b0cc6))) (q (q (w 0xa34162453b8656 0x196e14b87968c83 0x712332c2a51099 0xb0c1c041c58a0a) (w 0xe2426245058676 0x4ac1c786610c16 0x1bc2a4412b8cc6 0x1cc035887c898b)) (q (w 0x1ee03d840a8cd3 0x8c212ac2550b61 0x14541e3849908ae 0x1e64392878d0e22) (w 0xea422f45b18b86 0x1c1e12c876e8cd7 0x2a23b7c1d7044d 0x148c337484d8116)))) (q (q (q (w 0x20fa291c12b0962 0x148c1ec83a30f8e 0xbc32f85cd05d6 0x4aa291c12b0cce) (w 0x19b40f986fb057e 0x4ac017865f0a46 0xbc2a68528805f 0xbe09584b10cde)) (q (w 0x4ae16283770665 0x1bca017c02f0c15 0x94c19942bf84a6 0x14a602280ee8a47) (w 0x5e22a6c3e30e85 0x17ba2e6c4bf09d6 0x3ec07f8629010e 0x199e11486708cbf))) (q (q (w 0x1834314865f0fdd 0x12ea32fc0f301f6 0x5cc0ce483f816e 0x23561ab8338918b) (w 0x12bc26788c50ccd 0x168433b80c50ccf 0x1832462c1b30056 0x236607588d7816e)) (q (w 0xb0c1c348db81e6 0x31446ec30b0676 0x236c46283ad0cee 0x2540c8804f009a) (w 0x237e1088684918b 0x2364470c1050c19 0x231604a88c50b9e 0xac2e781b30ccd))))) (q (q (q (q (w 0x1cc1858677075a 0x231404a833d066e 0xcdc03980eb11c2 0x199e04a88c5067a) (w 0x25407581070c19 0x199c33c88d7118b 0xcf412484d08ccf 0x13461d783370676)) (q (w 0x1cba46cc1810455 0x1cbe333878b075e 0x1cbc470c38f0789 0x236c268830b0cee) (w 0x1e2c01583af05b6 0x196404a80430b9e 0x231433c46678cce 0x1112333c8d70cce))) (q (q (w 0x1084387472f87c6 0x2540784421883e 0x231633388d70f17 0x91a46bc0b30985) (w 0x1c2246dc3a30742 0x19f40984709851a 0x2396038847291c7 0x21f2473c1810451)) (q (w 0x53c0d548e98102 0x118443748239046 0x6a440081aa90df 0x23ae0a3840c9003) (w 0x3b2476c8c50c51 0xb2a477c0b9020e 0xa8c14b48f18092 0xf0c390836e91e7)))) (q (q (q (w 0x1740b4887a91eb 0x1ccc201416980b6 0x22941f187f88e67 0x73424384708ff3) (w 0x121e24784ac839b 0x1a32247c5a50a3d 0x17e22d2c7690192 0x21ee10287a706ba)) (q (w 0xe0247bc06b070d 0xda430348f980d6 0x91c190838291f7 0x23fe035833a91fb) (w 0x18aa480c8350801 0xcec03688ff044e 0x121447c876891ff 0x23ea481c2c511f3))) (q (q (w 0x1da43a688ff04a6 0x2fc30348fb8fb2 0x23ee3b488fb0706 0x23ea3f4c7e908b1) (w 0x129247dc7690616 0xc2c3b448ff88f2 0x21ac2428332920b 0x4cc39449078e82)) (q (w 0x1ca62058413082a 0x1ca41f4806d08e5 0xd3c40886d50416 0x20448383510646) (w 0x152404b8815067a 0x1da447d83b104b2 0x1ca63a6887d0fb2 0x82c24b81330f3d))))))))) (q (q (q (q (q (q (q (q (w 0x151413c86d50822 0x11cc1458479048e 0x205419e80811062 0x20440368669012e) (w 0x9642a487290116 0x1f643b488fb0762 0x1e5a3cfc74d10fa 0x9e4123828b11f2)) (q (w 0x1ca43cf83e90816 0x96443e8549120e 0x1ca63b4874d0fb2 0x1d3419989030675) (w 0x1614369479f8fb2 0x241c41087290fa6 0x151436a827d067a 0x1da43a6879f0516))) (q (q (w 0x23ec1d887d90666 0x241c19d83e50e3e 0x1ca43b4874d0fb2 0xdfc1b486168e3f) (w 0xe7430b47298516 0x1e7e3b488fb0762 0x1da43cf85a50705 0x91a2d2c8fb0762)) (q (w 0x1c7c12985a50e52 0x1da447d83b10fb2 0x23f22d2c9050e9a 0xcdc136871f908a) (w 0xc2c06287298676 0x169402487f3012a 0x254423474d8d9a 0x1e7e2d287f30ed3)))) (q (q (q (w 0x3c23e9c0950b49 0x16943a687d3104e 0xe1418d87a08e9b 0x61a135c26b070e) (w 0x2004411814f024a 0x61e1868754829f 0xce23aac8f30595 0x1eea290c2cb0a42)) (q (w 0x1fcc2d287a1812a 0xcdc136825a8f77 0x204618587d98676 0x1fcc40383690705) (w 0xcdc13683af0d66 0x394073830b0676 0x1fcc3a685a50f3e 0x5240fe479f8f76))) (q (q (w 0x1e7c02487688f77 0x2dc30a47698b4a 0x16943cf804901e2 0x2543a683ad0ed2) (w 0x5940a5474d8b4a 0xcda0a5c40b0826 0x209c075476980e6 0x19e23cfc5a5012a)) (q (w 0x3f438a480790f6 0x208604a80ea902b 0x62e222818b087d 0xb22418c2590825) (w 0x91a135c2cd04d6 0x9640a5484784ae 0x4f409b87f68297 0x209e41385a490f7))))) (q (q (q (q (w 0x12fa479c3dd08c5 0x8ec12748f989d6 0x163c233423b8466 0x23ee267819a88cf) (w 0x23f62ec83ad0bad 0x240e2fc83ad0bed 0x198e33183ad0cc1 0x209c2d287d301e1)) (q (w 0xfdc28986d88fa7 0x6d4298482787ea 0x198e3a686628a63 0x96441c852110f9) (w 0xc64195874a8a43 0x1b4c1d686c68633 0x137c1d686c89073 0x96420844df840e))) (q (q (w 0x1acc1d786cc920b 0x9e41378338920f 0x1694073881084df 0x9e63f987d30f3e) (w 0x1252484c33d0b81 0x95c38f490b88f6 0x1c7e185833b066e 0x3943f9890704f2)) (q (w 0x1e7c2d287d301ce 0x1fce18683e884f3 0xac07984df0f09 0x11447e86630f3e) (w 0x137e2d287d304f2 0x1e7c07380e511b9 0x241e2d287d304f2 0xcda486c1b30cc5)))) (q (q (q (w 0x240c113835d00ea 0x137c3c28205104a 0x39c072802b01e6 0x11447e86630f3e) (w 0x241c2d287d304f2 0xcec161818a89bf 0x7440ea807507ce 0x20a426f86670f3a)) (q (w 0x9e43cf80e70e9a 0x240e3e989070b4a 0x2254208849f0965 0x240e13c890304b2) (w 0x96443e87f30825 0x1e740e888248fe7 0x1fcc41484df0cce 0x39c3a689071206))) (q (q (w 0x16943e982790f3e 0xc0c190833689bf 0x39411388248ccf 0x39c13c887d00ea) (w 0x1fce3e9879f0b4a 0x10141ee818b1055 0xf9c0e888290266 0xb0c12481d51072)) (q (w 0x5443ce80750676 0x39c26f874d0fe6 0x1f4c13c879f0b4a 0x133c486819e82a3) (w 0x198c47e81510ad6 0x137c09980450056 0x23742d287d304f2 0x1f4c07280e704f2)))))) (q (q (q (q (q (w 0x204a072c79f0b4a 0x1b40fb40e782e6 0x1b3a13cc1fd02a3 0x1bc23944df8276) (w 0x198e23d86c68b4b 0x11123a6c3dd08c9 0x1d6a153c441054e 0x1f24017475b836a)) (q (w 0x1f4e16c85d48f3f 0x1c8a3f9c2dd08bd 0x137c33c4813807e 0x2096147883a89bf) (w 0x1c32414c30908dd 0xb6415c482b8106 0x5dc26184f29073 0x23f6063822a9077))) (q (q (w 0x4c2481c0c50975 0x16a42a849078c6e 0x1240a6490d88e2 0x1c43ee414d81de) (w 0xf8c209490f83fe 0x24461f1840c8827 0x3ba489c0c30d19 0x52402649158216)) (q (w 0xf8248cc7d9122f 0xada48dc4c70abe 0x2dc410491d850a 0x248618687d8923f) (w 0x6a2410c0c31041 0x68c115492382c2 0xa52492c1d103fe 0x144a14ac387108a)))) (q (q (q (w 0x91a251c8950946 0xe3c30a49278606 0x24ae23d86b89253 0x19fa496c47b0bc5) (w 0x206c14a492f87ba 0x8f411f83aa9037 0x24ce49486169263 0x18ea49ac075044d)) (q (w 0xbcc12349378892 0xb641e2493985e2 0x24f620b845a9277 0x54054493f836a) (w 0x170c29982b89283 0xdca4a1c3b3050a 0x3041c14945850a 0x96e12d8896928f))) (q (q (w 0x18c23bcc4490ef1 0x109c2064949871e 0x253621588569297 0x7e24a7c12502fa) (w 0x12c40724951921a 0x255614882c892a7 0x255e17780470591 0x256607f82050f01)) (q (w 0x1cf61ee873d1161 0x5a487c093121d 0x5940d4427784ee 0x30c3b9416582d6) (w 0x172c080863292b7 0xb6433a476b8ed6 0x257e1cc884892bb 0xaa24b0c03f0ce9))))) (q (q (q (q (w 0xec42e142a9876e 0x14a6082852892c7 0x20ea395c7db0e55 0x31440d483b823a) (w 0x1c3e1f8870e9037 0x21ea210c3ef0841 0xd643e3487b8236 0x20e61d7883886b3)) (q (w 0x218a49dc3af1275 0xecc43043af875e 0x12f4269804090c3 0xa5e1bd82968083) (w 0x1da2269c93907b1 0x12c434c486380d6 0x259e1ee840092cb 0x1cda135c29104d5))) (q (q (w 0x2dc3ee444b8896 0x1034464842a92d3 0x108e2b7842292d7 0x15be2ec82dd0d5d) (w 0x11423b8c0430ee1 0x1bc24b6c441054e 0x1bba4b7c6e9082e 0x4c24b8c6e7082e)) (q (w 0x24c46849738dca 0x25d604c87ba91a3 0x11d24bbc285086d 0x74c486447588f2) (w 0x25e617f8286921b 0x1b824bdc3a31091 0x4c44bec6e508f6 0x26061fa813092ff)))) (q (q (q (w 0x1a1218ec31d0911 0xa2c424448988f6 0x261620b84949307 0xe124c3c18109d1) (w 0x21fc29249898182 0x217e04b885e9317 0x21024c6c09703fd 0x210619b833b04da)) (q (w 0x263e0a4806b03fd 0x7e24c8c1d11179 0x88e0e8822300d6 0x63e4b6818f0881) (w 0x264e2e185330579 0x91c12988490255 0x17f40728399072e 0x199404a8840932b))) (q (q (w 0x179a4cbc5fd054a 0x25433382470746 0x17a42fe82c504a6 0x3944ca85f7076a) (w 0x265c04a882e8ccf 0x17dc1da85e90cce 0x3941e680e5132a 0x17a419888508ccf)) (q (w 0x21741bc80e5076e 0xce2428c6670bea 0xe644248851012a 0x17a407285fd10ba) (w 0x1ddc33385f5076e 0xedc1cc85e91092 0x39433385f510ba 0x1b7409846678bfa))))))) (q (q (q (q (q (q (w 0x1ad409d86748eef 0x203609d880c90a3 0x26561d983b50c5d 0x265e09d80830bfd) (w 0x6724ccc5730869 0x1b6409847b38f66 0x267613e84349337 0x1baa47dc8fb095d)) (q (w 0x1ca24cfc6850276 0xedc2d547298612 0x66c00e87f68b57 0x127444449a1833e) (w 0xc8c2a8490d921a 0x7542d281f89347 0x169603685a4934b 0x7024d3c03f0d5d))) (q (q (w 0x81c3c041c182ce 0x26a60e984728f03 0x156a451c0751145 0xe4c1b149ab85ba) (w 0x227e44f80ea935b 0x26be1c4833d07b1 0x26724d8c1730869 0x11c0d382c902e6)) (q (w 0x26ce00e8178933b 0x26d61ca83930a49 0x67a4b6c17312d9 0x26b24d9c19b1366) (w 0x11ec48d49ad872a 0x2f40e582269237 0x50e0068142936f 0x1eea1e0c4870781)))) (q (q (q (w 0x25ac0b7815182a2 0x227a243c7870292 0x116a44fc0b9020e 0x207a4dcc4950952) (w 0x10c076430f861e 0x26f62bb84329377 0x210a0a3c1471295 0xb94470494b859e)) (q (w 0x26fe099877491c3 0x262a4e0c0850969 0xdc26149c385be 0x271e09189c58076) (w 0x1c9a0a8c14902a1 0x51413c49c983aa 0x273623d86209397 0x71a4e7c2070c19))) (q (q (w 0x136405a45078a0e 0x6a401740b5897a 0x6b40158133032e 0x47e08f8506897b) (w 0x2d226cc249058d 0x1f4a283c039007a 0xec46b47d385ca 0x274e0de81a693a3)) (q (w 0x258431449d582f6 0x200c46f85ee92c3 0x2d632580b491bf 0x6fe0df81450351) (w 0x23023d1c13b0f45 0xea449d48c1836a 0xe3c2eb43a99182 0x24ec3c7875e9183))))) (q (q (q (q (w 0x275e10784c68f1f 0x8c4099820103f9 0x131c4da49d9833e 0x277601380ce93b7) (w 0x277e11982350b55 0x17224f0c1b50f01 0x9fc1b849e38202 0x1fb43ba427f86e6)) (q (w 0x1fb622486b686e3 0x1aea4e7c9cf0c45 0x25ca4f2c675040e 0x1cda471c8e3040e) (w 0x25ce35f864b0d3a 0x2b24f3c38f0d89 0x62409849e982c6 0x27ae09d89668313))) (q (q (w 0x27b634989850d31 0x27be344803f0c55 0x27c607d80ff0bd1 0xd262f883490d31) (w 0xce24f9c4090675 0x27d612c882700f6 0x964413807b0989 0xff44fa44c587fa)) (q (w 0x27de1fb840a93eb 0x84a4fcc2590671 0xa440c549fb882e 0x27fe224893c93fb) (w 0x16ba500c2e51065 0x186c0984a038892 0x281e17285c8940b 0x3ac07786690099)))) (q (q (q (w 0xa9414b4a098132 0x24761d9891c852f 0x2382382c06d0e09 0xfbc21143ad875a) (w 0xefe08e83be8847 0x2d2470c1211235 0xec428640b58d3a 0x14361db88128763)) (q (w 0x11ba409c3b31325 0xecc4a2491b87c6 0xfce1f988e0928b 0xae213fc3b304fd) (w 0x112436848e185b6 0x24f4389871c9327 0x282e23d896e8e27 0x25ba0e2c0030389))) (q (q (w 0x8ea506c21310e2 0x266a008c4010022 0x8ee4bf8495082e 0xefa2bec2490af9) (w 0x13144fa497f8046 0x223e4478246898b 0x15824fac5990e55 0x4c2507c2c50492)) (q (w 0x75445e4a1182f6 0x285604b87b49427 0x17c250bc1b50335 0x4143ee4a1981fe) (w 0x74404b879c9437 0x22060218880943b 0x287e14883ed1169 0x7fa510c47b0d2d)))))) (q (q (q (q (q (w 0xeec2594a2380ea 0x289e0e88226944b 0x29e03c810f014d 0x332514c2011321) (w 0x3ec3034a2b821e 0x28be04987a8945b 0x28862d68a210959 0x171a3a7c0750e9d)) (q (w 0xe92080c10101fe 0x3ec31b4a318b32 0x18c41db86ac9467 0xedc3594995932a) (w 0xedc35a4a358c6e 0x59c5084a378c72 0x17d2508c1a90356 0x18e251cc5e9076e))) (q (q (w 0x1b0251dc6c3076a 0x1ad2360c637076a 0x175a51ec6c30766 0xecc3314a3f8766) (w 0x12c439546639256 0x213c42485bc9257 0x1f6c07289c907ca 0xed43134a418612)) (q (w 0xbac16246278cc2 0x1986072834d065e 0x290e2fb83b50bd1 0x1c042bf859b1371) (w 0x92439a87cc948b 0xcf41aa847907b6 0x16f423984770676 0x291e07281d5061a)))) (q (q (q (w 0xb9c17583011059 0x25c5238a3a9493 0xd342a84a419482 0x16f43968473148f) (w 0x12c407281d5061a 0x18f2520ca4101ca 0x20b2525c6390b0a 0x22ea416c82f124e)) (q (w 0x23cc249824905ee 0x1c042c687110ac2 0x105c1ee85ad0b66 0x214e429837e9177) (w 0x1b8436e85850dc9 0x9f4145882d0db2 0x249c1e488b4924f 0x28543ec833d06aa))) (q (q (w 0x290407280970616 0x292c1da86c6924f 0x178a525ca3b0b0a 0x189c2b0899d07ba) (w 0x6d40dd87010ae2 0x1dfc124859b035a 0x9f410882c5101e 0xcf41ab8a4b1486)) (q (w 0x39422489951476 0x6b44ce892c949b 0x166c38a8231092a 0x158c380851b0ae6) (w 0x4cc10084030ad6 0x1e740fc824901e6 0x228c44b83d903fe 0xb9c5208449149a))))) (q (q (q (q (w 0x26543608097105a 0x158e51d841701ca 0x24b636283b50c75 0x100c11587011441) (w 0x7fc03981330346 0x228c19b82490f3a 0xa941e482c50592 0x290420b85630712)) (q (w 0x25c41682e71476 0x112407289950d82 0x1f322b1c927125a 0x39449385630962) (w 0x213c40b87d88ac7 0xf9c07280970616 0x175a493c5631482 0x1df40dd8607076a))) (q (q (w 0x19c19e83d5019e 0x7fc100833700e2 0x1c240d181fd1446 0x1f3420b875b0c4e) (w 0x111c15882af0962 0xb2421f81730056 0x20b4173828d054e 0x28ec4ca86c1012e)) (q (w 0xf9c0728563124e 0x22ec46342b19482 0x1b744be86e50ac7 0x12b23adc6d90dc2) (w 0x1b844be86e51176 0xedc35c477d8892 0x18ec1db86b69177 0x22ee45d863c924f)))) (q (q (q (w 0x1f1a2b1c47b0ac5 0xed431e4a2186a6 0x3dc39a4a4d8d8e 0x25f41ee858501ef) (w 0x22722c2c6e10dba 0x105c36e897d0892 0x11243f488f28e6b 0x227604c88108fd3)) (q (w 0x14e450a83cb0a09 0x3143d480f101d6 0x227415880e50132 0x228c3ce43cb8562) (w 0x141604c8a2f106e 0x7fc1ea81450299 0x1cc03883370f3a 0xac404c80e50a0a))) (q (q (w 0x9243998494828b 0x1fd419c8663082e 0x4cc07284b107aa 0x1cc0ff82010fba) (w 0x2643ec80750e9e 0xac41e58145147a 0x25c40841459482 0x181c1db8688829b)) (q (w 0xf2e1d9868a8563 0x6d40cf45058d12 0x1ee4fb807a8a73 0xfa438cc0970e31) (w 0xd4c42486410e86 0x209c12c889506aa 0x1cce0a283fd01ca 0x1d0a3eec30b103d)))))))) (q (q (q (q (q (q (q (w 0xc24408c32b07d2 0x1a241db862a903f 0x3941ea8a1491e7 0xe0c05f82b093ef) (w 0xf641a9881f0fba 0x1ccc51a814513ee 0x129c42442b181ca 0x39415889f707b2)) (q (w 0x116a158c733146a 0x10543f084a7836a 0x121c20585b50f92 0x249c1f48449118e) (w 0x16d645d87d1028a 0xd0c30486110841 0x16b424b8495095a 0xf6c231858d0b36))) (q (q (w 0x11ec10885b507da 0x22ec17b83771472 0xce437983330122 0xe6c424824704ae) (w 0xac41c48399072e 0x5140728a350fa2 0x20dc50a42b18e66 0xac4062809901ca)) (q (w 0x1752158c0e50962 0x245c0ff4343947e 0x26403988a30ee6 0x39408683d5066e) (w 0xac44ca8099028a 0xf2c30945b58e66 0x16d407580b71042 0x1ccc15889950132)))) (q (q (q (w 0xf2e03980ea8563 0x16d630983b30c29 0xac407283d11429 0x2252399c9950bab) (w 0xb9c1fe88271092 0x51439980e50562 0x28240a4890e8e67 0x3941a683d31272)) (q (w 0x21640a287330562 0x1f261e5873287a7 0xcdc3e483d70561 0x1ccc04c85d507a6) (w 0x96442543d381ca 0x2641e982e7104e 0xac40a283fd01ca 0xedc33a41458e66))) (q (q (w 0x23ca158c1450c52 0x4cc20743b78fba 0xc2c2e243d3882a 0x175639a86d8881f) (w 0x260c36c85850dc9 0xfa426280e5067a 0x14ee29d837e8e67 0xedc07284b10e66)) (q (w 0x21ac19587408e67 0x103e20783b70e66 0x1b9440b84c50ba9 0xcf41aa884907ea) (w 0x105c3f445d581ca 0x1b944be86dd0db2 0xbdc17f82eb0dc2 0xbfc1fa82ea8db3))))) (q (q (q (q (w 0xbfe1738741102e 0x12c426286d910a5 0xb3c2ea82ff07d2 0x3941db840f05ce) (w 0x18a41da867685ff 0x3dc52543b7828a 0x28ec1ee847b132a 0xd9c4b940f7949a)) (q (w 0x107428f829d04c2 0x166c380857107fe 0x158c18a8207092a 0x28ec20b83dd01ee) (w 0x11ec1db8995098a 0xbfc4968a4d0f9a 0x221c3a640f787d2 0x1c042c687110802))) (q (q (w 0xf7422c857f0b06 0x13142248a3b082e 0x24b41f480f7059e 0x1f3423d83b7132a) (w 0x212207bc2ff149a 0x1e5c44a829d851a 0x1c542e8436781ca 0x10760d681a4881f)) (q (w 0x604389822f081d 0x1c2421f8445088e 0x21243e7813b0c4e 0x82c124851b0e02) (w 0x290c16285a70b36 0xcf41ab829d0e3a 0x26541db86c101ca 0x1a2c1da862a881f)))) (q (q (q (w 0x1d7c3138987088b 0x81c24a85a70a36 0x105c20783d901e6 0x3941b38a3b07ce) (w 0x11ec1db86c1132a 0xbfc07b8a4d0f9a 0x1b0442480e481ef 0x103c44a8994881f)) (q (w 0x81c1db458d85fe 0x175c1da85ca8bab 0x1f8422f81bb076b 0x105c10384950b46) (w 0xbbc173858d1476 0x1f3423d80f7059e 0xedc526899501ca 0x3de07284b105fe))) (q (q (w 0x1c4424b847911c9 0x28e4105833d0aea 0x147c15880e506ae 0xc241c1837f04fa) (w 0x1cac1ed85c501ee 0x249c3e882870486 0x171217fc0f70612 0x1f6c07282ff1306)) (q (w 0x254c07b830906fe 0x213c42485c485ff 0x3dc07283090fb6 0xc3447442ff85fe) (w 0x1054208813303da 0x15d428887110932 0xf6c28f82590af6 0x1e5c12c807b04fa)))))) (q (q (q (q (q (w 0xc343954411867a 0x82c20883e50aeb 0x26541ab834d1486 0x1f3449680f7076e) (w 0x104617f80e50962 0xf9418688a308ed 0x3dc4ca8411112a 0x70c23a441185fe)) (q (w 0x1c4410381eb092a 0x11642c585830a22 0x12c422487cd082e 0x2042a48a3b07ca) (w 0xbac52488490602 0x24b420882cf05ce 0xedc360899501ca 0x1caa208c0f705fe))) (q (q (w 0x166c380856107b6 0x28ec124832b101e 0x290c3cb82c50416 0xcf41ab834d053a) (w 0x10443e680f7076e 0x3944ca86c10962 0x10e423b447585fe 0x175419b806d0b4a)) (q (w 0x11d444a8a3b082e 0x39425887cd01ee 0xbfc4ca82c50492 0x189a21cc0f7061a) (w 0xb0c21e880d1046 0x20419984770492 0xa34416830d1146 0x225451d84170872)))) (q (q (q (w 0x12c43e684750baa 0xedc360814501ca 0xbfc4ca841101ee 0x12c42ea87cc8823) (w 0xed221cc2ff01ca 0x2654072841105de 0x3f426543b585fe 0xed404581bb1486)) (q (w 0x12c43e684170872 0x103c18085491476 0xb3c17382eb1492 0xbfc4ca86c10822) (w 0x1f4207bc0e501ee 0xac407284b1040e 0x7b41e9849485ff 0x16dc2d985110e22))) (q (q (w 0x95c19c88c70102 0x249c15880f70712 0x158c51b43b588f6 0xbfc25887d1076a) (w 0x22ec1c483e9124e 0xe5c1cc82471092 0xed651a80e501ee 0x142c0e1822711e5)) (q (w 0xde404083ed07b6 0xac4199833906ee 0x11ec1cc8a351092 0x1e7a1bcc0f701ca) (w 0x20440688f311b2 0xddc1bd884100da 0x28dc1f3841707da 0x1f441bc824904ae))))) (q (q (q (q (w 0x91c1da82ff0962 0xe6451a88bb0562 0xbfe07280f7072e 0xf9c12388170eb5) (w 0xf24095889504a6 0xe5c1cc83890962 0x4ae07b82ff01ca 0x166c0f5888d0929)) (q (w 0xffc2b587010a22 0x1cac103841707b6 0x95c51b84b10fa2 0x212412386f30492) (w 0x210404083970562 0x1f6c07b80e50732 0x91a158c12b0612 0xc243ed8849057e))) (q (q (w 0xe5c1cc812b0562 0x3da095c0e501ee 0x4ae09580e5079a 0xfa426285631475) (w 0x29343e68389125a 0xac609580f7132a 0xafe07b82a507d9 0x203431388d90889)) (q (w 0x924036820700d6 0xc6c42083330102 0x105c15f82471092 0xedc1b38a3b07ce) (w 0xac43e680f70d82 0x4ac07289951442 0xac607b80e5079a 0xafe07283c901ed)))) (q (q (q (w 0x22541f285990ae9 0xac44ca80f7057e 0x19941f642ff8256 0x3921b3c5990e56) (w 0x11e419443798792 0x228c19984730492 0x105c15f8207061a 0xd9c1ed83e31476)) (q (w 0x1f341db86c101ee 0x3de09582ff0562 0x39407b83530df5 0x12c409589950562) (w 0x4ae40d80f781ca 0xac601380b70e8d 0x146c40a83430b6a 0x3dc33184970b4e))) (q (q (w 0x21241ab885d067a 0x16d215fc0e510b2 0x4ac07280f70f2a 0x1e82095c0e507aa) (w 0xbfe07b80e507aa 0x203c51e830d1141 0x82c42c834d067a 0x216c072835710ba)) (q (w 0xd0a194c7f5028a 0x169c28d88150562 0xf5415f85b50652 0x1fd442e88490416) (w 0x4ac17f885b10b2 0x3941ab80f7028a 0x11241d986c48257 0xde4095420b8fda))))))) (q (q (q (q (q (q (w 0x51410388c48257 0x38c1c142b181ee 0xe6c30d824681c7 0xcda15fc399072e) (w 0x38e18580f701c6 0x4ac07282ff87b2 0xd0e07987a08653 0xca607282bf0651)) (q (w 0xf641b3c1070b69 0xca409580f701ca 0xde604788808257 0x219a1d9c30d116d) (w 0x16d21dac08f0796 0xca442c812b11b6 0xc14143412b81ca 0x3f42e442878486))) (q (q (w 0x1ea4061814e860b 0x51402488f1065e 0x25418f414f81ee 0xf541dbc0f70653) (w 0x1c542e443cb81ca 0x273424a85a70a36 0x188c1e6c61d082e 0xf5440188950796)) (q (w 0x3cc083810b021a 0x51407b88c50256 0x19a441b410b81ca 0xf2e07280f7012a) (w 0xf2c1f2830d1255 0x39409583b7069a 0xed61da80f687a7 0x231410383050799)))) (q (q (q (w 0xb22182c14501ee 0x3b607b80ed052e 0x3b402283050c45 0xf6446d83b50cce) (w 0x4ac262810b01ee 0x3b61e983e901ca 0x126214bc3050bcd 0x17fa182c4971416)) (q (w 0x17421dac6010efe 0xa5c44f83b5102a 0xa5e07280f70dea 0x3dc077832f0e95) (w 0xa5a1dac0e5069a 0x131418285a70a36 0x3dc462880307d2 0x3f43c24297828a))) (q (q (w 0x18142f286eb0cde 0xed40158045052e 0xcf41ab814f1006 0xf4c1f484c501da) (w 0x51407b88c50256 0x1f6a076c10b01ca 0x16120a7c3b70656 0x16e40a7875b135e)) (q (w 0x91437288270cb6 0x4ac072810b01da 0x5a4294802881db 0x43402282cb065e) (w 0x42e072835701ee 0xa340a7c0951059 0xa5e07b80e51086 0xa340c588a30ec1))))) (q (q (q (q (w 0xc1644a83e701ee 0xc1407b814f01c9 0x186c0a7c3b7052e 0xcdc03980eb020e) (w 0xa5e07280f7012a 0x133c0cf813b0d25 0xc142d389ec860b 0x2084038847308f2)) (q (w 0x1bd407b80e503e6 0xf9c410818a83e7 0x11441b832b03e6 0x210c33082c50056) (w 0xf2c1ea829d076a 0x3b414b83571006 0x51407b88c50256 0x146c40a418b81ca))) (q (q (w 0x42c40785dd0b4e 0x91437285fd104e 0xd5c401818b025a 0x3b44628297067a) (w 0x4ac07b814501ca 0x3b441e82fe81db 0xf74456410b81ca 0x1b844be859b062a)) (q (w 0x144c11d877d0b0a 0x205c47188290eee 0x9141fb86e5104e 0xfd409483fb025a) (w 0xee42788145025e 0x3941dd82b306ca 0x14ea0a2c0f701b2 0x51441e810b1306)))) (q (q (q (w 0x3b609580e501da 0x3b407283530559 0x3dc1b380e48217 0x3941a983b68257) (w 0x16741f6820a828b 0xa4c0a2866307ce 0x105c09583d90712 0xac411e810b147a)) (q (w 0x39407683530fea 0x94c0a785b88217 0x90411e80e506a6 0xa52085c10b01da) (w 0xf3c071412b8616 0x39407683530216 0x38e08580f70f42 0x17c076c18d0051))) (q (q (w 0x211c379410b80b6 0x53e2248434828b 0x38e07284b101c5 0x3dc07283d70f41) (w 0x20820c5c50501c6 0x3dc07180e507ae 0x254160418b8316 0x39407b83d107ae)) (q (w 0x1722071c18b01c6 0x20c2fe40e581f2 0x8142dd40f78cfa 0x17c42e881bb0106) (w 0x38c07981110226 0x7ce2a089448317 0x21ca105c0f50bcd 0x20fc50c423b81c6)))))) (q (q (q (q (q (w 0x16641d5424181e6 0x91646583e3055e 0xa5e11e823f0749 0x4042fc80fd0bb1) (w 0x4ec27e81a08203 0xabc518429d81c6 0x27d2158c8cb07c6 0x1f6c44742c187b6)) (q (w 0x24c412283b2858b 0x228443487f8848b 0x4e40f642ff81c6 0x8643b242098412) (w 0xd9e07187b0860b 0x1ab21dac0e30e91 0xa1428f43b785b2 0xeee51686168773))) (q (q (w 0x18ba1e5c0791099 0x38c3d883cd85b2 0xf4e1ed83b8879f 0x2262105c20b0c0d) (w 0x187c14284491332 0x38c27481730c26 0x11e424743d78c1e 0x226450188610ae6)) (q (w 0x9141eb43ed850a 0x91630a83a70792 0x173a1d3c0e307d9 0xcd21ebc5df0276) (w 0x940c2433585ee 0xfb605e87c4830b 0x1a3407d82410c55 0x103e05c87928483)))) (q (q (q (w 0xee4256888507e5 0x15043f085770b5a 0x1124142836f0a8e 0x25ec16243f381c6) (w 0x1f8a162c3a10746 0x1e342bf85ad0782 0xb6422485790ae2 0xb041dc43c181c6)) (q (w 0xbdc162868d0782 0x1a2434a869907e6 0xb061fe83890d22 0x11b41e0c0e30aad) (w 0x26fa208c2f70712 0x1e640e188c90992 0x1aec33a83c111b6 0xf0607183890d66))) (q (q (w 0xab61e482ad11b5 0xab436e83f30dc9 0x104416243c18782 0xe241e042c587ea) (w 0xb1439582f707fa 0x1dba162c3ed0742 0xb1425943c1817a 0x20ca160c2450582)) (q (w 0x1e342bf893b045e 0x8be16c85790ae2 0x20cc00f81f30afd 0x157c27a887f02ee) (w 0x8bc28f843507c2 0x1a34142844905b2 0x191434486950d1e 0x12c41e0819107fa))))) (q (q (w 0x914160838908c2 0x3fc461853082ef 0x38c35786750bea 0x38c16c82ba83e7) (w 0x28641ae83b4845f 0x112441983a90afe 0xbc14281b505b2 0x38c34486950d1a)) (w 0xb161c484b10782 0x17e40da803f1055 0x38c33c88070c66 0xed631985f901ea)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(8,59485062437019639940388342522091995207),(23,11677712430),(32,193138595101796550231355113478),(50,120957017759884),(59,7859258829188887683222),(61,1117019716349272262),(83,6789108968389319205000),(90,981834198602039302),(113,95),(114,85771570913311),(115,1360181105307025455),(116,720663361889706126),(118,112162065580173),(123,1031424380426772503),(128,123155504037921),(133,62871669612204502599975048),(143,513446644826587142),(145,222108060024866),(147,14496194583),(149,128657558978714),(160,436899197002973215),(161,10847144907794660253719),(162,73450766964291902237212876),(163,1121523315976298665),(165,1040455772629549230),(166,126458535723191),(167,199018785882154),(168,127005942538415),(171,13873608934620693921833),(178,128104850071694),(180,62871485144761566481203340),(187,601709589776533446839749697627),(188,163834346430474),(194,8633859946850014077069),(195,16309305499),(196,1026919682966642856),(197,68008940267284168001904671),(199,129207784317098),(216,1657391190573965353),(223,824254950418817166),(224,101716705263788),(226,2435213440149367111686),(227,20536246323),(230,1121529913046163637),(249,554659403994859957114383220783),(250,828762946816860199),(260,11437526317883373985814),(261,86871888822305),(265,544992735825428536),(272,423388948615282714),(273,102816686727338),(278,544999333834850398),(279,1504255607157866510),(285,53332488683552),(288,123157785845793),(290,1094496220117319836),(295,1468216364308684806),(296,827042477460491789297842208840),(298,1121523315976560841),(301,126458334396616),(309,8670996655768945770638),(311,15638012054),(314,111838699131638170830815314),(315,114910240571529),(316,12349530278),(319,57491443542417847953778846112267059206),(320,213858098962442),(323,8966171583096624423118),(330,1053962723422486682),(331,123160135155913),(334,463901001343385614),(339,129207784546474),(340,10551893412126692425745),(342,1040456873349456029),(344,73450914551758039910400206),(351,123709890977992),(352,614091710363206884592988045403),(354,616567590441732600897222189147),(373,1026944424327389391),(374,1026937277300465809),(381,111838108835827811588194388),(382,219909976653907),(383,57494141456989209125374666671209021531),(386,136901480038553),(391,133605428519099),(396,1026940026213752974),(398,134706416476340),(399,16309223574),(402,423355959239458838),(404,16309223583),(410,118757322809415),(417,14698143777),(420,1116994972370608217),(421,297135835857880420980431011864),(428,16711803081),(431,1026944424662892697),(432,8412665670396320243912),(433,14942313105852063088706),(435,53332488618016),(436,1026942225773822109),(440,11437823565354385104934),(444,96217938993297),(467,1094433539497877583),(468,3984933619667954950176),(470,1585320401255530513),(471,53332488683599),(472,29319845686869884500394006),(473,1094501167785427144),(474,554662728540890951928263598127),(475,981897974974726225),(476,1630361895557619791),(477,123155906789409),(479,450385254390497290),(480,16308986013),(485,972865490979594376),(486,927828391167139870),(487,7600770180441948028958),(489,1630427866859266127),(491,8486322008206566809616),(495,194620672491619),(496,194621209362531),(498,15705358563),(499,16242229475),(500,16242262243),(515,75264229494205337832972438),(519,102815008792729),(521,1094503917571063974),(526,96218677297201),(528,4464603015927093018658),(529,4427691511731091472418),(530,136904701657289),(532,128108541313192),(533,136355079848104),(549,269903271019614747955890028578),(550,202317119479885),(551,522480785271013458),(552,15906472108),(563,1878064824006098994),(577,1675405039932162132),(578,125359158403281),(579,1117019716348993711),(580,1116992770998689846),(581,136355885252788),(584,13577348622738778431536),(593,1121523315976560825),(595,202317388120111),(599,3539038),(602,1751936541212622854),(603,1666398390298755122),(604,1769950939722104838),(605,87971601793177),(606,51680335159311),(607,213311967002658),(608,513465336524505122),(609,1823994135250550790),(610,136354945843407),(611,224856839094306),(612,3449143),(614,3514655),(615,3547439),(616,63474139989883294159470606),(617,68917073743777711762178193),(618,3514649),(619,3547417),(620,936862535503691847),(621,3383583),(623,8486511180284925698087),(624,3547423),(625,15503843417),(626,3187043),(627,3186983),(628,1532074),(629,3186987),(631,932332544577454225),(635,3383599),(640,1040432131183337622),(641,3186995),(643,27203745824149071724765199),(644,3383607),(646,355810211233259542),(648,3547447),(649,127558852821199),(653,3547457),(654,436900847076106272),(655,199018786078794),(656,1040456872140914830),(657,118761350357193),(658,15052993570294320398402),(662,3023183),(664,1441182120482701337),(665,3514703),(667,1058466323519676623),(668,166029410222094),(671,3514715),(672,3383643),(673,3416411),(674,136904500256972),(676,127008090243279),(677,1728699),(678,74962366992199753001402566),(680,136355885252793),(682,10551974489564368805902),(685,58830180974640),(688,1612355193965133894),(690,8707921672962785788108),(691,1745049),(692,1558298803491651610),(694,1842029978868023330),(695,1008919575893114961),(697,3416427),(699,3481963),(702,14496096279),(707,32342455320769489149427718),(711,3416435),(712,3449203),(713,1058459725644046478),(714,63140763971218915807341201539184787522),(716,133605831188693),(719,29319698112943136233275424),(720,53332421574688),(722,16376553623),(724,133605831123122),(725,23879015370781403396653070),(727,63778922938460),(728,4464548966684518973472),(732,8634058125577939419334),(734,16309223607),(735,102816619479190),(736,14496743495),(737,3506270),(742,3911160127231346622474),(800,1058460275534569670),(815,100062068129825),(820,15503843483),(821,194070782279728),(891,1504255607157899334),(892,129758144053347),(893,133605159985353),(894,8412701696994047139994),(895,11142049619144025038865),(897,14497235097),(898,1532055),(899,1040455222873432206),(900,1058459725644292241),(901,133606166618271),(902,28411823012470417455759374),(903,4021768550024229486626),(904,3449209),(907,1094503914618151085),(908,16309076151),(909,125358889861273),(911,1040456872946253974),(912,2892123),(913,423355959239426062),(914,3383390),(915,133605831172274),(916,1094500068474699926),(917,1117026313418997970),(918,133603012305055),(919,1094503917571096746),(920,436900846807679008),(923,30226244885683271100596258),(924,544999332895195192),(925,3481959),(926,4243233078744483151910),(927,8966153550553756844182),(928,1058466873409683663),(929,9150625517433353994438),(930,133605428519114),(933,8412692695292820635790),(935,14161477815),(936,133603012305049),(937,8966158066798841749654),(938,8634058125027915120782),(939,11142297321521979711530),(940,1094477526137757846),(942,133603213631658),(943,175925618925600),(945,16308986015),(947,108205613165563492789141574),(948,14496784534),(949,123155906691105),(950,124523823969273488976773152),(951,16308986010),(952,1013406134097330321),(953,100615985512590),(954,1396182408629731366),(956,58830852178000),(957,1026942225169916054),(960,544987235649716256),(961,914316493377454158),(963,1044962122311065775),(964,932341340871843994),(965,10671571086),(966,3514721),(967,3579082724899838877728),(968,3481935),(971,127007553347786),(972,3440734),(973,3481903),(974,1035928531555958934),(977,3800452647788931833870),(978,3416445),(979,1117015865104793657),(980,932341340804694166),(981,14315123807345938333762),(982,12550791341),(983,102815075917977),(985,1589797059895312398),(986,14698610838),(987,1062978718233223343),(988,1094504467595583658),(989,1040432681274695830),(990,3383631),(991,2892111),(992,1094503917571162290),(993,114363102470286),(994,133603213631642),(995,14497210569),(997,1040432130981970062),(999,1612355193964904486),(1001,113259362132049),(1002,8633787858466026315806),(1003,8634085096041432768608),(1004,126457931743382),(1006,14765744315),(1007,102816686727321),(1008,3481969),(1009,1657383493724545103),(1010,136351858475181),(1011,8486484158686758821927),(1013,12550750259),(1014,128656685768782),(1015,87971601817750),(1016,102816753819802),(1017,1657381842778980369),(1019,3689646074309831114758),(1020,1094503917571113162),(1021,837748151007035408),(1022,1116979576859156510),(1023,1117021357562339383),(1024,1053944579131490446),(1025,136349642858551),(1026,129207784538314),(1028,129207382008015),(1029,13208332681418425950255),(1032,614091408131751984783917998280),(1033,409871001766641678),(1036,14698496187),(1038,125358017413273),(1040,12550668447),(1041,1035927981598785678),(1042,1058469622188712090),(1043,15369625702),(1047,123708951306390),(1048,127008761307302),(1049,202317320814640),(1050,3449191),(1052,1504255607157899278),(1053,297262867059654662),(1054,1026944424931451080),(1057,936862535503962271),(1058,120410617782426),(1060,125359426838732),(1062,972865490711117960),(1063,1058469622188753101),(1064,8486430115490425069607),(1066,1914089222441615402),(1067,8560329705972183711912),(1071,133603213631654),(1072,481935743771099215),(1073,1769627),(1074,133605361385622),(1077,1058466322915647686),(1078,6715263390866586460175),(1079,124807925784691),(1080,544998783139381304),(1082,133605428519128),(1083,208914994782300),(1084,53332421525578),(1085,3800479675433942835210),(1086,127007687565462),(1087,224856839168034),(1089,932332544308986001),(1090,202318260568105),(1092,1099011914909311159),(1093,1657384043413250121),(1096,1657384043480358991),(1097,436900846807670816),(1098,15503917263),(1099,1769670),(1100,3407966),(1101,1666456668710273139),(1102,1035948324644380831),(1103,123707608785053),(1104,74962366992199753001500882),(1105,1769651),(1106,1094504467595583690),(1107,136905641050262),(1108,544999333499224152),(1109,118760544854169),(1111,133605831123154),(1112,3473502),(1113,423369154989801494),(1114,14765744330),(1115,1035946675645563080),(1116,120960977617053),(1118,12349530290),(1119,114363101986891),(1120,981863890114289680),(1122,12215115830),(1126,133603213525146),(1127,226503153811488),(1128,101167351980187),(1129,133605361270971),(1130,123708346933398),(1131,122407096840658888262115334),(1132,1058448728716075162),(1133,1026944424931295389),(1134,986402128183607439),(1135,136351656902713),(1136,100948885029553636389298190),(1137,9150404814659709632569),(1139,129205167055002),(1141,1044962122311000233),(1142,12214255646),(1143,1013412731167154318),(1146,240188780772735502628699062304),(1147,120410617757847),(1148,164383699566626),(1149,423364756406353958),(1150,986391134678106271),(1151,1121523865061097589),(1152,1896072624640639014),(1153,120407261962393),(1154,127558852665510),(1155,810742502202261534),(1156,10067058759),(1157,1693419988063158328),(1158,1094498966815842487),(1160,1094503917638443174),(1161,123155973890144),(1162,1013397337601654926),(1164,63476206412576951104569487),(1165,1099011915513651410),(1166,12322906976431257542726),(1167,10738720925),(1168,133606099501206),(1169,833262699832221838),(1170,6899906538516784529551),(1172,119857237205085),(1175,8486321992267675230262),(1176,121510666248348),(1177,123159933321309),(1178,14161502362),(1179,128653464543262),(1180,1026944424327389329),(1181,1585320401323024416),(1182,1657391190574424112),(1183,1657391190574424111),(1184,65289410570967669760229521),(1185,481935193277063182),(1186,12765628834750780792858),(1187,990912328639144093),(1188,981871586695684126),(1189,932356185285451857),(1190,74961924229792541808378024),(1191,614089292400864661346956189867),(1192,9150679559526484951190),(1194,1058466322915647630),(1195,1013423729169260689),(1196,436900844592824345),(1197,102816619421838),(1198,927841585306673206),(1199,1026944424931451097),(1200,7600878300365559554063),(1201,28723388447),(1202,15101018232),(1203,13208386729564038815782),(1204,100616052662429),(1205,1117019716348870822),(1206,129207784276011),(1207,1117025763930816617),(1208,1117021365884239977),(1210,1040432681274695839),(1211,13355924648408021327914),(1212,8634067138824910782668),(1213,1026944424931434653),(1214,136355684065397),(1215,450401197510451240),(1216,124806650757288),(1217,8412728727938801459403),(1218,1693419988130259000),(1219,15772115119),(1220,990912328102273181),(1221,30226244885683271100669986),(1222,12282380454),(1223,1040432131183337627),(1224,12550865079),(1225,128657893728352),(1227,69518842685763405895426071),(1229,1035926881885814886),(1230,896331460222980056011221336171),(1231,9150620988537844391975),(1232,6125535308259708666850682482212870),(1233,136355885293753),(1234,134156727550135),(1235,8265069139324829949967),(1236,1099011913835569335),(1237,481936842477142033),(1238,14942313113000029519938),(1240,1630397080600928330),(1241,11143175551486863466534),(1242,15052993577442286829634),(1243,12550840477),(1244,13873608934619888418864),(1245,788217906391629969),(1246,1914089222441812010),(1248,117570471175457090184601610),(1249,247617327407619545277181337634),(1250,14942159963120948469775),(1251,30225580672274634029391887),(1252,133605831172279),(1253,101167352111273),(1255,136351656935481),(1256,1002758937318736161087940681743),(1257,788225053955334286),(1258,842269349196734606),(1259,1842038774759366690),(1260,792372905794208177751364730894),(1261,30226724577590381214236706),(1262,66498483964537087903039633),(1263,2914887322415409610766),(1264,544987235649708064),(1265,85771571437601),(1266,1117005969499996217),(1267,1053962166686457949),(1268,65288783422209257534333078),(1269,108203104088588605979025455),(1270,13873068562593491091512),(1271,927843788423290895),(1272,86871619936289),(1273,1040456322586566806),(1276,127008090218646),(1277,544992186069614648),(1278,8670987648569691291822),(1279,1657391190507315248),(1280,1657383493254381585),(1281,63778855829596),(1282,98967590600860),(1283,85771571437649),(1286,74962330076133125312413752),(1287,108206535633400155970789474),(1288,68915671633582329186009230),(1289,16308961463),(1290,14698610871),(1291,166029410254886),(1293,824246153520562321),(1294,126456388051118),(1295,129207784661199),(1297,116010759012502),(1298,2031713),(1299,12550856858),(1300,12550856761),(1301,5792971277609987088524),(1305,125904685375521),(1314,1616858793659269168),(1315,1117027412863557817),(1316,8966144564246968131734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565266,get4 s2565266 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565266 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91416081770589 0xb061e0868a82ef 0x1a520bbc24502ee 0xf041c4868910c2) (w 0xf942cc872b05ee 0x914160824502ee 0x1a541c483a68583 0x12c416042c58d12)) (q (w 0x9141e082c4874f 0x1e9420c8594858b 0x1a7444c83af0ef2 0x38c16c84490d7e) (w 0xe9c1d286bd0532 0x12342cc84610712 0xb1436186c50d5a 0x5de0bb83e50582))) (q (q (w 0x1492160ca250d19 0x105c49e887f089a 0x27b434984810952 0x150c2bf859b05fe) (w 0x19c410388990e4a 0x1a1c34786450d22 0x9742de80e30d32 0xe841d1897b11b6)) (q (w 0x5dc34882450712 0x22da162c2c10d12 0x233217fc31b0642 0xf04122431b8172) (w 0xabc15287b68643 0xb1619082c48743 0x90449d43a78962 0x1a2434687250a9e)))) (q (q (q (w 0x38c1d382450712 0x2e438280f08483 0xac0da819c875f 0xbc18d8173075e) (w 0xc6e07184af099e 0xf3c49d803f0f65 0xc6c1da81b513e2 0xecc19e835d03e6)) (q (w 0x38c0b9802f0712 0x91412083a10886 0xe9415282af058a 0xa5c0bb82b105fe) (w 0x126c4d24177874e 0x5dc0f9c5bd0942 0xc843454177858a 0x38c28e417782ee))) (q (q (w 0x38c4f086d48483 0x19e407d8628848b 0x8860718220852f 0x372072c0e50c0d) (w 0x38c07040dd81c6 0xabe07183c681c3 0x37a158c0e30785 0x38c1b940df81c6)) (q (w 0xbfe071836e858b 0xdd218dc0e30789 0x38c3b6432181c6 0xae607182b886df) (w 0xada15dc0e30575 0x38c15e42b781c6 0xdce0718722857b 0x21c21bac0e30e19))))) (q (q (q (q (w 0x38c45943a181c6 0xe9e0718724874b 0x8b21d7c0e30e71 0x38c257422d81c6) (w 0xed607187988767 0x170a1e1c0e31131 0x38c45843c581c6 0x9460718250878f)) (q (w 0xba192c0e30649 0x38c398402f81c6 0xfb60718778879f 0x113a1f9c0e30e79) (w 0x38c4ac441181c6 0x110e07188a88873 0x1e02222c0e30b5d 0x38c4d5444d81c6))) (q (q (w 0x11b6071855a889f 0x1e8a23ac0e311f5 0x38c25e448f81c6 0x12f607189e0895f) (w 0x27ea265c0e31419 0x38c50144f181c6 0x13f607188e089eb 0x224a109c0e30425)) (q (w 0x38c2d8450581c6 0x38e07188f48a17 0xba28ec53f0789 0x6a40174529834e) (w 0x150e01980e08a77 0x22522abc28b0f2d 0x1e5c174855b8a8a 0x158e2be82ba85d3)))) (q (q (q (w 0x14922b8c4b10da5 0xba1a0c341068e 0x15d6100834782a2 0x22f22bcc1b50cd9) (w 0xa8422e41c98392 0xb7c2a7857f0636 0x15f601f82ba8af7 0x7e419b81db0639)) (q (w 0x9bc21441db894a 0x14643c682b084df 0x340aa87f6863b 0x37c0cf819d003e) (w 0x3627084cf01c2 0xc6a214c30b10f9 0x57421145858f7e 0x146c00682308847))) (q (q (w 0x146c26789d8801b 0x18f43f786208b17 0x180c04780f301f6 0x23e07d80ff0c7a) (w 0x186054848500c1 0x12ea2c6c4e10765 0x18f434b84bb8172 0x178c079862101f2)) (q (w 0x89c03680a88b33 0x5434b80bd00f2 0x1b8431088db0792 0x166404786d301e6) (w 0x168e1ab83d88b3b 0x23c369859d01e6 0x16be03580a88b4f 0x1fc2d7805901ad)))))) (q (q (q (q (q (w 0x16bc03f80d08b5f 0x169c1e889390c42 0x1b4c370859d01e6 0x1a5a2ccc599011e) (w 0x3d431e8621113e 0x23c36985990c06 0xabc3df82ba811f 0x9b4435459985b2)) (q (w 0x6dc37f427384e6 0x16761c782fe836f 0x13f22d3c7550599 0x13f616d831b0f7e) (w 0x37a2d7c2a50525 0xcda29ac53509c2 0x14d415c45b180d2 0x16ce1d388ce8a6b))) (q (q (w 0xc6a2dac5910769 0x6ec22e45b78712 0x16cc3f084908b77 0x5f44e94491878e) (w 0x119e23383c282fb 0xf1a2e1c291070d 0xe8c4ee45c590aa 0x17761c782b08bab)) (q (w 0x10ca2efc577078d 0xc6a313c51f12fe 0x13040f4465b85ca 0x16cc1d981b90a22) (w 0x198e16c82ae8cc3 0xf12332c1bb1401 0xa142e246678a66 0x1b061c783668cdf)))) (q (q (q (w 0xb4e16b82d30a49 0x8c40ac80050fed 0x1112002c0e10142 0x94c46d40a188f6) (w 0x54014805a82b3 0x177c21b4029854a 0x177e103869885af 0x56415285670755)) (q (w 0xb2c4ab835707b2 0x20f20acc2ef008e 0xd7c1ec839b0052 0x6f40ac82ef0516) (w 0x2072014c957008e 0x7020acc3d9054a 0x1e402d80af031a 0xb0c0ac8931002a))) (q (q (w 0xbbc1ab83d90052 0x70404487e482b3 0xeaa044c0af0152 0x154044832700f2) (w 0x12c415281590596 0xa4177835707b2 0x16c161833282b3 0xddc41e80ed002a)) (q (w 0xa2c1af83d90736 0x16c2076c2ef02b2 0x12c41e4808900c6 0xbbc16480550b46) (w 0x2502014c0ed0052 0x20c1ba4055821e 0x2f40664063840a 0x3b601f82bc8113))))) (q (q (q (q (w 0x5660d681b50a75 0x11b20c6c9010769 0x3d431941bd85b2 0x1b3a0e0c9f10bf2) (w 0x6d441943278fae 0xdde4a4863286eb 0x1b321d5c03f0c71 0x1f4c2b745a39466)) (q (w 0x16c61bb83668adf 0xaea220c1810881 0x99c21146d985ba 0x20cc20e802e84cf) (w 0x1ac077441d86ea 0xb2a379c0490f12 0x1c62151c2cd0546 0x1cc3e246f584b2))) (q (q (w 0x1cec1e346ff9352 0x24341ed818c8e03 0x63635a86bb082e 0x4cc0c6849d0dfd) (w 0x152c3a9833a831b 0x7e20c6c1f1031a 0x217c0e9818d0e0a 0x12c17785b8831b)) (q (w 0x154412185010f82 0x10242d3849d0966 0x1d8c38b80c90e7e 0x11ac4c087c50f5a) (w 0x7e40b086ff03ba 0x7e448681d303fe 0x6360c6809703a6 0x25e20eec1d103ed)))) (q (q (q (w 0xf920f8c93905de 0x7de393830913e6 0x17520fcc0b71435 0x45401441ff8226) (w 0x18e07a80628053 0x132a204c48d1449 0x81c314446b891a 0x17dc0418676893b)) (q (w 0x17c410886988997 0xc340eb84768b4f 0x175604183248b73 0x18fa37fc1bb0921) (w 0x177c338470d893a 0x18e44c2863e8bbf 0x122e191848a8e27 0xf2a053c08b014d))) (q (q (w 0x16c431947158e36 0x1c664d386328e2f 0x8c22aac02b0aa9 0x1494091887f041a) (w 0x10fa1b1c34b06c6 0x185a2d7c3d90b5e 0xac15e471d93c6 0xabc16a89b48e47)) (q (w 0x1e404442d58562 0x1bd41f284768113 0x1bba392c1d5061a 0x106432b86ab0896) (w 0x11741f784170836 0x14744a2444b88be 0x1cce14282b88e63 0x173a39ac2050bed))))))) (q (q (q (q (q (q (w 0xb742dd473981f2 0x1cfe0da845c8e7b 0x1b52008c01107fd 0x179a3a3c6bb0a0a) (w 0xa7c21847498422 0x554200429b8536 0x7544c7429f82ba 0xc041a883368e9b)) (q (w 0xc0618088ae8ea7 0x1d5634a83dd0d25 0x91a3adc92f0d01 0x5e2139c53704e6) (w 0x1ce4314453789e6 0x102c24f807a8e73 0xc1c1b488b88817 0x6cc018800c860f))) (q (q (w 0x1b44193851e8063 0x1c4e3fe87128ec3 0x1ba437889ff0dd9 0x181407a863e8dd3) (w 0xc601883b28ec7 0x1d96037806b0b85 0x1d43b6c2270c1d 0xd5c048833700e6)) (q (w 0xba3bbc3bb0416 0x1de63af860f0f5a 0x179a3bec9910c1d 0x1dfe07980ff0f5e) (w 0xb64113807509a1 0x3c401580450c26 0x30c4108119012a 0x134625886170efe)))) (q (q (q (w 0xd743c0c8a3044d 0x134630780c309a2 0x239c0b981b7005d 0x1f84419861f09d2) (w 0x281c2ac8553099e 0x17240dd84b10c2e 0xe243ee8928836f 0x281c0db831b0aa7)) (q (w 0x12c41dd86070c2e 0x12c42a98616836f 0x12c41dd861706ce 0x17122a9c60f09a2) (w 0x187c22484e902e6 0x11c164827d11ce 0x80c4e341b7836e 0x6d41d985b3001a))) (q (q (w 0x17140db802e8b8b 0x183430886090c32 0xb3c1dd86070efa 0x12c430b82d90c26) (w 0x6de268860f0aa6 0x9f41e2853f0589 0x281c30980470592 0xbc0a082cf05b2)) (q (w 0x184430486190b8a 0x1df430684b10c2e 0x2c406486151266 0x134430383bb036e) (w 0x14a20dbc60f0962 0x184a162c1ad036a 0x1e3449d831b1296 0x12c430b87790a32))))) (q (q (q (q (w 0x185c3bf81b70402 0x46441044d18962 0x8740b08a110086 0x6dc258861b140a) (w 0x46406187f08233 0x179a268c1b709a2 0x86c058860d0baa 0x86e0db87f1042a)) (q (w 0x2844041802b06e5 0x8740b0860d0bce 0x86c3d68a05042e 0x186c26886070776) (w 0x13a210dc1b70962 0xb24015819d02e6 0x13dc3c6831b059e 0x1d7c30985150a32))) (q (q (w 0x80425886170f1e 0x86c01781b5036e 0x8763bf83ba8437 0x183c25886170436) (w 0x185c45a89288437 0x86e10d83890962 0x13460db84a110c5 0x147630a851d0ad1)) (q (w 0xbc502802b1245 0x1d7c3bc80df035a 0x80428d84e10462 0x13443f883b3036e) (w 0x1722268c1b70c0e 0x184c3c180450cca 0x11613e802b1072 0x2040e881eb0c19)))) (q (q (q (w 0x89c0e1804501e2 0x1f842b48615018e 0x145c28487bd0a82 0x80425886170a2a) (w 0x11610d827d036e 0x1d7c3bc8119005d 0x13440db8201008a 0x1fc4063851c808b)) (q (w 0x12c430b84d1008a 0x11610d827d036e 0x466258821d0c2d 0x228a10dc1b50b65) (w 0x11405882270942 0xc7a022c1b70232 0x11430741198b4a 0x6d424883ce808b))) (q (q (w 0xebc19e88a2836f 0xc34237847708f2 0x7540228623139e 0x25aa10ec30d08ee) (w 0x10aa0b7c40d02de 0x184a0b8c27b02e2 0x21441d427b808e 0x273c02181ed0c0e)) (q (w 0xb140a485c90c1a 0x11b4099860b0376 0x114308841d06ea 0xc5425642c582e6) (w 0x131c2928481075e 0x273a18fc3a70b5a 0x107610087490ea2 0xc7a215c0450c46)))))) (q (q (q (q (q (w 0xe9c2bf845b083e 0x1204132898a863f 0xc7c22b822d0426 0x182430c82c50536) (w 0x15fc02286230c22 0x8c1da84c9074e 0xf1c2bb84330a3e 0x15fc21588850892)) (q (w 0x10b422483e5074e 0x8741ed80450c46 0x1724169827a8537 0x6ec0ac887f0c16) (w 0x186422d893f08b2 0x188c20b86110c12 0x261418b84a9008a 0x15fc022862309e2))) (q (q (w 0x4cc20e83a70b36 0x105c1da88350802 0xa6c30f83e30c3a 0x8741ed80450c46) (w 0x1db4382876882b3 0x87619e88a30c1e 0x9ee1d984cf0a71 0x183a14dc58b0765)) (q (w 0x8043a489cf0fbe 0x1c1a162c0450c46 0xb141d0441d808e 0x56431080450c46) (w 0x126c48d4045843a 0x209c151824682b3 0x1c8417f421d84b2 0x41e08389688547)))) (q (q (q (w 0x1fca162c10d1375 0x25dc329442b8a5a 0x1aba090c11d0242 0xc6a219c6d10e62) (w 0x81c330446f8cd6 0x1e1c20686830266 0x6d420a896f0cda 0x1b7c32a846d07da)) (q (w 0x1246378842d07d2 0x267424082d30d71 0x21fc33685e3045a 0x6b40da81bb08ae) (w 0x112436f86a90caa 0x86c33642d3859e 0x11d40b982228903 0x19b40da81dd0266))) (q (q (w 0x10e410086830d2e 0x3fc33681b50436 0x8342d942238c06 0x23c240449b835e) (w 0x1bc411185708903 0x88e30184810422 0x12ec31e89c50019 0x1a5c09186210222)) (q (w 0x1954378820f0af2 0x88c33686df0d52 0x12c404784810766 0x34c0c282288903) (w 0x2ba069c10f0182 0x5419e805b0196 0xe741b4823b05da 0x43c13580d30712))))) (q (q (q (q (w 0x88c37086210182 0xac10d82010da6 0xecc006803f0d72 0x120404781b50d52) (w 0x1a5c33686df0caa 0xd8c18b887680b7 0xe3c0a089b304ca 0x48c0aa820f0bba)) (q (w 0xf1c3cd83c50f1a 0x15ec28a83c30f4a 0x1b1c10d86d3074e 0x3402d89c509e6) (w 0x23c0da86a90766 0x195433686df0902 0xe242c282b880b7 0x2be1c3838304fa))) (q (q (w 0x9f42a785b706fd 0x2c406f853509b6 0x195401840af815e 0x23c33686df0d52) (w 0x15a202dc05b0bc6 0x103c31040d384fa 0x16c31e82230d2e 0x43e082891e80b7)) (q (w 0x50610381510d05 0x26d20a8c1d90a01 0x48a0aac26910fe 0x56e36f865502b6) (w 0xe9c2bf84ab08b9 0xd9c35489ad02b6 0x11620adc6df011e 0x15fc0ad81858956)))) (q (q (q (w 0x56e0478367074e 0x15fc0ad82690309 0x23c1b383cf074e 0x16c4c3869682b7) (w 0x11244c386ec830b 0x1b7c354857b0b2a 0xe9c34b85ad00b6 0x56c1de8265011e)) (q (w 0x102437841d9891a 0x26c437641d983b2 0x30413e88e70452 0x1b1c1c484ab1312) (w 0x1a5c0ec85a10476 0xf1c2bb805b0c42 0x5242df41d9811e 0x10d40c286ec8447))) (q (q (w 0xb240d3827d02e6 0x115435c85e3008e 0x7640d682d905ca 0xb3c1e3857700b6) (w 0x50402d415b82b6 0xb9c32041418402 0x504169823083b3 0x23c25886f10922)) (q (w 0xf1c2bb815b0da6 0x61437683a70a2a 0x251c41288108283 0x6161aa83530182) (w 0x1b4c04784b10921 0xcc2b1408f82b6 0xb4c04742e78a86 0x1a5c4c386ed0dd2)))))))) (q (q (q (q (q (q (q (w 0x1b4c02d84b10de2 0x15dc1d3857f02b6 0x1b6202dc141078e 0x114c23a408f8856) (w 0x5061e3873b12ce 0x18140adc47b0885 0xf6c39d83fe85a7 0xb4c02d872b078e)) (q (w 0x92419585ff082e 0xcf414686410f2e 0x18141a685fd1092 0x237a169c5f506aa) (w 0x181419e84f10e4a 0xdfe2ff85f506aa 0xbac1e3873b141d 0x18141a685fd0bea))) (q (q (w 0x694017438786aa 0x97c22581ad0326 0x10042b081730266 0x15fc39d801105ae) (w 0xe9c1e3847d04fa 0xf7420b8443070e 0x17ec2ff837f00b6 0xa641aa8605067a)) (q (w 0x69630085fd1092 0x15dc03d83db0a3d 0x9643008355078e 0xbac0d2879704fa) (w 0xb4c2fe85f5069a 0xd342fe85f505d6 0x18140ad805a834b 0x1d6419689a882b7)))) (q (q (q (w 0x11e410088df0be2 0xcf40ad844309e2 0x56e1aa86050bfe 0x12fc17c84e504e9) (w 0x1cda12fc47b0842 0x17ac12f80a10722 0xed42c885fb0be6 0x1ea12fc41f02ba)) (q (w 0xbdc195846307b6 0x124c12f85f7109e 0xe9c1da859b0b22 0xcf402d847b0742) (w 0x10b42fe88490532 0xd54302815b07fa 0x153419588a084bf 0xd4c1aa85fd04be))) (q (q (w 0x247212fc15b069a 0x1d0c1e382490f22 0x15dc1e9427585ba 0x5a213ac3c704ea) (w 0xf6c20582490e46 0xa143c885770772 0x171a0b4c027078e 0xd4c2f3816904ea)) (q (w 0x6941aa85fd1092 0x97c30083d507a2 0x251c184818482d3 0xf242fe88490be2) (w 0x56c02281690bee 0x5a6333891c82b7 0xac024808f0be9 0x12c4302895b082e))))) (q (q (q (q (w 0x171c0dd82230bfe 0x26419c87710492 0xc7a047c15b0bde 0x1804224846d05c2) (w 0x171c2018139130e 0x17ac19c87710492 0x29140ad85fb0be6 0x181420b808f1006)) (q (w 0x2364300408f8962 0x17d403a80c3089e 0x6ec04785ff13f2 0x25419b87710b8e) (w 0x80410d408f82b6 0x13444a8a1c830b 0x225424785fe834b 0xac2f681b5009a))) (q (q (w 0x30c07881a50bde 0x56c0478095009e 0x171c0868820809b 0x5da026c5f1009a) (w 0x17f41cd88db0df6 0xee2027c5e702b6 0x235c13f408f87ba 0x67c09b813d0246)) (q (w 0x261c2f681b5007e 0x133c2b9808f0c02 0xf141d983c30a7e 0xab43e385ff0bea) (w 0x17dc12e804f00b6 0x17ac2f3839b11b6 0x56c2fe85fb0be6 0xe242f8804d0bd2)))) (q (q (q (w 0x5a41248896809f 0xbc42fa81f10bee 0x56c02785fd05de 0x16f402d408f885a) (w 0x4de08985e6821b 0x13c047813d87b2 0x108422f408f82b6 0x17ac1d3857f08ba)) (q (w 0x5a618886050be6 0x6d40d2c987005d 0x4dc1ec893902d2 0x56c2fe808f0c02) (w 0x23e258804f0be2 0x13c04782cf0279 0x28a42d9404f82b6 0x18140dd844d0bde))) (q (q (w 0x12c402785c701f2 0x13602685e90be2 0x1eaa027c41300b5 0x179a047c38b071a) (w 0x3cc2fc89f1123e 0xe742a28144826f 0x1c9c02d413d873e 0x173c019867482b7)) (q (w 0x5a6041804c8067 0x52a0f8c47700b5 0x11c402d42238322 0x9d62c680de84bf) (w 0xb7437789430d91 0x1aec1138075052a 0x261c02480c30056 0x16a13fc0430bca)))))) (q (q (q (q (q (w 0x248402d4299919a 0xb8601f827485a7 0xbae2e580f50b8d 0xbac07e80f90bd1) (w 0xbae3dc805a81fb 0x16a184c30900b5 0x11cc02d41cf839e 0xcae1f1805a863f)) (q (w 0xfa20ebc1d700b5 0xc3402d432d88c2 0x74e0e9805a861b 0xf9a0eac1d500b5) (w 0x1cac02d435388c2 0xe1e450805a86ff 0x16a1c5c72d00b5 0x229402d438d8b52))) (q (q (w 0xee6469805a873b 0x16a1dec7f900b5 0x1dbc02d41cd839a 0xf46230897c8793) (w 0x16a1e9c88900b5 0x219402d43e38eba 0xfa6394805a87cf 0x16a200c72f00b5)) (q (w 0xc3c02d440b92a2 0x104e230846a861f 0x16a210c91b00b5 0x284c02d442b9392) (w 0x113e524805a8897 0x16a0c3c18700b5 0xf0402d417782ee 0xa1e143805a8783)))) (q (q (q (w 0x16a22ac74500b5 0xca402d4145828a 0x76e23081da8653 0x16a230c91100b5) (w 0x1f1402d418d831a 0x7de0fb805a88c7 0x16a235c6f500b5 0x1c9402d447190ea)) (q (w 0x11de2dc805a88e7 0x16a23ec70b00b5 0xc0402d41198232 0x12063a9805a8603) (w 0x16a248c74d00b5 0x56402d41f383e6 0x16e09e805a82b3 0x117c15082690e6d))) (q (q (w 0x1aac32b87e10e7e 0x246209ec1b50dc6 0x24c02481fd0e9e 0x24c48980f08543) (w 0x12860dd85b28927 0x40410084ad8bb2 0x124c02182a10432 0xa8602485208433)) (q (w 0x1b42249c3090529 0xcdc1ea8249045e 0x14cc35b802b0676 0x3c441087a9078a) (w 0x13a40c080c3012a 0x13a2117c0c3126a 0x75c196840d0346 0x1ea449a87d9044e))))) (q (q (q (q (w 0x254078822f085a 0x30c49a41a38186 0x9fc1038212845f 0x3c419b833d093e) (w 0x68c11780c3082a 0x249446241a3812a 0x30c0d1809501e2 0x68e062871e81e3)) (q (w 0x1da2109c0f3123d 0x237c2d9422f86ae 0xf1c1ee89bc84ff 0x127e35a86b707ab) (w 0x116a25dc41712cd 0x270a133c45d04ce 0x3fc09b44d185c6 0x1a342828688826f))) (q (q (w 0x147628286748a13 0x12341d0835711bd 0xd54342452d867a 0x237c1d0452d8a5a) (w 0x3a229ac33d0d0a 0x3a614b80b701e6 0xa5a2a0c0a70c19 0x18340798357123e)) (q (w 0x1cc038831e8a9b 0x2a603c80a88aa7 0x18342a680f3010e 0x1fc06584d28ac7) (w 0x3cc33e860d109a 0x32e2a68563052e 0x28c306806b1455 0x3cc05485410196)))) (q (q (q (w 0x19e2051c60d0a9a 0x29406b40a98cbe 0x14c05488db07b2 0x1834079867d00ae) (w 0x134a029c0a3002a 0x5446d807f014a 0x1641af83d880af 0x16600a88db004e)) (q (w 0x19f446d805701ae 0x28c00a860d01e6 0x14c074860c80ff 0x231439c405380fe) (w 0x3d4314405380a6 0x14e02985ef118a 0x1a0203fc8df0009 0x19c422384490882))) (q (q (w 0x19ec018822d0cb2 0x18a402986730c86 0x2b2051c8c5082e 0x237c04580ab00ae) (w 0x261410080a30b9e 0x19f425886850912 0xe9c2cd83530a5a 0x112431340578cfe)) (q (w 0x19c44c386810eb6 0x6ec118820d0cb2 0x44c2f785cf0062 0x14542bb80570222) (w 0x190c33d83a7078e 0x231431480530ce6 0xf7c0e2846880af 0x3c1b688d70aba))))))) (q (q (q (q (q (q (w 0x1b6439982b90166 0x173c01985430552 0x19d402986730c86 0x16441e28533099a) (w 0x71425b4033876a 0xae4059800f06da 0x190c1b980df0576 0x133433b80530ce6)) (q (w 0xed42c883c50a66 0x11443db8670801f 0x9f4142868102fa 0x28c2e082b68147) (w 0x48a051c02b0102 0x1964051832511ae 0x55c0078961007a 0x12c417886850912))) (q (q (w 0x190c33d82cf0066 0x14b431480530ce6 0x19dc33a805707fa 0x14cc1d3859b0afe) (w 0xf62007c8c5078a 0x14b433e8113055a 0xb7401940a380ae 0x28a019c6750b9e)) (q (w 0x18a433b8033001e 0x3e02b83fd118a 0x1a141d082dd0dfd 0x44c25888df0b9e) (w 0x14b402983d90222 0xce007839b0cea 0x18a402982e70b9d 0x14cc2668675118a)))) (q (q (q (w 0x24e417983068147 0x14b433e83c50146 0x225401982cf001e 0x19c2007c0570a5a) (w 0x276a019c00f0782 0x50c0f4405782ba 0xd6c02a40a383d6 0x61c03683e8814b)) (q (w 0x32e33e80a982b6 0xac4b088010cb1 0xa3c33a81f70b56 0x9b419182470516) (w 0xcec1f3831f0492 0x31403580710c52 0xe0c13e80b1061e 0xc2433e805308aa))) (q (q (w 0x38400d807e81d3 0x1c6c04085ef01ba 0xdec15283e90a8a 0x146c33986430cf6) (w 0xac42ac84d709c2 0x14c33e895f0cf2 0x18a40748389067a 0x1fe33883b9118a)) (q (w 0xc242a4876507c9 0x1fe03f83e70196 0x3a41c480530481 0x183203fc07f0cea) (w 0x1fc33c80338066 0x18341cf88b480ff 0x2fc1c040cb8516 0x44e33e854481d3))))) (q (q (q (q (w 0x44c33e871b0a69 0x44c065851c8227 0xcf402985a10cee 0x4c2029c52d0cf2) (w 0xa1436440cb82ca 0x50e088861a8227 0xf520abc27d056d 0x227c02241658892)) (q (w 0x110450e41878d22 0x8361fa869107f2 0xd5c24c82110bf9 0x15841248897067a) (w 0x105c10686dd07ba 0x20d438884b10dca 0xfec34883d3076a 0x4a4096899b07ea))) (q (q (w 0x4cc206420d825e 0xfdc1fa803f033e 0x8b428986b2845b 0xbc0da83c70f36) (w 0x61c483820d0f0e 0x4bc09483f707ea 0x12c4471420d825a 0x8b60968129025e)) (q (w 0x50c19b80690155 0x7b404080f706ae 0x87c11683b30a22 0x4a4106867d0962) (w 0xf4408c40f7825e 0x266c2788985067a 0x4a41fa812f081a 0x4cc1fb812d07f6)))) (q (q (q (w 0x8b437283b50e22 0x3de07b820d0962 0x3de07b81870c6d 0x46601780b70589) (w 0x112443f888b1369 0x1b34351864f07d6 0x103c30d414381ee 0x1b3407f85a30bfa)) (q (w 0x1f8a07fc69101ee 0x6f4282893b02aa 0x1b34351864f07d6 0x5561d3857f01ee) (w 0x16cc22d815d098d 0x193c1f58143136a 0xe9c2bf888b0d46 0x50e07b86cd0892))) (q (q (w 0xc6c18b82df06c5 0x222c0a184f50476 0x11240aa86b3104e 0x3fc351864f07d6) (w 0x3c448389630f1a 0x1b34096812f0252 0xe9c2bf851501ee 0xfe41fa84410dba)) (q (w 0x3dc259848d0d22 0x129420486e48253 0xfdc1fd823b067a 0x86c10080f70d9a) (w 0x4b6094802f01fe 0x1cfc22d82e300ad 0x1a8c32783eb0956 0x86c0da80f70d9a)))))) (q (q (q (q (q (w 0xbc1d3857f01fe 0x16ea02bc12d0252 0xa8c18d40f785ca 0x4a6167845c81ff) (w 0x4b62ec88c10635 0x1d2a097c70d0435 0x50e02b832f06a2 0x91a0aac06f0a45)) (q (w 0x15c38d418780ae 0x83602b877a837b 0xd8210fc0571091 0x15c1c3422d80ae) (w 0x4c602b81308483 0x1212123c0570a89 0x15c1b4426d80ae 0xa8e02b8520852f))) (q (q (w 0x24e2152c0570631 0x15c1f442a980ae 0xb1602b86fc8577 0x260a178c057089d) (w 0x15c0a242f380ae 0xc1e02b897a828b 0xba2187c05711b5 0x15c03042e980ae)) (q (w 0xa602b802880c3 0xbb20c4c0570311 0x15c13542ed80ae 0x9ce02b827284d7) (w 0xab202dc05700b5 0x15c2ad42ad80ae 0xa8602b82a08633 0x1620d1c0570345)))) (q (q (q (w 0x15c38a405980ae 0x2a602b80a88647 0x32a197c05712bd 0x9f4421405780ae) (w 0xd460f285b28197 0x10dc0b982290d0d 0x15cc26680df0162 0x8e411a84f909fe)) (q (w 0x8a4058827486b7 0xd6c0ce81730d0e 0x8cc33380ec84eb 0xd6e34d80ed846a) (w 0x8dc11c847b0821 0x8dc11a859c86bf 0x83404083b086c3 0x8e4119880a841b))) (q (q (w 0xda63f5877486c7 0xdb61e385770a3d 0x1aaa1bdc239046a 0x704298435f86be) (w 0x22541ae83550be6 0x20d434d83630d4a 0xe9c28a83b501da 0x9aa1c0c65d0c5a)) (q (w 0x1a6c06388fd01ce 0x1a7c1b086f70d3a 0x14fc23481c30962 0xf142c884cf0f22) (w 0x8cc1da83b3078e 0xe0411b8239046a 0xdec35381b506be 0xdc43ab40e78cba))))) (q (q (q (q (w 0x15842b584cf0a22 0x6d411c82330276 0x1a8409a84be86c3 0x58c02f41358c8e) (w 0x174c230885702be 0x116c1678051082a 0x143c01587e108ba 0x6d40ef8369033e)) (q (w 0xbac22380f30656 0x57e32e83610d4a 0x15fc0f481b10981 0x57c27d84f70992) (w 0x5e422384eb026a 0x191c350817305d6 0xd8435282070002 0x27a2000c65d0d4e))) (q (q (w 0x118442b85f302c2 0x125c20a833d0136 0x70c12f8479092a 0x77c0f681e90102) (w 0x132438880f30656 0x118420a89b8826b 0x1c442bf81350266 0x17ca09ac4fb09ee)) (q (w 0x70c05681eb0136 0xcf4210825f0662 0x132424a849908f2 0x26e079832b0e22) (w 0xb3c028805f0ba5 0x5ac04d858308be 0x25ac0b7841502e2 0x4cc015804f08c2)))) (q (q (q (w 0x409a819b033a 0x1a941958207036a 0x1a9c32e86ab06c2 0x197424684bd01e6) (w 0xbac0bf81308003 0x1054213845b088e 0x11d2027c32b039a 0x215c099812512da)) (q (w 0x4355804f08c2 0x6d40ef83a70afe 0x6353832b0cba 0x4352870106c5) (w 0x1a1c32e837b01ce 0x13e1aa88948003 0x11a2028c32b0295 0x76410f409b8b6a))) (q (q (w 0x39e28f86a6815b 0x600089870d0d 0x8d4000836d0d4d 0x25c1f340018472) (w 0x211209ac0010ce6 0xc2409a821f0922 0x277a09ac0010ce6 0x1a6c05f803f0eee)) (q (w 0x2c4062828b0c5a 0x87c197884508aa 0x4339865d0612 0x43398135142a) (w 0x1aac3808560826b 0x1a9411c82330962 0xcac2154135826a 0x19ca0a5c0010ce6))))))))) (q (q (q (q (q (q (q (q (w 0x57e1598001029a 0x8e40af814b01cd 0x1a7c37b852f0ae6 0x39e1198235026a) (w 0x52e1c482cf0419 0x136c19e854f0561 0x255401580df021a 0x31431680fb0296)) (q (w 0x1d042e183890162 0x4d434f80010ce6 0x11cc073869b0612 0x433980e70d36) (w 0x8dc11a80fe81cf 0x1a7c16c8137071e 0x1a74182818d0962 0x433981d301ce))) (q (q (w 0x1a9419586a681ff 0x1cec2bb85610a3e 0x102c05883210a8e 0x8e411a823308c6) (w 0x433981d3046e 0x39c34e80ff0d56 0x25c33940e78e0a 0x39c34340ff8002)) (q (w 0xe3c185869c81cf 0x13f42cf833d066e 0x3cc08285d305b6 0x8cc3b980eb0056) (w 0x43398099046a 0x6cc14d4135816e 0x4d434d80490cba 0x174c07987730056)))) (q (q (q (w 0x26405b80eb020a 0x3ae34f80010ce6 0x39c11b82390135 0x3ae07586108137) (w 0xed40e188350ecd 0x774343409b8136 0x18b407d85b30402 0x20d420281330d3e)) (q (w 0x433980eb076a 0x4d635282330472 0x6b40cb81a90cb9 0xac2028133026a) (w 0x8cc1da8373106a 0x3ac31680fb0472 0x26c04086a50d3e 0x19cc11c82330d4a))) (q (q (w 0xac151409b8002 0x8b41c141358102 0x3b43164137851e 0x9b43cb40ed81d6) (w 0xa441c2814b912a 0x26c076869b0192 0xe3c07140ed8d0e 0x8dc11a8895067a)) (q (w 0x1a7c075862d01f6 0x204a071c69d0136 0x18b411a8233007e 0x57e076869d01d6) (w 0x3b40af80e30d35 0x3ec0da827481c7 0xac34f80eb0c5a 0x3fc04d86a70546))))) (q (q (q (q (w 0x3ac316835b01c6 0x8d411986f681c7 0x21f2075c69f0cce 0x38c32e81491446) (w 0x1a6c00086730136 0x4339809701d6 0x39c258835e8003 0x1ec44b40018002)) (q (w 0x61a03dc4b10656 0x1ec19582a704ae 0x69c092894c8137 0xa4c1618451031e) (w 0xa9c20082eb03aa 0x26c1c6823f00f6 0x90204dc4b10656 0x23aa071c4b1061a))) (q (q (w 0x253c0c1813100ae 0x75c25881d5039e 0x90c1c685650586 0xcac1ce80e3047e) (w 0xef202bc09b00f6 0x26c02b843b0486 0x2cc06f405781c6 0x414077407b8072)) (q (w 0x6ec07c85b28137 0xffc19a846881c7 0x3ae1d5885081cf 0x1da076c1170215) (w 0x168433c40778606 0x3e604b842881df 0x90207fc30d066d 0x416195830d0602)))) (q (q (q (w 0x41407f830d02b1 0x4164f2821a81ff 0x46c1a8867b0019 0xecc286803f033e) (w 0x42e00083c70f36 0x67c4cf844d1189 0x42c38683c70f36 0x45e10d8105036a)) (q (w 0x49634c88ef139d 0xb6449d83150279 0x80c09287a70e8e 0x45c01588c5097a) (w 0x86c0da810b0e1a 0x4141e2878d078e 0x3844e880dc822f 0xf9405441258002))) (q (q (w 0x56618982fe827b 0x57e44a835d0989 0x2aa0b0c6670af9 0xd5c08883cb02da) (w 0x6443ce40ab80f2 0x1d04155895482c7 0xf9c16983e504e6 0x1cc038806b02b6)) (q (w 0x5b604a80fe82d7 0x75418f81f31345 0x5be18683290716 0xa402f805900b9) (w 0x291c18f402985de 0x754186810d0896 0x235202ec4b100b3 0xf2c055801704e2)))))) (q (q (q (q (q (w 0x17e0008586802f 0x130a001c0010005 0x43d5410d8002 0x5e6000852482e3) (w 0x12e20bfc0010969 0x42ca41838002 0x66e000870e831f 0x20ea0d3c00111ad)) (q (w 0x443d41b18002 0x73e00089a0839b 0x27120e9c0011369 0x44e041d98002) (w 0x47e000811e83bb 0x32106c0010a0d 0x41a0400d8002 0x160008004845b))) (q (q (w 0x102119c0010695 0x426840418002 0x8de00082d4846b 0x712018c0010061) (w 0x44ed41c58002 0x6000808e8473 0xe0a047c30d10f9 0x24243e7423f8612)) (q (w 0x6c44bb424189e2 0x6cc01a819c8487 0x95e38089668367 0x83e2d9820f097d) (w 0x26a12fc379005d 0x3ec3154087810e 0x2be16c80ae8137 0x5041ea40fb807e)))) (q (q (q (w 0x9b609983f28283 0x108a0d1c0950345 0x153c118866304d2 0x5443dd42738a2a) (w 0xdcc01e81c482a3 0x7161e284cd00f6 0x1562139c27308bd 0x93415e4275801a)) (q (w 0x5fc000403d807a 0xadc15c800b04c2 0x170a000c07b06d6 0x149a126c30b017e) (w 0x50c44a41838306 0x26c34641438546 0x6ac0b381888137 0xc2c07441a98352))) (q (q (w 0xa5c00a832281d3 0x3cc03c80d1073e 0x2fc3b583bb0382 0xd5c38140158776) (w 0x22e205fc30b0416 0x5418580bf0736 0x84c30740158686 0xaa42b3804c817f)) (q (w 0x34605f862b01ea 0x22c1e580ab04ed 0x3f4072835701e6 0x2fc04d80bf01a2) (w 0x3460dc84be8157 0xc3c07ac155105d 0x3941ab815587b2 0x39607980fd0ed6))))) (q (q (q (q (w 0xf6407a830f0089 0xba109c0ab01e6 0x28943194261808e 0x2fc109809a84ef) (w 0x84c1ab84b28427 0x19601380648427 0x87c0aa42938746 0x84c0e0820b0526)) (q (w 0x2ac05f80f301ca 0x84e10883a081cb 0x166c109809f13d9 0xdfa04fc47b074e) (w 0x5dc1ec834d061a 0x13400a83e5013e 0x3940e080f30156 0x87a04fc0bf0ec6))) (q (q (w 0x540bb83d900ca 0x82c07980ab01ca 0x5de05f81c101fa 0x16bc1c484470141) (w 0xd4c109833d07b2 0x1343b1809f02ee 0x2fc00a80f30382 0xc8a04fc0e50156)) (q (w 0x8f4498889704e2 0x3cc1ab83d904b6 0x27c07280ab002a 0x22c16940158966) (w 0x54258809a813f 0xc3c04d4015817e 0x9c06b40e5817e 0x3cc052818701ca)))) (q (q (q (w 0x29603c85670116 0x2943b58357002d 0x11404580bf01e6 0xf641568044802f) (w 0x5600a80ab01e6 0x5410f830700c9 0x5c0e0820b01fa 0x33200ac0f3017e)) (q (w 0x94044401780fa 0xeec0e0801501e6 0x59c03040258ed6 0x33c0988013014e) (w 0x2f40458079002e 0xeec0e0801501e6 0x1da00bc0250ed6 0x4c0c381310396))) (q (q (w 0x2f4045807900aa 0x5c01381bd0646 0x7041dd876b004a 0xcda009c01501e6) (w 0xd5c00a808b0a96 0x2f43c040178026 0x9600b820b002a 0x11ec19e8211075d)) (q (w 0x26dc2458069063e 0x9410f81ff00ce 0x1d8c0268015017a 0x3f4009820b0962) (w 0x3cc00a8821002e 0x6d400683b28027 0xce4152833a802b 0xc940938220802f))))))) (q (q (q (q (q (q (w 0x2400583f2804b 0x7c01082d68013 0x1560bd802e8017 0x37a030c8e7005d) (w 0x1c34285400b8016 0x46c0d040658c7e 0x6a43dd4067823a 0xac03bc14902a2)) (q (w 0x133419280df0102 0xcf41734079878a 0xe00182fc80fb 0x22634c85df0741) (w 0xba052c09700ed 0x1b0203cc2e100f2 0x12fa053c68d05b2 0xf6c24340ab83ba))) (q (q (w 0x14340e2802f08ca 0x226c28040bf83be 0x36c00a802f090e 0x1e423d80bf0102) (w 0x1a2434c83c30b1e 0xc9205fc68f0c8a 0x77412880a106d6 0x14ac20f845708a6)) (q (w 0x11ec2638495097e 0x14cc0dc859b00f6 0xf1422683a7099a 0x1a2434c86710bbe) (w 0xff405f868f0c8a 0xb941b740a18d16 0xd2400240bf8376 0xac0a185f10b4e)))) (q (q (q (w 0x1354322868f06e6 0xecc28d83c5099a 0xbc0238076800b 0x1404080db002a) (w 0x1744322868f0166 0x1634c83a7017e 0x14192813501bd 0x1634683c5099a)) (q (w 0x1744018857501c5 0x1f2a066c6450d1e 0x121c023832d087a 0xa4307404792ae) (w 0x86c01585a7022a 0x334023802f002a 0x1a2c00286450d1e 0x142c34640058142))) (q (q (w 0xcf4014c6990bbe 0x140508047912a 0x33e0298894819b 0x2b644a82590159) (w 0xbc071841d0ba1 0x19c42ef84bd01af 0x28400280cd0d32 0xb6413940058026)) (q (w 0x1de03b802e8143 0x1a22066c1d90245 0x83a053c68b014e 0xf842af84e510fe) (w 0x1a3c34a82850a3e 0x1a2402b83fd0242 0x29c1e186990ae6 0x11aa02bc68b000a))))) (q (q (q (q (w 0x116a002c057000a 0x11a072c3ef07e2 0x19c42ef84bd01ae 0x4c00280570d32) (w 0xb441ca831a800b 0x131c1168236808f 0x14cc03e4057808e 0xecc1e283cf09c2)) (q (w 0x4dc162407d85b6 0x3ce243802e81af 0xcac07f806d02b5 0x4560a588b481fb) (w 0x1e2093c39b0c1d 0x1a2409383850162 0x285203cc0050966 0x12cc03c828f043e))) (q (q (w 0x8042d94079800a 0xbec18882a8826b 0x157c29e83d907be 0x183c43f85d10316) (w 0x38c23d833d0b22 0x49c04483b50b66 0x191434486710bbe 0x1425983650d1e)) (q (w 0xff421680790d32 0x5a41ab87b480f3 0x3f400240898102 0x4c25980ad00f2) (w 0xfbc1f8889080f3 0x3e607c8004826f 0x8fa0a5c32d0989 0x8ec19283890162)))) (q (q (q (w 0xc2419e887d0102 0x2c415d4151912a 0x1a2428682e10102 0x59e08d8a1682b7) (w 0x520bbc03f0029 0x364347864513de 0xcb4243802f02f7 0xcbc0a2418b80f2)) (q (w 0x7ea0a2c3970732 0x7542a981f70aa2 0x514143823f012e 0x140c584b300f2) (w 0x1a2207cc0f90026 0xdcc1928645041a 0xd94307800f0112 0x3e07c84b3000a))) (q (q (w 0x139c28181c70145 0x56c22681b9097e 0x191434c86710bbe 0x3c00283fd0d1e) (w 0x3e07c83b50992 0x1152044c0790296 0x22444a814505e6 0x4c00784b3000a)) (q (w 0x3e21986bc800b 0x1d3c09982010481 0x7f2044c7d91446 0x1f3c09984af026a) (w 0xed441a80170492 0xbe40b840f98056 0xf74073413582fe 0x1f3c0fa84b681cf)))))) (q (q (q (q (q (w 0x22ac19b824905ee 0x8042ef85a70122 0x166c41a8591092a 0xe9c1da8417067a) (w 0x1a6423d86930886 0x4e43ba4091800a 0xbb43e181868273 0x2040b582ba828b)) (q (w 0x56e06f802b064a 0x24ec19e838908e1 0x164346416b8cc6 0x16604886990812) (w 0x1984091813f034d 0x1914349868b0372 0x19c422682070d1e 0x11340ee80d08317))) (q (q (w 0xe434786450ce2 0x1a640c580df064a 0x1641e284cd0122 0x1b0434640d1800a) (w 0xa3416482cf05e2 0x20c2f88481030e 0x5c129868b0ce2 0xac06886890102)) (q (w 0x13340c5832501be 0x2440028059078a 0x6e41df40178d32 0x5ec224893d0cde) (w 0x1a54349868f0566 0x2cc34c83a70afe 0x26742e840598d16 0x6b40dd802f059e)))) (q (q (q (w 0x105c49e893f08b2 0x1a6402c86890892 0xe9c2bf86950d26 0xc841c8800280b3) (w 0x14fc01c8285128a 0xf1426680df000e 0x3e43444003864a 0xc9406f80810006)) (q (w 0xf0c266857300b2 0x1a4c3458695078a 0x5c00286450d32 0x13040f540598122) (w 0x4e425f40d18412 0x34404281dd023e 0xcf401240d18166 0x55207cc38f0b42))) (q (q (w 0x1a341ab811105e2 0x20c34485f101f2 0x34419280030102 0x1a2c33885df0c1e) (w 0x1a3c32286990d26 0x1434a83b50992 0xe0488059002e 0x8fc20481270d19)) (q (w 0x24400180b10d32 0x2441e284cd02b6 0xe00980050006 0x1626780670019) (w 0x8c2006c2d90d11 0x1b0434540178372 0x5a033c00d00b3 0x8540e440178406))))) (q (q (q (q (w 0x34604b82d28123 0x4460be81bf0261 0xba093c30b015d 0x49c01589ef014a) (w 0x296053868901b2 0x532093c2171395 0x29634680a7014a 0x4e61d3857f04e5)) (q (w 0x21bc0d5843d11ed 0x2bc19b83330056 0x3b20a6c30b065a 0x211400c829705ea) (w 0xac035808b0706 0x36418580af066e 0xba00cc425028e 0x14240bd833d029a))) (q (q (w 0x6401740af8d12 0x14240bd85d1067a 0xc03e80a7015e 0x222c11940198d12) (w 0x10fc19284470106 0x22dc06b837d0162 0x1a5419e83a70afe 0x8e412e841907da)) (q (w 0x24ec3078389062a 0x14240068047002e 0x123434786450d26 0x19c41d3854f0a2a) (w 0xc00c868906a6 0xeda00cc0a5014e 0x17c203ec2af0bba 0x20e041889506ba)))) (q (q (q (w 0xff444a834f0439 0x20e0418372815f 0x1be037806d03e1 0x93a06bc2df031d) (w 0x17a076c0850306 0x5561b9814d8076 0x4ec01d811f03dd 0x43429b411f8036)) (q (w 0x36c14e801f803e 0x8441c410d810a 0x382010c03901be 0x138428880dd023e) (w 0x20241c483668073 0x15a206ec86b059e 0x1a2c02c82cf0196 0x47e1d683d68197))) (q (q (w 0x56e34583ad0ba1 0x5ee31883ad0b95 0x155c14582ab08a9 0x60e1a4850882fb) (w 0x2ba0c3c3cd0b61 0x604017418b86b2 0x12e0c8804a8303 0xba0d4c1ab005d)) (q (w 0x10c01741498292 0x126024802e8087 0xba0d5c709005d 0x1f2c01741b99046) (w 0x6fe3b8802e837b 0xba0e2c975005d 0x6444fe41c793aa 0x51e0a3802e8393)))))))) (q (q (q (q (q (q (q (w 0xba0eec9bb005d 0x86401741f18542 0x3c6078802e83eb 0xba028c19100a1) (w 0x44401741918de6 0x49e093802e8223 0x642017c0cb005d 0x97c2e840cb8206)) (q (w 0x7de08785d08323 0x17420fdc0030c55 0x11340dd860f0232 0x12f40fd84b30233) (w 0x17320fec6990026 0x1a4c2478757003a 0x1a3c0da80170c8a 0xecc26783a70a2a))) (q (q (w 0x514188823483ff 0x9340d5826100b2 0x16cc071860f0ba2 0x102104c68f0c8a) (w 0x6c135805905ca 0xdcc192802b0162 0x1a4c32281e5027e 0x105447f401b8566)) (q (w 0x92417b840308ce 0x7bc0408339066e 0xed441a83b30a22 0x168418882328083) (w 0xb8c16f81ab028a 0x9ac02c815b0d16 0xdcc192802b0162 0xd7400d804103c6)))) (q (q (q (w 0x82410082050be2 0x1a3c246862b0032 0x7f41e2878d0d1a 0x6ec0fb401b8d26) (w 0x183a020c5b30c1e 0x40c30740598196 0x17c402c80671206 0x1a3400d8041040a)) (q (w 0x12c4009842d03fe 0x934307401b83fa 0x66c13e815880b3 0xb8c16f82c9031e) (w 0x1b042d0838f059e 0x1640ad868b04c2 0x1a3c322801b091a 0x16b41e2878d0a7e))) (q (q (w 0x7f41d38515002e 0x1a240b5806680b3 0x1a341e2878d00b2 0x12c421681ff0036) (w 0x18ca00dc01303fa 0x2540f8405980ca 0x77c44a833d00b2 0x64202cc01b00f2)) (q (w 0x1a6401481830dfe 0x1e4315868d001a 0x3600d805903be 0x16600d80790c55) (w 0x164032c1190d31 0x86a006c013001a 0x12f434c40598026 0xb12006c013001a))))) (q (q (q (q (w 0xac0c540678176 0x3400d80a70106 0x1a3400c862a80f3 0xc6400981a30033) (w 0x62041c01b001a 0xa3c08a409b8136 0x183a05dc01b0106 0x2ec009801900ce)) (q (w 0x19e041828f047a 0x20e00d83190019 0x4c0418067014d 0x1e603c862a8107) (w 0x1240c540bb80ce 0x2ee00d800d0176 0x1dac08080cb0e39 0x20e04181ab0176))) (q (q (w 0x19c0418013014d 0x17443fd80868107 0x81430782e50be2 0xacc345821b0d82) (w 0x4c346807901b2 0x19c0418013014e 0x3fa006c00d0962 0x34033c32b00de)) (q (w 0x9840dc400d8036 0x5944bf851e8037 0x1a4c3aa8695002e 0x15cc1d385150d1e) (w 0xa037c00d0786 0x4c03740798962 0x20e004805e80df 0xb3c01582c70d11)))) (q (q (q (w 0x14e4124827d056a 0x4ec405851f06ea 0x15fc34987550d2a 0x20d41d984cf074e) (w 0x341e18573076a 0x15542f8406f80de 0x18ac00c815f015e 0xecc270806f065a)) (q (w 0x26c12a868d001a 0x18ac001800d065a 0x21e315807900de 0x2c4062802f014d) (w 0x17442f8810903ba 0x1a340208665040a 0xf1429f83a70afe 0xbe0068695010e))) (q (q (w 0x12c40178065010d 0x59a017c013005e 0x11241334041823a 0x6d43af84bd00cb) (w 0x1bc1fe86450d2a 0xbc1d3857f0a2a 0xd22017c013001a 0xa431580bf0322)) (q (w 0xe9c34680030d32 0x8ec18b84828053 0x9a41f6406f89ea 0x1bc11c82e3079e) (w 0xa424684c70b2e 0xa634786450d1a 0xc34c81190c55 0xe9c28a80170052)))))) (q (q (q (q (q (w 0xe0ef800d0d2a 0x145400b84b10051 0xbc00181df074e 0x99a001c00d0d2a) (w 0x6d410d83a70afe 0x63c11d4029897a 0xb7c10185ad0472 0x11b410d83a705c6)) (q (w 0x1be22484bd036a 0x1a3c322802f0d1a 0x36001800d0d2a 0xc00684bd12c9) (w 0xb7421782b88007 0x360d9873d006a 0x2252001c0130005 0xb4005402f86ba))) (q (q (w 0x1302005c3b309c2 0x14442d981e9035e 0xc338402d8766 0x21e00188c4806b) (w 0x44204dc003019d 0x153c0ad82610122 0xb041a98a1f074e 0x4a205dc68d006a)) (q (w 0x98429482c9035a 0x19940b9827d0ba2 0x1d5422481650a3e 0x15fc34a86930d1a) (w 0x2ec1e18573074e 0x2ee01a82c103e6 0x1b042d0888b01ad 0x1a343458449071e)))) (q (q (q (w 0x15fc34786950d26 0x175a05fc3a70b5a 0x10aa062c6c50cca 0x26c05d40cb87ca) (w 0x62410a83468137 0x52409381bd0a76 0x241404b840681af 0x26c0a488951062)) (q (w 0xd423582c10176 0x1e404bc0130176 0x25a03cc00311da 0x128204dc1fb0962) (w 0x24540df85d10b4e 0x26c02480970132 0x4c04b84b100f2 0x1dcc03881628093))) (q (q (w 0x12401a81fb0132 0x6d4049858a80e3 0x7ec1d980710056 0x1c60098049006a) (w 0x12400180cf00a1 0x174204bc07100f3 0x169c172808d1106 0x138c346821b079e)) (q (w 0x25c0fd80710092 0x11cc038814b011b 0x1c4056808d006a 0x11cc038814b011b) (w 0x1c60098035011a 0x21e40bf831302e1 0x99416782c904fa 0x1a3c32285a10d82))))) (q (q (q (q (w 0x15ec015803b006e 0x1a2c0da83a7002a 0x1914347862b0d1a 0x23602483530392) (w 0x25e03881f30069 0xba4025408d811a 0x12418c818b051a 0x1c4258808d00e2)) (q (w 0x26e2588070811b 0x592046c0130119 0x1d5400a829f029a 0x20d434786950d26) (w 0x104024821b076a 0x18ac02483b3099e 0x123405f40bb811a 0xac205fc0cb00e2))) (q (q (w 0x1e343d280cb831e 0x16242c082e305be 0x32a06cc45b08de 0x32e2a785ad0af6) (w 0x2ec04680bf0069 0xe2401380d48177 0xc6403482b10096 0x20443e860f0d1a)) (q (w 0x1e3406f80e10162 0xac29c84ff099a 0x20c4057833d0266 0x1c41968255112a) (w 0x9e04680bb0092 0x9c05d846b0069 0x9e009809b0c56 0x183c0ad80b709dd)))) (q (q (q (w 0xd601380490392 0x199405b84ef0ba1 0x15fc01a86950c1e 0x1a341e283a70f1a) (w 0xd604b8353004e 0x23443b9404b80f2 0x1a62c582010056 0x24c1d981b50436)) (q (w 0x126013804b0092 0x9c00180cf08f9 0x26443e404b806a 0xcb4251874e80f3) (w 0x124025847300f2 0x12c40138071006a 0x29a013c01300e2 0x9c00c403580fe))) (q (q (w 0x9c00180348033 0x5840408908806b 0x9c05240498a0a 0x663158019006a) (w 0x4b201ac003118a 0x183c0dd81f9113a 0xcf40ed82010b66 0x9c1d383cf0a9e)) (q (w 0x2894093826f0132 0x12e01a80190132 0xcf412485990d11 0x288c01583370676) (w 0x9c025814901ae 0xd400c8099144a 0x15bc0fc86128097 0x64013804b05b2))))))) (q (q (q (w 0x224367404b806a 0x9e0018679004e 0x1dc10080430959 0xed441a8027038a) (w 0x19e404c81f50daa 0xe00c804b0006 0x26410d80690765 0xc0da8019006a)) (q (w 0x6dc32b81388007 0xd2013c2d9036a 0xe00c800302de 0x41c30740198962) (w 0x6400181fb010e 0x660d280038026 0x242a01ac1650dd5 0x1a0437789710ffe))) (w 0xf52021c3a70b36 0x1872025c6cf1326 0x1d414a406982ca 0x38c0030456)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30512035821975053840924863109280808301809214152731),(1,186),(2,130869909538296972857040910),(4,517972787932028935),(5,3948044602131592912907),(6,111233499189733038693408785),(7,70730425570698803507068954),(8,7261360160768999016160686343028808),(9,33),(10,3689560502618242146318),(11,175925551767584),(12,1925166),(13,8486434619096227258414),(15,477405202283192326),(16,100955857912324294663462923),(18,7969407821038171185178),(19,9150044481053545324576),(20,3984956117322979098656),(22,282280554168840128482416803872),(23,136904701501593),(24,3689560502618242146321),(25,15100985398),(26,9150620954452648878122),(28,1072090532207275337998464704534),(30,12322888955435275247623),(32,20267261987),(33,9150639029328794247274),(34,156),(35,1585320400450592800),(36,29319402960516762248142871),(37,70730646958599258745077802),(38,15100739608),(39,136904701649103),(40,8671010159969080066095),(41,119309226369078),(42,102815948431406),(43,871540014381422235921080909849),(44,458799),(45,9187519001732012286066),(46,15100993650),(47,3948053617577990356998),(48,129205166882862),(49,247724369865023502),(50,111225603105064813412614178),(51,15772475506),(52,1035913683920576554),(55,282282671412527088152913133600),(56,1053962723153756314),(61,10551947481160811274251),(62,12987489725866499047456),(63,120408737988662),(65,284758551601791819545535905807),(71,127007485771890),(72,16711606453),(79,126457662873714),(80,8357263916844940415671103060721696),(81,767611684168065468537604784168),(84,15168397426),(85,30225174812376516291387402),(86,129208120254671),(90,981834198602039302),(98,13577857600419466584154),(101,68457675954358579298978949427441827872),(102,3689560505916911247375),(104,126457663119474),(105,1558357078010716186),(108,2434171435411992020351961683853344),(110,8670956116774625222688),(111,1288047087694594062),(113,3758350353),(114,24696889392),(115,7505377983706775189522187048247346),(116,120960977551517),(117,569514684466311547505743290383),(118,193140409412957761349448032266),(119,8264961050187745640480),(120,12550660142),(121,1117019716348993582),(122,123709555335369),(123,202317388062737),(124,436899193781739546),(125,66196436693304503045455903),(126,129208120205426),(130,9150512902143968927776),(133,6714970653592272502815),(134,262474420197709230964178378775),(135,10671595665),(137,9150566911256583331915),(139,9150621001736144674848),(143,7139977687914897155813936638255136),(144,1630431714076123171),(145,222108060024866),(146,1002817873374779577945752330262),(147,136901479964718),(149,128657558978714),(150,106393737249296278226206736),(151,9150404802556692004894),(152,12081004712),(154,2332724719933924072871119613411334),(155,202316918300751),(158,128658297282674),(160,4243233078741328805926),(161,127007485796494),(163,1121523315976249390),(164,127005875298350),(167,199018785882154),(168,69823546688956921161187359),(170,264949393286749364262835314710),(171,1504313881341321286),(178,63229100089386),(180,1013393482733314071),(182,129208119713906),(183,12282224754),(184,1747451636638908488),(187,3689704624953277808671),(188,1837523629186318408),(189,106393515618151417210208286),(190,1040451924339040370),(192,129205167022126),(194,12415524896),(195,67707889606663762314788894),(197,136904701501582),(198,102816619053134),(199,7707612789455434058513330266013768),(211,14942272545964605792262),(212,93469629595694),(216,25291653201926),(219,544988886594871328),(220,1035927981263011886),(224,123155906756641),(227,842268247806033966),(230,463925740354985994),(231,747746008644959174019825025030),(233,1837523630058872904),(234,12282388594),(235,12550824050),(236,1823983689890258959),(249,16711606386),(269,3758481440),(273,1040455772629549103),(279,123705461252246),(282,3689785710090689847330),(284,3689785715037888118818),(287,120960977158258),(289,896300930824261719804348547078),(290,9150593919656718098464),(291,16711885004),(299,517972787999858726),(304,113809185431598),(307,111225603109568413039984674),(310,752164366870962246),(314,874015892652067958760598134798),(315,136354475524126),(316,12349530278),(317,3154427918),(319,1116992773346951200),(320,213858098962442),(330,1053962723422486682),(331,121510733349021),(332,102815746965618),(335,1612345298024603689),(337,127007485771918),(351,123709890977992),(361,126457662849138),(368,355810211233259546),(377,1013430327245922507),(383,1558296054712647754),(388,14698569842),(390,1728626),(396,136904701501644),(398,1445708812874612768),(402,17594266632214),(403,8634112177563386011744),(406,15705333875),(424,247724370401951767),(425,15436898419),(435,53332488618016),(441,17594266599438),(442,202317320814639),(443,1008926173902381086),(466,30790016974870),(467,413),(468,3984933619667954950176),(473,432),(474,420),(475,981897974974726225),(479,450385254390497290),(482,428),(483,424),(484,12550619250),(497,102816619511922),(498,15705358563),(505,517972787932479526),(521,1035894442466934840),(540,53330005327897),(546,7785513052),(550,66524144861216),(561,102816619380850),(570,26391433527334),(571,15168135282),(574,127007485845618),(583,463901001410535438),(585,1053962723153625202),(589,25841274978329),(590,819742001720664094),(591,70730646877534465519370282),(595,202317388120111),(599,3288653839),(605,13208413755560050876454),(606,66524144853024),(610,136354945843407),(611,224856839094306),(613,8043600154838469697559),(614,3514655),(615,3547439),(620,936862535503691847),(623,8486511180284925698087),(624,3547423),(628,1532074),(631,932332544577454225),(635,3383599),(642,53332220174368),(646,355810211233259542),(648,3547447),(653,3547457),(655,199018786078794),(657,118761350357193),(664,1441182120482701337),(665,3514703),(668,166029410222094),(671,3514715),(681,16375832690),(694,1842029978868023330),(699,3481963),(712,3449203),(713,1058459725644046478),(720,53332421574688),(729,3758489632),(742,3911160127231346622474),(750,1585320401255989280),(813,1585320401322639377),(818,202317320953873),(820,15503843483),(823,486447589735653418),(864,53332421509152),(892,129758144053347),(897,14497235097),(905,113648177664750485791768606),(907,8265123216607433457694),(908,8265069173412978876431),(922,981868287690743863),(925,3481959),(939,11142297321521979711530),(941,8634112154473641828406),(943,175925618925600),(944,109416420787301503696896074),(954,1396182408629731366),(965,10671571086),(966,3514721),(967,3579082724899838877728),(968,3481935),(973,3481903),(979,1117015865104793657),(990,3383631),(1002,8633787858466026315806),(1006,14765744315),(1008,3481969),(1009,1657383493724545103),(1011,8486484158686758821927),(1014,128656685768782),(1025,136349642858551),(1026,129207784538314),(1036,14698496187),(1050,3449191),(1078,6715263390866586460175),(1083,208914994782300),(1084,53332421525578),(1086,127007687565462),(1093,1657384043413250121),(1098,15503917263),(1105,1769651),(1107,136905641050262),(1119,114363101986891),(1122,12215115830),(1134,986402128183607439),(1135,136351656902713),(1148,164383699566626),(1172,119857237205085),(1177,123159933321309),(1179,128653464543262),(1181,1585320401323024416),(1198,927841585306673206),(1200,7600878300365559554063),(1222,12282380454),(1224,12550865079),(1225,128657893728352),(1227,69518842685763405895426071),(1241,11143175551486863466534),(1243,12550840477),(1259,1842038774759366690),(1267,1053962166686457949),(1269,108203104088588605979025455),(1291,166029410254886),(1295,129207784661199),(1299,12550856858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565266 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa2c14b82470a45 0xc40c87dd0616 0x196c25580f680ef 0xe9c2bf854f0bc2) (w 0x12cc03b804480f3 0x12e02586d080ef 0xa043c1cb0005 0x75c00140898302)) (q (w 0x24e0648002811b 0xa04bc0c10005 0x2e40014099818e 0x29606180028137) (w 0xa053c0bd0005 0x8a400140af844a 0x2e61138002816f 0xa02ac0550005))) (q (q (w 0xa6400140bb83a2 0x2fe2748002817b 0xa060c3c90005 0x26dc00140c387c6) (w 0x3260e38002818f 0xa067c9910005 0x18400140d5944e 0x35e3ee800280c3)) (q (w 0xa070c18d0005 0x11dc00140ff88c6 0x3c607880028203 0x55a001c8190005) (w 0x187c11c80e90496 0x5c49d82d90712 0x194c35b86e70db6 0x153c28a86810da2)))) (q (q (q (w 0x641e38791074e 0xe24074410380ee 0x127c21a893b04fa 0xe9c2a780690892) (w 0x12c034c3c70aee 0x1dc0b980190206 0x740d840778026 0x2c404088dc803b)) (q (w 0x6e401580df06e6 0x3a603b83b309c2 0x18ec332801b0b95 0xe9c2bf80e90c66) (w 0x1a200dc01900ee 0x25c30b861f003a 0xecc27080df000e 0x181c03880b1064a))) (q (q (w 0x1dc00d8071012e 0x1bba00dc0130032 0x6409e401d829e 0x24c05c401b8036) (w 0x4c200dc01b0176 0x1dd433f40698122 0x59433f40778976 0x3a609b86b08123)) (q (w 0x7435d81130ddd 0x40e1f28100803b 0x48400041078112 0x138416c85051276) (w 0x14cc1d3854f0766 0x3a41e38577078a 0x2d2000c3a70afe 0xac06f8373010a))))) (q (q (q (q (w 0x147c0b980230372 0x1b0c36283dd02ca 0x15dc1d984e10cee 0x2e2011c019078e) (w 0x8c2d0833d1146 0x10c413088be816b 0x24dc0bd87d5059e 0x153c31c87170c76)) (q (w 0x641e38577074e 0x2d405880f88213 0x8e00d81090046 0x1ce03988a70aa5) (w 0x2f40358089017a 0x2d625980230112 0x1a0416f8449031d 0x2d408141098cf6))) (q (q (w 0xa040b840238046 0x59422483931116 0x1b14023893b0042 0x138435686bf0d86) (w 0xe9c2bf854f0766 0x127a010c3c50a66 0x42023c2d90fda 0x4623f83bf0836)) (q (w 0x1fb435b844507ba 0x3a400082df0d6a 0x1cec1d3857f0032 0x2cc1c786c1078e) (w 0x1b04132804701f2 0xe9c2a7807d0042 0x860c380190003 0x1f8c445841b0471)))) (q (q (q (w 0x1b0c362893b0892 0x3a42a786ad0c96 0x63a023c3a70afe 0x99416c82df0fda) (w 0x11c2ee86c1071e 0x15fc2a7848d01d2 0x8400c83a70b5a 0x4c259801b0046)) (q (w 0x1d8414483be8043 0x40436886cb0096 0xf1c2bb83e50d7a 0x641d9851b002e) (w 0x4c01086790036 0x12bc0d380de8043 0x7ac3ba84ed010a 0x144427082070146))) (q (q (w 0x11e124826c8047 0x1f607082b301a1 0x5cc16680470351 0x147c0b2826104fa) (w 0x1b0c36283dd018a 0x100c2b68178808f 0x9e443c813305f2 0xb2c10a827d0492)) (q (w 0xb7c17181310592 0xd9c13080c9059e 0x1b9c36d89e700f2 0x11c39d81270ca6) (w 0xe9c2bf83c70aee 0x32403440798032 0x42034c12704c2 0x21dc144828305c6)))))) (q (q (q (q (q (w 0xe3c28f86c102ca 0x15dc39d83a70b5a 0x176a008c3dd078e 0x1a400883f101ee) (w 0x11c1d3857f0566 0xe9c2bf83c70aee 0x16ca008c0790032 0x21dc23f823504ce)) (q (w 0x1b5c1c786c10892 0x11c03c80110ca2 0xf1c2bf85ad0aee 0x4c00c848d074e) (w 0x4600d80210966 0x1cec071829f077d 0x2c365804b078e 0x176436786d1064e))) (q (q (w 0x4c008863300d2 0x2e01084b30032 0x2c00d8001030d 0xf412140018032) (w 0x15dc03d828507ba 0xf141e384cd0a66 0x1b3c35e86d10d5e 0x2c00980010c66)) (q (w 0x8403e801b0032 0x3d415f400181e2 0x400180d705e6 0x4624e87128017) (w 0x1c200dc0890255 0x2e005801b00c2 0x6e31c81650c75 0x8636181650d89)))) (q (q (q (w 0x8c19e841701cd 0x1134103811b0826 0x10c01a809100ee 0x21c036813102a6) (w 0x6c01080b90386 0xecc288805502e6 0xed42c883c70e76 0x2e05f800b0032)) (q (w 0x24dc337401b820e 0x8631d862f0c62 0x2e005801b0179 0x5a200dc0910d01) (w 0x8e1928081045e 0xca008c0110c7d 0x2c05880010046 0x4041d3859b0022))) (q (q (w 0x2e009801907ca 0x2a008c173016d 0x35407880010962 0x37c00383248003) (w 0x2003c3c5099a 0x1314000c045014e 0x228a005c089065a 0x81c1d2816906ae)) (q (w 0xa5400e80210066 0xf1c2bb84b300ea 0x2e40b981c30016 0x2dc05c808d0112) (w 0x2c05380448017 0x7633480008017 0xcb404480bb015d 0x86000800b01e6))))) (q (q (q (q (w 0x84011c1d51319 0x2e000800b0292 0x51c09880c70089 0x40058089065a) (w 0x74000c0b700aa 0xd9c07c83b6803b 0x2c42588933001e 0x24c05380190c0e)) (q (w 0x4c0058001003a 0x1ca007c0c10003 0x3c000800b00d6 0x47c26f400181e2) (w 0x1d5c075400b8fce 0x3e0da8a17033a 0x661b9810d01bd 0x48a00ec8f91365))) (q (q (w 0xc943618021834e 0x1d5c0078351143e 0xec28a801708ea 0x15fc0da80e5002a) (w 0xf1c3cd8041074e 0xd61a98011001f 0xb7c13e813505fd 0x2014360838f05c6)) (q (w 0x287c2c986790cee 0xec01b89610066 0xc400a85cf0056 0xd4c01a86430cf6) (w 0x72018c3c50a7e 0x4ec00ec1b5002e 0x18d431c8629006b 0x14543cd80310c4a)))) (q (q (q (w 0xc621683a7078e 0x17a01ec0650dcd 0x2140d7825707de 0x13341b9848f0032) (w 0x1200cc11d078a 0x2021c1990326 0x3b40aa40318062 0x5d408e841b02ee)) (q (w 0x1cec4f5826307de 0x11609d83f3078e 0x39402280370b99 0x1041018a170032) (w 0x15fc28a81b50ebe 0x4ec1e3879b074e 0x1d7c103803c8033 0x145400c8651036a))) (q (q (w 0x123a00cc3a70afe 0x106c0da8a170106 0x18e431d813b13d6 0x1cec3cd80190c6a) (w 0x13641f94019878e 0x147c02182cf04fa 0xac4b0801b06ea 0x18a43ad8681002a)) (q (w 0x64321867b0cfe 0xecc2bf85770062 0x6600083a7078e 0xc61e3879b0339) (w 0x62021c4f31365 0x5c2e640198026 0x10b432886d7001e 0x10a007c3a70a2a))))))) (q (q (q (q (q (q (w 0x10b402081d9036a 0x133406f83c70f36 0x409d80b1078a 0xd4c06f8037001e) (w 0xf1426680190162 0xd431c400f8002 0x10b400786250c6a 0xf1c3cd83a70a2a)) (q (w 0x34c402400f8002 0x287c2c986790cee 0xac4b0886d0066 0x190c33d8629002a) (w 0x41e2853f001e 0x3e00c80b106a6 0x6d400b81e5039d 0x194436b80358ebe))) (q (q (w 0xfcc20c80ec8087 0x10c000404593d6 0x11609d80448087 0x10402286db0039) (w 0x37c01b80430276 0x2c419282e1000e 0x138426783a70a2a 0x41da88350766)) (q (w 0x16cc0ae805e8087 0x20d44f58009032a 0x14e409d8141076a 0x18ec09d83b3099e) (w 0x6402186390c6a 0x73a004c00f0002 0x1d7c0da8199053e 0x133c1d385150036)))) (q (q (q (w 0x1d6c1da88350766 0x37c33f867b0c86 0x13840048629000e 0x6400780b10766) (w 0x1ac401a40078002 0xac19280810546 0xe9c28a803f0076 0x261d984cf0082)) (q (w 0x2007c19703d9 0x9ec00040198446 0x6c0f2875e8037 0x41b983a70a2a) (w 0x9fc288800e8037 0x2007c8030766 0x258433d8643002a 0x42a01ac6290002))) (q (q (w 0x1be42324043836a 0xc40cf81e102e6 0x6d410d84470952 0x16441d984cf0052) (w 0x400d8625076a 0x682022c00707fa 0x80c066401f803e 0xfc32486b10436)) (q (w 0x1c62023c0450002 0x12340da84b10142 0x4317862507fa 0x41d3812f0afe) (w 0x1160228047000e 0xfc32487ed0051 0x400383fd0036 0x24dc014401b808a))))) (q (q (q (q (w 0x1894000800707fa 0x6200dc01b008a 0x79c00f4045865a 0x21f41ed82f708d2) (w 0x21406f80410032 0x133426785910102 0xf141d983b506e6 0x66022842d0002)) (q (w 0x40c58143001d 0x36c01580070036 0x6c00c80010012 0xcb4111400f800e) (w 0x168406e86308033 0x96444a8633067a 0x3c003801b015a 0x1c000801b0032))) (q (q (w 0x14c44a8035001f 0x1432003c007001e 0x33a007c2d90092 0x1e0038001030a) (w 0x661e2878d00ad 0x6e1f783f1094d 0xc2003c013000d 0x2dc3c581730056)) (q (w 0x1d7c10285e6803f 0x86c01387a68063 0x9e08b83fd020a 0x1c00081b5003d) (w 0xa003c007014a 0x2c407f40038522 0x401f800701be 0x19d200fc00701c2)))) (q (q (q (w 0x19a01ac5f5040a 0x86c0004045800e 0x10c00040478382 0x8143144035806a) (w 0x70402380350bd2 0xe601c83b2806b 0x5cc0d081330045 0x7c26e879b0186)) (q (w 0x400380e1007e 0xfe102821a8047 0xd402680010066 0x126c00c40358026) (w 0x189431a85e90c66 0x41e284cd003e 0x70401a800701c2 0xd4003805c8033))) (q (q (w 0x1c0b640198032 0x254003801905a6 0x34096401f8032 0x1ef43f0878d021e) (w 0x14644f3892909ee 0x1d7c3c785150a2e 0x124a006c2d90026 0x1b0439a40358132)) (q (w 0x3600982d9001a 0x17d2021c03f0bf1 0xd4021800d0872 0x6400981b5118a) (w 0x36003801f0002 0x7e46f80590001 0x19e426f82050059 0x432686cb0bf2)))))) (q (q (q (q (q (w 0x12c4006402d800e 0x29405c400d803e 0x64003816e806b 0x38400f400d801a) (w 0x66003800d0566 0xecc2bf801b0009 0x9d42ee4005874e 0x17ec2f585f7003f)) (q (w 0x13c00080630bf2 0xac003831902fa 0x10e44a833d0316 0x19ec33b801f0cf1) (w 0x38400080430c86 0xc640be804f0566 0xcf40c5802b000e 0xc74298401f912a))) (q (q (w 0x17a431483770c66 0x5f419e81b5003e 0x40278319112a 0x1c00682b301c2) (w 0xae001800c803f 0x10e1f280070151 0x17fa015c01f0056 0x1c000803f0072)) (q (w 0xdc0e681ce808f 0xdcc24d84cf0076 0x19ec2f7867f0766 0x40da80470c86) (w 0x12608680f8808f 0xfe2f4803f0c51 0x12e4cb8203039d 0x17bc019809d01dd)))) (q (q (q (w 0xec00d80410096 0x14265857f099e 0x11c1d383b30436 0x1c00682b301c2) (w 0x401f8001036a 0x1c00682b301c2 0x4c00c802b003e 0x1c006847d0033)) (q (w 0x13bc005801c803f 0xc400d80410136 0x14542a7857f099e 0x231421683a70766) (w 0x400382b301c2 0x3400c8003003e 0x264060402b8962 0x11d201fc019000e))) (q (q (w 0x12c400581b50022 0x384018809b09de 0x153c28a80070566 0x3400c803f074e) (w 0x422005c01f0002 0xb4077841903a6 0xdd401984a7098e 0x19dc340849b0892)) (q (w 0x10400585ef0cfe 0x15fc2d684cf0036 0xacc07083a70766 0xfc0038001091a) (w 0x2e015800d003e 0x38400588df0435 0x3400080070566 0xe4000400b8026))))) (q (q (q (q (w 0x1c07e400d800e 0x1e6c28a801c8023 0x2c003809e8033 0x62001c0030022) (w 0x18e41d383c70276 0x1f9c09281228023 0x6c020801d03ca 0x14542bf879b0406)) (q (w 0xe9c1e3821b099a 0x66000842d078a 0xe3c01280b10181 0xd7400c86790cee) (w 0x11400380030016 0x18d400886288033 0x402280190c4a 0x1440134011885a))) (q (q (w 0x6600880070002 0x1b5436480490019 0x12f400086eb0cae 0x275c0bc401d8002) (w 0xd1419f821b05be 0x19dc34285a10d82 0x74321867b0cf2 0x4400c812f0002)) (q (w 0xe001842d0002 0x9da008c00703e5 0xc008c0110046 0x2c18687028007) (w 0x2c1ab8019800e 0xe0098003003b 0x25c003805b047d 0x184c07d8000803f)))) (q (q (q (w 0x2c003802f0612 0x19344c980288047 0xff40008023004b 0x1fc0018043003e) (w 0x1924032401f800e 0x86c007857f0d6e 0x2c01781b5074e 0xc00083fd091a)) (q (w 0xff40018001004a 0xf409d81ce801f 0x1e6c01d801b0082 0xf1c00282030afe) (w 0x40da821b074e 0x16001800f091a 0x11241d4802f0ce9 0x1a0433b800b071e))) (q (q (w 0x32a007c0010006 0x112406c8419074e 0x123400381b5071e 0x19fc00086770cf6) (w 0x1433c8681001e 0x1ba002c003003e 0x1c00086350c4a 0x18a4001863b0c66)) (q (w 0x5440134005800a 0x412280070002 0xec0108008801f 0x12f400a80170d92) (w 0xe9c2bf801b0a2a 0x41e3879b0082 0x23a004c005001e 0x257400580070116)))))))) (q (q (w 0x2433c8685036e 0x10c004c001000a 0x2ac00640038006 0x5400b86eb006e) (w 0x145400d8041097a 0xf1c3cd83a70afe 0x2600280090002 0x19dc2d0833d0031)) (q (w 0xe00180090cf2 0x14001812f0001 0x600e80130022 0x4003808d0069) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h95 h96 h107 h123 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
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
  have good : Claims4 f s2565266 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1394,(R (R Z2616 u55 55) u59 59),Z3935⟩,⟨Z512,Z1855,(R u62 Z2977 62),Z4045⟩,⟨(R u32 Z797 32),(R u107 Z2093 107),Z3543,(R u32 Z797 32)⟩,⟨Z1064,(R Z2324 u111 111),Z3827,Z1064⟩⟩,⟨⟨(R u1 Z212 1),Z1490,(R u56 Z2665 56),(R Z3958 u14 14)⟩,⟨Z590,(R u34 Z1922 34),(R u128 Z3116 128),Z4087⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),Z3633,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2368,Z3861,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z323,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3981⟩,⟨Z654,Z1991,Z3324,Z4126⟩,⟨Z938,Z2236,Z3733,Z938⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2456 u64 64),Z3884,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z405,(R u34 Z1801 34),Z2912,Z4024⟩,⟨(R Z749 u31 31),(R u56 Z2027 56),Z3467,Z4148⟩,⟨(R u82 Z998 82),Z2267,Z3784,(R u82 Z998 82)⟩,⟨Z1343,Z2512,Z3913,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1403,Z2636,(R Z3941 u14 14)⟩,⟨(R u73 Z541 73),Z1872,(R Z3016 u126 126),(R Z4053 u29 29)⟩,⟨Z808,(R u107 Z2102 107),Z3572,Z808⟩,⟨(R u82 Z1103 82),Z2329,Z3831,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2696 u120 120),Z3964⟩,⟨Z613,(R u98 Z1938 98),(R u62 (R u30 Z3195 30) 62),Z4097⟩,⟨(R u82 Z909 82),(R u98 Z2163 98),Z3649,(R u82 Z909 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2379 u126 126),Z3866,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z346,Z1746,(R u62 (R u56 Z2755 56) 62),Z3993⟩,⟨(R u73 Z663 73),(R (R Z2008 u111 111) u119 119),Z3333,Z4131⟩,⟨Z961,Z2242,Z3739,Z961⟩,⟨(R u73 Z1264 73),(R u128 Z2473 128),(R Z3896 u14 14),(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),Z4028⟩,⟨(R Z772 u111 111),Z2041,Z3496,Z4155⟩,⟨(R u82 Z1008 82),Z2281,Z3791,(R u82 Z1008 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2539 u81 81) u97 97),Z3919,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1413 32),(R (R Z2645 u119 119) u123 123),(R Z3947 u14 14)⟩,⟨(R u107 Z548 107),Z1892,Z3091,(R Z4058 u29 29)⟩,⟨Z816,Z2117,Z3579,Z816⟩,⟨Z1129,(R u62 Z2335 62),Z3837,Z1129⟩⟩,⟨⟨Z308,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3971⟩,⟨Z618,(R u98 Z1950 98),(R u128 (R u127 Z3296 127) 128),Z4106⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u107 Z2211 107),Z3684,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u56 Z1189 56),(R u63 Z2392 63),Z3875,(R u56 Z1189 56)⟩⟩,⟨⟨Z362,(R Z1770 u43 43),(R (R Z2805 u120 120) u126 126),Z4005⟩,⟨(R Z720 u94 94),Z2013,Z3341,Z4136⟩,⟨(R (R Z969 u67 67) u81 81),(R u107 Z2253 107),Z3760,(R (R Z969 u67 67) u81 81)⟩,⟨(R u73 Z1273 73),(R u128 Z2478 128),(R Z3902 u29 29),(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),(R Z4034 u29 29)⟩,⟨(R (R Z776 u95 95) u111 111),Z2052,Z3517,Z4165⟩,⟨(R u82 Z1012 82),(R Z2299 u61 61),Z3801,(R u82 Z1012 82)⟩,⟨Z1375,(R u34 (R u18 Z2560 18) 34),(R Z3924 u29 29),Z1375⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1430,(R u56 Z2653 56),(R Z3953 u14 14)⟩,⟨(R u107 Z557 107),Z1905,(R (R Z3096 u59 59) u64 64),(R Z4063 u29 29)⟩,⟨(R Z829 u96 96),(R u98 Z2145 98),Z3618,(R Z829 u96 96)⟩,⟨Z1141,Z2357,Z3854,Z1141⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1669 1) 34),Z2732,Z3975⟩,⟨Z647,(R Z1982 u55 55),Z3319,Z4111⟩,⟨Z926,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3699,Z926⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2404 u43 43),Z3880,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z392,(R u107 Z1789 107),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4017⟩,⟨Z724,(R u56 Z2019 56),Z3445,Z4142⟩,⟨(R u18 Z982 18),(R u107 Z2257 107),Z3764,(R u18 Z982 18)⟩,⟨(R u82 Z1316 82),(R Z2483 u111 111),Z3909,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 Z486 73),(R u98 Z1839 98),Z2965,Z4041⟩,⟨(R u32 Z785 32),Z2070,Z3538,(R u32 Z785 32)⟩,⟨(R (R Z1048 u22 22) u29 29),Z2309,Z3808,(R (R Z1048 u22 22) u29 29)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3931,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u32 Z1399 32),(R (R Z2619 u55 55) u59 59),Z3937⟩,⟨Z518,Z1860,(R Z2989 u26 26),Z4047⟩,⟨Z804,(R u107 (R u73 Z2094 73) 107),Z3553,Z804⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2325 u111 111) u125 125),Z3828,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1494 u94 94) u95 95),Z2671,(R Z3959 u14 14)⟩,⟨Z594,(R u98 Z1932 98),Z3117,Z4088⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R u98 Z2157 98),Z3639,(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26)⟩,⟨Z1167,Z2370,Z3862,Z1167⟩⟩,⟨⟨Z334,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3983⟩,⟨(R u73 Z656 73),Z1997,Z3325,Z4127⟩,⟨Z940,Z2239,Z3735,Z940⟩,⟨Z1235,(R Z2458 u64 64),Z3885,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z4025⟩,⟨Z751,(R u56 Z2028 56),Z3488,Z4149⟩,⟨(R u82 Z999 82),Z2275,Z3786,(R u82 Z999 82)⟩,⟨Z1344,Z2525,Z3915,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1404,(R (R Z2641 u119 119) u123 123),(R Z3943 u14 14)⟩,⟨(R u107 (R u73 Z542 73) 107),Z1880,(R Z3017 u126 126),(R Z4055 u29 29)⟩,⟨Z810,(R u107 (R u73 Z2103 73) 107),Z3574,Z810⟩,⟨(R u82 Z1109 82),Z2330,Z3832,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),(R Z2699 u120 120),(R Z3965 u29 29)⟩,⟨Z614,(R u98 Z1942 98),(R u62 (R u30 Z3197 30) 62),Z4099⟩,⟨(R u82 Z910 82),(R u107 Z2198 107),Z3651,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2380 u126 126),Z3868,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1752,(R u56 Z2756 56),Z3997⟩,⟨Z715,(R (R Z2009 u111 111) u119 119),Z3335,Z4133⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2247 u43 43),Z3752,(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1267 73),Z2474,Z3897,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u98 Z1826 98),Z2946,Z4029⟩,⟨(R (R Z773 u95 95) u111 111),Z2042,Z3498,Z4156⟩,⟨(R u82 Z1009 82),Z2285,Z3792,(R u82 Z1009 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2541,Z3920,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z184,Z1414,(R (R Z2646 u119 119) u123 123),(R Z3949 u14 14)⟩,⟨(R u73 Z550 73),(R (R Z1900 u69 69) u97 97),(R (R Z3092 u59 59) u64 64),(R Z4059 u29 29)⟩,⟨Z818,(R u34 Z2119 34),Z3613,Z818⟩,⟨Z1130,(R u62 Z2341 62),Z3847,Z1130⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3972⟩,⟨Z633,Z1958,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4107⟩,⟨Z917,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3686,Z917⟩,⟨(R u32 Z1190 32),(R u63 Z2396 63),Z3876,(R u32 Z1190 32)⟩⟩,⟨⟨Z380,(R u107 Z1777 107),(R u56 Z2872 56),Z4007⟩,⟨(R Z721 u94 94),(R u56 Z2014 56),Z3385,Z4138⟩,⟨Z970,(R u107 Z2254 107),Z3761,Z970⟩,⟨Z1274,Z2479,Z3904,Z1274⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨Z777,Z2055,Z3524,Z777⟩,⟨Z1023,(R Z2300 u61 61),Z3803,Z1023⟩,⟨Z1381,(R u34 (R u18 Z2561 18) 34),Z3926,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1436,(R u56 Z2654 56),(R Z3954 u14 14)⟩,⟨Z572,(R u34 Z1906 34),(R u128 Z3109 128),Z4079⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2148 98),Z3619,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2359,Z3858,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R u34 (R Z1729 u2 2) 34),Z2736,Z3976⟩,⟨Z648,(R Z1983 u55 55),Z3320,Z4112⟩,⟨Z935,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3703,Z935⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2435,Z3881,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z401,(R (R Z1795 u67 67) u97 97),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z4018 u29 29)⟩,⟨Z735,Z2020,Z3460,Z4143⟩,⟨(R u18 Z983 18),(R u107 Z2258 107),Z3765,(R u18 Z983 18)⟩,⟨(R u82 Z1323 82),Z2488,Z3910,(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 Z489 73),(R u98 Z1841 98),(R u62 Z2966 62),Z4042⟩,⟨(R u32 Z787 32),(R (R Z2086 u9 9) u43 43),Z3539,(R u32 Z787 32)⟩,⟨Z1051,Z2311,Z3809,Z1051⟩,⟨(R Z1391 u123 123),(R u98 (R u82 Z2587 82) 98),Z3932,(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u32 Z1400 32),(R (R Z2620 u55 55) u59 59),Z3938⟩,⟨Z529,Z1866,Z2994,Z4048⟩,⟨Z805,Z2096,Z3559,Z805⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2326 u111 111) u125 125),Z3829,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z287,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2681,Z3961⟩,⟨Z606,(R u98 Z1936 98),(R Z3121 u123 123),Z4091⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3641,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2376 u126 126),Z3863,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z335,(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),(R Z3985 u29 29)⟩,⟨(R u73 Z657 73),(R (R Z2005 u111 111) u119 119),Z3327,Z4128⟩,⟨Z948,Z2240,Z3737,Z948⟩,⟨(R (R (R Z1256 u9 9) u26 26) u29 29),(R Z2459 u64 64),Z3886,(R (R (R Z1256 u9 9) u26 26) u29 29)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),Z4026⟩,⟨Z752,(R u56 Z2031 56),Z3493,Z4150⟩,⟨(R u82 Z1000 82),Z2276,Z3787,(R u82 Z1000 82)⟩,⟨Z1349,(R (R Z2537 u81 81) u97 97),Z3916,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1411 32),(R (R Z2642 u119 119) u123 123),(R Z3944 u14 14)⟩,⟨Z544,Z1881,Z3071,(R Z4056 u29 29)⟩,⟨Z812,(R u107 (R u73 Z2106 73) 107),Z3575,Z812⟩,⟨(R u82 Z1114 82),Z2331,Z3833,(R u82 Z1114 82)⟩⟩,⟨⟨Z302,(R u32 (R u30 Z1617 30) 32),Z2700,Z3967⟩,⟨Z616,(R u98 Z1943 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4104⟩,⟨(R u82 Z912 82),(R u107 Z2200 107),Z3680,(R u82 Z912 82)⟩,⟨Z1182,(R u63 Z2385 63),Z3873,Z1182⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1765,(R u62 (R u56 Z2767 56) 62),Z3999⟩,⟨(R Z718 u94 94),(R (R Z2010 u111 111) u119 119),Z3337,Z4134⟩,⟨(R (R Z966 u67 67) u81 81),(R u107 Z2250 107),Z3756,(R (R Z966 u67 67) u81 81)⟩,⟨Z1268,(R u128 Z2475 128),Z3900,Z1268⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1827 98),Z2958,Z4031⟩,⟨(R (R Z774 u95 95) u111 111),Z2044,Z3505,Z4159⟩,⟨(R u82 Z1010 82),Z2294,Z3799,(R u82 Z1010 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3922,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z185,Z1424,Z2647,(R Z3951 u14 14)⟩,⟨(R u107 (R u73 Z551 73) 107),(R (R Z1901 u69 69) u97 97),(R (R Z3093 u59 59) u64 64),(R Z4060 u29 29)⟩,⟨Z821,(R u34 Z2128 34),Z3614,Z821⟩,⟨Z1132,(R u62 Z2343 62),Z3848,Z1132⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3973⟩,⟨(R (R (R Z643 u9 9) u14 14) u29 29),Z1971,Z3317,Z4108⟩,⟨Z922,(R (R u107 Z2218 107) u111 111),Z3688,Z922⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u63 Z2398 63),Z3877,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z385,Z1778,(R u56 Z2875 56),Z4011⟩,⟨(R Z722 u94 94),Z2016,Z3437,Z4139⟩,⟨(R u18 Z972 18),(R u107 Z2255 107),Z3762,(R u18 Z972 18)⟩,⟨(R u73 Z1277 73),(R u128 Z2480 128),Z3906,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1837 98),(R Z2962 u123 123),Z4038⟩,⟨(R u32 Z783 32),(R Z2058 u120 120),Z3525,(R u32 Z783 32)⟩,⟨Z1039,(R Z2302 u61 61),Z3805,Z1039⟩,⟨(R Z1388 u95 95),(R u98 (R u82 Z2577 82) 98),Z3928,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1440,Z2656,(R Z3955 u14 14)⟩,⟨Z575,(R u34 Z1910 34),(R u128 Z3110 128),Z4083⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2151 98),Z3620,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2362,Z3859,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z318,(R u98 Z1735 98),Z2745,Z3978⟩,⟨(R u73 Z650 73),(R Z1984 u55 55),Z3321,Z4124⟩,⟨Z936,Z2223,Z3706,Z936⟩,⟨Z1211,Z2446,Z3882,Z1211⟩⟩,⟨⟨Z403,Z1799,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4020⟩,⟨(R Z747 u31 31),(R u56 Z2021 56),Z3464,Z4144⟩,⟨(R u18 Z985 18),(R u107 Z2259 107),Z3773,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),Z2499,Z3911,(R u82 Z1329 82)⟩⟩,⟨⟨Z497,Z1852,Z2968,Z4043⟩,⟨(R u32 Z794 32),(R (R Z2088 u9 9) u43 43),Z3540,(R u32 Z794 32)⟩,⟨Z1053,Z2320,Z3823,Z1053⟩,⟨(R (R Z1392 u95 95) u123 123),Z2594,Z3933,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u32 Z1401 32),Z2624,(R Z3940 u14 14)⟩,⟨(R u73 Z539 73),Z1867,Z2995,(R Z4051 u29 29)⟩,⟨Z807,(R u73 Z2097 73),Z3560,Z807⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2328 u111 111) u125 125),Z3830,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z288,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2682,Z3963⟩,⟨Z612,(R u98 Z1937 98),(R u62 Z3194 62),Z4093⟩,⟨(R u82 Z907 82),(R u98 Z2161 98),Z3644,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2378 u126 126),Z3864,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3989⟩,⟨Z660,(R Z2006 u111 111),Z3328,Z4130⟩,⟨Z950,Z2241,Z3738,Z950⟩,⟨(R (R (R Z1260 u9 9) u26 26) u29 29),(R Z2460 u64 64),Z3895,(R (R (R Z1260 u9 9) u26 26) u29 29)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z4027⟩,⟨Z755,Z2039,Z3495,Z4153⟩,⟨(R u82 Z1007 82),Z2278,Z3789,(R u82 Z1007 82)⟩,⟨Z1355,(R (R Z2538 u81 81) u97 97),(R Z3918 u14 14),Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1412 32),(R Z2644 u123 123),(R (R Z3945 u14 14) u29 29)⟩,⟨(R u107 Z545 107),Z1886,Z3085,(R Z4057 u29 29)⟩,⟨Z814,(R u73 Z2109 73),Z3577,Z814⟩,⟨(R u82 Z1115 82),(R u62 Z2332 62),Z3835,(R u82 Z1115 82)⟩⟩,⟨⟨Z307,(R u32 (R u30 Z1620 30) 32),Z2710,Z3969⟩,⟨Z617,(R u98 Z1948 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4105⟩,⟨(R u82 Z914 82),(R u107 Z2205 107),Z3682,(R u82 Z914 82)⟩,⟨(R u32 Z1187 32),(R u63 Z2390 63),Z3874,(R u32 Z1187 32)⟩⟩,⟨⟨Z353,(R Z1768 u43 43),Z2789,Z4002⟩,⟨Z719,Z2011,Z3339,Z4135⟩,⟨(R (R Z967 u67 67) u81 81),(R u107 Z2252 107),Z3758,(R (R Z967 u67 67) u81 81)⟩,⟨(R u73 Z1271 73),(R u128 Z2477 128),Z3901,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4032⟩,⟨(R (R Z775 u95 95) u111 111),Z2046,Z3506,Z4160⟩,⟨(R u82 Z1011 82),(R Z2297 u61 61),Z3800,(R u82 Z1011 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3923,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1429,(R u56 Z2652 56),(R Z3952 u14 14)⟩,⟨(R u107 (R u73 Z554 73) 107),(R (R Z1903 u69 69) u97 97),(R (R Z3094 u59 59) u64 64),(R Z4062 u29 29)⟩,⟨(R Z826 u96 96),(R u34 Z2131 34),Z3617,(R Z826 u96 96)⟩,⟨Z1135,Z2356,Z3849,Z1135⟩⟩,⟨⟨Z314,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3974⟩,⟨(R u73 Z645 73),(R Z1979 u55 55),Z3318,Z4109⟩,⟨Z924,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3697,Z924⟩,⟨(R u56 Z1192 56),(R u63 Z2402 63),Z3879,(R u56 Z1192 56)⟩⟩,⟨⟨Z386,(R u107 Z1780 107),(R u56 Z2878 56),Z4013⟩,⟨(R Z723 u94 94),(R u56 Z2017 56),Z3439,Z4141⟩,⟨(R u18 Z981 18),(R u107 Z2256 107),Z3763,(R u18 Z981 18)⟩,⟨(R u73 Z1280 73),(R u128 Z2481 128),Z3908,(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 Z455 73),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z4040⟩,⟨Z784,Z2064,Z3536,Z784⟩,⟨(R (R Z1044 u22 22) u29 29),Z2307,Z3806,(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3930,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1442 u96 96),(R u56 Z2664 56),(R Z3956 u14 14)⟩,⟨Z584,(R u34 Z1917 34),(R u128 Z3114 128),Z4085⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2152 98),Z3632,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2364,Z3860,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3979⟩,⟨(R u73 Z651 73),Z1985,Z3323,Z4125⟩,⟨Z937,Z2235,Z3726,Z937⟩,⟨Z1214,Z2453,Z3883,Z1214⟩⟩,⟨⟨Z404,(R u34 Z1800 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4022⟩,⟨(R Z748 u31 31),(R u56 Z2025 56),Z3465,Z4147⟩,⟨(R u82 Z997 82),Z2262,Z3774,(R u82 Z997 82)⟩,⟨Z1341,Z2511,Z3912,Z1341⟩⟩,⟨⟨Z498,Z1854,(R u62 Z2971 62),Z4044⟩,⟨(R u32 Z796 32),(R u107 Z2091 107),Z3542,(R u32 Z796 32)⟩,⟨Z1058,(R (R Z2323 u111 111) u125 125),Z3826,Z1058⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3934,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
