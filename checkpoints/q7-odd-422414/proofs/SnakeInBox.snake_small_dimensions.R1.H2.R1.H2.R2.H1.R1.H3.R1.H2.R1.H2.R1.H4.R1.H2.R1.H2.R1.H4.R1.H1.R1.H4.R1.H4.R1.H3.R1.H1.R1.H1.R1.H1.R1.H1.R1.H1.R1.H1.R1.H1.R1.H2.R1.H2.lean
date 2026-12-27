import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2456161 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15637815465) (lf 123709085556881) (lf 3178821)) (node (lf 96216999387275) (lf 864788446912512144) (lf 68725718605901) (lf 15369207836)) (node (lf 1253401) (lf 1126002723126591642) (lf 136904835915945) (lf 15369453626)) (node (lf 4362346513) (lf 7047094345) (lf 7986798647) (lf 16644874360))) (node (node (lf 10134610055) (lf 8633859947400709554314) (lf 14564368595) (lf 85771570872336)) (node (lf 97316510998665) (lf 6863008549520194945170) (lf 53332555735073) (lf 1335386)) (node (lf 1946378251) (lf 103916399599773) (lf 1062978719843958954) (lf 136352327729216)) (node (lf 123708011454609) (lf 113813212455051) (lf 8389615723) (lf 16241361010))) (node (node (lf 900812294652559497) (lf 26941189316623) (lf 64876689539094) (lf 9664593936)) (node (lf 10134659219) (lf 531455546046595094) (lf 1013431976446263456) (lf 113261375242286)) (node (lf 88521223397525) (lf 12953452704) (lf 64329148424243) (lf 1015875)) (node (lf 1482915) (lf 14832738445) (lf 4722929499901061333052) (lf 1482915))) (node (node (lf 112709673787531) (lf 35737416622121) (lf 1008925627771322520) (lf 128653061865496)) (node (lf 117110136316053) (lf 67624059232283) (lf 531481937547378758) (lf 12214550582)) (node (lf 8117414157133615890572) (lf 1745101) (lf 68727597867123) (lf 917594)) (node (lf 127004935774343) (lf 999913480378695822) (lf 8657969249) (lf 127004935774343)))) (node (node (node (lf 1597575) (lf 58827831894059) (lf 1008921229187940496) (lf 3162443)) (node (lf 113811198713999) (lf 92487031301390908245950482) (lf 68725987057741) (lf 133051376877596)) (node (lf 119307817394327) (lf 35738222026781) (lf 1117020815994978472) (lf 133053390143546)) (node (lf 53330676293661) (lf 13490512009) (lf 66528440393785) (lf 15435956326))) (node (node (lf 13355901063) (lf 11879686315) (lf 14832836821) (lf 100065222246416)) (node (lf 114910844559497) (lf 7852204085) (lf 576514084523606048) (lf 15704809578)) (node (lf 6107127827) (lf 851282596235411612) (lf 68727060930667) (lf 1597530)) (node (lf 1008911880453062800) (lf 927853687049044106) (lf 8255332443) (lf 1008911880453062800))) (node (node (lf 9597722763) (lf 25841342136334) (lf 8120967257) (lf 85772107743256)) (node (lf 10403111059) (lf 12282380438) (lf 106994141370980030466244642) (lf 15369355310)) (node (lf 121506572230805) (lf 811075) (lf 138005152948403) (lf 15369617486)) (node (lf 1482925) (lf 43985767317518) (lf 1056887) (lf 1482925))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 67626072694811) (lf 10201563160)) (node (lf 3691192343) (lf 549471593488007194) (lf 128108608643271) (lf 126456051843126)) (node (lf 2147696662) (lf 1630279) (lf 134706483601589) (lf 15369764960)) (node (lf 127005875298439) (lf 53331750412305) (lf 3187075) (lf 127005875298439)))) (node (node (node (lf 1335443) (lf 102815948431499) (lf 6107586579) (lf 3162467)) (node (lf 927820697673220230) (lf 133602945179827) (lf 123709890863261) (lf 11678277678)) (node (lf 720660063086346376) (lf 68723839311925) (lf 549497984988561450) (lf 113262583201856)) (node (lf 106113677893785) (lf 15638143177) (lf 136905574121688) (lf 15704391786))) (node (node (lf 92918464454791) (lf 12685025453) (lf 14832803989) (lf 13087408144)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 123710025179345) (lf 16644333688)) (node (lf 102814874558611) (lf 576496490458316832) (lf 130307430383788) (lf 15435874371)) (node (lf 811043) (lf 14027432139) (lf 8255135803) (lf 811043))) (node (node (lf 10403045515) (lf 96218744414351) (lf 136904298930389) (lf 102264782405656)) (node (lf 14161240211) (lf 35737953558581) (lf 8929278099347788546210) (lf 133052584837166)) (node (lf 121506572181645) (lf 1859779) (lf 138005018599603) (lf 133054732320846)) (node (lf 1368103) (lf 122609573945547) (lf 2048222) (lf 1368103))) (node (node (lf 1171471) (lf 106114751783081) (lf 549489738181591066) (lf 100066027552796)) (node (lf 188423) (lf 103916399583387) (lf 127558852821190) (lf 136351656640566)) (node (lf 1318945) (lf 127007486189767) (lf 8121147507) (lf 133055940280416)) (node (lf 8486322021408760414342) (lf 62128917192777) (lf 3244315) (lf 8486322021408760414342)))) (node (node (node (lf 4764852231) (lf 129205167055019) (lf 116562394103954) (lf 3252619)) (node (lf 97316511015049) (lf 102816619585683) (lf 121510263619740) (lf 12886237248)) (node (lf 972865490711134344) (lf 106115557187765) (lf 138004481728683) (lf 126456722931776)) (node (lf 123708011454621) (lf 1663051) (lf 16712007896) (lf 16241279088))) (node (node (lf 110511187435657) (lf 15906349229) (lf 7986634775) (lf 9664503824)) (node (lf 1204243) (lf 1098981675319574676) (lf 123709622460577) (lf 102266258800686)) (node (lf 102265051635850) (lf 106115489988768) (lf 576522881958805552) (lf 917571)) (node (lf 1859747) (lf 14832771277) (lf 138004951548090) (lf 1859747))) (node (node (lf 13624369291) (lf 96768768655502) (lf 123709622395033) (lf 10201284632)) (node (lf 86321931657363) (lf 66524279136281) (lf 1908965) (lf 105565330604086)) (node (lf 8117288054694580748428) (lf 1745091) (lf 1126034063570387122) (lf 827482)) (node (lf 96218610196615) (lf 122609439662223) (lf 8658067521) (lf 96218610196615))) (node (node (lf 43433863553039) (lf 106114751733905) (lf 53332555817037) (lf 13087506460)) (node (lf 83573018345606) (lf 846779546229620890) (lf 1908841) (lf 13087752250)) (node (lf 6509830173) (lf 927851487757353094) (lf 7986896999) (lf 15705350250)) (node (lf 11879653543) (lf 114912858316945) (lf 3309875) (lf 11879653543))))) (node (node (node (node (lf 1138823) (lf 15637749897) (lf 123709085524113) (lf 3227973)) (node (lf 113809185431691) (lf 864788446778294416) (lf 68725718605853) (lf 126454307012636)) (node (lf 88520954929301) (lf 1548349) (lf 136904835670185) (lf 126456320278586)) (node (lf 6509830161) (lf 14027399367) (lf 974903) (lf 1015909))) (node (node (lf 11208351879) (lf 8633913990596238000266) (lf 14832804051) (lf 9663963152)) (node (lf 114908697043081) (lf 8929043885775664726162) (lf 576514084792107088) (lf 15033720928)) (node (lf 3959660571) (lf 106115557138589) (lf 1126029664986939562) (lf 12885917760)) (node (lf 864779649611399312) (lf 129206375243915) (lf 8389615707) (lf 16644014200))) (node (node (lf 1138699) (lf 26391433527334) (lf 1777753) (lf 133050571571216)) (node (lf 10403094675) (lf 531454995955236886) (lf 1013430876934635680) (lf 11677679662)) (node (lf 121506840682651) (lf 581699) (lf 4501537042520553046066) (lf 1597564)) (node (lf 1417385) (lf 15906480269) (lf 4722929499901061201980) (lf 1417385))) (node (node (lf 95118293049483) (lf 35737416622097) (lf 1117012018828214424) (lf 10201464856)) (node (lf 954862087250813074) (lf 549472143847866410) (lf 531481937547378726) (lf 123157516910646)) (node (lf 1812127759) (lf 1876173) (lf 112434528969722038816768052) (lf 16241279066)) (node (lf 100617059360903) (lf 999912930287337614) (lf 8657969217) (lf 100617059360903)))) (node (node (node (lf 1204363) (lf 102816082665643) (lf 1728595) (lf 3244363)) (node (lf 113811198697611) (lf 92487031319405306755432466) (lf 53332555702301) (lf 136349911810076)) (node (lf 119307817394325) (lf 68723839311931) (lf 549498535348551754) (lf 136351925076026)) (node (lf 53330676293657) (lf 14564335817) (lf 4722911483303528431672) (lf 133056342933606))) (node (node (lf 13356032135) (lf 12684992683) (lf 16443449557) (lf 102264245534736)) (node (lf 114910844690577) (lf 7852236853) (lf 123710025212121) (lf 1335408)) (node (lf 6107127819) (lf 864795044384964764) (lf 68727060930637) (lf 15033172035)) (node (lf 1008911880453030032) (lf 1053954476615417994) (lf 8255332411) (lf 1008911880453030032))) (node (node (lf 10403029131) (lf 97318524510375) (lf 6510288921) (lf 10939990040)) (node (lf 12013723795) (lf 100617260679318) (lf 133606435250403) (lf 126455514972206)) (node (lf 103914654638221) (lf 1630403) (lf 134706483716307) (lf 126457662455886)) (node (lf 1876141) (lf 43985767284750) (lf 1007735) (lf 1876141))) (node (node (lf 774704907479523466) (lf 62126769446929) (lf 67626072629275) (lf 10469269532)) (node (lf 204823) (lf 103916399648939) (lf 128108608643239) (lf 128655075131446)) (node (lf 2147696654) (lf 6912811079) (lf 136905641074869) (lf 126458870415456)) (node (lf 6715398561535624495238) (lf 62127843434513) (lf 3227907) (lf 6715398561535624495238)))) (node (node (node (lf 1597587) (lf 129205167038635) (lf 102158438020455122562727954) (lf 3309923)) (node (lf 927837190347636870) (lf 102816485367955) (lf 123160135106764) (lf 12214255651)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 130307900334283) (lf 12885639232)) (node (lf 123705863938201) (lf 14564270217) (lf 16712106216) (lf 133056611369066))) (node (node (lf 110510650499207) (lf 11879686285) (lf 16443416725) (lf 113259361976336)) (node (lf 7674638256168252850316) (lf 12685058197) (lf 123710025179297) (lf 1015843)) (node (lf 102814874558603) (lf 576496490458251296) (lf 62129454063665) (lf 15436636262)) (node (lf 1368227) (lf 14832738507) (lf 16846315755) (lf 1368227))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 123709622493337) (lf 105563317338136)) (node (lf 14161436819) (lf 35737953558569) (lf 827491) (lf 136351119769646)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 133605898215603) (lf 136353267253326)) (node (lf 30239724199943) (lf 122609439695047) (lf 8658067577) (lf 30239724199943))) (node (node (lf 1140973575) (lf 97318524493969) (lf 549489187821797402) (lf 102265050841116)) (node (lf 450583) (lf 102816351084699) (lf 127558852821158) (lf 12214829110)) (node (lf 2214830105) (lf 113812943986823) (lf 8121147495) (lf 136354475212896)) (node (lf 8486322024707295297670) (lf 53331750363153) (lf 3326235) (lf 8486322024707295297670)))) (node (node (node (lf 9597689991) (lf 129204361715851) (lf 133055068520594) (lf 3187075)) (node (lf 114908697059465) (lf 133603213631667) (lf 15101321423) (lf 1597603)) (node (lf 972865490711117960) (lf 106115557187757) (lf 129207851638955) (lf 128655746220096)) (node (lf 106113677861009) (lf 58829979639883) (lf 136905574121688) (lf 16643981424))) (node (node (lf 110512261177481) (lf 15906218125) (lf 7986536471) (lf 15369109520)) (node (lf 3422773267) (lf 1499191) (lf 1013431976714764496) (lf 105564793733166)) (node (lf 102264984453258) (lf 12953551024) (lf 576522881690370096) (lf 1597552)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 68727731888189) (lf 10773348927599370633250))) (node (node (lf 13624500363) (lf 96218677297294) (lf 136904298930329) (lf 123155503644696)) (node (lf 99516339626131) (lf 66524816023577) (lf 1941733) (lf 12214362166)) (node (lf 8117414157133615939732) (lf 1679561) (lf 1099011914909499570) (lf 1876058)) (node (lf 127005338443943) (lf 999913480378728646) (lf 8658034801) (lf 127005338443943))) (node (node (lf 3154239499) (lf 864788446912544936) (lf 68725987057755) (lf 113260167282716)) (node (lf 100065759912082) (lf 1126003273486450858) (lf 66528037642343) (lf 113262180548666)) (node (lf 2214797329) (lf 1035937878814244998) (lf 974963) (lf 1876080)) (node (lf 11342766217) (lf 123709085573321) (lf 3326259) (lf 11342766217))))) (node (node (node (node (lf 1204359) (lf 1044931881915957384) (lf 1008921229322191048) (lf 3293509)) (node (lf 96216999387271) (lf 1466419) (lf 68725987057749) (lf 128653330300956)) (node (lf 84122774184073) (lf 35738222026805) (lf 1049465172316979368) (lf 128655343566906)) (node (lf 6510092321) (lf 14564270279) (lf 2039929) (lf 1876092))) (node (node (lf 13355835527) (lf 8633913991695749628042) (lf 16443416787) (lf 10939924496)) (node (lf 114910844559501) (lf 8929061900174174208146) (lf 576514084792107040) (lf 1876131)) (node (lf 6107144219) (lf 106115557073053) (lf 1126029114627145898) (lf 13826023502)) (node (lf 1008894837687255184) (lf 129206509461643) (lf 8389615675) (lf 1008894837687255184))) (node (node (lf 1812062219) (lf 26391433527310) (lf 6510288981) (lf 136349106503696)) (node (lf 12013707411) (lf 100617327796375) (lf 1859683) (lf 123156980039726)) (node (lf 86322065875085) (lf 614467) (lf 4501537042520552914994) (lf 13825163342)) (node (lf 1482921) (lf 8707854109071898132620) (lf 4722929499900524331068) (lf 1482921))) (node (node (lf 95118293082253) (lf 62126769446959) (lf 67626206978075) (lf 133051108442136)) (node (lf 954862087519248530) (lf 549472143847866394) (lf 531481937547149350) (lf 12214640694)) (node (lf 17593931055118) (lf 1876181) (lf 136905641320661) (lf 16643981402)) (node (lf 127005875364007) (lf 1712209) (lf 8657838145) (lf 127005875364007)))) (node (node (node (lf 1335435) (lf 96218878664843) (lf 6107603027) (lf 3342675)) (node (lf 113811198697607) (lf 102816619602099) (lf 68725987057693) (lf 10469998620)) (node (lf 119307280490633) (lf 68723570860061) (lf 549498535348551722) (lf 12483264570)) (node (lf 53330676293649) (lf 15638077641) (lf 4722911483302723125304) (lf 136354877866086))) (node (node (lf 7305658333200028598407) (lf 11611234445) (lf 14564368533) (lf 105562780467216)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 123710025212113) (lf 16241279011)) (node (lf 6107389979) (lf 1581121) (lf 130307900154029) (lf 15033983072)) (node (lf 319523) (lf 1053955576127045770) (lf 8255266907) (lf 319523))) (node (node (lf 11476770955) (lf 97318524510351) (lf 8120901657) (lf 95667712540696)) (node (lf 14161207443) (lf 12282282134) (lf 8634112179769926238370) (lf 128654538260526)) (node (lf 121508719763613) (lf 1663171) (lf 134706483716275) (lf 128656685744206)) (node (lf 1876149) (lf 43435675926542) (lf 8590934134) (lf 1876149))) (node (node (lf 918828891648401546) (lf 106114751783085) (lf 549489738181656650) (lf 10940022812)) (node (lf 3691192343) (lf 103916399648923) (lf 128108608413863) (lf 12214730806)) (node (lf 2147663886) (lf 6912860231) (lf 1103514964915290292) (lf 128657893703776)) (node (lf 8486322024707362447522) (lf 62128917192781) (lf 3293443) (lf 8486322024707362447522)))) (node (node (node (lf 873787397950750854) (lf 129204227498123) (lf 133604958691475) (lf 3309941)) (node (lf 1187857) (lf 133603213615283) (lf 123160135106716) (lf 12215148598)) (node (lf 972865490711134356) (lf 68723839311917) (lf 130307900334251) (lf 123158187999296)) (node (lf 106113677893777) (lf 15638012041) (lf 16712106200) (lf 136355146301546))) (node (node (lf 92919001325703) (lf 15906250925) (lf 7986683987) (lf 9664413712)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 123710025113761) (lf 1335420)) (node (lf 85772310036618) (lf 576496490189815840) (lf 576522881959002192) (lf 15704342595)) (node (lf 1400995) (lf 15906480331) (lf 16846315707) (lf 1400995))) (node (node (lf 13624270987) (lf 96768768688294) (lf 136903762026649) (lf 13087473688)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 958565) (lf 11677958190)) (node (lf 121508719730829) (lf 1646787) (lf 1126034063570518226) (lf 13825441870)) (node (lf 56628540203047) (lf 113813078204559) (lf 8658067569) (lf 56628540203047))) (node (node (lf 3154255887) (lf 106114751783057) (lf 1810525) (lf 105563585773596)) (node (lf 100615582834835) (lf 138001260109995) (lf 127558852591782) (lf 105565599039546)) (node (lf 2214830097) (lf 127007083520135) (lf 991351) (lf 15033401440)) (node (lf 1384489) (lf 62128917192721) (lf 3195173) (lf 1384489)))) (node (node (node (lf 10134560903) (lf 129205167022219) (lf 7852433491) (lf 3219847)) (node (lf 97317584773263) (lf 133602945163411) (lf 15034212558) (lf 13825761358)) (node (lf 1269787) (lf 106115557187741) (lf 1126029664987136202) (lf 12885819456)) (node (lf 123705863905425) (lf 99740291179273090748661770) (lf 2056315) (lf 1015920))) (node (node (lf 900812294115631238) (lf 8707709976289488486540) (lf 64877092290582) (lf 126453501706256)) (node (lf 5570256915) (lf 65424767508503) (lf 1013431976714764448) (lf 11677491246)) (node (lf 1286173) (lf 12953551008) (lf 1990771) (lf 16241942642)) (node (lf 1384611) (lf 14027432077) (lf 68726792364093) (lf 1384611))) (node (node (lf 7453250302387237781643) (lf 1450033) (lf 136903761928345) (lf 15369175064)) (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 2007269) (lf 13087719478)) (node (lf 8117414157133615939724) (lf 1745097) (lf 1126033512673722546) (lf 15435874394)) (node (lf 100616656707719) (lf 936862535504150670) (lf 8658034785) (lf 100616656707719))) (node (node (lf 3154239495) (lf 797232803100295312) (lf 53332555816989) (lf 10469720092)) (node (lf 100065759912070) (lf 1126003273486450842) (lf 62129453998121) (lf 12482986042)) (node (lf 4362346521) (lf 1035941177349128326) (lf 7986896951) (lf 16241279077)) (node (lf 15637749927) (lf 114912858284177) (lf 3211577) (lf 15637749927))))) (node (node (node (node (lf 1335431) (lf 1400875) (lf 941365585509941392) (lf 3342661)) (node (lf 113809185431687) (lf 63225878470707) (lf 53332555767837) (lf 10469900316)) (node (lf 119307280507029) (lf 35738222026797) (lf 9150634525732254580904) (lf 12483166266)) (node (lf 18143888220177) (lf 15638012103) (lf 66528440393817) (lf 128658296356966))) (node (node (lf 11208417415) (lf 1417261) (lf 14295916693) (lf 95667175669776)) (node (lf 114909770817673) (lf 7852171315) (lf 576514084792041504) (lf 15436374118)) (node (lf 50031738724379) (lf 864795044787683500) (lf 1941613) (lf 737347)) (node (lf 1008911880453062808) (lf 1053955576194228418) (lf 8255332459) (lf 1008911880453062808))) (node (node (lf 5033385995) (lf 26391433494542) (lf 6510288969) (lf 9664692240)) (node (lf 14161191059) (lf 12282380454) (lf 63229100089443) (lf 11677769774)) (node (lf 103914386186389) (lf 680003) (lf 138005152948451) (lf 123159127523406)) (node (lf 1876137) (lf 1695823) (lf 1056891) (lf 1876137))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 67626072694859) (lf 136349643374616)) (node (lf 1237015) (lf 549472143847800858) (lf 531481387455791142) (lf 15369420854)) (node (lf 17593931055118) (lf 1026937276964864194) (lf 136905641320629) (lf 1015898)) (node (lf 127005338427527) (lf 62128917192783) (lf 3162371) (lf 127005338427527)))) (node (node (node (lf 1597579) (lf 129204361732267) (lf 7718264915) (lf 3318163)) (node (lf 783705509597364358) (lf 100617462112403) (lf 123709890928797) (lf 11677319203)) (node (lf 119307817394313) (lf 35738221977629) (lf 549498535348355114) (lf 13087801408)) (node (lf 88521223381137) (lf 14027399305) (lf 136905641238745) (lf 15436054630))) (node (node (lf 84122371432583) (lf 15906218155) (lf 16443482325) (lf 9664225296)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 123710025212065) (lf 16241680498)) (node (lf 85232590957988797898440714) (lf 576496490458316848) (lf 130307833233580) (lf 1876163)) (node (lf 417827) (lf 1679437) (lf 8255266875) (lf 417827))) (node (node (lf 13624254603) (lf 97318524477583) (lf 66526963769369) (lf 100065759117336)) (node (lf 12013756563) (lf 100617260679318) (lf 8929260084949279064226) (lf 11677859886)) (node (lf 103914386137229) (lf 1728707) (lf 134706483585203) (lf 13825343566)) (node (lf 1026919682631073954) (lf 114912858300615) (lf 2056415) (lf 1026919682631073954))) (node (node (lf 918828892453707914) (lf 97318524526737) (lf 549489738181656602) (lf 95667980976156)) (node (lf 188435) (lf 138001394393267) (lf 127008828350631) (lf 133053121708086)) (node (lf 1745010702) (lf 6912794631) (lf 1117027413064843444) (lf 15033303136)) (node (lf 8486285992611741450374) (lf 53331750395921) (lf 3326211) (lf 8486285992611741450374)))) (node (node (node (lf 1105927) (lf 102816082649227) (lf 133055135768770) (lf 3342709)) (node (lf 97316511015053) (lf 133602810945683) (lf 123160135041180) (lf 12483584058)) (node (lf 972861642219094152) (lf 68723839311901) (lf 130307900137643) (lf 15369502784)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 136905574121688) (lf 15704490090))) (node (node (lf 92919001391241) (lf 12684992653) (lf 7986683927) (lf 123154966773776)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 123709890961617) (lf 100067235512366)) (node (lf 102265051635858) (lf 106115557105825) (lf 576522881959002160) (lf 15705071722)) (node (lf 1466531) (lf 13758980237) (lf 16846250171) (lf 1466531))) (node (node (lf 11476885643) (lf 96768768688270) (lf 136904298930377) (lf 113259898847256)) (node (lf 1220629) (lf 66524816023607) (lf 1876195) (lf 102266795671606)) (node (lf 6936696433977169445004) (lf 1679555) (lf 1126034063570518194) (lf 15033172058)) (node (lf 100617059377319) (lf 122609439694991) (lf 8658067553) (lf 100617059377319))) (node (node (lf 5301739535) (lf 106114751766673) (lf 53332555817045) (lf 10469531676)) (node (lf 100615582834823) (lf 138001260109979) (lf 127008761233574) (lf 12482797626)) (node (lf 4362346525) (lf 127007486173319) (lf 8121147447) (lf 15436914790)) (node (lf 3825541159) (lf 123709085573325) (lf 3309861) (lf 3825541159)))) (node (node (node (lf 11208302727) (lf 6862972516324592599178) (lf 7852466261) (lf 83572547584016)) (node (lf 114910844559503) (lf 133603213598867) (lf 1843297) (lf 737315)) (node (lf 1946378259) (lf 103916399665309) (lf 1126029664987136170) (lf 133053792796736)) (node (lf 123708011454617) (lf 129206509478091) (lf 8389615731) (lf 136355683172466))) (node (node (lf 900812294652502150) (lf 1433647) (lf 64877092192278) (lf 128652524994576)) (node (lf 5570453523) (lf 531455546046693398) (lf 1013431976714698912) (lf 13087653934)) (node (lf 3394471143134332141588) (lf 106115489988768) (lf 65428794531891) (lf 16644595832)) (node (lf 1417379) (lf 15906611405) (lf 4722929499901061333084) (lf 1417379))) (node (node (lf 86321394720907) (lf 35737416622125) (lf 1117015867454554312) (lf 126454038577176)) (node (lf 117108525703317) (lf 1531963) (lf 1892455) (lf 113261912113206)) (node (lf 8117414155484147122316) (lf 1876169) (lf 2007157) (lf 15704342618)) (node (lf 127005875314855) (lf 999913480378728590) (lf 8658034753) (lf 127005875314855))) (node (node (lf 5301985295) (lf 864788446912544912) (lf 68725718605909) (lf 123155772080156)) (node (lf 100065692762246) (lf 1126003273486385306) (lf 136904835915977) (lf 123157785346106)) (node (lf 6509830169) (lf 5973352521) (lf 974951) (lf 16242221170)) (node (lf 11879653513) (lf 123709085573265) (lf 3350935) (lf 11879653513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9631b82670d89 0x1e9e133826b0d75 0x1e9c31382650c59 0x1ea61c583668f4f) (w 0x1eae1f1838307bd 0x912270c57309c1 0x75427347ad80ea 0x1ebe096816889cf)) (q (w 0x1ec63b2870b030a 0x12a23d9c4cb09e1 0x9ac29d47b5830a 0x1ee62d885cc8f6f) (w 0x14723ddc5730b99 0x14223dec34d06a2 0xec43d447bf83fa 0xff41b347c187c2))) (q (q (w 0x86412d47c387f2 0x1f1e0f182cc8f8b 0xf9425447c981ee 0x1f3613283348f97) (w 0x6143e7c0f30f5d 0x1f4e07a82c88fa3 0x1bf23eac0e70591 0x1e323ebc5ad0b5e)) (q (w 0x5aa3ecc5750afe 0x15d436947db825a 0x15d42c186f08fbb 0x1f063e083e28fbf) (w 0x1f862b985770dd1 0x1f8437885810f19 0x1f8e10482448fc3 0x1f960c281810c6d)))) (q (q (q (w 0x1f9e0db829f0029 0x141e1c384ed0a0d 0x5b23f4c01f007d 0x64c38a47eb81d2) (w 0x79427947ed8322 0x1fc622c84c08fdf 0x13743c0845b0b35 0x168c386459b89b2)) (q (w 0x168c39447f38dfa 0x17643ba47f58e86 0x1ca435080148fef 0x1bf409881330d43) (w 0x1ad43a180148ff3 0x1c3c34c80148ff7 0x1a8c39680148d33 0x1be434b80148d47))) (q (q (w 0xd0411883288d2f 0x8d419f47fd867a 0x4e400581368fff 0x4e61fb8366826f) (w 0x1e8a352c6a50029 0x32407f48018aea 0x20162c186d89007 0x1a5636e86950029)) (q (w 0xcfa403c20d04ad 0x160c379480984da 0x20360f282ce9017 0x203e37184490de1) (w 0x1dca408c1fd039d 0x204e371871505ae 0x6ec2fe861d0be9 0x17f62ba87728beb))))) (q (q (q (q (w 0x1b5430ec26d039d 0x170a40ac7850d6a 0x9c436a48178b3e 0x18041a94815902a) (w 0x1e1435a81ce9033 0x206e2ba870a8d6b 0x96a40ec45b0fbd 0x9c430e481f80a2)) (q (w 0xcec11482fa8c3b 0x159c40848218636 0x6cc2ca859909ba 0x208e26e85569023) (w 0x209617e805705f5 0x209e36282170d45 0x148a414c21904a9 0x1c7a415c5b70432))) (q (q (w 0x1c7a416c7210ae2 0x132c28f482f8af6 0x20ce24d85d09063 0x20d62ed85e10ee5) (w 0x20de38a85dd0e41 0x20dc2f285df0ee5 0xad410081ce906f 0x20e611885950b32)) (q (w 0x20ee33485d50cc5 0x20f60d981b7058d 0x161422d859b1072 0x166e0cf833d0682) (w 0xacc218815301c9 0xf6c02a808e82a7 0xd2c1bd483987c2 0xd341d98366907f)))) (q (q (q (w 0xb1a420c4bf07b6 0x16c43af4843855a 0x2102422c7d70e0a 0x3040a9484787ee) (w 0x794421861c82a7 0x15d43c0461d907a 0x21260f284f4907b 0x16c425c1e504b5)) (q (w 0x22c1f083df06f6 0xc2c184868c909b 0x21462cf85cc909f 0x214e1a5835109ed) (w 0xbfa16ec5f505b9 0x17d62e78217103e 0x207e34886bf0029 0x30c218814901c9))) (q (q (w 0x1c9434e80148293 0x215615780e48d3b 0x215e33f81250ead 0x216626b84dd0aa9) (w 0x22c42dc21704ad 0x83c296852090bb 0x6cc0f7485f873e 0xac42a482a483df)) (q (w 0x75c138825890c3 0x1c0c091868290c7 0x1dbc2ee879a90cb 0xa3417d4867906a) (w 0x13742c948698632 0xa64164486b89b2 0xec4204486d81ea 0x21be1f083e30716)))))) (q (q (q (q (q (w 0x1d5a438c4490da5 0x21ce33f87750906 0x21d611582390a45 0x21de26d83bb0a61) (w 0x21e61ae83610811 0xf8243dc5610b15 0xc5c198487d86ee 0xc3410482e690ff)) (q (w 0x162e226858a9103 0x220e02680530159 0x1d72442c5290a19 0x16fa443c6e103aa) (w 0xa1417d48898a52 0x223614382c29117 0x179a447c2090491 0x10b407248918c36))) (q (q (w 0x22561c9803c9127 0x244bc30d102d 0x20fa2f3c5e90bce 0xa1416145e98706) (w 0x226e29485c49133 0x151244ec02907c1 0xb64160489f8ac2 0xf8c2f483de9143)) (q (w 0x228e11482228bd3 0xafa452c25d0665 0xc0c19848a7850a 0x22ae0e882c09153) (w 0xcea0f6c1b303d9 0x82436948ad8652 0x75412448af8e16 0x6e426b84ce9163)))) (q (q (q (w 0x15c02c8524899f 0x22d629385c49167 0x22de02980550a49 0x91a45cc2d70669) (w 0x8c412b48bb83aa 0x7e412b48bd8456 0x23061818332917f 0xbf2304c61b0c11)) (q (w 0x98c32048a99152 0x8fc13288c38d9e 0x230e3d388c2918b 0x14e2463c30d1135) (w 0xa1416448c98f4e 0x233629485389197 0xd9a467c30d0ce9 0x72414148d18852))) (q (q (w 0x10ac1c9836691a7 0x235e22b836691ab 0xd9a46cc5270b7d 0x70c13f48db8846) (w 0xa1c2a2427f8502 0x237627d85368503 0x96a46fc2010b31 0x14a429a48e18436)) (q (w 0x23960f584f291c7 0x1ffa09cc3fb0271 0x14721fdc8770472 0x192c00a47ff8b6e) (w 0x2244300464b8caa 0x52448c3530002 0xa6c16741bd837a 0x13041dc84bc91cf))))) (q (q (q (q (w 0x23ae27d853a91d3 0xc02476c267048d 0xc6c17f48ef8536 0xd04118833c91e3) (w 0x23d62af85c291e7 0x23de25f838b0979 0x133247cc4830b89 0xec1b344cd89ae)) (q (w 0x1794391403b838e 0xe141bc48fb8bae 0x12541b0849691fb 0x125e1fa84a8892b) (w 0xb2247fc05907c5 0x10bc2aa49018536 0x24162d886c29207 0x1292483c5c70661))) (q (q (w 0x1d431449098896 0x16c43b0490b8d6e 0x243e08e8168921b 0x1572488c0eb02d1) (w 0xb22489c5b50536 0xc2c1724915851e 0x68420084be922f 0x246e2b885cc9233)) (q (w 0x11ba48ec5d70b99 0xe0c27a491f881e 0x48c4884921871a 0x21fe2ec887e9247) (w 0x101a492c5df0661 0xd7425d84bd032e 0x178c2e6492786c2 0x1684294850a9253)))) (q (q (q (w 0x172421b84a49257 0x24be0c8833c925b 0x2242498c12d08e1 0xd9a206c411081a) (w 0x235a208c45908a6 0x494238489188a2 0x73a46bc5ad0736 0x79c0ed8015041a)) (q (w 0xac415a82fa9267 0x24de03b816a926b 0x163249cc12302d1 0x17422c6c4fb089e) (w 0x5d4324493b8b6a 0x6c01f493d8c3e 0x11c249fc0b70166 0x96a4a0c5a308f6))) (q (q (w 0x8c41c48bf917e 0x1441ef483987c2 0xa6c2ab494380b2 0x251e2d186c2928b) (w 0x157415885990add 0xd741c384190aaa 0x132c2d9837911fa 0x252e2b285089293)) (q (w 0x155421085950a11 0x7f42d983671296 0x253e35f8418929b 0x15542ae82b10add) (w 0xd7427f894f12a3 0x1b2427884f7129a 0x252426585b30d7e 0x1b2429283a50746))))))) (q (q (q (q (q (q (w 0x2c26585b30d7e 0x8742b482a08747 0x132c1d185550aba 0x252600585b30d22) (w 0x1aea4a6c8750a61 0x113421f494f8682 0x28c10a805c92a7 0x38426181cf0136)) (q (w 0xdc0ce81150862 0xdb44a9409b88a6 0x15dc4a486cb01d2 0x5a2051c6b70c9a) (w 0x1dc0b64953824a 0x5c40c0894e92ab 0xf403b81ff02da 0x1b24348809b0c4e))) (q (q (w 0x2554313409b8d82 0x26c08c8171033a 0x127407f80f308a6 0x1b0405186b70016) (w 0x1adc2c0843e8137 0x1154076864c8147 0x1654221836d0146 0x1b2c051c6b70aca)) (q (w 0x255e2e986d4929f 0x1b4a4acc0f3087d 0x2524360894f0136 0x20c3e583dc8137) (w 0x129423d86d48f97 0x1154326894f82fe 0x1b0c2b285950886 0x1b3a4adc49b0d8a)))) (q (q (q (w 0x163624d86c50b1a 0xfbe1f7840d0879 0x10362c082d90b19 0x163624d87cb0d89) (w 0x163431383ef0951 0x1af421f836b06de 0x160402186c70d1e 0x126c36286c30d96)) (q (w 0x2a4088436f81e6 0x20c1a080df07ba 0x5e431386bb0cde 0xdbc0b88183030a) (w 0x1b4c438840d0c9a 0x126c36286cb12b6 0xfbe2eb86d486df 0xdec07f86c506de))) (q (q (w 0x2c35f809b0936 0x244204dc9490d6e 0x165422a864d02fe 0xfec35d436f8aca) (w 0x1b140b48171030a 0xdec1ee80f30936 0x4744a486b70d7e 0x129204dc09b00a2)) (q (w 0x3cc0b4440d88fa 0x1a3e24f849c8b1b 0x1af62e685a30da9 0x1adc2c086c78d86) (w 0x1b4a3e5c9490d96 0x1b043e589570146 0x26e4a486cb0136 0x28e2d9821d11dd))))) (q (q (q (q (w 0x1b241d182150a61 0x1ee435c47cb86c2 0x113e22784a49293 0xd024adc47b0949) (w 0x11d4252495d84f2 0x15fc48285cc92bf 0x7e40f749058d72 0x1b2c051890492c3)) (q (w 0xbea482c09b0f96 0xd842d9829b129a 0x15fc36486c31292 0x24143e586cb00ae) (w 0xfbc362409b8136 0x1b4c2b285951122 0x1b2404d83ef92ae 0x173204dc3610d7e))) (q (q (w 0x24162b987cb8b46 0x159436986d512ae 0x1b0c1d185550d96 0x16cc04d805b0a26) (w 0x1b14096836e8137 0x165435f83611122 0x1ae436186c90aca 0x16cc2b285590fce)) (q (w 0xc021b7c6bf0136 0x16cc3f3855d0a2a 0x253623d85be8a2b 0x1b1a4b1c48d0949) (w 0xdbe1b786d30aee 0x14943f3822f043d 0xfba363c5b30aba 0xfbe1b086bf0d92)))) (q (q (q (w 0x15cc35f85151291 0x252606482c88a2b 0x159436986c30a2a 0xdbc35b829d0ab2) (w 0x1b1c26586cb07de 0x1afc04d80150b66 0x2534362436f8d22 0xea42d2849b0d86)) (q (w 0x1b4c36a86b912ae 0x15742af85650fce 0x26c1b785130aaa 0xd8429385b30d7e) (w 0x19344a786c28137 0x110c44884550d8a 0x1afc36485650b2a 0x774166436f86c2))) (q (q (w 0x145618e892e8a27 0xd4a35ec5730d79 0x16942e646078c0e 0x1b4c35e86c28d8f) (w 0x13ca1b7c6cb06de 0x252c27886bd8056 0x132c2aa85310386 0xdba4a5c3610b66)) (q (w 0x1b2404d894b07de 0xdbe2a682c68137 0x13821f7c5b30ba1 0x26c1f7494b89f6) (w 0x157c293894c8137 0x129a4a7c6d50b46 0x60c254495787ca 0x259e10e87e692cb)))))) (q (q (q (q (q (w 0x25a6150800b043d 0xb924b5c2d9057d 0xf6a4b6c30d024e 0xcf24b7c3df004a) (w 0x157c2df4971833e 0xf6c4b7837a92e7 0x25de01482cc92eb 0xdec1ee49798056)) (q (w 0x25ee2bf85cc86f7 0x7ba4bec4f90a69 0x25fe16382c9004e 0x116c32680eb087d) (w 0x15fc3e549818886 0x1b2c36a86cf0baa 0x259c4b449838d86 0x13c4279802b03be))) (q (q (w 0xac40e7856f0a02 0x132c2aa855d0a4a 0xd9c1da852d1306 0x1afc36486910136) (w 0x4b4237409b8b66 0x184430d860092d3 0xe64236460186a6 0x186e2bf86ca8c23)) (q (w 0x12924c2c5d50da9 0x334164498790e2 0x8bc1cc85249313 0x10641b0853108da) (w 0x263628085989317 0x159c1b3852d039d 0x77c279498f884a 0xa442ab49918a02)))) (q (q (q (w 0x180c1a949938ace 0x155c069898a8c07 0x132c20585b3129e 0x1b5423d85a31306) (w 0x253e36486bf0136 0x155c2788501131d 0x16cc00280d306f2 0xc1d1498b8996)) (q (w 0x14c411785250752 0x126c4c5841906c2 0x132c2d9894f0d8a 0x1b2435f809b1306) (w 0x262e36183ef0d22 0x13c4279802b06f1 0x26561bb84f6931f 0x1efe27887bf09ed))) (q (q (w 0x14c24a7c94f0d85 0x140e1841906c2 0x126c4c783790a12 0x1efc04d86bf07de) (w 0x1b244c184cb1316 0xf8204dc94f0d8a 0x1754367494f8046 0x26e04d898b8daa)) (q (w 0x1ae44cbc12d05d1 0x266e1cf89749333 0x1b2a4cec3670272 0x7f4282499f92f6) (w 0x189a4d1c5991343 0xa442ac49a5832e 0x269426149a78ace 0xd4a4d2c3e507d6))))) (q (q (q (q (w 0x11ec36143538c0a 0x13861b684e08c0b 0x12944d4c4430b29 0xf224d6c5671357) (w 0x11ec25349af80ee 0x26ce22184a49363 0x24c24dac4550b29 0x49c23849318b62)) (q (w 0x22442ca49b78b62 0x26ee29585349373 0xea2270c4fb09c1 0x147c28e89bd80b6) (w 0x12fc21484c0937f 0x70c28488e49383 0x1f9c00a821f053a 0x15943df89bd06ee))) (q (q (w 0x16c2ae855506c2 0xbac115821e91cb 0x1b2434888e4937b 0x84c4cc48e58d7e) (w 0x168c4c78501039e 0xe7c36186d512a2 0x1afc36488e506ce 0x15541588285040e)) (q (w 0x20c4265855d0a3a 0x1a4404d85b31306 0x23962ea85cc8d23 0xcd24ccc11d0601) (w 0x9c16349c385aa 0xd4426749c58592 0x1fa60fd87e8899f 0x133242ac0c510a9)))) (q (q (q (w 0x6dc15244cd8372 0x7ae0d981ea854b 0x10620f9c1b303e5 0x13742b64419869e) (w 0x13460dc84d08adb 0xde21bec34b06f9 0x6dc15143798696 0x87e0da821e8547)) (q (w 0x882111c1b50445 0xd341d44221836a 0x105e1a784168753 0x7c220dc34f0835) (w 0x136428341f18366 0xa860db82a08a0f 0x8922b7c4dd0add 0xd341d54225836a))) (q (q (w 0xe9e1a683a68757 0x14121d6c34d0759 0x1364284450589b2 0x14c626d85308a13) (w 0x2182297c4db0a5d 0xcb44614861836e 0x235626e88d49187 0x23f2451c1b51145)) (q (w 0x16cc41848fd8696 0x26f60db89bc9063 0xe723dac5e50f69 0x13542b1439d868a) (w 0xa2e0d7828a8ac7 0x104a144c1af0511 0x6c42644413868e 0x132607b85128363)))))))) (q (q (q (q (q (q (q (w 0x220224bc5e1092d 0x168c48e45138b4a 0x249e24789269103 0x2132499c1b51265) (w 0x168c236484d801e 0x27262f284a4938f 0x14d248bc5a5122d 0x160c4ac49cb8bc2)) (q (w 0x210624d884092b3 0x2142423c35b108d 0x160c2e649cd8bb2 0x27460bd87ae939f) (w 0x22f6c5ed0001 0x17ac00045ef8bde 0x6ee2fb81ba8003 0x180a000c6190001))) (q (q (w 0x183c2f645eb8c32 0xd4e30783528bdb 0x17ea2f9c5ff0be5 0x17fc2f745f78bfe) (w 0x6ce0d980148bdf 0x520e0c1c10029 0x6d400a41b98372 0x6de0db8014836b)) (q (w 0x520dfc1bf0029 0x1abc00a45fb8d4e 0x180e35580148bff 0x52307c66d0029) (w 0x1aa400a46198d62 0x5631280148cdb 0x73a003c007039d 0x440e7400d801a)))) (q (q (q (w 0x73e34d81ce8023 0x6c626983490361 0x1332269c72f0d49 0x135c26844cd86a2) (w 0x141e0fe850689a3 0x73a0dcc3510371 0x1ccc2fd41cf8e5e 0x17fe39e85fe8bf7)) (q (w 0x183a301c73b0c05 0x1cfc30c460f8cf2 0x189639b866c8c33 0x213200ac6310029) (w 0x5cc49146318006 0x1a6e2eb895a8cdb 0x1062352c363108d 0xb240f546a781a6))) (q (q (w 0x34c1bc84f703fa 0xd8420c8005019a 0xfbc24d898f0752 0x132c418851d00b6) (w 0x16cc04d86911306 0x11442ca46a98d7e 0x1abe00f81ee8d57 0x1ac60068007036d)) (q (w 0x1934397c12d1221 0x211e0b881930e67 0x267a426c5ad0b99 0x1aa436686c30b5a) (w 0x274e02b82209307 0xc0417e822b0441 0x275e185833293ab 0xcf24ecc12d05c9))))) (q (q (q (q (w 0x67c39949db8652 0x17b42fc473382e2 0x260e4c589828bf3 0x240a4eec1250b19) (w 0x10942ae49038846 0x235c33749df8aae 0x1b0423a849113c3 0xafa4f1c6c30936)) (q (w 0xe6c49549e581e6 0xf6c02a83aa93cf 0x1f742e649e987c2 0x27b62ba85cc93d7) (w 0x16424f7c84d0d99 0xffc464497d92fa 0x3bc2f748c987ca 0x23e2077c16d01e2))) (q (q (w 0x22444f540f1861a 0x14a4078866f124e 0x1b5436186b90d9e 0xd9c2e8859d0b6a) (w 0x1aa436686bf0d92 0x27c6192833e91f3 0x1b34186889b0d9d 0x123c33786d508ea)) (q (w 0x14a439988c893e7 0x27cc25d84bd0d9e 0x1732399c6d50d9a 0x22443ee88c98b3a) (w 0xd9c35488f90e66 0x1ae42ce86bf0d92 0x1cce2e886c30b6a 0x1f7623a848f13c1)))) (q (q (q (w 0x14a44f5856512f9 0x235a47cc6cd0d9e 0x269433788d78906 0xd9c36787dd11f2) (w 0x126c36086bf0d92 0x1b3439986c30b5a 0x11c23eec6d50d52 0x4b417286d50b7a)) (q (w 0x1adc285829b0d72 0x15642628285139e 0x1f74210842b0aaa 0x1b04361839b0b5a) (w 0xd9c39985cf0936 0x1aa436686c90d7e 0x16f64d786268a17 0x189c20081970985))) (q (q (w 0x19bc4d283c900ee 0xe6c28589e311ae 0x1b342e8849b0d82 0x33420c47338d52) (w 0x1cce39986ce8fbb 0xb3247cc3eb135d 0x13144f3497d83d2 0x1b342d689ea934b)) (q (w 0x10040cb84be935f 0x10642aa49e18922 0x263c4c8858f0022 0x160c35b892b098a) (w 0xcf411883230b9a 0x16b436486bf0682 0x235c337839b0966 0x1b044d786cd0d9e)))))) (q (q (q (q (q (w 0x260c28583610936 0x278e2e887330d52 0x13144c7858f0aad 0x27ce35f829b1256) (w 0x1adc4f987af0d71 0x1aec0be89ef0b06 0x116c32680eb13c6 0x126c360839b135e)) (q (w 0x1b344c186cf0ba2 0x207a399c7330d52 0x260e0068011000e 0x16f24d7c40b0ab1) (w 0x10041fb86c10736 0x142c35486cd07ca 0x278e09289108b7b 0x1b524f7c17d1221))) (q (q (w 0x7ec01e47338e66 0x27d627582c693e7 0x16b446349f78b26 0x1b3c29480f0918f) (w 0x16b425f84910cde 0x1b3a4fcc6d50d9a 0x19ba463c483118e 0x16f44fc88c7108e)) (q (w 0x173c2da86d50d72 0x142c35486cd0e66 0x16f6079816c8a17 0x2492354c5a10b99) (w 0x7e416347338606 0x262c28586c2908f 0x231e0ba89368a17 0x1b324c5c5a9123d)))) (q (q (q (w 0x150423748899112 0x10f24fcc5c312da 0xcf24fdc44d01d6 0x8bc29849fd863a) (w 0x8c0d949ff8a4a 0x21ee2b8887a9403 0x2442501c5a70b99 0x120c44b4a0582f6)) (q (w 0xcf4118827c912f 0x15ec2e64a078682 0x5b2505c5a91413 0x282c3614a0d81d6) (w 0x142c508c6d1141f 0x285608e858c9427 0x27e250bc55f0b29 0x5a24fcc483024e))) (q (q (w 0x120c2374a1981ce 0x30c0714a1b824a 0x260a50ec16102ba 0x184428e49838d92) (w 0x287e34884cb0816 0xbf2510c1df0599 0x132c4a84a238562 0x132c28e4a258b66)) (q (w 0x260e13c8982944f 0x14c2514c59d0ba1 0x26c1178a2b86b6 0x28b62658a270a4a) (w 0x28be27b838709e5 0x15ba518c1c303d5 0xecc4df4a33856a 0xbfa51ac4cb144e))))) (q (q (q (q (w 0x28e610e8a378266 0x1b2a51dc5b70ba1 0x84c2984a3d8f66 0xdb451e86cc947f) (w 0x1dc1e483cb0736 0x100c1c683830c4e 0x251c4f54a3d87ca 0x28fc3ff49eb8daa)) (q (w 0x54c08d4a3f8a4a 0xbfa0a9c33d0232 0x5b2520c31b0426 0xa6c1634a4381ce) (w 0x28f651e850a948b 0x46408d80c101c9 0x291e24684a681cb 0x7aa524c3e7094d))) (q (q (w 0x292e27984f10056 0x263a526c4ff09e1 0xd9a527c4f1070a 0x15b2528c45d08aa) (w 0xc8c4c14a538562 0x260e4978341064a 0x1ea621483b90f51 0xa8a52ac56d0b29)) (q (w 0x295e17d82ff019e 0xbf252cc56b0b29 0x15b252dc31f051a 0xdc08c4a5d856a) (w 0x29861ae8a1294bf 0x298e28281c50ad9 0x23f2532c4431391 0x16cc50f4a678052)))) (q (q (q (w 0x172c23d861b0136 0x293a534c6c30722 0x29a430d86bf0996 0x287a534c3c71422) (w 0x16cc2e584ff0136 0x165204dc6d508f6 0x26c30d4a1f8ace 0x27ac2cc8a1113d6)) (q (w 0x149204dc6d514d2 0x26c361461b842a 0x14a44e5409b8d8a 0x1b3427c86cf07ce) (w 0x28442a385929397 0x12742e84a6993d6 0x1b2c4e58a4f14d2 0x1b1404d86d50afe))) (q (q (w 0x238a4e5c6bf078e 0x29a627c86cf07ce 0x1b54534859913d5 0x26c36289cb0d9a) (w 0x25f607b897c8137 0x1f2a4e5c29b05f9 0x156204dc6c30136 0x1b52534c567052a)) (q (w 0x18040d8409b8136 0x29ae03280ac8c03 0x155a536c23105f5 0x267a353c5550d4e) (w 0x284404d850b09fe 0xc6c19d4a6f93d6 0x29ce14d897e94e3 0x29be36a894714dd))))))) (q (q (q (q (q (q (w 0x157c36a85b31111 0x142c22b8a6f0b22 0x29d64f5809b1422 0x26fc1d485170745) (w 0x1ecc2658a2d06ea 0xf1c35f857f0d96 0x284404d850b06b6 0x157c36a8a751112)) (q (w 0x142c22b8a6f0b22 0x17344f5809b1422 0xdd636786d5128e 0x19341d1c0771419) (w 0x5c40cb81930c4e 0x1b2c51e84c28d97 0x19bc23a89eb08ae 0x284404d850b0906))) (q (q (w 0x26e1ba86d50d86 0xd9a1bac30d13f1 0x8bc10f46cb873e 0x251e04183e29113) (w 0x182640c86090739 0xbf24dfca170b7d 0x48407749f98196 0xad417e40ef82d6)) (q (w 0xf7a537c2b1147b 0x158440b4a7580a6 0x29de1f78a10902f 0xcf253cc25d0a6d) (w 0xc3435d866f032a 0xc0c2da86b90616 0x18542b14a7b8b8a 0x168453d461586a6)))) (q (q (q (w 0x174436786cd0a52 0x29dc25183f50c4e 0x1b3c50886c50daa 0x23461d988d08947) (w 0x14d41fa8a7b0c4d 0x14a42ce859909f2 0x110c36785b30d9a 0x1b4e36986d50ba2)) (q (w 0xaae155841f0c29 0x155220fc3a507bd 0xaac2df4a778aca 0x1b4c25142ab8b8a) (w 0x21c2369c6c51422 0x1b1425186d30b0a 0x1b4e1cf83da8947 0x266a438c58f0d4d))) (q (q (w 0xd8422f499b86b6 0xab41504a7b86b6 0x29fe15a833c94fb 0x236a540c29f0601) (w 0x260c33748db8766 0x5e432686270d76 0x5c40bf8183030a 0x271c20586908cdf)) (q (w 0x28b42cc839909fe 0x1294221899f0daa 0x1b0c36a85a30b9e 0x14a42d189be8d23) (w 0x129422186d50d9e 0x261c36186910d9a 0x128e36284a31422 0x128a348c1710679))))) (q (q (q (q (w 0x2652251c6c50cde 0xddc27a466f83d2 0x181436a46cd83d2 0x13d2251c4a30d8a) (w 0x157c2a2460583f2 0x261e1b88a4c9307 0x10f24cfc5010b25 0x22444f549bf881e)) (q (w 0x4e424d84c113c2 0x1b2404d86c114c2 0x271e25181970d7e 0xbf24f5c7d90b99) (w 0xe142314a118fce 0x298409c849b07c2 0x1b0435f86c90946 0x15ec4c044638136))) (q (q (w 0xe1428586d108c6 0x4e424d83e106d2 0x26c36084a314c2 0x26fa231c6bf0d92) (w 0x28324c0c57b01d6 0x19342318a2d80e2 0x12ec25f81710326 0x128c53081390936)) (q (w 0x1afc364809b0d82 0x2936191815688c7 0x1c42088a0d0c99 0x284c260838507c2) (w 0x4e424d84630922 0x26c36084a314c2 0x19340bd86bf0d92 0x4e424d84c10822)))) (q (q (q (w 0x1b2404d86c114c2 0x12444e386270d7e 0x1b42313c4a308c6 0x1ae4236840f1276) (w 0x126c1ef83991262 0x26c3608a610272 0x168c25186bf0d92 0x64c3268a2d0daa)) (q (w 0x11d4361862702e2 0x2822231c4a308c6 0x28b41f046278b3e 0x11641c281710c9a) (w 0x126c24c84bb097e 0x26c3608a610272 0xd6c23186bf0d92 0x128c50786d10a16))) (q (q (w 0x118e09289368137 0x2242251c42f0b29 0x261404d450b87ee 0xcf42178a5c8137) (w 0x26c367464d8b2a 0x1ae6215856c8137 0xad42c946bf8b26 0x1b0e1db806c8d83)) (q (w 0x1efa4c2ca170b85 0x3340d949c78996 0x168c3704a0f804e 0x28b623d86f29427) (w 0xbfa530c47b1391 0x81c1224a83842e 0x2a1e24689c8950b 0x1492544c2190601)))))) (q (q (q (q (q (w 0x9ac1994a8b8996 0x226e2d0889a951b 0xcca452c8a504ad 0x4ac2f64a8f84ca) (w 0x123c1b3412b8252 0x2a4e25d8a918922 0x97e12f82610375 0xc02130c1770665)) (q (w 0x1a5254ac2ff055a 0x2a5e3738011001a 0x2a5a54cc47d08dd 0x10842aa4a97800e) (w 0xfd44b24a9b8856 0x2a7613a834092cb 0x96254fc07102d5 0x86417f4aa1810a))) (q (q (w 0x2a962658a9a9547 0xf8a553c7af0dad 0x108420c4aa98116 0x22fc0f8825a9557) (w 0x964451825a955b 0x2ac61118254955f 0x1f72559c1db09e5 0xec41d547dd8842)) (q (w 0x10362068670956b 0x149428f83b50751 0x2a5e3738a96956f 0xcf255cc3ff097d) (w 0x9dc4f84abb8646 0x2af614f82fc93e3 0x56a55fc9e10821 0x17942e64ac18262)))) (q (q (q (w 0xc941918a969587 0x36e06d8ac0958b 0x2b060ae80c302c1 0x2dc1018395127d) (w 0x2b260fe81f0958f 0x27fe51384cb13fd 0x2b2e14a85670aad 0xbea566c1db04a9)) (q (w 0x26fa567c2ff019e 0xfbc37749bf8af6 0x49c2894ad18dd6 0x11c61cd847095a7) (w 0x1dc256ac12502d5 0x16942cf86ff0536 0x2b660e8824695af 0x298e2cc8a630b29))) (q (q (w 0xcaa455c8ab09ed 0x32c0db4adb855a 0x155415882a095bb 0x2ad41f04adf8aba) (w 0x2b8613589d6956b 0xb0a571c1e50599 0x6cc12d4ae583a2 0x7f40f54ae7836a)) (q (w 0x1d92574c4f109ee 0x8243b64aeb89f6 0x2bbe06c811495db 0x1442578c2650edd) (w 0x222428e45118732 0xe4427a48898a4a 0x71415282c895e7 0x164a57ac2cd03de))))) (q (q (q (q (w 0x99c3154af78562 0x2bee27c853695f3 0x270a57ec86b0f01 0xee42044aff84ca) (w 0x2c0e0ea84e49603 0x14c2582c079048d 0x9427b4b078472 0xc5c4924b098046)) (q (w 0x2c3624781389617 0x3b44504b0f8982 0x2bce1b88af29143 0x20fa588c3b30755) (w 0xe1441f4b13870e 0x2c5e2638542962b 0xed628f83b50a49 0x1ede2f183eb0f6d))) (q (q (w 0x1a9a58cc5d50d8d 0x1d43194b1b9536 0xfac29d4b1d80fe 0x2c8603f816c963f) (w 0x10f2591c69b0e25 0x18b2592c0f30b06 0x1a1a593c7150306 0x1b82594c7070246)) (q (w 0x160c3e54b2b8b06 0x2c6e58d8594965b 0x14d2597c5e30f39 0x2c1c17f45358baa) (w 0x1c42583c3b50a3e 0x9d438f4b3180fe 0x1c2ff4b338c86 0x1a59ac77f001a)))) (q (q (q (w 0x1ac259bc27104da 0x88a59cc27104da 0x2cf612a8b3b8456 0x1c0400680070d2d) (w 0x3400386a0967f 0x6d40d982549683 0x2d0e0e7800d000e 0x95c12a80511401)) (q (w 0x2cfe0088b3e968b 0xbfc17c85b50545 0x2d260e781b4968f 0x2d0a5a5cacf1689) (w 0x2d2c17f4b438022 0x2d3620785449697 0x1c00680110d31 0x8ac17e4b4f8e2e))) (q (q (w 0xddc0164b518602 0x2d56517837896a7 0x1c625abc4cb09ed 0x132c2794b5986da) (w 0x2d76211841896b7 0x2d7e12d820f155d 0x2d8610588bd05fd 0xfa61f483f50e9d)) (q (w 0x2d8e23d847d0d19 0x2d9637f847d0ce5 0x113a5b3c5b7156d 0x16d455e444f891a) (w 0x19f42468766957b 0x2dae2528b6996c6 0x2db625e88e90931 0x164a5b7c5b70441))))))))) (q (q (q (q (q (q (q (q (w 0x224c0884b7194ba 0xc6419e48938232 0x2dd613881ce96e7 0x2d9a5bbc3f51361) (w 0x8642924b678432 0x26be2af89ae96f3 0x12661ad835d0931 0x1432439cb6910e5)) (q (w 0x3442ac4b7b898a 0x96255ecabd0b6a 0x2dfe5848b7d83ce 0x13ca5c0c1d91541) (w 0x2e0e2db85b509a2 0x2e16200840306cd 0x10161dd838d0809 0x2e1e010802704b1))) (q (q (w 0xb341638b8995ba 0x16541c889a09717 0xd744d14b8d8b26 0x268e5c6856d0856) (w 0xad449a805705f9 0x88a5c7c5cf0562 0x133a5c8c25900a6 0x8242884b938a9a)) (q (w 0x12f42178b6c972b 0x17544714b978b9e 0xe441c287b291c7 0x2e6e28084f29733) (w 0x57a4ffc5b313fd 0x14245254b9d8606 0xde40028418973f 0xa416682a09743)))) (q (q (q (w 0x2e962d289ce9747 0x4ea5d3c4ff0b31 0x2241ef4ba980b2 0x27a25d5c49b07fe) (w 0x173c4ba883f0766 0x23ec3fb8714975b 0x1c2c22686508fef 0x2ebe1c6850891f7)) (q (w 0x2ec63b4844915f9 0x2ece224844d0cb5 0x2ecc333844b0ee5 0x2ede1388340976b) (w 0x101a5dcc38d0a09 0xb1a5ddc35d06c2 0x112c3304bbd8562 0x112c3b84bbf8eda))) (q (q (w 0x14c12a4bc18cca 0xb1c06582a49787 0x2f0c12c4bc5859a 0x2f1e2d98b1a9787) (w 0x2f2610081fd04b1 0x2c4e5898bb907c1 0x2f2e1ad83ab0f55 0x2ed25e6c36d087d)) (q (w 0x2d0a5e7c4430b32 0x2f4626b84cd03b6 0x2f4e37683e70dbd 0xd9a5eac5e10a75) (w 0x9e454b4bd78ad6 0x48c2894bd984ee 0x2f763ef85cc97b7 0xb9200ec01d0079))))) (q (q (q (q (w 0x46a5efc30d0246 0x1fc36f4be181ba 0xa142af82b897c7 0x4fc17285c301ae) (w 0x5ba06bc5a5061a 0x123406b413f81ce 0x29445f040d78246 0xd6c1b0846097cb)) (q (w 0x13461a884d097cf 0x1b0a507c34f141d 0x13644d046c3809e 0x289e2d98a269343) (w 0x2a92520c5b71481 0x1f945934aa58b66 0x2fa60c88aba964f 0x23425f5c19b12b9))) (q (q (w 0xd3c46d48d1869a 0x28e62db8a3891b7 0x23324ebc5d913ad 0x16d45404bed8baa) (w 0x36e18f80da9503 0x2b2a358c0110d61 0x174c40b4acb8b6a 0x226e2ea889a902f)) (q (w 0x278a4b6c5a312d9 0x178452449e382e6 0x1a961b086a49493 0x21ea42cc85912a1) (w 0x1694078487b8ba6 0x185626a861481e3 0x2b82304c3450c11 0x16dc51f49518bc6)))) (q (q (q (w 0x2b864358b8c947f 0x2f920c4c189150d 0x126c4ce4a87839a 0x2e362f085cc933b) (w 0x14ea51ac5b31469 0x17742544be58baa 0xdd62d4837497df 0x3f2455c5771155)) (q (w 0xea207dc0fb000a 0x3f628e851f00b6 0x286a358c1cf0d61 0xa7c55e4a1b8b46) (w 0x1a9624d86a4957b 0x27ea57fc5e315fd 0x175c52349fb8aea 0x2fc62bc8a02948f))) (q (q (w 0x2c4a5f9c5e30f99 0x15ec5014b13917e 0x2fde0cd80fa97eb 0x2fe63ba81790d19) (w 0x155a59fc701167d 0x94a5fdc9df0ade 0x1af41bc4b3b9676 0x2b2235ec7b30996)) (q (w 0xb22564c02b09da 0x136c07e4bfd855a 0x2ffe26b836386c6 0x7ba600c8bd0675) (w 0x1e3a601c2a5000a 0xb32602c75506da 0x7945704c078042 0x302e068855c9813)))))) (q (q (q (q (q (w 0x303600681cf0365 0x2d12607cc090599 0x14642684c1180ae 0x13cc51785089827) (w 0x8456e82c6982b 0x306648186a6982f 0x147c28e805b043d 0x307621980e29837)) (q (w 0x307e31b83eb0e8d 0xb1a610c08d1139 0xac41644c23851e 0xa442684c258b26) (w 0x30a614882c6984f 0x30ae28f83b50a61 0x34573c01115cd 0x9b413881cf166e))) (q (q (w 0x340088618985b 0x13da617c781000e 0xe942f44b5596aa 0x26441414c318006) (w 0x1dc44df87569867 0x30de0648134986b 0xbf21cac395007d 0x2c06482f916de)) (q (w 0x21a44e982fc96df 0x4d261cc3190392 0x16d417d4c3b9292 0x2fec0ef84cc987b) (w 0x262a61fc29b148a 0x2fb24c5c1250906 0x7e45224c4187d6 0x1409a4c4394e6)))) (q (q (q (w 0x3400881b8988b 0x3052623c4d7000e 0xa343584c4983ca 0x313600881b29897) (w 0x29c2627c1cf001a 0x15843cc4c5184da 0x235c3c84c538f3a 0x1d843a7868718ab)) (q (w 0x92c19d4c578f3a 0x316e18c886918b3 0x317621384250571 0x4d262fc2710675) (w 0x318656782ff00b2 0xd441a68357147d 0x3196241889a98c7 0x312a633c47b1135))) (q (q (w 0x31a618082ff0642 0x31ae18f828d05f1 0x31b613b82791895 0xb2261ec29b1879) (w 0x31be14d8a45004e 0x774638cc4b0591 0x2ed42524c73804e 0x20ae41584d098eb)) (q (w 0xbea63bc5b70a3d 0x11344df4c798606 0x301e0118c0698f7 0x31f61c6838b0b31) (w 0x3e263fc37307b9 0xa342b64c8188b6 0x14445e4c838536 0x78c12d4c858602))))) (q (q (q (q (w 0x31ae0998c6a990f 0x2f0a642cc8505f5 0x252417c4c898462 0x22dc3e24c8b8532) (w 0x323e1338b1e991b 0x324661582350a3d 0xb1a43dc44d10f5 0x77c6254c9383ca)) (q (w 0x3e264ac2c9059a 0xbac19d4c978336 0x326e08480f89933 0x26be23789af0b85) (w 0x263264ec6bf0b31 0x2b3235fc5010d7e 0x11242524c9f84e2 0x327e10c8c9e9943))) (q (q (w 0x150a651c19f0681 0x28f44a24ca58b3e 0x443254ca78b6a 0x1974003865d001a) (w 0x32ae21d816c9953 0x4400680070c49 0x75c16647798ef2 0x32be03b87da995b)) (q (w 0x6d2658c20b159d 0x2fea659c011000e 0x1c34e4cb5988e 0x1a763a48011001a) (w 0x1f6c3a4c1230cf9 0x1d41234cb782d6 0x16bc104850e9973 0x32f6488865e9977)))) (q (q (q (w 0x24c23a4c12d0e91 0x160427249318736 0x17742e64cbf83aa 0x4400386a29983) (w 0x4943394cc3801a 0x331e0758650998b 0x332607980eb0c9d 0x332e0bd817f0c6d)) (q (w 0x330a666c00d0029 0x1c2fd4cc38ed2 0x333e3bb800d0022 0x22ea668c0111669) (w 0x18ac3818cd380ea 0x82403a863e99ab 0x336603a87e299af 0x336e00780130275))) (q (q (w 0x226a160c0f30581 0x84c61e4cdd8616 0x22860ea88a099bf 0xb320d8c1b109c5) (w 0xf0c2984ce198e6 0x33962d2877499c7 0x7245c78b6f0365 0xb1c1648027056a)) (q (w 0x1fc1234ce78562 0x1dbc2ea877499d3 0x33b63d7875699d7 0x124a677c5a30ee9) (w 0x33c60ad815700ce 0x1d5a677ccef0ead 0x21443b84cf395aa 0x1d40b648518eea))))))) (q (q (q (q (q (q (w 0xa06207828099eb 0xa242b185f70c2d 0x157c4d44289854e 0x137426c8590854f) (w 0xdb41cd87868ac7 0x1c722fbc3cb0792 0xa8230bc8c50f4e 0x7fc13d47a78016)) (q (w 0x197a4d4c0b3015e 0x9d419f4cf782fa 0xd3c1ac885899f3 0xa6c2ac4cfb86a2) (w 0x33fe13b833e99fb 0x2ca680c36d0795 0x962681c23b046a 0x1d40b541d983b2))) (q (q (w 0x1f6a683c12d1a0b 0x12141a94d0980e2 0x18061f686009a17 0x226a4ddc3ed1375) (w 0x122468544a18942 0x342e07b82cc8913 0x2652686c53d1789 0xa4c17e499583ce)) (q (w 0x13cc5e48c148527 0x321610b8c849a1f 0x95a688c08710f9 0x22c12b4d138436) (w 0x345e5848b549a2b 0x2aba68cc1f91495 0x16241984d1b811a 0x16242e585c28b13)))) (q (q (q (w 0x347612e89d68b13 0x2e6a68fc45b0b29 0x34862658b9b83b6 0x348e18585d90661) (w 0x349624d83ff0981 0x2e1255fc49b157e 0x349e26084bd091e 0x2542694c9e10822)) (q (w 0x16945614d2b8302 0x15744ef84189a5b 0x34c616b8d229a5f 0xca2566cb911599) (w 0x66419e4b91856a 0x2dde2ea8b769a67 0x1302632c30d18c9 0xfdc2084d35970a))) (q (q (w 0x2f7e2d28bde9a6f 0x34e612c83d909ed 0xcca69dc23302ad 0x2e142614d3d8bca) (w 0x12fc2298b849a7f 0x2c041ef4d41897a 0x9944eb4b018f56 0x32ee1cd8cba9a87)) (q (w 0x16cc5454d458a52 0x34944f088909517 0x35260d083409a8f 0x124409c88910981) (w 0x12444484d4b891e 0x17b26a6c4bf0982 0xa826a7c07d00f6 0x68455c4d5181a6))))) (q (q (q (q (w 0x79468e82589573 0x132c5aa4d1d9a12 0x35562c485cc9aa7 0x355e11482350a45) (w 0x35662f2830b151d 0x2b8c1638bc31711 0xac44d14b8983ca 0x2f0c5c54d5b95c2)) (q (w 0x2ac26aec1d71717 0x2bcc2304ab19786 0x357e4d9859895e7 0x358627f845d0b31) (w 0x2f126b1c07f0fb5 0x224425e4d6583ae 0x35060ce8d409acf 0x5826b4c0a917c1))) (q (q (w 0x26a40578231021a 0x35b60a8811a9ad7 0xcc26b7c5a10ebd 0x35c639186f305ae) (w 0x35ce2d085a30ebd 0x1d8a591cb230e45 0x15ec3cf4d758b3e 0x17e41454d778aea)) (q (w 0x1e8c23d87648517 0x22a62e788a88bf3 0x2a5a6bcc01f022d 0x6ea6bdc31f0642) (w 0xccc16882d304d2 0x1d42de42698662 0x35fe23d87609afb 0x1c4a6c0c4a5092e)))) (q (q (q (w 0x78c5c54d8392b6 0x125c3ce4d858012 0x36063fb8d811b0f 0x173c51bc217146d) (w 0x1d945bb879a9b13 0x11243d18d8b8892 0x12926c6c1711b02 0x1ccc17e4d8f90e6)) (q (w 0x163415f811d050a 0x5c431482d701e6 0x1cce2ba862d0b9e 0x5c46c8c69b0c69) (w 0x191c32284491b27 0x1ccc3224d8d9b1a 0x31a4116815e8e67 0x36426cac3210b9e))) (q (q (w 0x364632386450892 0xb5c6cbc1890ce1 0x2c2c3384d998892 0x1f1435486849617) (w 0xb0403881d10312 0x36642248b0b0b7a 0xcaa585c7df0fee 0x366617e83010456)) (q (w 0xc0c6b84d9b8b9e 0xa140b4811d05fa 0x1bcc16b80f3057e 0x1f7c3fb85cf1616) (w 0x1bc44ee87649617 0x63c5858d718d16 0x258a585c1711b1a 0x1c8c39086750892)))))) (q (q (q (q (q (w 0x365e2248d969b3b 0x600085f1025d 0x74c03d80bb0d36 0x5b40b486770cd6) (w 0x3cc4b182c1057e 0x74e2248d9705ae 0x3cc0b481250ecd 0x19ae379868d0be3)) (q (w 0x26c6b882df03a6 0x5c43ef8d9d1616 0x74e6c6818f0fee 0x363a33bca430591) (w 0xbfa585c4490fee 0x12726b8c239045e 0xbfc1958875074a 0x1e526cbc5cf043a))) (q (q (w 0x6cc0518d9f8d52 0x1e8c39f8a4518de 0x36844e6879e9b43 0x2c2c3d1886d0fee) (w 0x1e6a4e6c171031e 0x8742628795110a 0xc040d98ca7040e 0xa6c5228c6f1b36)) (q (w 0x173c4e685cb1aee 0x2c2c3d1873f10da 0x26ba4e6c171031e 0x28641644ca78b46) (w 0x4746d0c29b1433 0x1e7c4c587649b47 0x1a2c4e68da31b4b 0x63c0b88b0b0f46)))) (q (q (q (w 0x1fdc0b881d31b3a 0x22a20e9cd8d031e 0x229e2fe80f3114e 0x229a454c08d04b1) (w 0x1fdc3718813142a 0x98c65c48a78e2a 0x21b4163882703a2 0xc7c1908cc30992)) (q (w 0x209e2e7830105fa 0x27362a2840f0ead 0x158456b82850bfa 0x18dc413829b0ee2) (w 0x2d5250ac7730e2a 0x15845a64d8d83ca 0xb2463782850ee2 0x1a8c3ab85a301ee))) (q (q (w 0x229c50a81330262 0x1dd43b985fd02e2 0x204c43f48a783a6 0x229e45381a89027) (w 0x1dd438a88130cfd 0x874354876c9027 0xc0416480f70382 0x1cb43fb85cf1b36)) (q (w 0x273250ac86d0eea 0xa6c56b87710ac2 0x1dd450a89cd850a 0x26be4d78770942b) (w 0x1dd44e6811d1431 0x229c0c78813142a 0x5c40e985fd0ee6 0x23d4532859483a7))))) (q (q (q (q (w 0x4bc2f9860c9027 0x1bb205ec0bd0826 0x1102097c62904d6 0x21a1c343068e) (w 0x4bc19940018176 0x104e12c809a825f 0x97403881d10482 0x6bc05d828a8483)) (q (w 0x6be5e487788177 0x2ec16182410665 0x6402282df05a2 0xafc0d680008177) (w 0x110400c80bb0582 0x11405e80f30686 0x4bc2de858d05be 0x167c2d184a5088a))) (q (q (w 0x6613182448003 0x1bac10c809b1216 0x18d205dc2070c52 0x8640d7412f80ea) (w 0x110c2cc812f0136 0x1c402280bd164a 0x424285bd0b1a 0x2ec2cf85a305be)) (q (w 0xc842e680018b42 0xc0417e8303063e 0x26a022c13d0b9e 0x16f4038812f117e) (w 0x168c43586b10002 0x2ee13183328003 0x82c109809b0c7e 0x173c000832105fe)))) (q (q (q (w 0x11437085a1027a 0xa543b140018b46 0x26c10c875e817b 0x16f437041ad825e) (w 0xbfc120c1ad035f 0x167c05e80010606 0x1142e785a10b46 0x60b8818f0b9a)) (q (w 0x74a022c08d16f9 0x1732000c7f70002 0x5c42c640bd8fee 0x1f2c370428b823a) (w 0x63fb80010516 0xafe2d1858d0dc1 0xb06252843702d1 0xc8454b8a651319))) (q (q (w 0x5c45bb86ec890b 0x160c595818f0c52 0xa2c37940018002 0x1d445f86d48517) (w 0xc8435885bd00e2 0x17ce3c285cf05fe 0x864306cd7d0135 0x273c2d687970be6)) (q (w 0x17ce0c7864702e2 0x165420784431649 0x17cc14a82b10f42 0x1cc09582688be7) (w 0xbf418185bd0b1a 0x173c0b887670be6 0x191c35987830e82 0x414586f3031e)))))))) (q (q (q (q (q (q (q (w 0x356a000c7f703a6 0x39c04d82cd15c6 0x21ac0b5816900ea 0x17fa039c29b023a) (w 0x15fc2bd878b12fa 0x110c6bc82cc84d3 0x1cc00a8d9301ee 0x50450c886d02e2)) (q (w 0x63c0b8811d0266 0xa2e04588be8283 0xb340fe8d951895 0x16542c981090216) (w 0x365400345f390d6 0x1340af48a78992 0x28562e782ff139b 0x299623d85a30b85))) (q (q (w 0x80412a88c30665 0xc841758c4b03fa 0x6dc592ca150606 0xd6406f8599114e) (w 0xa342f98c830d72 0x21ac0c781710536 0x345a44b7d90da 0x42407b859903fa)) (q (w 0xb24163831f0642 0x5045be830105fa 0x21b443587f70b9e 0x16620a0c00103a6) (w 0x1cc1644b4983fa 0x21b409987fb01ee 0x229c59287fa96fb 0x320c35c80df0b32)))) (q (q (q (w 0x5c414d828d0be6 0x229e0c7886d10d6 0xc840848b490d69 0xbf416482c7063e) (w 0x5043238b7d114e 0x173c0b8818f0002 0x2152000c1d30fee 0x5062ca81170aca)) (q (w 0x1bba453c52d0a45 0x4d2592c5830af6 0x23641e24b49819e 0x159401c80a706ce) (w 0x21ac2ca81410abe 0xafc0b889b3001e 0x14ba053c2a302e2 0xf1405884e91922))) (q (q (w 0x29441fc837b07ba 0x16542c9845d021e 0x127405381c90562 0x16402580ff10e6) (w 0x2d24001800f00a2 0x1fdc2e782f3019e 0x21ac00081a9023a 0xe405840a783a6)) (q (w 0xe7c1e883d706ce 0x16842d1875f0a46 0x15642af85650b86 0x1b82087c86b0b9e) (w 0x163433886ef1316 0xa8e2d18d748283 0x43c555854b0b29 0x173c09a8d2f001e))))) (q (q (q (q (w 0x43a15fc11d0282 0x50415f801301a2 0x8c408e8873093a 0xc0c19582370472) (w 0x43e3fb85cf05f6 0x62401b8443022d 0x19f43af82130022 0x30c2e685a10b46)) (q (w 0x21cc09a82c10192 0xafe02b886b023a 0x139a1bdc3171025 0xafc08744e786da) (w 0x344555410f8fee 0x24d42ca814114d2 0x50215fc11d0b9e 0x15c09a80d114d2))) (q (q (w 0x43c08e85cf057e 0x6a40e98171014e 0x163437940a78002 0x4740b880a7021f) (w 0x148c11c832a814f 0xd9a0a0c5cf05f6 0x20642b28503075e 0x111c22285950b32)) (q (w 0x89c35881890886 0xb442f385ed0376 0x241c004801705a6 0xc5c090811f0d42) (w 0x1d6434f87271b2e 0x16842d1875f0cfa 0x26b46cd829f139e 0x1634439886b0fee)))) (q (q (q (w 0x4862c18544802f 0x4841428a3d1b35 0x26fc22185950abe 0x173c344867d081e) (w 0x5c15180f306f6 0x29c0b887f710e6 0x173200bc1d30002 0x89e09280a78582)) (q (w 0xafe338848d0dc2 0xdee2a78553178d 0x5c3fb8a13057d 0x279200bc00102e2) (w 0x160c05e42bf8b06 0x15165288594875f 0x152e34681710be1 0x16f22f6c9dd0d19))) (q (q (w 0x9cc5c045f180fe 0x5c2a586f291b3 0x21cc05340178002 0x152e3fb8171023a) (w 0x366c1648109143d 0x282434449e58536 0x28f608485949427 0x366c17e82c9056a)) (q (w 0x4941604b498b9e 0x17342bd876316fb 0x5c44398b819426 0x152e2a589e50fee) (w 0x16414d89ad0281 0x4d43af876300ae 0x21b40b887f710e6 0x152c2cf85a30b42)))))) (q (q (q (q (q (w 0x5044f287628283 0x5062a585a30b3e 0x1e8408e891f0ecd 0x28624d6c8730536) (w 0x1d9a6bac11d02e2 0x365e3d08d798b52 0x5046ba829b135a 0x35d6092891e935b)) (q (w 0x368e3468d9d8ece 0x74c000854b002d 0x369e10988a68a97 0x27943d08d790a95) (w 0x400b8141135a 0x33d404d400183a6 0x50640285cc802f 0x168c389454b8fee))) (q (q (w 0x152e391854b135b 0x279604d8b3102d9 0x17ca6bcc0010a95 0x20bc20780731306) (w 0x5c4142829b0e3e 0x2e3c6ca8b4e80e7 0x165434c81fd0266 0x42408180f70b32)) (q (w 0x21b438b82c9058e 0x167c38980730207 0x6a4081829b0e3e 0x18b46bc872303a6) (w 0x35d438940738002 0x19d4246829b0e3e 0x243a081c723031e 0x17ce1648b4901ce)))) (q (q (q (w 0x26b40c781710206 0x43918d7900e6 0x23412d400183a6 0x40e6be86c480e7) (w 0x41d7c3af0dc5 0x260e2d187568d8b 0x1b1600087750d8a 0x2d2633f89dd0ead)) (q (w 0xa6c504ca090ee1 0x4cc07b86a29af3 0x35e443688270592 0x1b1400087150fee) (w 0x260c00086370352 0x17ca413c0010eea 0x63c3fb81711af2 0x43ba88271306))) (q (q (w 0x9f2000c6c503a6 0xcec0e9c1c50392 0x19c44858ad48be7 0x1b162e685831656) (w 0x22fa413c07502cd 0x217417586a1011a 0xa7c358827118be 0xcdc12b4983852a)) (q (w 0x26326bec5cf05fe 0xa5435884a50886 0x160c2bf8b250dd2 0x314443588730b9a) (w 0x5c40c8819b0d8a 0x1b142eb866a8d8b 0x16f2362c19102e2 0x1d43104d95825e))))) (q (q (q (q (w 0x12926d4c9dd0b7a 0x32843b24dab901e 0x1a2a6d7c1711b5b 0x36bc0b889dd1942) (w 0x64443988671b5f 0x6440b888731b56 0x2332362c6c510ce 0x159c54b48cd87ea)) (q (w 0x12942218595131a 0x160c2bf8b250dd2 0x173c41088730b9a 0x1b160b881910d8a) (w 0x36c62eb85e10f39 0x36bc6d546c58d8a 0x1b14439886702e2 0x31444c146c58322))) (q (q (w 0x1b8431a87630c1a 0x161457e85a30b3e 0x1902306c49d0cd6 0xfa61f4863307ce) (w 0xc024c1cd950135 0x3cc4c18219121e 0x16842d1875f0dc2 0x19ac2e7819b02e2)) (q (w 0x6440cd86c50c1a 0x6b44cc460d82e2 0x6b62e785bd0b1a 0x9546be885d1401) (w 0xa7c10c890f1672 0x3cc04d8cfb052a 0x1b843ad8d950ec6 0x16842d1859f0ebe)))) (q (q (q (w 0x1b8242ec5cf02e2 0x16842d1885d035a 0x18340b8849d0cd6 0x6b60cd81910d8a) (w 0x18d425383f50ec1 0x1a1c6ba87988c1b 0x18846ba86428d8b 0xa6c5bb86c490bb)) (q (w 0x29c411488f08d8b 0x1834362885c91e3 0x66c0c881710536 0x2e3c006460d8bae) (w 0xbf418c81ce8d8b 0x7f436281350366 0x42407b85990b2a 0x173c16482c71042))) (q (q (w 0x2176435886d0322 0xa6c3068da30f41 0x6b40c8887310ba 0x21762e788f08c1b) (w 0xa6c478c2a31b2d 0x260e000860d035a 0x1b143fd859f0bfd 0x16642ca881103fa)) (q (w 0xb1c410810901ee 0x21ac30689830592 0x40d6886d0b9e 0x11246d2868a8c1b) (w 0x30b45a14983894a 0x1d404d8c5110c6 0x21cc4c1499980e2 0x36724c1c29b10ce))))))) (q (q (q (q (q (q (w 0x1e84346887311e2 0x1d924c1c29b1306 0x2806224868b12a6 0x6cc0518c3f188d) (w 0xb1c2e78cfb1a5e 0x39c50084a4971f 0x260c43388730592 0x6b40c881710c1a)) (q (w 0x11243cd41ad8002 0x183625384a507ea 0x6b4500cb490dc5 0x2d260b880010322) (w 0xa343b4899919e5 0x20962e7882499e7 0xc643b489990ced 0xb2407b86a3104a))) (q (q (w 0x18dc5a48cf310da 0x6440cd81ad0cfe 0x62000c1710002 0x82c04d801980ea) (w 0x81c00c41ad840e 0x26665e48d5e8033 0x140427a4b4980e2 0x12740f383771aeb)) (q (w 0x160c2bf86950dd2 0x6404d82170b9a 0x21ac14a829f0d62 0x10bc52941ad835a) (w 0x6b44d98a538b2a 0x168c12041ad88ea 0x6b60d682418b42 0x1aa610986a90c7d)))) (q (q (q (w 0x26c097807d0255 0x6ec038858d1332 0x7d42de83150622 0x21ac14a86b11026) (w 0x1aa431c86230c5e 0x482095c6290b06 0x26fc2078443142e 0xa1409586430c6a)) (q (w 0x90423a862901e6 0x82c00b4121835a 0x16f45a4809a802f 0x21ac14a86b10032) (w 0x5e37980f3002e 0x1e844df844314a5 0x191c0798767002e 0x5c42a581210de6))) (q (q (w 0x50c17f87f708ea 0x173c00081a9029a 0x11d43fb860c802f 0x1ccc00b81710002) (w 0x63c24a4017802e 0xbf200bc001002e 0x12542e7814d0286 0x5e00080170033)) (q (w 0x26aa090c42f1905 0x4843fb847502e2 0x360200bc001002e 0x362c322412b8892) (w 0x36046c941ad8892 0x63c0d6818f02e2 0x4ac3d141ad82e2 0x5c40d681f58c8e))))) (q (q (q (q (w 0x424a8017031e 0x125200bc0010032 0x400b81ad8322 0x1db42d089ce802f) (w 0xbfc31b81030432 0x5c40a6818f0286 0x5c3fb87750b9e 0x125400041038002)) (q (w 0x2b5c6bc41038206 0x1fdc3ba81030dc6 0x5e0008019002e 0x18dc33f8cf31401) (w 0x40d680168033 0x5e24b87608003 0x40e2c1857f0dd1 0x10a40a1c39108c1))) (q (q (w 0x95a0a6c5950b26 0x90610581ad84de 0x962188c95b0ec5 0x32ca18ac27303ae) (w 0x1b822a5c1cf001a 0x3409a460d9b2a 0x16b43c946238022 0xd34365462f8b52)) (q (w 0x26442a546398ffe 0x28e417f84d10422 0x15ec134878b0266 0x21b443585cf0afe) (w 0x1032354c28d0536 0xe94291440d901e 0x3552365c5cf043a 0x1dfc6684733862e)))) (q (q (q (w 0x1ffe0d982c68f27 0x3382409c007001a 0x1e724ccc86b01ee 0x11ec31a49b39afe) (w 0x173c6b84a538c8e 0x2cc456a86749693 0x14409a4cb38e26 0x1a1c092876099a3)) (q (w 0x173c18f8a2299c3 0x1ac42a583009447 0x355616b887e99e7 0x173c2a586230601) (w 0x122c24386069ae3 0x122e56a8670890f 0x1ccc3b34d7d8dc2 0x16c405347338cfa))) (q (q (w 0x2cb43864d7f825a 0x18aa6c9c6d71b03 0x242c03a80f30f5e 0x1f6c2de86d69b2f) (w 0x365e04d860d1b2e 0x1d42c187b90c55 0x365a6cec09b1216 0x1bf26cbc00102e2)) (q (w 0x1d9a6c0c6d71b02 0x36046bf8b2b0d8e 0x28063fb88731402 0x28026d1c9cf0ce1) (w 0x40b88d97031e 0x2c0e1b68b029b2f 0x1c326d2c12302d5 0x33d26d5c6fd0f96)))))) (q (q (q (q (q (w 0x1c346d7c47b125a 0x18ac0b886fd1b56 0x29a6d5c0010136 0x19cc092870d0b46) (w 0x5c437e8b651b67 0xc4c0fb82dc96cb 0xccc19a8247061e 0x36ac0c78b6483ef)) (q (w 0x294c6bf42dd8002 0xcd603a812f061f 0x1d9a187c30f0c69 0x98c199830b0fb6) (w 0x2d9604d8335061e 0x24e26d5c2dd02e2 0x2f7c1428db58faa 0x36e633e87671b6f))) (q (q (w 0x63c6ddc8731afe 0xb746cb81711b56 0x365e2bd868885bb 0x36ae1858af10665) (w 0x1bfc04d81710eea 0x19fa16ec00105ba 0x11244ad4dbd9b4a 0x370634d870c9b7f)) (q (w 0x2f126e1c5a50ecd 0x21142e64dc583be 0xb763fb82dc9b8f 0x1c4c0b88d070c59) (w 0x19d423e8d7e9b93 0x5c43898dc9031e 0xb7437a87150136 0x1c4a16ec7f70002)))) (q (q (q (w 0x372637a8b310fb6 0x16f26e5c1850b19 0x20940dc4dcd830a 0x173c14d8c6f1a5e) (w 0x374607986e09b9f 0x17346e9c5a30de5 0x1794079857f1bab 0x6140b68dd11baf)) (q (w 0x2a1417f4dd980ea 0x5ac08e82630b9e 0x12126edc075030a 0x1ba46ed831f145a) (w 0x6140b68dd101e6 0x191a242cdd900ea 0x376e31a8dd98b46 0x121431485831585))) (q (q (w 0x26c2428ddb0136 0x17943e58646890b 0x23c42e64ddd8c6a 0x98c0c28d3c9bbf) (w 0x1aa441282689a7b 0x37862e686a990da 0x34f41818dcf11e2 0x37826f1c86d0bca)) (q (w 0x37864368dcf1bb6 0x346f2c1df1489 0x15ec00a863d0c86 0xc846ee89990afe) (w 0x21ac6f18de1063e 0x179404d848510da 0x37760c2860c890b 0x4ae0c2812b0ec9))))) (q (q (q (q (w 0x179423d8d8b0949 0x61409581f5030a 0x12140c28d91090a 0x7d603a8dcc8257) (w 0x1b9434981f70ce1 0x1d40fa81850bca 0x4ac04d810104c6 0x36a431441f58b0a)) (q (w 0x61404d81f50c6a 0x6146d441f58256 0x26c0fa8ddd081a 0x7d609581850bca) (w 0x1d6434f81f70cf9 0xaec0c285e50202 0x161404d807504c6 0x12162f28a0a881b))) (q (q (w 0x1ab4344877d03ed 0x34f41818dcf090a 0x98c15d8101081a 0x61404d85e500ea) (w 0x121a0fbc86d0b0a 0x11243da83f301de 0x1c9c33e87651b5a 0x6142f287590d3e)) (q (w 0x1a32077c09b00ea 0x6142f2868b1b7e 0x26c03a80ef15aa 0x29a077c1f7030a) (w 0x18d423e81251bb2 0x6142f280ef0c42 0x13c2077c12b03ea 0x6c2095c3510696)))) (q (q (q (w 0x26ec1a941b18c26 0x111422385e50362 0x6142f287cc8363 0x13e40d884a483eb) (w 0x2b0c2cf85a10b32 0x1d840ea81850bca 0x26a20d8c7270eb2 0x18e41fc80670a5a)) (q (w 0x2f1c4c3856506ce 0x35bc0fbcc630996 0x1d6c56182a38546 0x1c40d8875d0ece) (w 0x110c3b386e10136 0x2cac0c285e5094a 0x6c637081850b7a 0xccc12f82d1120d))) (q (q (w 0x1d9c2f285bb0912 0x1a7c3ac844704bf 0x97a1a9c6e10e4e 0x2b0c1a9843f06d6) (w 0x1c9c34f8759030a 0xa8c3b3425f8dc2 0x179403885cd0eb6 0x1b840c285bd0eba)) (q (w 0x37440d8809b04be 0x180427141b19656 0x7540c285e5094e 0x111c222859909f2) (w 0x1e0c3a084a50886 0x2b0c2d185ad0b52 0x17946ea81850bca 0xa8e232816884bf)))))))))) (q (q (q (q (q (w 0x375c12f81851586 0x2b0c2d1879c84bf 0x1a6c379425f84be 0x23c40fb879686a7) (w 0x12920fbc7850f1e 0x16b40fb42a38546 0x26c12f8ac30b46 0x5b20fbc1b100e2)) (q (w 0x7dc0b6425f830a 0x3cc6ea41f7830a 0x7de0d885e503ee 0x111440c83ed094d) (w 0x4a42f3895b088e 0x1a4c372847b014e 0x26c03d807d0db6 0x6c40c285e50de6))) (q (q (w 0x1bb40fb85830b96 0x97a094c1f70b06 0x160c5168129125a 0x4a60c281b103ee) (w 0x55c2ca83c114a1 0x37418f8a2302b6 0xfe403380ae8363 0x7de01b898d14a2)) (q (w 0x353c0dd83130665 0xb44169858d023e 0x9940c285e503ea 0x1c9c34f867d0eb2) (w 0x17b208fc7610136 0x47c0c28ac30b46 0x11f46e980a6823f 0x47c3708671024a)))) (q (q (q (w 0x2df208fc1850bca 0x160c5958671145a 0x7d408f85bc83eb 0xb7409485e5030a) (w 0x7d408f8d7d01de 0x3bc09481850bca 0x16ec492411f85ba 0xb5c25285cd0ece)) (q (w 0x6142f287650892 0x7d610080b48253 0x2b0c12fc5a30f45 0xa8c2e642d18892) (w 0x6142f2812905a2 0x614530412981e6 0x4a4370880f0de6 0x45208fc11f0fbe))) (q (q (w 0x47c24e412981be 0x31bc0dc8d2e823f 0xb4e2e7829b05a3 0x2b2189c47b014d) (w 0x17c1b5c03703f2 0xb4c18f8321188e 0xa6c5228dcf1a5e 0x2b0a1f9c86d0b9e)) (q (w 0x7dc59a440d91e2 0x1e2c007831f0642 0x15fc2bd82690d52 0x10340fbc86b10da) (w 0x2ba242c07107e6 0x4640328a5107f2 0x21ac01780f71332 0x19dc14d840c890f))))) (q (q (q (q (w 0x20c0fb440d830a 0xa6c436840d04d2 0x9a624281850cee 0x10360438009090d) (w 0x29a242c1851b41 0x4745b481850bca 0x121c24288f0890f 0x13ac2c94485823a)) (q (w 0x366c1a884cd19ce 0x291469782d30146 0x1a22243c5cf0536 0x2b0a113c763044e) (w 0x121c47882270af6 0x21b40c285e5090a 0x3bc08f826916d2 0x169c3b1426985ba))) (q (q (w 0xbfa243c62f0ebe 0x4c416944898422 0x21b45c745e78266 0x2d4a2f6cc470992) (w 0xbc07b808703d2 0x184e2e78a5a8c03 0x1794317cd770b99 0x1a7e2f3869391e2)) (q (w 0x2fec17e83210bd9 0x17b630985cf0536 0x1a4a354c4490d35 0x31122f6c69f0bda) (w 0xdc05646938006 0x179439987648d3f 0x23c405346ad96d2 0x1cce5b481850bca)))) (q (q (w 0x47c13485ed0909 0x2d24109851e890b 0x2c2c30c47598b9e 0x10b442a47b590da) (w 0x27143e6c1190222 0xf7240cc02f01ee 0x133402d84ef12ae 0x291469780a30602)) (w 0x2da42f285cf0536 0x20643da808310da 0x7b5830a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008928924628164761),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,436898647784030225),(12,554655475170535282684730277920),(14,900812294585450633),(29,7822338328240803946633),(34,1040445325188653191),(57,932341341542989959),(77,1425454),(81,8966176068551893532811),(83,4722915975356672639002),(93,4722659249833927507985),(94,123158188212342),(107,465520163387570031485566320669),(109,8117409665079062012051),(114,65289816489413132611166344),(119,4543811930510834662063014522134593),(120,4722929492202801815581),(125,12215058583),(126,9224435015574619799756),(129,15436529783),(135,100063879888922),(143,4543811930510834698103357017169985),(144,1103503417291497651),(148,7969952794534623781014),(149,15571148995),(151,79170877382671),(155,12483526811),(156,8412728724089973891266),(159,10133651470),(160,864791192604196928),(161,1049461873043996824),(164,121508115734677),(166,1121530462668038296),(169,8154433764212744593544),(196,563003285641371677),(214,788225053955334286),(215,100061598187534),(216,41376846310375036448416089915895529625),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(231,107214464712872),(233,99517682008208),(236,792729753027199111),(245,819750800968704134),(246,1035927981531660455),(247,1035923583082487942),(248,1035927981128999046),(249,1035927981531652230),(250,70427603599283120287891592),(251,2776772207604671353891204277180938793394487415),(271,837765199746654346),(272,1053937981860438154),(273,1053944578930204810),(274,1053944579064422538),(275,599210131844005008291847176224),(288,842269349196734606),(303,136347697217627),(304,576496490458251293),(308,41376765180740551035142611702880411713),(319,105564995960976),(320,36876591452328370083684407),(324,36272091640008663909163026),(325,932341341543014539),(329,9224218816401206624403),(336,837769598330101906),(337,38690164563609463680139286),(338,1089973376486105234),(339,16711065689),(341,1427417854162581457445396562946634865632149570),(351,3758546994),(352,4722902464557790527514),(360,75566829685807893840019594),(361,8966122025356365021322),(366,8265145753303577272473),(391,5313238807310927921168),(392,73144735016180566809313312),(393,38690238463179047938818074),(394,824254950418817166),(410,43526052309491122536972303),(417,7919394838),(425,6715051742027816812576),(433,1126029114828669134),(437,51083277811898764372328588),(439,1103515514603757734),(442,4722929496051092512797),(444,113263121064070),(445,1121529913650340019),(446,126457663250566),(458,1049431082355728518),(462,12175328513094859710474),(465,43432856985617),(467,128656686547147),(468,113263389532298),(469,128656552321162),(470,128656686538890),(471,1008911881862070368),(474,1126029114627170474),(500,113259362132049),(503,16309379294),(505,4929177711468911488598940996214926),(509,130306155225248),(514,1067481219825541326),(518,5050832555009564378973827731955847),(520,8412728726838417309849),(521,96768164479022),(523,16242082003),(524,14228807826),(525,16242073746),(527,8670969628123867496587),(551,38690238458675444352000025),(561,409870998947733521),(568,4501487489728901668890),(578,37222907371884470367166069058464129089),(579,16242262139),(580,9224218816400669753483),(581,6715317454403549790222),(586,15034196124),(587,508960090112655377),(588,14832705692),(592,37783101309056311947132961),(593,136904030486741),(612,100616656593031),(614,15705358563),(615,16242229475),(616,16242262243),(617,125903880405126),(624,544997684231815247),(627,4353895526038445154351),(642,128108541313192),(643,136355079839911),(644,136355079848104),(645,75264044999737504878420162),(648,914297801746956330),(649,4612167936026263920666),(650,106115422724249),(663,15906717868),(664,15906472108),(666,563012083076890704),(674,9187577552374452469913),(677,1026919682631098536),(689,16711983320),(694,134706416484532),(695,136355885252788),(708,316950433453568352311151394848),(709,4722911483303528169497),(710,3691249690),(717,1121520015226888345),(734,3691249678),(755,8966122025356365111451),(756,8486502186836680622214),(757,14647165200672710262850),(758,614085663999898660547567820865),(759,15089733908562725388294),(760,43434400669728),(761,869298094323646608),(762,8228094636420488282251),(763,8634112104443513790478),(764,136347495702621),(765,1035908187906162790),(766,136354475204704),(767,1089951383434608754),(768,8523328107792261324935),(769,80273610948720),(770,1044962120431968425),(771,15052993570294320398402),(772,262473514573395310948597170186),(774,819734303058812960),(775,702641815480746012),(776,914297800740266066),(777,8228090130622240235674),(778,297140974714950986839901093940),(779,864786795630829615),(780,1116972981198831736),(781,9224430507025579221131),(782,69823878667341090608521391),(785,8412526040113757782171),(786,1053922586415644778),(787,8590958707),(791,136355683238010),(792,67103057766501668680491147),(796,584378731347335076905867608251),(805,684627416971264024),(806,9187568541327712329888),(821,100066028126240),(822,3959660569),(823,1040455772629557383),(827,100617259581454),(839,14966964321),(840,12953550881),(841,10470252679),(842,819735405792378934),(843,837749804301860922),(844,864771402066083904),(845,563003285842886688),(846,927840490828922958),(847,53198971783200660266270860),(848,80273610948698),(849,1008886590141939808),(850,1013423729370775712),(851,1126034063570518228),(852,563016480385097760),(853,136905574064341),(854,74959156749750493105365024),(855,1035923583082487945),(856,1026919683100868776),(858,98967590600828),(860,134706416525492),(862,8966176093294126809288),(863,1121529363625836713),(864,136904768463029),(865,111611974123661),(866,74055119171099181291208843),(867,70377133752379),(869,8707921671312779993227),(870,1044962121035997319),(873,8670969628123868012742),(919,50031738748953),(921,1089956878240718874),(932,10469466139),(940,8670987650767372263578),(956,1053941280395296874),(969,1089970077414260850),(978,8264925050529462878257),(979,837769598330101899),(980,1026942225639678146),(981,999912930287362190),(982,26391433527313),(983,50031738748950),(984,9150422796067836272662),(985,1094503917638443206),(986,1520417431190181646616933575616738858486872445529604497473),(987,508963937799643153),(988,70376663769147),(989,70376932450407),(990,137454793089219),(991,9150625517433353994438),(992,564567761303963822196887404686),(993,8412670175645416308881),(994,1058448728514674830),(995,100617059221639),(996,100617059246215),(997,70377133752411),(998,6604655040100574609544),(999,50031738937376),(1000,436899195996561463),(1001,100617260572819),(1002,12282380311),(1003,12483256427),(1004,16644882551),(1005,50031738748942),(1006,14564352151),(1007,16644489335),(1008,136354878374007),(1009,481917598943272974),(1010,123154966519841),(1011,8965991420966902775942),(1012,109962371203209),(1013,30238717452302),(1014,725165861937872960),(1015,1044962122311065775),(1016,8302034746649273958553),(1017,12483256378),(1018,1597563),(1019,15033958529),(1020,707150362641645626),(1021,80273610948732),(1022,869296994744795292),(1023,7158160957197448724614),(1024,16644014199),(1025,100065961238662),(1026,105565331054656),(1027,792729753295634571),(1028,869298093920985248),(1029,12214829175),(1030,1040432131183337622),(1031,1117015865104736310),(1032,1121529912374952103),(1033,564559297568703791647675449490),(1034,869293696008290350),(1035,563016481593065532),(1037,136351925067834),(1038,1013429225385042039),(1039,783706608773414958),(1040,1126006022265520301),(1041,1126033512875180210),(1042,1004406083547447435),(1043,211686776417468433),(1044,1058448728581857446),(1045,8929287105995609694383),(1046,1117025761380720704),(1047,133053792837696),(1048,1094504467595583658),(1049,16779059407),(1050,136354475286641),(1051,136354475802753),(1052,67103057766500568564818064),(1053,10201604120),(1054,16644874359),(1055,126457260597382),(1056,564568667813843078033297686688),(1057,103916131229862),(1058,15704998011),(1059,100617260769449),(1060,1044962120432017583),(1061,1040432130981970062),(1062,70376663900251),(1063,85766269542459),(1064,1089994263716872288),(1065,15503745190),(1067,123155772080155),(1068,9224489063168194805970),(1069,842269899086741643),(1070,1004408832326475930),(1071,8670987641972487217325),(1072,1130538209128112274),(1073,869295345141883022),(1074,1035930179346415643),(1075,16644833409),(1076,9224241334399477915818),(1077,2040037),(1078,102816619372691),(1079,67708037230182892706070670),(1080,75567051298965848499888340),(1081,15033663581),(1082,1126029113016426669),(1083,15906513068),(1084,123159598211216),(1085,563016481592770585),(1086,8523395675534191083655),(1087,562985691307573277),(1088,68727396376667),(1089,6494024117452704669832),(1090,4612235519711515525162),(1091,1035927975893524519),(1092,75566534713553545852207242),(1093,1126003273486385203),(1094,4353949547791886106646),(1095,481917598876090382),(1096,9187505493132019597506),(1097,54407565543407564495143048),(1098,977373487780929670),(1099,38690238436167345779466269),(1100,806209208176656406),(1101,563012083009683516),(1102,8191291231259122057351),(1103,37783433413511580656222258),(1104,4464643547222281412633),(1105,1053944579265749130),(1106,52896777140706607834300448),(1107,9224430495480707129514),(1108,932341891634348167),(1109,69823804902845401987997718),(1110,7121280980950436905116),(1111,9150422825756194070571),(1112,463901001343385614),(1113,1126029114626760843),(1114,8744333220418295660604),(1115,1126029114626662539),(1116,4722911454162376327200),(1117,463901001410535438),(1118,103915594293390),(1119,96218677321870),(1120,851250702679670816),(1121,95667175825457),(1122,79169199677487),(1123,43432655667217),(1124,16845373558),(1125,12282150963),(1126,38690238422652149253406737),(1127,7084252354570109820987),(1128,1026942225639629000),(1129,864790646137094288),(1130,1103501219409182857),(1131,563008783400951837),(1132,96218610016391),(1133,1026942225236975816),(1134,4722911480554212614192),(1135,136903694622889),(1136,1058442130840731787),(1137,563012083009781840),(1138,68727664984177),(1139,1094477526070509718),(1140,1013431976446238880),(1141,4722911480553876881456),(1142,508932598966394894),(1143,9224466514380846350490),(1144,1982587),(1145,12953428128),(1146,9039481125597648486460),(1147,1013431976714641568),(1148,62127709175825),(1149,1116994972370542650),(1150,119310837670022),(1151,8191286722711960797323),(1152,133603213631638),(1153,1126033512673812693),(1154,576529479901175899),(1156,576514084791648281),(1157,819750799357165583),(1158,8255307835),(1159,10402136086),(1160,2147696665),(1161,1094498968359362743),(1162,100617461874835),(1163,562985691509047322),(1164,8302034753246612430993),(1165,70376932450419),(1166,68727664984161),(1167,549502382632558618),(1168,127007620407462),(1169,32437740740633),(1170,544971293066723360),(1171,8302034751048126152861),(1172,67078129066049),(1173,563012083009732682),(1175,106115489833113),(1176,481935743771074619),(1177,571997214079711165617330774162),(1178,1126034609567867050),(1179,43432856993809),(1180,32437740740630),(1181,16309272763),(1182,702645114417455128),(1183,515043509127709532471063355532),(1184,563003285842771994),(1185,999913480378343563),(1186,9224471048769685119159),(1187,8191286724913869758603),(1188,100617260589203),(1189,544997684231815238),(1190,38690238463189494440665179),(1191,8191291231262276378759),(1192,4612194960923368357905),(1193,50029926785046),(1194,43432856961041),(1196,5906153527),(1197,4722929486155488100384),(1198,106114214789265),(1199,995365892903338016),(1200,1035925232752582790),(1201,4722929486155286315037),(1202,576522881220673553),(1203,73450914385104509913620614),(1204,549489738181656635),(1205,4464643520833666621462),(1206,562999985160208413),(1207,999913480378728583),(1208,123708011675801),(1209,9039481125597648617564),(1210,69521425919072440090689730),(1211,109413689245831),(1212,13356163207),(1213,8590934119),(1214,127005875183751),(1215,1035928531555958952),(1216,63228026224665),(1217,614085966231353576299690729504),(1218,75263601840979988619952188),(1219,1121523315976560841),(1220,116010759110803),(1221,68727195000861),(1222,136904701575337),(1223,8560329705973794537666),(1224,1121523315976364201),(1225,9224493566767821938869),(1226,1040455772629491847),(1227,549489186278096938),(1229,71032878404546850786484418),(1230,581901340111485294469973606594),(1231,136905574113449),(1232,128108541313191),(1233,9187568546276319854759),(1234,8375384821547146109007),(1235,9224493566766748197045),(1236,515041091202301341315915432076),(1237,9187577497391689596960),(1238,105561505882176),(1239,2787898072395008417720759818786636260224499738),(1240,4722929486155488034848),(1241,7516987485),(1242,136905573965977),(1243,414381198463688733),(1244,9187577552375861838018),(1246,851278747542053002),(1247,63228026224662),(1248,1013431976244936864),(1249,4722659247085215547417),(1250,12282380423),(1251,74962366992199753001402566),(1252,436899747295928352),(1253,9224466514930870706330),(1254,66497856824778177679360139),(1255,8590934071),(1256,409860003361636369),(1257,1053937981860438171),(1258,75566497644411818020651146),(1259,562985691509030944),(1260,549489186345279538),(1261,7121280980950168371356),(1262,50031470313501),(1263,1126033512673747122),(1264,1013431975707648145),(1265,6107144217),(1266,7600923345158597246998),(1267,4612194984015730270287),(1268,8634076139976448901318),(1269,136354877931642),(1270,8590934137),(1271,4362289177),(1272,869289846577012881),(1273,900811744359817350),(1274,1049465722005545138),(1275,9187577554025263325362),(1276,9224218816399394660499),(1277,8120844313),(1278,106115422748829),(1279,1094503917571113162),(1280,8265006138417130733600),(1281,70376663965803),(1282,1745035281),(1283,869290396869722256),(1284,1089994263716905056),(1285,8590876763),(1286,2147688462),(1287,116009685147786),(1288,619043469044415206315850285190),(1289,1089956880321560604),(1290,552187755378176438376726691979),(1291,16711876725),(1292,100617259581466),(1293,68725584314397),(1294,544757697290793403921059741836),(1295,136905506881717),(1296,127005875314838),(1298,74962366992199753001500882),(1299,1094504467595583690),(1300,1818747),(1301,15906447532),(1303,127008761258150),(1304,819750801304248454),(1305,136355885252797),(1306,73450951463264434129584322),(1307,9224218816400803995787),(1308,1058449279075721355),(1309,15772401851),(1310,1121530458439622807),(1311,1058470170937868475),(1312,1058452027854921882),(1313,10133700622),(1314,133603213631654),(1315,563003285104230429),(1316,508960090381475872),(1317,8560329705972183711912),(1318,58337349238422802915295372),(1319,8560329705974532784322),(1320,9187505488733100589209),(1321,79171347521552),(1322,1121529362619465908),(1323,75566792796825545340256426),(1324,136903694917813),(1326,134706416484541),(1327,7969754636150751019153),(1328,4612122917624928018464),(1329,9187568546275514810568),(1330,4722929496601251242044),(1331,119310837670039),(1332,9224493566766748229813),(1333,53199119357155448965939336),(1334,9224214307853508649130),(1335,1126034609567867034),(1336,106115422879917),(1337,8966153550553756844200),(1338,8191291231262544846987),(1339,9224493566767822184658),(1340,797207510372941928),(1341,136354476007629),(1342,851282596369686674),(1343,134703127896224),(1344,1094477525197996179),(1345,9224218816400803971211),(1346,94011465785358),(1347,616555801939071663091001532552),(1348,9224430485583491883162),(1349,1094503917571096746),(1350,4722875425365692776465),(1351,4722875425365692899360),(1352,8412728729037172129949),(1353,564568668182813988854263464093),(1354,1126002723327918234),(1355,819754099772031030),(1356,4501442453182267760666),(1357,1126033512673779925),(1358,106114617442449),(1359,9596829722),(1360,792729752825897095),(1361,9224430486133851676826),(1362,1094503917571219669),(1363,6863008500583537836054),(1364,8191286724913870004363),(1365,14564352146),(1366,8486322025257252274310),(1367,8633913992245169733770),(1368,8633913992795529773222),(1369,1044962122311000233),(1370,70730351734181270345859210),(1371,9224430507025847632010),(1372,8302034753246746648721),(1373,106115020095645),(1374,1099011912359174291),(1375,564568667629312561060009681041),(1376,8117414157133615882380),(1377,67078128934977),(1378,7121294492848293650486),(1379,70427603630808318149271692),(1380,128106460790951),(1381,1121529913046163637),(1382,579425760714622238660811366566),(1383,1126003273486385299),(1384,999899180485656630),(1385,4612167953619255418909),(1386,50029926785038),(1387,8264965602168368226400),(1388,91812442529806),(1389,864795044317855900),(1390,873796744135131270),(1391,75566829861463123251609746),(1392,136905574105255),(1393,127005875363990),(1394,752166012648308758),(1395,4624869764775942602002249773301894),(1396,8523413684433464967302),(1397,1116954837042126938),(1398,8634085085593119088683),(1399,7969714102104837243027),(1400,1008859097451601967),(1401,69823731201487537983242392),(1402,599232499111764944048062873734),(1403,136904768397491),(1404,6862837375892594237487),(1405,1049409089505689648),(1406,1876088),(1407,4169256924873861890073),(1408,67708037248197291483988110),(1409,4353900032386851594287),(1410,355810761995763729),(1411,9224430507024572563610),(1412,127008760782983),(1413,8265006121920362192928),(1414,68917073748277462763585693),(1415,4624946529753796700167508703051933),(1416,128657693171850),(1417,576949579732901759349121204358),(1418,126458401448070),(1419,36876591452328371157786674),(1420,68727396507707),(1421,1126036812416835810),(1422,113259361722383),(1423,4722875446807444717585),(1424,43433863675926),(1425,864744460675186720),(1426,16241836151),(1427,123158188392481),(1428,102265051283483),(1429,12214788186),(1430,70377133531191),(1431,8658059329),(1432,927847080649941007),(1433,8929021365024385925136),(1435,8412584591307564245127),(1436,564559297937638673671957897362),(1437,579413066993516285054074077322),(1438,70729134154481968390389898),(1439,837768498281513018),(1440,8412526040113757700186),(1441,8412526042313250930856),(1442,7158129430352400441490),(1443,56826413423925238221193362),(1444,1067475719784079514),(1445,75565021909394468820607146),(1446,4501537042520552988722),(1447,864790096045736000),(1448,1126002723126616218),(1450,1040455772562309254),(1451,1094503917571063974),(1452,1035933472713662528),(1453,1094503917638443174),(1454,14832787602),(1455,6862977020473640075402),(1456,9224214306203972616334),(1457,85768417288283),(1458,52593586392043680430514208),(1459,8670987641421523443850),(1460,10469777501),(1461,702631917124255776),(1462,8302034751048058667164),(1463,56826413405907541311021203),(1464,1121529363693207741),(1465,106115422920864),(1466,7195099482442733838508),(1467,4612194978517701885969),(1468,9224430507025579335855),(1469,1022384192871030826),(1471,1040455770549117063),(1472,73145768047363891472859168),(1473,9261310487122358526118),(1474,8412728724089973784721),(1475,96768768532615),(1476,1040438178832842927),(1477,873798944836411558),(1478,67078129066081),(1480,1103485825038254236),(1481,134705611301043),(1482,7489927591911066394671),(1483,9261369030620455633052),(1484,1094503917571219657),(1485,1121523315976298665),(1486,8117274542246028476477),(1487,74961924229792541808378024),(1488,954879133305340103),(1489,60150922525369571753476231),(1490,70377133269047),(1491,136904701575369),(1492,111612913737874),(1493,1013423729169260689),(1494,5091464235976343859963705400246406),(1495,136355079921832),(1496,15369764953),(1497,123155503849561),(1498,136354475475033),(1499,106114617516192),(1500,128108541386920),(1501,117112015798416),(1502,134702456807590),(1503,1053965468308422745),(1504,1089994265327452249),(1505,96768768655499),(1506,1089973376687440038),(1507,1121530463943221474),(1508,128104850071694),(1509,8634076139426289926282),(1510,531481386784776214),(1511,127558382452825),(1512,70730536080009972552138919),(1513,927841585306673206),(1514,508963939007725616),(1515,75264672202539662455619765),(1516,7121262966551994310710),(1517,563008781253206045),(1518,136351656706170),(1519,68723436568605),(1520,7969808679346547925128),(1521,927841582420713487),(1522,563012082808258608),(1523,123159866613912),(1524,106115020071065),(1525,106114214731921),(1526,563012083009585200),(1527,544988887132012576),(1528,70376462573671),(1529,508942495779250208),(1530,8590876779),(1531,869294794446397585),(1532,123155772309537),(1533,9224489063168194543794),(1534,103916131229846),(1535,137454725931214),(1536,869291496851218574),(1537,599232499111751435999570624679),(1538,126457662636103),(1539,12282093703),(1540,1121530459916198055),(1541,9224466535820987424915),(1542,68915413320611904489668742),(1543,1121530459916198038),(1544,7158129430351393734795),(1545,138004951490731),(1546,1117019716348870822),(1547,7158160950600714543242),(1548,1126034063570518237),(1549,75566571647587284057178284),(1550,1103480874954039442),(1551,8265069165717538734161),(1552,8191291231260732743815),(1553,100617462005907),(1554,1121523862846480534),(1555,1053967119656853683),(1556,133602945179814),(1557,1126029114626900138),(1558,8412584591307564245134),(1559,1116991675178483832),(1560,8671005664617467854987),(1561,616563963368995234796969230480),(1562,1089994261569142806),(1563,85772310077578),(1564,619040748924423079455949734062),(1565,824256598813925514),(1566,1094478076094898346),(1567,619044982009677809410660270249),(1568,4612194984014454849553),(1569,8966153550553756868782),(1571,124806650757288),(1572,9150625516330956480680),(1573,8412557571359201657000),(1574,564559297457987292910505246854),(1575,8412526040113757872262),(1576,106115422871725),(1577,133049028092016),(1578,8633639238028250177565),(1579,128656686153840),(1580,869298093920968871),(1581,75564985011400523086422183),(1582,959382731724595378),(1583,106115489980585),(1584,9224286370945775779996),(1585,15772180667),(1586,4612194984015260246045),(1587,4612194984015663161404),(1588,619038935314314707081465405594),(1589,6899906541816393212043),(1590,68915893003520062491336849),(1591,133603213631623),(1592,8412557571358731862166),(1593,8412557571358731853959),(1594,74961665642069549325713440),(1595,1062978719843836074),(1596,1126002723126591549),(1597,544998782937538582),(1598,16711819465),(1599,7674777890850203615367),(1600,9187491977930661314694),(1601,1103498469489172659),(1602,9224214307853374431371),(1603,824254950485901447),(1604,851276548451647627),(1605,846779546565165203),(1606,75566534713545298776735883),(1607,4722875446807444709393),(1608,1126029114626941098),(1609,127005875388591),(1610,8523422685585472848022),(1611,7121168375014820552838),(1612,869297544433631403),(1613,977369639960068230),(1614,136905439903924),(1615,8671010152272834715817),(1616,576527279267217440),(1617,123708011577497),(1618,4612217506962810355762),(1619,5071204093573932203134818779103258),(1620,810742502202212376),(1621,65425706844174),(1622,100617059377302),(1623,409871000759697425),(1624,9224218816400804126867),(1625,7600923335262992719904),(1626,75567014405448560801054888),(1627,85765866651662),(1628,26391433494545),(1629,3984978655114472939567),(1630,1035911484024291354),(1631,468430990793433135),(1632,67078330433633),(1633,1008905284121591904),(1634,837755298705260571),(1635,102264782405655),(1636,12215058455),(1637,123154966257689),(1638,564555065922452710034360025104),(1639,1035926881885814886),(1640,85772310036623),(1641,463901001410535441),(1642,69520097465186833368743983),(1643,8633724777281158995983),(1644,481917598943272977),(1645,13087752347),(1646,4612194984015327404091),(1647,8966176069101918019757),(1648,10469900315),(1649,15906209933),(1650,123153557487675),(1652,43433930907686),(1653,15033442400),(1654,1008859097048809494),(1655,15033393248),(1656,554661217604986372478236524689),(1657,75566276283484032883556506),(1658,25840670916625),(1659,1035911484024561697),(1660,869298093920878737),(1661,137455598461123),(1662,9224471048768611377335),(1663,869298093786661009),(1664,56630218186766),(1665,8744693534779314937998),(1666,25840670949393),(1667,409860004838113297),(1668,78621188775968),(1669,100616455266439),(1670,837770148085809267),(1671,9150625516330419536014),(1672,8523395675534191108231),(1673,1058442681200525451),(1674,932341891634380939),(1675,1040455772562309263),(1676,70126220951324129169359015),(1677,70729798237268071574225031),(1678,571983612963016482072044199968),(1679,136905574064281),(1680,9187573052624927580329),(1681,562985691509096480),(1682,1013428677307007121),(1683,564568668182813981154997411985),(1684,564568668182714883271296229521),(1685,563012080190840849),(1686,563014831117443131),(1687,1126033512673460370),(1688,4612230989720387510304),(1689,123708011675805),(1690,564568668182813991052883787921),(1691,68917073730263064254103705),(1692,69823805015482679726301350),(1693,56826044448500371395133588),(1695,564568668109027014758045581457),(1696,68917073752787108832157841),(1697,4612194960923368480800),(1698,37783101309053013278023727),(1699,5050884559977448709011623921295505),(1700,123708011577489),(1701,5050884559977448772069167811788957),(1702,616563056637872157411526312093),(1703,14942159963120948363279),(1704,950361788171845811),(1705,8966176092742692946054),(1706,4612230989720118886429),(1707,1126029113016328365),(1708,37783101264002722010882080),(1709,9187568546276319846567),(1710,873798944836411561),(1711,9187523454196161151008),(1712,136904701452441),(1713,409871000759820320),(1714,8929061901823508865193),(1715,616563056637872164009267445920),(1716,534853270023877722919169892497),(1717,2453377371496678471490297119214058514316116108),(1718,66801121247810366739685512),(1720,564568062428469950298868482204),(1721,15704498299),(1722,1121523314097201318),(1723,16644980855),(1724,67706745804959947846271072),(1725,6973711533059362496566),(1727,4722803382617142419488),(1728,102266796245050),(1729,58033162270988355672473632),(1730,100617126535303),(1731,558499686013730833),(1732,8228094636420488208523),(1734,8523413688831578595462),(1735,8264843976939003379744),(1737,837769594839719994),(1738,648567828055973920),(1739,133051376918556),(1740,75564948117910726198395034),(1741,67404698835511979269128346),(1742,56221766010628595490971663),(1743,9150638973249876066422),(1744,1094477526069411866),(1745,819740902679330844),(1746,32437740740622),(1747,9224430495480707244205),(1749,554635827838196431018101432352),(1750,9150161574644729724960),(1751,37783322624945899371233297),(1752,1056865),(1753,460560847443929815417430163488),(1754,824256592303357981),(1755,824227455245221917),(1756,824244499756048416),(1757,67706598109382128603455520),(1758,8264843959344266739726),(1760,6862625694617493258272),(1761,8255127611),(1762,8929264565456209346729),(1763,128655343747190),(1764,7600923351755667136544),(1765,53330676473882),(1768,12214550551),(1769,100063813263414),(1773,9664684048),(1775,16241393782),(1778,1094501715594895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456161,get4 s2456161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab40928b0b0d15 0x6143da88f10e66 0x3bc08f82690bda 0x35c2077c48505ba) (w 0x14c1b5411f8d62 0xbf418083210a96 0x184c2e7829b148a 0x3bc24e405380be)) (q (w 0x173c190848881df 0x1c0088ccc84d3 0x121615886b086d7 0x2714166801f0f99) (w 0x80464e448981ee 0x3401b88830bdb 0x1272309c86b0422 0x1409d46ad878e))) (q (q (w 0x3409d47338006 0x36740b547b58022 0x6142f2809b0c1a 0x2cc4af8d6a8f9b) (w 0x17942218a5107f2 0xf1240cc065030a 0xd9c5d483f91a06 0xe406f80d90292)) (q (w 0x19440c8119022a 0x21ac399880319b6 0x52608e8185153e 0x4ec1fc80831351) (w 0x46406c814514a2 0x5243da80370222 0x21ac399880319b6 0xfe40e489a8828b)))) (q (q (q (w 0x4545288067153e 0x614435814501ba 0x1f34399880319b6 0xc4c3794145823a) (w 0x5262e585831656 0x179438087b90eb5 0xb740a2849c8627 0x2f5c2ca414581de)) (q (w 0x1ed65438a510072 0x18343e6812d1b25 0x18360c285e50136 0xd5c1d9805d037d) (w 0x55c0ae80df0926 0x2cc01782290462 0x1a5a3e6c065015e 0x21c401c6a10f72))) (q (q (w 0x20662f287cd0106 0xf5c42ac8751b8d 0x3640ab82310166 0x1942f285cf1032) (w 0x173c42a81569033 0x1a8444087fa90ab 0x2400780d91107 0xfe442a80df06ce)) (q (w 0x179440c83d107fa 0x1b5a40cc0650396 0x160c5958149025a 0x56c22a84a28293) (w 0x1ee4350485599e2 0x179459f8007001a 0x35fc34b49078626 0x20c04384750d42))))) (q (q (q (q (w 0x34ba496c9a902ba 0x164c52886b906a2 0x200a4abc5cf0b32 0x7d44ab48038bca) (w 0x19c02f8803010e 0xa844838037125a 0x6140a483130c1a 0x21520fac3270bca)) (q (w 0x3c441490781b2 0xff41fc83670012 0x241c42a80df03ea 0xb743068819064e) (w 0x17940c281490626 0xd643da41f581de 0x3740ab8cf100ce 0x220e0a485cc90ab))) (q (q (w 0x2c6a483c5e5030a 0x241c42288f10996 0x164c22e85cf0a0a 0x71442a82b50b2a) (w 0x18340a4831303ea 0x3bc0c285e505ba 0x1b7c5d287548293 0x17940a281490df6)) (q (w 0x19c0ac414581de 0x51635681448293 0x18ac37e8daf1101 0x179404d8b650e1a) (w 0xf408d41f5830a 0x117606787d28627 0xe1c0b080df06cd 0x183605983dd0462)))) (q (q (q (w 0x15ec38487af0ec5 0x45447880e70b9a 0xff41b380df0aca 0x10bc24946ad94a2) (w 0x1654356860d0fa7 0x18364358a510b32 0x21141e28475014d 0x18341fc88a71a06)) (q (w 0x18360c285e50b9e 0x26a41fc86ad0a89 0x183443581850bca 0x15c025805103ea) (w 0x336c22e813b1752 0x51407782dd023a 0x11ec09682c088bb 0x1fec35088030d2e))) (q (q (w 0x1794004800f0026 0xe405b42c1830a 0x37c118836707fa 0x1f4c032815902ba) (w 0xff64358a510b2a 0x1f340418c07037d 0x1e846ac87988a8b 0x26c40c857b0e12)) (q (w 0x3d4164829d030a 0xb041fe83f90a8a 0x140c358897e87fb 0x56a2a2c86b1ac2) (w 0x15141b380df085e 0x294419385990b2a 0xc9a2a2c86b0f6a 0x26a4041892d0382)))))) (q (q (q (q (q (w 0xb2415683268c1b 0x1ab606c80f519e2 0x17944d48c070c19 0x19c35682c1030a) (w 0xff42a2836107f2 0xb7422e82c103ea 0x4420a2c14501de 0x51424e41f581ba)) (q (w 0x98e1318cd8828b 0x1b1a160c6b11025 0x117631e83fd8afe 0xb322a2c1b70ffd) (w 0x614500460d83f6 0x1bf2356c14501de 0x2da40c285e51b66 0x1ab40c285e51b76))) (q (q (w 0x370a0a2c0ef028a 0x16c456146ad8b62 0x1bf4354870a8f6b 0x11ec6bf46a98e1a) (w 0x1f4e3b287a30f9b 0x1ed42ba8d2d0ecd 0x179435487d30aea 0x22bc3ca45e5830a)) (q (w 0x3bc0a285e48d53 0x11e023839c81df 0x1d520a2c5a30ea9 0x1ab43f9439d8616) (w 0xa6c41286a28bcb 0x15ec3b5877112fa 0xeba356c86d0afe 0x17c4d443af81de)))) (q (q (q (w 0x1034351813304d2 0x1ab405e47b590da 0x2f60778303075e 0x1732356c0bb0c6d) (w 0x1a8c04183f303ee 0x28620fbc86d081a 0x1ab40fb88571af2 0x1dcc05e809b05ba)) (q (w 0x1fdc24e83af01de 0x11fc1c08614817b 0x14dc2e085390902 0x184c02e41f78b8a) (w 0x14c0d887b507a2 0x1a8c041813300be 0x21b43968769081a 0x1f9433f83af093a))) (q (q (w 0xb743b980bd02ee 0x177c2e6405381de 0x33ba029c0530aea 0x1ee2029c05301de) (w 0x17646d540bd8bb2 0x1bfc04d83818eea 0x17021e8c0ef00a6 0xcbc29481f70552)) (q (w 0x7de132830b0bb2 0x173c16480f51a5d 0x1a8c1d2861a8553 0x264c66182a9053a) (w 0xcbe2e784cb1322 0xcbc3b681f70edd 0x15ec3b587710c02 0x26c2c285cd0afe))))) (q (q (q (q (w 0x7de2ec87570e56 0x17640fb85fd0b99 0xebc1e887e50eea 0x127407780530dfe) (w 0x3bc02986ff19ca 0x3be641859480a7 0x295a0fbc5cf156d 0x7a40dc432f8b9e)) (q (w 0x16843c843af899a 0x16b43cb43d18f3a 0x139a1f9cd730ece 0x4c2fd440d8b06) (w 0x168c3b0447f801e 0x14a43a744818f3a 0xad42ca44e78e9a 0x184e224868a8a73))) (q (q (w 0x292230ac0df0235 0x44307461b88fa 0x1e2a356c00d000e 0x4a2395c57f0af6) (w 0x44301412988aa 0x1aba3dac00d000e 0x11ec3af46af83f6 0x8dc0ac47d38f2e)) (q (w 0x8ac60d47e5864e 0x155a3f9c5cf0a3e 0x200e2e785551aa2 0x164c22a84eb0d4d) (w 0x462409c5cf0b2a 0x168c391460d8c1a 0x21562d687129033 0x157469780d105f9)))) (q (q (q (w 0x22be0bc89dc914f 0x164a483c9ad0e45 0xd6c4e3492d8ace 0x14c483814092af) (w 0x241e4df87128283 0x164a0a0c7f70281 0x25ec38c495f8a9a 0x19d24d4c0531333)) (q (w 0x20644d449ad82f2 0x265a40cc0530e26 0x1fdc40c49978412 0x1a641088b4e9033) (w 0x1bd443681b118d2 0x11bc33a811d025a 0x134420789911436 0x1c3c38b85cf0e3e))) (q (q (w 0x6c638d85ad12fa 0xb1c37a8285132d 0x204a108c5ad148a 0x1c74294821112e6) (w 0x1c54391847b0362 0x1aec16e81411032 0x14c389871b0b5a 0x84641787ca8363)) (q (w 0x1a641d282151515 0x264c1548b4f053a 0x1c8c10884cb1322 0x127438987f70362) (w 0x50402985cf12fa 0x1f2c39141419032 0x20dc39087130aea 0x152a029c0530282))))))) (q (q (q (q (q (q (w 0x2c7412341418452 0x8461cd88f88363 0xb7635880111a5d 0x1fde0bc81830c41) (w 0x20663108ad50c69 0x155a41bc6b11a5d 0x155e2e782ad056a 0x1e8c3458ad30ec9)) (q (w 0x1baa4b9c70b0f2a 0x1e424cbc6d70b5e 0x19024d4c7070412 0x26ee31f864717da) (w 0x32d2500c7db0e19 0x173250cc5cf0d62 0x441604a239b62 0x1fc37d42c1839e))) (q (q (w 0x295e57c8706945b 0x296e3a782670c65 0x257413b8b731985 0x641634a878336) (w 0x18dc0ba8a0703f2 0x14c28a867f150e 0x2a1e56a86fc8033 0x2c9408184cb0aad)) (q (w 0x2b4e2f285cc956f 0x1fcc61584db0a95 0x19ca57cc5cf188e 0x16943d04a87950e) (w 0x167c3844b0b8b56 0xcfa585cb0b0e1a 0x47a58dc31d0322 0x2cd662385cf06c6)))) (q (q (q (w 0x173c0fb83630a95 0xc6c19e4363988e 0x2d962d1875c96a7 0x19fa5bec5d51659) (w 0x15d43a94b8f82ea 0x271407a81b2974b 0x18825ebc2c9058e 0x2ca4133862b0246)) (q (w 0xc6418d8b349837 0x1a1c56a8760966b 0x18dc6578756988b 0x1ad42c1891c996b) (w 0x33364228be9158a 0xd04672c1711105 0x368a673c8451b62 0x3334441884502f2))) (q (q (w 0x21146d88ce70462 0x33362c188e49107 0x339e371876f0eea 0x220e42280531106) (w 0x360419a8d7f035d 0x339419e41af8fee 0x33be42283359b62 0x1dbc3ba85831631)) (q (w 0x220c67786e30dfe 0x60c6ca488380a6 0x1732677c6e10c6a 0xd041188af9156e) (w 0x14c6d885e519ca 0x2df43ba48839106 0x2ade371876f0eae 0x179419a48839106))))) (q (q (q (q (w 0xcd60298883156e 0x220e19a851500a5 0x1fdc33585a319dd 0x288e3ef8a2295f3) (w 0x1ad450c85a30eb5 0x8c408f4a1991e2 0x21ac5b98341067a 0x220c0008a2316fb)) (q (w 0x33fa511c053066a 0x2be450c8ce58636 0x45be8b731446 0x14c19a88830136) (w 0x2cb43b04335956e 0x220e6d8879d0dda 0x18d43238b2d0c51 0x1664221888312ca))) (q (q (w 0x2fac0c883410402 0x8046af48839b62 0x36c40d780010682 0x2fac44188730fee) (w 0x36c428a8ad2835f 0x2be45ee48838fbe 0x26c0d788831b62 0x6be029833517d6)) (q (w 0x64419ac0010651 0x2ada441c3410676 0x209409a41af835e 0x3314053496585fa) (w 0x5d456a40a79afe 0x1f2a511c0751433 0x1d6c43586a71aee 0xb0462384dd06ca)))) (q (q (q (w 0x2fa449783250d6a 0x17940534ab78b9e 0x284a57cc7f71b5a 0x210c15a81ef1026) (w 0xcf424482770582 0x5c40bc87f70682 0x14c0d7886b156e 0x36e437e44898bca)) (q (w 0x21cc2f28489014e 0x122602981af156e 0x2adc244800116f9 0x1f2a244c053035e) (w 0x5e433e868b0aea 0x2adc053481397f2 0x21cc4098dad0bca 0x122402981af156e))) (q (q (w 0x2ec40bc869a8913 0x1ad4160875b0d02 0xd045b98a0704ee 0x6bc55b84890002) (w 0x1174315448980a6 0x60c67a445d8c8e 0x341a22ec45d1027 0x264422e4a138306)) (q (w 0x1b1a22ec5930a9a 0x18ac32286c78aea 0x11744098ab78c8e 0xb341638bc501ce) (w 0x14541a0820103f2 0x11765f581c50322 0x1ae40848a4513b5 0x7e42cc8593059a)))))) (q (q (q (q (q (w 0x276e0e181c50402 0x276c19d83350681 0x2be219ac1c3038a 0x220c0fc82c71306) (w 0x1fdc43981c3038a 0x122422e833517d6 0xcd66d88053035e 0x18dc1668075027d)) (q (w 0x4b46618beb03f2 0x24bc1a086ff064a 0x4fe5f481910a2a 0x25b41ba8285135d) (w 0xdd618685a30b9e 0x1bfc00080190681 0x19fc42b887306ea 0x6bc3ab8775027e))) (q (q (w 0x6029809b066a 0x1dd400085d50edd 0x194a000c09b066a 0x1b5a00cc18502fe) (w 0xa8a029c6e10b62 0x4fe07585cd0896 0x6be0088c47106d 0x199a151c0111681)) (q (w 0x30ea19ac57501d6 0x69463682fd104a 0xdd62e7833b067a 0x11760bf81790c91) (w 0x2832244c77b0f69 0x16b423847b580fe 0xa8e3ad82a288e3 0x289a1b5c63b06d5)))) (q (q (q (w 0x18aa31dca8b045e 0x331c41bc16d00ea 0x11ec6c38a529107 0x2ddc30f4983894a) (w 0x260c22586630cd2 0x260e24f823f0002 0x260c32c812f1419 0x8fc0008195025f)) (q (w 0x260e19e8171093e 0x432c88731211 0x29a484c49f047e 0x260c48485e516c6) (w 0x26ca4c1c33d02e2 0x26be2528a53092e 0x19641ba844b032a 0x26ce19e849f0eb6))) (q (q (w 0x25044edc44b0cd1 0x301c1bb83dd0732 0xd6443c8505036e 0x4cc2ca856d06ba) (w 0x2ed414c829b023a 0x208442e8443179e 0x6940e9827d135e 0x26cc19d833d0b9e)) (q (w 0x8fc00089830d1e 0x2ec4252468f893e 0x1a3c0ca8b6306ea 0x8fc000833d1366) (w 0x12221bac983093e 0x1d430f468f84ee 0x26ba4a0c16b1222 0x8045228c9d176a))))) (q (q (q (q (w 0x71419d827903f2 0x127c11f800106ea 0x26aa1bac6911306 0x21cc63a849f10e6) (w 0x8fc0008323056a 0x276a4c1c375093e 0x42528443130a 0xdd4181849f047e)) (q (w 0x21ac160832510e6 0x260c2f28375093e 0xa8c1928d8e930b 0x1cbc59f49ab893e) (w 0x26ac5b583251952 0x44c18985176a 0x260e1ba849f047e 0x32a4340844f15f9))) (q (q (w 0xc7418d82c10d6a 0x8fc00089830632 0x205a227c375093e 0x5fc654498390e6) (w 0x113c22e8323064a 0xdd424f823f0002 0x26160ca8340889f 0x2c7452149ab84f2)) (q (w 0x8fc000812e9367 0x4be22789ab093e 0x7e41008a451939 0x356c1664af9838a) (w 0x291439587ca965b 0x2f3c4ed898d03fa 0x2424252849f0886 0xca411f800110e6)))) (q (q (q (w 0x113c0e181c5025e 0x31d21bac375093e 0x4097837510e6 0x187a097c49f047e) (w 0x26ac1bac18302fe 0x4227812f08ba 0x1d72097c49f047e 0x15fc3c7444f8afe)) (q (w 0x2d062ba87649213 0x25ca5bec5750d15 0x15d43cd4bb18aea 0x31d64218bc4979f) (w 0x400c8d830e45 0x194c225849f047e 0x4bc24f823f0002 0x57421880e2825f))) (q (q (w 0xdbc4cf443182ae 0x1c8438c81df1322 0xdbe41785750afe 0xb1c16481e901f1) (w 0x2bf43584cef92fe 0x33fe0ca8cfe9a0f 0x2832696c3230f25 0xc8c1514d3d80ea)) (q (w 0x125c5294d51864a 0x1d846a8833d032a 0x356624f847b10e6 0x357e3b08d7f0e0d) (w 0x35660bf8d590949 0x35ae38687af0ecd 0x3566075817f1ab2 0x1bec6b7c7af0e89)))))))) (q (q (q (q (q (q (q (w 0x22b64d588ac9ae3 0x5c5294d7384f2 0x112c0bf84a508f6 0x35640e281c31ae6) (w 0x5fc6b540178896 0x1e8200bc01701d6 0xcb4097893b0622 0x5c2bd844b02fe)) (q (w 0xc465908d70802f 0x3566196812f07dd 0x35ae196812f1275 0x2b4a6bcc02111cd) (w 0x5c6ef8d6b002e 0xfd41338bec802f 0xcec13c81a49ad7 0x70c0e28329067a))) (q (q (w 0x360623d8a489afb 0xc9419d823302bd 0x33fe1928cfe9b07 0x361e2c984eb0ab5) (w 0x261613c89851af9 0x35f6386812d0ecd 0x65419e83231819 0x15242e84c0d99fe)) (q (w 0x18d4096862a9b17 0x36460b6816900ea 0x9f40d283230675 0x1e2a6c9c1c9140e) (w 0x1e7a3c5c5710ae6 0x10bc2b64d958af2 0x33c0628d83029a 0x364c0d28d07054a)))) (q (q (q (w 0x360e1648585140e 0x1a2a612cc251939 0x364e38587a317be 0x1d438387db0ec1) (w 0x1e546b5879a9b3b 0x1e5a6d1c7a30c8a 0x37126d4c70d0412 0x36543c64dab838a)) (q (w 0xa3461c478b8f16 0x21ac596897e9873 0xd741c88a54965b 0x25fc1468c9d0a0a) (w 0x36563c585cc94ab 0x36b63cc85710f35 0x36be3cc85790f11 0x36ce3a585790ea1))) (q (q (w 0x36e618e81950671 0x14924a6c5291299 0x1c6264dbb843a 0x1d12626c00d039e) (w 0x1c1a6dfc6fb0b62 0x7e419d490d921a 0xa926e1c2c712fe 0x6540ad4dc58562)) (q (w 0x5c44fe845c9b9b 0x32a406b86489b9f 0xcec19e8277032a 0x33fc1918ca881af) (w 0x187c06b8bdb0c92 0x19a433086631ad6 0x190206bc0170ca2 0x3756383879119b2))))) (q (q (q (q (w 0x18826ebc4970c7d 0x376624b862b17b6 0x37666ec84970c8d 0x9740cd8dd51bae) (w 0x3756497833b067a 0x375e5f483250911 0x375c59485130d0d 0x37763ce87070f22)) (q (w 0x37865f483250ef1 0x1e5c6f089630d09 0x1ffe00887fe9bc7 0x379e5f483250581) (w 0xb246c380f51555 0x287c14885671086 0xd040cd8dd89b0f 0x379c6c383290462))) (q (q (w 0x35c6ea8ddd1bc6 0xcb409783ef10d6 0x362e6c5859281af 0x37560ef8501058e) (w 0x60c3fb8de70c3d 0x11726ecc171067a 0xca26eecca90646 0x8c46ee8de71b0e)) (q (w 0x21ac0b8833d0682 0x375406b8d879baa 0x35e00b832d025e 0x19626eaca130cb1) (w 0x378e00b866912b6 0x1ad25b5c92f16d5 0x2fa41928d5112b6 0x35465b5849f1b1e)))) (q (q (q (w 0x33d430f4de39bc6 0xb34073849f130a 0x9e44d74de983be 0x2dac19481910682) (w 0x378c0e281c31bd2 0x26146ee49af802e 0xd04118849f0c3e 0x2fb25b5c171067a)) (q (w 0x37846eb86b50942 0x8c412e830317d2 0x12860b8833d0682 0x2fe434586c70ce5) (w 0x18fc3eb89ec8d8f 0x1b1c25082791b46 0x5e40c1834116d6 0x5c24f89af02e2))) (q (q (w 0xcb409783ef01ae 0x1286194833881af 0x1b1e30f8dd50ca1 0x11ec5098b6b0949) (w 0x5c32886690cb2 0x89e2bd82268faf 0x8fc50381911b1d 0x379c6c749af893e)) (q (w 0x127c4d7819b067a 0x35c6d587d710d6 0xb2407389be935f 0x1a24356867d055a) (w 0xcf41a08de70462 0x1f5c4d7817102f2 0x1f5e06b8dab10d6 0xcf24d7c1250df9)))))) (q (q (q (q (q (w 0x246c33249ed864a 0x2c2c6a88a138cce 0x246c3c94b6b802e 0x1a226a8cbe9185e) (w 0x2fe4439868b102e 0xd0418182311aa2 0x2dac0b88179067a 0x5c24f87d71426)) (q (w 0x35e06b8dab1616 0x32a23ebc91b0ccd 0x33fc0ca891b9576 0x2f6c30f8a138c92) (w 0x19a433186611ad6 0x379c4974b6b8ca2 0x3d448a4bdb90d6 0x2fe658585cc922b))) (q (q (w 0x24bc1928449185d 0x23242e84d5197d2 0x3756196812f1b1f 0x19143458a230ec9) (w 0x376407388269baf 0x127c11f8d830c3e 0x29fc654465d8cba 0x4b432e8cff032a)) (q (w 0x36ac32885950cb2 0x110c6ac86650fae 0x194433485a501ae 0x36dc324465d802e) (w 0x1944334865d08ba 0x2f6c6a8465d802e 0xcb409783ef1b56 0x74c15a833a8faf)))) (q (q (q (w 0x5c6ec8b80904f 0x21ac6ac8dab1616 0x19743eb849f10e6 0x8c45c84a7f81ae) (w 0x66c5c0c341067a 0x110c2ca8a7f1723 0x29fe06b865d0fae 0x19743eb84491bad)) (q (w 0x1862654ca7f01ae 0x2c842248753083e 0x107c0bc8612883f 0x46c07380a90132) (w 0x210c15982c903d2 0x8c41948915055a 0xcb4097833d0682 0x32a40cd87d70886))) (q (q (w 0x26606b865d14fe 0x1d9c3af8d6b0c69 0x127c43980a71abe 0x26345b58bdb108a) (w 0x361c04c80d70886 0x29e196812f002e 0xd0419e82770651 0x2f6c50f80a70336)) (q (w 0x35c221898d16d6 0x45a053c0170132 0x21e401e88391366 0x15b40f484ed0866) (w 0x127c6ec8827178a 0x21ac11f832d025e 0x2dac2cc84ff0b2a 0x26406b8443131a))))) (q (q (q (q (w 0x2f6c5c880a7002e 0x5c4c6859516d6 0x29e04c80d70886 0x2daa159c4491b45) (w 0x29c159849f130a 0x107e00b80d70132 0x14a42e685870b81 0x1de435a8489185e)) (q (w 0x24bc1a0830304f2 0x33fc0cd884517d2 0x161c22489728b0f 0x26406b82b3083e) (w 0x5c3634099814e 0x21ac4d18bc4814f 0x2cb451e8a0681af 0x356406b81c5104e))) (q (q (w 0xace04c823f014e 0x25fc1428bdf1425 0x127c3288669130a 0xca4156897e883f) (w 0xcf413c82771bce 0xacc20f819b0682 0x26400b823f10d6 0x161e01581ee8567)) (q (w 0x3564309cb0b1b29 0x1282159c0990566 0x12860e281c304f2 0x19764bf8c031789) (w 0x5c11f841f014d 0x1eec3bb40a78132 0xc94617841f8d62 0x35ac31e46c7925e)))) (q (q (q (w 0x25ec3c4878f0f0e 0x1b1c4bf47d7908a 0x2fa41a0827917b6 0x341a363c191047e) (w 0x8fc4bf8291083e 0x1b1c3eb441f908a 0x29c15988450132 0x26415987d68d8f)) (q (w 0xd04118841e8faf 0x66c250819b067a 0xacc36380a70fae 0x314c58b42b38132) (w 0xcf220fc7990f22 0x12844bf865d055a 0xacc36387d70336 0x26604c823f014e))) (q (q (w 0x1d8a053c2790d59 0x89e113857b08fa 0xace49c87af0cf9 0x65412e88cd0c3d) (w 0x198c18e833d0676 0x4bc04c8a3b0cc2 0x128600b8669065a 0x123425282a70b7d)) (q (w 0x198c29484a10c92 0x4bc51d86610b42 0x5c3348099065a 0x365a00bc0170cce) (w 0x145451d8487044e 0x1734196812f0132 0x4bc04c8a3b090e 0x26400b893b065a))))))) (q (q (q (q (q (q (w 0x377a00bc32d025e 0x2be435642278e56 0xcf41a083190636 0x1a2a153c51510d6) (w 0x5e46e782a70a2a 0x5e04c801702e2 0x5c2c2893b1aed 0x3754196812f0132)) (q (w 0x77c10084f2802f 0xc6418d80a68133 0x1454340833d0682 0xa9e6308524814f) (w 0x262250c5730eed 0x112c331465d8aa2 0x1b1e2bf86828d5b 0x19223ebc44b0ca1))) (q (q (w 0x1eec3c748cd8896 0x1236246881692e7 0x183608c860d0079 0x2b4059838f007d) (w 0xe561018394807f 0x33f240bc23b19c5 0x8fc30b49858b6a 0x9a609982688c2f)) (q (w 0x2512347c2790d1d 0x16d453449458b6a 0x284e2db8c8c9367 0x1b1251ec49b1571) (w 0x16dc6d346c589ba 0x266e1ab899a94d3 0x162a53fc0cb16dd 0x71435f458b8aea)))) (q (q (q (w 0x23762ed88dc8d7f 0x2afa140c5a90501 0x63c6944ab9831e 0x2ee0c080ba957f) (w 0x29a58bc18119e9 0x16dc58340a78336 0x2cb624d8d4a960f 0x30fa4d1c86b1345)) (q (w 0x17242c44b6b838a 0x2dbe4358d5a8b13 0x155220fc573083d 0x29925c8c4cb0b66) (w 0x160c1404a658bae 0x2c0e2bf8b028503 0x254a2efc5df1171 0x16d45b548b982f2))) (q (q (w 0x1e241e8841e92a7 0x8bc2a543d18f36 0x2a660938a98883f 0x30ba5b5c5750c89) (w 0x14a43b64bdb8aea 0x5c6bb88509807 0x190c69e8664987f 0x191c69e866898a7)) (q (w 0x314c6bb85cd0b3e 0x5c461f81a1033e 0x169449d86fe987f 0x17f4629c5cd0eea) (w 0x310261fc017187e 0xcd40b64c6184ce 0x67c6c78b6b00ea 0xcd60b88c3f0342))))) (q (q (q (q (w 0x1bfa61fc01710a1 0x3402646c7570f5e 0x314c61f4ca980f2 0x283432d4c3f802e) (w 0x36f2629c63700ea 0x18dc03a8c530fda 0x24ec37f8171065a 0x314e336867e8fdb)) (q (w 0x1fb40cd81950cb6 0x15ec3b8893b0dfe 0x15523f6c017187e 0x288c3b14c3f869e) (w 0x365c0d0857b0c86 0x288e3f68d8f0332 0x220a476c07511d9 0x19b430f4ce39276))) (q (q (w 0x33f63f180750c42 0x33f433089230d09 0x99c31f4ce399c6 0x25024d4c2091352) (w 0x5c449d8ce31836 0x288c0d0819907de 0xcd619a87ed0b36 0x1fb631a817b0cb1)) (q (w 0x18ba4a0c17b0c41 0x260c3ba4a2391e2 0x1a1a4c1c7730ee2 0xc646174c1b82e6) (w 0xc643c94ce38636 0x5cc49c4cfd8636 0x352e20884c09a53 0x25026a8c3230671)))) (q (q (q (w 0xcf249ec93d02e6 0x3ac61a4941866a 0x1dd26accbb50cb6 0x189e00b87710c4e) (w 0x341c003800d0ffd 0x161418c8af9039e 0x17b23ffc23110d6 0x4460645ed838a)) (q (w 0x2be61948bc5000e 0xf043528093015d 0x2c4dc8b851232 0xe544358cef0026) (w 0x1654228859b0b26 0x25fc2c981e909da 0x2be415682b51086 0x21ac11f8627140e))) (q (q (w 0x17b419e87ff0462 0x189e51183350682 0x340248cc36d0eb9 0x24ec6e349b987d6) (w 0x19742e84a238c4e 0x19763ec81f9058e 0x19745ed83231761 0x250449d82311446)) (q (w 0xfbc313465d8c4e 0xcd619a83410cba 0x2d52313c2391855 0x1c00680110366) (w 0x18ba32ecc47039e 0x2c2c3174941890e 0x2be622486fe9447 0x16dc10c8c631695)))))) (q (q (q (q (q (w 0x250451d8a229763 0x7944298b889283 0x135c30e833c97b7 0x18da677c2711892) (w 0x30c25c7c7f7171e 0xfbc6e34d5b8116 0x357e4a0893b0fb2 0x31240f28551058d)) (q (w 0x26c1388d5f0ba2 0x1dd24a0c3351282 0x2f6c6af4d6b8892 0xcd619a809b1282) (w 0x2cf2404c3251011 0x33bc0f2833f1786 0x2cf660d86629283 0x306e3cc859f0f39))) (q (q (w 0x3292677c1730cfd 0x34ca263c561098e 0xfd45294ca58646 0x34ce23d875c94a7) (w 0x35926afcb770c55 0x9b419d4d65838a 0x5cc3444d83864a 0x1fc3f14d878cca)) (q (w 0x36561388b889b1f 0xf8a6cbc0e71641 0xd2c007834d011e 0x211c4bf4da38012) (w 0x1c0c2d8875c908f 0x2be657c870a9b4f 0x36ae37f85af0ed9 0xbea6dbc2790671)))) (q (q (q (w 0x312c6dec2c70496 0xa641468b389b8f 0x373e0f282c71712 0x30aa689c0811a25) (w 0x8b401f4dd5836a 0x52c058403f84ae 0x28ec243414b816a 0x375e49d878b0b9a)) (q (w 0x1c62618c0831861 0x1a6c37e4dd98f76 0x15cc69985889bbb 0x25cc6ee830b0b9a) (w 0x375c5148dd9030a 0x1c6a2c4c449066a 0x2a14180485590aa 0xbf414c81b492e7))) (q (q (w 0xa6c6974a8585fe 0x1a5c2d886a09a67 0x3640c781109baf 0x37762d887129bb3) (w 0x55a174c28505d1 0x377437a4de1831e 0x26b60c289ac9bbb 0x1c626f1c1850e21)) (q (w 0x22540884de9830a 0x61434c4895822a 0x37b60c28ddc9bd7 0xb9a6f7c039015d) (w 0x16d44774df18d52 0x37ce157815e91df 0x27ac2c4825f0ec9 0x37d649d878a8b13))))) (q (q (q (q (w 0x29d26fbc43302bd 0x29843d04a7580b6 0x37e60eb825494c3 0x2622541ca831509) (w 0xe2408b40d381a6 0x2d643884989870a 0x16402885e8950b 0x26264c4883e96b3)) (q (w 0x302a6fdc0d10831 0x6145a74c0b819e 0x37fe14e82c89bfb 0xb92700c1850e2d) (w 0x78c68d48cb9196 0x38160be86569c07 0x381e61688070019 0x38261a5834d07b5))) (q (q (w 0x170229bc2650a6d 0x375263cc20718f2 0x1ba6eac1b9037e 0x1edc3764e0b8466) (w 0x2ab2706c6df0c52 0x1cec1b34aad842e 0xa144b54e0f8ef6 0xd3c0098ade92d7)) (q (w 0x144c3454e1186a2 0x1e72289c7950f46 0xe9a709c5db0ba6 0x319439143a78766) (w 0x1c7433a87130e36 0x174c2ea879a98cb 0x385e2e783351c2b 0x38660c081770c41)))) (q (q (q (w 0x1d7270dc0770c8d 0x332c32d4e1d8ae6 0x378c3a3437586ea 0x1db40c2871a9997) (w 0x387e0c287129bc7 0x194a710c1770cf9 0x1922711c67502e6 0x5f43874e2582fa)) (q (w 0xd6c1ae84929c4f 0x38a600085d08927 0x330a715ce1f0ead 0x16043704e2d9576) (w 0x38c620184c09c5f 0x17662ea85d90e39 0xd02719c1991a99 0x6046574e3591be))) (q (q (w 0x384e70987a29c6f 0x1dba712c1771c49 0xf9c3b04c039806 0x32bc31b4e398e8a) (w 0x38bc3ae4e3b832a 0x100c0ce84c09c5f 0x38fe6b1809a9c7b 0x26b438a81770cfd)) (q (w 0x12862508780935b 0x39063a985db0e9d 0x33e2718c1a11c61 0x11c439b4cf9832a) (w 0x388e7128e229c87 0x391634681770e45 0x384a723c3f30b99 0x17542df4e139c2a))))))))) (q (q (q (q (q (q (q (q (w 0x392e273874f1c93 0x1ac2724c5291c91 0x2842726c2950416 0x393417e4a11946e) (w 0x79c5504e4d85fe 0x27563f389d49543 0x272c02b81310369 0x61437f4e4f987a)) (q (w 0x4c40dc4e518dea 0x1d34273850c9ca7 0x76c6ba450d8eaa 0x4c40da82fa9aeb) (w 0x284651b8a110fce 0x1dd2729c1331ca5 0x9a40064e559806 0x396608e816a9caf))) (q (q (w 0x17662ec8b2f0e45 0x2cbe3c481d50dd9 0x18aa675cdb119d5 0x185c5824db180ee) (w 0x5dc3404e5b8c5a 0x397e0c287729cbb 0x18a2730c1850dc5 0x15c61e4e63926e)) (q (w 0x1f741644e659396 0x15dc2be879e9ccf 0x1bbc2b886f08aef 0x32b463845778aee) (w 0x39a61008bc2995b 0xb140db802104b5 0x846434e6b8532 0x17d664485f4990f)))) (q (q (q (w 0x26a644c5d70f41 0xd4461f4e6d84ae 0x39be2e4843c987f 0x156a738c2911a0d) (w 0x335436b4e679cce 0x26de24189b699ab 0xf82739c0ed087d 0x102c21e4e7592f2)) (q (w 0x39e6664816c9cef 0xb7273dc39b136d 0x2c4273ec6a70ace 0x25d65d689750006) (w 0xe5a588c36d0881 0x2a1a00dc0250036 0x8c0f84a87996e 0x195c33686fa975b))) (q (q (w 0x12cc2ca4e7f8cf6 0x3a0e1cd86ea9d03 0x33160b487af1989 0x1ad2311c62319e5) (w 0x1bb2679c4890baa 0x17543b0868713ba 0x1a344f186689d0b 0x6640b88e850ece)) (q (w 0x17543d04e85833e 0x315662a87609d0f 0x1a22153c219054d 0x10cc2b64e89957e) (w 0x17c0ac4e8b856e 0x1dc0bd816c9d1b 0x3a461cd83c89d1f 0x142c09c84a30979))))) (q (q (q (q (w 0x128e24d873d0efe 0x974749cb890135 0x19944f187629d2b 0x13046a6845b0d12) (w 0x126c39e877f0946 0x9741338e928947 0x31d456c86d09d27 0x1cf419d8b8919fa)) (q (w 0x5b274bc5830dde 0x19b43844e9980e2 0x1bbc39e877f1b9e 0x1b4274dc72b0b06) (w 0x19940758e9b19ea 0x1bbc2cd81a10c86 0x3a6e25181710b06 0x3a7634483170f41))) (q (q (w 0x3a7e1998a8f1d29 0x1a2474d871f1d3a 0x160c37785c90e7a 0x1cac25181710f32) (w 0x8a46098c329d37 0x1bbc74c884a9827 0x304c5c44c338b06 0x1bbc39e88331866)) (q (w 0x2c5c3684c138b06 0x199432180eb1826 0x6640c981970e3e 0x1cac25181711d36) (w 0x166427c87b68947 0x190c3da866508b6 0x1ede25187510f32 0x1edc0ce87b50cc9)))) (q (q (q (w 0x2c5e251875102e2 0x2c840738e8b0229 0x1ed4332845b1a3e 0x304e58b84a30ea2) (w 0x3d45e282690bfd 0x296409481d10f26 0x25f42618b85048e 0x116c4c68abf1522)) (q (w 0x5dc33286891ac2 0x1cf43bf8c1302fa 0x1d4403f85830dde 0x2c5c3cc82650946) (w 0x190c0c087b6962f 0x2ef42ca47b7962e 0x1c244eb87a0962f 0x2e24163825d051a))) (q (q (w 0x1edc04d81e50e7a 0xde2609c5830dde 0x35d422b8ae30052 0x20ac5aa4c33931a) (w 0x212c6438e6b00aa 0xb1c5e28229046a 0x20ae0f28ae31712 0x1cf46098c330f26)) (q (w 0x26c25185830dde 0x9bc3c94c138f6e 0x116c4c68b89162e 0x5f40c086650c86) (w 0x1edc04d81e51826 0x1ede2c186ef0e7a 0x2e240738e8f1665 0x160c377873d15c6)))))) (q (q (q (q (q (w 0x3a4c0e98e969827 0x1bbc3cc873d012a 0x33a2745c1c50b06 0xd04421825d03a2) (w 0x3a2c32181a1067a 0x199460986d100fe 0x160c377871f0b36 0x304e25187510f6e)) (q (w 0xcf41a082310f25 0x3272745c1a112ba 0x190c7498b1f09f2 0x1edc38f8c131d16) (w 0x160c37785c90e7a 0x1cac25187510f32 0x1ede26884f68947 0x304e0f483771476))) (q (q (w 0x69a745c4a31aed 0x1e820d3c0b100ca 0x3a4e745877108f6 0xfd40c185c9094e) (w 0x1d8c74587710f32 0x86c2684e978c86 0xb1c07b8add16aa 0x26c0f2884b15c6)) (q (w 0x1bbc39e875100fe 0x2f1274dc72b0b06 0x212c10b8e9d962e 0xf7c1ee800109da) (w 0x172c3084ea18b32 0x14ac304846c8c23 0xf943d085350a52 0x166427c86111d42)))) (q (q (q (w 0x1e6474585cb0efa 0x17fc7498043078e 0x1d8c2c186ef0c02 0x111474b872b086a) (w 0x1dc42238d771782 0x379a021c4431d16 0x1c7c344892f12ba 0x1dfc0b8818502f2)) (q (w 0x160c3778e8b0ee2 0x10c74d444782da 0x10dc74b844700e2 0x2bba021ce8b1782) (w 0x1c2449c8689031e 0x5c38f818510da 0x172407a8ae30da2 0x3a2c3b885830dde))) (q (q (w 0x111c4098642888f 0x10c07a8ae30da2 0x1bbc5e084370e56 0x110c74587710b06) (w 0x111e03f83ca8087 0x1cac0f28dcf1d39 0xcf40b884968a57 0x1dfc5c48b330c3a)) (q (w 0x172400b809b0e7a 0x1bbc38f8e8b0ee2 0x1806221872b0b06 0x26c39e877f0a55) (w 0x3a2c3b885c9002e 0x18042c186ef0e3e 0x1d8a295c7991aee 0x14ac0c2804314c2))))) (q (q (q (q (w 0x1342021ce8b0ee2 0x14ae1ee84f70a36 0x1806001800b01f1 0x17320d3c1a70169) (w 0x10c5c646098086 0x33fc13c87928c23 0x41608280dd015a 0x4cc58586110f31)) (q (w 0x1844053813a8c23 0x190c332871f0192 0x127c67840a78d12 0x2f846e684290d12) (w 0x2843c980dd0646 0x1a24032834104f2 0x1e4c13c869e8c23 0x4140ab83250646))) (q (q (w 0x5ba082c6890c22 0x3745264611825a 0xd0404b82790f26 0x1a24053810519fe) (w 0x60c0bc86650c86 0x61438f817102fe 0x2c2c5c68798814f 0x3743c982791636)) (q (w 0x34b2082c9f10086 0x4140888157006e 0x36dc3c9410593e2 0x1b4606e814f0d3f) (w 0xdc0508d510f25 0x27c408286d10222 0x60c0bc86430d12 0x29c0c2871f02e2)))) (q (q (q (w 0xdc5f487928143 0x37434f41058222 0x1a2467f8105028e 0x5c40c181790c86) (w 0x28405381850e3e 0x2840bf86648143 0x12f47188a908143 0x4160528160814f)) (q (w 0x18220a3c07f02dd 0x176c304469f91e2 0x2244478879f0f32 0x1dc44f08171014e) (w 0x29e3bf873d0142 0x190a2edc5990669 0x361c33280a702f6 0x9e467e8bf8814f))) (q (q (w 0x1a240ba86431d0e 0xd0419e87990086 0x1754304468982e2 0x1a2428a8b0b0f42) (w 0x1c7a053c799014e 0x182632180a70302 0x29c38f81771d11 0x1dc43bf86090e7a)) (q (w 0x2c60840a18142 0x2840be86648c13 0xf32050c0a70e3e 0x104426140a780fe) (w 0xf6412c4643833a 0x14aa332c1db1aea 0x1f12295c24d0496 0x102c4c2468983c6))))))) (q (q (q (q (q (q (w 0x1c2604581b68da3 0x324180471f80e6 0x5ec329473d8532 0x1dfe64380f88efb) (w 0xf2a3cfcab507c5 0x16dc54447a187d6 0x1b462af86d09027 0x1c524f8c1e509ed)) (q (w 0x16a42e64a4d825e 0x2d9c6c482a694c3 0x2da544c49b0b9e 0x247a11bc231046e) (w 0x12c42cc491f8906 0x278e4f18662956b 0x36ea577c3b30751 0x1c5734b1b8b6e))) (q (q (w 0x33643b64ae7801a 0x1f3c36c4b338c6e 0x103c2218e6e971b 0x2fe60be87b49783) (w 0x5221fca85087d 0x1c52542c00f0026 0x1732608c01902fa 0x364404d4cd98bb2)) (q (w 0xacc66286fc99fb 0x14741d880fc998b 0x35462d585cc9a5b 0x1d2a5b2cb650f1d) (w 0x1f2c3aa4d8792f6 0x126c7208ba50e8a 0x5160a287449b13 0xe0e4c7838309e1)))) (q (q (q (w 0x34ba6dbc49b0289 0x277436f4dbb8262 0x155c0ed800c93bb 0x2a2402a8a13117a) (w 0x126c2658a8b03ee 0x17543aa4a138432 0x36fc6e6c5cd1513 0x126c3a7857b0936)) (q (w 0x379e22b85049b9f 0x373e24d8dcf0ea1 0x6b2718ca890e9d 0x30b412c41ad841e) (w 0x3a2613c8d489c83 0x1a747448a050c65 0x126c3a286fb025a 0xcf41918e7e940b))) (q (q (w 0x362424d85671d02 0x6644f64e8b9b9e 0x3a2c5028e7f13db 0x1a72502c49b0202) (w 0x159c1a08e350462 0x347c22d819f12e2 0x281432b4e7f8936 0x373c6c4849b1cfe)) (q (w 0x17646df8d86940b 0x139a73fc49b140a 0x170410385271062 0x157c3aa830b05ce) (w 0x1d1437d812d1b7e 0x281438885d91b9e 0x195a2e0ce7f0936 0x36242e08d1f13de))))) (q (q (q (q (w 0x1c443a286fb025a 0x361a2e0c49b140a 0x1d3c6db8a890936 0x3ac32b4a058936) (w 0x2a26221845b137e 0x139e2738c790a19 0x180407c80c913a9 0x15346378c930592)) (q (w 0x1b7a286c5cf0d7a 0x36dc2868755199a 0x115c5278a890ea2 0x28142cc859308b6) (w 0x126c3a2874f0e4a 0x1762286c5c11b12 0x140434e85cd16a6 0x14342e089b30966))) (q (q (w 0x17624eac49b1b12 0x17341008a058682 0x115c25989d50a0a 0x110c73b8d890a1a) (w 0x362422d865701d6 0x13ac52249d58936 0x15fc2c1874b0dbe 0x1d542ea84e6949f)) (q (w 0x132c6c344e78e9e 0x15343aa85d509ce 0x173c4ea85950abe 0x293c2628d890e9e) (w 0x139e24d85c10a1a 0x21c62e7845110e1 0x1b7c48980d30831 0x16542b28755199a)))) (q (q (q (w 0x1d3c6db84e710e2 0x14342e08d890936 0x16a46e6874e89cf 0x1d1427387510af6) (w 0x173c5a844e78936 0xa6c4a482d28a1b 0x16a621c816885a7 0x1562438c72b0b99)) (q (w 0x25262e782b5055a 0x173c62f8dc70675 0x73418c89d598a2 0x21ac41e85cc949f) (w 0x2c942e64a898b46 0x2a24592c2c1035e 0x168c24485d50b9e 0x17545924a898546))) (q (q (w 0x2c9615185a30912 0x13644c786a710e1 0x2c941af84dd06ca 0x311c0e785d50b46) (w 0x19221afc4890546 0x6840cf86210746 0x324c04d436582e2 0x33a4604809a931f)) (q (w 0x12740cf88f296a3 0x333618e8cf898f3 0x33e61668a670b31 0x2f826c3c5b51395) (w 0x5226c4c0670822 0x3dc08841498922 0x186c3074035806a 0x1cec392872d0e52)))))) (q (q (q (q (q (w 0x160c375461b8026 0x7140e4827a9b6f 0xc6c1368b4a9b7f 0x941bc4b4b8416) (w 0x116c6648b209b8f 0x373e00084609b9b 0x26a2d0c5a111c9 0x67c0004e779736)) (q (w 0xa542ab88a69cff 0x8d45d845578b6a 0x2eb412a48a78472 0x8c0f94bad84ae) (w 0x38f622c8e3c9d17 0x2492749c1e700e5 0x274c17d492585ae 0x86426649d385fa))) (q (q (w 0xc7c5a14e9785f6 0x383436c4e9b8642 0x9244d48a569c1b 0x175c4b14e9d848e) (w 0x3a862ec84a892c7 0x2342751c32d19b1 0xf7c1f08ea5870a 0x190454e86ce9d4f)) (q (w 0x1b3e2ec807700fe 0xf8425f8ea50981 0x1b3c3a784e707be 0x2442367c0710ef6) (w 0x198c0cc817119c2 0x17641f286cf033e 0x1cec6a68e128d9f 0x2cf45064ea58ef6)))) (q (q (q (w 0x384c59ec45b0cc6 0x3aa624d84c11d4a 0x278e34389e30ec1 0x31e415a8e351649) (w 0x278c68f897108b6 0x1e742ec877b0b9e 0xf943678ea91c26 0x278c59e84c093c7)) (q (w 0x278e70983e50d9e 0x33fc4d58abb0911 0x3ac7474b258bb2 0x1b3c754874f167b) (w 0x278c1f28b250c82 0x31e471a8a88964b 0x2c943318be908b6 0x384c4f18d4d0f3a))) (q (q (w 0x3aa42ec877b0e76 0x1762367c3e50d9e 0x1b3c3b748f391e6 0x278e26581f68d9f) (w 0x2a262da87db0e0d 0x75c592c77b18e1 0x3aa617682c89d1f 0x23bc60d8daf0b99)) (q (w 0xc6c11585d91d52 0xf4260dc1e51d1e 0x82c17c828516de 0x2a0c6c385b7164a) (w 0x7940f181d70e76 0x2dbc70943d19836 0x4cc153879117e2 0x1e2406782f70c06))))) (q (q (q (q (w 0x133c3cc81e307a2 0xa9e60d8c3d03ca 0xbde09881330c05 0x31c4164820b054d) (w 0x322a153c1d70ef6 0xa9c16643d198b2 0x2a0e7098334854f 0x2f0c12d80810505)) (q (w 0x384c130871c964b 0x2d14573825d0632 0xc0c3bd873b117a 0x180c17b80510d0e) (w 0xc0416381d703c6 0xcca5f8c2a70e7a 0x19042ec871d0302 0x39ac040825d1672))) (q (q (w 0xa34162825b04aa 0x1dec39d830317e2 0x39aa5f8c2a70e7a 0xbfc162825b00a2) (w 0xa9c39d8bf105f6 0x306e0c0895497e3 0x384c19a8dad19b1 0x2fc42e7859d0b6a)) (q (w 0x283c266891297e3 0x85c10c8a4503ca 0xc644318ae698b3 0x82c3bd873b19b2) (w 0x31643cc85a71b5a 0x2fc410c8791054e 0x9441268b8a90c7 0x9365f8873b10c6)))) (q (q (q (w 0x1cec10b8251182d 0x2ce466c4863854e 0x9641638299051a 0x169c6d6873b0ef6) (w 0x1e441538c590f32 0x218e5f888630432 0x78c30183d119b1 0x36b410b824d10c6)) (q (w 0xa9c62c87990b4e 0x9365f882190f22 0x31bc62c873d0c05 0x1e622d3c2a70b6a) (w 0x218e3c885a71406 0x16dc39e8c870c05 0x218a39ec2a70432 0x1e642bd873d0bb2))) (q (q (w 0xad424445a78b4e 0xb1c0eb8c0907a2 0xa9c39d8add0c06 0x94a1e8c24d18a2) (w 0x312c59c8c5f05d6 0x9c01082c7051a 0x1cec62883d1000a 0xf462d382a70ef6)) (q (w 0x190438e818102d9 0x95403880811672 0x2c3bd873b04b6 0xf4415380e7042e) (w 0x25522d3c2c7051a 0x3a6c3a786411c32 0x93c045808105f2 0x85c073877b00a2)))))))) (q (q (q (q (q (q (q (w 0x75c15382c507a2 0xf4239ec71d0b4e 0x1a1a39ec73d10b6 0x8c42448c6b04c2) (w 0x85c181873d04ba 0x17642d381d707a2 0x167466c42618e3a 0x98461e82fb1b5e)) (q (w 0xa9c16283d1042e 0x1d3a130c5a703ca 0x19040b3807716b2 0xcf413a811d02e2) (w 0x1b1418c833b05f2 0x9846288c090912 0x169c16281e503ae 0x9341e88003042e))) (q (q (w 0x16e40b3c2a701ce 0xa9e710871284c3 0xffc0448ea71a49 0x126c1ff84bf0936) (w 0xffc24d84be87a3 0x349422c88d10b4f 0x1cf64788cd88d8b 0x266c22d8a271aee)) (q (w 0x10441df83ff0d8a 0x216e24d8d411a4a 0x218e1f985d90c5d 0x266e39081770d15) (w 0x2d664cd857519b1 0x15d449d86a90489 0x26c66c845b0936 0x97442d886307e6)))) (q (q (q (w 0xf440388d2508b6 0x1b141ff849b07be 0x188c18c897087a3 0x17342ce85e507bf) (w 0x116c7098335103a 0xf4413c82771a4a 0x1c1a1e8c49b1572 0x2212311c761025a)) (q (w 0x1ffc1a046a98b96 0x113473946c5867a 0x218e67585cc90b7 0x714442c3910a09) (w 0x2c25f8c0d70b26 0xe2e1b3803b0716 0x305e1d2821b0a49 0x57a4fcc0c913f1))) (q (q (w 0x64c47b4dad884e 0x95c0fc87c491ef 0x2c8404d4daf8432 0x33460678cd09c43) (w 0x9942ce8e5912e5 0x13ee27d8cbe92e7 0x2082c0ab0209 0x66c05b4cbf8936)) (q (w 0x396668f80f88337 0x39c362817102d9 0x39a464e4e6b80e2 0x39a6162828d0536) (w 0x14141ae839101dd 0x3be146829b193a 0xa3414d86b11056 0x22c734886b001e))))) (q (q (q (q (w 0x39a62ec8a029057 0x5f43968d1f0c95 0x39ac0b686991bd6 0x1c414c81b701ce) (w 0xa640db83591906 0x39a673486249ce7 0x1a82747cc811b9d 0x2d362ff88f1169a)) (q (w 0x2d3274dc00101f1 0xa1474785950abe 0x17ec2bf835906aa 0xb140db88530536) (w 0x39047344b4d8532 0x17ec2bf8b4d16f2 0xb1414685cf10a6 0x134c14d85ff0372))) (q (q (w 0x39cc14c81b7069a 0x17fe2cd80f889a7 0x1a8c00b85d70e85 0x6dc40f8cd90bfe) (w 0xbd412d4b4d8532 0x39cc1628b4d0ba2 0x214c23f42f589a6 0xb1447882f50afe)) (q (w 0xbd614c81b70536 0x50404c85d9044d 0x36147208c8709a2 0xb14146829b0f8a) (w 0x89e43582f5180e 0x11fe2e788771a59 0x1734021c57b0085 0x17645a6c8f109a7)))) (q (q (q (w 0x15ec2514e418536 0x128e14d88f119b2 0xea428084cf147d 0x320c42e83610d62) (w 0x1b140cc8e81026a 0x126c43582990946 0x128e146829b193a 0x323c2ea83a30cd1)) (q (w 0x315662a8686899f 0x2c7440c84cf0f3a 0x5c40cc81a10136 0x336424d86c509ce) (w 0x128c26884f70e56 0xa6c4788c9d09f2 0xa407b82c5051a 0x197a251c22705ea))) (q (q (w 0xd02267c76b02fe 0x304432d481998da 0xdd440c80198032 0x167c48e481982e2) (w 0x1dac09f865e923b 0x24743ab4c118eba 0x128c4788862923b 0x2472647c29b0e56)) (q (w 0x1d8e3b187670af6 0x4746348b691391 0x173c61a812f02d2 0x2332097c29b19d6) (w 0x5a408e8c69024a 0x23c43b1812f1412 0x20642e780e70536 0x33ac07b809b10d6)))))) (q (q (q (q (q (w 0x14042688c470426 0x128c64784f709ea 0xb14146829b044e 0x2fb2097c2f50052) (w 0x13dc438422784ca 0x17644788a3b09a2 0xbd4014812f0947 0x1db23b1c29b058a)) (q (w 0x94a48ec7711406 0x2142501cb391932 0x33ac28080170e56 0x16145388d07193a) (w 0x18da428c28d0536 0x1ab44c04b6999ea 0x32242f086630ec2 0x21446368b69002e))) (q (q (w 0x206414d80e70136 0x1d8c4358a0301ee 0xb1417a8009180e 0x17423b1c299051a) (w 0x2146097833b05de 0x1e7432388f90ea9 0x3bc52087b6986b 0x66409a85ed000e)) (q (w 0xa6c42887ff067a 0xa4162828d0532 0x1d8e3b1886b05ea 0x2a444f081971acd) (w 0xa416284a28f6f 0xa6c17a8763025e 0xbd652880f8825f 0x1a0c31e83170175)))) (q (q (q (w 0x25ec2ec87190f1e 0x4846fb8c828177 0xf8425c886e8947 0x1ffe67580168ec7) (w 0x3362356c6ad0edd 0xe4c23048518086 0x16642c982050856 0x23c46d98cd890df)) (q (w 0x85c162825a93c3 0x20ae097882b025e 0xcf47204c898136 0x1fc0b54c8f82e2) (w 0x2c8425287469933 0x11d409085950886 0x33ac6478c8901ce 0x42c21680e29acf))) (q (q (w 0x128c0af815d0b2a 0x2782085c28d0532 0x1404100833b1642 0x32746478c8901ce) (w 0x215a251c29b051a 0x215e64c8ce11492 0x21cc42b8e4b0ea9 0x13dc53385950abe)) (q (w 0x42a42bc4d1090e 0x3bc42b813300c6 0xa6c6b384a30d62 0x21ac09782c5051a) (w 0x592031cc8f1912 0xe5419d81a7163a 0x28ec35880011aae 0x8fc43580e70a02))))) (q (q (q (q (w 0x2c405d410b8b6e 0x3bc10082030676 0x148c47884050216 0x47402880590096) (w 0x16dc10e8a3905fe 0xa6c64e8ceb00c6 0x32240978003051a 0x1ae472c4063991e)) (q (w 0x19ec09287448177 0x42e07381691642 0x5963ce82650e45 0x42e647810b1911) (w 0x10cc49381331429 0x165464181210216 0xa3414c829b0176 0x18e031812f0006))) (q (q (w 0x1dbc34388b90ec1 0x2ec5478cb28177 0x33ac18180e7135a 0x2c8205dcc8900c6) (w 0x1ffc362874702e2 0x2ee64480e70176 0x29243888db31251 0x486590874e8217)) (q (w 0x1d143a3847b0215 0x23c40908b210eaa 0x42c71488188217 0xc746348c9d0a02) (w 0x21ac073828d0176 0x18c17582ed05de 0x18e14d8c89047e 0x4bc00185ff1c81)))) (q (q (q (w 0x3a32031c0630532 0x5c44d68b270266 0x42e70087688177 0x1dd43b58ad712f5) (w 0x20cc675809b002e 0xbbc18d8d070d7e 0x39ac50180630b0a 0xb14097800f10d6)) (q (w 0x486146829b0532 0x395443985bf0ee9 0x28ec47880170abe 0x39fc675809b0b2a) (w 0x3e4497859b0212 0xc14d86c50242 0x3c4358e6b1406 0xa6414682c5025e))) (q (q (w 0x4ce4bd876a8243 0x21420d3c3bd07b9 0x28ec14d84870242 0x10c2438cd88243) (w 0x4842738e9a85db 0xc03183c71056 0x2d32031c299025e 0x2c1a090c49b19d6)) (q (w 0x4be2e7821d1166 0x268a090c29b0241 0x32b21cac5f503ca 0xa3414d839510d6) (w 0x18c166439580c6 0x121e64a8b6e880b 0x18c14d840510d6 0xbb614d82ec8947))))))) (q (q (q (q (q (w 0x97463681b10135 0x13ac09782ed14e2 0xa6c0e881ef193a 0x70c0908003051a) (w 0xb341ca84a30396 0x121c166412180c6 0x1a8a176c0630536 0x26c67581e9002e)) (q (w 0x18c52a8121059a 0x31440e182990536 0x400b8d588243 0xa6c090809b10ce) (w 0x1d4521412198a2 0x31b40fc8637059a 0xa3400b87691986 0x5c419d88670242))) (q (q (w 0x23ac3bb4395867a 0x1da41b58c4907ea 0x9c412684d70f02 0xe5404d89d504ea) (w 0x9744338121051a 0x5c4c1424d8676 0x1ddc263877886d7 0x341c6248c2b0ae2)) (q (w 0x1ac435a8793188e 0x37e21cac2850b9e 0xa3414d839504e2 0xe541b5809a872b) (w 0x93418182eb063a 0x93643381210536 0x9321b5c21918ed 0xb02090c1210946)))) (q (q (q (w 0x702126ca4f03ae 0x30e410e8a7f18c6 0x173c16088690632 0xe562c28afd049a) (w 0xd6c0378e990715 0x118430081a506aa 0x164c6e18565063a 0x77c0fc8c9d0b32)) (q (w 0x5c41ca81c503fa 0xb2407389c50d8a 0x173c410824d0002 0x484163858515fa) (w 0x18642ee8016872b 0x209453f86a3103e 0xb242e78821072a 0x1d5a243c121138a))) (q (q (w 0x1dd43b585730f96 0x77c04d80170ee6 0x121c18c88670582 0x173c4108395049a) (w 0x1a02126c121058e 0x1e4c181831d091a 0x20840e684d7128a 0x13743c281c70b9e)) (q (w 0x36f419d44878f02 0x177400b86c9090e 0x173c12687810ed2 0x3062090c3950242) (w 0x9c46ae424d8b9e 0x2e2c3de8222872b 0x9c40eb8bc304aa 0x3a6447044878b9e))))) (q (q (w 0x128e3978764891b 0x2aec5db8809185d 0x6442518666898f 0x48438584c702e2) (w 0x10742a082888947 0x169454c85c3017e 0xaec6c9830d08f6 0x1e8c3b284a30d16)) (q (w 0x2fe090870b10ce 0x5c41a082750fed 0x1ad458c8b3e8513 0x12246248ccf0ae6) (w 0xa2455d8809188e 0x107604d8171176e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,869295341987176495),(12,123158188458017),(13,8560262142083443318919),(14,900812294585450633),(26,6752269527285920596103),(29,7822338328240803946633),(31,3570137421548684402711922130141318),(33,1982583),(34,1040445325188653191),(35,12175328513094859710491),(41,102266796204086),(49,1121499123834839191),(57,932341341542989959),(76,1040455771018895529),(77,1425454),(80,133055806062625),(81,8966176068551893532811),(83,43435675926575),(93,67707963330605608711839777),(94,563014830714789947),(95,614085967559564187803350663265),(105,14161469587),(107,9187568546273501307060),(109,8117409665079062012051),(114,65289816489413132611166344),(119,9187514479438271504552),(120,4722929492202801815581),(125,12215058583),(126,9224435015574619799756),(129,15436529783),(130,66498631664601462463430801),(133,125909115338785),(135,100063879888922),(143,68916999808162835327156380),(144,1008928925031030967),(148,9187437903399454187670),(149,15571148995),(151,1058470172212813963),(153,1035951068188459104),(155,12483526811),(156,8412728724089973891266),(159,4722897960958096048153),(160,1026919682966642856),(161,1049461873043996824),(162,13825433678),(163,43433863626774),(164,68009641239055374371422353),(165,62871116281940435107168392),(166,1121530462668038296),(169,8154433764212744593544),(178,105561438167087),(179,102816619552880),(196,563003285641371677),(205,62871263855890825760309384),(211,7637875395503328444557),(214,1058442131310518414),(215,9224466536920633409704),(216,927820691297132582),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(231,107214464712872),(233,99517682008208),(236,792729753027199111),(245,819750800968704134),(246,1035927981531660455),(247,1035923583082487942),(248,1035927981128999046),(249,1035927981531652230),(250,6678442016945168629896),(251,8670987650768647307402),(264,508965587872505873),(271,837765199746654346),(272,1053937981860438154),(273,1053944578930204810),(274,1053944579064422538),(275,4612194984014522097711),(283,7674696810111240904840),(288,842269349196734606),(294,1099011914909606109),(303,136347697217627),(304,9261355524767161376880),(305,481920898216353809),(308,1004405532851937419),(319,105564995960976),(320,522480784800964663),(324,869290945819713569),(325,932341341543014539),(329,9224218816401206624403),(336,837769598330101906),(337,98967590600794),(338,1089973376486105234),(339,105563585986593),(340,8966135555946456694937),(341,1427417854162581457445396562946634865632149570),(345,85765866651670),(351,3758546994),(352,1026921332435419304),(360,75566829685807893840019594),(361,8966122025356365095050),(366,75566829870479118196637864),(372,806211407468380186),(374,9187505472239016763564),(378,616563056342643179739413627014),(379,842259452384034928),(391,5313238807310927921168),(392,927843780974084118),(393,534850549461091679044518412422),(394,824254950418817166),(407,73148240181321486027882666),(410,1117014766332076160),(417,7919394838),(425,6715051742027816812576),(431,9224299877345604731005),(433,71032620078056829302931594),(434,8301904116418536398876),(437,1062978719843836079),(439,864791745111449664),(442,123155504037921),(444,113263121064070),(445,1121529913650340019),(446,126457663250566),(448,8264573726324194402336),(449,8560329705973995913410),(453,37887399687702333822171507468845301900),(458,873804442864312489),(462,927784408554381371),(465,43432856985617),(467,128657693196491),(468,113263389532298),(469,128656552321162),(470,128656686538890),(471,8634098644228005576842),(474,1126029114627170474),(488,564568667629312570406059843729),(495,5071166969580030378195209380135065),(500,113259362132049),(503,16309379294),(505,1917051),(509,130306155225248),(510,70377133629499),(514,1121499123834839206),(518,463924642990972975),(520,8412728726838417309849),(521,96768164479022),(523,16242082003),(524,14228807826),(525,16242073746),(526,614076597019358042886370607137),(527,1067478468093370536),(536,465519862336850895076083253388),(543,69520835551155551428149270),(547,43985767284783),(551,15436013658),(558,85772108308513),(561,409870998947733521),(568,481935743771074586),(575,8670987650768848928940),(576,1007728),(578,1103507265045233832),(579,584375103278423987928513740969),(580,98967590600816),(581,6715317454403549790222),(582,8670757935847072595990),(585,15034196169),(586,15034196124),(587,508960090112655377),(588,14832705692),(592,136354878759031),(612,100616656593031),(614,15705358563),(615,1035951069798907937),(616,16242262243),(617,16241393786),(624,544997684231815247),(627,15101321294),(637,4464621029225151258671),(642,128108541313192),(643,136355079839911),(644,136355079848104),(645,75264044999737504878420162),(646,1004405533187612826),(648,914297801746956330),(649,74962034594961021429211162),(650,106115422724249),(661,599232802154984686535585423531),(663,15906717868),(664,15906472108),(666,563012083076890704),(667,4722875449008145834031),(668,136903694721205),(674,873798942822842502),(677,1026919682631098536),(683,1094498969231777973),(689,16711983320),(694,134706416484532),(695,136355885252788),(699,136355683680375),(707,1035937327380496551),(708,9150621010532305469537),(709,576527280541990937),(710,3691249690),(717,1121520015226888345),(720,68727396507755),(723,1013430876330262673),(724,65426512150554),(734,3691249678),(736,123710024925262),(748,1572993),(749,8560289168078717509760),(751,544971292731113504),(754,1523835),(755,8966122025356365111451),(756,8486502186836680622214),(757,14647165200672710262850),(758,136905439453353),(759,15089733908562725388294),(760,43434400669728),(761,869298094323646608),(762,8228090126223656927371),(763,8634112104443513790478),(764,136347495702621),(765,1035908187906162790),(766,136354475204704),(768,10201784459),(769,80273610948720),(770,1044962120431968425),(771,15052993570294320398402),(772,873795096478441611),(774,534850550014494001255939178630),(775,702641815480746012),(776,50031738667022),(777,1117025763931406464),(778,7969952794534623781000),(779,105562780344367),(780,1116972981198831736),(781,67707446835265300625145888),(782,69823878667341090608521391),(785,12483166235),(786,1053922586415644778),(787,9224439519174247030954),(791,136355683238010),(792,67103057766501668680491147),(796,584378731347335076905867608251),(797,1094503917571096749),(801,564568668108990981562980049041),(805,684627416971264024),(806,9187568541327712329888),(814,8523422696030631985320),(818,75264155671189248107995305),(821,100066028126240),(822,3959660569),(823,1040455772629557383),(827,100617259581454),(836,8670811988390866698375),(839,869293696008462448),(840,12953550881),(841,10470252679),(842,819735405792378934),(843,837749804301860922),(844,864771402066083904),(845,563003285842886688),(846,927840490828922958),(847,16241393778),(848,80273610948698),(849,1008886590141939808),(850,1013423729370775712),(851,1126034063570518228),(852,4612222008912633413674),(853,136905574064341),(854,123155503775833),(855,126455515504777),(856,1026919683100868776),(858,98967590600828),(860,134706416525492),(862,8966176093294126809288),(863,136905439895721),(864,136904768463029),(865,111611974123661),(866,1121502422638190752),(867,126454307151900),(869,8707921671312779993227),(870,1044962121035997319),(871,720646866396250193),(872,1094477526070108243),(873,8670969628123868012742),(900,62569069307998209462886534),(911,512565815771121345115649622159),(917,16242229367),(919,50031738748953),(921,12483518599),(926,16241918070),(932,10469466139),(940,8670987650767372263578),(945,67103389807893894464143502),(958,864774695634083857),(959,6752296554381175873682),(965,136355684073591),(975,8634076139426088599690),(976,508950193299922958),(978,8264925050529462878257),(979,837769598330101899),(980,1026942225639678146),(981,999912930287362190),(982,26391433527313),(983,50031738748950),(984,9150422796067836272662),(985,1094503917638443206),(986,43433863675929),(987,616563056637872153013479776401),(988,70376663769147),(989,70376932450407),(990,137454793089219),(991,9150625517433353994438),(992,564567761303963822196887404686),(993,8412670175645416308881),(994,1058448728514674830),(995,100617059221639),(996,100617059246215),(997,70377133752411),(998,4722929486155487862816),(999,50031738937376),(1000,436899195996561463),(1001,128649974784093),(1002,12282380311),(1003,837753100084912186),(1004,16644882551),(1005,50031738748942),(1006,14564352151),(1007,16644489335),(1008,136354878374007),(1009,481917598943272974),(1010,4462605538907061055616509398958228),(1011,8965991420966902775942),(1012,109962371203209),(1013,30238717452302),(1014,83572548124705),(1015,1044962122311065775),(1016,8302034746649273958553),(1017,71335294344913888814252206),(1018,1597563),(1020,707150362641645626),(1021,80273610948732),(1022,869296994744795292),(1023,1008912431684788271),(1024,16644014199),(1025,73753441132048326315131060),(1026,105565331054656),(1027,792729753295634571),(1028,869290946961080477),(1029,12214829175),(1030,1040432131183337622),(1031,1117015865104736310),(1032,1121529912374952103),(1033,1058448728716075162),(1034,869293696008290350),(1035,1941645),(1037,136351925067834),(1038,1013429225385042039),(1041,1126033512875180210),(1042,1004406083547447435),(1043,1103488023725981840),(1044,1058448728581857446),(1046,1117025761380720704),(1047,133053792837696),(1048,1094504467595583658),(1049,16779059407),(1050,136354475286641),(1051,6862837345655286136854),(1052,67103057766500568564818064),(1053,10201604120),(1054,16644874359),(1055,126457260597382),(1056,564568667813843078033297686688),(1057,103916131229862),(1058,15704998011),(1059,1035928531555983534),(1060,1044962120432017583),(1061,1040432130981970062),(1062,70376663900251),(1063,85766269542459),(1065,15503745190),(1066,128655746359360),(1068,9224489063168194805970),(1069,545000430795939865),(1070,1004408832326475930),(1071,8670987641972487217325),(1072,1130538209128112274),(1073,15033385078),(1074,1035930179346415643),(1075,16644833409),(1077,2040037),(1078,102816619372691),(1079,75264192569163952254402712),(1080,133056343048314),(1081,15033663581),(1082,1126029113016426669),(1083,15906513068),(1084,123159598211216),(1085,563016481592770585),(1086,8523395675534191083655),(1087,562985691307573277),(1088,68727396376667),(1089,6862873421732043415584),(1090,128108541452456),(1091,1035927975893524519),(1092,75566534713553545852207242),(1093,1126003273486385203),(1094,4353949547791886106646),(1095,481917598876090382),(1096,9187505493132019597506),(1097,54407565543407564495143048),(1098,50780788071051228687237254),(1099,38690238436167345779466269),(1100,806209208176656406),(1101,563012083009683516),(1102,8191291231259122057351),(1103,37783433413511580656222258),(1104,4464643547222281412633),(1105,1053944579265749130),(1106,52896777140706607834300448),(1107,1067482316853862573),(1108,932341891634348167),(1109,69823804902845401987997718),(1110,58337533795945979126816913),(1111,53332421304349),(1112,463901001343385614),(1113,1126029114626760843),(1114,8744333220418295660604),(1115,1126029114626662539),(1116,53332421091350),(1117,463901001410535438),(1118,103915594293390),(1119,96218677321870),(1120,851250702679670816),(1121,95667175825457),(1122,79169199677487),(1123,43432655667217),(1124,16845373558),(1125,6752183937996037775386),(1126,702645111263797276),(1127,7084252354570109820987),(1128,1026942225639629000),(1129,864790646137094288),(1130,1103501219409182857),(1131,563008783400951837),(1132,96218610016391),(1133,1026942225236975816),(1134,544997684567400496),(1135,136903694622889),(1136,1058442130840731787),(1137,563012083009781840),(1138,68727664984177),(1139,1094477526070509718),(1140,1013431976446238880),(1142,62125561397265),(1143,1094477526070542490),(1144,1982587),(1145,11611144321),(1146,9039481125597648486460),(1147,8302034753246343700633),(1148,62127709175825),(1149,1116994972370542650),(1150,119310837670022),(1151,8191286722711960797323),(1152,133603213631638),(1153,1126033512673812693),(1154,576529479901175899),(1155,864754356279836694),(1156,15436054647),(1157,819750799357165583),(1158,12483256432),(1159,10402136086),(1160,2147696665),(1161,1094498968359362743),(1162,100617461899411),(1163,562985691509047322),(1164,126449877639239),(1165,58337017233059922631131160),(1166,8929278097142120890464),(1167,4612235520809952845850),(1168,127007620407462),(1169,32437740740633),(1170,544971293066715168),(1172,67078129066049),(1173,563012083009732682),(1174,136905507012789),(1175,106115489833113),(1176,481935743771074619),(1177,571997214079711165617330774162),(1178,1126034609567867050),(1179,43432856993809),(1180,32437740740630),(1181,16309272763),(1182,85772108693537),(1183,515043509127709532471063355532),(1184,614088990169261131205445017760),(1185,999913480378343563),(1186,1099011914909311159),(1187,8191286724913869758603),(1188,1094497319091937461),(1189,544997684231815238),(1190,316950433490448341207379353691),(1191,8191291231262276378759),(1192,4612194960923368357905),(1193,9150679563924799938729),(1194,43432856961041),(1195,74962366992199753001443526),(1196,5906153527),(1197,4722929486155488100384),(1198,106114214789265),(1199,1121529913449144499),(1200,1035925232752582790),(1201,563003285641101341),(1202,75566091820550744108662930),(1203,73450914385104509913620614),(1204,549489738181656635),(1205,6604479378817808539670),(1206,562999985160208413),(1207,999913480378728583),(1208,123708011675801),(1209,463043376430113058438271729678),(1210,5091464235976380811999198200791234),(1211,109413689245831),(1212,13356163207),(1213,8590934119),(1214,127005875183751),(1215,1035928531555958952),(1216,63228026224665),(1217,9150675054825533341756),(1218,1099011913835569335),(1219,1121523315976560841),(1220,8486398574354947539078),(1221,68727195000861),(1222,136904701575337),(1223,127005875388462),(1224,1121523315976364201),(1225,9224493566767821938869),(1226,1040455772629491847),(1227,1053944579600900150),(1228,1035933476002414656),(1229,1116998271174115361),(1230,581901340111485294469973606594),(1231,136905574113449),(1232,128108541313191),(1233,1121529363558727847),(1234,8375384821547146109007),(1235,9224493566766748197045),(1236,70729023284802011896602667),(1237,106114214764689),(1238,123158188490785),(1239,102258473934875),(1240,4722929486155488034848),(1241,1121529911972421813),(1242,136905573965977),(1243,562999986166915101),(1244,508963388043436046),(1245,1053921483010998288),(1246,851278747542053002),(1247,63228026224662),(1248,1013431976244936864),(1249,4722659247085215547417),(1250,12282380423),(1251,74962366992199753001402566),(1252,436899747295928352),(1253,9224466514930870706330),(1254,66497856824778177679360139),(1255,8590934071),(1256,409860003361636369),(1257,75566497648920365718945964),(1259,562985691509030944),(1260,549489186345279538),(1261,83571206004825),(1262,7600878263533530513437),(1263,1126033512673747122),(1265,73450914551757489147560074),(1266,7600923345158597246998),(1267,4612194984015730270287),(1268,8634076139976448901318),(1269,136354877931642),(1270,123708011552925),(1271,4362289177),(1272,1040455772025577647),(1273,900811744359817350),(1274,1049465722005545138),(1275,9187577554025263325362),(1276,1126003273486229651),(1277,8120844313),(1278,106115422748829),(1279,1094503917571113162),(1280,837737706519003150),(1282,11812470913),(1283,869290396869722256),(1284,1089994263716905056),(1285,8590876763),(1286,2147688462),(1287,116009685147786),(1288,619043469044415206317259726982),(1289,601709892008019879543866613935),(1291,16711876725),(1292,50029725360142),(1293,68725584314397),(1294,544757697290793403921059741836),(1295,136905506881717),(1296,127005875314838),(1297,136355683713152),(1298,74962366992199753001500882),(1299,1094504467595583690),(1300,1818747),(1301,15906447532),(1302,927843781712404495),(1303,127008761258150),(1304,819750801304248454),(1305,136355885252797),(1306,73450951463264434129584322),(1307,9224218816400803995787),(1309,15772401851),(1310,1013430876330533009),(1311,1058470170937868475),(1312,1058452027854921882),(1313,10133700622),(1314,133603213631654),(1315,563003285104230429),(1316,508960090381475872),(1317,8560329705972183711912),(1318,67708074011067850603102255),(1320,9187505488733100589209),(1321,648580475258642513),(1323,837748699420827695),(1324,136903694917813),(1325,927820693310414895),(1326,134706416484541),(1327,7969754636150751019153),(1328,70376663965787),(1329,9187568546275514810568),(1330,563013731606028348),(1331,119310837670039),(1332,1058458625931436205),(1333,53199119357155448965939336),(1334,9224214307853508649130),(1335,1126034609567867034),(1336,106115422879917),(1337,8966153550553756844200),(1338,999913480378474635),(1339,9224493566767822184658),(1340,797207510372941928),(1341,136354476007629),(1342,851282596369686674),(1343,6936818040514165268627),(1344,1094477525197996179),(1345,136354341593271),(1346,107212048482320),(1347,102265050628110),(1348,9261359961290404265998),(1349,1094503917571096746),(1350,4722875425365692776465),(1351,4722875425365692899360),(1352,8412728729037172129949),(1353,564568668182813988854263464093),(1354,1126002723327918234),(1355,819754099772031030),(1357,1126033512673779925),(1358,106114617442449),(1359,9596829722),(1360,1040428282691068039),(1361,9224430486133851676826),(1362,1094503917571219669),(1363,6863008500583537836054),(1364,8191286724913870004363),(1365,14564352146),(1366,69520134529876093897367686),(1367,8633913992245169733770),(1368,8633913992795529773222),(1369,1044962122311000233),(1370,1121523865665396945),(1371,1116994971833991184),(1372,68917073685218818287411345),(1373,106115020095645),(1374,1099011912359174291),(1375,68917073752772812697968785),(1376,8117414157133615882380),(1377,67078128934977),(1378,7121294492848293650486),(1379,70427603630808318149271692),(1380,128106460790951),(1381,1121529913046163637),(1382,579425760714622238660811366566),(1383,1126003273486385299),(1384,999899180485656630),(1385,12483297398),(1386,50029926785038),(1388,91812442529806),(1389,864795044317855900),(1390,873796744135131270),(1391,75566829861463123251609746),(1392,136905574105255),(1393,127005875363990),(1394,752166012648308758),(1395,68915929865478614002499726),(1396,8523413684433464967302),(1397,1116954837042126938),(1398,8634085085593119088683),(1399,121509860958346),(1400,1008859097451601967),(1401,69823731201487537983242392),(1402,599232499111764944048062873734),(1403,136904768397491),(1404,1117015865373171770),(1405,1049409089505689648),(1406,1876088),(1407,4169256924873861890073),(1408,67708037248197291483988110),(1409,468430991397412911),(1410,355810761995763729),(1412,127008760782983),(1413,16241868923),(1414,68917073748277462763585693),(1415,4624946529753796700167508703051933),(1416,531481386382123030),(1417,576949579732901759349121204358),(1418,126458401448070),(1419,1121515066753458342),(1420,68727396507707),(1421,1058470170803527819),(1422,113259361722383),(1423,4722875446807444717585),(1424,43433863675926),(1425,864744460675186720),(1426,58034896476640604400697483),(1427,123158188392481),(1428,102265051283483),(1429,12214788186),(1430,616563056637867653262143127709),(1431,1035927977369919527),(1432,927847080649941007),(1433,70730425237371955458736175),(1434,581899223679500101791895584924),(1435,8412584591307564245127),(1436,564559297937638673671957897362),(1437,579413066993516285054074077322),(1438,5301805073),(1439,837768498281513018),(1440,16643973210),(1441,8412526042313250930856),(1442,7158129430352400441490),(1443,56826413423925238221193362),(1444,1067475719784079514),(1445,9224245841297908555949),(1446,1982592),(1447,864790096045736000),(1448,75264635106369182718361638),(1449,106115422855328),(1450,1040455772562309254),(1451,1094503917571063974),(1452,1116998271174131745),(1453,1094503917638443174),(1454,14832787602),(1455,6862977020473640075402),(1456,9224214306203972616334),(1457,85768417288283),(1458,15436046438),(1459,8670987641421523443850),(1460,8264789916147932987414),(1461,136349106495504),(1462,8302034751048058667164),(1463,1121529363558719655),(1464,1121529363693207741),(1465,106115422920864),(1466,7195099482442733838508),(1467,4612194978517701885969),(1468,9224430507025579335855),(1469,1022384192871030826),(1470,136349911801884),(1471,1040455770549117063),(1472,1103488024061411484),(1473,9261310487122358526118),(1474,8412728724089973784721),(1475,96768768532615),(1476,1040438178832842927),(1477,873798944836411558),(1478,7084369429468723765280),(1479,123155772473377),(1480,1099011915513651410),(1481,134705611301043),(1482,7489927591911066394671),(1483,9261369030620455633052),(1484,1094503917571219657),(1485,1121523315976298665),(1486,8117274542246028476477),(1487,74961924229792541808378024),(1488,954879133305340103),(1489,60150922525369571753476231),(1490,136353267245134),(1491,136904701575369),(1492,111612913737874),(1493,1013423729169260689),(1494,8486322025807343861928),(1495,136355079921832),(1496,1058449279075877039),(1497,123155503849561),(1498,136354475475033),(1499,106114617516192),(1500,128108541386920),(1501,117112015798416),(1502,134702456807590),(1503,1053965468308422745),(1504,977352045357654038),(1505,96768768655499),(1506,1089973376687440038),(1507,1121530463943221474),(1508,128104850071694),(1509,8634076139426289926282),(1510,531481386784776214),(1511,16643973232),(1512,70730536080009972552138919),(1513,927841585306673206),(1514,508963939007725616),(1515,873798944970449034),(1516,7121262966551994310710),(1517,127005875372207),(1518,136351656706170),(1519,68723436568605),(1520,7969808679346547925128),(1521,927841582420713487),(1522,563012082808258608),(1523,123159866613912),(1524,106115020071065),(1525,106114214731921),(1526,563012083009585200),(1527,544988887132012576),(1528,75264635372116204611649719),(1529,508942495779250208),(1530,8590876779),(1531,869294794446397585),(1532,43435071758361),(1533,9224489063168194543794),(1534,103916131229846),(1535,137454725931214),(1536,869291496851218574),(1537,1053965466496508000),(1538,126457662636103),(1539,12282093703),(1540,1121530459916198055),(1541,1126033512673271955),(1542,564558994783788007437322297478),(1543,1121530459916198038),(1544,69521499453803719448903712),(1545,73148535482360048163152007),(1546,1117019716348870822),(1547,9224430507025914781835),(1549,43435071553553),(1550,1103480874954039442),(1551,8265069165717538734161),(1552,8191291231260732743815),(1553,100617462005907),(1554,1121529363692970134),(1555,1053967119656853683),(1556,133602945179814),(1557,1126029114626900138),(1558,8412584591307564245134),(1559,1116991675178483832),(1560,8671005664617467879563),(1561,75264155680195898076684457),(1562,113259362353226),(1563,85772310077578),(1565,824256598813925514),(1566,1094478076094898346),(1567,137455330025667),(1568,4612194984014454849553),(1569,8966153550553756868782),(1570,85769423421454),(1571,124806650757288),(1572,9150625516330956480680),(1573,8412557571359201657000),(1574,1026919682631073959),(1575,8412526040113757872262),(1576,106115422871725),(1577,1008892084880891929),(1578,1053928083101188175),(1579,128656686153840),(1580,8965959893570219761815),(1581,75564985011400523086422183),(1582,959382731724595378),(1583,106115489980585),(1584,4612194984014454841361),(1586,1053947876390469691),(1587,4612194984015663161404),(1589,6899906541816393212043),(1591,133603213631623),(1592,8412557571358731862166),(1593,8412557571358731853959),(1594,1089975026156232870),(1596,1004415979554709657),(1597,544998782937538582),(1598,16711819465),(1599,7674777890850203615367),(1600,9187491977930661314694),(1602,9224214307853374431371),(1603,824254950485975175),(1605,846779546565165203),(1606,1008908577555087382),(1608,1126029114626941098),(1609,127005875388591),(1611,7121168375014820552838),(1612,43433863675930),(1613,977369639960068230),(1614,136905439903924),(1615,8671010152272834715817),(1616,576527279267217440),(1617,123708011577497),(1618,123708011618461),(1619,5071204093573932203134818779103258),(1620,463914747386257425),(1621,65425706844174),(1623,409871000759697425),(1624,9224218816400804126867),(1626,8264789916150080692256),(1627,85765866651662),(1628,26391433494545),(1629,3984978655114472939567),(1630,1035911484024291354),(1631,122609439457433),(1632,67078330433633),(1633,1008905284121591904),(1634,102265050628118),(1635,102264782405655),(1636,12215058455),(1637,1008919579114192929),(1638,869297544165040273),(1640,98416760938639),(1641,463901001410535441),(1642,69520097636370898410143791),(1643,8633724777281158995983),(1644,12885901430),(1645,13087752347),(1646,4612194984015327404091),(1647,8966176069101918019757),(1649,9150454359204419666040),(1650,869297544030847121),(1651,123157517123680),(1652,43433930907686),(1653,1835137),(1654,1008859097048809494),(1655,1008892084880678937),(1656,554661217604986372478236524689),(1657,98967590600833),(1658,25840670916625),(1659,1035911484024561697),(1660,9187523497083960484006),(1661,137455598461123),(1662,837765197866467350),(1663,106114483200145),(1664,56630218186766),(1665,8744693534779314937998),(1666,25840670949393),(1667,810746350761476216),(1668,78621188775968),(1669,100616455266439),(1670,837770148085809267),(1671,9150625516330419536014),(1672,8523395675534191108231),(1673,1058442681200550027),(1674,932341891634380939),(1675,1040455772562309263),(1676,70126220951324129169359015),(1677,70729798237268071574225031),(1678,571983612963016482072044199968),(1679,136905574064281),(1680,9187573052624927580329),(1681,562985691509096480),(1682,1013428677307007121),(1683,564568668182813981154997411985),(1684,32437539381270),(1685,563012080190840849),(1686,9224435015574619824334),(1687,1126033512673460370),(1688,4612230989720387510304),(1689,9224466535821591634066),(1690,564568668182813991052883787921),(1691,68917073730263064254103705),(1692,69823805015482679726301350),(1693,56826044448500371395133588),(1694,25840670941201),(1695,564568668109027014758045581457),(1696,68917073752787108832157841),(1697,4612194960923368480800),(1698,37783101309053013278023727),(1699,5050884559977448709011623921295505),(1700,123708011577489),(1701,564568668182777957857818312857),(1702,616563056637872157411526312093),(1703,14942159963120948363279),(1704,70376663965755),(1705,8966176092742692946054),(1706,4612230989720118886429),(1707,1126029113016328365),(1709,8671005664617468125323),(1710,873798944836411561),(1711,460557220555862567430465732640),(1712,136904701452441),(1713,409871000759820320),(1714,1089973376687399081),(1716,534853270023877722919169892497),(1717,123153624801369),(1718,66801121247810366739685512),(1719,927784408151490582),(1720,927843783054458902),(1721,7121280980950168445073),(1722,1121523314097250473),(1723,16644980855),(1724,8965959893569615552647),(1725,6973711533059362496566),(1726,12483264539),(1727,4722803382617142419488),(1728,4612194978517702271008),(1729,106114617548957),(1730,100617126535303),(1731,1094478076094898330),(1732,37887561902406369043334250831469977736),(1733,1121529913449103539),(1734,8523413688831578595462),(1735,481928594797756463),(1736,837748698682490902),(1738,8523269566496677159081),(1739,83018429882400),(1740,75564948117910726198395034),(1741,67404698835511979269128346),(1742,837731106496446481),(1743,9150638973249876066422),(1744,1094477526069411866),(1745,999912929817378960),(1746,32437740740622),(1747,126456320450662),(1748,1053944575707963435),(1749,1053965470590263392),(1750,66498779342142890883367052),(1751,1058448728514699406),(1752,837748700830187535),(1754,824256592303357981),(1755,128655075237994),(1756,869297544232149137),(1757,75566829861450478330814619),(1759,105565264421038),(1760,6862625694617493258272),(1761,8486371572000851640494),(1762,1103514962096447634),(1763,113263121064079),(1764,7600923351755667136544),(1765,53330676473882),(1766,75263934283225015423197216),(1767,8265145767050023076014),(1768,12214550551),(1769,100063813263414),(1770,9224430489429634793606),(1771,837749804301860987),(1772,5792966772361025167496),(1773,9664684048),(1774,105565599522880),(1775,16241393782),(1776,56825306493165181198278796),(1777,1053965470992777249),(1778,1094501715594895529),(1779,9187528013879472496808),(1780,1035933474257379361),(1781,7084207325725359611937),(1782,864793391291703329),(1783,62871558931738411075223692),(1784,5030616993865470451630607920750618),(1785,66497856869826268782346380),(1786,1117019166324777079),(1789,14228807835),(1790,7084360466806669582369),(1791,133602944925843),(1793,70729798237272470224715911),(1794,927825091357057057),(1795,68915892971990466314748043),(1796,122059751022787),(1797,918831641232777354),(1798,7600923349562013057078),(1799,116561924391024),(1800,1126033510593151158),(1801,2031745),(1802,16644055165),(1803,1130539858865348733),(1804,85771571175457),(1805,79173159346191),(1806,126451958341722),(1807,105559626563617),(1808,95662813478934),(1809,105563586494497),(1810,85772108046369),(1811,107215268880409),(1813,123158187950113),(1814,67706967116343191293632608),(1815,126456051982426),(1816,13825482830),(1817,616563056637872157411526582429),(1818,1121515067424448672),(1819,409871001162571793),(1820,113256207958097),(1821,4543737644738195281273861739864096),(1822,1013431975439179921),(1823,783676368243613728),(1825,8633954479007049834522),(1826,105563586265121),(1827,15704522870),(1828,4612235521361185693788),(1830,619043470298793803329509327002),(1831,619043469044415206317796597894),(1832,1008911882129981473),(1833,1022419930287661190),(1835,68916999808162835058630795),(1837,7084198286085813821478),(1838,125904550895649),(1839,1117015860943790113),(1840,1008906376451637281),(1841,6715263404610951577626),(1842,9224466514930870706315),(1843,9003105606939090280626),(1846,96768432914478),(1847,70924406243350),(1848,8965941876972485673080),(1850,8191291231261269540999),(1851,1121523315976249390),(1852,100065758937102),(1853,4612167953620597694493),(1854,619045284241105712912612556968),(1856,1121530462735163553),(1857,8633895931661332865078),(1858,1013416031245574273),(1859,133049564938353),(1860,123708011520145),(1861,1035927981531652239),(1864,481935193277063182),(1865,1040445325121503367),(1866,1040438178831802414),(1867,75566350250608711869808815),(1868,9596829718),(1869,8265145743406428995718),(1870,8633913975194752696334),(1871,571986937804181850375137493024),(1872,864744460675317792),(1873,8188248129),(1874,68010268644528312078573680),(1875,68916963067817418620002446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c6b28cfb1715 0x3302251c5cf04e2 0xb0426c87ef0942 0x12862f284a3188e) (w 0x107405f88671941 0x131e090809b017e 0x21cc5f4872f0cd1 0x107425084c708f6)) (q (w 0x1286090809b017e 0x219c05f841d0949 0x26c250870d08f6 0x4842508af90242) (w 0x12940908af88943 0x1074433870d08f6 0x131e090809b017e 0x1aa22a0c26d1801))) (q (q (w 0x34242a045bf840e 0x2fc20e84a1098e 0x32da20ec1210136 0xcec14488bd00e2) (w 0x131e13686fd1b06 0xa260b888090511 0x12a2263c121098d 0x107426345c387d2)) (q (w 0x369434644c7847e 0x23d460445dd8e1a 0x17742eb85e510e6 0x22f4144825500e2) (w 0xcec6c183030456 0xa26263826d0242 0x19fc0b880711b49 0xcec6c18341117a)))) (q (q (q (w 0x48414486ff04da 0x14741cc89b68513 0x219c48244c78b9e 0x1dac3ab8ae10ee6) (w 0x210c15a87751926 0x4842438cc3055a 0x15fc3dc44878512 0x1dac67585d78eae)) (q (w 0x2b8c0738cec8bff 0x121c19e81710bfe 0x3122243c1210dfe 0x2c5c470829109a2) (w 0x32322ffc1e51926 0x1b260b880e70242 0x1dca3bbc9390cfd 0x1874570876b11ba))) (q (q (w 0x1dbc12e8843056a 0x149c3b48341067a 0x1cb41ca8cc3090e 0x20d46a844878512) (w 0x1dbc60787710afe 0x2b8c15882910ed6 0x330c24386c90592 0x48439686ff072a)) (q (w 0x219c30944878512 0x2b8c1588291181e 0x1732309c1210592 0x107443385e51c3a) (w 0x121c11f8121017e 0x1da609085e48d93 0x1c1c3868d5f0df9 0x1da42bf88628ee3))))) (q (q (q (q (w 0x1c0c3d7875c8ed3 0x184c07381210ed2 0x3a6412b476982e2 0x17fc045849c8ef3) (w 0x7143e481090382 0x7944298c230c26 0xfa45f745ff8ed2 0x2ed42848baf18fe)) (q (w 0x170a05fc487017e 0x110c23088790a56 0x33ac05f859509fe 0x2abc42484f70a36) (w 0x18043bf8c070052 0x714243812101f2 0x324c14882b11846 0x9d40b886130bfe))) (q (q (w 0x1da40f288531712 0x187457086c8817f 0xd0419e8843056a 0xb0205fc1cd017e) (w 0x2fc144852b90d6 0xa8c29584a08b87 0x121c144823f176e 0x128c15144a1817e)) (q (w 0xa2411f8121083a 0x3e220ec0bf090e 0x361416680130322 0x9c40eb83950652) (w 0x128420e85c318be 0x2fe0908289017e 0xd6c1b08dcf0b31 0x32c163853103fa)))) (q (q (q (w 0xa2605f800101f2 0x32742b28a2b08c1 0xb340fe85990b26 0xb0405f80010512) (w 0x223a144c58515fa 0x1db437f863700ea 0x153467587f3002e 0x7440fe8593193a)) (q (w 0x2fc04d82c9059a 0x175c3b543958242 0x121e00b841d8dfe 0x32c1638ceb03be) (w 0x26c144839501f2 0x2bf416089ab0002 0x2fc09083290b0a 0x140424342898676))) (q (q (w 0xa240ee886f19d6 0x2fc00081210136 0xa262c28afd0582 0x153400b80990839) (w 0x17b4163859319d6 0x26c14481f90402 0x2bf416080bf0242 0x248c33f42898b0a)) (q (w 0x1dd21cac6ff0cb6 0x16c44ec441d97be 0x121e09086ff0eae 0x5c4000872f0cb5) (w 0x48405f86ff067a 0x32e2250c7570606 0x24e2251c6370f4a 0x33fc1a0867f02e2)))))) (q (q (q (q (q (w 0x1bfc04d84a304ee 0x74405f876f0242 0xa1416480e7058e 0x1ffc14484a1090e) (w 0x1ee2144c0bf0136 0x5c37f87570bfa 0x2fc04d828910ce 0x382439244878242)) (q (w 0x170e2b18d348943 0x16a609285a91435 0x30f414d80571875 0x275c18186731b0e) (w 0x175e3438265151e 0x57a2ffc5290e39 0x109c20a84231752 0x132c2d98b910d4e))) (q (q (w 0x57c4c388da8847 0x1f6c06880c71662 0x1572309c7170832 0x108c2b2861305d2) (w 0x8ac04d86f5025a 0x184e1078213045a 0x81c4c8899305ba 0x16cc4188a270996)) (q (w 0x172c29385ff0e36 0x19d42ba87210086 0x1c5c2c186d90b52 0x184a2ffc57f0e32) (w 0xb7431d85cb040e 0x132c4c989910e2e 0x160c36c85750e42 0x10c2bf87190b66)))) (q (q (q (w 0xda4053809a8c27 0x261c3d987ef0e22 0x108c2b2836709fe 0xed411d823919be) (w 0x18ec1cc86130a3e 0x132c4c8899305ba 0x15d439080430b66 0x1c3c38b85830db2)) (q (w 0x143a11dc57f0e32 0x1edc316450f8b96 0x1f6c03880750f56 0x1c44287849b0732) (w 0x15d43908d630412 0xa0a309c70f0e2e 0x1eac318850b131a 0xe6c388849b1756))) (q (q (w 0x81c106805b0a1e 0x1c5c4258aaf04b2 0x15d4390871b0e1e 0x1c642c186d903ca) (w 0x184c35d8a9f0afe 0xb7c09687cd0e2a 0x2912287c71b0bb2 0x2dec697461383ca)) (q (w 0x272c61e8131040e 0x10c14d85b50b96 0x274c18f8b4e8d93 0x1da419086c88ed3) (w 0x16d414d86131bca 0x8ec38d850f0dea 0x19d436c87190bfe 0x16a42bf80430b06))))) (q (q (q (q (w 0x399409882d08477 0xa6c2da83211396 0x321461b42d18086 0x175c04d450f901a) (w 0x17641688d990a1e 0x7242da823b0b52 0x36ea168c0430536 0xc8466f89cb099a)) (q (w 0x10c14d85b50d8e 0x23e2168c5a905a2 0x182c023450f9d06 0x17ac236846f0a52) (w 0xfc422284350556 0x129c2528a4907da 0x1b6c2ba857b0b96 0x11e23d85830dca))) (q (q (w 0xb4437185d90dda 0x47473144458b06 0x5840ad84e700ca 0x64c24780df097a) (w 0x139c09c8d4c88db 0x36da237c6dd0dbe 0x10c1cc839b0c76 0x58c1e6439b8206)) (q (w 0x11b4237839b08e6 0x332421c881d0326 0xc840e585cb0876 0x58e2ba85830de2) (w 0x1dc04d82410c51 0x1b7a1cdc07100fe 0x58c0b6839b1066 0x160c1688671088a)))) (q (q (q (w 0x58e02185b50b52 0x16d45658b9b05b9 0xb764f386ea85a3 0x20cc2e886df1426) (w 0x1b9c08180430b6a 0x11c371439b8b06 0x131437685830736 0x15d4378804305a2)) (q (w 0xe6e2c186e70206 0x35340b681931991 0x89c37184e707ca 0x1bac376804713ce) (w 0x1bc402184c50996 0x1b7437381030aea 0x20744c644398b06 0x1bc402386e31cf2))) (q (q (w 0x1bb42c181030aea 0x26c21c8acb035e 0x1bc402185b50736 0xe6e2c186e70aea) (w 0x131412d85bf0dd5 0x10c16881db1b5e 0x40c37680710dce 0xb462c185750de2)) (q (w 0x11c37184e70f6d 0x15d437884f506e2 0x1b7c37686dd0dce 0x2d221cc1030b06) (w 0x89c37183e5032e 0x2e72023c583008e 0x31c1b38817077e 0x277c31c83330262))))))) (q (q (q (q (q (q (w 0x261c10e81b50aba 0x36dc2658c2b12ce 0x7e40f081fb008e 0x1fc13286df0872) (w 0x1bb4168809b1216 0x1bc402185b50a02 0x1b7437381030aea 0x1062023c0710b06)) (q (w 0xa544d98abd18ba 0x11c54b8d7b0ace 0x160c37886710736 0x1332023c0430aea) (w 0x34c69741e18c26 0xa6c2da82d19226 0x1b1c0f18e528737 0x78426587c51026))) (q (q (w 0x26120f0c0430536 0x28c3e18a0f0aca 0x7ec7278e530296 0xb24621863d0e96) (w 0x1fc5228c6f14e6 0x132c3ec86c700ea 0x10c14d85b50afe 0x28e03884d706a2)) (q (w 0x152c132831f0d0d 0x291418181df0666 0xa6c4e9809b11de 0x165a0a5c0430b6a) (w 0x24d45fe89a70fba 0x13ac72981af0d16 0xbc452281e903be 0x28c4e984cd0296)))) (q (q (q (w 0x15d403881e10136 0x135c021829b0b6a 0x10c14d86768147 0x58c023839b0146) (w 0x8ec2d480430bb2 0x160c16386d6808f 0x52e0458adc8147 0x26a0b1ca791711)) (q (w 0x1b5c27c81630a6e 0x1be42bf87030b06 0x15d438587070b26 0x28c2a687070a52) (w 0x1c0c02184cb0e0a 0x1f5c25240a38afe 0x1764051416388f6 0x351a051c0470476))) (q (q (w 0x7861e381970b82 0x41f083e5044d 0x18ac0f086ff02c6 0x1be40b6807100ea) (w 0x26c38085750e16 0x39c4af82c882c7 0x1c2c2c186d702c6 0x10c26587050aea)) (q (w 0x1bea0b1c57f0e06 0x1c14262816313ce 0x15fc38180430996 0x79427584ef0e0e) (w 0x1b5c11d85d90146 0x19cc2bf87030b06 0x220a051c0470b52 0x256c37f845b03c2))))) (q (q (q (q (w 0x1c2c38086f90886 0x1c0c3f7809b0aea 0x16642c186d70afe 0x212a0b1c5750e16) (w 0xb1c1148add0116 0xddc37c8b8915c6 0x160c36b81e509ee 0x287a113c57f0e06)) (q (w 0xbc614885671cce 0x26440218227167e 0x160c36b85750e16 0x1662113c57f0e06) (w 0x360437f439b88b6 0x1bec3da86510736 0x1fbc04d81630e16 0x15d42bf87030e0e))) (q (q (w 0x1c1a0b1c5830dae 0x159421144398a6e 0xe7c116822b06ce 0x1c142d9863b0a3e) (w 0x1c0437c85270a52 0x10e4113809a8847 0x13fc27c87070846 0x1c0c0b18501167e)) (q (w 0x15d438582f10afe 0x89e02185830dae 0x2d540018b0916bd 0xe6431d442383ca) (w 0x14a421d8705014e 0x26c516853702da 0x2cfc11386fb0846 0xbc40b184f90a02)))) (q (q (q (w 0x19cc38580a30e0e 0x176402386d70e06 0x15d42bf80430b06 0x2a72023c23b0b52) (w 0x166c65e40a38342 0x1f343b5812d0206 0x29e3ec857f0b92 0xa1408187d50f5d)) (q (w 0xc2c09685cb05ca 0x29e2bf80a70e32 0x176a0b1c8910b31 0x7941278c9b1626) (w 0x2fc2e84227804e 0x142c610423b9066 0x75c62544399902 0x10ee16682c918a2))) (q (q (w 0x1d2c3aa857f11c9 0x2dbc2a4823b0e9e 0xb246078ae31452 0x25ea222c335059a) (w 0x11b60f2874b1452 0x210c19e81711add 0x1c94073886b1672 0x135e19a82c70196)) (q (w 0x135c1a081711ae1 0x111407386fb08da 0x2d0c0eb8ab088db 0x5c407382b289af) (w 0x113c053878e8567 0x2a243b045378afe 0xacc2bf87028b7f 0xbc426b8d830b9a)))))) (q (q (q (q (q (w 0x167443583ef099a 0xcd41a08bdb0476 0x302415a80d68477 0x2f6c19d823b18ea) (w 0x2c543e0423b866a 0x17a4589834d0bb6 0x35c2b5833510d6 0x794604824b049e)) (q (w 0x326a159c335004e 0x1c222e0c7630052 0x2fc442985c10042 0x32c19e8b170562) (w 0xacc1638c75178a 0x30b2159c275066a 0xb1c604824f0ace 0x9c413682b31ce2))) (q (q (w 0x1614222846d0476 0xf8a11dc33510d6 0xf82159c34b069a 0x3642222c3e30762) (w 0x11b604d817101ce 0x313c1188277067a 0x9c19a886b03f2 0x159402188c88b83)) (q (w 0x13fc276844506ce 0x174443585db0b2a 0x11b22ebc3350566 0x11b62e083410342) (w 0x1bfc32d8d290cfd 0xcec192801708da 0x21ac62785d70212 0xcd42e0834101ce)))) (q (q (q (w 0x11b604d802703be 0x1bfc3b787a51665 0x6540cc85b30baf 0x70c0fe8329193a) (w 0xd0419d846d12fe 0x26c00b83350b82 0x10a236c5d1058a 0x16542c984eb1cce)) (q (w 0x17042b380428b83 0x17442ce83350b9a 0x9c23681c503de 0x1e94123446d858a) (w 0x166c30045c18ede 0x9c0e8808f0b82 0x26c00b808f80e2 0xcec04e833c8bb7))) (q (q (w 0x5c0d08a08813b 0x19fc0b9816c8bd7 0x234407a84bf0cb6 0x27c70483db0382) (w 0x13b473385eb0682 0xc8c2ca839109d6 0x7140f782b50d82 0x39c04d801710d6)) (q (w 0x1c42ce82c5004e 0x17442ed809d0106 0x313a1edc33508da 0x17fe4ae83410462) (w 0x48c2d98aed05cd 0x6542f586ff0cfe 0xc0c1ed85ff0342 0x11b42ce85db013a))))) (q (q (q (q (w 0xcd443580270ba2 0x39c204ec09b002e 0xcf41a08c750462 0xb9e163858512ba) (w 0x6840ca87770dfd 0x39c00b82e702e2 0x5c5b443db866a 0x33d4310446d82e2)) (q (w 0x5c441b81711272 0x39c236819901ce 0x11b604d809d07b6 0x31d42edc2011b15) (w 0x11b419e8341140e 0xcd404e82c707b6 0x26a4171409d8136 0x335c74e42e394ae))) (q (q (w 0x32e431542438486 0x68417182438486 0xf6e1188d0685c7 0xc0c171834103f2) (w 0x211414281d10b0a 0x188469e864885c7 0x9740d0824288db 0xb8a121c33b067a)) (q (w 0x74404d8243055a 0x27419a82c9059a 0xd040fc8a068487 0x90c1f78b4c85c7) (w 0xffc4e088408487 0xab41ed45eb8342 0x161419e834112ba 0xb24142841c855b)))) (q (q (q (w 0xab40ca86ff0cfe 0x90c19a809d0592 0x1dbc251809b002e 0x27416681d10486) (w 0x369204ec09b002e 0x66433d8243963a 0x1d1c37d83db82e2 0x8ec04d809d002e)) (q (w 0xb9408e8158883b 0x2a442d28e33077a 0x224407187550652 0x38d414e845108ae) (w 0xb8c1818c750462 0x21ac20e833d140e 0x1d1c2cd86fb0e4a 0x8ec04d8017013a))) (q (q (w 0xd02172c285066a 0xb921edc6fb07b6 0x5c3a383db03a6 0xb9611d809b013a) (w 0xb1c1edc1d10361 0x26c04e8a5b05ca 0x29843a242e58476 0x13ac73387510086)) (q (w 0x1a7415a86c10b2a 0x25741568231108e 0x68419e834105ce 0x5c04e874705ca) (w 0x27619a823b0136 0x115c36084ed0bd5 0xd0469285ff108e 0x21ac05181a1067a)))))))) (q (q (q (q (q (q (q (w 0x33ac16382c9004e 0x33aa051c09d1c62 0x384c05182ad0342 0x296c0d840a3813a) (w 0xcec0cc83288363 0x7140eb81f905c6 0x176c19d423b8386 0x2f140e181990652)) (q (w 0x33ac11d82c7038a 0x3a9211dc0a3013a 0x38ca156c73b0272 0xab42ea87430272) (w 0x38d43fe84511c62 0x71404e8ceb0476 0x8ee04e8e13038e 0x26a156ce130139))) (q (q (w 0x22f2172c6411a0a 0xb94136833b153e 0x23cc0b881991652 0xe142cc42e599d6) (w 0x93c1f08b13107e 0x15ac19d81390496 0x30240f281e3056a 0x24e21c2c73b10d6)) (q (w 0x20e220ec2cd01ce 0x164c570850b09da 0x10741c288270b2a 0x1a1c0c3873b10d6) (w 0x166c3318641194a 0x1c1c67582e50912 0x8ec051809d0e9e 0x1c450042e5855a)))) (q (q (q (w 0xcec0b88767117a 0x8fc35a881511e6 0xb1c1c889a0870b 0x176e1488a1f125a) (w 0x32943468b6f1b69 0xac45f845eb8bb6 0x176c2f582c7162e 0xe14652868d030e)) (q (w 0x33ac2cd86690e1a 0x32c21c8b16830f 0x2b8c5ed82c7102a 0x21ac11f818703ca) (w 0x17720c3c74319d6 0x281c0b8819900ea 0x38c432381870136 0xab417285d519d6))) (q (q (w 0x27604e80a30476 0x11b2051c8430679 0x161c4a741879b4a 0x61c663423b83de) (w 0x219c19a418782da 0x2aec0ca85f2855b 0x196c62982e58646 0x26c00080170dfe)) (q (w 0x139c05f8ceb090e 0x17b4077409d813a 0x3be19d8dc31886 0x327219ac1210ba1) (w 0xc6466182c703fa 0x484156831b05de 0x29fc64b42ef8b6a 0x23fc0d9427d84fa))))) (q (q (q (q (w 0x23c64582f909da 0x72413b8229193a 0xb1c16481e904fa 0xcec2f680ef0d8a) (w 0x18c57d8c24811f 0xbbc19d825d011e 0x28ec60183350b6a 0x1dbc39687470eea)) (q (w 0xab4675809b002e 0x1d12047c09d0242 0x89c3a68755129a 0x92c2ce8c8b0266) (w 0x313c18c833b18b6 0x30240f181e50abe 0x10ec17682c703ae 0x23c0b38a3b18a2))) (q (q (w 0xab4675886b0d8a 0x3e2047c09d0242 0xc6419d824b1916 0xb1c0eb81e3189e) (w 0x166c628843b00c6 0x274541806390d6 0x2a0a099c08f09ce 0x18fa113c08f09ce)) (q (w 0x1d4320864711c6 0xf94538825d048e 0x7f40f484bb189e 0x268c35c842f09f2) (w 0x26c413856d193a 0x74436281a110d6 0x12e441c81b084fb 0x2b842ca859309da)))) (q (q (q (w 0x68404d81d104fa 0x89c0998a3b0d8a 0x4ce04e808f09ce 0x4cc0d8c405058d) (w 0x139c49d809d044e 0x239a047c09d011e 0x12a204ec02b0052 0x8c6bc41338892)) (q (w 0x9f66238822844f 0x6d40dc834f1225 0x16d461e89f905db 0x1884225818885df) (w 0x18dc316861f0c8e 0xe160798bcc866b 0xcc2202c07f12e5 0xcc62e38713054e))) (q (q (w 0x152a20fc4db083d 0x16bc38d427d84fa 0x5d431644398dea 0x3992236ce190cea) (w 0x16dc55144b98b6a 0x13b62db8b7889b7 0x18222c3c5e3151d 0x65c0a445c7801e)) (q (w 0x17766758a4c8293 0x227a177c4b905dd 0x16d450844b98ae2 0x17ae2da8e4e8ae3) (w 0xf422f9c5b51c99 0x229c1b543d1833a 0x182624d8e9a86d7 0xe0a173c6c505cd)))))) (q (q (q (q (q (w 0x73c57343838256 0x18e674285d88c17 0x3a7a09fc17f027d 0x71c1c545e38bc6) (w 0x11be373846e8717 0x25a201fc1c3007d 0x133c60846498b62 0x19de0c78d88899f)) (q (w 0xcce19685d90665 0xfa25cc59f0971 0x2340ec403f84de 0x1e1c5df8bcc83b3) (w 0x1634378469d8e9a 0x260c1488ca68d73 0x1bfc3ab8127061a 0x5c439867f0eea))) (q (q (w 0x121c05f809b05ca 0x1b2643382ad0242 0xab636485cf0559 0xd92364c07f1b49) (w 0x2dac2e643658332 0x18d2380cddb0dcb 0xd921d1c6590746 0x1c0403b817115aa)) (q (w 0x67c0b8808f0746 0x1d921b2c2ad0342 0x1c06345864508c6 0x1d9c34684630c8d) (w 0x5c404787010ba6 0xd9415681a10332 0x17dc48c83ca86cb 0x174e075865888c7)))) (q (q (q (w 0x173c1b18bff0019 0x1ad470b835e86c7 0x18ba2fbc08f078e 0x2d4a380c8f11c26) (w 0x2914380470986ca 0x17dc4ae8bb705c6 0x17de1b28b730e12 0x1b92188c3c70621)) (q (w 0x3854075831102f6 0x15d458c43118bca 0x199c33186510e13 0x248426143118622) (w 0x13d4533837902a6 0x7fc26482cd13d6 0xd0450382e30402 0xab41b283c70622))) (q (q (w 0x8fc2fb85e51c2a 0x132c6244153811e 0xd945db85f71282 0x17dc2f28e1513d6) (w 0x17dc51181530136 0xd9454e81539c2a 0x329467f835e8623 0xab42e7808f078e)) (q (w 0x54e1b2815312ba 0x17dc2f28e150b99 0xd7e2ba8512855b 0xd7c26588b5098d) (w 0x2df43a4830d0906 0xab43ec8b411036 0xc4404d85e51c2a 0x179431781530bee))))) (q (q (q (q (w 0x17320a9c5f71c2a 0x1d244d742ad9002 0x384c2f282ac861b 0x2a0c0a985f70623) (w 0x19a459e864682a7 0x23c3ba859b0342 0xd7e2ea85e102a6 0x1ff415a8ae10145)) (q (w 0x137c1af86c5067a 0x26a1afc13d02a6 0x97430e80a315b2 0x1b1419e83410ffa) (w 0x4f40a9858515fa 0xd940b88a0c86cb 0x1dd43c7859b0cd2 0xd7c2ea85e102a6))) (q (q (w 0xd96295815286bf 0x131e3ba81a11c35 0x1fc04d44c9811e 0x1ff405182b51812) (w 0x54c04784c9067a 0x1b12264c5d50bc2 0x17541af84c9098e 0x4f40a9808f0bc2)) (q (w 0x1dc0b88c4486bf 0x33ac04781a10c82 0x2d421afc35f027a 0x1ff405182b503a2) (w 0x1b1419e834104ba 0x54c047813d06be 0x1a342ea8686827b 0xd946758ca506bf)))) (q (q (q (w 0x4f41a088f303f2 0x4f40cc868c898f 0x132667585d5098e 0x1324343819919d5) (w 0x26e2263c13d098e 0x191c3c784c980f2 0x32a43c445138baa 0x144e28986410d9e)) (q (w 0x164c04d854d1322 0xb1c0478201176e 0x6641738341093e 0x4f41af8ca5178a) (w 0x54c26381b119d6 0x131c4798364898f 0x33ac1af8199194a 0x1fc047413d827a))) (q (q (w 0xad40518c090136 0xcf41a0823106ca 0x302404d824702a6 0xd9405181d1056a) (w 0xd0412e833d0462 0xff43c4424782a6 0x29a1fec7070f3a 0x197c3ae8b1902f6)) (q (w 0x166c4bd878f0c7a 0xff44ae85e502a6 0x8042c9854d1322 0xd040fc85ed058e) (w 0x4f40a986c5048e 0x18ac2648702898f 0x15344c883fd098e 0x80404d82c70b26))))))) (q (q (q (q (q (q (w 0x25745db81f90bda 0x23c3628341048e 0x231a123c13d02a6 0xff6341863d10ca) (w 0x4f41fe85e512f5 0x23c12381990342 0x131e27c8b1e87fb 0x26a295ca4315c5)) (q (w 0x6840b8859b030e 0x91c03b81530332 0x5c403b852b011e 0x61e04783fd048e) (w 0x321c27b8519155d 0x794121809a8a33 0x61c310862b083a 0x5c404783c707fa))) (q (q (w 0x61e12381990342 0x6c40f283db0135 0x91c0d08153030e 0xd92121c08f078e) (w 0xf6e538833b0632 0x77c1ed825d0485 0x90e0a981870362 0x61c0a9806301dd)) (q (w 0x12cc49d40638486 0xf6c4d181fd0b32 0x90c03183370632 0x54c12381870362) (w 0x18dc3d28b0480c7 0x1bfc2bf8b1881df 0x7240e189a314e6 0x5c3b587750ede)))) (q (q (q (w 0x54c09e80630136 0x25fc7388b6e830f 0xca2121c1530b0a 0x24ec0b886ff1c76) (w 0x268c144833b0682 0x61c12181c503f2 0x26c00b8153011e 0x5c3ab813d00c6)) (q (w 0x61e09e80630136 0x2c840b882e706e9 0xb340738add01ee 0x54c0478187058e) (w 0x4f404d80170e5a 0x654173418780c6 0xfbc3b68c610c6e 0x19fc1728289178a))) (q (q (w 0x6c414286ff17be 0x1dbc0a9808f058e 0x4f404d80170eea 0x10c58c424380c6) (w 0x1dbc14e82990dfe 0x4f404d80170eea 0xc8c2ff424780c6 0x5c40b9833d0cfe)) (q (w 0x5b40a9858515fa 0x3d432d807f0946 0x1a8c12382c901ce 0x61c12181d103d2) (w 0x23c04d80170ede 0x14620c3c063027a 0x174456e8c070052 0x324c57181b110a6))))) (q (q (q (q (w 0x2c5a123c15303ca 0x2e1c616886117e2 0x161457e83ef0ba2 0x61c03180bf048e) (w 0xb1c16680cb0362 0x164a172c153180e 0x35941588b17110a 0x18c05f824701ae)) (q (w 0x54c0d882c7030e 0xff659d833a81af 0x2bf460382e5166e 0x35c2ed81b10b0a) (w 0x61c03180bf048e 0x6c41fe42e582a6 0x9b45ba43fd82a6 0x2440ca860e883b))) (q (q (w 0xd041fe8171148e 0x1fec30183e7083a 0xb941f785450d46 0xb3406580d70bb6) (w 0x54c04783c7058e 0x61c03180bf048e 0xb96397875681af 0x3d452486ff0cb6)) (q (w 0xb2430d85450b7e 0x268c6c1854910e6 0xf6c15a817109ae 0x93c2e8833b0682) (w 0xf1c2c28afd00e2 0x2b840f181d7011e 0x18c05f824701ae 0xd921fec153030e)))) (q (q (q (w 0x75c0a985db0a82 0x18c05f824701ae 0x298a1fec3fd030e 0x541aa84970886) (w 0x10760d986a30c06 0x1742251c9550c8d 0x18c05f83fd04c2 0x2fb42514261830e)) (q (w 0x24741e383e90d3a 0x107448a872b04c2 0x39c0b8825d04ea 0x15ac164833d0676) (w 0xff44d18b6f056a 0x91c570808f027a 0x78c0a98063017e 0x21c206bc18701ae))) (q (q (w 0x35c1f7813d1452 0x61c03180bf048e 0x1dd42d286fe81af 0x176c14483ee830f) (w 0x18c0a98b0b108a 0x23c0318cb4848f 0x21c2130c0630dfe 0x118a123c247027a)) (q (w 0xf1c1f4824707de 0xc3c047807704c2 0x9843b8813d04c2 0x176c3008af4848f) (w 0x91c24380bf0002 0x2c001806302a6 0x2c742e040bf81ae 0x23c1e3809b002e)))))) (q (q (q (q (q (w 0x6c40e88063027a 0x14d2123c153017e 0x29243ba8c1f1806 0x21cc084859909f2) (w 0x75c1b28c6b034a 0x59c21d8c511476 0x161457e8247042e 0x1b1404783c701ae)) (q (w 0x2fc0d880630242 0x365c48040bf82a6 0x26c0f781c51346 0x6c406b8003011e) (w 0x9d41ed412182a6 0x54c0d8812103ae 0xad47034121817e 0x2bf457081d7048f))) (q (q (w 0xcec06b80810b0a 0x98605f815304ea 0x210c129820d0651 0xcec1a0819504c2) (w 0x2fc06b82750102 0x6543bb42538242 0x54c16682e701ce 0x70c45642618dfe)) (q (w 0x9840f78961038a 0x484129809b002e 0xc031813d017e 0x7e412340bf81ae) (w 0x2bf45708961049e 0x1daa090c0030b0a 0x5c3b786370992 0xb9c0518b390136)))) (q (q (q (w 0xcf41a08121058e 0x2bf404780bf02e2 0x18c09e81530b0a 0x28e06b800b001e) (w 0x299c27b848d09a1 0x39c419e8b1702e2 0x3654136861d1672 0xb34073824317b6)) (q (w 0x2bf404783c7058e 0x2c00781530b0a 0x3ba05fc0a301ae 0x5c3b7808f03a2) (w 0x28c05f81e50136 0x23a077c063027a 0x79404d81d119d2 0x1b22090c0a3017e))) (q (q (w 0x48412e834102e2 0x303433f86ff011e 0x2c00181df01de 0x54c2c28afd01ae) (w 0x2fc0f2809b002e 0x5e09e80630146 0x5c1ed825d19d1 0x7440ef81e50136)) (q (w 0x5e04780a3017e 0x18e2bf85370e05 0x1a6a047c0171d41 0x33bc32d40a38896) (w 0x22dc6d740bf88ba 0x1e9c5fd40d796ce 0x3124107836b13c6 0x3be26585cf06c6))))) (q (q (q (q (w 0x95a090c53101f9 0x2d1a09ec8b71922 0x54e2e781f71166 0x4ec09b804b02c1) (w 0x90e3f2815a8097 0x1d543b38d630e19 0x93e0c88808848f 0x2eb2129c20f13c5)) (q (w 0xa261b18261841e 0x173c1e183b70a39 0xc3e459813a85cf 0x4f62e7813d03ed) (w 0x96a1b2c0510275 0x2421e1caaf041a 0xdd21edc0050016 0x397c39043e98002))) (q (q (w 0x10762e7896487fb 0xfa221dc42b0add 0xfa60b88cff1012 0x344a243c9d70ee9) (w 0x75c522448d84de 0xb1c100895e8947 0x14660eb83511aba 0x1d3a0d4c1a91125)) (q (w 0x1c46d7452b80fe 0x2b322a0c16d0136 0x15260e184cd17a2 0x2af420e456b84e2) (w 0x1c3220ec2950632 0x16164278673062e 0x2d940ea8dd3110d 0x12e025815a8b37)))) (q (q (q (w 0x2e3a2dfc71f04b5 0x16fa2e0c37517d2 0x79407a8add0436 0x22c22edcae31926) (w 0x107c29245e180e2 0xecc07e441f8a3a 0x151228ec4c30a3a 0x1bba2f6c9150f92)) (q (w 0x13922d5c6d70b56 0xf9c38344e58b96 0x5c45db8b268bef 0x186e2b38bc68bff) (w 0x86c592461d883e 0x353420187b68c5f 0x350471e88d08c6f 0x19fe24d8bab1a4a))) (q (q (w 0x29aa34ec55f1c91 0x3362042c085005e 0x116c69246c5802e 0x5c470c8e230d93) (w 0x1bb428786288ddf 0xbfc66882fa8a1f 0x2dac6b0863c8e3f 0x4b433947478afe)) (q (w 0x4963a486fd024a 0x1c422a0c7b50a81 0x1d92339c67b0612 0x190a270c75d09c2) (w 0xda4223474b970a 0x196416a8712888f 0x1d366e384f485ab 0xfac2e68d011b4d))))))))) (q (q (q (q (q (q (q (q (w 0x19023a8c5d900ee 0x1c1c38e87611c6e 0x1b640c086288ec7 0x1c4c0c086348ed3) (w 0x160c2878b2a8ee3 0x1d2e3a586628eef 0x374204ec09d06f1 0x1fc59080f30916)) (q (w 0x2b542de86708917 0x1e1e0bb86868eff 0x1d2e39d874b0c81 0xbec567854d02a5) (w 0x16b62d68cd882a7 0x1e4e11980af04fd 0x232a3d2ce050e21 0x16c40938cc501ce))) (q (q (w 0x5c39087650612 0x48c35c868b0e16 0x2c9a091c68b0e16 0x34123d3c171097e) (w 0x112421e47ab8302 0x1f062ec89988f6f 0x1f023eac7e71025 0x60432047dd90aa)) (q (w 0x2e641b347e58e3a 0x177404d47ef954a 0x154404685d11066 0x13dc00b82cf005a) (w 0x125a167c37703d2 0x1c7424d87150896 0x15fc38c897d0ca6 0xb3c010879f002e)))) (q (q (q (w 0x25f4329804102f6 0x13fc1bb81e916ae 0x15fc38c86cd0a02 0x5c31685750e42) (w 0x2abc5ca809a8083 0x131449d83e30dea 0x2d5c38d808709ee 0xb3e00b837703d2)) (q (w 0x177404d8613155d 0x10404382cf0936 0x1c640f4837716ae 0x1a642e5882f0afe) (w 0x4fc3294041802e 0x96418a81410bda 0x1c4c04d81e300e6 0x176424d85dd0e2a))) (q (q (w 0x21c00b870f0e2e 0x17b600b873c859f 0x5c00c46138082 0x17642d785cc8e7b) (w 0x5c167893b0dea 0x16bc1f7871a8b5f 0x10400b8699059e 0x4b423942cf8c26)) (q (w 0x16be2248bee88e7 0x184e00b849b0bb9 0x33623bec77d02d9 0x5c14144398872) (w 0x5c6ee86c48fef 0x184c49d8dde8fff 0x1043ff85d90136 0x2343444815802e))))) (q (q (q (q (w 0x1043ff8699102a 0x21543624689802e 0x1060208689002e 0x1a2649d8c130e55) (w 0x19023ffc017164d 0x24ec2f6481580ea 0xfcc36246898d12 0x205c699872a902f)) (q (w 0x1416681e9075e 0xebe34485cf0006 0xebe1d780270361 0x27ac3378c6f09a1) (w 0xebc1f980170bb2 0x2d5c6bb85ec875f 0x6c41d781e906ee 0xa344d143af83d2))) (q (q (w 0xa360d88c6f138a 0xa3463787d90bd9 0x2604333428d875e 0x5f433343af8eca) (w 0x2d7c43580068bdb 0x2340f18003051a 0x21cc4e483948d13 0x205c54686ac902f)) (q (w 0xcd62ec83350b0a 0x10c436181a700d9 0x6ac1938733066a 0x5c344831512f2) (w 0xa345af80050082 0x1cf404681e30006 0x69c57b82c6834f 0x2940ab41ab83c6)))) (q (q (q (w 0x19bc44243358156 0xcd41ee851b162e 0x96403980170506 0x25e442181c5011a) (w 0x2d7c0f182c7055e 0x2340f18aaf0e66 0x69e1468003034e 0xe5446689390fad)) (q (w 0x1040d581a7102e 0xb3407380050e7a 0x342c00181e3051a 0xecc4b741a783c6) (w 0xcd61cf88888357 0xd9a0d5c3b90355 0xe5663e85950866 0x11144358a51022e))) (q (q (w 0x407b80090476 0x7740f48023034e 0x8ee685801f0056 0x198a1c0c3810dfd) (w 0x1116311843393de 0xa34344c5e50d89 0x205e48886628d87 0xf8a40cc2650a75)) (q (w 0xeac4f48409010e 0xc11d846106c2 0x207e36684ff06ee 0x38c46188c102bd) (w 0x176460782cb0522 0x114414687330082 0x1a940d181710356 0x347c0028003002e)))))) (q (q (q (q (q (w 0x25bc1db8d110b1e 0x2d5c40f88910a16 0x1b3426c837703d2 0x142c43e80210012) (w 0x1b3426c8009103e 0x6ae1bb81e916ae 0xf9439e8443011d 0x11841b083ab07ba)) (q (w 0x2d5c24d84ff12fa 0x301c1bb800303d2 0x1dd2047c6cd0356 0x23c3b78af117ca) (w 0xd841d583dd07ca 0x346c60384610136 0x13fc0d5849b12fa 0x10414686cd09f2))) (q (q (w 0x7a45ab8003000a 0x188c40b408f86ee 0xb1c2a685948357 0x23e047866f03d2) (w 0x230c29d8d9d0c81 0x182a1dbc4f90136 0x234039820f162e 0x1b3426c850103d2)) (q (w 0x1a96337808f09a2 0x230c1db853b0fc9 0x2428583ff0d4a 0x136427c80170bb2) (w 0xc00280410d9a 0x6aa1dbc3e5051a 0x8ec00c809b1032 0x17641f283b7034e)))) (q (q (q (w 0x10436684f9002e 0x69e1468003000a 0x179404780431251 0xa3400180050082) (w 0x14020823b088a 0x68a1dbc28d0006 0x12ec549842f1a3e 0x34441b388911382)) (q (w 0x69c1db849b0da6 0x13fc26c808f09a2 0x241bb86cd0cde 0x2184419408f802e) (w 0x126c73a41a3800a 0xb2a0d3c0090272 0x68c0d380210046 0x1b120d1c56509ba))) (q (q (w 0x25d43d383b780c6 0x115c4ce84cd0aaa 0x179424d808f002e 0x4e400284190346) (w 0x69e0d380870012 0x69c2608171076d 0x126c04780090272 0x21ac0d186ab0bca)) (q (w 0x23c39586888347 0x19a46be8910834f 0xa340d181a6876f 0x69e010889c8347) (w 0x1b0a222c7b90ecd 0x1cf4146808f00c6 0x23c2047c1a30476 0x10a408241a39276))))) (q (q (q (q (w 0x2bc3e180df0226 0x8ee53580650462 0xb406f837308bd 0x1c0ee803514be) (w 0x26b408581f50476 0x5c43ff8087005e 0x3dc04780170012 0x42e14685e4806b)) (q (w 0x2f520eec0031c05 0xd439e41f584ca 0x8ee14d82d0806b 0x19a2168c00b05a5) (w 0x12021b9c6590b46 0x26c00c8613151e 0x361c40980f50606 0x5c2ec82d11202))) (q (q (w 0x24ec14d83f30936 0x10641b0853085a3 0x18242518c471292 0x209436582391202) (w 0xfcc11d82d10372 0x42c2ce893b0536 0x2ab2085c5e511e2 0x1c5a11cc0030116)) (q (w 0xa1425c42d19cba 0x26b40b884c088bf 0x3d46ff44b9802e 0x4da26cc0171c46) (w 0x43422f80d510da 0x266c15380b7081e 0x114c22d83c1082e 0xffc0b884b90822)))) (q (q (q (w 0x4c72283d101ea 0x11b471182d1135a 0x350426c80a1002e 0x26b41688e230026) (w 0x183a050c01708da 0x4de16780d582ee 0xe840308a7500b9 0x2d202ec0831286)) (q (w 0x24043802f07a2 0x1846a542cf87fe 0x3c04183d10166 0xffc05082cf026e) (w 0x11b471189ad02e2 0x1a62030c01705a2 0x168c47240a181aa 0x17645be85cc81ab))) (q (q (w 0x16541968e450b46 0x5c46a08b6d085e 0x386471182d10cf2 0x4de19689ad054e) (w 0x116c33e85a316b1 0x386472281711a4a 0x19ec19689ad1c4a 0x204c56d84da859f)) (q (w 0xf060e288d2865b 0x147a1e8c7cb0cf9 0xdac61544178c4e 0x34dc25e445f8432) (w 0x103c73744b9897e 0x136e68c84f289b3 0x13ce1508a7d1be5 0x1a6228fc30b18cd))))))) (q (q (q (q (q (q (w 0x18263fd86031a86 0x1882307cd810e25 0x42309c6351cf6 0x212a310c323064a) (w 0xa446974627842e 0x1a9622184968cdf 0x117a355c30b0f45 0x3a467a445f8b6e)) (q (w 0x1e64743869e81d3 0x9c01087c48d3f 0x8642db89348d87 0x126c0cf84b88d9b) (w 0x126c75384c08f33 0x95c1eb85248f4f 0x16c5e547ff8b9e 0x3fa2f4c83f0bd2))) (q (q (w 0x1140058bc303ca 0x18161008604902f 0x1c8240cc19f1a95 0xa142a185610362) (w 0x167c22f84c51926 0x20b4391801703ca 0x79414d869f0362 0x1c4a2a1cc93002e)) (q (w 0x241a2b0c0170c22 0x167e075869f002e 0x2d7c03880eb0ac1 0x26341528b4f0016) (w 0x110c2268721162e 0x324c37a81e50b3e 0x2f122b0c0170a86 0x150c64981e5051e)))) (q (q (q (w 0x18ba147c0170d76 0xa3c15281b70392 0x324c0f2870f1aca 0x150c2b086530f92) (w 0x20c2147c0170d76 0x8040a08b4f046a 0x1c5c5ad829117b6 0xa3c64981e5002e)) (q (w 0x2fd2147c0170d76 0xa3c34f871b0bb2 0x3d43be42a5802e 0x1a6414e880d01ce) (w 0x5c35d808d0116 0x1aa458c4543854a 0x131437a87230ac3 0x81c34c8b7f044e))) (q (q (w 0x1aec0f282551786 0x1c74152828f0e36 0x17642634227802e 0x1e82263c62d0e3a) (w 0x131c424859f86d2 0x1c4438e86bb04ba 0x89c00b862d0a86 0x5c316854307b6)) (q (w 0x1c843528596844f 0x1c541fa8b270266 0x20cc00b862d0bb2 0x15442a6859f0e22) (w 0x26410088491926 0x18b4152871d0506 0x89c12c884b0452 0x4ce00b86bb03ca))))) (q (q (q (q (w 0x89e0388a45155d 0xa9411382170871 0x4cc038884b03ca 0x15d400b828f0d76) (w 0x1fdc28c8098842f 0x8a415282170e42 0x4cc03882591096 0x26600b86bb03ca)) (q (w 0x9cc5a782911925 0xa9400b86bb04de 0x5c35d8bdb0132 0x4ce1328d8e8133) (w 0x197a10bc3ef0d3d 0x6c2113c64f1176 0x2d5c34f428f83ca 0xfbe08185cc854b))) (q (q (w 0x196a21cca0b0d3d 0x33fc48d44c7830a 0x1dc36f45199356 0xd3427645438c52) (w 0x2240d2455186a2 0x198c07686ec8b3f 0x1aee4df86e08d53 0x160c6db82090dad)) (q (w 0x1e442ea87968e2f 0x1e4629e8b708efb 0x39bc20588990ab9 0x133459787910d3e) (w 0x176400b86ed0b92 0x2e0c41947918baa 0x1fdc4ba87908fef 0x175439d86a918ae)))) (q (q (q (w 0x10a425580170886 0x384c22b845b096e 0x10a62ec833d063a 0x1bcc3238cd30f1d) (w 0x38c225bc5d9002e 0x1d9c25b87f70422 0x10a43a1879d0c8e 0x33cc0fc820104f2)) (q (w 0x1df41a088f304ba 0x8462ec8b730bb2 0x1d0a214cb730bb1 0xfdc2858e0f0baa) (w 0x115c71884e7097e 0x3a443b343f788a2 0x1754323807907d6 0x1e47488760896f))) (q (q (w 0xfdc25b86cf0c82 0x127c67981c704f2 0x844214877d0bb2 0x384c2ec834111e6) (w 0x84632685d880f3 0xcbc71a831b19e5 0x176400b84bd0852 0x1754320432f9c26)) (q (w 0x175437643f78c8e 0x10a62ec80170de6 0x81c2ec864d065d 0x23cc679432f9c26) (w 0x384c1978a1f1c6a 0x1c1a03cc5d900f2 0x82403c8da90baa 0x1cea03ccceb0efa)))))) (q (q (q (q (q (w 0x1faa197c7430baa 0x12de2ea8663102a 0x19a2367c5b50d3d 0xfdc21484b701d2) (w 0x33ac0d0819f02e2 0x1e603c84b78bb2 0x12123c8c93b0d3d 0x1754334448589ba)) (q (w 0x1fde19e85d889bb 0x1e263c785d50f11 0x20561a084b31319 0x1a7a40fccc919e9) (w 0x257467948218aba 0x17640d0831b0632 0x17543b0482399d6 0x1aa407684dc904f))) (q (q (w 0x137621485d9002e 0x28f2354c07507ed 0x28123d3c3ff0f4e 0x1e9c718482b896e) (w 0xfdc3f1807100fe 0x33ac03c85d90f5a 0x20ac12e84b70efa 0x1764411833c80f3)) (q (w 0x1aa40ba85bc8f4f 0x1c343d6c7a707ee 0x12dc214878500f2 0x1e43d68706905b) (w 0x10a441685d50ef6 0x5ec41d4079896e 0x1e9c66483f719ea 0x12dc2ec80170a2a)))) (q (q (q (w 0x3a23d3c07906be 0x38d450340e982f6 0x3a433187ad88b6 0x384c11f85d9012a) (w 0x20b625b8ceb0852 0xfdc31b8d8f09cd 0x384c3bd8707105a 0x12dc3be8ceb065e)) (q (w 0x1e41af882b04ba 0x2aec679432f8f4e 0x1dee2ec89ab04ee 0xfdc07487ad0cd1) (w 0xd7c19785d50ef6 0x8fc2ec882b00f2 0x12dc67584291c26 0x71c0e58cf280f3))) (q (q (w 0x175438640e9839a 0x193425e41c78e0e 0x209c3b341cb8bb2 0x7345e081ca839b) (w 0x173c2d9869f09ba 0x285c14041cb80f2 0x137421484d90886 0x115c26585048503)) (q (w 0x7144968a1f0c36 0x8045ad8512865f 0x33cc0fc8279096f 0x38c44798341065e) (w 0x1764140869f1066 0x7340e5849f00f2 0x20cc5888e308503 0x103c26e87890b92))))) (q (q (q (q (w 0xc7459a440f8d3e 0x28ec41986bf0fee 0x73403c85d9081e 0xd0417184b6881f) (w 0x1764411831b19e6 0x38c419e8079047e 0x71c207832f1066 0x127c03c85d90502)) (q (w 0x207c30f40798396 0x17640d08171002e 0x1aa43f541cb80f2 0x1e42ec81a102e2) (w 0x295c66a40798396 0x384c03c84288397 0xa0651a869e80f3 0x347c71a82b519e5))) (q (q (w 0x384c479897108b6 0x33ac2ec8079033e 0xcbe55386e080f3 0x1de2207c0771371) (w 0x26c502817101e6 0xcf225bc42900f2 0x5c36084d98c72 0x9b46798ceb1c26)) (q (w 0x26c2ec84b704e2 0x5c31c44dd80f2 0x71a289cceb0bb2 0x144c19e8319111a) (w 0x9b467984290b92 0x1e404d84b704e2 0x384c675845b1992 0x71a214c5d9002e)))) (q (q (q (w 0x1a7c56581cd13a2 0x116c664883b0852 0x9c41368cf319d6 0x1e404d827507ee) (w 0x13ac2ec8017096e 0x10a670981d109ba 0x165452c8a5d09b1 0x33ac00b8429143e)) (q (w 0x12dc138826d19e6 0x384c03c809b0bb2 0x33cc6528cea8853 0x176425b827104da) (w 0x732289c0790136 0x10a412d80711432 0x9d41fb851306be 0x1e404d85d9096e))) (q (q (w 0x24b46f38a1e839b 0x9b46798ceb1c26 0x26c2ec84b704e2 0x33ca1fbc1cd00f2) (w 0x115c282826d0d82 0x12dc1388e1319d6 0x73403c809b0bb2 0x1764675801709b2)) (q (w 0x144e00b84d88853 0x130a2e4c5d919d6 0x2ee42e483370422 0x7341fb842909ba) (w 0x26c67584b704e2 0x73670985d900f2 0xd0413885390281 0x384c2ec80790136)))))))) (q (q (q (q (q (w 0x5c31c81cd01d2 0x33ac28985d919d6 0x18e41a042118bb2 0xcde67585d9002e) (w 0xc641af866d038d 0x116c41d85d90646 0x1364709821119d6 0x9b467580e90a96)) (q (w 0x26c0e6833704e2 0x1e62ec801700f2 0x1e42e640e997ba 0x1dcc33f8644838f) (w 0x5cc0bc81750cce 0x1a2c39f878102e2 0x68c6fa81c6839b 0x1e44bd41a389be))) (q (q (w 0x203445786f08423 0x33c06482110f1a 0x4c4345849b0ee6 0x97e3b2825f0eca) (w 0x68c3c6880d0d71 0x33c09881cd04be 0x22920d1c11d0192 0x1e467187210606)) (q (w 0x42c2e6425f9d32 0x2b9412d431980f2 0xa1418c86f11d32 0x97e487825f05f2) (w 0x18640d18a811bbd 0x1e445f828b011a 0xcde07986f085f3 0x97a1afc0791191)))) (q (q (q (w 0xc840e683f781e6 0x2a5414c8c2f0de2 0x68c1af8acf0602 0x2340df429985f2) (w 0x30bc11888bd1a2a 0xbe439f8a9505fe 0x31c419b43018532 0xc7c0e6825f01ce)) (q (w 0xbe43c08231185e 0x97e39f8299168a 0x191219bc2f907ed 0x17b40bd872104ea) (w 0x9c00f81110cce 0x5c40e68a370c32 0x312c15786f1066e 0x2d1417c8781185e))) (q (q (w 0xc0412f82fb0b7e 0x10e200fc2990e7e 0xcdc3788765187a 0x9bc39086450302) (w 0x2d1412f801f1696 0x1e439f82990602 0x16dc6cf87a2803f 0x1e2a00fc079003e)) (q (w 0x22c3ef88ef1096 0x2a0430c41cd803e 0x7c3f085771d26 0x23bc6bb41cd839a) (w 0x1f620e6c01f039a 0x7943ef425f9d26 0x1864045825b0fb2 0x7c0e681a304be))))) (q (q (q (q (w 0x68e540869e803f 0x14720e6c53d105d 0x2e141b384cb0a5a 0x15946328b97169e) (w 0x35846928a1f131a 0x1c644cd845b1a3e 0x1c3c0b8857f0aea 0x26b4711846d05a2)) (q (w 0x16942e681cd0d3e 0x36620e6c0790e46 0x11c408e81250536 0x4dc2e78a350d0a) (w 0x349433c82cf054e 0x5c44d6846d02ee 0xd9c26183bf08ea 0x347c50f8565170a))) (q (q (w 0x116c2c186711ac2 0x5dc33c8b7d0d8e 0x388c23682d102e2 0x15d44cd4137935a) (w 0x1c6427581b084bf 0x20142bf839b0476 0x73437a85b504be 0x4de4d68e23026e)) (q (w 0x4dc72287cb054d 0x1e43e5413780f2 0x16a4391871304bf 0x1c6214cc7130e46) (w 0x20142bf85dd0132 0x4dc14c8674854f 0xb3e03c8e468533 0x1d543a285a90cf5)))) (q (q (q (w 0x964614814085a3 0x26c61981e51096 0xbe624d807100fe 0x20042bf878f15aa) (w 0xc062d487851016 0x1d9c18b85e318a9 0xc045958729089e 0x126c16782d10532)) (q (w 0xbe43ed4301826e 0x1a342c180470ce2 0x1a043638b7d0cfa 0x4dc16782d10602) (w 0xcc42e643018936 0xcde09b8da08663 0x1e437082d70661 0xb5c19b8ad285af))) (q (q (w 0x29ca16bc0790532 0xa6c10c8d9b038a 0x3554370433191de 0xb5c08e830d0662) (w 0x4dc18b825f0eca 0x1e41e883010532 0x1b8409b858c85af 0x1d641968e20862f)) (q (w 0x347c50f8d991726 0x21fc2e782d508b6 0x374418b811d061a 0xa6409b825f0dc2) (w 0xf4408182d70602 0x4dc33580790206 0x5af 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1581239),(12,123158188458017),(13,8560262142083443318919),(14,900812294585450633),(15,9150517408498885935224),(26,1008920128266493985),(29,7822338328240803946633),(31,52896887902249042893193350),(32,932345737978658880),(33,1982583),(34,1040445325188653191),(35,7084112739684938367008),(37,66497856892333821558685842),(41,102266796204086),(46,8191291231262745960587),(48,999912929011925025),(49,126456320417824),(57,932341341542989959),(60,129),(66,435807790716356108556700885127),(71,136903090692231),(76,127005874454574),(77,1425454),(78,8966045471310599381175),(80,7084252366119948566561),(81,563003285842427929),(83,8486065289286864298016),(93,67707963330605608711839777),(94,563014830714789947),(95,123155772538913),(105,14161469587),(106,68727396507739),(107,75566534713555744942579881),(109,8117409665079062012051),(114,65289816489413132611166344),(116,16644489338),(119,5030639291597622262490015802450088),(120,4722929492202801815581),(125,12215058583),(126,9224435015574619799756),(129,15436529783),(130,66498631664601462463430801),(133,13893034107),(135,100063879888922),(143,68916999808162835327156380),(144,9224430507025847910572),(145,1116994972639232032),(146,12483526683),(148,9187437903399454187670),(149,15571148995),(151,1058470172212813963),(153,4169446089253559164975),(155,133603548954657),(156,8412728724089973891266),(158,8670987650768647348394),(159,576525629999767577),(160,1026919682966642856),(161,1049461873043996824),(162,13825433678),(163,43433863626774),(164,8301958157414907936913),(165,62569069307998209798430854),(166,1121530462668038296),(169,340323079457516809423017677124865271169194),(177,9187523509180333392066),(178,105561438167087),(179,102816619552880),(195,123157785567328),(196,563003285641371677),(205,62871263855890825760309384),(209,842266599142613106),(211,999913480378310791),(212,4543735174600477716932271952494728),(213,102264782848032),(214,1058442131310518414),(215,9224466536920633409704),(216,136901748514982),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(227,999542),(229,8486340043502306934831),(230,864776894657552417),(231,107214464712872),(233,99517682008208),(236,932341891634372743),(238,8634008573885799587975),(240,616563056637804595719997464721),(245,819750800968704134),(246,1035927981531660455),(247,1035923583082487942),(248,1035927981128999046),(249,1035927981531652230),(250,4169432588351288385583),(251,8670987650768647307402),(264,999527),(267,15772401778),(271,837765199746654346),(272,1053937981860438154),(273,1053944578930204810),(274,1053944579064422538),(275,69519949927257542616088590),(283,7674696810111240904840),(284,8486434621845811880075),(285,1126033512673534135),(288,842269349196734606),(289,544751652587908354480348020884),(291,927843786141589536),(294,1099011914909606109),(295,869290946961055897),(297,601709892007997351097147957386),(303,8389574747),(304,71032878224385271357874344),(305,481920898216353809),(308,1004405532851937419),(318,75566829654279947266908328),(319,105564995960976),(320,71335294367430788580393074),(324,4766935776681429146382102515015848),(325,932341341543014539),(326,113812004331655),(327,1121523313359118511),(329,9224218816401206624403),(332,133603548954688),(336,837769598330101906),(337,98967590600794),(338,1058472919313989746),(339,1008928924963364928),(340,8966135555946456694937),(341,1427417854162581457445396562946634865632149570),(342,136348032794746),(345,122059683815566),(351,3758546994),(352,1026921332435419304),(359,1917046),(360,927827293131882528),(361,8966122025356365095050),(362,864774697379110967),(363,601708380629361896230053183567),(366,579410949122545413347697352758),(369,869290396802613392),(370,1008859097048809497),(371,1058470172212961421),(372,806211407468380186),(374,73449143448125039587704966),(375,8965964399369407094918),(376,1121529913046130869),(378,616563056342643179739413627014),(379,842259452384034928),(380,5050921699992237441851436925837327),(384,8966171585845671755932),(391,9224430507024505331858),(392,16644522108),(393,534850549461091679044518412422),(394,824254950418817166),(396,13893034102),(407,837769589873180694),(408,4929207435027282782240381731045530),(409,35738154827808),(410,619041052373453176065584644234),(411,8965982413767916617754),(417,7919394838),(425,6715051742027816812576),(433,8670974130622171545768),(434,102264984453263),(437,1058470169796796589),(439,864791745111449664),(441,10201554968),(442,123155504037921),(444,113263121064070),(445,1121529913650340019),(446,126457663250566),(448,8264979067333490630688),(449,1044962122311278798),(450,531481386784776247),(453,4401807832231444413006250855481484),(458,75264044959200709849923733),(461,136904768757913),(462,927784408554381371),(465,684626314237960224),(467,128657693196491),(468,113263389532298),(469,128656552321162),(470,128656686538890),(471,1116976278525599832),(474,1126029114627170474),(475,102264782946336),(480,105565264421008),(481,8633913992245639692430),(493,113259563843727),(495,5071166969580030378195209380135065),(500,8265145753853265944609),(503,126456052056186),(505,1917051),(509,130306155225248),(510,1117015865776078881),(514,463043376430113066136061206560),(518,463924642990972975),(519,62129319829521),(520,8412728726838417309849),(521,96768164479022),(523,1126029114627039402),(524,14228807826),(525,16242073746),(526,73753441118521034825703580),(527,9224430507025579278504),(529,69823804938909941658673325),(536,465519862336850895076083253388),(537,83570400436250),(541,136355885293748),(543,69520835551155551428149270),(546,70377066643515),(547,109406776320047),(551,15436013658),(558,85772108308513),(559,129207784399023),(561,1053968762011246606),(566,105563586428961),(567,616562149463711930147339354166),(568,481935743771074586),(569,549489187821797435),(575,8670987650768848928940),(576,1007728),(578,134702188298408),(579,8264573726324194410528),(580,98967590600816),(581,819740899390382112),(582,1058442131310518411),(585,15034196169),(586,15034196124),(587,508960090112655377),(588,14832705692),(592,122059750924366),(593,1094477526070583465),(604,564568668182832002702614200473),(611,1008889883777048600),(612,508963388043681809),(614,15705358563),(615,8486511163794399346790),(616,16242262243),(617,16241393786),(619,579424854020289055635369484460),(621,8560329705972183736494),(624,9150620950603217190991),(626,553999935684001830),(627,15101321294),(630,1058470170803527855),(633,544749839051600474697813344396),(637,4464621029225151258671),(642,128108541313192),(643,136355079839911),(644,136355079848104),(645,75264044999737504878420162),(646,1004405533187612826),(647,8633895960799196340278),(648,914297801746956330),(650,106115422724249),(652,7121163874714130718744),(654,5071186779644191149586023313948832),(655,37783101309056312618262587),(661,113257214238735),(663,15906717868),(664,15906472108),(666,563012083076890704),(667,126451823632416),(672,71031291745794801268891670),(673,927841588460568591),(674,873798942822842502),(676,70730536107033769406750889),(677,1026919682631098536),(680,129205704024239),(683,1094498969231777973),(688,4612194984015730008106),(689,16711983320),(693,70730536138562265601663145),(694,134706416484532),(695,136355885252788),(696,73449401725068867697614982),(706,102265050898493),(707,508942496047685664),(708,9150621010532305469537),(709,576527280541990937),(710,3691249690),(717,1035927978108117031),(719,67707483638684205484015759),(720,68727396507755),(723,1013430876330262673),(724,563015380470333469),(725,1089973376619864118),(726,105561035989083),(727,66526963695648),(734,3691249678),(735,62569069307998211073687698),(736,1008912431550955553),(737,616562149832799962598647005329),(739,96768768565387),(745,10201284631),(747,70730425426566026466426927),(749,581901641568037319497951158406),(750,8265145753304180457519),(751,544971292731113504),(752,644071375254183978),(753,69822624243666292723646496),(754,1523835),(755,8966122025356365111451),(756,579425459811472533093126094982),(757,73449401725068868234485894),(758,1116976278525190177),(759,15089733908562725388294),(760,43434400669728),(761,73450656103665879947215002),(762,8228090126223656927371),(763,837722862441324602),(764,136347495702621),(765,1035908187906162790),(766,136354475204704),(767,1008902535140999201),(768,10201784459),(769,80273610948720),(770,127006882013353),(771,15052993570294320398402),(772,58033826412342143390965792),(773,8412526041763293757582),(774,534850550014494001255939178630),(775,58033051536480717282738208),(776,50031738667022),(777,47153420190272548759887888),(778,7969952794534623781000),(779,105562780344367),(781,1121529913650462901),(782,75567051298966948011393192),(784,8412584596254762442899),(785,12483166235),(786,1053922586415644778),(787,8523238035801190285451),(791,71031476240308272547283083),(792,67103057766501668680491147),(795,616563056637872149712663191697),(797,1094503917571096749),(801,564568668108990981562980049041),(804,50583642456123),(805,684627416971264024),(814,8523422696030631985320),(818,75264155671189248107995305),(823,9224466535821323182226),(825,7600923335263932358715),(827,4624946521289839957597139598680200),(831,564568667629312569306548215953),(836,12483747958),(839,869293696008462448),(840,12953550881),(841,10470252679),(842,819735405792378934),(843,837749804301860922),(844,864771402066083904),(845,563003285842886688),(846,9039467613148895076444),(847,1982578),(848,80273610948698),(849,1008886590141939808),(850,977343248056188945),(851,1126034063570518228),(853,1116958682648125499),(854,123155503775833),(855,126455515504777),(856,1026919683100868776),(858,98967590600828),(861,819718360006049814),(862,8966176093294126809288),(865,1058448728514551943),(866,12281921654),(868,9187491972433707212945),(869,8707921671312779993227),(870,1103511113872875695),(871,16845856882),(872,1094477526070108243),(873,8670969628123868012742),(882,1116971881016016912),(887,75263934238194521875161121),(896,2031858),(900,68727597834299),(907,8633913996090305536043),(911,9224218816400468443279),(917,16242229367),(919,50031738748953),(921,12483518599),(926,123157584478241),(931,905307647405645840),(932,10469466139),(933,564568668109008995955985547280),(934,8560329694978275328143),(936,69520319015299891474325521),(945,864793392701112399),(948,864791193677381665),(952,105562780680225),(955,1053942378027475023),(959,819740900195565582),(963,85769423691809),(965,136355684073591),(968,14899699826),(969,515041091312990820105259696264),(972,68917073743772762752163993),(975,8634076139426088599690),(976,508950193299922958),(978,927847086555775009),(980,1026942225639678146),(981,35737282232337),(983,50031738748950),(984,9150422796067836272662),(985,1094503917638443206),(986,43433863675929),(987,545000432608100374),(988,70376663769147),(989,70376932450407),(990,137454793089219),(991,9150625517433353994438),(992,126456723095616),(993,8412670175645416308881),(994,1058448728514674830),(995,100617059221639),(996,100617059246215),(998,4722929486155487862816),(999,50031738937376),(1000,436899195996561463),(1001,128649974784093),(1002,601709890642776143012215996550),(1003,837753100084912186),(1004,16644882551),(1005,50031738748942),(1006,128658297061440),(1007,16644489335),(1008,136354878374007),(1009,481917598943272974),(1010,105562780860449),(1011,8965991420966902775942),(1012,109962371203209),(1014,83572548124705),(1015,73450914551760238665105602),(1016,8302034746649273958553),(1017,71335294344913888814252206),(1018,1597563),(1020,707150362641645626),(1021,80273610948732),(1022,869296994744795292),(1023,71032730835097308901007530),(1024,16644014199),(1025,73753441132048326315131060),(1026,105565331054656),(1027,792729753295634571),(1028,869290946961080477),(1029,12214829175),(1030,1040432131183337622),(1031,1117015865104736310),(1032,1121529912374952103),(1033,1058448728716075162),(1034,75264155680205244596617385),(1035,8523328103945447071883),(1036,564568668182777957857818583193),(1037,136351925067834),(1038,1013429225385042039),(1040,1126024165750882418),(1042,1004406083547447435),(1044,1058448728581857446),(1048,1094504467595583658),(1049,16779059407),(1054,16644874359),(1055,126457260597382),(1057,103916131229862),(1058,15704998011),(1061,1040432130981970062),(1062,70376663900251),(1065,15503745190),(1068,9224489063168194805970),(1069,545000430795939865),(1070,1004408832326475930),(1071,8670987641972487217325),(1077,2040037),(1078,102816619372691),(1081,15033663581),(1082,1126029113016426669),(1083,15906513068),(1084,123159598211216),(1085,563016481592770585),(1088,68727396376667),(1090,128108541452456),(1091,1035927975893524519),(1092,75566534713553545852207242),(1093,1126003273486385203),(1096,9187505493132019597506),(1098,50780788071051228687237254),(1099,38690238436167345779466269),(1101,563012083009683516),(1104,4464643547222281412633),(1105,1053944579265749130),(1108,932341891634348167),(1109,69823804902845401987997718),(1111,53332421304349),(1113,1126029114626760843),(1115,1126029114626662539),(1116,53332421091350),(1117,463901001410535438),(1118,103915594293390),(1122,79169199677487),(1127,7084252354570109820987),(1130,1103501219409182857),(1131,563008783400951837),(1132,96218610016391),(1135,136903694622889),(1137,563012083009781840),(1138,68727664984177),(1140,1013431976446238880),(1142,62125561397265),(1143,1094477526070542490),(1144,1982587),(1147,8302034753246343700633),(1149,1116994972370542650),(1150,119310837670022),(1151,8191286722711960797323),(1152,133603213631638),(1153,1126033512673812693),(1154,576529479901175899),(1155,864754356279836694),(1156,15436054647),(1157,819750799357165583),(1158,12483256432),(1159,10402136086),(1160,2147696665),(1162,100617461899411),(1163,562985691509047322),(1167,4612235520809952845850),(1170,544971293066715168),(1173,563012083009732682),(1174,136905507012789),(1175,106115489833113),(1176,481935743771074619),(1177,571997214079711165617330774162),(1179,43432856993809),(1182,85772108693537),(1183,515043509127709532471063355532),(1185,999913480378343563),(1186,1099011914909311159),(1187,8191286724913869758603),(1188,1094497319091937461),(1189,544997684231815238),(1192,4612194960923368357905),(1193,9150679563924799938729),(1194,43432856961041),(1195,74962366992199753001443526),(1196,5906153527),(1201,563003285641101341),(1205,6604479378817808539670),(1206,562999985160208413),(1208,123708011675801),(1211,109413689245831),(1214,127005875183751),(1215,1035928531555958952),(1218,1099011913835569335),(1219,1121523315976560841),(1220,8486398574354947539078),(1221,68727195000861),(1222,136904701575337),(1223,127005875388462),(1224,1121523315976364201),(1225,9224493566767821938869),(1226,1040455772629491847),(1227,1053944579600900150),(1231,136905574113449),(1232,128108541313191),(1234,8375384821547146109007),(1235,9224493566766748197045),(1237,106114214764689),(1238,123158188490785),(1240,4722929486155488034848),(1241,1121529911972421813),(1242,136905573965977),(1244,508963388043436046),(1245,1053921483010998288),(1246,851278747542053002),(1247,63228026224662),(1249,4722659247085215547417),(1250,12282380423),(1251,74962366992199753001402566),(1252,436899747295928352),(1254,66497856824778177679360139),(1255,8590934071),(1257,75566497648920365718945964),(1259,562985691509030944),(1261,83571206004825),(1262,7600878263533530513437),(1263,1126033512673747122),(1266,7600923345158597246998),(1267,4612194984015730270287),(1270,123708011552925),(1271,4362289177),(1272,1040455772025577647),(1273,900811744359817350),(1274,1049465722005545138),(1275,9187577554025263325362),(1277,8120844313),(1278,106115422748829),(1279,1094503917571113162),(1285,8590876763),(1287,116009685147786),(1289,601709892008019879543866613935),(1294,544757697290793403921059741836),(1295,136905506881717),(1296,127005875314838),(1298,74962366992199753001500882),(1299,1094504467595583690),(1302,927843781712404495),(1303,127008761258150),(1304,819750801304248454),(1305,136355885252797),(1311,1058470170937868475),(1312,1058452027854921882),(1313,10133700622),(1314,133603213631654),(1317,8560329705972183711912),(1320,9187505488733100589209),(1321,648580475258642513),(1326,134706416484541),(1329,9187568546275514810568),(1330,563013731606028348),(1332,1058458625931436205),(1334,9224214307853508649130),(1335,1126034609567867034),(1338,999913480378474635),(1339,9224493566767822184658),(1341,136354476007629),(1346,107212048482320),(1347,102265050628110),(1349,1094503917571096746),(1350,4722875425365692776465),(1352,8412728729037172129949),(1354,1126002723327918234),(1355,819754099772031030),(1357,1126033512673779925),(1358,106114617442449),(1360,1040428282691068039),(1364,8191286724913870004363),(1365,14564352146),(1367,8633913992245169733770),(1368,8633913992795529773222),(1369,1044962122311000233),(1370,1121523865665396945),(1371,1116994971833991184),(1372,68917073685218818287411345),(1375,68917073752772812697968785),(1376,8117414157133615882380),(1377,67078128934977),(1378,7121294492848293650486),(1379,70427603630808318149271692),(1380,128106460790951),(1384,999899180485656630),(1385,12483297398),(1390,873796744135131270),(1391,75566829861463123251609746),(1392,136905574105255),(1393,127005875363990),(1396,8523413684433464967302),(1397,1116954837042126938),(1399,121509860958346),(1400,1008859097451601967),(1401,69823731201487537983242392),(1404,1117015865373171770),(1407,4169256924873861890073),(1408,67708037248197291483988110),(1409,468430991397412911),(1412,127008760782983),(1413,16241868923),(1414,68917073748277462763585693),(1415,4624946529753796700167508703051933),(1419,1121515066753458342),(1420,68727396507707),(1421,1058470170803527819),(1422,113259361722383),(1424,43433863675926),(1425,864744460675186720),(1427,123158188392481),(1429,12214788186),(1430,616563056637867653262143127709),(1432,927847080649941007),(1439,837768498281513018),(1440,16643973210),(1443,56826413423925238221193362),(1444,1067475719784079514),(1446,1982592),(1449,106115422855328),(1450,1040455772562309254),(1453,1094503917638443174),(1454,14832787602),(1455,6862977020473640075402),(1456,9224214306203972616334),(1457,85768417288283),(1458,15436046438),(1461,136349106495504),(1465,106115422920864),(1467,4612194978517701885969),(1472,1103488024061411484),(1474,8412728724089973784721),(1475,96768768532615),(1477,873798944836411558),(1478,7084369429468723765280),(1479,123155772473377),(1481,134705611301043),(1484,1094503917571219657),(1485,1121523315976298665),(1487,74961924229792541808378024),(1488,954879133305340103),(1489,60150922525369571753476231),(1490,136353267245134),(1491,136904701575369),(1493,1013423729169260689),(1494,8486322025807343861928),(1495,136355079921832),(1496,1058449279075877039),(1497,123155503849561),(1499,106114617516192),(1500,128108541386920),(1501,117112015798416),(1502,134702456807590),(1503,1053965468308422745),(1505,96768768655499),(1507,1121530463943221474),(1508,128104850071694),(1510,531481386784776214),(1511,16643973232),(1513,927841585306673206),(1515,873798944970449034),(1516,7121262966551994310710),(1517,127005875372207),(1518,136351656706170),(1520,7969808679346547925128),(1521,927841582420713487),(1523,123159866613912),(1524,106115020071065),(1525,106114214731921),(1526,563012083009585200),(1527,544988887132012576),(1529,508942495779250208),(1530,8590876779),(1531,869294794446397585),(1532,43435071758361),(1533,9224489063168194543794),(1535,137454725931214),(1538,126457662636103),(1539,12282093703),(1541,1126033512673271955),(1546,1117019716348870822),(1547,9224430507025914781835),(1549,43435071553553),(1550,1103480874954039442),(1553,100617462005907),(1555,1053967119656853683),(1557,1126029114626900138),(1560,8671005664617467879563),(1562,113259362353226),(1563,85772310077578),(1566,1094478076094898346),(1567,137455330025667),(1568,4612194984014454849553),(1571,124806650757288),(1572,9150625516330956480680),(1574,1026919682631073959),(1576,106115422871725),(1580,8965959893570219761815),(1583,106115489980585),(1584,4612194984014454841361),(1591,133603213631623),(1592,8412557571358731862166),(1593,8412557571358731853959),(1596,1004415979554709657),(1597,544998782937538582),(1598,16711819465),(1600,9187491977930661314694),(1606,1008908577555087382),(1608,1126029114626941098),(1609,127005875388591),(1612,43433863675930),(1615,8671010152272834715817),(1617,123708011577497),(1621,65425706844174),(1623,409871000759697425),(1624,9224218816400804126867),(1628,26391433494545),(1629,3984978655114472939567),(1631,122609439457433),(1633,1008905284121591904),(1634,102265050628118),(1635,102264782405655),(1636,12215058455),(1637,1008919579114192929),(1638,869297544165040273),(1644,12885901430),(1645,13087752347),(1646,4612194984015327404091),(1647,8966176069101918019757),(1650,869297544030847121),(1651,123157517123680),(1656,554661217604986372478236524689),(1659,1035911484024561697),(1660,9187523497083960484006),(1661,137455598461123),(1662,837765197866467350),(1663,106114483200145),(1664,56630218186766),(1665,8744693534779314937998),(1666,25840670949393),(1670,837770148085809267),(1671,9150625516330419536014),(1673,1058442681200550027),(1674,932341891634380939),(1675,1040455772562309263),(1677,70729798237268071574225031),(1678,571983612963016482072044199968),(1679,136905574064281),(1680,9187573052624927580329),(1681,562985691509096480),(1683,564568668182813981154997411985),(1685,563012080190840849),(1686,9224435015574619824334),(1687,1126033512673460370),(1688,4612230989720387510304),(1692,69823805015482679726301350),(1693,56826044448500371395133588),(1694,25840670941201),(1695,564568668109027014758045581457),(1696,68917073752787108832157841),(1697,4612194960923368480800),(1698,37783101309053013278023727),(1700,123708011577489),(1702,616563056637872157411526312093),(1703,14942159963120948363279),(1705,8966176092742692946054),(1707,1126029113016328365),(1709,8671005664617468125323),(1710,873798944836411561),(1712,136904701452441),(1713,409871000759820320),(1714,1089973376687399081),(1716,534853270023877722919169892497),(1717,123153624801369),(1718,66801121247810366739685512),(1721,7121280980950168445073),(1722,1121523314097250473),(1723,16644980855),(1726,12483264539),(1727,4722803382617142419488),(1731,1094478076094898330),(1734,8523413688831578595462),(1736,837748698682490902),(1739,83018429882400),(1745,999912929817378960),(1746,32437740740622),(1749,1053965470590263392),(1750,66498779342142890883367052),(1751,1058448728514699406),(1752,837748700830187535),(1755,128655075237994),(1756,869297544232149137),(1759,105565264421038),(1760,6862625694617493258272),(1762,1103514962096447634),(1764,7600923351755667136544),(1765,53330676473882),(1766,75263934283225015423197216),(1767,8265145767050023076014),(1768,12214550551),(1770,9224430489429634793606),(1771,837749804301860987),(1772,5792966772361025167496),(1773,9664684048),(1775,16241393782),(1776,56825306493165181198278796),(1777,1053965470992777249),(1778,1094501715594895529),(1779,9187528013879472496808),(1780,1035933474257379361),(1781,7084207325725359611937),(1782,864793391291703329),(1783,62871558931738411075223692),(1784,5030616993865470451630607920750618),(1789,14228807835),(1790,7084360466806669582369),(1797,918831641232777354),(1798,7600923349562013057078),(1799,116561924391024),(1800,1126033510593151158),(1807,105559626563617),(1809,105563586494497),(1811,107215268880409),(1813,123158187950113),(1814,67706967116343191293632608),(1815,126456051982426),(1817,616563056637872157411526582429),(1818,1121515067424448672),(1819,409871001162571793),(1820,113256207958097),(1823,783676368243613728),(1825,8633954479007049834522),(1827,15704522870),(1828,4612235521361185693788),(1832,1008911882129981473),(1833,1022419930287661190),(1835,68916999808162835058630795),(1837,7084198286085813821478),(1840,1008906376451637281),(1846,96768432914478),(1851,1121523315976249390),(1852,100065758937102),(1854,619045284241105712912612556968),(1856,1121530462735163553),(1860,123708011520145),(1861,1035927981531652239),(1865,1040445325121503367),(1866,1040438178831802414),(1867,75566350250608711869808815),(1873,8188248129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456161 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c3a289dd0cf5 0x49216bc49b026e 0xb5c180811d0662 0x1e456982d7066e) (w 0x16443a8810861b 0xb4c06482ef1902 0xa6c2e78a450592 0x1f6403183310d26)) (q (w 0xc0409b82d7061a 0x5ac17c812285a7 0x2ffc09b82d10aea 0x132c11d81250936) (w 0x48e2e7830105a6 0x48c0b5c5e5038d 0xb4c26585cf0476 0xd743df41238602))) (q (q (w 0x2ffc07782b10d4e 0x2b240ed84cb0b9e 0x83c09e40ef9aa6 0x2ffc4ab8120827b) (w 0x139a090c4cb0b9e 0x2ffc509809b0916 0xb460b585cf0936 0x202c59585a90ce1)) (q (w 0xb4c09182d10b06 0x194a091c1370602 0x5fc28c42d1898e 0x127c0b8845d06ea) (w 0x6424f800105a7 0x226a16bc49f0002 0xc0c56286e116c6 0x36dc405833d0dda)))) (q (q (q (w 0x160c0b88017176e 0xc340c282a6861b 0x37f216bc2d7093e 0xb3a186c26f04e6) (w 0x22424e42d785ae 0x70c23f43178002 0x15945c283510c3a 0x158c24d85cf0b2a)) (q (w 0x1bb42b086d6865b 0x160c6db880b0e2e 0x9cc137860a8663 0xd7e03c83ee866f) (w 0x1c621e8cd0116c9 0x2eea1f7c63d0302 0x13ac1e143f78936 0xd962e7836515be))) (q (q (w 0x15340f38b0904b5 0x10641b282fb0ae2 0x355c0918ac102ba 0xa0c0a0856d0462) (w 0x12b42e7827f0782 0xd5c1008505096a 0xe3420383bd0762 0xad40d741e78936)) (q (w 0x79c4b88c7914ba 0x158c24d85cf1a3e 0x2ad410083f70962 0x15b42a689f083cf) (w 0x9fc1e083791926 0x79c00b8d1f12fa 0x2ad4100838d0a0a 0x27d20f3c3f70936))))) (q (q (q (q (w 0xb1427b427f8a9a 0x3d420c827f0aba 0x173c4be83790c1a 0xe3425a84b10936) (w 0x2c74696846286cb 0x3574163809b0a9a 0x15b41b285051342 0x79c1fb83e50b9e)) (q (w 0xeec1ab84e71a3e 0x126c1cd838d080e 0xadc4e2831286cb 0xe341b281c50562) (w 0x12c425a839b1a3e 0x2c741e8835e8627 0x36407f8b870136 0x48c101811b0232))) (q (q (w 0xf9424d8a630a0a 0x31f425a81e70682 0xc4c258859909ce 0x160c706436587ee) (w 0x126c1f984f90b9a 0x12d40f3834100f2 0x289c18984b10b32 0x31f420383b10776)) (q (w 0x46a0f3c3650936 0x15b415b8115003a 0x31f41b2898d03ce 0xfdc25a84b11a3e) (w 0xade03c89ce83cf 0x2d320e6c1cd0de9 0x238c39b431380f2 0x1d2c1a68743065a)))) (q (q (q (w 0x16642b284f9170a 0x158c25683e51a3e 0x79c20080950202 0x4ea04ac4b10626) (w 0x2b0411e815d042a 0x79c19f812283cf 0xef45348d5710ea 0x12b42e783bb0762)) (q (w 0xc6c09141e7896a 0x337c0a942158642 0x126c2e78213042a 0xadc28786e082a7) (w 0xc4e0758c1a847b 0xc6e330863f0e36 0x2872196c49b0cb9 0x1e429d433f8642))) (q (q (w 0xc9c071804a86cb 0x29140918565053a 0x7140e18e35058e 0x14144d0872b0206) (w 0x166404a84b5095a 0xe3663e84b10b2a 0x13ac1e183310135 0x14341ed81e7098a)) (q (w 0x2e141ca82c90aba 0x30406280c3018e 0x25424d80e30026 0x159c2b185cf035e) (w 0x15942cc838d0a02 0x18a2062c4b10b2a 0x5f45c280471c6e 0x20142c1864f0dba)))))) (q (q (q (q (q (w 0x396a071c80b1656 0x185c0e889bb0f56 0x302c5c28b55061e 0x26c08e8cdb0e66) (w 0x9fc11d84230486 0xf9424d89ed01c6 0x139c04a84b5095a 0x159c2b185cf035e)) (q (w 0x15942cc838d0a02 0x31606284b10b2a 0x3140918b530ff9 0x12d42e78567035e) (w 0xe3428085950ac6 0x10e02184b10b32 0x1e447880c58b9a 0xcf411881ae81c7))) (q (q (w 0x12d42e783411c6a 0x165407185670ac6 0x8c450e41e78962 0x19420342338466) (w 0xcfc0b5430f80d2 0x126c2e781af061e 0x2542b184b5095a 0x15942b3804318fa)) (q (w 0x79c09184b10b2a 0x1e4062404381c6 0x2d942078dda812b 0x140427380950902) (w 0x25625885990086 0x1d0c3de88e30c49 0x383c004800f0026 0xf942e78401170a)))) (q (q (q (w 0x166427c8c7d0ac6 0x12c42ca80e30aca 0x25402181c310ee 0x25665786408087) (w 0x2dac40d8e3706dd 0x10c2f285cd1682 0x17945ee807909ce 0x10c2b786a7188e)) (q (w 0x2ada062c0790b9e 0xa4416480e712aa 0x17945ee40e380f2 0x38c187c07903cf) (w 0x15d412f40e389ce 0xcc602187230e42 0x3741c7801d0229 0x187a00ec1c517c2))) (q (q (w 0x7419fc18102fa 0x31407187710662 0x48c02184b50962 0x3161988712803b) (w 0x18d43b08d2b0df9 0x1c12071c7130ece 0x1d446be84cb17da 0xcc603b89370fb6)) (q (w 0xcc440089511035 0xf943b1818104d6 0x1b94273804301c6 0x7242b786a7018a) (w 0x179402185cf003a 0x35dc0b5401d80f2 0x79a00ec01d0086 0x1e4021801d002e))))) (q (q (q (q (w 0x1814223809a803b 0x2eec00e40c584e2 0x2d042e6401d8936 0x376c0218bdc81c7) (w 0x18ec09041e780f2 0x173424d88f116ca 0xf2c1b48d010732 0x10c3ef81e700ee)) (q (w 0x1dc1e4807907ca 0x1f7c72383e503ce 0x79e27380790086 0x1a7c4fd86d10b15) (w 0x1e407582db18f6 0x28cc20c898484d7 0x179c4808d8701ea 0x10c24d81231776))) (q (q (w 0x1c040f38017003a 0x2c8404c43318086 0x5ec22680eb087e 0x18b439086530aea) (w 0x9ac30f436f802e 0x11c400426b8c8a 0xf2a1c6c01705be 0x168c11d84cb180a)) (q (w 0xe340e388f107e6 0x742e7826b00ee 0x79c273836f067e 0xcc424d83e50086) (w 0xcc41b7833f0746 0x139c0f380430936 0x7dc13485e4803b 0xfec11781c70246)))) (q (q (q (w 0x126c2e78d2d08fe 0x9a603c8e47096a 0x1efc283897706f1 0x1f643ef883d0706) (w 0x7420180430936 0x9ac1348dde84d7 0x30144a5426980f2 0x2d9427085a30f46)) (q (w 0x23c41f984810996 0x132c6bb426b898a 0x9a413585cd0fb2 0x1e424d804309ce) (w 0x85418f8c468663 0x2ebc27a81e90bd6 0x5c04e81231bca 0x7420180430936))) (q (q (w 0x9a426684d106a2 0x139c1358bdc803b 0x1e4134849b0086 0x1e543848704813b) (w 0x131404e801d13ce 0x9a4198804309ce 0x139c134826b01c6 0x7603c849b0086)) (q (w 0x9ac00e8bcf0b99 0x126c02184e704d2 0x9a413582ad00f2 0x1e424d804309ce) (w 0x10e0c0863c803b 0x186a04ec8310d3d 0x1fc39240e38996 0x9ae148869e84d3))))))) (q (q (q (q (q (q (w 0x1a7a148c2950d3d 0x159c34f4295852e 0xab62b4869e852f 0x1a7a198c5550d3d) (w 0x156c34f436f8ab2 0xe362d9869e8707 0x1a7a1cac4cb0d3d 0x153434f43998fce)) (q (w 0xf262a9869e8747 0x12a21e5c5470d3d 0x1e425243d180f2 0xfee20a869e87ef) (w 0x1a7a201c53d0835 0x1e42e2440f8a9e 0x106e03c84a6882b 0x1a7a211c53d0b71))) (q (q (w 0x159434f429b8536 0xa7e14f869e8853 0x1a7a14ec29d0d3d 0x216434f44399022) (w 0x111e4d3869e887f 0x1a7a22eca250d3d 0x1e444b44638f66 0x129603c884c88ff)) (q (w 0x1a7a253c9030d3d 0x1e407844a993be 0x12b6513869e81e3 0x1a7a155c0790555) (w 0x287c34f44b18d4e 0x12de4e3869e896b 0x1a7a265ca9b0d3d 0x1e44e144d1978e)))) (q (q (q (w 0x13764ff869e89b3 0x1a7a26fcb990d3d 0x1e45fa44e197f6 0x143e35e869e8a0f) (w 0x1a7a289cc6f0d3d 0x30f434f4519928a 0x14e6522869e8a5b 0x1a7a29dc9530d3d)) (q (w 0x1e42c5454799f6 0x153e4c2869e8a9b 0x1a7a2a9c9b30d3d 0x264c34f455595be) (w 0x156e697869e8ab3 0x1a7a2aec0790f71 0x348434f45619516 0x159603c8d7e8ac7))) (q (q (w 0x4fa2b3c53d1aed 0x14f4395413f80f2 0xaa6154869e8ad3 0x1a7a2b6c8030d3d) (w 0x1e43dd45778c76 0x169629e878a8b17 0x35922d9c53d1615 0x1e42c445b58a7a)) (q (w 0x16e6605869e8b13 0x1a7a2b8c5710d3d 0x17cc34f45c58bd6 0x1736708869e8b93) (w 0x282a1bdc37b0d3d 0x23bc34f45d580f2 0x6be0d7869e8bb3 0x1a7a2f3ce7d0d3d))))) (q (q (q (q (w 0x155c34f45eb987e 0x17ce509869e8aaf 0x1a7a302cc590d3d 0x24b434f460d96b6) (w 0x18e64a4869e8c33 0x134e29e807909a5 0x1a7a31dc0790f99 0x14f4478424d849a)) (q (w 0x9f613e869e8c7b 0x1a7a176c2ed0d3d 0xbbc34f46459202 0x133e03c84ce85df) (w 0x1a7a178c2f10d3d 0x94c34f464d94ee 0x186e30d869e84a7 0x2a322d5c53d0b55))) (q (q (w 0x107434f465d80f2 0x1e429e8b4c883b 0x128e251869e8cd7 0x111230ec61d0d3d) (w 0x1e44d8444580f2 0x19be337869e8cdb 0x1a7a33cc7ef0d3d 0x14f46e2467b8faa)) (q (w 0x8ee11d869e8d03 0x14f603c853d1bbd 0x1a7a03cc0791209 0xa6434f4137826e) (w 0xbe617c869e8533 0x1a7a180c3010d3d 0x48434f40ef81de 0x48e091869e8243)))) (q (q (q (w 0x1a7a13fc27f0d3d 0x54c34f4215842a 0x38e071869e82a7 0x79e25e81e70985) (w 0xfda2bcc579038d 0x1a6c334468590e6 0x9cc137800c8d3f 0x1aa602b89cc8d4f)) (q (w 0x1ae6073880d1ba1 0x1af6560813b02b9 0x1b820c5c18b098d 0x110c1fb44c78baa) (w 0x1b0640e81c68d7f 0x66a363c33d0db1 0x60c371419b806e 0x33945b9811e8da3))) (q (q (w 0x1b9612f86e0823f 0x18a420084c3103a 0x5c40b981750c9e 0x1b8a200c6710de6) (w 0x1006338840102f2 0x1f7c372c6e50de5 0x190c00e8d408e03 0x5d432786e30c52)) (q (w 0x1b9c200817302f2 0x1254200c6710dba 0x97c68f87de892b 0x1b9c5c2842f0dc2) (w 0x5d431486f30dba 0x47a321c1730c9e 0x9dc196411f97d6 0x1f7c0818341096a)))))) (q (q (q (q (q (w 0x13045f585d504be 0x100432186e10de6 0x193c0ba86290dce 0x19c40b8849502e6) (w 0x193c37085a30d82 0x1bcc24a867102e6 0x5d40bb86d882eb 0x35b426141758ce2)) (q (w 0x2fa45ec41778822 0x5d473086d904ef 0x125673086d88803 0x10022eac0dd17b2) (w 0x2bc05a806702ee 0x5d40b886dd0dce 0x53c19c84948803 0x1b620a7c17502e2))) (q (q (w 0x2940b88e610682 0x104430a8b84814b 0x1b7437383bd014a 0x2f62052c17502e2) (w 0x41424a83bd8646 0x1b74373811b0f52 0x2afc2ea817502e2 0x1b9c20080a5015a)) (q (w 0x2960ba81710dba 0x1b6419c8beb1589 0x2afc052809f1cc2 0x1b9c36e817102ea) (w 0x2b60a48410813f 0x5c405b83bd1bc1 0x2fac310410582ea 0x1b6408280970672)))) (q (q (q (w 0x1a5406480ad1cc2 0x27c0ba86dd0dce 0x5c408880210236 0x2c07f4097814a) (w 0x5c40888021012e 0x2afc7304097814a 0x1b82052cbd90db2 0x1e637886f300f2)) (q (w 0x5d436e86e70149 0x19c0bb814e814b 0x5c436e86e7016e 0x27e04b809f02ea) (w 0x27c0ba80dd0149 0x33c1b74097812e 0x37c0a88d3e813f 0x33e5628494814b))) (q (q (w 0x1b9c0ba86dd157d 0x37c0868d3e820b 0x5d2086c0391522 0x41404b8037019e) (w 0x41473086c6812f 0x143a04bc09702e2 0xd9437486eb09f2 0xf941338d0118c2)) (q (w 0x23dc37684c70dbe 0x242c3718799097e 0x2b145db86b70306 0x5c436e86e7067a) (w 0x25c31481750de6 0x1da2067c0970ed2 0xe3c08d4105812e 0x1ea404b8171080e))))) (q (q (q (q (w 0x33c1dc86e70dba 0xee424984088293 0x1b743738149161a 0x526067809702ea) (w 0x52436884911031 0x1b7437380cf020a 0x33e04b862902ea 0xd0412e8c4115a1)) (q (w 0x1da43798171098e 0x1b7c04b86290dda 0x4e40b884be820b 0x33c06f86e70dba) (w 0x2a420a4c10502ea 0x1b9c09c81490fe2 0x33c06f81710dba 0x18a4368810502ea))) (q (q (w 0x2edc54b4097812e 0x1b64067cbe91012 0x5c465f849b1cc2 0x33a082c09702ea) (w 0x424a817502e2 0x19c0bb40cf812e 0x53e01b80af0293 0x2c07f86c10231)) (q (w 0x5de01b82730126 0x4140bb8149016d 0xdc37986e10b46 0x33c04b801d029e) (w 0x1b9c36e817102ea 0x104405281128293 0x1e437440a580ce 0x80408c84f508b6)))) (q (q (q (w 0x9401180a5016e 0xdc0a781490042 0x5d40b886dd0dce 0x8e04b80cf003a) (w 0xfac4dc80c50dd1 0x1da42a18ca30dda 0x41436f80230c52 0x2b144b84023819e)) (q (w 0x8c06781750ed2 0x1b5c412809280f3 0x16443f1801b0746 0xe427f87931496) (w 0x130c04e8a910dd6 0x20743ef81030af6 0x8c411a86e50282 0x1b743738dbf04f6))) (q (q (w 0x974011801d02e2 0x2f8c0ba807904ee 0x25c06781050d6e 0x1f7c2bd84b48037) (w 0x116c25a40a5903a 0x37ec2638638818b 0x114c056806702c2 0x1b7437384ab0822)) (q (w 0x1e4067809702e2 0x2f82056c17501ba 0x2b42618a910072 0x1b9c00d826f152e) (w 0x740ba81710dba 0x1e40118097019e 0xe433b80b68037 0x1b9c05684c31522)))))))) (q (q (q (q (q (q (q (w 0x740ba81710dba 0x6c03c8097019e 0x1a546fd809e815b 0x131c229845b1466) (w 0x564261816100a2 0xe4017810d1522 0x2a5c03280b70166 0x8c03c801b015a)) (q (w 0x25c2e780cf003a 0x5d40b886dd0dce 0x5f46a486d88037 0x1c02011c01b0c9e) (w 0x5f436c402f8c6e 0x6c327802317b2 0x8c0bd86288047 0x1b8a011c01b0c9e))) (q (q (w 0x6c327802302fe 0x1b6419186908047 0x8c00d864f02fa 0x13fc1af401b82ea) (w 0x1b9c2618a910b32 0x168c00e81970dba 0x8e38086f30dc2 0x1bb407184c505b9)) (q (w 0x9cc1378a970bce 0x35d203cc6e10dce 0x1e449f8aa111fa 0x114403382110dd2) (w 0x8c22d84571122 0x173c0cb86dd0dce 0x168c24d86df003a 0x8e38086f30dc2)))) (q (q (q (w 0x37342618ba71521 0x126c36f80230d6e 0x1b7400e81970036 0x2392011c7010dce) (w 0x168c37680230206 0x168c26986f30dc2 0x349a011c6f30dc2 0x65c0174079832e)) (q (w 0x8e37386dd0046 0x2552017cb0f03cd 0x275c37940979992 0x34ac314409f8036) (w 0xba056c6ed0046 0x126c0cc8e330a16 0x1b6405686f2805f 0x1b5c36e86e7005e))) (q (q (w 0x1f6c370402f8046 0x1b5c00d802f0a86 0x71a017c7010046 0x6c28a80ad808e) (w 0x1bcc2d1802f05be 0x150c73c40cf8dc2 0x6c36e86e7165a 0x33244aa846e820b)) (q (w 0x1c0408281e708a2 0x33c01186290036 0x19ac3678832819f 0x25c36f4105805e) (w 0x18a40678193020a 0x117a011c01b0046 0x375c0e34097872a 0x4c6f5872c819f))))) (q (q (q (q (w 0x3452082c009001e 0x37a43b5410d841a 0x5262e08b268227 0x53e35181830029) (w 0xf42063c0c71041 0x2f24305416187ca 0x5de1a986e282eb 0x1dca0f3c5dd0131)) (q (w 0x233c39142358bf2 0x21ac41e42678b0a 0x1d6c2d1878484ef 0x3e213bc277038e) (w 0x1a8a16ec0090026 0x2c9c04183239bd6 0xd96201879086a7 0xe3e04187c307b9))) (q (q (w 0x23c1dcc7d9038d 0xef6066810b01f2 0x2cfc1f5c57f0ab9 0x7042fd86a10a32) (w 0x3dc0de81b9037e 0x10642018425077a 0x206a0e0c0cd069e 0xc645a083bd8f5e)) (q (w 0x13dc0dc808f051a 0x283c06680e70382 0x126c55580788383 0xd3c00c8e23067e) (w 0x5203cc277019a 0x3dc05086a31572 0x7040c2818100f2 0x5c066834f0082)))) (q (q (q (w 0x23fc0ac404184ee 0xc1a98b2700be 0x1e600b813702e2 0x166027805902b1) (w 0x1e60b884bd00f1 0x22f42e38d690019 0xf7402f804b02b2 0xd4c59380bb062a)) (q (w 0x16403c849b0002 0x10642018427026e 0x5c0b88aab16ba 0x46a03cc2770006) (w 0x133433740a18152 0x43468988170a96 0x173c18a80a11a2a 0x126c30080010116))) (q (q (w 0x109c555887904ee 0x126c06684030832 0x13342ad40a18082 0x344c5ed80bb858a) (w 0x28443c80ab1786 0x334201841907ba 0x1804000808b0b9e 0x96a050c0410936)) (q (w 0xe9402d884b0176 0x126c000808b0142 0x100c02086010b9e 0x165c1dc40a1819a) (w 0x18c4425828b1772 0x10941ae8aab0216 0x16c06680a10832 0x364202ac04100aa)))))) (q (q (q (q (q (w 0x26c6628059031e 0x180403c80e700aa 0xd9420c842716ba 0x15606680410142) (w 0x2aa404d89471b21 0x39c050836500aa 0x334020860100f2 0x15613b838e8083)) (q (w 0x1b3c41986270001 0xef43b240798f22 0x206a050c4250b2a 0x67426140bb9be2) (w 0xff4050419d87fe 0x1e421280170b2a 0x2aac0ce84410aea 0x20fc041840b06d2))) (q (q (w 0x2d74201841906ba 0x2dac2d0863e8143 0x1d430841c18c8e 0x7040c080990dea) (w 0x4dc3f2805909ba 0x16600b81710ee2 0x64c0ac804d1095 0x331408e80710136)) (q (w 0x1640b4816d1b22 0x2d7424d8d1f06ca 0x109421383610806 0x18c467e40598832) (w 0x343c1e48c9282b3 0x56400083d903ca 0x5c593835d10f2 0x1e441ec807882b3)))) (q (q (q (w 0x1e42ca815880f3 0x109441f80a100b2 0x2aac20c840306ba 0x33401480f901ce) (w 0xd3c2a240598082 0x334020802900b2 0x1666b587a28083 0x1e613385850de9)) (q (w 0xf741f1849b10f1 0x26c2cd8cb88143 0xa942f28ddb0d86 0x26a0acc029004e) (w 0x56412e86171152 0x71c13b8799004e 0xeac01382a50206 0xd3c00180a106c2))) (q (q (w 0x106407f80290042 0x3ec0668b5d0806 0x13cc66241598082 0x4ec03684a90292) (w 0x1b0c114851b0ada 0x69c0008b8700e6 0xeac1c681590812 0xc07d80e70142)) (q (w 0x3fc0108029004e 0xd742018b5d0082 0x33420c842506c2 0x1ce3d8872080db) (w 0x13342ab40a18f6e 0x1d943db87568277 0x1dbc06a877482b3 0x10f20d3c75701ab))))) (q (q (q (q (w 0x39c0ac888100b2 0x165408181a70206 0x102c1f183ab054a 0x8401480270006) (w 0x106421283610806 0x1b45558b5d033a 0x10406680ff01f6 0xc09d8d1a80b3)) (q (w 0x12d413a80a08277 0x9dc0ce8001066e 0x2840c381c68143 0x142427a813b0d86) (w 0x236419b84b50fbe 0x67402c8001170e 0x1064201835d00da 0xa40108aab16ba))) (q (q (w 0x39c07f80fb004e 0x9dc02080cd0816 0x1d8444388ec8053 0x37bc1b340418c6a) (w 0x20c02a83a1009e 0xe0a02ac2770f86 0xd9a02cc38d099a 0x9dc09c406d84ee)) (q (w 0x3ee13b89328143 0x117209cc2771121 0x9dc008413b84ee 0x3613b800c8023) (w 0x2942003c277000d 0x9dc25b415984ee 0x70613b86b0833b 0x31ca12dc2771709)))) (q (q (q (w 0x9dc596426784ee 0xa2e13b8d4084eb 0x2afa146c2771a99 0x9dc63842c584ee) (w 0xb0613b82c086cb 0x395a1b3c2770b91 0x9dc548438f84ee 0xeae13b860a8743)) (q (w 0x179a0d7c277035d 0x9dc2f943bd84ee 0xf6613b83de8793 0x1f0a0a0c2770281) (w 0x9dc0f043dd84ee 0xf7e13b84d683c3 0xbd2200c2771899 0x9dc0b142f584ee))) (q (q (w 0x100e13b863682c7 0x19e2204c2770cfd 0x9dc310441184ee 0x114e13b84b8884b) (w 0xcda196c2770659 0x9dc17c433784ee 0x117613b86a685f3 0x5d208fc277023d)) (q (w 0x3740ab417584ee 0x1db42d0876e81bb 0x5c67342778eea 0x1641b7446f9b56) (w 0x160c079834280b3 0xd1c1a284728687 0x10a403643478b62 0xe54495873488e7))))))) (q (q (q (q (q (q (w 0x125626584b08927 0x1cc225bce530655 0xd1412f857f0926 0x1d0439c87270692) (w 0x1b3c1a186db0476 0xd141a386f6868b 0xf545af43458e4e 0x156420f8c17035e)) (q (w 0xe341ca856313e2 0x15ec1a2434783ca 0xd0c36286da8693 0xd0e1a2863d0692) (w 0xac424281530541 0x12c41ae819c8543 0xe342e8855b0542 0x7a423181fd072a))) (q (q (w 0x156a0cec005054a 0xec41d984bb0542 0x1874214858f00da 0xe340ce84d109fe) (w 0x1423181fd072a 0x67615281e90012 0x15542ad837b01dd 0x482077c38d072a)) (q (w 0x2c129836301c6 0x85c24d83c901de 0x118c0fe839515d2 0x57a077c19d054a) (w 0x1fcc14e85b9018e 0x2bbc28b81b505ce 0x22240fb834d0752 0x36b2063c38d0476)))) (q (q (q (w 0x3072090c41916ba 0x7de0ae815f0326 0x129c1d084ff0add 0x105c090833103ee) (w 0x19bc20f804f00b6 0x31c007800b1166 0xe541c6849b0246 0x5c0ce846303fa)) (q (w 0x85c15280ef03ca 0x12a414e81b2809f 0x58c09d40ef86b2 0x10641ca838d076a) (w 0xdc41c383a90016 0xe541da856100da 0x486027834b071a 0x484254837b0c99))) (q (q (w 0x143a0cec395071a 0x142401581b3074a 0xe5429881c3182a 0xed42b0809d0696) (w 0xe34090835d009e 0x2e7a0d9c19d072a 0x14c464882570386 0x2c14e83a907aa)) (q (w 0xed42b0809d0366 0x484254835d009e 0x2760ce8395071a 0x1b2090c0a11a59) (w 0x6761a58371073e 0x6ce15a822b064d 0xcc409d858f0a1d 0x13c1ca838d1742))))) (q (q (q (q (w 0x140158ba28457 0x2e841bc81531042 0x263425d81af0962 0x13c1ca838d0c36) (w 0x2e8409d422b8456 0xa041ad813b8456 0xe34090819d01fa 0x12b4027834b072a)) (q (w 0x126c1e784ba8243 0xd8426584a701fa 0xe541c684ad0242 0xd8426e40fd809e) (w 0x48604e80fd0a2e 0x1b41df83bb0275 0x48407e804f0696 0x145c1ad84dc809f))) (q (q (w 0x85a04ec09d01fa 0x13e04e804f0936 0x894110823b1461 0x7ac47e898c813b) (w 0x358421840fd95d2 0x48c0fb84af0742 0x3f400b823b0366 0xac421f80fb0ba2)) (q (w 0x15c026855b0832 0x12c4001800f0016 0x794112404d9066 0xe8409140fb8476) (w 0x13fc036885d078a 0x8bc11680091496 0x74110809d0386 0xd9a07ec04f01f6)))) (q (q (q (w 0xbcc17580fd03b6 0x156c20c843f0aaa 0x3ec2e88833075a 0x9f207ec04f009a) (w 0x16e42ab829f0a1a 0xe8419d81228243 0x4ee00e806d078a 0x13c41c480b10479)) (q (w 0x15bc273813b09fe 0x724117822d117a 0x92c12881210446 0x14009809d03b6) (w 0x174400e80fb01fa 0xfcc419804d075a 0x1b2026c4b1009e 0x1a5a04ec013174e))) (q (q (w 0x7a435086251262 0x2e0409140b18aaa 0xba07dc24d095e 0x3ec16483f3056e) (w 0x145aa804d0346 0x106420780cd1bf6 0x13c126849b094e 0x3ec248809c805f)) (q (w 0xbc21f8821053e 0x4ea04ec4ab094e 0x5041168853145e 0x8545a38b49009a) (w 0xe84349404d865a 0x48a066ca2f16aa 0x3ee25783a1067a 0xe3c278802b0731)))))) (q (q (q (q (q (w 0x33407d849909fe 0xac419682150936 0xae255898d049a 0x4740158e430e51) (w 0xe9c23a8555009a 0x93441082b10936 0x10fc27384ab131a 0x27402784a7005e)) (q (w 0x3c05888528057 0x8ec5d381230742 0x139c04e802b002e 0x12ac027802f087e) (w 0xa4a015c4a708ea 0x8c413d402f863e 0x394c2ad404d927e 0x144c14d86cf0262))) (q (q (w 0x2c60b38706813b 0x87410982670369 0x2d8454a83aa819b 0x7b207dc2191b5e) (w 0x382c0e1822d04ae 0x70c130406f80de 0x4862b1809a81fb 0x77c4cf83a3058d)) (q (w 0x4ee595844f1322 0x1c4c3a284050135 0x5c085829b0946 0x67609d81c70bca) (w 0xcca0d9c4431799 0x131438984e30a66 0x376c2dd88211356 0x125c1fb840b0cfa)))) (q (q (q (w 0x1d5c21e896307a2 0x173c6e881b309ce 0x1d9c0e8813b038e 0x6740fe85990886) (w 0xb5422d800083d7 0x26c19d871317e6 0x4bc615845f137a 0x173c3ae81eb1726)) (q (w 0x71c1f985e50386 0x164c2cc81f90276 0x4be0ce86e103fa 0x25c02784df1b9d) (w 0x16642c98429025e 0x71c1f985e503fa 0x1404306412f8276 0x2c8c13c804083d7))) (q (q (w 0xe4c102825d09b2 0x26c0008dcf0cb2 0x1063ab86e10886 0x1c4c31a83030cb9) (w 0xe8c138827305f6 0x10410c845f04aa 0x33240d940418b9e 0x1020d9c4e708b6)) (q (w 0x6742c981b30852 0x4bc0f5875d0bca 0x10609d81c707e6 0x16620d9caff0dc1) (w 0x258c33e40418082 0x125c38986351b72 0x432c844b0366 0x139a0d9c09b0eae))))) (q (q (q (q (w 0x26c3b381b31606 0x1b8427c82011052 0x7ac3ae819d0082 0x71c2f283f3025e) (w 0x387a020c7610276 0x743ab8171176e 0x1c4c0be8658825f 0x130c28183a08277)) (q (w 0x676091845b0b32 0x2edc09d812f1c56 0x4be02081710e52 0x7422d8e350339) (w 0x9e43f641b38002 0x4bc0d9813b0682 0x106394804102e2 0x160c49e831d02d5))) (q (q (w 0xd0413c833d0036 0x18b2097c171002e 0x7b619f865302f6 0x844057874d0e31) (w 0x1c8c09c85a300ce 0x126c00e81710e1e 0x7e40f6817d08ae 0x2be46f820103fe)) (q (w 0x22ec1b484f519ed 0xc9c0d8801b12b2 0x4e403f8067143a 0x114405786550ca6) (w 0x237c10084430956 0x70c0e2825d03f2 0x7b424d87a502e2 0x13d41328226815f)))) (q (q (q (w 0xc9c47e86630362 0x2b1c50e87e90062 0x115c09c8067016e 0x70c0e284ab08a2) (w 0x194c32a849b003a 0x9402f80928363 0x140c1cb80b5016e 0x10a424883a10076)) (q (w 0x6c4012c5950986 0x126c00e865500fe 0x7401240938246 0x23f427a40258936) (w 0x2dc56387e90062 0x4e410880670e32 0x1c8c2d1802508ae 0x740b8817d0e1e))) (q (q (w 0x24c0f6849b0246 0x26c3d281ed015e 0x5c4020849b0246 0x960978019025e) (w 0x33da018ce270ca9 0xfcc3ee80938422 0x28743f483271052 0xc409c8067016e)) (q (w 0x9cc46c88fd1aea 0x12ac228845703da 0x6400e849b0246 0x4bc0b881c3038a) (w 0x15c42a440af804a 0xdf40aa85631736 0xec2818397016e 0xc424883a111b2))))))))) (q (q (q (q (q (q (q (q (w 0x48c26188df03da 0x7140b8801d0936 0x2bc00c85950852 0x242012c12f004a) (w 0x9645c3831706a6 0x5201dc0011786 0x3c38780b70302 0x130c0ce81510012)) (q (w 0x464060803b003a 0x80c100811b01ca 0x38d421c85990852 0x5c40e181c50b2a) (w 0x4141ee403b804a 0x9cc01b8089016a 0x40b8849d0bfe 0x115422d8001176e))) (q (q (w 0x960b880250076 0x14e401dc063038d 0x7e41f9802506be 0xa9c04f8046815f) (w 0x324c0e3880b0b06 0x164c0578b9b0746 0x10412e82710402 0x40a04fc3f3004a)) (q (w 0x71c057c0630476 0xfcc04f8665099a 0x127400080250b9e 0x2d62f2803a813f) (w 0x27c2b180251b5e 0x12dc33d40b78002 0x7142a884ed1762 0x158c01280b50386)))) (q (q (q (w 0xd040c8877e8183 0x9402080c1002e 0x22c0468071013e 0x424e80b707ae) (w 0x19ec25b82fa816f 0x117c046808b0746 0x2d42a88daf0432 0x2dc13882010b26)) (q (w 0x424e809f0ac6 0x940e181c50b9e 0x1d0c057825e813f 0x48c0c9819d06a2) (w 0x26342cc82011946 0x173c04f801d08b6 0xb3a04fc0250082 0x942e784cd015e))) (q (q (w 0x77c67c84f4815f 0x160c16740b78a02 0x48c24d80b70046 0x20541af40c1815e) (w 0x3061f980c1002e 0x1ac072c9590045 0x166422181c304f2 0x394091406b8402)) (q (w 0xc1d683c500d6 0x13d40b1836911fa 0x14bc057812b016e 0x7e424d801d0386) (w 0x8042cc84ab0886 0x3ac2a0406b8182 0x17942d183730eaa 0x126c04f80250082))))) (q (q (q (q (w 0x11c48440af80d6 0x2bc0e340c18a6e 0x94035804f0182 0x365c16440af8082) (w 0x1202060c29b0136 0x3965b28ddb0992 0x10e4414412f838e 0x317c0cc84b30652)) (q (w 0x70c0e28271176e 0x26c09784e682a3 0x5c744810302a2 0x1ae035804f015e) (w 0x69418e855d0395 0xb2057c0170206 0x6dc291808707a6 0xca436582eb053e))) (q (q (w 0x7144d58bf7093a 0xcec1a080170386 0x80c05785cf0f7a 0x10ac2c98ae100b2) (w 0xcec1a080410842 0x70c29887bd0822 0x27c0358be70b9e 0x26ac037838a805b)) (q (w 0x7cc7458003015e 0x11841c88393040a 0x14c43de8411005a 0x1040e185cf17ce) (w 0x8fc04f806b002e 0x1dd2016c33b0682 0x1be2d18373027e 0x40c0208087838e)))) (q (q (q (w 0x263404f806b002e 0x40c043402d805a 0x10401681f903d6 0xb604f806b002e) (w 0x158c043c10302d5 0x2be00b802d0136 0x36bc18e859f0939 0x26c5db8c5f015e)) (q (w 0xb6035809f005a 0x160c37188b90ce1 0x1044d58cc9038e 0xfcc04f806b002e) (w 0x2bcc08140af805a 0x8042c981c70852 0x6941a08e3505c6 0x1ac1f98017093a))) (q (q (w 0x4be057802d013e 0x164c1d184db06bd 0xc7419d89d30402 0x5c0e185cf025e) (w 0x692097c02d07e6 0x4bc5db8c5f063a 0x2be04f806b015e 0x7142b58b9b06bd)) (q (w 0x1a94376412f802e 0x40c2c1898d0c52 0x4bc04d85d7038e 0x7140578d73002e) (w 0xfcc03580250386 0x173c24a402d805a 0x202c34d86e2815f 0x110c0bb412f8b06)))))) (q (q (q (q (q (w 0x5442d182b682a3 0x556020802500d6 0x5543ba813f0cd1 0x9402081510b06) (w 0x1020a8c06b013e 0x19a40358775027e 0x5563c7857f013e 0x23c16380cb05e9)) (q (w 0x55405b81df1442 0x27c0358be70e86 0x1a6c1c040b782a2 0x55604d85dd0197) (w 0xa7407c82cd03ae 0x110c01680250536 0x23c04f8041016e 0x3e60a8806b093a))) (q (q (w 0xc0c5328af10665 0x157c2ee80cb05fa 0xbd42c9809b0192 0xb240fe81d705ba) (w 0x127404780f9058e 0xb401280410b9e 0x2f9c0a880b70886 0x1d0a05bc09f00d6)) (q (w 0x32e32a872d0146 0x9941c089d70fad 0x26c2ee81550d5a 0x1c342bf844481f3) (w 0x32c6ae80f90f1e 0x166421c82010a72 0x9402081c3131a 0x2dc016806b013e)))) (q (q (q (w 0x193c2c18880805b 0x19a4405813e816f 0x27c035802d0eea 0x28c05b40cb8082) (w 0x32c012809f005a 0x32c2d18ce70082 0x96020806b005a 0x177a020c7df059d)) (q (w 0x1c743768641031a 0xe54270409f8f36 0x1e8c4b584e08147 0x127c2e5806e816f) (w 0x1dd4065c7670202 0x9426886b502a6 0x172c2ce8557016e 0x3b41f985e50c7a))) (q (q (w 0xa241378c34816f 0x1e8c2a980250d6a 0x110442d840b08ce 0x179431e85cb0ece) (w 0x301407682bb07e6 0x3e420686d481f3 0x32c3ba849b0eaa 0xe543c780b7098a)) (q (w 0x35a065c63d07e6 0xdac0d78daf07ae 0x2da06bc55709da 0x11ac0b740b78196) (w 0xfca065c07f079a 0x11941fb40f9809e 0xc7c19081ae8203 0xaaa0a8c5cf0b8a))))) (q (q (q (q (w 0x14a41f68e4909aa 0x2efc5d9837f0d5a 0x79c0c583f70836 0x11ec24f80170b46) (w 0x15fc27141558686 0x5de6118d0c82c7 0x1634038811d01f5 0x1a3c1a040fb8b7a)) (q (w 0x24bc5db84248317 0x11641d0418d8322 0x67615b86ec8333 0x6962c18481038d) (w 0x1c720ccc19908a5 0x1e44311801713de 0x2820d8c1a50dda 0x72e26084bd091e))) (q (q (w 0x72a0d8c1b10cc5 0x11644f941998332 0x45408882cb058a 0x36414e8013000a) (w 0x69437681b101ea 0x64c0b881aa8223 0x672088c7910222 0x2f5c331419d8902)) (q (w 0xa74005801302fa 0x6960ce80170e3a 0x29c0d5c2f90fb5 0x29e38381c7179e) (w 0x69405381670181 0x139c3ce8481033a 0x662053c7610222 0x19ac05340c18326)))) (q (q (q (w 0x4462be853c814f 0x5ba07dc5b701f5 0x108c2e841678a56 0x1d844c5879c82df) (w 0x71a0ccc0a70d0e 0x4dc3ce84810b52 0x66405386870ec2 0x96c0508406814f)) (q (w 0x13044748c7d0852 0x2860cf845b1a3e 0x29e05380170339 0x66607a829d0591) (w 0x10ca0cec1850c75 0x69600b871d0332 0x46c25a80370911 0xa5414b82b8806f))) (q (q (w 0x66a0d8c4250912 0x19c1fc81b104f2 0x26c0b3803702b2 0x1a1c67f80d9031a) (w 0x5e438e86630c82 0x5c40c2817f0306 0x29c3b780130b1a 0xde0d286ed01e6)) (q (w 0x19e0e281910315 0x56632081830b19 0x376408a8a7b11a9 0xae41568cf10192) (w 0x19c2128489052a 0x64406c801302b2 0x1dbc01b88af0d0e 0x6943768761014e))))))) (q (q (q (q (q (q (w 0xce40648d3a806f 0x70c67f8325112a 0x64406c8005006e 0x29c3b788af0d0e) (w 0xde0d286ed0ec2 0x19e3768dcb0e39 0xdc331817f0b19 0x1bb4053876f00ce)) (q (w 0xd0c2f74037834a 0x29e1a1860680cf 0x1762064c3431a9d 0x22c301409d813a) (w 0x566367823a822b 0x8ca0b3c1c50a91 0x7240a941798392 0x35e2e780d682a7))) (q (q (w 0x71a0c1c5731141 0x15d4561418b8aea 0x6466d28674831b 0x18fa0cdc3f50c55) (w 0x16d414141a59a0a 0x15a40e341b1802e 0x75e2d281c68397 0x26b423684091c45)) (q (w 0x21140e341df82e2 0x7ae31e857883cf 0x12d422380d31555 0x14ec0d9840281a7) (w 0x334190831f0d6a 0xb2443685c50c0a 0xa6c3a185390a26 0x19a43ba8647013a)))) (q (q (q (w 0x5f40c281370302 0x33600b872302e2 0x1c8c18181650665 0xb220b2c09b002e) (w 0x59414d851305de 0x181448785d882cb 0x59414d82c901ce 0x15d42d640cd819a)) (q (w 0x59639087130e36 0x25638380950ec1 0x6ce32c83130c69 0x1940cb82370861) (w 0x7de3ec816a83e7 0x179400b818b0e41 0x1e54099809a83f3 0x15d45e7804f155e))) (q (q (w 0xc0b584e70ace 0x7e40fb81e9180e 0x4cc40d81c68267 0x2d040e341338bca) (w 0x48c0c9811883f3 0xb343e486810d5e 0x347c07b845b138a 0x4cc002801712fa)) (q (w 0x1bec5fc86508233 0x12ac157815a83ff 0x2ef458b8e81138a 0x56e09987331086) (w 0x14a40d98cbb198d 0x5c18d809502da 0x10c204ac09b00fe 0x7cc0328033009a))))) (q (q (q (q (w 0x160e48005032e 0x140f68095048d 0x126c00e804f09ce 0x5c09181190e66) (w 0x4cc344857b004a 0x301c0018b5f0136 0x15fc67b80628007 0xc0ad832c800b)) (q (w 0x48c012800503d2 0x4cc00b86890af6 0x51c04c40038232 0x194c09680eb0f82) (w 0xc37a87110e26 0x126c00b85e50232 0xc0f485388007 0x18f40e540058cd6))) (q (q (w 0xc01385390067 0x19140014027800a 0xe0028033004e 0x85a002c0210f8d) (w 0x16cc26940278006 0x78c00287c5009b 0xb143314005804e 0x1f940c2817d0ede)) (q (w 0x9e38e873b0f0e 0x107a04ac1850e45 0x8645744119988e 0x1a842c184a48267) (w 0x1a542e6838d0c4a 0x3cc1614147836a 0x56e143857d03a2 0x6e40ad834b09ed)))) (q (q (q (w 0x1a5c34a8147036a 0x15ec05e415b8576 0x5c34c86a10ff6 0x1a5c0da815b0dba) (w 0x8942bb821e817b 0x6e405e814713e2 0x2f60da834d0696 0x18920a3c2690491)) (q (w 0x2f417682130a0e 0x56c51f822082b7 0xd341a581b913e2 0x56e05e81b506ae) (w 0x13dc10581fd0801 0x4ae1a58ae90256 0x20820d9c57d0949 0x18940d986cf0522))) (q (q (w 0xd3c0dc81330256 0x1a5405e81b50696 0x89205ec6a102b6 0x7ac2fd412b9112) (w 0x1b3c1124133817a 0x7540a3415b871a 0x81c1e3809b0d2a 0xd340ad812b05da)) (q (w 0x17ec09981b9036a 0x4fc3504147817a 0xaca0d9ccbf0c96 0xbb434a82070bc2) (w 0x6e41a6815b0256 0x26c05e85fb0266 0x72e0da81470e4a 0x72c24d81b30d45)))))) (q (q (q (q (q (w 0x1a542c081470e4a 0x4cc0ad812b05da 0x17ec0da834d0372 0x942a3412b817a) (w 0x33c2e7820b039e 0x208419882b10afe 0x17ec1a781b90b9e 0x33e09581b5017a)) (q (w 0x17ec34b83eb0d41 0x7ac0678791017a 0x4c05ec0bd0bf6 0x4ae571809a819f) (w 0x173c114823105fd 0x51e5ed809a8267 0x56e137826d164d 0xc3446c8085000d))) (q (q (w 0x5c44d68b271bd6 0xa5c1b741b38002 0x340a741b5852a 0xe34051400d800e) (w 0x53e557809a8147 0x1dd20c3cded030d 0x60434c4095812a 0x22404d41b9802a)) (q (w 0x73e2f687208397 0xb420eac9db0cb5 0x11c12f41e385a6 0x18ec0f5c01703d3) (w 0x7f615b864e83e7 0x196c32c837303e6 0x75632d81e303aa 0x7520f1c1e30cb5)))) (q (q (q (w 0xb9437f41f38896 0x7560f981d50407 0x5c16f80470ead 0x97c0f981d50eea) (w 0x7560f987570eea 0x754371858301a9 0x6a06ac1f30eae 0x168c39e81d5856e)) (q (w 0x3540f987570eea 0x7ce08e891081ab 0x1652102c5670a79 0x1bea103c5cf14de) (w 0x1ebc47d421f8e5e 0x7ac3d142218eca 0x3a416f844d0eca 0x1e8c07585a30442))) (q (q (w 0x5b20f5c44d0eca 0xfc315422185f2 0x5b404d807100ee 0x884031855d1642) (w 0x12d40d78003095e 0x19ac03585cf0886 0x36c40b6403f81aa 0x65c11080630aba)) (q (w 0x74221803f0986 0x19ac06a80170246 0x3ac24d821f007f 0x71a03bc0d503d6) (w 0x1d14110821f889e 0x3ac2f2849b00ee 0x1de06a866b03d6 0xcba111c2b70dad))))) (q (q (q (q (w 0x1794111855d0b06 0x88c59581c68447 0x1de2f280eb00ee 0x48c0d78e530a19) (w 0xc25a829b02b2 0x88e03585cf002e 0x1ddc0d781a119c9 0x11c36f804f096a)) (q (w 0x173c2c181031016 0x88c16f806b0936 0x168c05b86f28343 0x684112c1c7016f) (w 0x3ec04d42278446 0x71c1f9822b9642 0x89c37087451656 0x89e111849b01d6))) (q (q (w 0x35422181eb00ee 0x62c33340778cd6 0x8b603b81eb86e6 0x160c21b803f0c9d) (w 0x126c03b86570cb2 0x19442ae822d01aa 0x71a01fc0770cb2 0xdcc116803f0342)) (q (w 0x35422180770cb2 0x5c074403f8cd6 0x1e8c0e785a300ef 0x68601f844d0eca) (w 0x1bd40e384350c91 0x130c23a80170276 0x354221801d02e2 0x8b601f817d0bca)))) (q (q (q (w 0x19f425a8cff035d 0x110c2e7813b0fda 0x19ac06a806b007e 0xfc11681d4845f) (w 0x894117422d8bca 0x88c00d858302e6 0x35433581a1045a 0x7ac0d0c03f0886)) (q (w 0x88c3248650844b 0x19ac2c184350036 0xfc0b884c308ea 0x68432c8443003a) (w 0xdcc0e3822501aa 0x3561d7803f8342 0x1d9a0d0c03f137d 0xb6c0d0822390f6))) (q (q (w 0x35401f8017120e 0xb6435d41a181d6 0x31ec11142259992 0x68401f8cc9044a) (w 0x15d403940d581aa 0x42c0e380eb002e 0x11c0664073893a 0x71c16f80171682)) (q (w 0x35424e810b00e6 0x157c205854e80e7 0x33616d89fb0a9a 0x35406680730405) (w 0x5c03987150ee6 0x3a4039c0170032 0x4fc3b241a18bca 0x88e1ca88aa8407)))))))) (q (q (q (q (q (q (w 0xe62112c13f0dc1 0xddc1e980a31636 0x28e1ca82230aae 0x133c07d81830135) (w 0xb6409f87290146 0x12746648203044a 0x68403987df01aa 0x28e03987df059e)) (q (w 0x1d5c21e84690b19 0x28c37180e901da 0x28e03987df007e 0x28a06ac32106cd) (w 0x1cc3ef81a702fe 0x28e2d1821080e7 0x5fe3b287a30f1a 0x1c4c39180a30e31))) (q (q (w 0x1ba405b82108147 0x3340b541838dc2 0x60c02780170146 0x13c3ec817f009e) (w 0x1d12066c073040a 0x71c0b580b70456 0x3b42c182bb0936 0x1c8a066c073019a)) (q (w 0x24c05140ed82fa 0x4ec07685a30127 0x81402780170147 0x24a076c073019a) (w 0x26a049c13b016e 0x19f4666848109f6 0x1fb43a2817306da 0x126c05b85e516ca)))) (q (q (q (w 0x3b40e380930036 0x81402787d902fe 0xcca049c073019a 0x3361858d631d2a) (w 0x334385853b02a1 0x1e8c3b285cf0a8e 0x1d4c37880030de2 0xadc18087210936)) (q (w 0xfcc0bf8205039e 0xfcc03b80730126 0xfcc0c540738126 0x1a7a039c09300e6) (w 0x7aa049c659007e 0x84432f407380e6 0x1cc2e780d2819b 0x1b407782a481db))) (q (q (w 0xd341cf83a507a6 0x173c1ca8577130e 0x5541db413b811e 0x324c3008adc82ab) (w 0x1d846a1809b15c6 0x1bf43b38729011e 0x3234039813b02aa 0x127407681af00c6)) (q (w 0xb407585cf054e 0xcb209dc0730cd6 0x34e01685cf01a6 0x4ec031822109cd) (w 0x3ae075866b00e6 0x3b40d781f30a19 0xa6c039802d0b9e 0x27da075c66b01d6))))) (q (q (q (q (w 0xb0414b855904d6 0x18ec02340ed8b9e 0x1b84371880b0277 0x8c09141558b06) (w 0x160c075815502fb 0xc6424e40eb8cd6 0x5641a8815082ab 0x554091800302d6)) (q (w 0x5aa016c073005a 0x19ac016415581d6 0x50c2c9402d81d6 0x244408e82070842) (w 0x1cc14b816b0aa6 0x12cc06d8aaa8287 0x5ac11385530956 0x19ac03981430246))) (q (q (w 0x3ac0e340db81d6 0xafc190888a82ff 0x1d9c16a81890cfa 0x84c38987570dc2) (w 0x5ac0bf83f300de 0x173c0d780eb007e 0x19ac012802d01b6 0x1fd40e3402d80e6)) (q (w 0x114450e80690272 0x89c10a84ab0966 0x6bc016812302aa 0x1cc2e7802501b6) (w 0x11ca016c0eb0cd6 0x29b2034c987073e 0x173c2fa82550732 0x21cc4e440db8416)))) (q (q (q (w 0x4e618585e281d7 0x3b40ea41558ede 0x6407c8073004a 0x11440bc893e81db) (w 0x5e603284c308ae 0x5e42558ba70741 0x7b4018801d01da 0xb40b880191c46)) (q (w 0x5fe039866b004a 0xb60bf80a30059 0x74c2df86a91145 0xcf42378685032a) (w 0x18e40da836f0676 0x1184210842d0aa6 0x17ac27f84eb029a 0xa5c30c80e3015e))) (q (q (w 0x19ac03985cf096a 0x4ba051c03f093a 0x1342097c13f002e 0xfcc1ca857700d2) (w 0x4bc3948b2b038e 0x942e780a3035e 0xb400b849d0cd6 0x339a034c03f00e6)) (q (w 0x1b8c2c1806f80de 0xb400b80690eae 0x17940f98a4080d3 0x50c0e382a307e6) (w 0x9400b8103027e 0xb403480730cd6 0x28c03787568147 0xb403480170206)))))) (q (q (q (q (w 0x1b7c46b867080d3 0x160c4058db70046 0x13c07c81c71656 0x19ac01680170936) (w 0xd7c051c06900df 0x1d12097c02d002e 0x4bc05b8b65070a 0x126c05181030306)) (q (w 0xb400b803f00d2 0x12d44428618807f 0x26ac7164069804a 0xb4c05f837507d2) (w 0x28e01f8171005a 0x160c05bc0f9038d 0x1be03780a2817f 0x1ac25a8de70c31))) (q (q (w 0x28c03780730cd6 0x4fe6ed81c6825f 0x33fc2f282110d05 0x4bc0d7813f19ca) (w 0x1ac037817302f6 0x6c2c1866b0146 0xb400b803f02e2 0x196a016c0730b9e)) (q (w 0xb40f1802d0126 0xb41b984d2807f 0x11c0d5864e80df 0x19a432c80730b06) (w 0x1bc01f849b0cae 0xb41b981c7005a 0xac4d28662808f 0x5c40f680ed02f2)))) (q (q (q (w 0x173c0278661008e 0x195c3348659003a 0x1bc03581230936 0x334039803f005a) (w 0x7f201fc02d06e6 0xb41b9803f002e 0xfe6988766805b 0x22f2023cc910ffd)) (q (w 0x1b8a035c87507ae 0x4c4017406f8f9e 0x1ce57c8dc0805f 0x4c1a680bd0a49) (w 0x173c10780468127 0x1d7c3e98564808f 0x1fc2de80228147 0xc6c640bd8916))) (q (q (w 0x4400640cd8936 0x2edc0a48b8f049e 0x5c454e802d02e2 0x1e0038b54801b) (w 0x2008c0bd09cd 0xb1a006c02d001a 0x2f633581e504d6 0x19c4076c47d0ac9)) (q (w 0x160c59586e30dae 0x1d94076868a825f 0x4c62ba85fd0e16 0x6bc14e82290b7d) (w 0x4c40128c9317b6 0x4bc0f280bd10a6 0xb4000866b0b9e 0x98c49d038e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123160269013145),(1,123710024900743),(2,1058469619772547207),(3,69823804938906642385535142),(6,123160269168673),(8,1013432523919056928),(10,657604719695413264),(11,1581239),(12,123158188458017),(13,12214255649),(14,15101321425),(15,9150517408498885935224),(17,123707273224246),(18,136904164319346),(19,122058676502561),(20,14161666199),(21,75566387139613603042926706),(22,1826968),(23,1126002723327811731),(24,107215269855265),(25,1884275),(26,1008920128266493985),(27,80821755969562),(29,126456320442400),(31,4464517425542262612000),(32,16644915382),(33,1035907085978050593),(34,1040445325188653191),(35,8670987650768714457261),(37,66497856892333821558685842),(38,1523827),(39,129208120254578),(41,102266796204086),(42,524949145873950733104911097995),(44,1099004767009914994),(46,8191291231262745960587),(48,999912929011925025),(49,126456320417824),(51,1841990940500246534),(52,1121522766019207282),(53,75566534700045495950500013),(54,116561924391106),(55,8264961052936726077472),(57,74961665795174893823148064),(59,16644579450),(60,105565599793213),(66,435807790716356108556700885127),(67,15436562614),(71,136903090692231),(73,9224430507025109172358),(74,123158188228641),(75,1058472918575865970),(76,127005874454574),(77,1425454),(78,842273747042017394),(79,74960485185565617835221040),(80,75263934305749618281095282),(81,1053900593431011360),(82,1013409983864447095),(83,1837523629186318408),(86,7084112741334205808672),(87,1099002568859394162),(88,100617058910266),(90,15436562464),(91,127008693469298),(93,5030616993865470451630611880181786),(94,127005875413167),(95,127008693436471),(96,8302034746099048358041),(98,1121520014421336178),(99,39050656752935852997346944115815792754),(100,1823983689890152463),(101,4538308913134047715350),(102,8523413699279623479471),(103,107213860454534),(105,75264155680205243925495922),(106,56523739206624817309761650),(107,8670987650767372279922),(109,552179897323401420741041766514),(110,56826191963904516446953612),(113,1121525515335147634),(114,1035907087387451439),(116,16644489338),(117,8264843959895968981024),(118,436899195593687069),(119,619038331810635589948493840498),(120,563009333156601885),(124,127008693510258),(125,1058448728513765408),(126,8671005642625155195053),(128,4538335941330089541659),(129,15436529783),(130,123158390112289),(133,13893034107),(134,932341891634405515),(135,100063879888922),(136,942135),(137,1035951072483262497),(138,7637740256724490698864),(140,9224430493829963284648),(143,67404735728989130095534225),(144,9187537021624724111406),(145,1013432524591038578),(146,12483526683),(148,9187437903399454187670),(149,127005875159086),(151,8264979114618598121504),(152,69823731228494838673391648),(153,1004405533120503962),(155,105563586183201),(156,571986937804168339576255373344),(157,7084112739685341290528),(158,8670987650768647348397),(160,98967926169768),(162,13825433678),(163,127005875372078),(165,62569069307998209798430854),(167,8633913987295756763182),(168,552179897323437446788677681266),(169,74055377434543204695646322),(170,4685791274220790040938196865867808),(172,124257364795506),(173,1008903635055517729),(176,114905475383328),(177,57181517660198),(178,136355146891328),(179,8634098645877877235881),(181,1523830),(183,128657760141427),(186,1049437680969285774),(187,837770147146129523),(190,8302039241451532861494),(195,1008911882130513953),(197,999545),(198,67078330261569),(200,7084252321034669391886),(204,100615582802034),(205,6862837375895211745338),(206,563003285842698299),(209,842266599142613106),(210,8633724803119682158618),(212,4543735174600477716932271952494728),(214,1058442131310518414),(215,1125998874433224818),(216,56221802917644587175641203),(217,4543811930510576313066541720281121),(219,873796743799586950),(220,7084207329024163233825),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,98968060395688),(227,999542),(229,113809185431598),(230,864793393506025505),(231,1116998270905679905),(234,12214812705),(235,136354877882483),(236,932341891634372743),(238,8634008573885799587975),(239,7637825850408325840929),(240,75263934238195623400808593),(243,15704998006),(244,864759854039253024),(246,105563317993505),(247,1035923583082487942),(248,1035927981128999046),(250,4169432588351288385583),(251,16644882618),(252,16643997786),(255,7600896311466272440367),(258,2031731),(264,999527),(267,15772401778),(271,15436038234),(282,136354475212893),(284,8486434621845811880075),(288,842269349196734606),(289,544751652587908354480348020884),(291,927843786141589536),(294,1099002568859426930),(295,869290946961055897),(303,8389574747),(305,481920898216353809),(309,100617462112370),(314,75263934301253165546471581),(315,128657893802080),(319,9039954061839685836914),(325,8302034753245873905809),(326,75263934305757314929655965),(327,1121523313359118511),(328,102816485367922),(331,136905640812658),(332,105563586183232),(333,102816619585650),(334,100617327632498),(340,8338932724650881523826),(347,999479),(354,8302034738949739716753),(359,1917046),(363,128657826521121),(372,806211407468380186),(376,1121520564311597170),(379,842259452384034928),(391,16644522166),(392,16644522108),(394,824254950418817166),(395,1008928922346332303),(396,13893034102),(401,8265006116423945207841),(406,8523409194577598709928),(407,837769589873180694),(409,35738154827808),(410,619041052373453176065584644234),(411,810745251450986638),(419,616565172479349845807320129650),(431,15436529786),(434,842273747176325270),(435,6936818041063652671602),(439,1126034061355532402),(449,1099002567986659442),(454,16846250098),(455,8228090128972100378763),(458,129208120270962),(460,7158178972145177116786),(461,136904768757913),(462,927784408554381371),(464,1013431425616593053),(465,134705409581170),(469,810744151738220686),(476,16644882554),(478,75567051222393106338218098),(480,105565264421008),(481,8633913992245639692430),(485,138005152817266),(488,53332220182560),(492,619038028841328940492120096921),(493,113259563843727),(494,954878033860771985),(495,70729023460508926341406892),(503,1035933477075992609),(505,1917051),(507,53332488683552),(509,117112149532786),(510,1117015865776078881),(513,75263934305749616066535569),(521,96768164479022),(522,563017030879117372),(524,14228807826),(526,73752703113646798684782706),(527,9224430507025579278504),(532,136905641074802),(541,136355885293748),(551,15436013658),(558,810745251450986635),(566,105563586428961),(568,481935743771074586),(575,4612208499212188868637),(576,1007728),(579,8264573726324194410528),(582,1058442131310518411),(592,122059750924366),(593,842273747377660018),(602,136903694655602),(614,15705358563),(617,999539),(624,9224489053819258683506),(626,553999935684001830),(627,15101321294),(642,128108541313192),(646,1004405533187612826),(648,914297801746956330),(650,106115422724249),(654,5071186779644191149586023313948832),(655,37783101309056312618262587),(662,846779546565165170),(666,563012083076890704),(668,102816619479154),(669,9150639005689361801330),(674,873798942822842502),(675,137455598067826),(681,1121511768487010418),(683,1017936123883069554),(684,9224493557419087405170),(685,1126024163603136626),(686,7919591483),(690,436899747497205792),(695,136355885252788),(696,58639839069350577887559794),(699,1058472919582482546),(707,508942496047685664),(708,1117019166324744289),(709,8188272743),(710,3691249690),(717,1035927978108117031),(720,68727396507755),(723,1013430876330262673),(724,563015380470333469),(725,837769594504372278),(727,66526963695648),(729,12483256435),(730,837770147750289523),(732,1126024162059640946),(735,62569069307998211073687698),(737,616562149832799962598647005329),(742,1126007121710071922),(745,10201284631),(749,581901641568037319497951158406),(753,69822624243666292723646496),(754,1523835),(756,579425459811472533093126094982),(757,137455329632370),(760,43434400669728),(763,837722862441324602),(766,136354475204704),(768,10201784459),(772,58033826412342143390965792),(775,58033051536480717282738208),(776,50031738667022),(777,47153420190272548759887888),(786,1053922586415644778),(791,71031476240308272547283083),(797,563003285842649120),(806,9224493557421100908658),(821,115),(822,563003285842821152),(823,9224389950988023382130),(825,7600923335263932358715),(829,581890458266250536891381235826),(845,563003285842886688),(846,9039467613148895076444),(848,80273610948698),(849,1008886590141939808),(853,1116958682648125499),(860,1040429382202245143),(862,66497856892333821558620298),(863,119303521927200),(868,9187491972433707212945),(870,1103511113872875695),(873,8670969628123868012742),(887,75263934238194521875161121),(911,9224218816400468443279),(931,905307647405645840),(932,10469466139),(952,105562780680225),(968,14899699826),(975,8634076139426088599690),(976,508950193299922958),(983,50031738748950),(986,43433863675929),(992,126456723095616),(995,100617059221639),(996,100617059246215),(999,50031738937376),(1000,436899195996561463),(1004,16644882551),(1005,50031738748942),(1006,128658297061440),(1007,16644489335),(1008,136354878374007),(1010,105562780860449),(1020,707150362641645626),(1021,80273610948732),(1022,869296994744795292),(1024,16644014199),(1027,792729753295634571),(1029,12214829175),(1030,1040432131183337622),(1031,1117015865104736310),(1033,1058448728716075162),(1037,136351925067834),(1044,1058448728581857446),(1057,103916131229862),(1058,15704998011),(1061,1040432130981970062),(1065,15503745190),(1071,8670987641972487217325),(1081,15033663581),(1115,1126029114626662539),(1118,103915594293390),(1122,79169199677487),(1131,563008783400951837),(1132,96218610016391),(1140,1013431976446238880),(1158,12483256432),(1162,100617461899411),(1163,562985691509047322),(1167,4612235520809952845850),(1170,544971293066715168),(1185,999913480378343563),(1192,4612194960923368357905),(1206,562999985160208413),(1214,127005875183751),(1215,1035928531555958952),(1219,1121523315976560841),(1220,8486398574354947539078),(1222,136904701575337),(1223,127005875388462),(1224,1121523315976364201),(1226,1040455772629491847),(1227,1053944579600900150),(1238,123158188490785),(1242,136905573965977),(1259,562985691509030944),(1261,83571206004825),(1266,7600923345158597246998),(1272,1040455772025577647),(1278,106115422748829),(1296,127005875314838),(1302,927843781712404495),(1313,10133700622),(1321,648580475258642513),(1338,999913480378474635),(1346,107212048482320),(1347,102265050628110),(1365,14564352146),(1367,8633913992245169733770),(1368,8633913992795529773222),(1369,1044962122311000233),(1377,67078128934977),(1390,873796744135131270),(1392,136905574105255),(1393,127005875363990),(1397,1116954837042126938),(1404,1117015865373171770),(1408,67708037248197291483988110),(1420,68727396507707),(1422,113259361722383),(1427,123158188392481),(1429,12214788186),(1432,927847080649941007),(1440,16643973210),(1450,1040455772562309254),(1454,14832787602),(1458,15436046438),(1461,136349106495504),(1467,4612194978517701885969),(1477,873798944836411558),(1478,7084369429468723765280),(1490,136353267245134),(1493,1013423729169260689),(1494,8486322025807343861928),(1499,106114617516192),(1501,117112015798416),(1505,96768768655499),(1511,16643973232),(1513,927841585306673206),(1515,873798944970449034),(1517,127005875372207),(1524,106115020071065),(1527,544988887132012576),(1547,9224430507025914781835),(1555,1053967119656853683),(1560,8671005664617467879563),(1563,85772310077578),(1571,124806650757288),(1572,9150625516330956480680),(1576,106115422871725),(1598,16711819465),(1609,127005875388591),(1612,43433863675930),(1615,8671010152272834715817),(1621,65425706844174),(1624,9224218816400804126867),(1633,1008905284121591904),(1636,12215058455),(1637,1008919579114192929),(1644,12885901430),(1646,4612194984015327404091),(1665,8744693534779314937998),(1675,1040455772562309263),(1678,571983612963016482072044199968),(1679,136905574064281),(1681,562985691509096480),(1692,69823805015482679726301350),(1694,25840670941201),(1697,4612194960923368480800),(1698,37783101309053013278023727),(1709,8671005664617468125323),(1712,136904701452441),(1713,409871000759820320),(1726,12483264539),(1745,999912929817378960),(1751,1058448728514699406),(1752,837748700830187535),(1764,7600923351755667136544),(1770,9224430489429634793606),(1772,5792966772361025167496),(1773,9664684048),(1777,1053965470992777249),(1809,105563586494497),(1813,123158187950113),(1815,126456051982426),(1820,113256207958097),(1823,783676368243613728),(1832,1008911882129981473),(1833,1022419930287661190),(1846,96768432914478),(1851,1121523315976249390),(1865,1040445325121503367),(1867,75566350250608711869808815),(1873,8188248129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456161 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1bfc381857f1585 0x19f431d868c827f 0x71c076844e8287 0x8443b540ed8286) (w 0x71a076c13f01da 0x4c4076412f825e 0x14a076c66b0532 0x494076810b0b1a)) (q (w 0x66c2d740ed893a 0x2b8c5ed8add08ba 0x1c2c058897d1926 0x79442980bd0dfe) (w 0x1592058c02d0002 0x15d42fe8b41046a 0x6fa058c0b10632 0x52c1e141318332))) (q (q (w 0xd1c6498ae3035e 0x214c058808f004a 0x19ac2e781e5017a 0x1c0a058c02d0002) (w 0x157209fc10b0422 0x1274058813f00c6 0x1274058810b043e 0x1ce03986fe80c7)) (q (w 0x43a058c7d1101d 0x2e3409680b10d36 0x80469c40b180de 0x11c0d781db1566) (w 0x11e33585cf072a 0x1ce03180b100e5 0x1b8437e803f0ec9 0xfe03180730e26)))) (q (q (q (w 0x1c32039c58302d5 0x1b5c2c186fd04be 0xc5c02a8aae8163 0x13ac55883c1031e) (w 0x1154057859309d2 0x72425a829701c6 0xb4000866b093a 0x38e31d86f280ab)) (q (w 0x160c2d0410f8f9e 0x1b8c3b787750eda 0x1d9c2d0875e827f 0x4fc0878b2b0ec2) (w 0xb40008055008e 0xfc05885cf0b9a 0x19ac24e80ed00c6 0x1a63358068807f))) (q (q (w 0x21a058c26f01f9 0xf7201fc063007e 0x18e05984cd01de 0xfc1fe81870315) (w 0x1c5423a8cdc810f 0x25416b86bd006e 0x19445e810d0646 0xcdc0d78de3008a)) (q (w 0x42e78055008e 0x41409b8171093a 0x4b40168b27062e 0x9401f8e511c56) (w 0x7c201bc66b010e 0x1940d6810d00c6 0xcdc0d78259010a 0x21c012803700d2))))) (q (q (q (q (w 0x4dc5938105062e 0x42e7803f02e2 0xde335849d005a 0xfe01b8017061d) (w 0x173c5f4824f035d 0x4ba022c66b005a 0x1142f2800d002e 0xdc335803f004a)) (q (w 0x14e2006c02d0002 0x10201bc66b03ca 0x19ac0068037012e 0x3aa01fc02d0002) (w 0xa6409b84b50886 0x1662022c03f0cd6 0xd4406d84eb0d7e 0x6bc1058e93026e))) (q (q (w 0x19ac24e80250b9e 0xb4000804510e6 0x68a023c00d007e 0x15633585cf0b72) (w 0x15407f803d0351 0x942e781af0416 0x3401680010cd6 0xf418b8240807b)) (q (w 0x82c7498047130e 0x173c24e8045035e 0xb40068001051e 0xf6335803f004a) (w 0x154c0178aab0969 0x1a72017c66b0b9e 0x1fec31285eb08f6 0x3a4c2b882f70ff2)))) (q (q (q (w 0xb7c24e809707e6 0x32c41b3820b071e 0x6bc01680010642 0x173c006803d005e) (w 0xf6335803f004a 0xa409a83650471 0x1b34409836f01a2 0x7242ab8291099a)) (q (w 0xa633585cf038a 0x564296806b0999 0x116105866b0b9e 0x4cc1188cb10269) (w 0x82c0228239175a 0xa433585cf035e 0x15633584a2808f 0x8646d7832b0e3d))) (q (q (w 0x70c01485cf099a 0x35c1674063808e 0x19ac24e806300cb 0x1f64006802d0002) (w 0x11c24e4069807a 0x11e006802d0002 0xf43358069004a 0xa4418f8e9680d3)) (q (w 0x1ae33585cf0aae 0x2fbc1fb8a53013d 0x32c40d9801f0892 0x9bc12e838f0642) (w 0x82c24e8045175a 0x1a403585cf035e 0xb4000800d007a 0x2b842df401f8cd6)))))) (q (q (q (q (q (w 0xe8c1a8849d1962 0x6bc105832105f6 0x401e806900d6 0x19ac2e7800d005a) (w 0x1140818065003e 0x1a403585cf035e 0xb4000800d007a 0x19ea00fc66b093a)) (q (w 0x36bc04680659ca6 0x102042c351099a 0x8e404280d7004a 0x1a424e801f00aa) (w 0x4335800d007a 0x3540d7401f805a 0x9da01ec66b0b9e 0xdc3718583012e))) (q (q (w 0x7c006802d0002 0x35c13b40698cd6 0xb40008063010f 0x15fc335849d001a) (w 0x18e00f80690ed6 0x2eb4371815b0b19 0x330c08e820b008a 0x34035849d007a)) (q (w 0x21a01ec02d0002 0xf402a8239010a 0x1a43b5857f00c6 0xb4000866b093a) (w 0xfa00fc01f001a 0x34335841d052e 0x327c020403d803e 0x173c01e81af004a)))) (q (q (q (w 0xb40008c51002e 0xf6006801f0cd6 0xf401fc5150059 0x45a01ec00d003e) (w 0x30c0fd80590876 0x204c4148c3701a2 0x6f41cc84e1099a 0x94138854703b2)) (q (w 0xf411c80470052 0x5c33585cf093a 0x4006801f007e 0x9bc5c54001805a) (w 0x7944298c49188e 0x7e48b870a801b 0xa637585a10dd9 0x1f24335848d0261))) (q (q (w 0x201c1d5403d805a 0x106040845d062a 0xf42022c2110225 0x275c6d84047886e) (w 0x97407384e702da 0x13c19683df1442 0x8fc04c80010cd6 0x4b400f4055817a)) (q (w 0x71c2ba8b411036 0x2d742b7836f050a 0x8c40ab815d01be 0x24402480511786) (w 0xc4402a83c307b6 0x48c0c985e50936 0x19ac2e7804f005a 0x2640f280010006))))) (q (q (q (q (w 0x59a00fc0bd047e 0x7c006c00d04e6 0x402780cd017a 0x206a00fc30f0cd6) (w 0x126c5d28b411ac6 0x26c2f28cd90002 0xadc0be401f803e 0xd446b0806c8093)) (q (w 0x130c015848f0922 0x742e7801f08b6 0xb433581230326 0x6da00fc0b50002) (w 0x19ac135829d0082 0x1ff2020c0010006 0x5c2c180a50046 0x71c000802d033e))) (q (q (w 0x12200fc5e5003e 0x407c801f006e 0x34c29d40378cd6 0xd44729850d02a2) (w 0x13c00181590536 0x2792028c66b0002 0x5f42c180f31d46 0x126c07c803700a2)) (q (w 0x19ac0008123003e 0x133410e8bd6806f 0x56414d809d06a2 0xd7c02ac66b005a) (w 0x401b801f0246 0x3ec1f940598cd6 0x48c02a817d00b2 0xdc00f866b0002)))) (q (q (q (w 0x1642f8814480c7 0x48c02a817d0936 0xdc00f866b0002 0xf6201bc0630136) (w 0x19ac05b405998a2 0x2edc01f805880c7 0x4016819f0b9e 0xfc008809a807f)) (q (w 0x7c0008037002e 0x7e02880548023 0x334335804f0019 0x71a006c0bd0002) (w 0x6042f2800d16d6 0x36008823f0132 0x3468f827f0735 0x4335802d019a))) (q (q (w 0x17943358048801b 0xc2c05d40378002 0x2d0440d8801025a 0x17940e385e50aea) (w 0x19ac000804f02ca 0xaa006c037001a 0x347c1cd84c304fe 0x173c01b800d08b6)) (q (w 0x400e866b005a 0x932006c01102e2 0x4335848f0ade 0x130c21d80ae8057) (w 0x340fb402b8056 0x7440b183ee806f 0x13141d1803d058e 0x126c335813d06a2))))))) (q (q (q (q (q (q (w 0x10a01ec0110002 0x22dc68187c10422 0x25fc1d180c70a3a 0x5c424d801d007a) (w 0x6bc22d81230022 0x19ac06285cf004a 0xe6c27c8d1f0006 0x2c6201ec02d0002)) (q (w 0x604323862b0e8e 0xd5402087e50fba 0xe6c00880250a0a 0x179401e84cd0552) (w 0xdc0168001001a 0x1844381403d8cd6 0x39c0e3844f0afe 0x26c0f7807f059a))) (q (q (w 0x9400685e5007a 0xdc00080030cd6 0x341af800109ce 0x2fc0be40038bca) (w 0x19ac0918003003e 0x7c024400d8002 0x433581230006 0x168c0c08722806f)) (q (w 0x443b880371bb6 0x23640408064806f 0xdc05881af1b5e 0x173c2a3801f01ae) (w 0x19ac000812300d6 0xaa01bc00d0006 0x740358037099a 0x4091801102e2)))) (q (q (q (w 0x7600680030cd6 0xdb427280cb15d5 0xadc2cd8b650902 0xc00f817d01e6) (w 0x26c000866b0246 0x4273800d003a 0x6bc0a98d1e801b 0xc01780250b9e)) (q (w 0xb4006866b0246 0x5f42c182cf0002 0x40018123003e 0x1cc00d40038cd6) (w 0x360088003002e 0x5c00d858300c5 0x7600080030022 0x44001801703a9))) (q (q (w 0xfc04d811f01ca 0x440b8802d09ce 0x27f400e80010006 0xc0088171001a) (w 0x2b8a001c2170003 0x347404d400d81ce 0x19bc2bb81188023 0xe341ca800b074a)) (q (w 0x7e2ba855c803b 0x71a012cac30dfd 0x1eba015c90d179e 0x1dcc1f3802d808e) (w 0x2d0440d85750ea6 0x71c0018844805f 0xbe102802b005e 0xde49282e102d1))))) (q (q (q (q (w 0x358c3d7800d0135 0xe742f1400d9036 0x3401ec7250df6 0x13c42281c70056) (w 0x21140fc8205005e 0x3a4102802f009e 0x814017804f108a 0xfc427e81f4801b)) (q (w 0x1cfc35585e28057 0xbe5e7881b0aea 0x3601783190019 0x4040b4402f8fbe) (w 0x1bfc57c802501e6 0x13c017800d0dae 0xbc2ae4025840a 0xbc0e34025804a))) (q (q (w 0x452012c025108a 0xdc0c6403f811a 0x1bf402780f30eae 0x211475140378eca) (w 0xbc01286e1006e 0x1c4a006c205001a 0x7e39086f5003e 0x13c0f3400d801a)) (q (w 0x814728881b004b 0xb140e7402f801a 0x15d42fe8b6b0e7e 0x40c08185026e) (w 0x180442180dc806f 0x2b8c22e805700be 0x79412c8aaf1096 0x16c401b81c68083)))) (q (q (q (w 0xbe0068205005e 0xbc7158b410049 0x102006c00d040a 0x3400f40258112) (w 0x7e00085d0801b 0x2aba017c9f10135 0x151201bc84b00b6 0x7b2020c1e502ee)) (q (w 0x40b880c10b4e 0x3dc3e3809a8087 0x1262d981d6808f 0xee2028c1dd0135) (w 0x38fa006c5e5001a 0xf9c3ce87071a3a 0x15401e874e80ab 0x5543ba403d9c72))) (q (q (w 0x1c3202ac6ff0e5a 0x17dc37d40578cda 0x16e5958ea280b3 0x179402b802d038d) (w 0x1d9c09c8760805b 0xf401686fd0e52 0x1f3c02c402d80aa 0x1eba01ecbd31c72)) (q (w 0x15612f8d23057a 0x1542f2880b1d45 0x16c01e805701c6 0x1d5a01ec02d0bca) (w 0xb401e86ff00de 0x90c092402d816a 0xc541d5403d823a 0x235c3794055835a)))))) (q (q (q (q (q (w 0x14fc4b640578ce2 0x16637086f308fe 0x134a02dc017065d 0x18e00b81110b56) (w 0x14e03b801700a5 0x282032c4291369 0x38c37140698002 0x18c66486e100d2)) (q (w 0x14c00b86d70dba 0x14e2f282b700b6 0x14a02dc00102dd 0x5e2f2801703aa) (w 0x14e004800f0125 0x1302031c12d0e51 0x41f040698002 0x1be00084bc80d7))) (q (q (w 0x1e4203bc00107c5 0x44a1407f8002 0x21600088e88103 0x2c02043c0010da5) (w 0x414540898002 0x24e000828c811b 0x356a04bc0010b11 0x453a409d8002)) (q (w 0x2860008c30813f 0x170a052c0010f3d 0x425040af8002 0x2ce00084028163) (w 0x172030c00100c1 0x42f4405d8002 0x2ee0008da2816f 0x26a000c001004d)))) (q (q (q (w 0x79404d40278436 0x22e045809a817b 0x26a05fc2730135 0x217c04d40c1841a) (w 0x31e5d5809a8187 0x26a065c84b0135 0x27404d40cd862a 0x3461d5809a813b)) (q (w 0x26a069c80d0135 0x176c04d40d5982e 0x36e317809a81af 0x2ea06ec23f0669) (w 0x1ae404d40bb847e 0x38e0ba809a81bf 0x26a072c9950135 0x43404d40e988ba))) (q (q (w 0x3b60d8809a81d7 0x26a077c1df0135 0x1404d40f382b6 0xfe01f809a800b) (w 0x26a02ac0550135 0xdc04d40f78b6a 0x106020809a806f 0x33a012c0250135)) (q (w 0x14a04dc009001e 0x311c003405386a2 0x33e0cb80b2800f 0x10e0b882750085) (w 0xd441a6809b0a41 0x1c3c02181cc8137 0x10c07740f9802e 0xd3406381b881df))))) (q (q (q (q (w 0x3bc004800f0026 0x4e1fd864c8013 0x4c1de80c300d9 0x48407280d51baa) (w 0x30e1ca8987071a 0x2c00980dd00d9 0x5c6e4400b871a 0x31e1b8806c8027)) (q (w 0x71a024c0490005 0x35603987e1132e 0x25c3b5858b0ee5 0x12602480d50216) (w 0x5204bc0170019 0x1a843fd86a316ee 0x5604581cb007e 0x214c06580270081))) (q (q (w 0x22c0204027817a 0x46a013c027007f 0x38405480ab08aa 0x18040a080ed07ba) (w 0x53c20980c1013e 0x214c07b812b0196 0x147c3704041817a 0x1b8c06186eb0de6)) (q (w 0x1b6436b86dd0dda 0x25c05a8073002e 0x7a437e409f8cd6 0x5a2054c0170e1a) (w 0x165c0838109007a 0x38c73b80890746 0x263c13581c101d2 0xdc07380c10c02)))) (q (q (q (w 0x4ac0658413029e 0x2f442980c3002e 0x25c33580b5013e 0xa7452180d2806f) (w 0x23c01b8071002a 0x2d404f80970cd6 0x72c48a8054802b 0xd459380190646)) (q (w 0x5400d8017013a 0x15ec18c403780e6 0x39b405b80a4807b 0xbc406880f301d6) (w 0x2c9c0e580cd007a 0x5c01b8049099a 0x1cc00a801b006a 0xd406b8018806f))) (q (q (w 0x26b201ac0bd10a6 0xd40b88b27004a 0xdc00b80730036 0xcc0014015802a) (w 0x26004800c804b 0xa429480f11c5d 0x1bac01186710de6 0x5401286d70dda)) (q (w 0x42c01d402580e6 0x5400b8009004a 0x1bcc093891e804b 0x7c001859d0dc2) (w 0x5401186710dae 0x120c20a402980e6 0x1bac37986e10a52 0x19c41848029132e)))))))) (q (q (q (q (q (q (w 0x1b6436b86ed0046 0xa600a8073002e 0xce0b687db0ba5 0x1404b80270185) (w 0xa405e8853002a 0xfc0204005804a 0x1402880bd10a6 0x9e01280970052)) (q (w 0x5c37e80ad0e19 0x116c4c680d0806b 0x53c30080c1018a 0xde05e812b0196) (w 0xee3fd829d131d 0x1a8414e80df02d9 0x22c04c803b0022 0x9c01a803700e2))) (q (q (w 0x940858015012e 0x16014800500a2 0x1400a80170011 0x1b646a186f2800b) (w 0x5c002801b0dae 0x1d82004c0730dda 0x6dc2ad4015833a 0x1564005841f074a)) (q (w 0xe540298991130e 0x1405a804d071a 0x9604b8009011e 0x1d431681e10ce9) (w 0xf74043806c804f 0x36409480391312 0x28419180f51bb2 0x4144d68171011e)))) (q (q (q (w 0xc8a014c019164e 0x26444c3800b003a 0x414014804d072a 0x240478005002e) (w 0x2c2005c025012e 0x10c00ec0bb07fe 0x9400580f90dde 0x25c00283c7002e)) (q (w 0x1e5a012c1e70017 0x4ec391402993ae 0x5c38a80250e26 0xd6005805a804b) (w 0x58201ccd431af9 0x57c0c7808113b6 0x17c20c84270096 0x1ac02e80c68077))) (q (q (w 0x1da007c00f07ba 0xb1a01ec5e50a22 0xe0c262803d09de 0x25c00784290012) (w 0x191c23a803b05d2 0x1d418180790aca 0x914199876700e2 0x824243803913ae)) (q (w 0x179400b80290c12 0x141328097011e 0x2d401280350152 0x1db2014c0090016) (w 0xac05340398146 0x19c0dd847908ee 0x32418283070aca 0x1e0c3b3807d00f6))))) (q (q (q (q (w 0x275c12283330d66 0x2e401c8209090e 0x2c13280a90052 0x1c1a014c025000a) (w 0xa43b7879d002a 0x16a40134015804a 0x1c8c0f387130fb6 0x2c00280170e1e)) (q (w 0x960548015012e 0x98c03c81e10c8d 0x1400b87970666 0x5400589d7012e) (w 0x1401282650152 0x761e3801c8017 0x16a446281e10d0d 0x71c3b0879d13ae))) (q (q (w 0x2a4012801d0016 0x5400280970bca 0x640cc8322800b 0x2404b808f000a) (w 0x194007400b802e 0x64593800b0106 0x11400b8097000a 0x142f28017006a)) (q (w 0xc43648a848017 0x2c07c80430302 0x24047801700c2 0x160028171012e) (w 0x1c4438a860f0e45 0x1400b802d0e3a 0x1bec33983328013 0x184a005c005002e)))) (q (q (q (w 0x2cc40c8400f92a2 0x5600280170dea 0x1e2009c0050025 0x760048017019e) (w 0x463ce80110ec1 0x19c436b805902d5 0x9603980090046 0x1bac370802300ad)) (q (w 0x1cc36f8025009e 0x8e05a8009000a 0x2d404c801d0bc5 0x180200ec0970046) (w 0x345c04883cb1a3e 0x7409580370042 0x2f400f804d0006 0x25c05a80050046))) (q (q (w 0x33c00a401d8012 0x145168a86802b 0x7c3a48c98803f 0x33c00a82650016) (w 0x560048097003a 0x1432b8d3d0c65 0x8e00281fe8043 0x32ac3da87a10c3d)) (q (w 0x860028b1d0042 0x7c00781250349 0x5400982650016 0x1340278005048e) (w 0x2e00e8009016a 0x35840c983a100dd 0x2c740198022801f 0x4c005800f000a)))))) (q (q (q (q (w 0x5405a8009012e 0x116c010400b803a 0x2400e80150016 0x2d2004c09702d6) (w 0x1c7403986ed0022 0x2e0048707002e 0x1d3c0058d630ec1 0x2600280090e0e)) (q (w 0xbc2c3830b0e85 0x1b7438786f90e76 0x2d400483510696 0x112004c073002e) (w 0x2e2f28009002e 0x347c046842f015d 0x3e0598e2308b6 0x25c0b880170016))) (q (q (w 0x214036400b8012 0x24c22d8bbb18fa 0x5c593846d03da 0x2404b8171000a) (w 0x1c06d8c268023 0x3cc05f80f5036e 0x4ac4c7804716aa 0x2c00280bd028e)) (q (w 0x6c00b80190022 0xa003c0730012 0x35147154003809a 0x1c0028ccb1ca2) (w 0x404a80031bc6 0x440078009002e 0x2404b8171002e 0x1cdc293809a8003)))) (q (q (w 0xf9423a84710a6a 0x1bc27c87430e52 0x18c22d839b00d2 0x5c0828031001a) (w 0x1cec37c800902e2 0x1fc00080050e4a 0xcd6 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h43 h55 h79 h92 h95 h107 h109 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2456161 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1009 82),Z2052,Z3632⟩,⟨Z329,(R Z1233 u120 120),Z2337,Z3954⟩,⟨Z565,(R Z1499 u95 95),Z2682,Z4058⟩,⟨(R u15 Z785 15),(R u34 Z1811 34),(R u63 Z3036 63),Z4150⟩⟩,⟨⟨(R u65 Z125 65),Z1072,(R u98 Z2145 98),Z3896⟩,⟨Z391,Z1282,Z2450,(R Z3998 u109 109)⟩,⟨(R u15 Z620 15),Z1534,(R Z2749 u119 119),Z4077⟩,⟨Z823,Z1882,(R u63 Z3126 63),(R Z4166 u126 126)⟩⟩,⟨⟨(R Z193 u66 66),Z1135,(R (R (R u43 Z2196 43) u47 47) u171 171),(R Z3914 u120 120)⟩,⟨(R u65 Z434 65),(R (R Z1366 u31 31) u155 155),(R Z2486 u128 128),Z4022⟩,⟨Z698,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2922,(R Z4101 u126 126)⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),(R Z3199 u190 190),(R u82 Z903 82)⟩⟩,⟨⟨Z277,Z1187,(R Z2271 u107 107),Z3935⟩,⟨Z501,Z1457,(R (R Z2615 u55 55) u179 179),(R Z4040 u109 109)⟩,⟨Z723,(R u98 Z1739 98),Z2966,(R (R Z4129 u109 109) u120 120)⟩,⟨Z953,(R Z2009 u119 119),(R u63 Z3272 63),Z953⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1038,(R Z2063 u120 120),Z3661⟩,⟨Z336,Z1259,Z2343,Z3958⟩,⟨Z598,Z1503,(R Z2699 u120 120),Z4062⟩,⟨Z793,(R u98 Z1829 98),Z3075,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1103 82),(R u98 Z2154 98),Z3901⟩,⟨Z398,(R u18 Z1303 18),(R (R Z2460 u47 47) u176 176),Z4008⟩,⟨(R u15 Z631 15),(R Z1551 u126 126),Z2755,(R Z4084 u109 109)⟩,⟨(R Z827 u79 79),(R Z1900 u109 109),(R u63 Z3136 63),(R Z827 u79 79)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u43 Z2229 43),Z3918⟩,⟨(R u65 Z443 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2513,Z4027⟩,⟨Z704,(R u34 (R u1 Z1669 1) 34),Z2945,Z4107⟩,⟨(R u82 Z910 82),(R (R (R Z1982 u47 47) u55 55) u167 167),(R u63 Z3233 63),(R u82 Z910 82)⟩⟩,⟨⟨Z293,Z1196,Z2295,(R Z3939 u126 126)⟩,⟨(R u15 Z518 15),(R (R Z1473 u31 31) u157 157),Z2623,Z4044⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1746,Z3001,Z4134⟩,⟨Z963,Z2020,Z3318,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1057,(R u43 Z2077 43),Z3765⟩,⟨(R Z348 u79 79),Z1265,Z2370,Z3982⟩,⟨(R Z612 u92 92),Z1513,(R (R Z2726 u55 55) u181 181),Z4067⟩,⟨Z815,(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R Z4158 u120 120)⟩⟩,⟨⟨Z173,(R u82 Z1113 82),(R u98 Z2161 98),Z3905⟩,⟨Z402,(R u82 Z1323 82),Z2466,Z4014⟩,⟨Z650,(R (R Z1629 u31 31) u160 160),(R (R Z2805 u120 120) u126 126),Z4091⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R u63 Z3140 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1167,Z2261,Z3924⟩,⟨(R u65 Z450 65),Z1395,Z2539,Z4031⟩,⟨Z715,(R u98 (R u65 Z1695 65) 98),Z2956,Z4111⟩,⟨Z917,Z1986,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z917⟩⟩,⟨⟨Z300,Z1213,(R (R Z2300 u47 47) u173 173),Z3944⟩,⟨(R u43 (R u15 Z530 15) 43),Z1481,(R (R Z2641 u119 119) u123 123),Z4048⟩,⟨Z777,Z1778,(R u63 Z3019 63),Z4138⟩,⟨Z967,Z2028,Z3445,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1064,(R (R Z2112 u107 107) u109 109),Z3854⟩,⟨Z385,Z1273,(R (R Z2380 u109 109) u126 126),Z3988⟩,⟨(R Z616 u92 92),Z1527,Z2744,Z4073⟩,⟨Z819,Z1852,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4162 u120 120)⟩⟩,⟨⟨Z185,(R u82 Z1120 82),(R u43 Z2186 43),Z3910⟩,⟨Z406,(R Z1337 u92 92),Z2479,Z4018⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1653 u92 92) u95 95),(R (R Z2883 u55 55) u184 184),(R Z4095 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),(R (R Z3175 u109 109) u126 126),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1180 u95 95) u119 119),Z2267,(R Z3930 u109 109)⟩,⟨Z486,Z1404,(R u98 (R u82 Z2583 82) 98),Z4035⟩,⟨Z719,(R u98 Z1732 98),(R Z2961 u123 123),(R Z4125 u109 109)⟩,⟨Z949,Z2002,(R u63 Z3268 63),Z949⟩⟩,⟨⟨Z310,Z1225,Z2331,Z3948⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1494 u95 95),Z2647,Z4052⟩,⟨(R u15 Z781 15),(R Z1794 u107 107),(R u63 Z3029 63),Z4144⟩,⟨(R u82 Z997 82),Z2041,Z3560,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1012 82),Z2055,Z3635⟩,⟨Z330,(R Z1234 u120 120),Z2339,Z3955⟩,⟨Z592,Z1500,Z2693,Z4059⟩,⟨(R u15 Z786 15),(R u98 Z1826 98),(R u63 (R u43 Z3037 43) 63),(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z126 65),Z1074,(R u98 Z2148 98),Z3898⟩,⟨Z392,Z1285,(R (R Z2456 u47 47) u176 176),Z4000⟩,⟨(R u15 Z621 15),Z1538,(R Z2750 u119 119),(R Z4078 u126 126)⟩,⟨(R Z824 u79 79),Z1888,(R u63 Z3127 63),(R Z4167 u126 126)⟩⟩,⟨⟨Z194,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2223,Z3915⟩,⟨(R u65 Z437 65),(R (R Z1367 u31 31) u155 155),(R Z2487 u128 128),(R Z4024 u109 109)⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),(R Z2934 u185 185),(R Z4102 u126 126)⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R Z3200 u190 190),(R u82 Z906 82)⟩⟩,⟨⟨Z281,Z1190,(R Z2273 u107 107),(R Z3936 u120 120)⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u157 157),(R (R Z2616 u55 55) u179 179),Z4041⟩,⟨(R u15 Z735 15),(R u98 Z1740 98),Z2989,(R Z4130 u109 109)⟩,⟨Z960,(R Z2010 u119 119),(R u63 Z3273 63),Z960⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1051,Z2064,Z3665⟩,⟨Z342,Z1260,Z2344,Z3959⟩,⟨Z604,Z1504,(R (R Z2721 u55 55) u181 181),Z4063⟩,⟨Z796,(R u98 Z1836 98),(R Z3094 u188 188),Z4155⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1107 82),(R u98 Z2157 98),Z3902⟩,⟨Z399,(R u18 Z1306 18),Z2462,(R Z4010 u120 120)⟩,⟨(R u15 Z633 15),(R Z1552 u126 126),Z2767,Z4085⟩,⟨(R Z828 u79 79),(R Z1903 u109 109),(R u63 Z3137 63),(R Z828 u79 79)⟩⟩,⟨⟨(R u65 Z225 65),Z1156,(R u43 Z2230 43),Z3921⟩,⟨(R u65 Z446 65),(R (R Z1391 u92 92) u123 123),Z2525,Z4028⟩,⟨Z711,(R u98 (R u65 Z1689 65) 98),Z2946,Z4108⟩,⟨(R u82 Z912 82),(R (R (R Z1983 u47 47) u55 55) u167 167),(R u63 Z3237 63),(R u82 Z912 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1202,Z2296,Z3941⟩,⟨(R u43 (R u15 Z519 15) 43),Z1478,Z2624,Z4045⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u43 Z1754 43),Z3007,Z4135⟩,⟨Z964,Z2021,Z3321,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1058,Z2089,Z3773⟩,⟨(R Z352 u79 79),Z1267,(R (R Z2376 u109 109) u126 126),Z3983⟩,⟨Z613,Z1514,Z2732,(R Z4069 u109 109)⟩,⟨Z816,(R u98 Z1840 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4159⟩⟩,⟨⟨Z174,(R u82 Z1114 82),(R u98 Z2163 98),Z3906⟩,⟨Z403,(R u82 Z1331 82),Z2468,(R Z4015 u126 126)⟩,⟨Z652,(R (R Z1630 u31 31) u160 160),Z2878,Z4092⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),(R u127 Z3161 127),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1176 u95 95),Z2262,Z3925⟩,⟨(R u65 Z452 65),Z1399,(R u34 (R u18 Z2551 18) 34),Z4032⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),Z2958,Z4112⟩,⟨Z934,Z1995,(R u63 Z3265 63),Z934⟩⟩,⟨⟨(R u15 Z305 15),Z1214,(R (R Z2302 u47 47) u173 173),Z3945⟩,⟨(R u43 (R u15 Z531 15) 43),Z1490,(R (R Z2642 u119 119) u123 123),(R Z4049 u126 126)⟩,⟨(R u15 Z778 15),Z1779,(R u63 Z3023 63),Z4139⟩,⟨Z969,Z2029,Z3449,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1065,(R (R Z2116 u107 107) u109 109),Z3866⟩,⟨Z386,Z1274,(R u127 Z2416 127),Z3992⟩,⟨(R Z617 u92 92),Z1528,Z2745,Z4074⟩,⟨Z820,Z1866,(R (R Z3123 u92 92) u128 128),(R Z4163 u120 120)⟩⟩,⟨⟨Z186,(R u82 Z1121 82),(R u43 Z2190 43),Z3911⟩,⟨(R u1 Z423 1),Z1341,(R Z2482 u128 128),Z4019⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2884 u55 55) u184 184),(R Z4096 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3187,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1181 u95 95) u119 119),Z2268,Z3931⟩,⟨Z491,Z1413,(R u98 (R u82 Z2586 82) 98),Z4036⟩,⟨Z720,(R u98 Z1735 98),(R Z2962 u123 123),(R Z4126 u109 109)⟩,⟨Z950,(R Z2005 u119 119),(R u63 Z3269 63),Z950⟩⟩,⟨⟨(R u15 Z314 15),(R Z1230 u120 120),Z2332,Z3949⟩,⟨(R (R Z561 u79 79) u107 107),(R Z1495 u95 95),Z2652,Z4053⟩,⟨(R u15 Z782 15),(R Z1796 u107 107),(R u63 (R u43 Z3030 43) 63),(R Z4146 u120 120)⟩,⟨(R u82 Z999 82),Z2042,Z3561,(R u82 Z999 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1021 u92 92),(R Z2058 u120 120),Z3639⟩,⟨Z332,Z1235,Z2341,Z3956⟩,⟨Z593,Z1501,(R Z2696 u120 120),Z4060⟩,⟨(R u15 Z787 15),(R u98 Z1827 98),Z3071,(R Z4152 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1075,(R u98 Z2151 98),Z3899⟩,⟨Z395,Z1286,(R (R Z2458 u47 47) u176 176),Z4004⟩,⟨(R u15 Z622 15),Z1540,(R Z2752 u119 119),Z4080⟩,⟨(R Z825 u79 79),Z1894,(R u63 Z3128 63),(R Z825 u79 79)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u43 Z2224 43),Z3916⟩,⟨(R u65 Z440 65),Z1381,Z2488,Z4025⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),(R Z2935 u185 185),(R Z4104 u109 109)⟩,⟨(R u82 Z907 82),Z1955,(R Z3201 u190 190),(R u82 Z907 82)⟩⟩,⟨⟨Z287,Z1191,Z2286,Z3937⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u157 157),(R (R Z2619 u55 55) u179 179),Z4042⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R u98 Z1742 98),Z2994,(R Z4131 u109 109)⟩,⟨Z961,Z2011,(R u63 Z3274 63),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1052,(R u43 Z2065 43),Z3706⟩,⟨Z345,Z1262,Z2345,(R Z3960 u126 126)⟩,⟨Z606,Z1510,(R (R Z2722 u55 55) u181 181),(R Z4064 u126 126)⟩,⟨Z797,(R u98 Z1837 98),(R Z3096 u188 188),Z4156⟩⟩,⟨⟨Z139,(R u82 Z1108 82),(R u98 Z2158 98),Z3903⟩,⟨Z400,(R u82 Z1319 82),Z2463,Z4011⟩,⟨(R u15 Z634 15),Z1606,Z2789,Z4086⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1904 u109 109),(R u63 Z3138 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1158,(R u43 Z2233 43),Z3922⟩,⟨(R u65 Z447 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2537,Z4029⟩,⟨Z713,(R u98 (R u65 Z1692 65) 98),Z2947,Z4109⟩,⟨(R u82 Z914 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u191 191),(R u82 Z914 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1210,(R (R Z2297 u47 47) u173 173),Z3942⟩,⟨(R u43 Z522 43),Z1479,Z2630,(R Z4046 u120 120)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u43 Z1763 43),(R Z3016 u126 126),Z4136⟩,⟨Z965,Z2025,Z3325,Z965⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1059,Z2100,Z3848⟩,⟨Z353,Z1268,(R (R Z2378 u109 109) u126 126),Z3984⟩,⟨(R Z614 u92 92),Z1515,Z2733,Z4070⟩,⟨Z817,(R u98 Z1841 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4160⟩⟩,⟨⟨Z175,(R u82 Z1115 82),(R u43 Z2173 43),(R Z3908 u109 109)⟩,⟨Z404,(R u82 Z1332 82),Z2470,(R Z4016 u126 126)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1631 u31 31) u160 160),(R (R Z2880 u55 55) u184 184),Z4093⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R u127 Z3163 127),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),Z2265,Z3927⟩,⟨Z455,Z1400,(R u34 (R u18 Z2561 18) 34),(R Z4033 u126 126)⟩,⟨Z717,(R u98 Z1730 98),(R Z2959 u123 123),(R Z4113 u126 126)⟩,⟨Z935,Z1997,(R u63 Z3266 63),Z935⟩⟩,⟨⟨(R u15 Z308 15),Z1216,Z2329,Z3946⟩,⟨Z541,Z1491,(R (R Z2645 u119 119) u123 123),Z4050⟩,⟨(R u15 Z779 15),Z1782,(R u63 (R u43 Z3024 43) 63),(R Z4140 u126 126)⟩,⟨Z970,Z2031,Z3489,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1069,(R u34 Z2125 34),Z3868⟩,⟨Z387,Z1277,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3994⟩,⟨Z618,Z1529,(R Z2747 u119 119),(R Z4075 u120 120)⟩,⟨Z821,Z1875,Z3124,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨(R Z190 u66 66),Z1126,(R (R (R u43 Z2193 43) u47 47) u171 171),Z3912⟩,⟨(R u1 Z424 1),Z1351,(R Z2484 u128 128),Z4020⟩,⟨Z671,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2912,Z4098⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),Z3197,(R u82 Z901 82)⟩⟩,⟨⟨Z244,Z1182,Z2269,Z3933⟩,⟨Z497,Z1418,(R u98 (R u82 Z2587 82) 98),Z4037⟩,⟨Z721,(R u98 Z1736 98),(R Z2964 u123 123),(R Z4127 u109 109)⟩,⟨Z951,(R Z2007 u119 119),(R u63 Z3270 63),Z951⟩⟩,⟨⟨(R u15 Z317 15),(R Z1231 u120 120),Z2333,(R Z3951 u109 109)⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1496 u95 95),Z2666,(R Z4055 u109 109)⟩,⟨(R u15 Z783 15),(R Z1798 u107 107),(R u63 Z3031 63),Z4147⟩,⟨(R u82 Z1000 82),Z2044,Z3582,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1023,(R Z2060 u120 120),Z3641⟩,⟨Z333,Z1248,Z2342,(R Z3957 u120 120)⟩,⟨Z595,Z1502,Z2697,(R Z4061 u120 120)⟩,⟨Z788,(R u98 Z1828 98),Z3074,Z4153⟩⟩,⟨⟨(R u65 Z128 65),Z1076,(R u98 Z2152 98),Z3900⟩,⟨Z397,(R u18 Z1297 18),(R (R Z2459 u47 47) u176 176),Z4006⟩,⟨Z628,(R Z1548 u126 126),Z2753,(R Z4083 u109 109)⟩,⟨(R Z826 u79 79),(R Z1899 u109 109),(R u63 Z3135 63),(R Z826 u79 79)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u43 Z2228 43),(R Z3917 u126 126)⟩,⟨(R u65 Z441 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2499,Z4026⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),Z2943,Z4105⟩,⟨(R u82 Z909 82),Z1958,(R u63 Z3232 63),(R u82 Z909 82)⟩⟩,⟨⟨Z288,Z1192,Z2293,Z3938⟩,⟨Z512,(R (R Z1471 u31 31) u157 157),(R (R Z2620 u55 55) u179 179),Z4043⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u98 (R Z1745 u66 66) 98),Z2995,(R (R Z4132 u109 109) u126 126)⟩,⟨Z962,Z2019,Z3317,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1053,(R u43 Z2076 43),Z3756⟩,⟨(R Z347 u79 79),Z1264,Z2368,Z3981⟩,⟨Z609,Z1512,(R (R Z2724 u55 55) u181 181),Z4066⟩,⟨Z814,(R u98 Z1838 98),Z3111,(R Z4157 u126 126)⟩⟩,⟨⟨Z172,(R u82 Z1109 82),(R u98 Z2160 98),Z3904⟩,⟨Z401,(R u82 Z1322 82),Z2465,Z4012⟩,⟨Z643,(R (R Z1628 u31 31) u160 160),(R (R Z2801 u120 120) u126 126),Z4090⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R u63 Z3139 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1161,Z2242,Z3923⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),Z2538,(R Z4030 u120 120)⟩,⟨Z714,(R u98 (R u65 Z1694 65) 98),Z2948,(R Z4110 u120 120)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1985,(R u127 Z3255 127),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1211,(R (R Z2299 u47 47) u173 173),Z3943⟩,⟨(R u43 (R u15 Z525 15) 43),Z1480,Z2636,Z4047⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u43 Z1766 43),(R Z3017 u126 126),(R Z4137 u120 120)⟩,⟨Z966,Z2026,Z3327,Z966⟩⟩⟩,⟨⟨⟨Z88,Z1063,(R (R Z2111 u107 107) u109 109),Z3849⟩,⟨Z382,Z1271,(R (R Z2379 u109 109) u126 126),Z3986⟩,⟨(R Z615 u92 92),Z1516,Z2736,Z4072⟩,⟨Z818,Z1850,(R (R Z3121 u92 92) u123 123),(R Z4161 u126 126)⟩⟩,⟨⟨Z184,(R u82 Z1119 82),(R u43 Z2180 43),Z3909⟩,⟨Z405,(R u82 Z1334 82),Z2472,Z4017⟩,⟨(R (R Z667 u79 79) u109 109),Z1646,(R (R Z2881 u55 55) u184 184),Z4094⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),(R u127 Z3165 127),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1179 u95 95) u119 119),Z2266,Z3928⟩,⟨Z459,Z1401,(R u98 (R u82 Z2577 82) 98),Z4034⟩,⟨Z718,(R u98 Z1731 98),(R Z2960 u123 123),(R Z4124 u109 109)⟩,⟨Z948,Z1999,(R u63 Z3267 63),Z948⟩⟩,⟨⟨(R u15 Z309 15),Z1222,Z2330,Z3947⟩,⟨Z546,Z1492,(R (R Z2646 u119 119) u123 123),Z4051⟩,⟨(R u15 Z780 15),Z1791,(R u63 Z3025 63),Z4142⟩,⟨(R u18 Z972 18),Z2039,Z3495,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1070,(R u34 Z2131 34),Z3895⟩,⟨Z389,Z1280,Z2435,(R Z3997 u109 109)⟩,⟨(R u15 Z619 15),Z1532,(R Z2748 u119 119),Z4076⟩,⟨Z822,Z1881,(R u63 Z3125 63),Z4165⟩⟩,⟨⟨(R Z191 u66 66),Z1129,(R (R (R u43 Z2195 43) u47 47) u171 171),Z3913⟩,⟨(R u1 Z426 1),(R (R Z1364 u31 31) u155 155),(R Z2485 u128 128),Z4021⟩,⟨(R Z694 u142 142),(R (R Z1656 u95 95) u128 128),Z2916,Z4100⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),(R Z3198 u190 190),(R u82 Z902 82)⟩⟩,⟨⟨Z275,Z1184,(R Z2270 u107 107),Z3934⟩,⟨Z498,Z1447,Z2594,Z4038⟩,⟨Z722,(R u98 Z1737 98),Z2965,(R Z4128 u109 109)⟩,⟨Z952,(R Z2008 u119 119),(R u63 Z3271 63),Z952⟩⟩,⟨⟨(R u15 Z320 15),(R Z1232 u120 120),Z2335,Z3952⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1497 u95 95),Z2681,Z4056⟩,⟨(R u15 Z784 15),(R u34 Z1810 34),(R u63 (R u43 Z3035 43) 63),Z4148⟩,⟨(R u82 Z1008 82),Z2046,Z3613,(R u82 Z1008 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
