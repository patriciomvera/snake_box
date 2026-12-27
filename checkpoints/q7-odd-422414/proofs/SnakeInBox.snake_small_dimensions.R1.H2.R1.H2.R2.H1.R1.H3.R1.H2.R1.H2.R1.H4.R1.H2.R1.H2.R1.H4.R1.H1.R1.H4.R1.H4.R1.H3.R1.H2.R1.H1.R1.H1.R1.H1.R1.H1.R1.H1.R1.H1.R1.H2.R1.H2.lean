import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704809578) (lf 90119) (lf 90119)) (lf 12282306727) (lf 47834057990151) (lf 59380809154602)) (node (node (lf 1171471) (lf 737347) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 15906611405) (lf 8121147447)) (node (lf 954862087250813074) (lf 3825639475) (lf 16443449557) (lf 3277117)) (node (lf 121508719730829) (lf 68723570860061) (lf 8389369933) (lf 102264782405656))) (node (node (node (lf 2617319431) (lf 15369355310) (lf 2617319431) (lf 2617319431)) (lf 7046766601) (lf 5973352521) (lf 68727060930637)) (node (node (lf 783705509597364358) (lf 128656685744206) (lf 783705509597364358) (lf 783705509597364358)) (lf 1071952929991475342) (lf 8781587041621250719886) (lf 136905641238745)) (node (lf 963870386017198226) (lf 65424767508531) (lf 122610110881991) (lf 3211601)) (node (lf 2214830105) (lf 864795044384964764) (lf 14967038159) (lf 100066027552796))) (node (node (node (lf 9740205152083657170950) (lf 12214730806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96218878664843) (lf 58829174317131) (lf 62129655382064)) (node (node (lf 114908697043081) (lf 917594) (lf 114908697043081) (lf 114908697043081)) (lf 106114751783085) (lf 7583965201) (lf 7919616062)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 8120901719) (lf 3342709)) (node (lf 352291) (lf 292768064666533920) (lf 893029) (lf 1335326))) (node (node (node (lf 11476885643) (lf 12483264570) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 1679437) (lf 133605831098546)) (node (node (lf 12013707411) (lf 15704490090) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 133604958691475) (lf 3195173)) (node (lf 85772310036618) (lf 103916399648939) (lf 977398781112287384) (lf 13087408144)) (node (lf 1482915) (lf 1859779) (lf 130857454813382) (lf 1015838)))) (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745419399) (lf 13893181639) (lf 130307900137643)) (node (node (lf 25840603750411) (lf 917571) (lf 25840603750411) (lf 25840603750411)) (lf 279249568330498062) (lf 1695823) (lf 13798705064518622036022)) (node (lf 17044108140551) (lf 4094107701) (lf 16443416725) (lf 3178821)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 14832795804) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 14027399367) (lf 130307833233612)) (node (node (lf 927837190347636870) (lf 13825441870) (lf 927837190347636870) (lf 927837190347636870)) (lf 35737416622121) (lf 1712209) (lf 136905574121688)) (node (lf 48932092846101) (lf 4353710855362368126998) (lf 122609976631447) (lf 3318163)) (node (lf 2214797329) (lf 4362592287) (lf 6241787937) (lf 13087506460))) (node (node (node (lf 110511187435657) (lf 105565599039546) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 58829174300683) (lf 64329148424243)) (node (node (lf 114910844690577) (lf 15705350250) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783057) (lf 114912791199944) (lf 3187075)) (node (lf 972865490711117960) (lf 35737953542169) (lf 5973385241) (lf 3187075)) (node (lf 1400995) (lf 106115489988768) (lf 1941733) (lf 12885426206))) (node (node (node (lf 9887797121270329483274) (lf 12885639232) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234829) (lf 6241787981) (lf 68727597867061)) (node (node (lf 14161207443) (lf 136355683172466) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 1089988771729391762) (lf 3326245)) (node (lf 1286173) (lf 846779546229620890) (lf 423388948615282762) (lf 9664503824)) (node (lf 1482925) (lf 11953940565911115726914) (lf 130857051930790) (lf 12482723875)))) (node (node (node (node (lf 1597575) (lf 1335420) (lf 1597575) (lf 1597575)) (lf 3288670247) (lf 14430101703) (lf 1071986469458690218)) (node (node (lf 43433863667727) (lf 16643981379) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510351) (lf 423381800648753166) (lf 66528440295513)) (node (lf 118207768879251) (lf 12685058227) (lf 65426915254343) (lf 3293509)) (node (lf 1318945) (lf 106115557187757) (lf 778327) (lf 10201464856))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 14564335817) (lf 16040943823)) (node (node (lf 2951695242168969052168) (lf 128657222615126) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 62125695688721) (lf 62127843434569) (lf 68726792364093)) (node (lf 84122774184073) (lf 12282380454) (lf 999917878962176150) (lf 3211625)) (node (lf 106113677893785) (lf 4228309039) (lf 51682952740896) (lf 10469810204))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 113813212455051) (lf 522480785270915122)) (node (node (lf 7674638256168252850316) (lf 16242221170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 797232803100295312) (lf 1728595) (lf 3227913)) (node (lf 50031738724379) (lf 66524816023577) (lf 103972048106303450790821912) (lf 9663922192)) (node (lf 434217) (lf 12953452704) (lf 15638225063) (lf 14362001438))) (node (node (node (lf 95118293049483) (lf 12885819456) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 6241755149) (lf 136905641320629)) (node (lf 7748434236364146507923) (lf 102816619585683) (lf 6241853525) (lf 3244331)) (node (lf 103914654638235) (lf 102816283967642) (lf 1810525) (lf 133050571571216)) (node (lf 1368103) (lf 1679561) (lf 16712016073) (lf 1597475)))) (node (node (node (node (lf 1335443) (lf 13087653934) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 7896134315035445444742) (lf 68727060930667)) (node (node (lf 113809185431687) (lf 117661569302606) (lf 113809185431687) (lf 113809185431687)) (lf 792729753094504590) (lf 122609439694991) (lf 545000433883349080)) (node (lf 118209782145171) (lf 16443220149) (lf 4353854988144777674774) (lf 3293511)) (node (lf 2214846489) (lf 106115557138589) (lf 6376087631) (lf 10469228572))) (node (node (node (lf 13356032135) (lf 12214550582) (lf 13356032135) (lf 13356032135)) (lf 32438747488267) (lf 15638012041) (lf 16040714415)) (node (node (lf 97317584773263) (lf 14362312790) (lf 97317584773263) (lf 97317584773263)) (lf 62126769446953) (lf 7583965261) (lf 68726725247036)) (node (lf 119307280507017) (lf 100617260679318) (lf 1777753) (lf 3309933)) (node (lf 105563922071704) (lf 35738222010401) (lf 16309379299) (lf 133051376877596))) (node (node (node (lf 13624254603) (lf 128655343566906) (lf 13624254603) (lf 13624254603)) (lf 8633913991695749628042) (lf 927853687049044106) (lf 133605898215603)) (node (node (lf 5570453523) (lf 1876092) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 63228026183699) (lf 3293453)) (node (lf 50029859659787) (lf 279256166205636650) (lf 119311441666201) (lf 100065222246416)) (node (lf 827445) (lf 811075) (lf 16040878279) (lf 15704342558))) (node (node (node (lf 112710479126669) (lf 13825065027) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 13758980237) (lf 1103514964915290292)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 14832804051) (lf 3162419)) (node (lf 103914654638221) (lf 35738222026781) (lf 6241869853) (lf 10200793112)) (node (lf 100617059377319) (lf 1876173) (lf 1117020815994978472) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 917539) (lf 155655) (lf 155655)) (lf 11342766215) (lf 12027628456416746422278) (lf 58830449360938)) (node (node (lf 25840603766799) (lf 1597530) (lf 25840603766799) (lf 25840603766799)) (lf 26941189349415) (lf 14832738445) (lf 7986896983)) (node (lf 954862087519248530) (lf 4094074931) (lf 14564368533) (lf 3309885)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 6241755165) (lf 105563317338136))) (node (node (node (lf 4764803079) (lf 128654538260526) (lf 4764803079) (lf 4764803079)) (lf 11879653543) (lf 7047094345) (lf 110016382146554406048989228)) (node (node (lf 927820697673220230) (lf 13825343566) (lf 927820697673220230) (lf 927820697673220230)) (lf 1450033) (lf 8781650092566125297806) (lf 136905574121688)) (node (lf 963870386017198214) (lf 65424767508519) (lf 122610110881943) (lf 3162451)) (node (lf 2214830097) (lf 4362592315) (lf 14967029966) (lf 102265050841116))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 58829979623499) (lf 62129386946608)) (node (node (lf 114910844559501) (lf 16241279066) (lf 114910844559501) (lf 114910844559501)) (lf 97318524526737) (lf 101553901283135817486237712) (lf 1958111)) (node (lf 972865490711134356) (lf 66524816023607) (lf 5973401625) (lf 3252619)) (node (lf 417827) (lf 292768064666468384) (lf 958565) (lf 11677319198))) (node (node (node (lf 13624369291) (lf 13087801408) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 5436448843) (lf 2007157)) (node (node (lf 14161191059) (lf 16241279088) (lf 14161191059) (lf 14161191059)) (lf 92487031301390908245950482) (lf 133605092909203) (lf 3227941)) (node (lf 102265051635858) (lf 103916399648923) (lf 1117012018828214424) (lf 113259361976336)) (node (lf 1417385) (lf 827465) (lf 130857454813350) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 12282290311) (lf 113812943986823) (lf 131407411962027)) (node (node (lf 43432789794827) (lf 1597552) (lf 43432789794827) (lf 43432789794827)) (lf 279249568330465294) (lf 423382350740144198) (lf 2039929)) (node (lf 30238650343447) (lf 7852204085) (lf 9003002018649834406036) (lf 3195205)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 14832730268) (lf 10201284632))) (node (node (node (lf 11208302727) (lf 11677958190) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 14564270279) (lf 130307833233580)) (node (node (lf 1187857) (lf 14362034262) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 5436465229) (lf 16712007896)) (node (lf 2066179465188917542920) (lf 4353710854812276670486) (lf 118211661586583) (lf 3162467)) (node (lf 4362346521) (lf 4228341815) (lf 51683221241936) (lf 113260167282716))) (node (node (node (lf 900812294115631238) (lf 12482797626) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 99740291179273090748661770) (lf 65428660052019)) (node (node (lf 6493974569610265067656) (lf 917605) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 114912791199888) (lf 3293443)) (node (lf 1269787) (lf 66524816023605) (lf 8120901705) (lf 3219847)) (node (lf 1466531) (lf 12953551024) (lf 2007269) (lf 548894))) (node (node (node (lf 9887797121271134789642) (lf 12885729344) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879686315) (lf 7315529805) (lf 112434528969722038816768052)) (node (node (lf 12013756563) (lf 16241361010) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 1744981) (lf 3162407)) (node (lf 3394471143134332141588) (lf 103366643826858) (lf 423388948615282714) (lf 15369109520)) (node (lf 1876141) (lf 1646787) (lf 1908841) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 118211393151111) (lf 1071986469458493610)) (node (node (lf 96216999387275) (lf 16644595832) (lf 96216999387275) (lf 96216999387275)) (lf 131403519221931) (lf 122609573945547) (lf 66528440164409)) (node (lf 100615582834823) (lf 12148170901) (lf 4353854988144777773126) (lf 3342661)) (node (lf 2214846493) (lf 106115557187741) (lf 778319) (lf 133051108442136))) (node (node (node (lf 13355835527) (lf 13087719478) (lf 13355835527) (lf 13355835527)) (lf 32438747504683) (lf 15638077641) (lf 16040943791)) (node (node (lf 97316511015053) (lf 14362214486) (lf 97316511015053) (lf 97316511015053)) (lf 35737416605713) (lf 7583965263) (lf 68727262249052)) (node (lf 119307280507029) (lf 12282380438) (lf 972895731106496662) (lf 3309929)) (node (lf 106113677893777) (lf 4228309023) (lf 1859683) (lf 15369207836))) (node (node (node (lf 9597722763) (lf 12482986042) (lf 9597722763) (lf 9597722763)) (lf 6862972516324592599178) (lf 129206375243915) (lf 134706483716307)) (node (node (lf 7674638256168252850312) (lf 16643981413) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446912544912) (lf 50033618231379) (lf 3260681)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 136903762043093) (lf 9663963152)) (node (lf 827433) (lf 581699) (lf 16040927431) (lf 737310))) (node (node (node (lf 112710479093899) (lf 133053792796736) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 14027432139) (lf 134706483601589)) (node (lf 1220629) (lf 133603213631667) (lf 7852466261) (lf 3326251)) (node (lf 121506840682651) (lf 1548349) (lf 6241869909) (lf 136349106503696)) (node (lf 30239724216359) (lf 1745097) (lf 16712016041) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 113261375242286) (lf 1597587) (lf 1597587)) (lf 7046832169) (lf 5436416071) (lf 62129722712141)) (node (node (lf 113811198713999) (lf 13825163342) (lf 113811198713999) (lf 113811198713999)) (lf 1071953480082866342) (lf 122609439662223) (lf 545000433883349048)) (node (lf 118209782145159) (lf 16443154581) (lf 4353854987594686316566) (lf 3162443)) (node (lf 35736342749201) (lf 106115557073053) (lf 6376087583) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 12214640694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831894059) (lf 8560262142083443769480) (lf 62129454063665)) (node (node (lf 114909770817679) (lf 827482) (lf 114909770817679) (lf 114909770817679)) (lf 62126769446929) (lf 5436448785) (lf 974943)) (node (lf 119307817394325) (lf 35737953558581) (lf 5973401685) (lf 3285391)) (node (lf 105563922071696) (lf 35738221944865) (lf 8929278099347788546210) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 12483166266) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 8634004080183119200394) (lf 134156727894226)) (node (node (lf 3025491222364862709779) (lf 15704391786) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32439284441139) (lf 102158438002440724053245970) (lf 3326221)) (node (lf 50031738740763) (lf 279256166205636634) (lf 136903762043033) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 1630403) (lf 16040878247) (lf 917534))) (node (node (node (lf 112711552868493) (lf 13826023502) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 14832771277) (lf 1117027413064843444)) (node (lf 117108257235091) (lf 8929043885775664726162) (lf 16443416787) (lf 3326259)) (node (lf 121508719763613) (lf 68723839311931) (lf 68725718605853) (lf 10939990040)) (node (lf 96218610196615) (lf 1876181) (lf 59930564976683) (lf 14362632278))))) (node (node (node (node (node (lf 286727) (lf 1335408) (lf 286727) (lf 286727)) (lf 100617059360903) (lf 12027664485213765386246) (lf 131407546245347)) (node (node (lf 43432789811215) (lf 1876163) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 15906480269) (lf 7986896951)) (node (lf 1237015) (lf 3557187605) (lf 16443482325) (lf 3326269)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 8389369885) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 11677859886) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 7047159881) (lf 110016824868412175078228012)) (node (node (lf 927837190414786698) (lf 133054732320846) (lf 927837190414786698) (lf 927837190414786698)) (lf 35737416622125) (lf 8781650092566125265038) (lf 16712106216)) (node (lf 963870385950048390) (lf 65424633258023) (lf 119311441649815) (lf 3211609)) (node (lf 4362346525) (lf 4362592311) (lf 6241853521) (lf 105563585773596))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 58829979639883) (lf 1990771)) (node (node (lf 97317584773257) (lf 16643981402) (lf 97317584773257) (lf 97317584773257)) (lf 106114751783081) (lf 114912858316945) (lf 1949918)) (node (lf 972861642219094152) (lf 31339772715033) (lf 66526426882073) (lf 3277175)) (node (lf 811043) (lf 292768064398032928) (lf 1876195) (lf 12214255646))) (node (node (node (lf 13624500363) (lf 113262583201856) (lf 13624500363) (lf 13624500363)) (lf 4094009357) (lf 6241755211) (lf 68727597867123)) (node (node (lf 10403111059) (lf 16643981424) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 963886882651390098) (lf 3260709)) (node (lf 102265051635850) (lf 103916399583387) (lf 51133398278219) (lf 117657408552976)) (node (lf 1482921) (lf 827469) (lf 127558517047462) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 14430052551) (lf 129207851638955)) (node (node (lf 25840603750407) (lf 16241279043) (lf 25840603750407) (lf 25840603750407)) (lf 279249018239107086) (lf 423382350740144142) (lf 66528440393833)) (node (lf 47830836387863) (lf 4094074901) (lf 1761367) (lf 3227973)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 1826911) (lf 15369175064))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 15638012103) (lf 130307430383788)) (node (node (lf 2951623176328392572936) (lf 14362124374) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416622097) (lf 62127843434573) (lf 68727329366109)) (node (lf 3246879176145877778452) (lf 100617327796375) (lf 122609976533143) (lf 3342691)) (node (lf 4362346513) (lf 4228341807) (lf 51683221241888) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 13087752250) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167055019) (lf 99740291233316286277107722) (lf 531488535422451762)) (node (node (lf 7674566190327676371080) (lf 1876080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 114912791167120) (lf 3326211)) (node (lf 32437673631771) (lf 35737953443865) (lf 5973286937) (lf 83572547584016)) (node (lf 1859747) (lf 12953551008) (lf 16040927459) (lf 1597470))) (node (node (node (lf 86321394720907) (lf 15369502784) (lf 86321394720907) (lf 86321394720907)) (lf 12684992683) (lf 5436448781) (lf 112434676557187076642734132)) (node (node (lf 14161240211) (lf 16644014200) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 5973385299) (lf 3211559)) (node (lf 3394471143134332141580) (lf 103366643826842) (lf 423388948615217178) (lf 128652524994576)) (node (lf 1876149) (lf 1679555) (lf 66528037642313) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (lf 2751782921) (lf 13893165191) (lf 1071985919098699946)) (node (node (lf 113809185431691) (lf 1015875) (lf 113809185431691) (lf 113809185431691)) (lf 96218744414351) (lf 122609439695047) (lf 66528305946681)) (node (lf 118207768879239) (lf 16443154611) (lf 3468384250458863616022) (lf 3162439)) (node (lf 18144022437905) (lf 103916399665309) (lf 778271) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 113261912113206) (lf 11208417415) (lf 11208417415)) (lf 58827026571307) (lf 14027399305) (lf 1958095)) (node (node (lf 88520417992841) (lf 133055269191766) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446957) (lf 5436465169) (lf 68727262249020)) (node (lf 88520954929289) (lf 100617260679318) (lf 999917878962077846) (lf 3342697)) (node (lf 106113677861009) (lf 4228243487) (lf 13060772240729089523746) (lf 128653330300956))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 8633859947400709554314) (lf 129206509461643) (lf 134706483716275)) (node (node (lf 7674638256168252833928) (lf 16644874360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 864788446912512144) (lf 47834460741651) (lf 3293449)) (node (lf 50029859659795) (lf 1531963) (lf 119311441764505) (lf 10939924496)) (node (lf 434221) (lf 614467) (lf 16040927399) (lf 827422))) (node (node (node (lf 112711552835723) (lf 136352327729216) (lf 112711552835723) (lf 112711552835723)) (lf 11879686285) (lf 14832738507) (lf 136905641074869)) (node (lf 29138736029715) (lf 133602945163411) (lf 7852433429) (lf 3244337)) (node (lf 103914386186389) (lf 35738222026805) (lf 6241869901) (lf 9664692240)) (node (lf 30239724199943) (lf 1876169) (lf 15638012073) (lf 13825064995)))) (node (node (node (node (lf 873787397950750854) (lf 117659421818926) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825541129) (lf 5973286983) (lf 62129722712109)) (node (node (lf 113811198697611) (lf 13825253454) (lf 113811198697611) (lf 113811198697611)) (lf 1071953480082866318) (lf 8781650092566125297862) (lf 545000433883217976)) (node (lf 819738705199775878) (lf 1098981675319574676) (lf 122610110882003) (lf 3244363)) (node (lf 2214846481) (lf 864795044787683500) (lf 6376054815) (lf 10940022812))) (node (node (node (lf 13745036271623) (lf 15369420854) (lf 13745036271623) (lf 13745036271623)) (lf 90068884532266470469812234) (lf 1663051) (lf 62129655578704)) (node (node (lf 114910844559503) (lf 1876058) (lf 114910844559503) (lf 114910844559503)) (lf 91882494582086001678942224) (lf 7583965257) (lf 974911)) (node (lf 119307280490633) (lf 31339772813337) (lf 48934106603545) (lf 3277173)) (node (lf 105563922038928) (lf 35737953509409) (lf 827491) (lf 10469998620))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 1053954476615417994) (lf 134156727894194)) (node (node (lf 10134659219) (lf 133056611369066) (lf 10134659219) (lf 10134659219)) (lf 32439284424723) (lf 133605092925651) (lf 3326229)) (node (lf 102814874558611) (lf 279256166205571098) (lf 136903762026649) (lf 105562780467216)) (node (lf 1384611) (lf 1663171) (lf 15235342503) (lf 16241279006))) (node (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 15906218125) (lf 15906513101) (lf 8121147507)) (node (lf 99516339658901) (lf 8929061900174174208146) (lf 14295916693) (lf 3211577)) (node (lf 103914386137229) (lf 68723570860085) (lf 8389369941) (lf 95667712540696)) (node (lf 11745435815) (lf 1026937276964864194) (lf 59380809351242) (lf 737315))))) (node (node (node (node (node (lf 548871) (lf 16241279011) (lf 548871) (lf 548871)) (lf 12282355879) (lf 118211393167559) (lf 130307900334251)) (node (node (lf 43433863553039) (lf 15705071722) (lf 43433863553039) (lf 43433863553039)) (lf 279249568330498086) (lf 8707854109071898132620) (lf 7986667575)) (node (lf 17044108140563) (lf 7852171315) (lf 14832803989) (lf 3350935)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 14832795852) (lf 113259898847256))) (node (node (node (lf 9597689991) (lf 133052584837166) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 5973286921) (lf 130307900154029)) (node (node (lf 927837190414786694) (lf 136353267253326) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688749) (lf 8781650092016033906830) (lf 16712106200)) (node (lf 1253401) (lf 2287648496959042666518) (lf 122609976631495) (lf 3277145)) (node (lf 35736342700049) (lf 4362592303) (lf 6241853473) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 12214829110) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 50033081278475) (lf 65428794531923)) (node (node (lf 114910844559497) (lf 1015898) (lf 114910844559497) (lf 114910844559497)) (lf 97318524493969) (lf 114912858284177) (lf 3162371)) (node (lf 972865490711134344) (lf 66524279136281) (lf 8120901717) (lf 3342711)) (node (lf 1368227) (lf 106115557105825) (lf 1908965) (lf 12482723870))) (node (node (node (lf 7453250302387237781643) (lf 117660629778496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 7315497035) (lf 68727597867093)) (node (node (lf 12013723795) (lf 1015920) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 1089987672217763986) (lf 3309861)) (node (lf 102264984453258) (lf 102816351084699) (lf 51133398278171) (lf 9664413712)) (node (lf 1876137) (lf 827477) (lf 130857454583974) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 1015843) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 13490512007) (lf 1071986469458690250)) (node (node (lf 43432789794823) (lf 16241942642) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510375) (lf 423382350740111374) (lf 66528440393817)) (node (lf 100615582834835) (lf 7852236853) (lf 65426915254355) (lf 3260741)) (node (lf 34636696870935) (lf 106115557187765) (lf 778331) (lf 128653061865496))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957384) (lf 13490512009) (lf 1958123)) (node (node (lf 2951695242168969052172) (lf 15369683030) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 62126769446959) (lf 5436465225) (lf 68727329235005)) (node (lf 88520954929301) (lf 100617260679318) (lf 999917878962176198) (lf 3178857)) (node (lf 88521223381137) (lf 4228341791) (lf 51683221176352) (lf 10469720092))) (node (node (node (lf 1138699) (lf 113262180548666) (lf 1138699) (lf 1138699)) (lf 129204361715851) (lf 129206509478091) (lf 531488535422320690)) (node (node (lf 7674638247921714299016) (lf 16241279077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 864788446912544936) (lf 114912656949392) (lf 3350935)) (node (lf 50029859676187) (lf 66524816023593) (lf 8120901657) (lf 85771570872336)) (node (lf 368681) (lf 106115489988768) (lf 15638225095) (lf 13825064990))) (node (node (node (lf 95117487743115) (lf 128655746220096) (lf 95117487743115) (lf 95117487743115)) (lf 11611234445) (lf 7315628109) (lf 136905641320661)) (node (lf 14161436819) (lf 133602810945683) (lf 7852433491) (lf 3162411)) (node (lf 88521223397525) (lf 103366643761306) (lf 423388398255423514) (lf 9664593936)) (node (lf 1026919682631073954) (lf 1745091) (lf 13282196222757233557544) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 105564793733166) (lf 1597579) (lf 1597579)) (lf 7046766631) (lf 14430036103) (lf 1941613)) (node (node (lf 96216999387271) (lf 1597564) (lf 96216999387271) (lf 96216999387271)) (lf 131403384971431) (lf 113813078204559) (lf 66527500640313)) (node (lf 118209782161559) (lf 12685058197) (lf 4353854988144777773078) (lf 3211591)) (node (lf 35736342749209) (lf 103916399599773) (lf 6376087639) (lf 10201563160))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 58827831877675) (lf 15638143177) (lf 1958063)) (node (node (lf 97316511015049) (lf 136353804124246) (lf 97316511015049) (lf 97316511015049)) (lf 62125695672337) (lf 62127843434513) (lf 68727262117948)) (node (lf 119307817394327) (lf 12282282134) (lf 999917328870719638) (lf 3244397)) (node (lf 88521156264080) (lf 1581121) (lf 13060808269526108487714) (lf 10469900316))) (node (node (node (lf 11476770955) (lf 15369453626) (lf 11476770955) (lf 11476770955)) (lf 8633913990596238000266) (lf 1053955576194228418) (lf 134706483585203)) (node (node (lf 1204243) (lf 1015909) (lf 1204243) (lf 1204243)) (lf 864788446778294416) (lf 63228026216531) (lf 3244301)) (node (lf 32437673615371) (lf 2287666513556575436826) (lf 136903762043081) (lf 95667175669776)) (node (lf 827437) (lf 680003) (lf 15637995687) (lf 1875998))) (node (node (node (lf 95118293082253) (lf 12885917760) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 15906480331) (lf 1117027414004498644)) (node (lf 10182981059645553156114) (lf 133603213598867) (lf 14564368595) (lf 3326257)) (node (lf 121508719730843) (lf 35738222026797) (lf 8389369947) (lf 85772107743256)) (node (lf 10846928731713944436742) (lf 1745101) (lf 136904835670185) (lf 13825761358)))) (node (node (node (node (lf 1105927) (lf 11677679662) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 7047028807) (lf 68726792478765)) (node (node (lf 113811198697607) (lf 15369617486) (lf 113811198697607) (lf 113811198697607)) (lf 1071953480082833550) (lf 8191291231262545068174) (lf 545000433077911608)) (node (lf 963853893275631750) (lf 1499191) (lf 119311441748119) (lf 3342667)) (node (lf 4362346527) (lf 851282596235411612) (lf 6375989279) (lf 95667980976156))) (node (node (node (lf 22541666164743) (lf 128655075131446) (lf 22541666164743) (lf 22541666164743)) (lf 102816082665643) (lf 50033081294923) (lf 62129655578672)) (node (node (lf 97316510998665) (lf 15704342618) (lf 97316510998665) (lf 97316510998665)) (lf 91882494649641645356941328) (lf 5436416017) (lf 778303)) (node (lf 720660063086346376) (lf 35737953558569) (lf 5973401673) (lf 3309941)) (node (lf 319523) (lf 292768064666533936) (lf 860261) (lf 286750))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 3020251149) (lf 1053955576127045770) (lf 134156727763122)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 63225878470707) (lf 118211795902611) (lf 3178789)) (node (lf 102814874558603) (lf 279255615845777434) (lf 136903761928345) (lf 9664225296)) (node (lf 1417379) (lf 1728707) (lf 16040648871) (lf 16643981342))) (node (node (node (lf 918828891648401546) (lf 14362894422) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 14027432077) (lf 8121147479)) (node (lf 117108525703317) (lf 8929061901273685835922) (lf 14832836821) (lf 3309881)) (node (lf 121508719730837) (lf 68723570860077) (lf 6241820701) (lf 100065759117336)) (node (lf 100616656707719) (lf 1630279) (lf 59380809351210) (lf 1335386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205a477c5c10c49 0x1d72478c2b10576 0x23c64788757055e 0x12cc479c5930915) (w 0x23de21883fc91eb 0xf1247cc0830511 0xde41e148fb855a 0x23942a7879091fb)) (q (w 0x240602e80a091ff 0x1782481c4310ac5 0x15641fe49058b72 0xe9c1d28812920f) (w 0x242e2ca85b09213 0x89c2fc490d833e 0x244601784a4921f 0x1294489c47311ed))) (q (q (w 0x131426383fc922b 0x246624383fc922f 0x189438687430e6d 0x934150462587d2) (w 0x44c10283369237 0x247e179836a923b 0x1eda490c2af0789 0x1f1a491c8c10af2)) (q (w 0xcca492c7c3049a 0x6a42d84927821e 0xeb440b49298982 0x20bc1d987c89257) (w 0x24be08a8534925b 0x24c6414867f1039 0x24ce33f86871089 0x24cc45b8681106d)))) (q (q (q (w 0x245648a84a6926b 0x24de2c785950fa5 0x205249cc23b0511 0x16c249dc3a70746) (w 0x24f6428885f0a82 0xf142d886970c85 0x72c17b801c8d2f 0x1b7c3a486f8927f)) (q (w 0xefa37cc1db05c6 0x17c309494186f6 0x177c29a4943853a 0xf024a3c6c5128b) (w 0x252e0cf894986f6 0x1aaa4a6c2070bc5 0xea41e1494f8ab6 0x21fc3fd801c92a3))) (q (q (w 0x25561d183c292a7 0x1f4a4abc5950b5d 0xeac3e349598b2e 0x220c3ff801c92b7) (w 0x214c0ae815f0fff 0x204444b801c92bb 0x218c3f7801c92bf 0x21343f5801c8fdf)) (q (w 0xf44139839e8fd7 0x1b3c3894961879a 0x12724b1c6e907d2 0x155448349658822) (w 0x259e103829a920f 0x58a4b4c6390d89 0x205a0b1c1650026 0xd6a0b2c8650c72))))) (q (q (q (q (w 0x19fc476496b85b2 0x1a0441a496d9172 0xebc3e4496f914e 0x1a1c41749718746) (w 0x1a1c3e8497390ce 0x1f9c00e49758f8a 0x90414e49779066 0x25ee16083ce92f3)) (q (w 0x219c41b8343116d 0x25fe343884692fb 0x21124c0c2070671 0x1a9a4c1c8370a82) (w 0x89c0f749858ab6 0x1bf43a586e0930f 0xb140f746fd83b6 0x20f43f38813071e))) (q (q (w 0x7ba3f3c273105a 0x1fec0f749898582 0x1c241f447fb915e 0x236440881ee9317) (w 0x214433f885e9023 0x1f4433f87de931b 0x264634087de931f 0x1b3c37449938f8a)) (q (w 0x27415046cf83b6 0x16c15046e98496 0x265e1d287c4932b 0xdaa4c4c2c51311) (w 0x26661c883cb04d6 0x1aac2e58671130d 0x19724c3c1c70d4e 0xdaa4cdc5c50b96)))) (q (q (q (w 0x21424cec36d00c2 0x93414d499f8b22 0xf6c1ef85369343 0x26961d888169347) (w 0x21ca4d3c24d0c25 0x21d24d4c8750cfa 0x21ca4d5c82f0d02 0x1e424d6c8670d06)) (q (w 0x16e430849af8c86 0x26ce2c885ae9363 0x12924dac5b90cc1 0x135c2b549b78822) (w 0x71c0e583309373 0x127402f80a09377 0xc4419849bd894a 0x1f0c1d78814937f))) (q (q (w 0xed41d687c69383 0x26fc4c449c39382 0x1f424c4c9bb040e 0x166c455495992b2) (w 0x179a2cec9590b3a 0xa824acc2070c6e 0x128c03289bb840e 0x1ef24e2c09d0c72)) (q (w 0x724e3c37b06f2 0x18e43e687c70dd2 0x1f241d387c29393 0xea41da88169397) (w 0xf842f449cb9396 0xea41e249cd87b6 0x1bf637e8352939f 0x1b0c125899506dd)))))) (q (q (q (q (q (w 0x1f8c40c801c932b 0x21ec3fb801c93a3 0x274e18981028fef 0x27562e285cb0cb5) (w 0x2744ebc24b0539 0x276e1da828a93b3 0x27762aa84df0a61 0x277e0fc82c5053d)) (q (w 0x27861c782e506d5 0x278e2e385cb0d49 0x43c4f2c2f10665 0x18c30985ba93cf) (w 0x150441449e9802e 0x9ec30949eb903a 0x11f431649ed84da 0xfdc26749ef8b92))) (q (q (w 0x105425244cf87e6 0x27ce1c583c093e3 0x27d61c0823b06b9 0xd6a4fbc5450d39) (w 0x17406549f985be 0x18642ff49fb80ae 0x27fe178836c93fb 0xa22500c6190d65)) (q (w 0xac43204a038546 0x8c41464a058982 0x282611d828c940f 0xdb41b8826d04a9) (w 0x1b7c3a486c69417 0x1f7a506c1db0012 0xdcc1b64a0f8cca 0x284e1b986b49423)))) (q (q (q (w 0x1f8250ac5030205 0x1b1c0044a0f941e 0x9ac1e546c78d92 0x96612c82550722) (w 0x1ae2364c6650d6d 0x198c35a4a178c32 0x286e13582569433 0x1e5250ec2a30785)) (q (w 0xf2a50fc3410686 0x8ec4144a21873e 0xdcc35b4a2390be 0x289e1a3869c944b) (w 0x28a603080630c29 0x1852515c6170d69 0xf12516c05d00be 0xac43214a2f8686))) (q (q (w 0x28ce26086429463 0x190251ac3430f91 0x9cc14e4a378c2e 0x88c14e4a3984da) (w 0x28f61b983c29477 0x1c2638487490e45 0x282a38dc7490e35 0x282e1b887238392)) (q (w 0x28fe41282ad0edd 0x28fa520c281055e 0x8ec1434a3f91e2 0x29161a388749487) (w 0x129a523c6190c81 0x2592524c6350822 0x13fc1fe49658c6a 0x29360f482d69497))))) (q (q (q (q (w 0xb4a527c4130a6d 0x21d2169c2d503c6 0x8ac35542d58d4e 0x294e12782a094a3) (w 0x178a52ac6190c79 0x1dec00e4a57841a 0xb74506477b8f0a 0xc6433d478585b6)) (q (w 0x7760ee801c941b 0xce252cc43307f9 0xac41454a5b85e6 0x297e179837094bb) (w 0x76a530c39106dd 0x9cc1e6496392c6 0x198c35b4a6387a2 0x299e2bd86b894cb))) (q (q (w 0x10622fbc5f70d45 0xfdc2c54a698856 0x13042d845898b12 0x29ae03184a68b17) (w 0x196a536c2f30665 0x150c2d64a6f8a0a 0x26c631789b094e3 0xcca539c2f30cc1)) (q (w 0xdec1ad4a7585ce 0x19f43604a77875e 0x29ee2c786c094f3 0x29f621984290bcd) (w 0x142a53fc5b90cb5 0x1232285c52b0a4a 0x18642fe4a818966 0xb4217804c9507)))) (q (q (q (w 0x2a1e0d883cc950b 0x15b2544c37b108d 0x53c2b64a8b82b6 0x11143014a8d888a) (w 0x7412081ee951f 0xdaa548c20903fa 0x16c2549c3150632 0x9c0264a95896a)) (q (w 0x14da013c0d501a2 0x15b254bc5a10822 0x28ec1504a998aee 0xc44de4a3b8c72) (w 0xbcc32e4a9b894a 0xc54355867a953b 0x10b4272865b0cc2 0x16e420c8a6907e6))) (q (q (w 0x2a8633785f8953f 0x19ea551c4b30c79 0x2a9632d8661062a 0x17842f58aa31049) (w 0x2a9e30b85b90d86 0x20ac554c5770d65 0x149c32d8aab8cc6 0x206c40f8aa7153e)) (q (w 0x185430884550c2e 0x16e436188191042 0x16343604a9f8026 0x1232556c681154f) (w 0x2ac60428aaf896a 0x2ace33785530d4d 0x18b255ac5790b59 0xfdc4108a9f0492))))))) (q (q (q (q (q (q (w 0x2ade25785b0953f 0x16b255cc9c30d81 0x15dc2d64abb8a9e 0x2afe16683d0957b) (w 0x20741d58687154d 0x197c49f88151566 0x2a9e40c8a9f0cde 0x24fc330860706e1)) (q (w 0xeac55688289567 0x2ab640c8ab3102a 0x185c559caa9103d 0x2b0e2c285ac9583) (w 0x197c3318ac11055 0x2a7c00e8aad01d6 0x2a9e55387e31032 0x197c3318ab31055))) (q (q (w 0x185c553881305ea 0x1f8c40c8a9f003a 0x2a9e2bb882a953f 0xcda556c1ff0661) (w 0xe4c5434ab383fe 0x1c4e38983e89583 0x204a562c043027d 0xe42f14ac78766)) (q (w 0x18b40f18aa10bc2 0x2a7c1fb85b90cb6 0xcc254fc8210d86 0x18c43624aa18caa) (w 0x198c30b8aa89593 0x6ac1e04aa99056 0x16ba566c37b1597 0x6742d84acf8952)))) (q (q (q (w 0x196c30286c495a3 0x24fa302c6171556 0x181440f4aab84a2 0x4c1294605953e) (w 0xdc2984a9f85f2 0x6ac2d64ad38a5e 0x29de0ad8a7695ab 0xcda56bc6630d65)) (q (w 0x190256cc039006e 0x14e42d54adb8966 0x2b7e2f5863c95bb 0x204a570c5390b59) (w 0x2b8e4e183b305e6 0xe41008aab153d 0x19ec2f985e10bc6 0x198430a831503de))) (q (q (w 0x189c2dc862f0cb6 0x1f8c30283fd08ee 0x15a2302c8191042 0x10f42b44a9f8b1e) (w 0x27ae4f585ac95cb 0xcca573c4b30b55 0x10f430a4ae981d2 0xfdc316856904e2)) (q (w 0x18bc3624aeb89ca 0x2bbe2f986aa95db 0x206c578c5eb1545 0x2bce29385a10bc2) (w 0x2bd62f982010bc5 0x2bde33882e90cb9 0x2baa386c70d07d1 0x2aa432e80ef15e6))))) (q (q (q (q (w 0x18bc2dc84d10c2e 0x15dc576858d104a 0x208440c86051056 0x1a46348863c8c0b) (w 0x17842f180390831 0x2bae20a85e89553 0x243e2f0890f0bd1 0x207a579c15b06b9)) (q (w 0x15dc54f46058c0a 0x2bee0a5856a95f3 0x16ba56ec4b315b9 0x56c1af4afd8aee) (w 0x2c0602180cc95ff 0x2c0e33882e90cbd 0x14bc29b81170ac5 0x1c4638883e8960b))) (q (q (w 0x1b02583c577103d 0x45c1994b098b36 0x16b2586c2f31617 0x2142474b0f8332) (w 0x1c2638483e89623 0x1a62589c1510ad9 0x2b8c3e146998a8a 0x2c561d5881495c7)) (q (w 0x2c5e49d82f31211 0x1844307806508b1 0x2b1e56387c29633 0xbd40f185f914ad) (w 0x105449f801d04a6 0xd84136825294af 0x10f447a881a9637 0x208448783ff104a)))) (q (q (q (w 0x20843f1890f14ae 0x14ba52bc0651032 0x19bc52b4b1d8822 0x183c32d86611362) (w 0x295e31786050b72 0xd6247ac3ff11e9 0x205440b837b162e 0x7bc13582470796)) (q (w 0x8c441087e30be6 0x83240ac31505b2 0x148400e8aef05ea 0x17842f18aa90072) (w 0x196c4158aa5102a 0x26c433080651636 0x295c1fe844f0fc6 0x16e430788211032))) (q (q (w 0x18bc362862f0c0a 0x20560a7856a8fc7 0xcc252bc3410789 0x274a554c333006a) (w 0x72c17e49d381c2 0x8360e3820c85fb 0x139233bc5cb0ced 0x172c33c44e587be)) (q (w 0x16ee0e685ba8cf3 0xbea20cc3db0831 0xf7c27342fb8396 0x94e0e4825289cf) (w 0x95212bc1c904ad 0xf7422c42558392 0x13a61ef84e888b3 0xbe217fc1cb05fd)))))) (q (q (q (q (q (w 0x172c33d42f98396 0x11761ee845c8cf7 0x115a22dc3dd08b5 0xf7422f445787ba) (w 0x244e1ee891288bf 0x18b22fcc5c70bf1 0x1724314462d8b92 0x18ae2e4862a8c53)) (q (w 0x28fa4b2c5a112c9 0x72450d4a3f876e 0x29a61ed8a689437 0x1012506c5051419) (w 0xf54226440587a6 0x112e1ea844a889b 0x17ba11ec1c10479 0x170c33645ef8b7e))) (q (q (w 0x19ae2e1866a8cdb 0x188a171c1c305c5 0xf5c26d46238b82 0x7de0df81f689b7) (w 0x16da201c3d30805 0x7142da45b7838a 0x16d608889dc838b 0x293a4ecc63913b1)) (q (w 0x44c55949dd8b42 0x2a662c78a98949f 0x9624a0c3a31281 0x70c37c42598392) (w 0x2a460e48a908df3 0x27224a5c3a91295 0x7344f449c98f82 0x14662c8851893d3)))) (q (q (q (w 0x2a52559c5930b61 0x163c55e4a958b3e 0x2c6e2c7856a962f 0x1b02588c59f1621) (w 0xe8c5664b1f8d0e 0x1b2e3658008959b 0x76a004c6cd0011 0x1b840ed46cd8dbe)) (q (w 0x1b8637181da8dbf 0x76a371c6e503b5 0x1c2c1f441db8dce 0xfa638783e88dcb) (w 0x1a22373c7450d11 0x1d2439546898e8e 0x1c3e3a487148e17 0x1bba375c7490dd5))) (q (q (w 0x1d2c36f46ef8e92 0x1b963a586e48dbf 0x1b82368c7430da1 0x1d0c38646e18e86) (w 0x1b4e39d86d28e1b 0xfa2371c73b0dc5 0x1ca436a43e98e76 0x1b6639486d88dab)) (q (w 0x1b2a38ac7290e31 0x1ca438846cb8e52 0x1b6e38386da8e23 0x1bca36ec7070db9) (w 0x1c1c37b46f38e0e 0x1bee38386fa8def 0x22382c7070e09 0x71c00e40098e0e))))) (q (q (q (q (w 0x7860f0801c838f 0x720e6c1cd0039 0x72c00e41c98392 0x77e0ef801c8397) (w 0x72383c7c10039 0x201400e47199012 0x1cae3ce801c8e53 0x7239dc80d0039)) (q (w 0x1d5400e47439002 0x3e00781ee803b 0x7ba00ac01503dd 0x1fcc0f740198032) (w 0x16de1ec85b683df 0x16da0e2c3d90389 0x16f40e243d98b7a 0x16de2e285ba838b))) (q (q (w 0x7322ddc5cb1419 0x22140f741cd87c2 0x1c1e3e6870683df 0x1ca238cc88f0e31) (w 0x1ea439547299116 0x1cee449873a8e57 0x723a1c8870e85 0xeb44fa401d8ec2)) (q (w 0x1d162c98a80875b 0x27a23a3c59b1515 0x67454a474980c2 0x1d564cf893c8e97) (w 0x13923b0c20b05f1 0x1e7607781cb082e 0x72a3d4c0ef0cb9 0x13923e0c015001e)))) (q (q (q (w 0x15a23d4c65b0f52 0x18412a47f3888a 0x20161bd89549003 0xf32404c15b06b5) (w 0x11142b7480d873e 0x24f627c8a6e910b 0x267e32e84fb0cc1 0xf024f4c4451505)) (q (w 0x18d436249f586a2 0x1b3a537c81b141b 0xe045334a818712 0x2a2e2bd8a8c94cf) (w 0x197a54ac0e909c9 0x82c19b4b218cf6 0x2c9602e82549647 0x5400c800f13a1))) (q (q (w 0x2ca6268865e964f 0x1c8e179872314bd 0x1a6a595c4170a6d 0x1a143604347868e) (w 0x2cb60a8856a8d37 0x1ada597c3930799 0x9c43164b318716 0xc40e34b338c2a)) (q (w 0x2cde3888732966b 0x99c31187110e71 0x2cee02f89d09673 0x122a59ec6190d69) (w 0x9cc168448b888a 0x20a259fc3d1079a 0x1a0c3604b4194f2 0x20562bd88149687)))))))) (q (q (q (q (q (q (q (w 0x2ba25a2c6630d4d 0xcc29b4ae981de 0x2c9e4108b26968f 0x183a26dc70909b5) (w 0x13442b4470995ca 0x18bc268870895cb 0x51a384c7e30b72 0x2b744124b49845a)) (q (w 0x2d2e100833695bb 0x243a5a6c6650d65 0x18bc3628b4f8a4e 0x1f8c36089310b72) (w 0x20844118a79104e 0x134429749319052 0x3a42734b5187fe 0x188a5a9c5350a5e))) (q (q (w 0xc541b646238e6e 0x19362d9864c96ab 0x17825abc4d10ad5 0xfc458c4b59881a) (w 0x16e4317893116b7 0x1a4430b86191046 0x122440c882b0d82 0x12cc5a088271052)) (q (w 0x105c4974819904a 0x241631789049053 0x2a9240cc81915cd 0x2064412492f8b72) (w 0x24c62dc860e9033 0x45c29a4b418c5e 0x2066553881896bb 0x116a553c34f03b5)))) (q (q (q (w 0xb34593445b88ee 0x2d861cc801496bf 0x10125b1c1150a6d 0x1b3c39a4b658002) (w 0x2da60cf83c096cf 0x207a5b5c6651401 0x274c0a248199032 0x12cc0cc890a96db)) (q (w 0x9c41f8862c96df 0x16e449886150c0a 0x10b42f14b718c5e 0x12cc2d84b738bd2) (w 0x2dde18c867a96eb 0x16e449884751631 0x2de620b85349633 0x9445bdc15f06dd))) (q (q (w 0x116400984e496fb 0x1a5634a86b696ff 0x185430782470c59 0xe44123836e9703) (w 0xfcc2068b529707 0x2e1e1798330970b 0x1b025c4c4450919 0xa8c1e54b8b8cfe)) (q (w 0x2e3e2c285ae971b 0x17ba5c8c4b30b5d 0xe41064b37966e 0x1a9a5c9c5e30bc2) (w 0x13dc4894b958a72 0x155c2a983fc972f 0x2e662f885e08aaf 0x2de25acc5f116b1))))) (q (q (q (q (w 0x15741fe4b9b8236 0xc5433c4b9d8abe 0xe6c1cc8b5e973f 0x23da5afca8707a2) (w 0x1aaa47bc4ff08f6 0x175c19b4ba18be2 0x45c3558ba38a6a 0x2ace29c8ab2974b)) (q (w 0xce25d3cb43104d 0x175c2994ba985e2 0x1a9c19b84fb1757 0x1a9a5d6c1170d56) (w 0xb941b64baf8cea 0x12cc57e4bb1872a 0x2ece415881f104a 0x2a1c5dac3190cf1))) (q (q (w 0x205c3cf8bad0d4e 0x6640cf81930efa 0x1b0434288131766 0x209c5d3881d0f86) (w 0x11c0a348139032 0x2ede2598a549767 0x15dc56e4bb9904a 0x204c5ddc81f15bb)) (q (w 0xdc53448139056 0x2efe29085e0977b 0x15dc2f886050e11 0x19c435346059056) (w 0x204c30288188e13 0xbcc123836a8c0b 0x2f065778b929027 0x2eec40c86050d55)))) (q (q (q (w 0x20aa302c81f1056 0x2ee44114add95ba 0x15dc5004bb98bd6 0x2ee43518663104a) (w 0x2b7440c88231056 0x44c59146058c0a 0x2b76179836c9033 0x197a302c605103d)) (q (w 0x32a591c67105da 0x9cc1b54bb980ee 0x2f0e1c883ca9777 0x2f162dc862f16b1) (w 0x2f1e31a84110bc1 0x94a5e4c44f07f9 0x244429a4bcb84e2 0x1c6c22549118826))) (q (q (w 0x1dc0c1471b9316 0x29be3028a6e979b 0x2f3e26081a30b5d 0x25944888b3b0949) (w 0xc641b64b3b8822 0x2cec074853497a3 0x128a59dcb1d0822 0x3ec0784bd380ba)) (q (w 0xad415c86ce81f7 0x2f5e27083fc97ab 0x18fa5ecc0310419 0x6cc1e64bdb8546) (w 0x1c4439f866a97bb 0x292e23a8a4a8e7f 0xc3e18784f30e7d 0x2f7e27181190a61)))))) (q (q (q (q (q (w 0x2f8626e866f0cb5 0xc3e35c830f0d65 0xbe224ec44f0939 0x198c32f4be38622) (w 0x2f9e17b837097cb 0x20725f4c2ef0cbd 0x206c53785a1174e 0x13443f14ba78c0a)) (q (w 0x1aac21e85f10ad2 0x207c2d6853916e2 0x186456b86a68fc7 0x16b429c882b104a) (w 0x16844f587e31046 0x29bc5d386051036 0x1f8e0c883cc8c0b 0x1d5c40b8b5f0f3d))) (q (q (w 0x6740cf81930efa 0x1f0c30281910332 0x82c20a85e68c0b 0x1814583882a9047) (w 0x27ae27b84e68c0b 0x168429a80e91639 0x16845064a6f8822 0x3b40728a9696bf)) (q (w 0x178421b890e96e3 0x2fae331864e974f 0x2e6631a84091731 0x1b125f6c5f30d49) (w 0x12a44854bef8b42 0x2fce2c5875697e3 0xdb25fac4d70a2d 0xb641984bf7927e)))) (q (q (q (w 0x2fee2828bb497f3 0x2e3a5fec5d50d89 0xe4c4e14bff8982 0x300e561879e9803) (w 0x12cc3214c059802 0x30261c789c2980f 0x19e2602c1911809 0x30363528c0b8a02)) (q (w 0x1ada607c3190d49 0x6cc5f94c118b0a 0xf340c88c030322 0x3006600860497e7) (w 0x2092601c5850d71 0x162a5f9c53917e6 0x2c9c16687570346 0x14e413986051812))) (q (q (w 0xf42600cc010f3e 0x18145f98c01180a 0x2fce4158539104a 0x300621b822b0bf1) (w 0x16ba602c47900fd 0x64c3ab8c098982 0xe4c593879f059a 0x9cc3e189c3071e)) (q (w 0x18141e68b0707a2 0x6442d6479f904a 0x304e415879f164f 0x20742d086351675) (w 0x1d5c0da877d0a86 0x12a425984c11036 0x190a3abc1910b5e 0x2d1435b477d8bd6))))) (q (q (q (q (w 0x20943ab8c129677 0x2c1c4158bf30f3e 0x6a42d747579056 0x16e4487479f8982) (w 0xd407481c6904b 0x2c1e20985349057 0xdba5a2c577108d 0x8c41444bf38496)) (q (w 0x123c28885b09827 0x1e8260ac6c10a23 0xd444224c179586 0x306e15786969833) (w 0xdc260ec5790b5d 0x1840e44c1f849a 0x308e2a78b169843 0x1172612c5b90c29))) (q (q (w 0x2452613c4a7098a 0x2774209853509ee 0x30ae2bb88389853 0x16462a185910b61) (w 0x258a616c2bb0785 0xabc1e14c2f8a8e 0xf0418586b69863 0xd241e0430b870a)) (q (w 0xaa40ed4c3386ea 0x544bb4c35854a 0x162a61bc83d0032 0x13042d54c39833a) (w 0x30f62bc8b1a9877 0x196a61bc00f186d 0xa7a61fc50109ee 0x16e461f4c41812e)))) (q (q (q (w 0x311604e84a69887 0xa82623c4f709c9 0x178a50dc29f1436 0x13dc54a4c4983fa) (w 0x312e239845c952b 0x1162626cab50f41 0x313e30a861108ee 0xf3261bc83d186d)) (q (w 0xbdc1b64c518732 0x31561d486c098a7 0x315e1cd8399186d 0x31660c480df0319) (w 0x3541168439004d 0x26404a897698b7 0x24c42dc8b3298bb 0xbb4338865c9667))) (q (q (w 0x31860fe829a98bf 0x318e1b780eb06d5 0xeb25fac68317e9 0x12dc3ac4c6582a2) (w 0x11142b64c679082 0x31ae0d1879898d3 0x17fa636c3810f31 0x2642524c6f8476)) (q (w 0x7c41454c718826 0x31d615d864298e7 0x31de297882b0a69 0x31e613983110741) (w 0xbe263dc0e70395 0x31f6330865b062a 0x14d2625cc4b0949 0x1ad25cbc4a5172e))))))) (q (q (q (q (q (q (w 0x155c3534c7f8c3e 0x320e15d88049903 0xa82642c207066d 0x832643c1c9038e) (w 0x32262f085e9044e 0x14d2645c2af1181 0x104e20989dd09ee 0x27c227bc43d0c05)) (q (w 0x12dc51b46038c6a 0x28de1b9835893e3 0x2f2e30a8bcb0c1d 0x3222646c4110bd1) (w 0x271c1e04c8f8822 0x324e158875a9923 0x325635585eb0c7d 0x295a64bc9e311a9))) (q (q (w 0x171c5e34c99855e 0x2e5c54b4c9b8b8a 0x179a5cbc4111492 0x9ec3164c9d8822) (w 0xc401985e8993f 0x328e0f882869943 0x328a5fcc1f117f1 0xdf41ac4ca58546)) (q (w 0x18521d5c3ab05b6 0x31d223bc61108ee 0x14743d44c75896e 0x21c0488750994f) (w 0x1f3c04187629953 0x12dc3214cab9952 0x24244d2882e995b 0x239c58b88c09213)))) (q (q (q (w 0xed41d887c4934b 0x32c658b8868995f 0x1ea2659c2af12a1 0x6743ae4cb5987e) (w 0x5343d54cb78f92 0x5343db4cb98f9e 0x2bb265dc85b0fb6 0x329e61f865b194e)) (q (w 0x32f641c86871155 0x64406a819f196d 0x329e65386a6997f 0x18fc25982af10c9) (w 0x327c1b74cc18c7a 0x1f2264fc4770c22 0x294a661c8650122 0xb244394a538c66))) (q (q (w 0x3c38c4cc58ee2 0x3a663c8d1002a 0x1f02664c2c50582 0x95a665c2c50582) (w 0x62666c29b04da 0x3c3f54ccf8fae 0x1ffa668c857002a 0x1f12669c015001e)) (q (w 0xec458a495b92b6 0x2c5631b829c8763 0xa6a66ac6bf0ad9 0x5400781c9038e) (w 0x1f5c00a4cd783de 0x1f5c0074cd98e0e 0xecc667cccf19b2 0x11143a24cd9986e))))) (q (q (q (q (w 0x337635f85ae99b7 0x2cd266fc5791071 0x2cd614e829b00b6 0x20b2670c4d71635) (w 0x3342671c3b3075e 0x338c4ad4cd18032 0x2b1e6578ac699c7 0x2cd2657c1ef0391)) (q (w 0x6466b4ce598c6 0x3396672836e99af 0x1f5c66b8ce7847e 0xea44cb4ce98f9a) (w 0x135c327492d925a 0x12dc52349978fa6 0x5400c87ee99d7 0xce2676c86d001e))) (q (q (w 0x1aca677c2050226 0x16143644cf18af6 0x33d62bb8a1699e7 0x16ba67bc44510d1) (w 0x9b41b64cf9896a 0x24ac4244cfb86e2 0xee20a803a9257 0x2a6267ecb730831)) (q (w 0x19343084cff888a 0x16e42f44d018d7a 0x34162dc85e29a07 0x286a683c4f909c9) (w 0x228a684c2a10486 0x1ef2685c4b50982 0x162a686c5770af2 0x153c3c54d0f8d7e)))) (q (q (q (w 0x24ec4954d11918a 0x24ee31b86c49257 0x24a2689c5790f45 0xb0c3e04d158a9e) (w 0xce268bc8c90eda 0x15dc58d4d19840a 0x347631785e69a37 0x2aea68fc24506dd)) (q (w 0x16144634d218b0a 0x16b4691cd0d0f5e 0x349e31a84a69a4b 0x4fa694c6bf0b59) (w 0x2aea50ac147142a 0xf32695c6bf0342 0x1f9c1e84d2d871e 0x30243ac47e7879a))) (q (q (w 0xf444964d2f8592 0x34ce6968cce9a63 0x2b1c69882c50582 0x1afc6974d31925a) (w 0x34c41d987e69a5f 0x2b1c1408355125a 0x34c616281ee8fcf 0x34d64bb83b30e0d)) (q (w 0x34a269bc4c115f9 0x18cc48d4d298a86 0x2ca63318b289237 0x34e643b83a5108d) (w 0x34ee3ac83a50eb9 0x34f642083b30fb5 0x197a69fc5b30bfd 0x1f626a0cc5301da)))))) (q (q (q (q (q (w 0x2b4c08e4d438c32 0x82414f4d458a62 0x31026a4cca11a8f 0x7246678d4b83f6) (w 0x35363e6823f0496 0xa6c04b8093038d 0x35363e68d4d053a 0x353e04b80930e0d)) (q (w 0x1b402a83a106dd 0x24c14c82250196 0x354616381e303ca 0xb1c0fd80970531) (w 0x1c1c1e88d509aa7 0x13226a8cd53058e 0xa7a6a9c47d0866 0x1b0c6aac02f006a))) (q (q (w 0x35662bb87e09aaf 0xcdc1988d5718f5 0x78c0f48ce89ab7 0x33a613d82770c66) (w 0x1026aec5770d6d 0x76a6afc4270042 0x2c412f8d5f0daa 0xfc4266425f815e)) (q (w 0x1841b644cb8996 0x133618a83191526 0xa6a36ac2071329 0x3586361827104ee) (w 0x358e14f805d04ad 0x1026b2c0490281 0x16c424784270046 0x13da020c4b50162)))) (q (q (q (w 0x35040b044f78476 0x359e1b5836d00c2 0x311a6b4c9930d81 0x29543ec4d6b8aae) (w 0x15dc3e94d6d8fb6 0x10dc21589049adf 0xbe40098bca886f 0x2aac667820103fa)) (q (w 0x1f3432d86610ce2 0x311a5e5c5b90c5e 0x16742894d7181de 0x333c10087c50d0e) (w 0x13446b8865d0ce2 0x18bc23b85391796 0x2d0431387d10b72 0x1f5c62183fd089e))) (q (q (w 0x32d435085e30f9a 0x10441ff85b90c5e 0x333a289c409082a 0x32d63388c4395de) (w 0x2ccc2dc83f70f51 0x1974077870708aa 0x16e43178513196a 0x2f5a289c4150822)) (q (w 0x9244988707089e 0x1f5c3e6851304e2 0x144e20484150c5e 0x11541fe84e10e0d) (w 0x1f34289861508ee 0x10542dc862f0fae 0x17cc2f145138812 0x189c5e58ccf17af))))) (q (q (q (q (w 0xff423b844f1682 0x144c32d866f0ce2 0x16e431787d70f9a 0x1e62289c409082a) (w 0x3b43e9818b19e2 0x1ea4331867b0632 0x1f8455284e501c6 0x2d0430b8481090a)) (q (w 0x16e43eb83f7089e 0x33c63178b32996b 0x35c63cc83730315 0x1854555824f1571) (w 0x13842ce870708aa 0x16e44cf862f0f9a 0x9ec0c587989573 0x185c3168a6704fa))) (q (q (w 0x17e45c94a678fc2 0x35ce31781e30486 0x7f42f1822b053d 0x26c46b98ccf04a6) (w 0xbd407587c714ce 0x125c22a8707127e 0x19cc28487d319e2 0x24f44cf8ab90cb6)) (q (w 0x144c4c78cb507fa 0x1f3420884150812 0x10262dc862f0fae 0x11641fb879d1549) (w 0x1f3420480650fae 0x62c63645138b72 0x106400684e48f3b 0x105c271870694cf)))) (q (q (q (w 0x2ae45ad8a669573 0x1942898661133e 0x16e431787cd0c12 0x2dfc55245138812) (w 0x10243eb83f3081a 0x16e4317851308ee 0x1ad42bd8d7096b7 0x1f8433185090d66)) (q (w 0x18c20c84dd0cb6 0x1f4c22c800b00b2 0x185c5ad83fd127a 0x1f34289861108ee) (w 0x10242dc862f0fae 0x2d6e1fb8cf08a27 0x17e45c982e90665 0x2d2c17c4c6d83ca))) (q (q (w 0x31b433d8ccf0cba 0x10645ad8aa50a56 0x2c009824f04a2 0x2d0413884090fae) (w 0x16e431785130c2a 0x2ae45ad8aa498db 0x32d628985b90fae 0x2d6c2dc8a671549)) (q (w 0x10243eb8c6d196a 0xa8c0674b5b8a26 0x31b614682871956 0x32a424784b70fb5) (w 0x31b2654c0cf0ea2 0x94402b87c31386 0x18541188a2d049e 0x102421784290a26))))))))) (q (q (q (q (q (q (q (q (w 0x18bc5ad8b7303e2 0xccc3e245138b72 0x5143bc8545144e 0x2a94077882b01c6) (w 0x144c38387a90cc6 0x10bc5b987d1131e 0xfcc215840d081e 0x1f5c3e687df16b6)) (q (w 0x310a071c5b90c5e 0x2dfc5a0861504e2 0x16e431783f10856 0x38c338866f0812) (w 0x19bc2048ab914ce 0xe45e5451381c6 0x9c466785f30bc6 0x38c2dc862f1682))) (q (q (w 0xe417a87068a8b 0x1f3a513c5e31726 0x151421e87db11ea 0x1f5c3e683fd08ee) (w 0x19c433784090c5e 0x1e722a2c5b901c6 0x9ec35986b50ae2 0x90c308861704fa)) (q (w 0x16e431781e3144e 0x3ac07087c71886 0x17c42078707127e 0x144c33085450856) (w 0x16e43e686630ce2 0x16e465387e101c6 0x17c420c440f81c6 0x35ac57686a30a4e)))) (q (q (q (w 0x2c3eb87cd0cb6 0x92431784770026 0x10242dc80e3081e 0xff42158ba08a27) (w 0x92423b85130cde 0x1f341748af5199e 0x18bc071840f0fae 0x33a466745138b72)) (q (w 0x10ac2f88aef1782 0x2aac308847707fa 0x1f34337867105f2 0x2c2dc862f0fae) (w 0x144c071840f0026 0x144e07185b9194e 0x1f0c11182251951 0x93c02b8ccf13de))) (q (q (w 0x2dfa112c7cf04e2 0x185423b83fd081a 0x102431787d70f9a 0x16e4289899f0cc2) (w 0xffc49b82248a8b 0x1945a08a2d0812 0x92466785f30bc6 0x1974338840f0a8a)) (q (w 0x18bc2dc80e30a26 0x17e41f88b3281c7 0xba432e8671044b 0x93c1248c89199e) (w 0x17a4113800b00ca 0x38c48285b90c5e 0x3bc10487068813 0x317c32d865d04a6))))) (q (q (q (q (w 0x824129440f8ce2 0x197407782ed0e0e 0x103c11245138cb6 0x89c1388609199e) (w 0x24142dc862f0bd2 0xd1a112c40901c6 0x1f7c10587c51326 0xd1c0a28778868f)) (q (w 0x17ac644802b174e 0xccc18d8663120a 0x1f5c3398aa51056 0x103c28983150f9a) (w 0x38c2f4840903d2 0x15a21a3c5b90c5e 0x138c3e9859d0aee 0x13441a382090e0e))) (q (q (w 0x144c3398aa50fc2 0x17a43eb81e9081e 0x10f420480e30b72 0xd1e31782251262) (w 0x3bc207c7610e0d 0x16646ac85688a27 0xff422787cf0fa6 0x19744cf867b0be2)) (q (w 0x1f5c3e684d10a26 0x894498843d0812 0x89c1a38ccf048e 0x24142dc862f0bd2) (w 0xbd4644422581c6 0x103e2f4840f001a 0x91c20782250cc1 0x10241a38ccf0486)))) (q (q (q (w 0x16e431785e9044e 0xbe2112c0e3120a 0xd1e0f4820719d2 0x33c3a88cab14b9) (w 0x103c4e18a2d08aa 0x185407185e903e2 0x1f0c31785b9044a 0x1d44158863e8813)) (q (w 0xbcc6448ca1019e 0x19741a387c30812 0xfcc21984390cf6 0x17a411385eb0bf2) (w 0x1f6c30b80e3120a 0x18b413e827703d2 0x16e4112861108ee 0x19bc65343478c5e))) (q (q (w 0x38c48285f107fa 0x16e4317822508ee 0xd1e1a387cd0fae 0x18bc1f9866f1049) (w 0x2a942f883fc8813 0x1f34077865b0812 0x11dc07189050fae 0xd1c2dc862f044a)) (q (w 0x19ec0f4862c868f 0x19744cf83fd0be2 0x8943088477068e 0x18bc2dc80e3120a) (w 0x59a071c7d70f9a 0x1b0c250422580c6 0x1aac3ef4347893e 0x103e29c84098a82)))))) (q (q (q (q (q (w 0x127e165822b199d 0x17e2250c6b7108d 0xd5467145138866 0x1d862a08c968a8b) (w 0x1e762a085430f29 0xf4247ac54f0f11 0x3bc17e4931858a 0x1b12513c3150cae)) (q (w 0x23d445b4a5d8c66 0x15e4596479d8f3a 0x2ae622288e094cf 0x2cb63c385431131) (w 0x26ea599c3150661 0x3b42984b5b8c6e 0x2e862a1878e96ff 0x1d425e5c5430f25))) (q (q (w 0x1f6c15182c91466 0x15dc5128a338796 0xa6a512c5eb0cc6 0x28943f04c4380ba) (w 0x153c3ef86a70d56 0x28963e987790a72 0x1f64636ca170fb5 0xbf265ac6331953)) (q (w 0x33a619b833101ce 0x270c1d78a2512e1 0x10e42044a2586aa 0x44c08b804b0fa2) (w 0x333c18b81430292 0xf4416282c10592 0x1f82204c539079a 0x28cc33183731822)))) (q (q (q (w 0x103c3ef85eb0d4e 0x321408b87d10a82 0x14e420481b10f32 0xebc3e4895b144a) (w 0x10261aa89c30746 0x6c43a88bff0f31 0x1f424adc191036a 0x88c2078337022e)) (q (w 0xe6c1cc8ccf0456 0x333a512c3cd07a2 0x250a519c39b0732 0x310c14f4943849e) (w 0x310e07187dc97ff 0x89c14f4d598cfa 0xecc3ec4d718456 0x35d6175836c9ae7))) (q (q (w 0x35de29c86ab0f39 0x35e62e281fd19ad 0xfec2e385610d45 0x31ea6bdc3f50b96) (w 0x35f61b6836f0496 0x1bac372800703ed 0x85c2f7872f0e62 0x10bc02540078b7e)) (q (w 0x10be29a81470072 0x1cbe0cf81ad0ea1 0x20d26bfc1931569 0xff26c0c8410966) (w 0xb3461b46758cea 0x5341d64d838596 0x361e49a86c09b0b 0x36261c0814d06b5))))) (q (q (q (q (w 0x20d26c5c0fd0291 0x198c18e4d8d8122 0xd6c35b80f305b2 0x1614079c38102d6) (w 0x6941e14d8f829a 0x2e746c54d9186f2 0xfc41fb85609b17 0x16de1f085b69b27)) (q (w 0x2a52415c3df1055 0x1646024a958a3e 0x269e31989a6980b 0x32da524c5a11491) (w 0x6c4628472f8e5e 0x36560da8abe996f 0x292a47ac54111e9 0x8546af4a4b87ba))) (q (q (w 0x2c762d08b1c842b 0x31c224ec6310939 0x643e04c718b42 0x104e2d084128f83) (w 0x31822cbc59717e9 0x18d46464c618c6e 0x346608d8d18991b 0x2a323a4c5c50e91)) (q (w 0x166c40a4a8d8b32 0x20562cc8a8a8b37 0x1d5a488c5a11221 0xe8c6194757926e) (w 0x2a2e2ca8c548747 0x250a619c3df1ad5 0x275455249438c66 0x136e1eb84da954b)))) (q (q (q (w 0x1c6a39fc5c30e7d 0x16845cb471b87aa 0x32661d28c98972f 0x2b0a647c635191d) (w 0x7b46c54d5f834a 0x154e2a98bac9ad7 0x295a5d6c58f0b5d 0x446144d8b874a)) (q (w 0x221e4438d169853 0x10268bc3a71241 0x2c05340418b26 0x3409140a5814a) (w 0x19422c40a78242 0x1f02090c60f0c22 0x164c5c8412383de 0x2e4617b8d408f83))) (q (q (w 0x2e5a6a0c59316e9 0x164c3604b978c6a 0x365e2cc86c08b27 0x27d258cc62f1631) (w 0x18bc41249f58356 0x30a62d08c28904b 0x33426ccc1930f79 0x19ec32e4cd190ae)) (q (w 0xbc5a34d9b933e 0x18dc4dd8ce2968f 0x367613389629377 0x2b0a633c2c918cd) (w 0x12d43ba4d9f8d7e 0x10246cf4da19152 0x369618883329b47 0x369e1fc85c90241))))))) (q (q (q (q (q (q (w 0x2e3c45c4da98b8a 0xbc19b4b8f8f5a 0x36b610383309b57 0x14626d7c0ed0cc1) (w 0x146620486bd020a 0x71a6d8c3551385 0x2cd26d9c01503de 0x2dcc2fc4db580c2)) (q (w 0x31ec1984db78bc6 0x36ee30c87e09b73 0xf444b84dbd9546 0x370613c83ce9b7f) (w 0x1de26d1c1911b45 0x6c43a889299252 0x1f846d187990366 0x25c46d1c4090d7e))) (q (q (w 0x36fe1d787db1b7e 0x94a6e1c57b142d 0x3716308860f00ca 0x2d04032826b04a5) (w 0x2d9c2f74dc79362 0x37262ed865c96cf 0x13044b882c90ea1 0x372e6d88dbf075e)) (q (w 0x373604f809d0e0d 0xcca6e7c2e70661 0x36c26e8c6a5062a 0xf326e9c545190a) (w 0x333c19983111b46 0x36fc6d882c50582 0x368e1d789710a8a 0xf326eaca470fc1)))) (q (q (q (w 0xffc4ac4dd79466 0x374c28c877d1bb3 0x36fc6d88dcb0546 0x45c49445198a8a) (w 0xb243a884090d7e 0x25c41d78dbf1b62 0xba42db44098a8a 0x1f442048da28a8b)) (q (w 0xcc2204c3af0a32 0x11dc316451985d2 0x6464349298c22 0x7bc664801512e3) (w 0x1cea664c2c1058a 0x235400780150032 0x33f667e85e89b47 0xebe1d784090fb5))) (q (q (w 0x582204c4450c01 0x283c6084db181ca 0x10e40264dbf8fba 0x374e02d836e9b97) (w 0x376e1c8838f19ad 0x1c1a6eec0e506d9 0x20041b64ddf876a 0xe3c0f489e11003)) (q (w 0x27466ef89d09bc3 0x1e626efc14f19c1 0x2e1a6dfc7e11b7e 0x15ec6704de38402) (w 0x186431f4de5829e 0x234433288d89bcf 0x340b04de991aa 0x5400c81cc9bd7))))) (q (q (q (q (w 0x48a6f6c5c5001e 0x640e34def85ca 0x37ce1608bc29be3 0x37d63b884b71149) (w 0x37de473866511c5 0x228c3db881511b5 0x37e63ed88e71182 0xf2c14d81f91bb5)) (q (w 0x37ee14783ca9bb7 0x376a6fec38f13c2 0x79c16283cb06c2 0x35ce6b9883e9bb7) (w 0x37fe3cc83b30f41 0x64435f8c2b0b5d 0x34f43ac84c10fce 0x1f9c4968dff0366))) (q (q (w 0x64466e4c2b99c6 0x30ac1d987510982 0x338c3f38dff0366 0xecc6b7892d1a7a) (w 0xecc41c4c2b9856 0x34043ee4cdd8fa6 0xecc68088429c03 0x15ec66e4d019c02)) (q (w 0x18cc6804e019856 0x319c41a4d01958e 0xecc25987ce98cf 0x24b469e8ac718ce) (w 0x380e16283ca98cf 0x318c1b7806302c1 0x20d41d987ce9c0b 0x382654986a69c0f)))) (q (q (q (w 0x382e126863319c9 0x1f9c706c1910f81 0x383e7008d3d19c6 0x38461b983cb1259) (w 0x3844164895b036d 0x338c3f38ac70d7e 0x30ac0b4892d1a7a 0x31c45378d349857)) (q (w 0x6d43bf8543106e 0x14e425484c10eb2 0x34bc4ec85ad0b5e 0x64435f8c2b0766) (w 0x24b469e8ce30fce 0x383c70386391c02 0x82415049d9958e 0x338c6318d35013e))) (q (q (w 0x318466c4c2b958e 0x1f9c1c8838f078e 0x2b1c671824d125a 0x1ab466a8cdc98e3) (w 0x52c66582ed1a02 0x318c1b78ce505b2 0xf742e28c7106d6 0x18cc4d38611087a)) (q (w 0x185c30c8d73049a 0x24b469e8ce3158e 0xa8c63386408d5b 0x2e02633c6ad1a7a) (w 0x2e061f083dd07da 0x33941c98c031bfd 0x2e0435689d91807 0x338c4968ac70c66)))))) (q (q (q (q (q (w 0x17741a34c6798ce 0x1d241508c7193de 0x30ac1768455013a 0x24a466c836b06de) (w 0x1f9c16082c5078e 0x338c4968ac70c66 0x18cc5c08c671806 0x27644968ce3158e)) (q (w 0x33d466e46ad8d5a 0x1ab46b989d91a7a 0x276450b8d3c8d5b 0x16143e049d99ae6) (w 0x1ab412689d89807 0x1ab67008ac719c6 0x3782084c1090011 0xb341658ccf1bde))) (q (q (w 0x2f3a4ecc7d70592 0xb2c6994bcf8d7e 0x256c615c3d1059a 0x319e1d787c70d7e) (w 0x1f2466ac38b142d 0x319e5e7875118ce 0xdc44f6805b18e1 0x1854309833106d6)) (q (w 0x31c6318825108aa 0x2bbc6f782771785 0x31c419689c91396 0x11542a086130fbe) (w 0x45c38387d104a2 0x279c29c87d70226 0x18c41d787c70d5a 0x274422a861498e3)))) (q (q (q (w 0x81c10585d1048e 0x1f4420782271bde 0x18c43eb86c50b42 0xcdc1d787c70d5a) (w 0x1ab44f38c710666 0x272a638c3af0f8e 0x8046f74cd9840e 0x18c3a4860e99bb)) (q (w 0x33645e18b8304ee 0x1ab417987d719ba 0x1f6431783af0f8e 0x272c4ad81468e93) (w 0x1d2438382050056 0x279c29c86bf065a 0xebc3e386ad0ef2 0x1a9c33189968e93))) (q (q (w 0x1f7c3e887dd0d7a 0xcdc08b87d10a82 0x14e416c82f30e92 0x319c1d787c70d5a) (w 0x168c57647498ef2 0x1ab463887491616 0x1d263bc8c670fb2 0x6440d18c2b0ea1)) (q (w 0x1d242d681a50f92 0x1d261d787c70d7e 0x256e4f3891d0e0d 0x1f6a3a4c7490fb5) (w 0x1f043e749978f82 0x4c00583af1392 0x272635687db040e 0x319e6f7839706dd))))) (q (q (q (q (w 0x2894397809316b5 0x1ab412589c90322 0x1e641d787c70ef2 0x6c451249c98e92) (w 0x1de435689c91396 0x1f1a4e4c7490f32 0x162a512c3af1582 0x1f6c35f87510e5e)) (q (w 0x319e633837098e3 0x57c00987d71aa2 0x272c63881af0496 0x1f1c35689c9144a) (w 0x1d243cc8779075e 0x289604b82a09393 0xebc3e3895b0d59 0x272a4adc9c90ef2))) (q (q (w 0x1d243cc895b1582 0x1d261d787c70ef2 0x1e7a4adc62f0c25 0x37ba3cfc7db0d7e) (w 0xf244e4c2cb059a 0xe4c3cf87510366 0x1f1c35689cb0fae 0x34a43e84c71875e)) (q (w 0x34a619b811b1a03 0xf2c1c88def03fe 0x1f1c35687d71392 0x1d243cc81a1075e) (w 0x34ce5e787509a5f 0x1d2463887991a5e 0x1d42638c9cb0fb6 0xe4c1e7879f0366)))) (q (q (q (w 0xe44556800e9a5f 0x1f1c356836b071e 0x31c438387d7075e 0x1d42556c9cb0e0e) (w 0x57c1b489c90f3e 0xebc3e386ad0726 0x34ca3cfc9cb0fae 0xebc3e386ad1392)) (q (w 0x1f1c1b587db0fae 0x1e7c3cc89cb075e 0x34ca638c749155a 0x1e6463883c71856) (w 0x1d241d787c70f3e 0x1e7e55689cb0fb6 0x2fb4556c6631821 0xe3c6678d2b0fbe))) (q (q (w 0xdcc1d787c70722 0xf2c3a487991396 0xf3a608c79f1396 0x34bc6084c718366) (w 0x1d241d787c70f3e 0x5741b4479f9396 0x4646804c118726 0x30443cc81a10666)) (q (w 0x1f1c356879f05e2 0x1e7e4e58749075e 0x4643e885431b3d 0xe4c3cc81a10666) (w 0x1f1c35682f11396 0xccc3564c11875e 0x1ab4178836d01ca 0x1d2460883af0f8e)))))))) (q (q (q (q (q (q (q (w 0x68459787989823 0x272c1d787c70322 0xf2c1b98a169a03 0x37844cc8ccf0446) (w 0xebc3e386ad0662 0x34ae3ec89cb0fb6 0x8ac68785390d55 0x27643ef8def0ea2)) (q (w 0x1f741e58b6b04d6 0x1f1c35682f306c2 0x1f6c3ec87d7075e 0x1e7c68089cb1a56) (w 0xd41994d0f8e92 0xcca695c2f3170e 0xd40ff8d2f9bde 0x91c3838d2903ff))) (q (q (w 0x1f1c3568d0f04a2 0x304468087d7075e 0x16b23a4c7490f3e 0x814383479f8f3a) (w 0x34065ea87129823 0x343e3eb8def0661 0xb0c3a882a31959 0x8fc10386370536)) (q (w 0xda2694c3af0f8e 0x37341788ba901ca 0x18e414d82a104e6 0x26646674369847e) (w 0x34ce1d787c71bc2 0x1f4a69ac1b305a1 0x148c3e88bf597ea 0x14e408286bf15da)))) (q (q (q (w 0x34f46f387d89a7b 0x34f63ee82a30bd6 0x1f1c69483690f9d 0x34f43ed4369875e) (w 0xebc3e38b870fc2 0xe441e586a7066e 0x34a61d787c71396 0x34a269ec0970e0d)) (q (w 0xda63ed85eb06d2 0x1f64694cdd50fb5 0x18cc31c87cf096e 0xb0c3a887db0546) (w 0x35ce17883309aa3 0x291a6cfc5eb1959 0x37fe3e78dd58966 0xdcc1b54e018c6a))) (q (q (w 0x1f1c509891e9c0f 0x18cc3ec8619075e 0x105c2f34a138fb6 0x1ab43f04e0f8c6e) (w 0x384e08981449c23 0x1aaa6d5c0311b55 0xd1a70ac4330862 0xb94606440b8816)) (q (w 0xebc3e38b870662 0xe4c5bd4e179c22 0x1f1c3a485850f32 0x1f8470cc9cb075e) (w 0xb9433c4e1b8e0e 0x16c51c4e1d85e6 0x247c5098e1f86e2 0x198c3f08c0b199e))))) (q (q (q (q (w 0x1f1c70885011c3a 0x1c1c3528a93075e 0x384470b8e1b03f2 0xa82509c3af0f8e) (w 0x7fc1984e17840a 0x14046058e1d03d2 0x1f5c5098d2b0d4a 0x284e70883af0f8e)) (q (w 0x1f7429c86bf17e9 0x46c0828d2b0fa2 0x1f1c708820b066e 0x17cc6674bf5875e) (w 0xb9450986a106d2 0xebc3e38e110662 0x81c5fa8e1a86d3 0xa821b4c3691c22))) (q (q (w 0x81414c8d0f1aa2 0x38441d787c71b56 0x2fd670f836a9427 0x1b54687c27317fd) (w 0xebc3e386c5040e 0x384431b8a130e0e 0x1b547048cce8dab 0x1b561b483af0f8e)) (q (w 0x7e41b48a510535 0x1b5631b86d51c22 0x1e643e9857b0e91 0x1f1c11583cb0726) (w 0x272c35587e1075e 0x1c1a3a4c3690daa 0x1f8401b8a139c32 0x19342f44d518daa)))) (q (q (q (w 0xcdc33186bd1aa2 0xcc416c8b870fba 0x38441d787c70d4e 0x82c509436986d2) (w 0x1b5470887e106d2 0x1f3c67587d886d3 0xa8c3a886350c5e 0x27846678bc30596)) (q (w 0x272c3ed874906d2 0x38441d787c70daa 0x80466743698fc2 0x1d261c886d5871e) (w 0x284e70883af0f8e 0xccc6a8c0e506e1 0x1f1c1b48e0985e2 0x38421b4ce11075e))) (q (q (w 0x38261d787c71c12 0x272a70cc2f106d5 0x1f1c1c9815f1822 0x272a608ce11075e) (w 0x1f1c70883310e92 0x2d5c32f4749875e 0x386c36487dc9c37 0x32d45fa8ccf1526)) (q (w 0xda43ef86bf0af6 0x30443cc814b06e6 0xccc01a87070fa6 0xebc3e383711c12) (w 0x3844198874903f2 0x18cc30a47498fc2 0xa6404987509823 0x1de265ac2a30576)))))) (q (q (q (q (q (w 0xda46df4e1b822e 0x384417983731b7f 0x1f6270fc3af0f8e 0x190430b861912b6) (w 0x17c0498751096e 0x38246e687cf196a 0x32d46d58706996b 0x1f8470f83930f92)) (q (w 0x1f1c70887490fb6 0x38445ad8e09075e 0x32b265ace11040e 0xe4c6df4e1f8562) (w 0x1d241798cb51396 0xdcc70883af0f8e 0xdcc59e87da8e93 0x199459e4cb58cca))) (q (q (w 0x24a413b86109b7f 0x388e15887509c43 0x17943bc85eb0d31 0x46c01b81130fa2) (w 0x1f7c35e820b066e 0x2daa34cce1106d2 0x1e643e987e10af6 0xdbc34c870702be)) (q (w 0x1f7470483690fbe 0x1d2448f85b70fb2 0x2dae1d787c71c22 0x185434c80630e0d) (w 0x2dac1b7862f1c12 0x1d241d787c70fb6 0x1af41b582d90c9a 0x38443a4891f0fba)))) (q (q (q (w 0x1f7450783af0f8e 0x38443a48369123e 0x1c1a1b4c3af0f8e 0xcc4199803501ca) (w 0xebc3e3806106ce 0x272a326c3691c22 0xdb414b826d0daa 0x38441d787c70662)) (q (w 0x1f8234cc64d06d2 0xf2c15187db1c02 0x18bc3ec836906c2 0x1a661d787c70d32) (w 0x272a36acc0d0d55 0x37ba34cc6990c6e 0x8146d583311ae2 0x1d244ff87068e93))) (q (q (w 0x8fc34c8e110fae 0xebc3e389cb0496 0x38444a6864d06d2 0x272c12685b70d32) (w 0x1d261b483af0f8e 0x36b24ffc1190665 0x272c708874906c2 0x1d261d787c706d2)) (q (w 0x1d24507c207170d 0x38441d787c71396 0x19341b68a130e93 0x384419883af0f8e) (w 0x8fc5c182588c9b 0xd9c3a487d71bde 0x1f1c708864d06d2 0xf2c3a44259875e))))) (q (q (q (q (w 0xebc3e3864d06c2 0x1afc68a4a1386d2 0x1d244e487510fb6 0x1c1c52787790fae) (w 0x1f1c708864d05e2 0x2dae12c8a13075e 0xf3429c81910b15 0x1afc5b587df0d56)) (q (w 0x8ac1b483610fb6 0x284c4e4875104b2 0x1f1c3eb864d0e92 0x1f6a12cce11075e) (w 0x337419b464d8982 0x12cc3ed46bf8666 0x30ac0da811e9427 0x19343a886bf16d7))) (q (q (w 0x2c3a48e110fae 0xebc3e382450026 0xf2a326c36904b2 0x27641998b8386c2) (w 0x1f1c12887491c22 0x2dac1b48259075e 0x2c3a483af0f8e 0x1f624ecc2590026)) (q (w 0xac43268251148e 0x1f0c28689d90ea2 0x1f6c1d787c70496 0x19363f0836904b2) (w 0x1f846f18cb50fb9 0x38441b68de1199e 0x184122824b0e92 0x1f1c12c82510fb2)))) (q (q (q (w 0x2fba4ecc369075e 0x193632687d10d32 0xebc3e382f313b1 0x8047084b6b9c22) (w 0x303456f85e2981b 0x1a643eb8def1b76 0x38443ec82450fb6 0x16dc32687cf1426)) (q (w 0x1f1c12c825116d6 0x19364ec8369075e 0xcdc09b8523023d 0x37bc11582230d56) (w 0x27661b683cb079a 0xd8419882011a65 0x19343ef86c513b2 0x944125824500c2))) (q (q (w 0x1d2412c800b0026 0x1f1c70883690d32 0x1f4a12cc7d7075e 0x2ca435b4369962e) (w 0x24dc360464d8ad6 0x1a923a4c2590d33 0x14e459d49d994ca 0x1b243ef4adf8b5a)) (q (w 0x2dae2a085ac9653 0x1f74606c0e30fb1 0x32d657086aa9857 0x16140718a170fb1) (w 0x1f7c2f989d899bb 0x1f6c66e87dd0d92 0xe4c3cc83730b0a 0xe441c78ccf0fc2))))))) (q (q (q (q (q (q (w 0x33762f986d493b3 0x1dea5e8cbd11539 0x3c3c680150032 0x14ec4b1478d8f1a) (w 0x11c4132821d084e 0xf0c1e2890d0b5e 0x1d0a10ec0af0162 0x232400c8015001e)) (q (w 0x109e0fc833684cb 0x72268ac23f18c5 0x366a699c019001e 0x168444d4dbb9bda) (w 0x5400787f69c03 0xd72704c89f0032 0x27043024e25875e 0x389e0a687ae9383))) (q (q (w 0x276a714c3af1271 0x8ec3004e2b8106 0x389e0ad8e268c03 0x2292716c4450e8d) (w 0x56c3cc4087810e 0x2e2441a4e2f82a2 0xebc1444e31907e 0x38d600a801c9c67)) (q (w 0x24e271bc019198d 0x167c2484e398106 0x5c00d81669c77 0x38fe1d7835a9c7b) (w 0xf02720c231050d 0xcda721c341032e 0x12143164e4583fe 0x44408a81c8890b)))) (q (q (q (w 0x13346ee81c69c8f 0xcc419980350632 0x2444ed4e49862a 0x140628086769c97) (w 0x61c0c180790b0d 0x393615689ce8cef 0x962727c3a904b1 0x1bec3a04e51876a)) (q (w 0xb8e18382e30cd6 0xc1e34286871169 0x1a8a37dc6631729 0x21c23a0c5cb0b8e) (w 0xbe2478ca4111e2 0x8a41674a418026 0xf3a167c0d1019a 0xfbc5524e538592))) (q (q (w 0x247a72ac3e107be 0x197a72bc391048a 0x39c2984e5985e6 0x18dc30582549cb7) (w 0x397e16583ce9cbb 0x342730c2071ac1 0x1eb2731c27d04ee 0x1c42732c1af13e6)) (q (w 0xe145404e678afa 0xd2c1ba83c09503 0x39ae2d48a169cd3 0x39b62c0857d0e25) (w 0x22aa279c4f30e7d 0x152c55b4e6f8aee 0x399e2c08e66956f 0x33a2738c113066d))))) (q (q (q (q (w 0x8245754e738c8a 0x17b62f687129ceb 0x12f431e84250b61 0x35c46db46bb8d76) (w 0x151c3884e778bc6 0x2fd61258bf49cf3 0x1d1a73dc15d12a5 0x8c41af4e7d887a)) (q (w 0x3a062dc83069cff 0x22dc33e85b91169 0x180e04c86029d07 0xa72312c46f0c49) (w 0x24c4eb4e85849e 0x3a1e04e829c93af 0x16b2744c43d0e89 0x285a745c3c10d2a))) (q (q (w 0xebc5794e8d8b0a 0x1b1a579c8ab06f6 0xebc360415782ae 0x2f5e0fe8bd69d1f) (w 0x188a748c6330b72 0x2bcc43346238dc2 0x1eb2579c2310fa2 0x2bcc4284e93829a)) (q (w 0x29742c68e8e95e7 0x198c5154e959162 0x24d47408ca70c22 0x219c1bd88371d2a) (w 0x22aa74ac8b10c66 0xdec74bc3af1012 0x20dc43388b505be 0x3a5674a8e998fa2)))) (q (q (q (w 0x22ca74dc2bb0ec9 0x1241fe4e9d8c32 0x3a864a587d09d3f 0xa8404d8e9b12a1) (w 0x17ac2e88aa31132 0x67c31b865d0d4a 0xdec45986191432 0x1f444338ea112fa)) (q (w 0x21445798e991d2a 0x2bce190835a9433 0x3a56330899f09c9 0x198274cc42109b5) (w 0x1cfa5abc15b16ae 0x118c74dc4ed0842 0x1adc2d785ad05b6 0xebc1ad8a990ad6))) (q (q (w 0xe6c3fd4ea18aee 0x17ec16e835e9d47 0x13b418788b109b6 0x16b423184211d02) (w 0x2a642d78b570ad6 0xebc456887d0aee 0x20dc340815b0c8a 0x22ac2ce83af0d82)) (q (w 0x6c41e842dd8fa2 0x3a966b18c6096af 0x2142753c03d0159 0xc641cf42dd85ba) (w 0x1a0474e830e9d53 0x16bc36084430842 0x21f42bb8a990b5a 0x1fea221c837115a)))))) (q (q (q (q (q (w 0x2d5c65b82c50582 0xebc2ce86c096af 0x16764288837060e 0x167274ec3991d45) (w 0x2d5c3c442dd85ba 0x16760c981990f5a 0xb7650c87d105ba 0x3a5a50cc3811b85)) (q (w 0x219c1bd82dd05b2 0x2b2a5abc7d110a2 0xebc6c44acb8682 0x31c61648c709b13) (w 0xb2474bc1b307a1 0x3aae26088b29d47 0x22ac2cac59515f9 0x1eb475187651d56))) (q (q (w 0xb7416c859d1b12 0xb763e88b5710a2 0x167614f849b0bd1 0x16b25abc4b91a01) (w 0x3f418e4d01972a 0xb7616e88b89d47 0x27e2755c3070d81 0xaec4aa49f9875e)) (q (w 0x2bce57983c09d5b 0x2262757c9370f3d 0x30244594eb18966 0x2d942264c098af2) (w 0x302660488aa96cb 0xd62759c2af1009 0x3ade1438eb5864a 0x67c75cceb31165)))) (q (q (q (w 0x1f4445c8867103a 0x3ade1d78eb69d77 0x3af630c84450c01 0x3aee16e8ebb10a1) (w 0xebc4a08323050d 0x3afe1d783589283 0xebc760c9371b0d 0x3a3c4284ec390a2)) (q (w 0xebc75a828c9d8b 0xaac3c283589d6b 0x22b443e88b3054e 0x23475b83af0ff2) (w 0xb7440e8eb50112 0xa9e41b8ec510a2 0x1b341af815302ad 0x7d40a9c32503e6))) (q (q (w 0x22b443e828d075e 0x20dc40e83af0ff2 0xf220abc37d06fe 0xebc14381f58546) (w 0x22b443e81528f0b 0x1e1404683af0ff2 0x55c04187650366 0xe041bf837d0f5a)) (q (w 0x20dc76282a706e6 0x214445c82dd103a 0x24dc74741539d76 0x2f02153c85102af) (w 0x11dc1fe85f1086e 0x3a04653862f0cde 0x8c411d88b1054e 0x214443f88af02a6))))) (q (q (q (q (w 0x24dc16e881d106e 0xebc49b8ec31d56 0x54e3e88851106e 0x1b2a153c19f0fa1) (w 0xbe216ec08d0112 0x108c2f746cb81de 0x98413386410c7e 0x2f0665687648f0b)) (q (w 0x3aae68e85b70bc9 0x3ad62bb815b0c99 0x1f440cf8e6f1d15 0x22e41bd8937075e) (w 0x3ad2737c8b710a2 0x25ae1d7815b12d6 0x1ae418584671d35 0x15ac2d685af0d6e))) (q (q (w 0x22ac2bb815b0e8e 0xdec49b83af10fa 0x39bc34588511172 0x1542233c19f0c8a) (w 0x1f42392c6e50e4a 0x9dc309446788ce 0x12ac2794e6f84d6 0x16b418586b7095e)) (q (w 0x201445c44f38b5e 0x35544a94e9b90a2 0x32146748bff1b9e 0x119c74d82a3040e) (w 0x31ea233c153103a 0x32141988bff1aaa 0x3ae445c4e9b840e 0x119e433846710a2)))) (q (q (q (w 0x119c31b8eb91039 0xa9c43388b910a2 0x2a9c1e2446790ce 0x2a9e5ff8d5a903b) (w 0x254a6adc67d1169 0x7c47204eb7821e 0x3ae653c88b49c83 0x1aaa75dc1af0311)) (q (w 0x33a22afc5f10abe 0x17c7374ec383f2 0xf441668e9c9d8b 0xf02763c467079a) (w 0x211c69c8ec98686 0x1a0c4744d3990ee 0x15dc4624ecb8cfe 0x34dc4724ecd91da))) (q (q (w 0x15044768ecf918a 0x3b4e58b88389da3 0x21a276ac2ad145d 0xd0c4e74ed7957a) (w 0x28bc4234ed9855a 0x3b762bb88c09db7 0x2a9a76fc5ad0b16 0x239a770c011040a)) (q (w 0x3b7e76f8ee38b16 0x319a5bdc24b16f5 0x15047674ee582be 0x6447688ede9d9f) (w 0xf0435785ac9da3 0x1abe1a1869d8d3a 0x1dd40c887591a76 0x34ee2a0867f0eba)))))))))) (q (q (q (q (q (w 0x3b9e0c88b170ecd 0x3b443ba87730a82 0x34ee69d87729da3 0xe5c633826f0315) (w 0x15043578c169dd3 0xd0c6af87a08d5f 0x24b4499869d0a82 0x9b41d0469d8a82)) (q (w 0x239a60bc36d06e2 0x242c34f83c50c76 0x18ee42387e10686 0x24b449985410d3a) (w 0x3bae04d85a28d3b 0x93446f8a1711c9 0x16142868eeb053a 0xe2c47681af0f76))) (q (q (w 0x6bc34e87bb11da 0xe2c50e81911da2 0x6bc34e87bb11da 0x1a760c88ed1125a) (w 0x21d43d285411585 0x1abc31d4a1d90ee 0x1ae231dc92d0a82 0xcec61a871108d6)) (q (w 0x14ec1e185af13e6 0x16141c58d5f0a7e 0x202c47687bb108a 0x181431d889111a6) (w 0x24cc4968a1d0d3a 0x18ee76881af0322 0xdc434ec1f1140d 0x150469246af8662)))) (q (q (q (w 0x3bb672786c0940f 0x16cc46f89fd11c9 0x71c5e8823104a2 0x2e1c6958c1706e2) (w 0x279c7768ecb05e6 0x6bc50388ed1126 0x19344624bd18322 0x2312777c14b05e6)) (q (w 0x3bbc6f2c8e91bca 0x1f7c2c2838b17a2 0x64450388ed0f76 0x64431d8a1d035e) (w 0x38aa31dced1035e 0x20c3b34a1d855a 0x38ae156895097a3 0x3b4a6a3c09f1a8d))) (q (q (w 0x12ec3894ed18a72 0x1aca769c53f0a76 0x39b438985af08d6 0x15aa777c53f0a76) (w 0x2102778c5ad0a1e 0x6bc3ac81911a6e 0x14347768687197a 0x3bd658f88469de7)) (q (w 0x181477bc2ad11f1 0x3bee7278ef49df3 0x206438c4ef39de6 0xbcc7768efd8d06) (w 0x3bf43604eff93ce 0x44c41581cd14e6 0x57c77f83330662 0x28ea77fc9e71c9e))))) (q (q (q (w 0x3ba46f74a3b813a 0x4dc09d8337044e 0x3c064f186a70d4a 0x293e5278ee9001d) (w 0x3c0e1b780570315 0xa6c7278a3f0785 0xd846f782270456 0x72c7818373072e)) (q (w 0xfbc07f86ab149e 0xb947808e1d1816 0x278c0d7819105e6 0x546574a4f93ce) (w 0x4dc08986ab044e 0xccc1988395072e 0x3bfc527837106da 0x3bcc31d89e713c6))) (w 0x32be2dc8476949f 0x3bce34386831085 0x1e8477fc38b15bd 0xf038d0e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,36271648783038509220282407),(4,15089733908562725388294),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(19,515043509127709532471063355532),(29,7637699726526800527495),(32,653656218798685766727946608654),(67,8929151935873978343439),(82,113261375783055),(83,117659959230615),(113,16309379102),(121,3813541177563061690483935629516826),(125,64383048328715367900954771),(132,1012654900665982928595003260938),(144,8781713157805590560972),(145,1026919683100868776),(169,117660227911766),(171,966715),(177,12483526811),(178,1076465869292830766),(226,23757406307),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,107214464712872),(250,106115489857585),(251,1324087979945549830),(255,8412557571358731853959),(262,819750800968704134),(266,1188999232510689289),(270,74837471123652865927619392418653911620386259265003534),(274,111612913737874),(286,10994736881380184383498),(297,837765199746654346),(298,1053937981860438154),(299,1053944578930204810),(300,516126),(303,9135377725378476221837874714749569226125850320910),(306,1053941280395296874),(339,117653516066849),(359,515041091202301341315915432076),(361,105564995960976),(362,1098997069220085824),(366,122406174417886809864421391),(369,36272091640008663909163026),(380,837769598330101906),(381,1089971177462849682),(382,1089973376486105234),(383,1089973376620322962),(387,133055269232695),(389,4612100385331395076128),(391,20771621605574722358532351492748804162),(419,936862535504150670),(436,68725382578206),(465,292766414929133593),(469,562982392705753130),(470,4612167936026263920666),(471,516155),(472,102266258841655),(492,23757471843),(500,14794739153262386675778),(513,1468216364308684806),(514,1468220762355195910),(516,486447589735653418),(517,7674777890850203615367),(519,127549322223646),(521,968391031765778567),(524,963883583378350214),(531,100617059377302),(535,4503229787093603780879239726940304),(539,133606435135689),(545,291311948556810914688407167720335448735770),(549,12175328513094859710474),(550,12175328519691929477130),(555,128656686547147),(556,113263389532298),(557,1067481768373346442),(558,128656552321162),(559,128656686538890),(563,117660630597718),(571,1071985919098724522),(578,15906209933),(581,3948026620171965292614),(590,8670969628123868012742),(591,8597052032044659515422),(592,819718910030348342),(613,14027440272),(614,134702725243019),(615,14295900304),(621,282280555275775397087943393298),(626,117661972979858),(627,133055135768722),(628,133055269986450),(633,170161124192833460821665674616886815850528),(635,914289554805448751),(640,136355885498585),(645,73752592532275843088703636),(648,35969011513278228691419150),(649,136355079921832),(652,133602945179814),(674,1053967119656853683),(681,1121514519010926745),(683,9187505488733838868674),(687,16711753881),(708,1810588),(709,508958440845213713),(712,47834124779545),(713,7919493182),(714,562999986569347103),(715,517963990832963606),(717,562999986703556637),(718,71939425199808280782037158),(730,999917329071677587),(731,16242262243),(733,136355885326525),(758,1010195646232350740450671951938),(759,1621361843598065704),(763,1121530462131003561),(764,136355079848104),(768,486447588594638895),(769,999913480378261639),(770,95663820357678),(785,2271899778577775211286597128749090),(786,2515288693821595332952751874785324),(788,15906717900),(789,15906717868),(790,15906472108),(797,5030626908569012941651302532497495),(806,601692660903777071975251804186),(821,13724918087124272185396),(822,13724936103172250435636),(826,75264672202539662455619765),(827,64080005136009323428872337),(828,134706416484532),(829,136355885252788),(836,15053083661530871545910),(840,4464648056323024035920),(842,4612231004565807792185),(843,299615645129814349365647900704),(844,966718),(845,63228227338295),(846,770207349662408718),(854,12214837311),(855,56524034377040291841826830),(861,535990485312413728),(863,1026923531660001430),(867,14351864145614343323654),(868,563016481593065532),(869,950361788171845811),(870,14315123789751604543522),(871,15089887040847405711394),(872,3252489),(873,3285257),(874,136905439903924),(876,3318029),(877,3350797),(878,3350805),(879,14499591230488700059682),(880,14647165183078376472610),(881,14794739135668052885538),(882,14499591248083033849922),(883,14757935756351518720054),(884,8781582527024694870155),(885,3186983),(887,3186987),(889,3350827),(891,3350833),(892,282280554095039643588122443794),(893,16711065689),(894,2434136757675242939008448914014232),(898,3350845),(899,80273610948638),(900,136905506881717),(901,3187043),(902,14647165200672710262850),(903,3187015),(904,14942313105852063088706),(905,15052993570294320398402),(906,3318087),(908,1089951383434608754),(909,262473514573395310948597170186),(913,73450877460088965743984778),(914,2434136767347830231678982132613144),(916,80273610948720),(917,702641815480746012),(919,12886081569),(925,1116972981198831736),(927,297140974714950986839901093940),(928,16711983320),(929,1053922586415644778),(930,62127709175822),(931,414381198463688735),(932,966686),(933,48383813476369),(938,9150548933140145455136),(939,12953436206),(944,15368659031),(957,684627416971264024),(958,128100688592944),(962,13282196227152662601768),(966,810742502202212376),(974,136353804386393),(975,9150548914449387585568),(980,1099011914909532372),(992,62128581632032),(1009,12953550881),(1011,102816552321087),(1013,837749804301860922),(1015,864771402066083904),(1017,3948026620722459328591),(1019,927821796849270862),(1021,963869287847886934),(1023,80273610948698),(1024,70729097265498520043225259),(1026,562985691509030944),(1028,3357586677581344030751),(1030,7121280980950168371356),(1032,98967590600828),(1033,8966176069101918019757),(1034,4612167953620597465117),(1036,12282175623),(1038,67128468206307948623038825577316630560),(1041,1071984268556034183),(1042,9150679564477307355334),(1044,999917878961709191),(1045,116009685147786),(1090,3948026620172099510298),(1091,4746529559774594979481672800354320),(1143,13429788191944845393964),(1144,864786795630829615),(1145,43985767317574),(1146,117657945710681),(1147,1026942225639678146),(1148,2287612463763440263185),(1149,2398355983548618637329),(1150,2398355985197953187869),(1151,136349643309145),(1152,783720353071489158),(1153,1117012018828288152),(1154,133606435258566),(1155,8412692696941886718105),(1156,105565331505215),(1157,48383880593439),(1158,48383880863775),(1159,9150657042630745587910),(1160,8781623074816718921863),(1161,1026940026280878283),(1162,4827778053430401524721642693476494),(1163,8412670175645416308881),(1164,4787213233618450788608549353701516),(1165,1058448728514674830),(1166,100617059246215),(1167,1094478076094898346),(1168,4169256928722756689952),(1169,10469900381),(1170,1058439924568932382),(1171,100617260572819),(1172,1071985919098454186),(1173,105565599940671),(1174,12886392895),(1175,9150679564477307453650),(1176,106114617516192),(1177,136351656632407),(1178,136353804632183),(1179,95),(1180,3947882487389555646478),(1181,1818799),(1182,133605831188693),(1183,8965991420966902775942),(1184,309520977762821076142776508458),(1185,1062978716488294539),(1186,8818543585112127496342),(1187,999917878961823894),(1188,4611978786491987329056),(1189,562985691509096479),(1190,1071984269831102639),(1191,136904768675993),(1192,292766964349403167),(1193,963850593868234838),(1194,292766965087731744),(1195,50582903848991),(1196,127556637876399),(1197,129758144315562),(1198,707150362641645626),(1199,80273610948732),(1200,869296994744795292),(1201,2028448957264014187371642338213922),(1202,118211460325578),(1203,1071957328440713386),(1204,14899863727),(1205,73446855650995546530209823),(1206,136353804157047),(1207,1117005969500332110),(1208,39549157744366023161490262293113553030),(1209,963875885588340800),(1210,117659958960158),(1211,819735405792378934),(1212,8781442908839042203787),(1213,869298093920985248),(1214,9150548936445525671993),(1215,100063880601687),(1216,100617260753046),(1217,1117010367546597430),(1218,136905573982361),(1219,1121529912374952103),(1220,8412584596255769239727),(1221,14315123807345938333762),(1222,1117010367815278650),(1223,136353804115998),(1224,136347428249630),(1225,136351656632350),(1226,8228094636420488282251),(1227,50582836740126),(1228,106115422896301),(1229,16309330098),(1230,103366643826827),(1231,133605831123122),(1232,8781708627814328426662),(1233,122060220686486),(1234,7516913696),(1235,1062978718233223343),(1236,1117025761380720704),(1237,1116998272918937664),(1238,1089988770453708864),(1239,684604323334062104),(1240,133606502391978),(1241,50583374004256),(1242,133606435078322),(1243,8781650096414483144846),(1244,4243174525901812195354),(1245,837765749368012863),(1246,589326561757607511420547760262),(1247,103916131229862),(1248,102266259095598),(1249,12483674175),(1250,8191291231261269811339),(1251,85766269542459),(1252,68915893003520062491336849),(1253,12886327359),(1254,15973507238),(1255,292764765326147615),(1256,783706608773414975),(1257,116560246309013),(1258,16309330130),(1259,8781492448984833335435),(1260,106115557187614),(1261,216198623187427342),(1262,968389382498336903),(1263,8781519474430888452238),(1264,869297544702107818),(1265,2040037),(1266,102816619348115),(1267,102816619372691),(1268,4612194984015730270287),(1269,133055471313042),(1270,1071985917487980717),(1271,15906513068),(1272,1067415239395770385),(1273,4611978786491785805853),(1274,544971293200973849),(1275,4464643554371254550553),(1276,517946946456313882),(1277,6494024117452704669832),(1278,563012083009732650),(1279,118209782366355),(1280,563013732679901276),(1281,797171222059499534),(1282,62129655111697),(1283,702628068632223776),(1284,3947882487389488463886),(1285,8633918497494601515146),(1286,1818831),(1287,133603213631663),(1288,102816283836477),(1289,5436465182),(1290,54407565543407564495143048),(1291,563012083009683516),(1292,4612194984015260246045),(1293,71939720181062681064751242),(1294,292759816852725777),(1295,1116976274834137143),(1296,7121280980950436905116),(1297,9150422825756194070571),(1298,8781438402490166026375),(1299,134704335896755),(1300,1071985919098314891),(1301,130300517449788),(1302,1071985919098216587),(1303,4464404833902042415136),(1304,508963937866604561),(1305,869298643206905886),(1306,864757652734271518),(1307,851214418393317418),(1308,1071960626908471438),(1309,932341341543014539),(1310,851216067862069280),(1311,95667175825457),(1312,837769598330101899),(1313,3947882487389555646502),(1314,9150449786876590481433),(1315,563012083009585200),(1316,118211393175694),(1317,1026942225639629000),(1318,864790646137094288),(1319,323985870001721460048765524915714037309505),(1320,136903694622889),(1321,1058442130840731787),(1322,563012083009781840),(1323,2398355982998929932313),(1324,8597209675625951494338),(1325,1094477526070509718),(1326,15772401839),(1327,1094477526070542490),(1328,869297544030929050),(1329,12953428128),(1330,134698563764284),(1331,423388398255300637),(1332,977398780709625990),(1333,71939277553793147855814795),(1334,133603213631638),(1335,118761685901459),(1336,423388948346437657),(1337,1094498968359362743),(1338,100617461874835),(1339,4612095881731566354463),(1340,66528171769918),(1341,7919591486),(1342,130855911104678),(1343,134156727967954),(1344,123617277192009961460531234),(1345,563012083009732682),(1346,109412682498185),(1347,106115489833113),(1348,819690870403457078),(1349,7919378463),(1350,3948017612972643049501),(1351,481939042305957930),(1352,68915929865478613935382674),(1353,134702725243050),(1354,14564352151),(1355,118211594543254),(1356,68725584248858),(1357,589326561757607511420547948688),(1358,1099011914909311159),(1359,50583642456138),(1360,1103515514603757734),(1361,62129655578703),(1362,1117026313418997970),(1363,71939314388726255191449766),(1364,12282380423),(1365,73450914385104509913620614),(1366,134698563502109),(1367,423381800648318990),(1368,423381800648433681),(1369,119302380970016),(1370,423388398657732637),(1371,544987237260533792),(1372,1053910488633172043),(1373,544987238132613145),(1374,563001636575445024),(1375,106114214789265),(1376,106115422724249),(1377,563001636373659677),(1378,5903647236803349586055),(1379,12215238719),(1380,15772401871),(1381,292768064666525721),(1382,562985691509096473),(1383,114905274089504),(1384,423386748853411857),(1385,999917878962176135),(1386,423388948413816857),(1387,134698563895388),(1388,13356163207),(1389,62129655373872),(1390,1094478076094898330),(1391,9187041550343999029280),(1392,119303320600608),(1393,1094473127419174958),(1394,950311204596441162),(1395,508958441114107983),(1396,14161469587),(1397,1071980970021011591),(1398,1925342),(1399,16711876777),(1400,128100688822351),(1401,294649376682155756706991439898),(1402,1121527164267061417),(1403,1121529913046130869),(1404,68725584314442),(1405,698109625463693394),(1406,563001636575379488),(1407,3357586677030984171551),(1408,62870046267194771252543623),(1409,1121529911972389045),(1410,614085362801592058547415859383),(1411,8191327264457945694343),(1412,64877293453343),(1413,118209782366361),(1414,1094492919501873305),(1415,423388948413538329),(1416,360331405596811281),(1417,3468402267055859392541),(1418,96768768688270),(1419,68725584363552),(1420,8966180598542350532802),(1421,50583642456090),(1422,118761685926095),(1423,51682885484599),(1424,9150679551831715512498),(1425,1121529911972421813),(1426,1053937981860438159),(1427,88516995022936),(1428,9150148073741452017694),(1429,999917328870326407),(1430,963883580156223566),(1431,106115422748829),(1432,563013731270271005),(1433,134702456807590),(1434,71938244396500788295458962),(1435,297137347420983308888509530152),(1436,2271899778577775247328590166507581),(1437,1121515062860415036),(1438,563013732679901244),(1439,869290396869722256),(1440,133606502392010),(1441,63228227543102),(1442,100061799997494),(1443,999917328870269063),(1444,8597155608787634299030),(1445,12282306710),(1446,563016481593196636),(1447,614090198984548920523178533064),(1448,999917878961135687),(1449,8929224049554385174726),(1450,1103485275349622938),(1451,18777373889420711876228171802628988962),(1452,1121527164267323593),(1453,100617059385486),(1454,8191327264457341984921),(1455,1761487),(1456,68915893012521213693763723),(1457,8191322758108935299207),(1458,6694002338150520328914122431856711),(1459,297137347420929252496962289698),(1460,292768064666533919),(1461,544987238133063712),(1462,65289816484907333759189128),(1463,508955141706342425),(1464,118211392790675),(1465,130857051955366),(1466,508958440845598752),(1467,136355885252797),(1468,999917878961684615),(1469,846779546028187787),(1470,1058449279075721355),(1471,8191327264454456033427),(1472,130857655886011),(1473,869297544433631403),(1474,1089993170111619273),(1475,133603213631654),(1476,3948026620171965292558),(1477,66526762426430),(1478,12953550897),(1479,7895909076772376412192),(1480,1099011912359174291),(1481,8781695138456325701800),(1482,16712106073),(1483,1026938926433222798),(1484,136904365957321),(1485,999917878961954951),(1486,9187505488733100589209),(1487,134706416484531),(1488,1053925882802675799),(1489,8597182656227613008022),(1490,9187478466586318659737),(1491,9150657042630745727174),(1492,842273746773524627),(1493,8597155634079757295766),(1494,50583642439712),(1495,136903694917813),(1496,842273747780214938),(1497,7969754636150751019153),(1498,134706416484541),(1499,563012083009781839),(1500,53199119357155448965939336),(1501,842270998732841130),(1502,977398780709626007),(1503,8781695138459077517527),(1504,64682844520639827467165744),(1505,106115422879917),(1506,1121529913650372809),(1507,127558517186767),(1508,71032804572534009650282690),(1509,1089954680358510679),(1510,56825896815999337094086801),(1511,508957339655839761),(1512,648567827518971919),(1513,71939277558301698439864459),(1514,123616834470152191827386402),(1515,1121527164266995881),(1516,819750800968704143),(1517,97314363244648),(1518,106115489833105),(1519,8966117537701804040339),(1520,1121529913046393045),(1521,851282596369686674),(1522,133604757094517),(1523,1094477525197996179),(1524,1099011913835520147),(1525,1103446787610001458),(1526,16712106153),(1527,15973671119),(1528,114904870944799),(1529,846779546028163211),(1530,8781492450084345192587),(1531,73449401725068866288173190),(1532,12281339943),(1533,134706416558269),(1534,15638184103),(1535,1071953480082833547),(1536,136355079987377),(1537,563012081130143773),(1538,111611974123661),(1539,62129386938416),(1540,7895629849193808633873),(1541,134706416525492),(1542,16308322334),(1543,136904768463029),(1544,1058470170803429546),(1545,770149624362426382),(1546,28412966854744016127524878),(1547,7084391996402779259034),(1548,9150404751430072582169),(1549,299615645129814349365647892512),(1550,423388398120861725),(1551,1058448728716075162),(1552,873792346357121158),(1553,563016479981961241),(1554,1094505567106973866),(1555,4827792908710577778856812633768074),(1556,71939498950755776856178823),(1557,7651278878),(1558,4169256928723025002513),(1559,20106601897583516984711256178069667874),(1560,4169256928723025125408),(1561,9187505488733570433170),(1562,122105197422654854925770786),(1563,819754099772031030),(1564,508958440845205521),(1565,508958441114107921),(1566,50033282228250),(1567,133605831155925),(1568,8781442908838572466311),(1569,15771516958),(1570,71939277553795349765021835),(1571,119311374639250),(1572,1071984269831037097),(1573,589330189051575192122328989834),(1574,55011880600005023487148064),(1575,8781708649256818393226),(1576,106115020095645),(1577,1094478076094660755),(1578,64877494804511),(1579,7121294492848293650486),(1580,8117414157133615882380),(1581,70427603630808318149271692),(1582,7637771781922016583734),(1583,1121529913046163637),(1584,96768768688297),(1585,103366643761299),(1586,4612167953619255418909),(1587,68915671624569631903293594),(1588,3948026620722459303962),(1589,85764121804817),(1590,563008783467905054),(1591,486447590205251631),(1592,869298093920854161),(1593,752135225852944398),(1594,508963937799643153),(1595,67103352950434546278785162),(1596,864795044317896860),(1597,873796744135131270),(1598,8966135548799832473746),(1599,563013732276863021),(1600,9187577552375190749378),(1601,4612194960923368357905),(1602,12282355862),(1603,71938244391981243870298246),(1604,8781668101465398689926),(1605,49482385727535),(1606,124259244040358),(1607,8338896709048270700678),(1608,5755676919061979529248),(1609,6862837375892594237487),(1610,1121515062055239728),(1611,1876088),(1612,4169256924873861890073),(1613,15369691343),(1614,1071984269093101734),(1615,8781708649255543324826),(1616,130857051480199),(1617,752135225852944426),(1618,797228947426631722),(1619,1121530463943221474),(1620,1053911038455939102),(1621,113259361722383),(1622,508963937799503889),(1623,1094505567106998442),(1624,864759853837975584),(1625,4169256927622640959519),(1626,1121523856873062432),(1627,106115020071065),(1628,927827290380263451),(1629,102265051283483),(1630,117659958960218),(1631,62871226962395530910769183),(1632,7600923311626445979695),(1633,927847080649941007),(1634,8929021365024385925136),(1635,8929034874177625145458),(1636,71939498851661743459262606),(1637,564559297937638673671957897362),(1638,589330187833995492820373520522),(1639,98967590600734),(1640,837768498281513018),(1641,8412526040113757700186),(1642,4612194984015327404061),(1643,71939498793112749145948328),(1644,105565398556735),(1645,508965587872505870),(1646,136905439477929),(1647,100061799694365),(1648,517964540790104090),(1649,12483739711),(1650,71938244450550581296488618),(1651,71938244450550581296488621),(1652,1089973376687440038),(1653,4612194984014454849553),(1654,864790096045736000),(1655,824256600088977543),(1656,133606435029194),(1657,563016481592803357),(1658,563012083009675324),(1659,864749957629435968),(1660,423388947809566737),(1661,102816283992218),(1662,8781668110263102259334),(1663,563008783400951834),(1664,1121530453942829088),(1665,1094505567106941094),(1666,1094505567107219622),(1667,121510397894802),(1668,71937949244090909535092874),(1669,13825089553),(1670,10469744731),(1671,8781501455634198216843),(1672,136349643128921),(1673,837755298839748666),(1674,846779546028318867),(1675,508942495779250208),(1676,968374537145409671),(1677,68725584314394),(1678,129208187142310),(1679,846779545893945483),(1680,4612231005661493960729),(1681,1278045),(1682,85768215920672),(1683,999912930287337614),(1684,58829241188382),(1685,133603213631623),(1686,106115422920864),(1687,8412557571358731862166),(1688,7195099482442733838508),(1689,68915929865476964667949194),(1690,58337201727528855298908317),(1691,4612194976868434444305),(1692,7084369447614490837024),(1693,614076294640230120091781095440),(1694,6457018031068129869854),(1695,124801818386474),(1696,62128313196576),(1697,1053911039865626654),(1698,67103352950441142543122578),(1699,1071970522580246663),(1700,1071980967940710535),(1701,8781442908838773792903),(1702,589315982623528591052822945822),(1703,788210208870621214),(1704,842270998262898835),(1705,130307765969102),(1706,1071953480082710663),(1707,1004399485672153223),(1708,129200737411102),(1709,1089988765688979542),(1710,68727262109756),(1711,563001636373930013),(1712,1067475718978773158),(1713,589330187723269991831885406374),(1714,65289410570967669760229521),(1715,9003105586046356045980),(1716,1116992769454751774),(1717,616555801939071663091001532552),(1718,1053911039261409310),(1719,8389369886),(1720,1071984816164249742),(1721,102816619479187),(1722,846779546430816403),(1723,127557711364185),(1724,71939461899624601726845095),(1725,136904567341208),(1726,58639839069350577686372486),(1727,423388398657724445),(1728,113261912137782),(1729,7121262966551994310710),(1730,4612167936026263937053),(1731,1117010367546638398),(1732,562982392370028573),(1733,292764215570333721),(1734,7600878243190485016591),(1735,465520163276605819374251794461),(1736,292768064599359517),(1737,119311374590104),(1738,106114214731921),(1739,64877293592638),(1740,85770228736031),(1741,1117026313418735794),(1742,18112759891526742782501747786997104674),(1743,1049400840886288401),(1744,113259362353233),(1745,1116991675178483832),(1746,103916131229846),(1747,1071985919300223182),(1748,130857656164558),(1749,12282093703),(1750,12282380463),(1751,1094498966211616915),(1752,85772310077578),(1753,68915413320611904489668742),(1754,71938244396500787288752267),(1755,1117023564639568038),(1756,7158160950600714502278),(1757,9150679534237381918888),(1758,508965588744921118),(1759,4612231017211802509372),(1760,869291496716894349),(1761,4612194984015260254237),(1762,71939794188743396533059756),(1763,8966180598540001484974),(1764,1099011915781652647),(1765,1049431082355728518),(1766,932341339932188702),(1767,100617462005907),(1768,1121523862846480534),(1769,846779545692528779),(1770,563012083009577008),(1771,869287097797943326),(1772,127555631177799),(1773,71938207552556635428085929),(1774,846779546229465235),(1775,4243165518152532746269),(1776,70729281732942006387622062),(1777,133603213631657),(1778,74962329603254614212468765),(1779,563012083009781808),(1780,136355684065397),(1781,85772309971079),(1782,124806650757288),(1783,8412557571359201657000),(1784,564559297457987292910505246854),(1785,106115422871725),(1786,8929151952371149840465),(1787,133049028092016),(1788,128656686153840),(1789,869298093920968871),(1790,7121285486199667286183),(1791,7600621570451344588830),(1792,122609975640142),(1793,106115489980585),(1794,914334090999971996),(1795,102816283967549),(1796,927840490828922958),(1797,8670843516337842946223),(1798,88518270091343),(1799,1044953322795352199),(1800,12214329374),(1801,7969817682696907849863),(1802,16711819465),(1803,8781474434036232470663),(1804,846779546565165203),(1805,968374535332282392),(1806,1103498469489172659),(1807,508963937799495697),(1808,1071985919098495146),(1809,648580472037040158),(1810,32989308600346),(1811,85765866643483),(1812,481917598943272974),(1813,2398346971400554930193),(1814,3948017612972643278879),(1815,85768014356507),(1816,579418204780306353283685335054),(1817,265738769448386574),(1818,564555065922452710034360025104),(1819,8929251051358054056050),(1820,32341053336695239856087057),(1821,355825057190371342),(1822,13087752347),(1823,32989308665882),(1824,770207349662416943),(1825,2398355985748178755609),(1826,8412557571358731714695),(1827,7932973744041330139274),(1828,1103488573884522677),(1829,355810761995763743),(1830,2398328957002045448209),(1831,532543),(1832,516143),(1833,869298093920878737),(1834,16644989123),(1835,8965986917367544127627),(1836,1099011913835569335),(1837,8191327264458147258515),(1838,1076485117055426698),(1839,869298093786661009),(1840,1067475719515660461),(1841,8744693534779314937998),(1842,35560114734046167713475852530302255136),(1843,14942425704639981224002),(1844,4464404833902310891552),(1845,4612194984014589165601),(1846,15053106169082238533698),(1847,1071985917487882413),(1848,100616455266439),(1849,837770148085809267),(1850,1071980970021085319),(1851,9150657041527811129486),(1852,122408203798455937755840578),(1853,64684431138816591129526358),(1854,914281307998478367),(1855,770149625100648474),(1856,1058470721364090935),(1857,9150643531281301692502),(1858,8781708621766947094667),(1859,8781582520977380950155),(1860,111608014168078),(1861,309521583295790664018718851104),(1862,563012083009421341),(1863,7919616059),(1864,1121529913650045097),(1865,7895909072372517560347),(1866,1094498968627724434),(1867,106114684526737),(1868,2312442309725920209139147519655954),(1869,1071963376224436399),(1870,7896075762190894997590),(1871,68916594056362102688456841),(1872,170161124192833460518954577342416304734234),(1873,9002857884217955819673),(1874,589330187723269991831885389990),(1875,24179697096512638378147847),(1876,1103485825038254236),(1877,133056477839526),(1878,4169256927623446265873),(1879,1117010365533356064),(1880,963883577538953297),(1881,4612194960923368480800),(1882,601692660903777071423415607327),(1883,64684283546847403920375894),(1884,8929187968522442686526),(1885,66497856761726133561598092),(1886,37783101309053013278023727),(1887,32989308665898),(1888,136353804632126),(1889,8929061901823508865193),(1890,8781708622316568699019),(1891,7896044221049846505558),(1892,4464404833902378016800),(1893,136355683164247),(1894,16643981405),(1895,74958012925512735298682897),(1896,977381183086575648),(1897,123314123350375118758494225),(1898,36572404399325531397685265),(1899,7084112725940841742368),(1900,36572404367795934952939537),(1901,55010700129967200618807328),(1902,8389525597),(1903,51682952347665),(1904,8781654582419776725127),(1905,558498036746289169),(1906,68915671624569631903293579),(1907,725158713233178640),(1908,4624934139773900778510925570457748),(1909,1004420376393031823),(1910,7919616065),(1911,8275532638362241419065490361827360),(1912,35969011535802274679095322),(1913,133053121749079),(1914,819723308211298366),(1915,2398355978600480759825),(1916,52591741433890289953792017),(1917,819723308211298369),(1918,73146764284147059364126807),(1919,75260244380418040383406109),(1920,41377170821498938871663306582290284697),(1921,41375913153628446727798234572416098336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b02782c6530d4d 0x3c0e7278d231e06 0x311a783c38b0f55 0xdcc56f4f0981da) (w 0x6447814f0b86d6 0x239a781ca4f0c76 0x9cc59a8605055e 0xdac1b983a10786)) (q (w 0x3bee7818efa8743 0xe242e086cf1ddd 0x1a9c3318adf0d66 0x3152777c5ad0a72) (w 0x9345124f038d0e 0x2ab655686a4944b 0x1eba786cb9d0d4d 0x1d62787cd0d0b0a))) (q (q (w 0x348c2d74f1199f2 0x3c565f586a69e27 0x247c3d78ce10f71 0x18456f83730716) (w 0x279c0a58d2302c2 0x3c5278bc19119c3 0x1a0c26b8b170a72 0x1ebc16c82f30f72)) (q (w 0x3c561b9838b06da 0x305c19981370e11 0x10c7094f1985e6 0x38741f785090396) (w 0x1a9a709c9e70d4e 0xdb41998319026e 0x3c5456f4f1b982e 0x3c5678b81911a46)))) (q (q (q (w 0x23ac0a589b9118d 0x1844af49b985e6 0x279c199836b0226 0x26e669189b89e2f) (w 0x257c54980170741 0x4dc08983650d4e 0x279c0c883331e2e 0x3c544dc8f151c9e)) (q (w 0x1ef46ef88c68743 0x1f8478bcd231373 0x3c541d08f1911d6 0xe8631d8a4f1df6) (w 0x1d744348d3710e1 0x6ec0c881af10ee 0x25cc49686c0949f 0x3c0277dc3a10a1a))) (q (q (w 0x26b426b8afb17d6 0x143416c82f310e6 0x13347748cec97d7 0x1a9c3f7822702be) (w 0x4dc09781130d56 0x279c43683330662 0x21dc2bb8bea825f 0x18ec0dd8869025e)) (q (w 0x21a2097c3a11df6 0x1f2417988731bbe 0x21dc0d787a50b0a 0x1fbc0308f0a97d7) (w 0x2fac1998f1b0226 0x1e942c289e70322 0x3bec0978877035e 0xa82097c63b0742))))) (q (q (q (q (w 0x7a416843a1813e 0x143c2cd463b83ca 0x32f43d085ad17d7 0x3bd428686c10d0e) (w 0x3ba60c881b11a46 0x381430984c11ad9 0x333c13582770fb6 0x1a9c2f5822b062a)) (q (w 0x16b41e58539081e 0x1f84787875113b2 0x6d40d881911dd2 0x35b65b588c48c27) (w 0x23b277ac9330d81 0x184c77a4b6b96d6 0x3bd62608a468c27 0x51477dc4390095))) (q (q (w 0x3407280df0456 0xda40b08539081e 0xdb41b583cb00c2 0x64477487e113b2) (w 0x103e30981b50362 0x1d9c2d784c11181 0x1d8c259876e8c27 0xecc4234ee99a16)) (q (w 0x103c708c6ad1c22 0x1edc6ef88e2881f 0x1d3c6ef87709e03 0xbcc69b8f009bbf) (w 0x2f0c1358a609e03 0x184c7808dde94c3 0x6d40d8819105e6 0x377e26680148c27)))) (q (q (q (w 0x71c1b6838f03dd 0x1a9c1138ddf02c2 0x266409b81130d56 0x279c0d883330662) (w 0x26e44754f0193c6 0x348c78082f30c26 0x184e097840f0362 0x16b42a08de50f75)) (q (w 0x23aa4dcc2f31a46 0x26e617989b91e2e 0x1eec4628beb0d81 0x378c6f64beb8a82) (w 0x2fac2d64de59d2a 0x184c6918b6b1a46 0x184e09781b10322 0xbcc5b5cb430fb9))) (q (q (w 0xdac0898c2097d7 0x1f345f5833306da 0x103c4f3861313b2 0x15044724613825e) (w 0x2fae2d785ad0982 0x23344088585179d 0x376c6f7876b0f66 0x2cd26edcdf305ca)) (q (w 0x92c1b58371078e 0x7e46fe81ef038e 0x24746f98ddb0662 0x279c3098e510eae) (w 0x4bc0da81b1081e 0x8c411f8ef8825f 0x184e1188ef6881f 0x10546edc5f30bcd)))))) (q (q (q (q (q (w 0x1a1c4bb85a30412 0x184c302824b0d82 0x143417682f70246 0x2e7a207c40f13c6) (w 0x103c57086a70a0a 0x2c7c3ac440f8ae2 0x644527840f0c27 0x5ec0b9836f125a)) (q (w 0x2faa207c12f0376 0x103c0c8812f0ae2 0x1622207c40f1a76 0x103e097840f035e) (w 0x1f143438eed0f91 0x5cc1b6440f881e 0x2e7e2c48a4f82f6 0x3872207c12f081e))) (q (q (w 0x6446804d3b8a0a 0x4bc2078d3b0ae2 0x3bb62a08ede881f 0x3bde2a08ecf0ee5) (w 0x6bc0c88edf1dcd 0x3b7e0c881af1dee 0x3b9e3ba8eed11d9 0x103c0d781911dbe)) (q (w 0x4bc5cf812f0b12 0x103c0d88588881f 0x12d444d412f825e 0x103e2d685b10aee) (w 0xa725cfc6631ab9 0x1f1276fc23f0586 0x14342d14d8d9b1a 0x287c60c877e9def)))) (q (q (q (w 0x287c52287829833 0x291658b878a943f 0xa7a77cc4b50ecd 0x34ca780c2c703f2) (w 0x33a699c1ef002a 0x322c1e14f0b959e 0x6400a81609e2b 0x183c1ee8bc89e2f)) (q (w 0x3c662c588c09793 0x16dc1228af51a65 0x3bf40af8b7d06de 0xbcc4f389e30d86) (w 0x1b0c0974f1b85ca 0x3c7e191828a9e3b 0x34dc4594f2191f6 0x1d9445c81911e47))) (q (q (w 0x15e456f4f25835e 0x22ac45c87ad0716 0x16840c888671e4f 0x168478e88ab1e4a) (w 0x3ca679187649e4b 0x1d42795c25d0511 0x3cb63e287df1daa 0xd3c1a5838703b5)) (q (w 0x260c6264f2f8786 0x31362a08ab49307 0xcec38983870d9d 0x248425c83c3067e) (w 0x3bc43604f31855e 0x26741578a3c9e67 0x43c55a872b0f6e 0x150430283330226))))) (q (q (q (q (w 0x3cde4ea88d09e6b 0x25f476a8e650ec9 0x22dc4338191106e 0xbcc75c497d9172) (w 0xdcc609836a9ccb 0xab40418e651d16 0x3a2a732c8b90aee 0x6bc3d68f398716)) (q (w 0x15dc4be8e650eca 0x22dc43381911172 0x3c9478e88ab0fa2 0x25f62d089cb0c0a) (w 0x38da400c80106d5 0xabc56d4e3791a2 0x3c964be85a29e3b 0x3ba42d84f3b8a1a))) (q (q (w 0x3cfe77485ae9e7b 0x3d064538ed50ec5 0x182422d4f43906a 0x71c198445b80ca) (w 0x3d1600780150c13 0x39164f181131c89 0x17a25d6c5771759 0x14cc27d86790ca6)) (q (w 0x10e4025802b005a 0x78c0f486c3028a 0x168c2ad86a7129e 0x15dc25a89568873) (w 0x2574383801d0fee 0x168c21c811512be 0x6ec0af815d02de 0x32520b7c3550322)))) (q (q (q (w 0x10e643288a3055e 0x236c04884451c75 0x3d1e3e088c10fb6 0x37e06f85090205) (w 0x228445186190871 0x194c2db44399152 0x3d1c1ff85330bd2 0x514021820d0872)) (q (w 0x242430281910d86 0x156c35380df03c6 0x322206fc1e9035e 0x7a436182fb0caa) (w 0x9cc78544398d4e 0x1bc02d8439133a 0x44409a852d02c2 0x6bc0c880df022a))) (q (q (w 0x2cc43d540df8ab6 0x185209ac8a910ca 0x318c70282fb0caa 0x14ca17dc6c306d6) (w 0x58407681110b9e 0x27b413d80630c22 0x6bc361824705f6 0x253c35380df03d2)) (q (w 0x6bc2d18d230ab6 0x228a06fc97d02de 0x380445487631a6e 0xbee76e88e682df) (w 0x10e630288f10511 0x27b63ba85770ecd 0x18141188cab0871 0x25f41cb836f1212))))))) (q (q (q (q (q (q (w 0x239a06fc1bb01be 0x10e63e087b71dfe 0x21c276ec50913a5 0x10e621c8f0b8f82) (w 0x1a9c3318191026a 0x168c69181af0ab6 0x37e4be80df035e 0x239a6b7cd6f0fc1)) (q (w 0x5827a3c7b70716 0x53c4604f4980b6 0xe545aa4f4b8f6e 0x48c699837096ab) (w 0x10436987269e9b 0x10740918551041e 0x1d2c588836b09e2 0x10625a819102e2))) (q (q (w 0x1041b783731c55 0xab40c881271526 0x27b46b782ad1826 0x1d04655868b1e7e) (w 0x6440b7855b0d4e 0x33b2020c9090c0a 0x1a144398aef0ce2 0x1a9c020882f0d82)) (q (w 0x25f42d1855b1212 0x1060dd80df1e76 0x156c35386630269 0x1f740718ca881bf) (w 0x1e641c586c10d0a 0x37a09ac7e10f8a 0x6bc2d18d230872 0x1064be81910082)))) (q (q (q (w 0x37e41a8f4110c9 0x151c1c287111869 0xd0c58b8b69145e 0x1d4c3b487730ece) (w 0x12d425784ab0ebe 0x83e3408b0882e3 0x5c678881710b5d 0x23b44238ed50ee9)) (q (w 0x2c220b8cf2d02e2 0x10e63e488691356 0x15dc4628ed51071 0x1b4c76d88ec8da7) (w 0x10e40b889ed055a 0x27ca06fc19101be 0x229c3d581718686 0x1b4e454883510ca))) (q (q (w 0x5c646281710f5d 0xe2c360868509e5 0x5c410788910f76 0x1e8479c884482e3) (w 0x12ac617417182e2 0x16b415282a90706 0xf1469c8ab70b5e 0x23b442387bd0686)) (q (w 0x5c444a88d7101e 0x1f7c79c879882e3 0x1b020b8c1710fc2 0x348c36981711356) (w 0x64402080df035e 0x106484860512fa 0x2a3206fced5116d 0x230446d81718af2))))) (q (q (q (q (w 0x238a107c7b70fb6 0xdc2279c8410d36 0x1c4a369cd331e2e 0xa322bfc5830afe) (w 0x3c2a2c1c1c1037e 0x1e944348c2f8af2 0x210476488e49953 0x3b562738baa9a73)) (q (w 0x253c17983370aa6 0x168c585855b022e 0x3b6e02089e712fa 0xd3c3678ab70afd) (w 0xf0c1c18387078a 0x1b0434983c49e23 0x22a4156840f1e2f 0x2bf2796c8a70ec6))) (q (q (w 0x23b43b988c5096a 0x16b434986c095fb 0x1a7452d4f3b878a 0x28fc79d469d923e) (w 0xab478b85b09e77 0x181479d89ed096a 0x2bf63028f2d15fa 0x3c5e53c8b0d1149)) (q (w 0x45c34e4f2d914e 0x3b6c0c88afc8d3b 0x21ca57ec9cb12fa 0x21d419982f314f2) (w 0x45c76d89cb15fa 0x231a57ec0411e4a 0x239279cc7af1e72 0x23143dd85790f82)))) (q (q (q (w 0x3d0653c87b89e77 0x29e47a7c7c111c5 0x1ebc6458f109ea3 0x3d4445d87fd1102) (w 0x15e47a04f11961a 0x3cec5868f511e22 0x25f40c88f2d0c0a 0x1047928edb1396)) (q (w 0x2192020cafd035e 0x2bf40d780411952 0x239a020c19112fa 0x25f642d88f1100a) (w 0x20b257ec15b1e65 0x32f43604b0d963e 0x3b6e58f87a09953 0xda2788c2af0fb5))) (q (q (w 0x3c963ef87e10a82 0x3b664628ed90ecd 0x276c1c282131ddd 0x20c1568e2b1c9a) (w 0x1f1c4308eef8aee 0x1fa4233819110a6 0x1044e0875b1096 0x3cee0a78f329e5b)) (q (w 0x214c6898f418f46 0xa2a7a8c4670322 0x84c37e4f538122 0xf141458383070e) (w 0x3d443e34f558786 0x1044958f2d035e 0x3d464f68afc9e5b 0x1d9a7abc08317a2)))))) (q (q (q (q (q (w 0x13044be4f519ea2 0x225446b880f043a 0xab44aa837b06ea 0x24ac4e08f571ea2) (w 0x104233819112fb 0x2b7c4634f519e5a 0x3d5e69189c715fa 0x24ac0c88f51035e)) (q (w 0x3d46796804108ce 0x6443f08eb30fb5 0x3d6e34187b89eb3 0x27047968f511eb1) (w 0x162c42d4f2d8082 0x1e8a7a8c1910eb6 0x15047a881af156a 0x119c0c8885f10a6))) (q (q (w 0x33a27a8cf2d0082 0x130410e4f598402 0x234c40587730106 0x3d761ba8b8b1122) (w 0xf0c7ae8b8b11c9 0x3d7e5c587729ebb 0x1eba7aecf5d055a 0x2e2c3dd48fd91fa)) (q (w 0x3d8e57e85791ec3 0x3d8c64548fd91fa 0x3d447ae81af11fa 0x119c49589c10322) (w 0x16b247ecf2d0082 0xe1c1a786cf0afe 0xe0e1e183c50706 0x1b027a8c8051151)))) (q (q (q (w 0x3cb4020892b131e 0x12542f448fd91fa 0x8c40f885b9184a 0x1b04144828b135a) (w 0x20c361893910de 0x2bf2796c75d11e2 0x3cb40d787a50af2 0x27042d1819110d2)) (q (w 0x23f442484671256 0x23f647e87c90082 0x33e4796c57710c1 0x31cc19b4f5d90a6) (w 0x16847ae884e9ec7 0x231a7aec1910eb6 0x3c845454f65900a 0x3c861568805108e))) (q (q (w 0x1dd4750c37b1d41 0x1d7c0ad8a8b0d0a 0x32ac79087590ece 0x2eaa790c68b0b42) (w 0x253c3538337144e 0x3d9e08b8bab9616 0x24ac4e0855b1e42 0x3d0e2d08f429e43)) (q (w 0x1ac10a86d10dad 0x2bc14585af08e2 0x1d2c11c82330162 0x2be15684b51c66) (w 0x1dcc10ac6811515 0x3d0c05782338eb2 0x3d8a057c5a11956 0x3c840578117147e))))) (q (q (q (q (w 0x24ac0c881271eba 0x1044e085a11956 0x2be47e81bb02d2 0x216a238c117066d) (w 0x214c68986d18f82 0xa141ae46d7909e 0x32e43d5837912aa 0x3a62142c5a10122)) (q (w 0x13b406c846d0c96 0x5b41ad85af0b5a 0xde42bc8a671516 0x22747008cb90f56) (w 0x3c52236c5a10a1a 0x1ef265cc7af06f2 0x1e9c3d086851d42 0x20ec37c4e998d16))) (q (q (w 0xaa4182864b0642 0xd6c0b580d9054a 0x15e453389550782 0x2a2c7b38e9906f2) (w 0x27042ad8cb902b6 0x8e42558068860b 0x15fc1ab85af02da 0x30d436782d90db2)) (q (w 0xa94154834b1616 0x3b244aa83c11072 0x1ebc55b8379029a 0x380445d87fd1102) (w 0x1a043dd4069918a 0x30c469c42398f42 0xc86545823906f2 0x1d1c2d6843f1cf1)))) (q (q (q (w 0x15cc388434b956e 0xd2e55b834b0aea 0x1eec1a58e691869 0xd5e3d387b10f36) (w 0xd6c21fc2d91615 0x45c7b1835706f2 0x1a40ad846d0642 0x64436b8285060a)) (q (w 0x1684020892b1382 0x2bc0d780ab11fa 0xab440287e080d3 0x6443a887c71382) (w 0x265a020c04100d2 0x1f3c3e987990af2 0x1040d785a1015f 0x10647e819100d2))) (q (q (w 0x12d42d7857710ed 0x168443281910eba 0x30bc3d2406990d2 0x21944348069035e) (w 0x64447e85a10082 0x3a544ce81cc8083 0x1bf2034c2f31a56 0xc8c54542859076)) (q (w 0x84c12e8309050a 0xa2447d83c3037e 0x1a2c0cf83a90516 0x6fe0938083055a) (w 0x18140df86130ec9 0x2d0c46141bf8752 0x22ac4f383a900d2 0xab40cf8950860b)))))))) (q (q (q (q (q (q (q (w 0x3c6c4ce8efc8643 0x3c8c45c435793ce 0x1a418286c106ae 0x67c1d4832106e6) (w 0xd5c360430593ce 0x11b63b289e700d2 0x743b88de30029 0xe5c3608e450d06)) (q (w 0xc143b2846d072a 0x18140df89e713c6 0x3b6441c41bf8752 0x3bb44624305833e) (w 0x3b3c2d6446d833e 0x11b4773819f0aee 0x24d462a446d833e 0x22ac73288b68c27))) (q (q (w 0x1814309819f08da 0x2c5c3ba446d8752 0x1d943b387730a82 0x6fe0cf81bf08da) (w 0x1e82236c19f1c99 0xea441d87e51eaa 0xab40418f03033e 0x6fc1d48605024e)) (q (w 0x3cc43b7464b8d16 0x2ad42d7853f0a76 0x1da43ac874f0af2 0x192c3b3875f0ea6) (w 0x6fc0cf83a90c0a 0xf0c1c588b88c97 0x192c3b287ad055a 0x6fc0cf83a90c0a)))) (q (q (q (w 0x2ad43678ed28c97 0x202c3dd8387043a 0xcec715889111a6 0xea42368343067e) (w 0x37c04182ad033e 0x1d3a06fc19f0752 0x37c3b28773189a 0x181432583051306)) (q (w 0x37e0df819f0752 0x3d5210ec3a91685 0x87440387b9119e 0x49c190837300d2) (w 0x181404182ad063e 0x279c345819f0752 0x1fe47aa87ac860b 0x49c3458305115a))) (q (q (w 0x181404182ad063e 0xe0a182c19f0752 0x23142a0890d097e 0x22ec3fe88810f5e) (w 0xea430282ad033e 0x1ee41798f348677 0xea410e819f0f76 0x234c4058f54843b)) (q (w 0x8742bc85ad0a82 0xab418f81270676 0x67c1d486050106 0x1c4479788fa843b) (w 0x16bc2a585470976 0x22dc3d685790b5a 0x21f445687f91156 0x18141568305043a))))) (q (q (q (q (w 0x1d9210ec19f0752 0x1d3c3b385791e76 0x37c0cf83a9043a 0x11ac59c40df837e) (w 0x17820dfc6b30d6e 0xb3a10ec3e107b6 0x2f2426280790c4e 0x329c5cc866f07fa)) (q (w 0xc163618b810b72 0x1aaa19dccbd18a9 0x14e42d283838efa 0xc241098352870f) (w 0x262c25c89b286a7 0x1b1c55e853f0a76 0x20ec2bb8f3302aa 0x22404688310fca))) (q (q (w 0x67c1d488470c0a 0x210462a86870676 0x2542235cc550d0e 0xabc49089db06a6) (w 0x1b9437f87210986 0x143c2b484630e22 0x16b42d7853f0a76 0x11ac343819f0752)) (q (w 0x1a1c41d8831168a 0x1814093833b18aa 0xcee34580ab0752 0x60c35384831739) (w 0x3f41ca8b55030e 0x20dc342844286a7 0x72402180ca8887 0xdbc629824504d6)))) (q (q (q (w 0x332235c39700ee 0x2bbc5ce84c500f2 0x11ac3fd44bb808e 0x12fe43f88af06a6) (w 0x22e418284431161 0x12fc0a588ab033e 0xc1c457887f0976 0x20441b83a918aa)) (q (w 0xabc78f8920860b 0x20dc1828c551166 0x67c1d486050676 0x2d140a78ef0860b) (w 0x31543438cbd0f42 0x10406f8305033e 0x67c02083051e4e 0x67c4e7430581be))) (q (q (w 0x110e58b88468677 0xc162d183050c25 0x12fe69581cd1d29 0x15dc79944c385e6) (w 0x11c11180ca8a8f 0xe541cb8ded00da 0x2e1c0348e950986 0x331a2b4c9e705e6)) (q (w 0x5c1ca83970976 0x279c3418efd06ae 0x15a462a835793c6 0x131406645698102) (w 0x39140a38077173a 0x184e4f180430226 0x57c3fd824518cd 0x57c1a984bb0c4f)))))) (q (q (q (q (q (w 0x15a443f861312a6 0x12ee4f189e70102 0x21fc4a980990c25 0x57c2618a8b1dfa) (w 0x2541ab456993ce 0xbcc4f38c551dfa 0x189a1abc3a90d5e 0x16b429c8e1315de)) (q (w 0xd5c45588b90aee 0x12ec2b486af05ca 0xea44f1819f0c0a 0xea451e806886af) (w 0x3ccc46344bb833e 0x348c0cf83a919c2 0x2b3c06845698296 0x1a9225dc4bb0546))) (q (q (w 0x305c1f08e490ba2 0x184e1798b871d2a 0x2d0c4618f3b0f71 0x67c1d485690c26) (w 0xc141ab8d2313ce 0x22e22b4c04101be 0x348c2b487ad1dfe 0x37c1828357033e)) (q (w 0x2bbc00a43578082 0x264105803a8ad3 0x39ea01dc0430226 0x57c261461382be) (w 0x3b2c36044c382ba 0x3ae445b46278752 0x130c1d486270c97 0xccc0878de48987)))) (q (q (q (w 0x2ec4179836d072e 0x1b5e2a08b168d5f 0x2072313c6af0c4d 0x189c32546d9986a) (w 0x130e26183a90d5e 0x12ea313c00b1bd5 0x3ce446244bb833e 0x3ccc32546af9a46)) (q (w 0x348c0cf83a90d5e 0x25402a84ba8dff 0x348c37f89e702c2 0xc141ab84c30296) (w 0x254a25dc04101be 0x1c864f3873b140e 0x51c09f850313a5 0x1d4e02181131552))) (q (q (w 0x1942ee8acf068d 0xbcc5c38e9506e2 0x1c8404a89e71a46 0x1eea390c19f0ea6) (w 0x1abc0a787ad140e 0x67c1d487210dfe 0x37c18283570986 0x1b4a06fc4bb0082)) (q (w 0x91470443058246 0xd5e5d8889f18ce 0x347a06fc0df0b45 0x6471a44bb872e) (w 0x16143dc44c3801e 0x1b4e11586d48d5f 0x37c37fc4890b45 0x2c006816681bf))))) (q (q (q (q (w 0x15dc4bf8a8a8e43 0xea46548b0d15fa 0x211a3a9c467033e 0x151e3438cbd0a8e) (w 0x1a9a3a9c0df0ea5 0x35ac5ce80490cea 0x11d403381de8ceb 0x62407f858707da)) (q (w 0x10c13582730306 0x1d7e03b80cd01a2 0x32f42a3815b1059 0x2bf43f545478d0e) (w 0x25404c85710ffe 0x1b023b4c2cf0312 0x1e40c2479b8a8e 0x1d6c77788528f4f))) (q (q (w 0x25f43f4884b10c2 0x1ec60cf83a90c0a 0x1fe62438c590449 0xff240ec0eb124d) (w 0x9cc216818d01fe 0x23aa216c0d1068e 0x1b0434188c30b2a 0x12a426383fd0cde)) (q (w 0x21f628285869097 0x1aac353884b085a 0x214a216c9e3173a 0x121c2b88f331eca) (w 0x13140688e630546 0x10b60cf83a9085a 0xb3c262884b1e19 0x10b44f1819f0752)))) (q (q (q (w 0x89402a805b0f62 0x52c71e881d02ce 0x1d4c06f84670082 0x15dc0ad8ef0885b) (w 0x257c3ff8c550fd6 0x67c00880170036 0x131c02480d48fd7 0x62407f827307fa)) (q (w 0x1a9c43e8077030a 0x77a3ffc9e3173a 0x1d7e3af80951b56 0x21744758eb311c5) (w 0xea43028c550d06 0x43c19982f5033e 0x1fac3ff84c50ebe 0x3fc28281868ebf))) (q (q (w 0xe74353855f07fa 0x157e4f18675173a 0x2543b481e10739 0xc441ce4675859e) (w 0x3e408786770666 0xb3c6d586748cef 0x19dc1d487eb033e 0x157c1fb84c500f2)) (q (w 0x10b43f587b10ebe 0x1d4c06f84670082 0x48c7a2442d8b46 0x19d60e586088abf) (w 0x67c1d48f4110a5 0x67c1d48f571a46 0x10b606f8467085a 0x218442986d710bd))))))) (q (q (q (q (q (q (w 0x23b42bb8afc8cef 0x19fc54546d7918a 0x67c1d486770dae 0x1d4e157885a8cef) (w 0x23923afca2311bd 0x19dc2334769855e 0x112a06fc0df085a 0x2c043fb405180a2)) (q (w 0x11ac2d7815f0952 0xff470480d700f2 0x19bc338808105ba 0x76c4ed816f0be2) (w 0xcfc191894f0d4e 0x1fd443c8741033e 0x22a42bb887b113a 0x2bbc34288a51c02))) (q (q (w 0xf142ad85a1106a 0xe241c287ab1516 0xea430288a90716 0x37c02085a1033e) (w 0x5be0cf83a90786 0x5bc19fc2af1145 0x37c2d083a90c0a 0x1fdc0af835682df)) (q (w 0x89c0158edd06af 0x50c4f3894f0d4e 0x45c19b8333028e 0x156c2d0804102de) (w 0xc8c725416f81be 0x112e1d483c5085b 0x84c725446b833e 0xe141c483c5050a)))) (q (q (q (w 0x1f940cf83a9024e 0xea41e18a8b08d6 0x19de1d48605033e 0x19dc62a846b108d) (w 0x188a33bc3a90c0a 0x1c4c18784ed0fe6 0x16b42d784ab095e 0x200c4448a810aee)) (q (w 0xa94157819f1196 0x2a2c34283850552 0x15dc56f82af1082 0xabc46088e7033e) (w 0xea4302816f0cee 0xbcc2848ed482df 0x279c4a786a70286 0x45c311c3370666))) (q (q (w 0x37c020855b02de 0x1da42358a8a82df 0x181406f85a1114e 0x19de0b788450752) (w 0x2443d8c3a91ec5 0x45c2d088a70fd7 0x181406f86770ed2 0x31520b7c16f0752)) (q (w 0xd0c19d46778d02 0x390452d433b867e 0x168478b47ff923e 0x212e33e88a4903b) (w 0xcec41a83a91039 0x12cc420433b8b42 0xd0c5458693121a 0x20760cf83a9078a))))) (q (q (q (q (w 0xabc420867702dd 0x37c0b7833b103a 0x3b2240ec3a90c0a 0x3a2a43ec19f0752) (w 0x19f447148918aee 0x1a743d882af1516 0x1814048811706e6 0x207478a869d8752)) (q (w 0x181406f816f0676 0x23aa456c19f0752 0x2a2c33e811714da 0x207434e819f1122) (w 0x5bc1d486050676 0x11aa0b7c8ad01be 0xea43028a8b1916 0x156c7b388391c02))) (q (q (w 0xdec454433b918a 0x1a745798a8a8d3b 0xea4427883502b6 0x239a40ec5a1033e) (w 0x11ac157885b06f6 0x20b2235c3a90c0a 0x2074545846b1512 0x11ae06f816f0676)) (q (w 0xea442d815b15e5 0xc04142481d833e 0xa94154835b0782 0x1f94416895102b6) (w 0x30c440e42858752 0xa140cf83a90c0a 0x67c093846b1516 0x181406f816f0676)))) (q (q (q (w 0x156c5d542858752 0xba4585433b822e 0x2443b48f6288d7 0xa1408b833b114e) (w 0x37c2d083a90c0a 0x85441c428582de 0x168433b88348ed3 0x85610a882c8cef)) (q (w 0x1f94418834b0db1 0xdd454586811076 0xea433b821506ee 0x2da210ac769033e) (w 0x19de1d488350686 0xf041a583011869 0x20b44a8815b06b6 0x1a0441d87e51062))) (q (q (w 0x1da410a86771516 0x18142d0819f0752 0x322c3f542158752 0x1ec2180ce01022e) (w 0x16844278091022e 0xea430282150ea6 0xdec2d088a886b7 0x67c1a58c348cef)) (q (w 0xf4c1ea8e3a8697 0xf4c2c1834a87a7 0x2447b182af1196 0x45c1ad83750cee) (w 0x5bc14282150602 0xd2e1d4860501be 0x18140cf8c3110b5 0x10fc71f435b8752)))))) (q (q (q (q (q (w 0xc041a5835b02b6 0xa1410a83a90c0a 0x72206fc0df02de 0x5be1b5899d1552) (w 0x856199810f1d29 0xa161ac8bf90519 0x622180ce1d0d4d 0xe9c360434b8ff2)) (q (w 0x1a1c1adc7c306b3 0x37c3e880df0f8a 0x10fe3618c4e87a7 0x1a0c0b782f30fb9) (w 0xd644f387d10f9a 0x3b2c6ad88b68b07 0x44c08787068cef 0x37c2c187c28db3))) (q (q (w 0x160e06f83d30f8e 0x1f6c3a9c6191e39 0x1f643f085a10f9e 0x1ec63428c428ed3) (w 0x1da63e2876906b2 0x188e08b855b0c45 0x1f7c33e87ff0fb9 0x1f1c1d383590c46)) (q (w 0x1f0c2c18769022e 0x1f0c788804101be 0xe54667435981be 0x18644514583872e) (w 0xe543fd47699142 0x1fe64bf88b88fd7 0x1caa3ffc5790f81 0x1cae00a800f0032)))) (q (q (q (w 0x4d21adc0df06b5 0x2bbc2c187990af2 0x1f4c1ad89930ab6 0x1f0c1d383d30f8e) (w 0x1f7209ac35901be 0x35bc3ef86c914da 0x45c1b986230fc2 0x16b429c8c9487a7)) (q (w 0x6943ed82af0c32 0x8042c187991e1e 0x1f740718b870fb2 0x1f443f0898f0d06) (w 0x22467ad87ac903b 0x2072456c3a70785 0x37c02087c307a6 0x1f1c1ad813506b2))) (q (q (w 0x64394413581be 0x258a1acc015001e 0xf4e45d87fd1102 0x200c465888912c5) (w 0x23842bb88be903b 0xe7413c81849113 0x18441368dc4916f 0x3c443e148fd8d86)) (q (w 0x17443d4492181be 0x249e35386a50aba 0x3acc2d4c5a9148d 0x1f841bd87db142e) (w 0x24843ee80e30fb2 0x37c3e184670d06 0x24861ad813506aa 0x8ec3f08f111281))))) (q (q (q (q (w 0x24ae3e287b10fb2 0x45c4a0cca3066d 0x1f641d38f110476 0xcec49587df1ab2) (w 0xd541ad89211256 0x37e06f87c3026a 0x21c209ac9090d81 0x1114432835b8e8a)) (q (w 0x1f0e661886510de 0x37c43480df102e 0x24ae33886a49243 0x25f62d089730d81) (w 0x25fe06f89091242 0x18f430b8e891681 0x20bc09a868510e6 0x17ac43888650966))) (q (q (w 0x25fc2d1855b0d56 0x25fe06f88171986 0x11da09ac9ab0269 0x25fc09a49839556) (w 0x24244be413581be 0x21a209ac0df026a 0x11141ad497d8b2e 0xcee311833a86b7)) (q (w 0x1e92311c6550d49 0x8ec57f497f8326 0x10419d85a29367 0x17ac5db4a07826a) (w 0x1fbc1228cec9447 0x21244f3835318ce 0x15ac3d2814b02b6 0x16dc26b8af50b36)))) (q (q (q (w 0x218c43686c310e6 0x26ca1a9c8671032 0x2e1c198884905b2 0x299c56b892694cf) (w 0x15dc1a988710c32 0x10409a833b10ee 0x21bc40b87c91396 0x1b021a9c0df10d2)) (q (w 0x9246124a67935a 0x33b417a87ef08aa 0x16e457a8af7042a 0x281c4e5835314ce) (w 0x10436188190676 0x219a020c13501be 0x272c2d0833b9716 0x37c02088751242))) (q (q (w 0x1044d486c086a7 0xcec43a492181be 0x2a62020c0df0082 0x1b0c612833b887a) (w 0x212416c815b1cfe 0x21a443b8a6d0666 0x248402081170f92 0x10606f8353026a)) (q (w 0x10206fc15f0fdd 0x9ac69940419396 0x643428718826b 0xd4e61b800f002a) (w 0x1f74490c6850f89 0x7a418a8800940f 0x1a942ae8c0b176a 0x24424f4a678d56))))))))) (q (q (q (q (q (q (q (q (w 0x2edc420449f9956 0x20fa544c94f0bd6 0x2a2441b469b8d36 0x1a144228835108e) (w 0x1a6c3608ef30cfa 0xdcc50183ca8d37 0x230c048815b1c4a 0x10442e823b0fba)) (q (w 0x1a6c46e88a50c0a 0x1f740b888c29407 0x23745018ac10f72 0x1a6e020869b114a) (w 0x280e09180191d29 0x20e2544c6811b45 0x3074545c8c50d02 0x64c0ce874e9557))) (q (q (w 0x2ade1068db6956b 0x3a52567ce230fb5 0x3a3c6684aff8246 0xc4418c865c9603) (w 0x2312580cb011673 0x2d5647687bb18ca 0x50a5d5c85f11be 0x217a5e4c5290a3a)) (q (w 0x127c49c4b5596aa 0x8ac6688e0904ca 0x181465b85a3129e 0xf341e882730546) (w 0x2fc243449f8082 0x26142d14bf9818e 0x1a6c24f839f0ce2 0x1041e683d104e6)))) (q (q (q (w 0xe6c6f68b00893f 0x30be24f8d869603 0x30de42789391141 0x2c02621cd990fc1) (w 0x2a261cd8c571512 0x179c2968521028d 0x2c06114822b0446 0x32dc36183cd1512)) (q (w 0x8ec46d4a8987a2 0x33fc4604c4d90b6 0x239c4518c4f91b6 0x161c0c4814b0c86) (w 0x17ac2fc83f107e6 0x291c3b74c559dd2 0x1282632c76d0eea 0xdcc5d586810d1e))) (q (q (w 0x8e40c985ad079e 0x2f2432f44a19326 0xe7c1888319062e 0x3ba425082cb079a) (w 0x264c11c81930b5e 0x30bc5448d230d82 0x1a6c3028041093e 0x6d47748f12893f)) (q (w 0x127c250c1910362 0x48c6dd449f8082 0x211c34088ec9513 0x328e6ea88cc985f) (w 0x32a63d98e8d1199 0x168c4a7822b0609 0x278c56083cd0722 0x2a2265cc3d11a5a))))) (q (q (q (q (w 0x382413288111946 0x3ba455a85ae998f 0x27641518cc7059a 0x34b456083cd1a46) (w 0x1a6c24f8cb907a2 0x14e42994cc78082 0x15dc2f085ab0cb2 0x30bc545841718aa)) (q (w 0x168c49f81150d82 0x3ba472a86c302be 0x8e455a8aaa98ab 0xdac62a86c11326) (w 0x9ac13a8ee906de 0x331c0f183910596 0x1041e882a31972 0x104250849f0d36))) (q (q (w 0x1b0449c898c893f 0x12d460e88be8d37 0x2aae450876d0f6a 0x157e0f780190abd) (w 0x2db608b8b6d1615 0x1d5630289390ea9 0x315655a8c6b0ea1 0x2042635c1170b45)) (q (w 0x157c70482651946 0xf341398abf196e 0x328e0da83d10546 0x32e64508e4b0fb1) (w 0x331e42780910f8d 0x7c465c828b1486 0xa8c651839f137e 0x6d41e683d104e6)))) (q (q (q (w 0x290e020849f0c0a 0x1f64458819d1829 0x2b446944c159142 0x305434d86ab0a72) (w 0xcdc08b8cab18ca 0x2cfc151822b0446 0x3ba430281b107a2 0xa1611d82848d37)) (q (w 0xa14427851110a1 0x216a60ac1170d82 0x7c45048c939926 0x32ac7748c15066e) (w 0x328c60a8f629947 0x216a60accab1dd2 0x17ac49c8c37195a 0x45c09b87550d56))) (q (q (w 0xf2c1518c65079a 0x2aac6558c1506e6 0x10424f869b18aa 0x3d8c3028a431dd2) (w 0x30541b983cb0546 0x1a6c6558c551556 0x10424f86051486 0x32ac6358f628d37)) (q (w 0x204465482648eab 0xf341b983910abe 0x2b040da8abf1a5a 0x2aae60188989487) (w 0x45c45988b90f5a 0xac43b586be982b 0xac43b1420f841e 0xa2c1078c379146)))))) (q (q (q (q (q (w 0x4bc60a833703e2 0x32ac36183d11786 0x83e5608a4318aa 0xcc453389b91829) (w 0x8ac1118b87066e 0x31541c889d905a2 0x1a6c1078ac11486 0x299e0208605093e)) (q (w 0xf340978c151ec5 0x315410782a314ce 0x1a6c5608a431956 0x10424f86050d86) (w 0xdcc5c68938841f 0x39443ab4285850a 0x83e020820f093f 0x2ce234dc5c911f9))) (q (q (w 0x34ca521cef30b72 0x37b447e89290b92 0x64c3e04a678d86 0x12cc60e4b398b0a) (w 0x264c545819309e6 0x2f2432f86c10472 0xc641888317130a 0x299a279c3cd196e)) (q (w 0x1b0c2d184f31602 0xf441e68273041e 0x3252279c041158e 0x229c6e3855b0c2e) (w 0x27e445286c10d02 0x2c7c0a98e0102b6 0x213c41a87cf1146 0xf341b9820f09e6)))) (q (q (q (w 0x10456383d10546 0x1ec63d887c489e7 0x13ca580c6810ee5 0x1b02279c0410942) (w 0x1a0442f4c658d02 0x369c1824c6b905a 0x34ca651cded0d86 0x37b4361843f1b4e)) (q (w 0x32b61c883cc9953 0x34cc4668b390f65 0x38246f688111252 0x1b0c1c7839113b2) (w 0x91c7028e6e9673 0xf2c0da82d11973 0x1b0c5608b39079a 0x33862798041041e))) (q (q (w 0x2b047748c550b5d 0x33845608d231b2a 0x48a279c4f30082 0x229a34dcded0d36) (w 0xc4434d4ce18cfe 0x83c13985a31616 0x43c0e3469b89e6 0x34a619983311552)) (q (w 0x10434d84a107a1 0x22a46c487aa8943 0x270c3aa89c08d37 0xf2c15183cd036a) (w 0x128602084f30942 0x213a3aace9310a1 0x32e46514d398d36 0x1b0c2d18b0b05ca))))) (q (q (q (q (w 0x12845608b390796 0x83e02084f3041e 0x83c2d181171695 0x151c4ba420f89e6) (w 0x1a1c74744a18d82 0x13ce65b8c5719a2 0x12822a3cb1f1081 0x54c1e884a18322)) (q (w 0x1e6471783ac9673 0x328e3e987d90f8e 0x310c65181931db5 0x1f8265cc5a102a6) (w 0x285c4634ca39946 0x328c5868afd117e 0x13cc69185471972 0x54c1b98b3904e6))) (q (q (w 0x10456386050b42 0x16843cd44f3841e 0x25d4360454798aa 0x54c25083cc8f37) (w 0x2b1c2798b0d8b42 0x30ea279c20f0082 0x35bc3ef87510a82 0x290c3604b398fb6)) (q (w 0x12841e8827314ce 0x54c0208ac70b42 0x2c3410784f30b42 0x12860208ac7041e) (w 0xc12279c0411582 0x34b41e883cd04e6 0x30243d64a4393c6 0x6440da812f0eca)))) (q (q (q (w 0x290c6c34a678d86 0x12842798ac714ce 0x128610785a10082 0x1f82279c3911cbd) (w 0x2c361b987d31aba 0x30264738d5d1181 0x30e43b38d5d0ee9 0x198c29c8b0d1812)) (q (w 0xdcc11586a50d56 0x36540d88a8707a2 0x1e6e2d0879a961b 0x4bc1e8822b1969) (w 0x31543cd86c30a8e 0x151e6ca8b0d1a46 0x151c45c8f291155 0x16846ca8b0d18aa))) (q (q (w 0x2b1c10785a11b0e 0xe7a250c0410942 0xf441e581b1025e 0x26740b045478d86) (w 0x2bf47a0479b86da 0x2c365198a86958f 0x30262d08f250fa1 0x30e665180e316d5)) (q (w 0x39440c883cd13b2 0x10458685a10fa2 0x394461c4c3b841e 0x30e658685a10fa2) (w 0x302461c812f1485 0x1b0c3e88b0d1876 0x4be020820f0b42 0x278c3d48de91ab9))))))) (q (q (q (q (q (q (w 0x37b42e583fb117a 0xdcc1cd88110abe 0x2b7a61cccb7150e 0x22e44288c3b8702) (w 0x30ec4634cb58f5a 0x3ad265cc8530f5e 0x35666c4838105b2 0x1eb445c88510c96)) (q (w 0x150455e4d5b958e 0x217a6b5c7bd0f76 0x150447488ed1ab2 0x53c2b585ad09ae) (w 0x35b44554d599ad6 0x356e62a8e511ab6 0xbcc03483730c99 0x22e43d6814f0c96))) (q (q (w 0x224436040699156 0x26fc18c89271ad7 0xf441e682cb0abe 0x4bc0c8819318aa) (w 0x278c2d08e511872 0x249e10780410942 0x239c3db8c3b10b5 0x32e45638cb49b0f)) (q (w 0x30e4691812f124e 0x1042d084a11ca2 0x299c5214927841e 0x16842508c39124e) (w 0x1eb2493c041041e 0x290e72881931ec2 0x32d66b68c391ab1 0xb643608e830429)))) (q (q (q (w 0xeb46c488b10c96 0x1eb445c88510eaa 0x348c0978a43196a 0x16842508e511872) (w 0x856493820f0082 0x1ecc3b08193162d 0x20442af87fb117a 0xf446968b3f0596)) (q (w 0x4bc61c821514ce 0x83c02084a10b42 0x1a9432a8af4825f 0x2ce43e842158d86) (w 0x15dc40488608c97 0x20267af819d17d6 0x1d9c260854115a1 0x202640488c1118a))) (q (q (w 0x1d94260819d0b29 0x202445c88ab1166 0x33a416c82150c96 0xdcc11582230662) (w 0x6c45608a8707a2 0x36540f28e510b42 0xdcc09b83cc842b 0x88c55686ab066e)) (q (w 0x30243cc85470456 0x7942d087d10fc2 0x192e6ca8c5503c6 0x302c09b8b871019) (w 0x88c35586a5066e 0x20260f181e50456 0xf2c1e88a67073d 0x20260f181e51012))))) (q (q (q (q (w 0x88c19889b91ab5 0x348c0f181e50a8e 0x20243258d9518aa 0x279c03445478b42) (w 0x192c40485471ab6 0x4bc6ca82151a46 0x394402084a10b42 0x1060208757041e)) (q (w 0x1a63c881ab10e1 0x4be0cf81990f05 0x83e0cf81ab0ef1 0x856420868111c9) (w 0x12863618bbf15dd 0x151e00c8ded15fd 0x1e32325c01919a5 0x6740cc874d0596))) (q (q (w 0x20366d883329013 0x6dc4e4836d133a 0x1dda493c3cb079a 0x1e624dcc1990326) (w 0x6864dc87790342 0x9921acc8cd06b1 0x153c4534285850a 0x1f0447f49e78f0e)) (q (w 0x299e25988fe9487 0x2ab63ce8b7511c9 0x192a568c1b31dd1 0x153c42f464b917a) (w 0x2ce62a78da295ff 0x12d43b9854f0e99 0x2efe2d685af13ce 0x2fae61282711681)))) (q (q (q (w 0x302e42885a1109d 0x143433f86d71319 0x168c60486d78d82 0x153c4764c398a1a) (w 0x2bfc3c04cb58f2e 0x168452189e695ff 0x348c14080410f3a 0x2262669c5ad1487)) (q (w 0x16144544d599c02 0x16846d04d5b8f56 0x16c42d685771172 0x15dc5df4c399872) (w 0x30e43ce8cb50b42 0x368261cc2810082 0x35b62d885ad0aee 0x16bc2bb838711cd))) (q (q (w 0x36661518d6d1dd2 0x27b26d3cf291171 0x36ee2d685771dc6 0x1e443cb8d370e99) (w 0x16846d38dbb0a86 0xa040208c391b32 0x36ee77c8d589b4f 0x34442d88ad10799)) (q (w 0xf340c882810082 0x16bc1c388c095a3 0xe1e1518dbb0b62 0x35dc2f58ee9135d) (w 0xa040208f3d0a86 0x2b441c3850d0546 0xf340c881b31b4e 0x150c78c49af8796)))))) (q (q (q (q (q (w 0x2b463c587671156 0x6cc6d389af0b42 0xf340c882810082 0x2dd449149af8796) (w 0x1e4a6bbc5ad1ab6 0x14e42a187091686 0x1e3414080411aee 0x14346bb879d0a86)) (q (w 0x1eda6bbc2810082 0x32ec42d835901e6 0x348c6ac87c111ce 0x29c44554d599aee) (w 0x16843c58d2314e3 0x356614080411ab2 0x22a265ccd231971 0x392c66387ab1876))) (q (q (w 0x30ee68680af13b6 0x2b1e56385430ef1 0x2b1c60587470fa1 0x12242d08347087a) (w 0xcc40f885d71876 0x1aac353855f062a 0x16b429c8a430e82 0x356468682810082)) (q (w 0x6dc16580b90192 0xf2c0c882a3135e 0x2e61408041079a 0x14e43558c391a21) (w 0xbea4d7c2810082 0xbee2d689ed0b16 0x644166822b135e 0x2e605c83cd0796)))) (q (q (q (w 0xbec6888ef7070d 0x34921c3c2810082 0x290e1e689af8366 0x14e46888741124d) (w 0x1041c381b31486 0xf2c1e680b90502 0x2efc2bb8cb4870f 0x1046b68d991487)) (q (w 0x1f044664ac78502 0x6cc6868927113e 0xa040208387158e 0xe1e1e583cd0172) (w 0x249c2a181b305f5 0xf3445e878b1156 0x1e5c2a188b8958f 0xd1c21e8a99177f))) (q (q (w 0x133c0e58dab082a 0x57c353867907de 0x1e7417882f30296 0xbec4cc8a610a72) (w 0xf340db863b05a2 0xe1c2d08ac70796 0x298614080410172 0x249c2d68761115d)) (q (w 0x2b1c53081b31a1a 0x1041e683870b42 0xd621c3c0b90502 0x290c6b647618596) (w 0x10468885b0924f 0x10477489270502 0x1e7417d4a438502 0x2e1c36a8a430b42))))) (q (q (q (q (w 0xf2c16682230456 0xa04020838703ca 0x168a05cc7e30172 0xc6419986a70a46) (w 0xe6c65c43878622 0x2b7c45447e38172 0x1f8c6868d870f82 0x278c1c3855f0736)) (q (w 0x34921c3c0b906e6 0x1f8e14080411a22 0x1f8e3f18d0d19a5 0xa12521c0b90732) (w 0x38242e4809111fa 0x157c6678ded19a2 0xe6c3f142858502 0x2e41c38a43050a))) (q (q (w 0x1e7c6918d00850b 0x1041cc83191a46 0xa142d080b90502 0x16b456f8bbe870f) (w 0x2e41b982810082 0x278c2af839b1a46 0xe1c14285a10172 0x349436b8e9c870f)) (q (w 0x16841c38c090f3a 0x2e41408041050a 0x1ecc6908c96850b 0xe442af88110f1a) (w 0x104142838f0726 0x1e32142c0b90502 0xe64519839b0332 0xa0402082850342)))) (q (q (q (w 0xb3474b42858172 0x1f8e14282fb070f 0x226c3b38e1f1181 0x1f8c29c86ab0bd6) (w 0x2bba3f1c285070e 0x1f8c6b688fd8a72 0x1d9a3f1c285070e 0x10468888c7081e)) (q (w 0xa141c387e30502 0x2e41c987e31872 0x2b42207c285070e 0x1f8e2d082810082) (w 0xbec5df857715bd 0x168414080410fc6 0x30e436b88aa85f7 0x103c2d082fb1812))) (q (q (w 0x2e41b98393070e 0x2e1c36a42fb850a 0x103e0f282230456 0x226c69187c11181) (w 0x23f42d646d785f6 0xa1436b82fb1a1a 0x104538878a8daf 0x1a9a3f1cd230502)) (q (w 0x16b429c8bbf173e 0x1b5c2d08d230fc6 0xbec1b982810082 0x378c33b40b98172) (w 0x16bc53389e68daf 0x23f669187e38b5a 0x2e417d82810082 0x1684691879e9487)))))))) (q (q (q (q (q (q (w 0x10417d80b91486 0x6a43bc40b98502 0x6643a641a9833a 0xe1c17dc1a90ea2) (w 0xa1405c879f8342 0x226205cc2810082 0x19fc455428599c2 0x1da44544a43918a)) (q (w 0x22cc33f88e494c3 0x29c62dc885894cf 0x2a6645487690d71 0x21da05cce510171) (w 0x2e43e4812f1dae 0x3c2a563c2810082 0x2b4643488650aee 0x2b1c2a188670b42))) (q (q (w 0x1f24097878310ee 0x2e614080410172 0x21ba079c14d01e5 0x53621e844517d6) (w 0x402563cf0b10c9 0x141e0c181890a0e 0x47a550caa117d9 0x2b7e19883330416)) (q (w 0x397a5cfcc970245 0x39443604c098366 0xe6c1cc864a9873 0x6cc2c589ec9877) (w 0x348c4608c3b079a 0x32e60cc85ad0aee 0xdcc1988ca50795 0x8ec4d9835d05b2)))) (q (q (q (w 0x2bf40ad8aed1112 0x394465c8861118e 0xe1c510435d8332 0x78c0f28f3d059a) (w 0x150c1ae8199141a 0x238a1aec3b70172 0x150c0cc88a516ea 0xa1655682849443)) (q (w 0x2b7c2ed8af70031 0x278c1798b871332 0xedc05c86c51442 0xd74341850d024e) (w 0x14340cc8127050a 0x2e450642858cfe 0xa161428a21876e 0x2f9c539860b0e45))) (q (q (w 0x47c0098ae901ca 0xbcc69586c50666 0xa140f286d719ba 0xedc05c828106ba) (w 0xa1661c850d024e 0x2e3c1518e9d0795 0x22c445984b3148e 0x19821aec8b91132)) (q (w 0x188a305c3310bb6 0x177c29b45cd8b9a 0x14942f245df866e 0x22cc3ce8b748daf) (w 0xac452347239132 0x6cc7634aad8982 0xf2c16681b695bf 0x78c0f2839f079a))))) (q (q (q (q (w 0x15dc3e088b2971f 0x329645588b91132 0x62a65cc5770f81 0x334e1cd83cb04ea) (w 0xb2c06782790795 0x161c66981b699c3 0xfd40918a6319c2 0x14d42b1890307e2)) (q (w 0x36ac19b80390056 0x344201cc7210236 0xfd677485b1124e 0x249e0c689038366) (w 0x34061db80b915d9 0xcc454a85d50d55 0x175419b4d218666 0x289c35386a50a3e))) (q (q (w 0x14ba6acc6c51a42 0x1b5a6b6c6ab0ba6 0x173432d8d6d0d42 0x35642ef860b065a) (w 0x2aec5d545cd8d8a 0x56c58d45df9a46 0x177e0cc85de8daf 0xc641e58d350799)) (q (w 0x176c6cd865d03d2 0x15dc36b4abb8662 0x192c4088cd11a6b 0x35de23a80669ab3) (w 0x294135858702e6 0x1c40d983cb124e 0x72c6ac8a630736 0x2aec17481010072)))) (q (q (q (w 0x13742718e55024e 0x32942e684d10bbe 0x34041408199050a 0xe61db80b90d8a) (w 0x48c47e890314c5 0x1734093860b05d2 0x27540cc8285194a 0xedc05c86c50072)) (q (w 0x17361cd8c088073 0x240e0cc812707e9 0x6dc4ed839b1719 0x249e1408b3f1956) (w 0x2e3c29c83871e79 0xe1c47e4b8d95de 0x2e3a47ecb8d07ea 0xe25c6c2cd1d2e))) (q (q (w 0xe60cc812711fa 0x3642a4854d09b5 0x118c4d9856b0b5a 0x15dc0cc87470b2a) (w 0x56c463456b82b6 0x288401c48fd90c2 0xf341cc8db28073 0x14d25c7c5cd0366)) (q (w 0x8041984c09974e 0xbcc690860a994b 0x46c3914d218d8a 0x395c1b680e5039a) (w 0x34846cd8ded0722 0x28341798aed1bc2 0x46c0e64d2194da 0x32946904d598232)))))) (q (q (q (q (q (w 0x2e4140803905e6 0xa140cc8127076e 0x6dc1cc83ca8073 0xb460f48b3f05a2) (w 0x22a46ad80f30f55 0xf2c1518e4b109e 0x27fc1688319171e 0x17541ae86d50d4a)) (q (w 0xedc05c86c5141a 0x7c414089e31ca2 0x300c3da40f38662 0x238445088db167f) (w 0xd468080f29807 0xa140cc81270662 0x26bc16840f38072 0x1a9c29c83cd0502))) (q (q (w 0x39c17e8311062a 0xe40cc812701e6 0x26be1cd8b6081e7 0xb4479e89271671) (w 0x249e0cc81270502 0x19f46ad84b311c5 0x30e45d587e30b62 0x325c53c88d09673)) (q (w 0x2ce42a78b5496c3 0x249c5b08b8f1806 0x49c728835d0232 0xe407982850332) (w 0xcc4506803503e2 0xd7668083b70172 0x177a493c67d0ee5 0xf3468082d10366)))) (q (q (q (w 0x39c19682fd137e 0x49c14080f306ba 0x374436a40f38072 0x229425a877086bb) (w 0xcdc5fe835c8bbf 0x240c1aec3b70172 0x1eea481c03901e6 0x2ce642f88ed1b12)) (q (w 0xfdc09184c919c1 0x2a14206856307f6 0x3bc05485370a62 0x2d5619982fd0026) (w 0x356a5b0ca7911c5 0x2e3e2d685b10966 0xa2c048869b198d 0xf2c0d982a31ca2))) (q (q (w 0xccc16c8311079a 0x2292168c28105a2 0xb445aa469b94f2 0x2e419b81f10416) (w 0xd741408723076e 0x664142803901e6 0x1eb2168c903024e 0x16b43b2858515be)) (q (w 0x22c43ce88b3155a 0x326c60447239172 0xb4431a89038822 0x1c8c2db83b70172) (w 0xe4079835d1a02 0x3ce0938199050a 0x1dcc46f8aad11c9 0x8ec47042d191da))))) (q (q (w 0x2e14487435d90c2 0x1c8e2088c9b174e 0x3cc5aac1e51eb1 0xb946f040f38072) (w 0x37bc4e48bc2970b 0x2e142ea86d49757 0xcc4601caed0d8a 0x2e41408f3d1756)) (w 0x2e450689e3076e 0xc09876e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,36271648783038509220282407),(4,15089733908562725388294),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(19,515043509127709532471063355532),(28,73449364809011586260000793),(29,932345738448478343),(32,122607224692830),(40,12175328513094859710491),(52,105563317731361),(67,8929151935873978343439),(82,113261375783055),(83,117659959230615),(87,113260166905886),(92,1004403328526319663),(111,58035339130936131205513280),(113,16309379102),(121,58337533809411689642450969),(125,64383048328715367900954771),(132,1012654900665982928595003260938),(144,8781713157805590560972),(145,1026919683100868776),(151,105563317084191),(154,1026919682966642856),(166,601710797263290781109953585216),(169,117660227911766),(171,966715),(177,12483526811),(178,1076465869292830766),(183,7158183480145871257746),(184,481935193209561117),(208,10470228001),(212,10200817681),(223,20771540470983943131799324541116284994),(226,23757406307),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,107214464712872),(250,106115489857585),(251,1324087979945549830),(255,8412557571358731853959),(262,819750800968704134),(263,10201079841),(266,136351656632432),(270,15973810371),(274,111612913737874),(281,9150404794861318561808),(284,1116992773615968284),(286,10994736881380184383498),(297,837765199746654346),(298,1053937981860438154),(299,1053944578930204810),(300,516126),(303,9135377725378476221837874714749569226125850320910),(306,1053941280395296874),(322,58337422728123032258469913),(339,117653516066849),(359,515041091202301341315915432076),(360,1117021360112992303),(361,105564995960976),(362,1098997069220085824),(366,122406174417886809864421391),(369,36272091640008663909163026),(380,837769598330101906),(381,10201727009),(382,1089973376486105234),(383,1089973376620322962),(384,9187451442787652133043),(386,8412557569709464420508),(387,133055269232695),(389,4612100385331395076128),(391,20771621605574722358532351492748804162),(400,292766964282286097),(413,111608819572762),(415,927784408554283055),(419,936862535504150670),(421,4787193422950786419182440184782988),(425,73148424621736776397291639),(427,510087820219908679208912601166),(428,98967590600816),(429,7084031659497677651982),(430,1053944575707963435),(436,68725382578206),(449,1121515062055010352),(451,106114214764689),(464,8781582520427289559175),(465,292766414929133593),(469,562982392705753130),(470,4612167936026263920666),(471,516155),(472,102266258841655),(489,27203930336646697224339496),(492,23757471843),(500,14794739153262386675778),(506,9150512885655724081184),(513,1468216364308684806),(514,1468220762355195910),(516,486447589735653418),(517,7674777890850203615367),(519,1121499123834822825),(521,968391031765778567),(524,963883583378350214),(531,100617059377302),(534,35968457975834282608156703),(535,4503229787093603780879239726940304),(539,133606435135689),(540,1116998272918487102),(543,8670987650768647307402),(545,819705165866516512),(549,294653608033182348305372545055),(550,12175328519691929477130),(555,128656686547147),(556,113263389532298),(557,130305953980587),(558,128656552321162),(559,128656686538890),(563,117660630597718),(565,1094492919233421465),(566,292764765259030545),(568,118209782268057),(571,1071985919098724522),(578,15906209933),(581,3948026620171965292614),(590,8670969628123868012742),(591,12953436223),(592,9187523508080687636649),(605,842268248611438731),(607,73450139590326017630290058),(609,8412526040113757683728),(613,14027440272),(614,134702725243019),(615,14295900304),(621,282280555275775397087943393298),(626,117661972979858),(627,133055135768722),(628,133055269986450),(633,869297544030847121),(635,914289554805448751),(640,136355885498585),(643,465519862336850895076083253388),(645,73752592532275843088703636),(648,35969011513278228691419150),(649,136355079921832),(652,133602945179814),(674,1053967119656853683),(675,8966144558197707735208),(681,1121514519010926745),(683,9187505488733838868674),(687,1026921332435419304),(692,9187505488181733982347),(693,1393951761447932811629170279159286425253568537),(703,15052993575241854238749),(705,851283145185796126),(708,1810588),(709,508958440845213713),(712,47834124779545),(713,7919493182),(714,562999986569347103),(715,517963990832963606),(717,562999986703556637),(718,71939425199808280782037158),(724,4612194984015394373665),(730,999917329071677587),(731,16242262243),(733,136355885326525),(742,106114483200145),(751,1089984369185931345),(758,1010195646232350740450671951938),(759,1621361843598065704),(763,1121530462131003561),(764,136355079848104),(768,486447588594638895),(769,999913480378261639),(770,95663820357678),(772,7158160957197448724614),(773,1094506115184910514),(777,7896048723000072126550),(785,1121529913449144499),(786,2515288693821595332952751874785324),(787,10470252679),(788,15906717900),(789,15906717868),(790,15906472108),(797,99517682008208),(805,98967590600794),(806,601692660903777071975251804186),(821,13724918087124272185396),(822,13724936103172250435636),(826,873798942822842502),(827,136355683942519),(828,134706416484532),(829,136355885252788),(836,15053083661530871545910),(840,4464648056323024035920),(842,4612231004565807792185),(843,299615645129814349365647900704),(844,966718),(845,8929151939725423657022),(846,927784408554381371),(854,12214837311),(855,1089956880120168541),(861,535990485312413728),(863,1026923531660001430),(867,14351864145614343323654),(868,563016481593065532),(869,950361788171845811),(870,14315123789751604543522),(871,15089887040847405711394),(872,837720113527865376),(873,1121529360203260073),(874,136905439903924),(875,414381199000559647),(876,824242854582894622),(877,3350797),(878,3350805),(879,14499591230488700059682),(880,14647165183078376472610),(881,14794739135668052885538),(882,14499591248083033849922),(883,14757935756351518720054),(884,8781582527024694870155),(885,3186983),(887,3186987),(889,3350827),(891,3350833),(892,282280554095039643588122443794),(893,16711065689),(894,2434136757675242939008448914014232),(895,14967029839),(898,3350845),(899,80273610948638),(900,136905506881717),(901,3187043),(902,14647165200672710262850),(903,3187015),(904,14942313105852063088706),(905,15052993570294320398402),(906,3318087),(908,1089951383434608754),(909,262473514573395310948597170186),(912,12483518599),(913,74962330112219655282811087),(914,2434136767347830231678982132613144),(916,80273610948720),(917,8412526040113757782044),(919,12886081569),(925,1116972981198831736),(927,297140974714950986839901093940),(928,16711983320),(929,1053922586415644778),(930,62127709175822),(931,414381198463688735),(932,966686),(933,48383813476369),(937,4612194984014454988847),(938,7896044218846057586715),(939,12953436206),(943,9150639005139001606187),(944,7121253957702868148336),(948,1053955570891857998),(957,684627416971264024),(958,128100688592944),(962,13282196227152662601768),(966,810742502202212376),(973,846779546229506194),(974,136353804386393),(975,106114214723617),(979,66498483964537087903039633),(980,1099011914909532372),(984,129204831051806),(992,62128581632032),(993,8634004073578532175919),(1009,9150512885652368621600),(1011,102816552321087),(1013,64684505060910222651138134),(1015,864771402066083904),(1017,3948026620722459328591),(1019,927821796849270862),(1020,117659959001207),(1021,963869287847886934),(1023,508956790973792285),(1024,8633923006042299809964),(1026,562985691509030944),(1028,58337312421501896340283423),(1030,824256598813925514),(1032,98967590600828),(1033,8966176069101918019757),(1034,4612167953620597465117),(1036,12282175623),(1038,33853022344527157685223464),(1041,1071984268556034183),(1042,9150679564477307355334),(1044,999917878961709191),(1045,116009685147786),(1061,1089984367642468430),(1086,544971293066715167),(1090,3948026620172099510298),(1091,4746529559774594979481672800354320),(1092,15704342621),(1096,1089988768037789724),(1110,292766964349526048),(1115,4462605538907061055616509398958228),(1143,13429788191944845393964),(1144,864786795630829615),(1145,43985767317574),(1146,117657945710681),(1147,1026942225639678146),(1148,2287612463763440263185),(1149,2398355983548618637329),(1150,102262903136283),(1151,136349643309145),(1152,783720353071489158),(1153,74962182484221670584869014),(1154,133606435258566),(1155,8412692696941886718105),(1156,105565331505215),(1157,48383880593439),(1158,48383880863775),(1159,9150657042630745587910),(1160,8781623074816718921863),(1161,1026940026280878283),(1162,4827778053430401524721642693476494),(1163,8412670175645416308881),(1164,4787213233618450788608549353701516),(1165,1058448728514674830),(1166,100617059246215),(1167,1094478076094898346),(1168,100063545024542),(1169,10469900381),(1170,1058439924568932382),(1171,1116971880411979792),(1172,1071985919098454186),(1173,136905507012789),(1174,12886392895),(1175,9150679564477307453650),(1176,106114617516192),(1177,136351656632407),(1178,136353804632183),(1179,95),(1180,3947882487389555646478),(1181,1818799),(1182,133605831188693),(1183,8965991420966902775942),(1184,6752183905009883537450),(1185,1062978716488294539),(1186,8818543585112127496342),(1187,999917878961823894),(1188,4611978786491987329056),(1189,562985691509096479),(1190,1071984269831102639),(1191,136904768675993),(1192,292766964349403167),(1193,963850593868234838),(1194,292766965087731744),(1195,50582903848991),(1196,127556637876399),(1197,129758144315562),(1198,707150362641645626),(1199,80273610948732),(1200,869296994744795292),(1201,2028448957264014187371642338213922),(1202,118211460325578),(1203,1071957328440713386),(1204,14899863727),(1205,73446855650995546530209823),(1206,136353804157047),(1207,1117005969500332110),(1208,39549157744366023161490262293113553030),(1209,963875885588340800),(1210,117659958960158),(1211,819735405792378934),(1212,8781442908839042203787),(1213,869298093920985248),(1214,7084067686645966045206),(1215,864776894657339423),(1216,100617260753046),(1217,4929214864178786508055403566620806),(1218,136905573982361),(1219,1121529912374952103),(1220,8412584596255769239727),(1221,14315123807345938333762),(1222,1117010367815278650),(1223,136353804115998),(1224,136347428249630),(1225,136351656632350),(1226,8228094636420488282251),(1227,50582836740126),(1228,106115422896301),(1229,16309330098),(1230,103366643826827),(1231,133605831123122),(1232,8781708627814328426662),(1233,122060220686486),(1234,7516913696),(1235,1062978718233223343),(1236,1117025761380720704),(1237,1116998272918937664),(1238,1089988770453708864),(1239,8412584596254762442891),(1240,133606502391978),(1241,32342123261368361407602719),(1242,133606435078322),(1243,8781650096414483144846),(1244,85772107784223),(1245,837765749368012863),(1246,589326561757607511420547760262),(1247,103916131229862),(1248,102266259095598),(1249,12483674175),(1250,8191291231261269811339),(1251,85766269542459),(1252,68915893003520062491336849),(1253,12886327359),(1254,15973507238),(1255,292764765326147615),(1256,783706608773414975),(1257,116560246309013),(1258,16309330130),(1259,8781492448984833335435),(1260,106115557187614),(1261,216198623187427342),(1262,968389382498336903),(1263,8781519474430888452238),(1264,869297544702107818),(1265,2040037),(1266,102816619348115),(1267,1117005967486820430),(1268,4612194984015730270287),(1269,133055471313042),(1270,9664438288),(1271,15906513068),(1272,1067415239395770385),(1273,4611978786491785805853),(1274,544971293200973849),(1275,4464643554371254550553),(1276,517946946456313882),(1277,6494024117452704669832),(1278,563012083009732650),(1279,118209782366355),(1280,563013732679901276),(1281,73450656274817509529845928),(1282,62129655111697),(1283,133053121749022),(1284,3947882487389488463886),(1285,8633918497494601515146),(1286,1818831),(1287,133603213631663),(1288,102816283836477),(1289,5436465182),(1290,54407565543407564495143048),(1291,563012083009683516),(1292,4612194984015260246045),(1293,71939720181062681064751242),(1294,292759816852725777),(1295,1116998270905163831),(1296,932351238019465263),(1297,1049407440238239823),(1298,71939757079054428111249543),(1299,134704335896755),(1300,1071985919098314891),(1301,130300517449788),(1302,1071985919098216587),(1303,4464404833902042415136),(1304,508963937866604561),(1305,869298643206905886),(1306,864757652734271518),(1307,851214418393317418),(1308,1071960626908471438),(1309,932341341543014539),(1310,851216067862069280),(1311,95667175825457),(1312,837769598330101899),(1313,136353804116058),(1314,684615868742893592),(1315,563012083009585200),(1316,118211393175694),(1317,1026942225639629000),(1318,864790646137094288),(1319,995398333932773533),(1320,136903694622889),(1321,1058442130840731787),(1322,563012083009781840),(1323,2398355982998929932313),(1324,8597209675625951494338),(1325,1094477526070509718),(1326,15772401839),(1327,1094477526070542490),(1328,128656685768782),(1329,12953428128),(1330,134698563764284),(1331,136353804116080),(1332,977398780709625990),(1333,71939277553793147855814795),(1334,133603213631638),(1335,118761685901459),(1336,1094499516503900218),(1337,1094498968359362743),(1338,100617461874835),(1339,4612095881731566354463),(1340,66528171769918),(1341,7919591486),(1342,130855911104678),(1343,134156727967954),(1344,123617277192009961460531234),(1345,563012083009732682),(1346,109412682498185),(1347,106115489833113),(1348,9150679560625795203240),(1349,136351656632410),(1350,3948017612972643049501),(1351,481939042305957930),(1352,68915929865478613935382674),(1353,134702725243050),(1354,14564352151),(1355,118211594543254),(1356,1053955568677011516),(1357,589326561757607511420547948688),(1358,1099011914909311159),(1359,50583642456138),(1360,9187573048223659794598),(1361,62129655578703),(1362,1117026313418997970),(1363,71939314388726255191449766),(1364,12282380423),(1365,64685131970953110781952029),(1366,563012083009314833),(1367,423381800648318990),(1368,423381800648433681),(1369,119302380970016),(1370,85771570913311),(1371,74962182484199677600530566),(1372,1053910488633172043),(1373,5030639292805145949395664390914205),(1374,563001636575445024),(1375,106114214789265),(1376,106115422724249),(1377,563001636373659677),(1378,5903647236803349586055),(1379,927847082529128480),(1380,15772401871),(1381,292768064666525721),(1382,562985691509096473),(1383,79168125919262),(1384,927847084743720992),(1385,999917878962176135),(1386,423388948413816857),(1387,134698563895388),(1388,13356163207),(1389,62129655373872),(1390,1094478076094898330),(1391,7896075760540889260118),(1392,119303320600608),(1393,1094473127419174958),(1394,950311204596441162),(1395,508958441114107983),(1396,14161469587),(1397,1071980970021011591),(1398,1925342),(1399,16711876777),(1400,128100688822351),(1401,294649376682155756706991439898),(1402,1121527164267061417),(1403,1121529913046130869),(1404,68725584314442),(1405,698109625463693394),(1406,232760536037201896823593369631),(1407,1116994972370542650),(1408,1116971880411488272),(1409,1121529911972389045),(1410,614085362801592058547415859383),(1411,8191327264457945694343),(1412,64877293453343),(1413,118209782366361),(1414,869287097596583966),(1415,423388948413538329),(1416,360331405596811281),(1417,3468402267055859392541),(1418,96768768688270),(1419,68725584363552),(1420,8966180598542350532802),(1421,50583642456090),(1422,118761685926095),(1423,51682885484599),(1424,9150679551831715512498),(1425,1121529911972421813),(1426,1053937981860438159),(1427,88516995022936),(1428,9150148073741452017694),(1429,999917328870326407),(1430,963883580156223566),(1431,106115422748829),(1432,563013731270271005),(1433,134702456807590),(1434,71938244396500788295458962),(1435,297137347420983308888509530152),(1436,9150422815860588953631),(1437,1121515062860415036),(1438,563013732679901244),(1439,70727916394618887042883616),(1440,133606502392010),(1441,63228227543102),(1442,100061799997494),(1443,999917328870269063),(1444,8597155608787634299030),(1445,12282306710),(1446,563016481593196636),(1447,614090198984548920523178533064),(1448,999917878961135687),(1449,8929224049554385174726),(1450,133053390708905),(1451,18777373889420711876228171802628988962),(1452,1121527164267323593),(1453,100617059385486),(1454,8191327264457341984921),(1455,1761487),(1456,1089937637794103358),(1457,8191322758108935299207),(1458,6694002338150520328914122431856711),(1459,297137347420929252496962289698),(1460,292768064666533919),(1461,1089922792709144606),(1462,65289927314005407328051336),(1463,508955141706342425),(1464,118211392790675),(1465,130857051955366),(1466,508958440845598752),(1467,136355885252797),(1468,999917878961684615),(1469,846779546028187787),(1470,1058449279075721355),(1471,8191327264454456033427),(1472,130857655886011),(1473,869297544433631403),(1474,8633945524040772264110),(1475,133603213631654),(1476,3948026620171965292558),(1477,66526762426430),(1478,869296994006532241),(1479,7600761182038920986656),(1480,1099011912359174291),(1481,8781695138456325701800),(1482,16712106073),(1483,1026938926433222798),(1484,136904365957321),(1485,999917878961954951),(1486,9187505488733100589209),(1487,810746350761476216),(1488,1053925882802675799),(1489,8597182656227613008022),(1490,9187478466586318659737),(1491,9150657042630745727174),(1492,842273746773524627),(1493,68915893003520062491263121),(1494,68725584298016),(1495,136903694917813),(1496,842273747780214938),(1497,7969754636150751019153),(1498,134706416484541),(1499,563012083009781839),(1500,53199119357155448965939336),(1501,842270998732841130),(1502,977398780709626007),(1503,117657945735257),(1504,64682844520639827467165744),(1505,106115422879917),(1506,1121529913650372809),(1507,127558517186767),(1508,8228216246803560079508),(1509,1089954680358510679),(1510,56825896815999337094086801),(1511,508957339655839761),(1512,648567827518971919),(1513,71939277558301698439864459),(1514,123616834470152191827386402),(1515,1121527164266995881),(1516,819750800968704143),(1517,97314363244648),(1518,106115489833105),(1519,8966117537701804040339),(1520,1121529913046393045),(1521,851282596369686674),(1522,133604757094517),(1523,1094477525197996179),(1524,1099011913835520147),(1525,1094505567106973869),(1526,16712106153),(1527,15973671119),(1528,114904870944799),(1529,846779546028163211),(1530,8781492450084345192587),(1531,73449401725068866288173190),(1532,71334740848004539675189385),(1533,134706416558269),(1534,15638184103),(1535,1071953480082833547),(1536,136355079987377),(1537,616567287767429728236576555175),(1538,111611974123661),(1539,62129386938416),(1540,41377130189830969446862347409063010336),(1541,1004404977257005114),(1542,16308322334),(1543,136904768463029),(1544,1058470170803429546),(1545,770149624362426382),(1546,62266431921130044836724768),(1547,7084391996402779259034),(1548,1116992773347090489),(1549,299615645129814349365647892512),(1550,423388398120861725),(1551,1058448728716075162),(1552,873792346357121158),(1553,563016479981961241),(1554,1094505567106973866),(1555,4827792908710577778856812633768074),(1556,71939498950755776856178823),(1557,7651278878),(1558,4169256928723025002513),(1559,136351656673399),(1560,4169256928723025125408),(1561,9187505488733570433170),(1562,122105197422654854925770786),(1563,927820693310414895),(1564,7919616047),(1565,869298643206905946),(1566,50033282228250),(1567,133605831155925),(1568,8781442908838572466311),(1569,10469998625),(1570,71939277553795349765021835),(1571,119311374639250),(1572,1071984269831037097),(1573,589330189051575192122328989834),(1574,1053944574902657067),(1575,1053911039798272026),(1576,106115020095645),(1577,1094478076094660755),(1578,10470162465),(1579,7121294492848293650486),(1580,8117414157133615882380),(1581,70427603630808318149271692),(1582,7637771781922016583734),(1583,1121529913046163637),(1584,96768768688297),(1585,103366643761299),(1586,66526762221623),(1587,68915671624569631903293594),(1588,3948026620722459303962),(1589,1116994974384054330),(1590,563008783467905054),(1591,486447590205251631),(1592,869298093920854161),(1593,752135225852944398),(1594,508963937799643153),(1595,67103352950434546278785162),(1596,864795044317896860),(1597,873796744135131270),(1598,8966135548799832473746),(1599,563013732276863021),(1600,9187577552375190749378),(1601,4612194960923368357905),(1602,12282355862),(1603,71938244391981243870298246),(1604,8781668101465398689926),(1605,49482385727535),(1606,124259244040358),(1607,8338896709048270700678),(1608,5755676919061979529248),(1609,837748699420827695),(1610,1121515062055239728),(1611,1876088),(1612,4169256924873861890073),(1613,15369691343),(1614,1071984269093101734),(1615,8781708649255543324826),(1616,130857051480199),(1617,1053944577855447070),(1618,12282380457),(1619,1121530463943221474),(1620,71032620078056829302931594),(1621,113259361722383),(1622,106115422855328),(1623,1094505567106998442),(1624,864759853837975584),(1625,4169256927622640959519),(1626,136349643407449),(1627,106115020071065),(1628,563012081935835168),(1629,102265051283483),(1630,117659958960218),(1631,62871226962395530910769183),(1632,7600923311626445979695),(1633,927847080649941007),(1634,8929021365024385925136),(1635,927843781712404495),(1636,71939498851661743459262606),(1637,564559297937638673671957897362),(1638,589330187833995492820373520522),(1639,98967590600734),(1640,837768498281513018),(1641,8117436682278578372756),(1642,4612194984015327404061),(1643,71939498793112749145948328),(1644,105565398556735),(1645,508965587872505870),(1646,136905439477929),(1647,100061799694365),(1649,12483739711),(1650,71938244450550581296488618),(1651,71938244450550581296488621),(1652,1089973376687440038),(1653,4612194984014454849553),(1654,864790096045736000),(1655,824256600088977543),(1656,133606435029194),(1657,563016481592803357),(1658,563012083009675324),(1659,864749957629435968),(1660,423388947809566737),(1661,102816283992218),(1662,8781668110263102259334),(1663,563008783400951834),(1664,1058452027585839151),(1665,1094505567106941094),(1666,1094505567107219622),(1667,121510397894802),(1668,71937949244090909535092874),(1669,13825089553),(1670,10469744731),(1671,8781501455634198216843),(1672,136349643128921),(1673,837755298839748666),(1674,846779546028318867),(1675,508942495779250208),(1676,968374537145409671),(1677,68725584314394),(1678,129208187142310),(1679,846779545893945483),(1681,1278045),(1682,85768215920672),(1683,999912930287337614),(1684,873798944970449034),(1685,133603213631623),(1686,106115422920864),(1687,8412557571358731862166),(1688,7195099482442733838508),(1689,1026919682631098536),(1690,562999986703786015),(1691,4612194976868434444305),(1692,7600896313666168045599),(1693,1103503417291497651),(1694,6457018031068129869854),(1695,124801818386474),(1696,62128313196576),(1697,1053911039865626654),(1698,67103352950441142543122578),(1699,1071970522580246663),(1700,1071980967940710535),(1701,8781442908838773792903),(1702,589315982623528591052822945822),(1703,788210208870621214),(1704,842270998262898835),(1705,130307765969102),(1706,1071953480082710663),(1707,1004399485672153223),(1708,1022435325195247754),(1710,68727262109756),(1711,563001636373930013),(1712,1067475718978773158),(1713,589330187723269991831885406374),(1714,65289410570967669760229521),(1715,9003105586046356045980),(1716,1116992769454751774),(1717,8929187987763895975964),(1718,9187555031078586212562),(1719,761886),(1720,1071984816164249742),(1721,102816619479187),(1722,846779546430816403),(1723,66800715464475091397607563),(1724,71939461899624601726845095),(1725,136904567341208),(1726,58639839069350577686372486),(1727,423388398657724445),(1728,113261912137782),(1729,7121262966551994310710),(1730,4612167936026263937053),(1732,562982392370028573),(1733,292764215570333721),(1734,927841582420713487),(1735,465520163276605819374251794461),(1736,292768064599359517),(1737,119311374590104),(1738,106114214731921),(1739,64877293592638),(1741,1117026313418735794),(1742,18112759891526742782501747786997104674),(1743,1049400840886288401),(1744,113259362353233),(1745,1116991675178483832),(1746,103916131229846),(1748,130857656164558),(1749,12282093703),(1750,12282380463),(1751,1094498966211616915),(1752,85772310077578),(1754,71938244396500787288752267),(1755,1117023564639568038),(1756,7158160950600714502278),(1758,508965588744921118),(1759,4612231017211802509372),(1760,869291496716894349),(1761,4612194984015260254237),(1762,71939794188743396533059756),(1764,1099011915781652647),(1765,1049431082355728518),(1766,932341339932188702),(1767,100617462005907),(1769,846779545692528779),(1770,563012083009577008),(1771,869287097797943326),(1772,127555631177799),(1773,1121527162387898534),(1774,846779546229465235),(1775,9039931519648602062987),(1777,133603213631657),(1779,563012083009781808),(1782,124806650757288),(1783,8412557571359201657000),(1784,564559297457987292910505246854),(1785,106115422871725),(1786,8929151952371149840465),(1787,133049028092016),(1788,128656686153840),(1789,869298093920968871),(1790,7121285486199667286183),(1791,7600621570451344588830),(1793,106115489980585),(1795,102816283967549),(1796,927840490828922958),(1797,8670843516337842946223),(1798,88518270091343),(1799,1044953322795352199),(1800,1491007),(1802,16711819465),(1803,8781474434036232470663),(1804,846779546565165203),(1805,968374535332282392),(1806,1103498469489172659),(1808,1071985919098495146),(1810,32989308600346),(1811,85765866643483),(1812,481917598943272974),(1814,3948017612972643278879),(1815,85768014356507),(1816,579418204780306353283685335054),(1817,265738769448386574),(1819,1089970077414260850),(1820,32341053336695239856087057),(1821,355825057190371342),(1823,32989308665882),(1825,2398355985748178755609),(1827,7932973744041330139274),(1828,1103488573884522677),(1829,355810761995763743),(1831,532543),(1832,516143),(1833,869298093920878737),(1834,16644989123),(1836,1099011913835569335),(1837,8191327264458147258515),(1838,1076485117055426698),(1840,1067475719515660461),(1841,8744693534779314937998),(1843,14942425704639981224002),(1845,4612194984014589165601),(1846,15053106169082238533698),(1847,1071985917487882413),(1848,100616455266439),(1849,837770148085809267),(1850,1071980970021085319),(1851,9150657041527811129486),(1854,914281307998478367),(1856,1058470721364090935),(1858,8781708621766947094667),(1859,8781582520977380950155),(1863,7919616059),(1864,1121529913650045097),(1866,1094498968627724434),(1867,106114684526737),(1869,1071963376224436399),(1871,68916594056362102688456841),(1873,9002857884217955819673),(1874,589330187723269991831885389990),(1875,24179697096512638378147847),(1876,1103485825038254236),(1877,133056477839526),(1878,4169256927623446265873),(1879,1117010365533356064),(1880,963883577538953297),(1881,4612194960923368480800),(1883,64684283546847403920375894),(1885,66497856761726133561598092),(1886,37783101309053013278023727),(1887,32989308665898),(1888,136353804632126),(1889,8929061901823508865193),(1890,8781708622316568699019),(1893,136355683164247),(1894,16643981405),(1896,977381183086575648),(1902,134702188167317),(1903,8781492448434943303822),(1904,8781654582419776725127),(1906,68915671624569631903293579),(1908,13825605713),(1909,1004420376393031823),(1914,563012083009323025),(1917,1049431081818857606),(1920,8781474434036165386382),(1922,1121529913113510099),(1923,7600761188634916823101),(1924,119311374639259),(1934,508966136822898735),(1941,2287671011108687552526),(1942,102260823253050),(1947,15369650290),(1950,927820694384476192),(1951,927820694384508960),(1955,85769423691837),(1956,85772310036623),(1957,85769423413275),(1958,8412557569709464420506),(1959,1089933788161105952),(1960,7600409874877357883424),(1961,2914864813214439620639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178234dc69b114d 0x2d844724ce18b8e 0x3024728869b16ea 0x28340cc803901e6) (w 0xcc234dc3b70172 0x23925b0c9e31756 0x229a5bac8e30cfa 0x2e3c5ba484b9096)) (q (w 0xb341e583930d82 0x33745068e511e7a 0x1a6c0f283b70172 0x1a6e0cc803901e6) (w 0xa8c5968bc11165 0x37bc27d8bc31ada 0x2e145b083310cf2 0x278c14086c51806))) (q (q (w 0xedc05c8aed0d4e 0x2cb629c86ab0bd6 0x32d43e085771a21 0x2cb447289e716c3) (w 0x3cc01c8199024e 0xa16142869b0a9e 0xa124f3c4110a69 0xa161db80b9141a)) (q (w 0x9444b289ef12b5 0x229c64685b708aa 0x239408d8c7b16c2 0x1afc198879d1126) (w 0x78c29c820115de 0x1a6c2a7828503ce 0x664093803901e6 0x7bc0078df08073)))) (q (q (q (w 0x251c19b40f3802a 0x1a6e1ee8914850b 0x245620886351492 0x16b24f7cd1310a5) (w 0x1f82596c0391ade 0xe1c519436986d2 0x2e345194b61879a 0x1d4401c8127079a)) (q (w 0x2cb40c881a10352 0x1f3a5e0c039024e 0x300e01c8997932e 0x190a604c1b316c1) (w 0x16143cc8c09159e 0x12cc2f587e11806 0x153c3ef86ab0fb6 0xe43e78bc10a72))) (q (q (w 0x6a460487509783 0xe40938bc10342 0x39461041a99442 0x27641b6836b0666) (w 0x27663e682f31a56 0x198c3f08d6f0d65 0x1f7c35387db0c32 0x1f6459685390a9e)) (q (w 0x1f841db80b915da 0x2cbc0d040398072 0x49c01c81911443 0x363c3bb40398352) (w 0xf3416581b30f1a 0xe643c641a98796 0x6a46c287770b9a 0x1e3c3c88aad0e9a))))) (q (q (q (q (w 0xe472887810f2e 0x236c71c876e8353 0x1db2596ce5110b6 0x36143a74bc18b16) (w 0x1dd2601c58b0eb6 0x2f04604cc030b16 0xf3415181b5165a 0xd625e0ca870796)) (q (w 0x1eda610ccb70736 0x236c6108cbb075a 0x99265ac8e710b6 0x1ed265dccb70736) (w 0x2b0e4708cbb1586 0x157a689c0190c11 0x1a92690ccb70736 0x19c44df8bfd97fa))) (q (q (w 0x20c15889389ab7 0x6d460188610eea 0x356c1cf827307a2 0x2f0465a8ac31a42) (w 0x394457689e30352 0x29a20d4c3b70172 0x179449cc0370a4a 0xcc43528655141a)) (q (w 0x80457785f3066e 0x2ad4690874c94d3 0x300e0c883cd033a 0x35b63c683990341) (w 0x35b46908d5b073d 0x6441e683d104e6 0x6a46adca6913c6 0xe41db80b914d2)))) (q (q (q (w 0x1d340d987768353 0xf343c88aad1b0a 0x1e2a534caed0f1e 0x361e01c8797157a) (w 0xa8c5068b8f1659 0x2a1c1e683cb036a 0x2cb61db80b915da 0xe6c61d8abd1021)) (q (w 0x361c5968d25196e 0x8ec51b8a68957b 0x39443c087970f1e 0x80419882d915da) (w 0xb345068f3c946f 0x2cb41cf81b107a2 0x2af40f281e3146e 0x28de1db80b90072))) (q (q (w 0x9cc3a68b8d1ad9 0x29a60c883cd07a2 0x2ad43b58cb70985 0x39ac52344c3833a) (w 0x32ec61088110ed7 0x9cc1518373196e 0x2ad60c883cd07a2 0x1eec2358b8b0f59)) (q (w 0x3a3a55ece51073e 0x1d6c08b87650cfe 0x804166833705a2 0x9cc5348abd156a) (w 0x64c0ce83cd07a2 0x6a401c8a370322 0x6a61db80b915da 0x29a60d889af0791)))))) (q (q (q (q (q (w 0x2ad646f8d850f75 0x368a34dc69b094d 0x2a1c1cd8e3714f2 0x31443c64abd996e) (w 0x1ddc2e681b3165b 0x1e3c5568d850e9a 0x2e2e3c087970f22 0x2e3e4f18d21150d)) (q (w 0xe7c4df831917f9 0x30240da83d10596 0x2e45e08ac3196a 0x34045c58b8f076e) (w 0x2b0e0d48b550072 0xa8c64a855b1ad5 0xf443db87b50c32 0x2b0c0c881931886))) (q (q (w 0x2d546808b8b171e 0x2b0e72880390352 0xdcc15185a90d91 0x1edc3dd87b50f72) (w 0x64c62183cd07a2 0x2b0c55e8a370322 0xe47288d011716 0x1dca0d4c1a916aa)) (q (w 0x1dc22d4c8e50b16 0x16a433e8b750b16 0x29d60878a74946f 0x45c4818f531095) (w 0x45c21749038cee 0x2b0e16c8d38885f 0x22e43aa83ad10a1 0x1d562a088b10f5a)))) (q (q (q (w 0x18ee31d83190795 0xf441e682731d51 0xc4c0a24bc1836a 0x274a5fec2fd0096) (w 0x2c2c298814309fa 0x14445614c09822e 0x32ac7748c390662 0x2e43628a0d0baa)) (q (w 0x2e2c5c786ab076e 0x34040d4853915de 0xedc05c80391ab6 0x1d9455688b89587) (w 0xa12610c8b31162 0x2b0c6104285822e 0x34045778b8b050a 0x2e40d485390072))) (q (q (w 0xb2c1cf4285876e 0xa140da83d1079a 0x2bbc5c58b8f0e12 0xe468081a90a72) (w 0x276c2888c36850b 0x30846558ee90d82 0x175c2a984cf1536 0x33a433c81f10baa)) (q (w 0xedc05c8c030c76 0x1aac35389e30502 0x6a429c8aef1716 0xa1472880391a02) (w 0x1a9c5c58b8f1782 0x6a429c803915de 0x2ab43a642859a02 0x154e3cb87910f1e))))) (q (q (q (q (w 0x10340d8804b16d9 0x14d426e8201085e 0x45c5cd8531066e 0xb442a085531842) (w 0x2e345c5442f8a72 0x6a46808285085e 0x17561db80b90072 0x1864360868f0d69)) (q (w 0x99440883591b46 0x2a1c1e88373059a 0x18ee2e681b5196e 0x1d544768ab510bd) (w 0x6d431d868f9812 0xedc05c842f0baa 0x6a429c80391ca2 0x2ff2217c2851a02))) (q (q (w 0x14d4298840d01de 0x308408b8b0b1736 0x14e416885530a82 0x29e43c940ef96aa) (w 0x154e728879505a3 0x6d43478b551579 0xa1421780ef0aa6 0x2e40d485391a02)) (q (w 0x3be01c8e51076e 0xb343ed8ef50ea1 0x2a1c1e88a330546 0x1f8401c87790362) (w 0x6a607780e30fb2 0x1e642c2838118d9 0x1f8407187d90352 0x2c320d4c0ef0f8e)))) (q (q (q (w 0x6a401c877916aa 0x156c5d2428581de 0x10bc5a187d0885f 0xe0459487dd1ca2) (w 0x1f7414287990b0a 0x1de41db80b90352 0x3bc3e387e10072 0x6a6166872a81df)) (q (w 0x1442142c5791185 0x238c45280910966 0x3bd43a645118d06 0xf341e581b30546) (w 0x2bb43c787910726 0x1e5c1db80b901de 0x1bec35945538072 0x154c3bb85850b5a))) (q (q (w 0x2bb43c787910c32 0xe43cb83b70172 0x20aa2a9c0390f2a 0x26645c2860b002a) (w 0xccc5768c970d8a 0x17565c3820105e6 0x144445c8aab1165 0x10bc0778ac11122)) (q (w 0x2e450683b70172 0x2512288cc39076e 0xa8c2d489030a72 0x78c5e181f11756) (w 0x45c58586bf066e 0x16dc64b8e510cee 0xedc05c80ef15da 0x175472885110d82))))))) (q (q (q (q (q (q (w 0xedc05c80ef0aa6 0x2cbc4dc45118502 0x103c39545538322 0xf341e8838f0722) (w 0x1eea2d4cac113c6 0x64c2a985a91582 0x144607785110322 0xbcc3628ca51575)) (q (w 0xb46345828105a2 0x2e144cc8ca50f19 0x28043c8455385e6 0x16142a987930cca) (w 0x2bb43c782d10eee 0x39441db80b90502 0xe43cb851101de 0x2e142ed8d9a85a3))) (q (q (w 0x2bb41798b870d8a 0x2eac29c8a368aa7 0x1afc19b81e3128e 0x19dc4688c151616) (w 0x154c560867d0cfe 0x1b0450682810d16 0x3bc28882d11ca2 0x178a288c3b70172)) (q (w 0x1eca2d4c2010456 0x1ecc39545d58b0a 0x17562ea86c88c17 0xb442888ac118a9) (w 0xe440d4463b81de 0x1ecc1e683d1071e 0x64431d81931582 0x6a607782d10a22)))) (q (q (q (w 0x1f4433e842f0fbd 0xedc05c8b6b0d82 0x1de44ec87dd1ca2 0xe60d480ef0072) (w 0x3be3c885431165 0x22c20d4ca171181 0x150c42842d19742 0x150c3d6442f8f02)) (q (w 0x11f473145118eee 0x132314c62b0c52 0x10d606580d1086a 0x372a043c0870ee1) (w 0x9f4242463b845a 0x1062c68040890b 0x23c22c6ce5115c5 0x18bc612468f8502))) (q (q (w 0x12ee0af84ba8df7 0x1d82395c62f17d5 0x2b7c2334755859a 0xd7e1d7835e8ec3) (w 0x25323c0c9bb1385 0x1664245478d8c6e 0x1ece2e58dde8917 0x3b821d0c6390741)) (q (w 0x17cc25048f18d86 0x240e0738ddc8943 0x390a4a2c67f13ed 0x18dc74d4947874a) (w 0x26e62c78d36929b 0x23ea4ddc6c3154d 0x202409748fb874e 0x24562d089149013))))) (q (q (q (q (w 0x35e24ecc5bf16cd 0x170431249f78c6e 0x28de2c78d7e8c4b 0x1e121d2c3a5145d) (w 0x167c3604785839e 0x28be2c78c1c8b3f 0x25aa391c5a10e45 0x70412f458f8b1e)) (q (w 0x25ae3198a2484bf 0x26ca2ccc59918d1 0xebc6c849b3875e 0xea61d48b68944b) (w 0x28ba2cfc3b50b3d 0x37dc4a24a2f8326 0x25163c888e51166 0x30f254dc2711a65))) (q (q (w 0x19fc3b94aa782a2 0x9ac12a4aab8eca 0x2aee1588cea956b 0x1db255ec3df0cb5) (w 0x2b0e11d8c4d0562 0x344a56fc3991b45 0x7bc5cf800f002a 0x278c345838f081e)) (q (w 0x9ec494440f84e6 0x7e431989a095c7 0x2c3617881ca9343 0x2ca610386371b6d) (w 0x3392428c54110a1 0x2d0e319824d1702 0x25325b3cb390fbd 0x2da61038637139a)))) (q (q (q (w 0x17145b5c9890799 0x18425b6c2c51652 0x25a44274b8b8c66 0xb141608ade92d3) (w 0x25ea56fc3d1079a 0x2ffc666497b8736 0x2db41038637079e 0x2e3626089ec96db)) (q (w 0x3b0a5c7c0391381 0x18d43914b9b83ca 0x2e8601c87568e47 0x18dc4e685a91299) (w 0x16dc5d082071652 0x18dc2a94ba195da 0x24ec5d08b8f0d8a 0x2e3e49e8aa48aa7))) (q (q (w 0x1be4376800303ed 0x31ba001c1c30dbe 0x84400185bd0b82 0x389414682610606) (w 0x56c11d8e291366 0x70e6b1829a8007 0x1662108c85110bd 0xebc001415182a2)) (q (w 0xa2dec0910607 0xbc44ff40038122 0x214616683c88df3 0x47c00d80e51af9) (w 0xcc4147836a9743 0x332a5e0cdef1757 0xcc44a682f105ca 0x250c42c4beb840e)))))) (q (q (q (q (q (w 0x27fe17a89fe9287 0x21ca5fec0931d09 0x83c3e44c038b2e 0x5e40674c09825e) (w 0xd444a5417981a6 0x30760368eba982b 0x37a610c19f0fb5 0x1f240c987a502ba)) (q (w 0xdb417881c881bf 0x45c75b4c2586de 0x115431884a2986f 0x6bc09f4c69812a) (w 0x25fc3e44c6f81f2 0x329616c835e92ff 0x2ea265ac639094d 0x6bc0c14ba98232))) (q (q (w 0x6940cf87989977 0x67c383497f92fe 0x21940cf87ce999b 0x340666687ee99d7) (w 0x21bc434888510c9 0x37c0ae8ccc910b 0x12406640df92fe 0x344e2598956999b)) (q (w 0x1f7a5fec63317f9 0x14240c54d25833e 0x34e64fa87789a6f 0x2f4a6adc1bb0281) (w 0x2c5c4754bd380ca 0x35ae0fc829a9ac7 0x38925f9cbf31849 0x3ac6d7437986f2)))) (q (q (q (w 0x1f642cc87ce9adb 0x35fe0cf8cec9af3 0x37e4bf815f01bd 0x21b26c3c93d0b0d) (w 0x163a6c7c7d7033e 0x18d45754d9186f6 0xe2c3d14aeb8416 0x46c19b4d9986f6)) (q (w 0x104c27389dc9b47 0x196419a4413801a 0x25e400a4335991a 0x18ac24349799992) (w 0xf7c1ed852e93bb 0x36be402884e9b4f 0x2e9a6d9c2af0515 0xf6c4874ba799c2))) (q (q (w 0x7346464ce187d6 0x36ee2088a6f18ee 0x258a6e3c2af0c7d 0x381c35a461d8c3a) (w 0x186456b46b58462 0xf7c00d8c7c92c7 0xd044a44ad787c2 0x372e340883e9293)) (q (w 0x1e8250fca1f105d 0xeb6423883f075a 0x23844548599118d 0x21bc0a888649ba3) (w 0x54642488690f4a 0x14d20d4c1a9117d 0x21da6eec033005e 0x1e94434886f1432))))) (q (q (q (q (w 0x16643da4a1990e2 0x216454687a28f6b 0x1f1c6efc853109e 0x379664187c89bc3) (w 0x1fca6f4c4d10dad 0x20143e447f3926e 0xd0e1a1894a9bd7 0x21a24a5c19f10dd)) (q (w 0xdec54c4df1833e 0x319446f4a9990ca 0x16ba632c937107e 0x38b43ed45af926e) (w 0xdec0cf8c6c9bef 0x31b43a387c898db 0x37c43e94c6d888a 0x38064a587d89be3))) (q (q (w 0xe944764c6d98da 0x381e1578e289c0b 0x2b82589c9371625 0x24dc2d64ae1926e) (w 0x21a41bd81a89c27 0x2a6654c88a89c3f 0x31b670f8c6d1c25 0x23026e5cdcb11bd)) (q (w 0x67c3e04e239bee 0xfc41f985869c4b 0x33e649b8cf89c57 0x21ba71ac9ab1b2d) (w 0x1a541d44e399c5a 0x361a1d4c9370b5a 0x1a5658c85b90902 0x2e3a572cae50a61)))) (q (q (q (w 0x16643b64b198b66 0x264c7168dca9b0f 0x186425986909c7b 0x36443ec87db0fbe) (w 0x15c40ab8a9918da 0x18643488c6c9c83 0x21c443a886f0966 0x15c40ab8e4110ca)) (q (w 0xfd2348c5711c3e 0x2db40c881b30362 0x24dc4b780391382 0x1acc3468bb698db) (w 0xd546368e230c32 0x1a343a387de8d1b 0x1a361aa8c6d088a 0x6cc720ccf90ed9))) (q (q (w 0xe44e08b6d0322 0x55c6368e3d0d1a 0x1a441aa85710b12 0x38345b6468d926e) (w 0x164c54580391382 0x1a44346889b1182 0x24dc1aa83af0ae2 0x10944ec468d8d2a)) (q (w 0x291c2d58bb70436 0x2194438886f0966 0xdec1be837f0fda 0x285c711421b926e) (w 0x21bc71287d886fb 0x86c54c837d11b6 0x1a3434585710d2a 0xdf62b88b3a8437)))))))) (q (q (q (q (q (q (q (w 0x1a4635185cf0cb5 0x1fb63ed8ebd0fb1 0x382455685cd0ec5 0x1f0254cc8a31142) (w 0x6743e04b3b8332 0x236c13285cd0eda 0x19c454c87ed1c5a 0x15c449d89c10d4e)) (q (w 0x24dc2c48aef06aa 0x2db63b486b29533 0x3cfa636cd430fb5 0x350e49b81910366) (w 0x333c4bd87ed1381 0x9923f6c93706aa 0xbec7204e0d8b32 0x17344bd80411c5a))) (q (q (w 0x350c3f6815b1c1a 0x1a9c331867116da 0x2bbc2c486951532 0x1fb6346821b0ae2) (w 0x1ed61c087b50f55 0x26e645189b90ec5 0xdf2528ca5107a1 0x1a343f6886906f6)) (q (w 0x12cc0fa8a4686fb 0x1f040c88aef1876 0xdf42b88695117e 0x230444d85890d1a) (w 0x32dc40841f58fda 0x1a362e6837d9b2a 0x1f840ad86951ba1 0x15c40fa87ed918e)))) (q (q (q (w 0x219456a878683eb 0x30242d64a99926e 0x1b025b6c53915ab 0x86c2a98c3b92de) (w 0x55a706c937075e 0x86c2a98e0d1c7a 0x164a706c9370ae2 0x154c706889b1516)) (q (w 0x383649b821b075e 0x15c43c38b0f0f9d 0x15aa711c9370a72 0x1e4446d87db1196) (w 0x27045738937075e 0x24dc1aa86451276 0x14e42b8850d1c46 0x2c3c3e9456b8ab6))) (q (q (w 0x156c2b58b0f8f16 0x7d429c85711c1a 0x12cc460456b926e 0x6643ed4e0d9136) (w 0x1a542b54e258f22 0x25ec4988dec8ad7 0x86c71ec1b1196e 0x16242b18aa50082)) (q (w 0x13fc2b58e2b0a3a 0x37dc46d421b83ea 0x2c3a27fc93715ce 0x388c27f89370ae2) (w 0x86c2ad85710a72 0x1fb20fac69503ea 0x8e20fac1f50ae2 0x85210dc2150ffe))))) (q (q (q (q (w 0x24dc3f144ff8f82 0x31f407386608ac7 0x5c43d2456b8a62 0x149c2f047e390de) (w 0x1b0c2e285c713aa 0x3e408881408fdb 0x275650987ce8fff 0x14ca509c0931a01)) (q (w 0x13fc36046918d22 0x1b0611d8a8e89ff 0xfb61f683ef0b0d 0x3c1c45441f583ea) (w 0x21844f4885a95cf 0x1f1a587c84f10b2 0xe9c618459b8b36 0x14bc2ec8b8e9bef))) (q (q (w 0x21842cd87a2971f 0x20543e4459b90a6 0xbb411f81229c47 0x390e72d8d449c83) (w 0x35a25fbcb7b17ed 0x24dc5584d69926e 0x391649b8c3a9563 0x372a726ccf90ea1)) (q (w 0x8cc5588b09088a 0x24b421c8e451c9a 0xfd649b83f48467 0x2c261b78e4106d9) (w 0x197a620c2091881 0x2ffc1b081c909c6 0x361a720c1fd18c2 0x24fc5054d8799f2)))) (q (q (q (w 0x24dc4e58c3a9caf 0x2b9649b8ae49877 0x396e105811b14b5 0x2b74030815d0391) (w 0x67c3e34e5f923e 0x264c6cb4e639092 0x2c644f44e65833e 0x218442d87f309a2)) (q (w 0x2c662b8884f10b2 0x304e3478cab1825 0x396c54e85bb1cbd 0x39164968e449cd3) (w 0x35c42fc4e6b941e 0x8242998e0f005e 0x73273cc637082e 0x2dec5fb8e7b82ba))) (q (q (w 0x8c45478c649cff 0x39fc73c865906d6 0x8ca632c5b3125a 0x310472042338e5e) (w 0x16ec5448233058e 0x15c46328395072e 0x39ac3f68a0f0c6e 0x3102632cb191276)) (q (w 0x18dc1048e0f1802 0x2a241638e409803 0x39fc1ca83970b76 0x1fb431b8c651802) (w 0x2c64507893b0466 0x2d3c5524c018ae2 0x24ec3f68c01127a 0x9ac0134b4f8c6e)))))) (q (q (q (q (q (w 0x3974723823303c6 0xdb41b5815f02e6 0xb3c1194c018ae2 0xe5c0bd8371164a) (w 0x11ec2418c0102ee 0x13e432c85350b0e 0x15c43628b8f0bb2 0x162458c8e2b169e)) (q (w 0x39942d6417b83ea 0x5ec29c8c3b1c6a 0x38ac5a785711212 0x5ee49b81f50b12) (w 0x5ec36285db170d 0x1a620bdc1f51632 0x30243e08233842a 0xb3e4e580411876))) (q (q (w 0x3964100852914b5 0xe541cb85bb1512 0x5ec1678e5b1cbe 0x38ac5a785710b8a) (w 0x5ee0fa85891632 0x30ec71a8e6509fd 0x5ec73489371212 0x15c458c8e2b169e)) (q (w 0x291a0bdc58903ea 0x2a0c1ec872d17aa 0x111450b84b3070a 0x2154430884910b6) (w 0xb3e3f4884f10b2 0x17cc150823f1bd9 0x82429985e7005e 0x37b21ecc637082e)))) (q (q (q (w 0xf6473f839715de 0x1da42ff43d99646 0xf6227fc8a91142 0x1cbc6c343d99e0a) (w 0x9fc161814b0b5b 0x17cc6f68b09047e 0x171473f82091c1e 0x18dc0fe8dda8b77)) (q (w 0xe5c2dd8a988e5b 0x120c591872d1bda 0x155c28e85210902 0x24ec1ec85390ab6) (w 0x15c432282cf0b8a 0x105c10485e887b3 0x7241b545bb8c6e 0x2fdc52dc93f02ba))) (q (q (w 0x18dc5eb4a8396f6 0x2a0c0bb83971e9a 0x317c2c383f90b76 0x15c416783d9127a) (w 0x16240bd81f50c8a 0x14bc2ec86c4859f 0x1e1c0d58c9887b3 0x6ae43288a3106a)) (q (w 0x57c2eccb270a0d 0x2a6649b8539039a 0x2c6654c815d18a5 0x3c72592c15f1cf5) (w 0x15c458c4b2798da 0x155c241855b1646 0x3342d64b198b8a 0x17642b8814b02e6))))) (q (q (q (q (w 0x242401486050356 0x105c72d8b470a6e 0x23dc2418b19001a 0xf6429c855b0aae) (w 0x16cc58785c51646 0x7d42c4817b059e 0x1e3a1ecc9370ae2 0x2bea2d6c8db1676)) (q (w 0xdb42ecc9370ae2 0x2c3c1ec84d10cb2 0x1a421ecc1f50b66 0x196432a80571532) (w 0xdbc0e6811d05da 0x397c5928c5306da 0x120c0668c128d23 0x161c527836b08f6))) (q (q (w 0xbc35385050caa 0x2c3c20b85330052 0x272c30281f50b66 0x35e2014cf05126e) (w 0xa2241c5990b5a 0xf64020869116da 0x5ec16785b3161e 0x24dc2b881f50b12)) (q (w 0x156c49b8ad48053 0x37b457783d98a72 0x2c3c0148397072a 0x15c40fa85890b66) (w 0x1d4c4e0402982f6 0x2164430884910b6 0x1fda282c937109e 0x296a2d6c15f02ba)))) (q (q (q (w 0x195c353469182be 0x9145778d328ea7 0x1a441b6836f127e 0x24262828c5f07f2) (w 0x13442ec875306d9 0x2426282890915a6 0xe5c62f85691cad 0x31dc2f985e48ad3)) (q (w 0x15a40058417001e 0xfe44848177072e 0x522b4c50518be 0x1a4472b49098976) (w 0x195c2ec8a0a949f 0x1a9c01a853309a2 0x176628284170bd2 0x176472b8177149d))) (q (q (w 0x15a436184a11212 0xf642828c5f07f2 0xb3c014893d0b0e 0x16240fa857102f6) (w 0x82457885e68053 0x5ee31b8a83082e 0x18640bd83730351 0x207a0bdc8c1117e)) (q (w 0x230430c817b1e3a 0x231c4298869117e 0x7d42b880291136 0x2ac43ad40298b12) (w 0x285c1b987c718e2 0x331c3a2417b888a 0x11140bd8757109e 0x213c42c886110b6))))))) (q (q (q (q (q (q (w 0x2c240b983cc82f7 0xe4c49d8e030fda 0x6a64dc88a882e7 0x15c1768d430a0d) (w 0x293c1b78c5306da 0xb3e56083930d22 0x1e1c0cc8bdd0351 0x6a656083930f9e)) (q (w 0xdba1ecc5711a85 0xf3c241814b156a 0xb3c00581a907b2 0x5cc56083930ae2) (w 0x1f4a0b9c57102f6 0x2304560878b1676 0xa40b9889b10a6 0xa62c481f50ae2))) (q (q (w 0x1a620b9c7f310b1 0x1a54014417b9c22 0x6a60ce8cf88053 0x7d63d28a8d10dd) (w 0x2aca167cbff127d 0x6943db43d98966 0xfe60cf87c4834b 0xb3616682cb0609)) (q (w 0x21a2241c4451561 0x18448f41f583ea 0xfb4014450595ba 0x1a0434288e88053) (w 0x210c33e884487db 0x4640e4456987da 0x16c219cc3391a32 0x24dc2b645b1926e)))) (q (q (q (w 0x16ae49b85aa8adb 0x145a28dc9370a35 0x24dc2b74517926e 0x145649b85148adf) (w 0x12322ecc9370d2d 0x24dc247448d926e 0x124649b8490891f 0x29e22c5c9370b15)) (q (w 0x24dc58f4691926e 0x181649b86048d2b 0x38c234bc9371abd 0x24dc4e0481f926e) (w 0x193649b864c927b 0x2e24dcc93715f9 0x24dc01c40b9926e 0x270649b8b888073))) (q (q (w 0x30e2505c937155d 0x24dc2a94a4f926e 0x221649b88848aa7 0x34ba49bc9371835) (w 0x1ecc3534a5b884e 0x1aac1158bfe94f3 0x29e63618a7903f2 0xcb40e5802f0541)) (q (w 0xbc70b4a8d85e2 0x1b0c68789949533 0x2ace1f08abc955f 0xc445cf839105f1) (w 0x15ec5894abd8796 0x2bc621e8a9e95ab 0x276257dc99d03c1 0x2bf6321864104ce))))) (q (q (q (q (w 0x47430184a912ad 0x16845038a6f0a6a 0x29be18f83070822 0x29bc29c8a371185) (w 0x2292537c31f140e 0x281c3dc8a6f1a26 0x64418f81b3036a 0x17ec68e88dc94df)) (q (w 0xa2432085eb03e2 0x2c4e5af8306961f 0x2c662d08ddd1b75 0xa8c15783d110e5) (w 0x2d1e18c8352963f 0x345a5a7c3ff091d 0x28c2216c2af085a 0x28c658987711bea))) (q (q (w 0x6d42598b1f0c85 0x17ac58988a51462 0xc1c2ad88e30d56 0xb045a34b1f87da) (w 0xc7c57783d1079a 0xfb4183855b0d4e 0x1ee451788c2968f 0x6d40d88df5140e)) (q (w 0x238c58f8605168e 0x2c4c18f86bd11a2 0x2bce35e8af2963f 0x229446185771e9d) (w 0x1b40c24b479626 0x2d1e5a388ea96bf 0x2d1e5a3819f140d 0x2c7e18f8b1f10e6)))) (q (q (q (w 0x2db62a4854d0e25 0x2d1a5c4c6bd0789 0x2c4c2644b47863e 0x33146208434971f) (w 0x1dc404080910c0a 0x1c7438b8b6497af 0x15dc2a6870d0dca 0x12343e085b10afa)) (q (w 0x2d960cc8bb7091e 0x1abe0d986af14dd 0x1814357863717ad 0x118423f8b650122) (w 0x385435585eb171e 0x1af444688cf0952 0x1e4c58988a50d0e 0x1dc450388e3163e))) (q (q (w 0x21cc18f83ed15de 0x1aaa230c8eb168e 0x2ed41e44a6f98b6 0x37041a98baf0d4e) (w 0x2bbc58f88d114de 0xe0a537c31f07da 0x12cc1f68a6f0546 0x1dc458988a511c6)) (q (w 0x23ac23086af10e6 0x1dc45a3887311c6 0x118429c8b6e88c3 0x2c7c3c98b13114a) (w 0x118618f8a0711c6 0x2c405682b700d5 0x1c5c20280010046 0x119438986e50db6)))))) (q (q (q (q (q (w 0x1f040b485490a9a 0x223446781b70b62 0xade25b80ab0f26 0x1ee44bd8c5106a5) (w 0x1cb415b87c1050a 0x123434383ed11a2 0x1e4c0ca848f07fe 0x118425b8085163e)) (q (w 0x281c5a3887311c6 0xa1658988a5063e 0xac45188b0f1c95 0x12341ff8285104e) (w 0x2ac04284b7091e 0x229435e88e308c2 0x2ae18f8a071626 0xa8c142c94d0c09))) (q (q (w 0xa8c1588284856f 0xf0c6fb82b6850b 0x1454269844c856f 0x1c4c31f853d0bf6) (w 0x124425884ad0bde 0x7dc0008401091e 0x1b3438f87350dd6 0xc24144825d0d9e)) (q (w 0x392c4a889cf0426 0xd4e1578091021a 0x99c10983090df9 0x18fc14583c3078a) (w 0xd3436743ed855e 0x113659986a68803 0x118642e880511d5 0xa2a232c4fb09cd)))) (q (q (q (w 0x32140f88827010e 0x210c35e82bb066e 0x3212043c7710156 0x25425244ad822e) (w 0x2444db88a48963 0xabc43944d38102 0x14f605588430072 0x17ee06780770371)) (q (w 0x223c35e82850705 0x2ac42188e30982 0x11bc1108b36850b 0x190432180b10b5e) (w 0x1dc2110c4c1033a 0x93c2db4285850a 0xcc40898c7b19fa 0x18dc1038b5b190a))) (q (q (w 0x223c45280910c0a 0xe0e05588430d7a 0x33a2357c57711d5 0x2d6c12586cd889a) (w 0x128c1a380410bae 0x2a7a251c6ab0c6a 0x18f430c86210e36 0x2bc425184a911d6)) (q (w 0x238c46786ab0bd6 0x1c64357804f0912 0x230c05588430076 0x2f2c29d82850a1e) (w 0xee29c853f1d96 0x1ee45438abf1a41 0x6440cf819310e6 0x13e055884311a2))))) (q (q (q (q (w 0xe41e889890c09 0x1182251c1b5079a 0xa8c16182c71bde 0x223c103894d0662) (w 0x2ac42184a310e6 0x2bf2230c8d10d7a 0x85c00383090972 0x14f44ed83ed1a2e)) (q (w 0x223c15b8461104e 0x13c4718807119e 0x2ac42184a310e6 0xe0a003c8d10d7a) (w 0xa1400380810076 0x14fc33f87dd0a72 0x2f2c286853b0a86 0x11bc320403b9d96))) (q (q (w 0x262c027c4b90b5e 0x1c04680890d8e 0x35c403888d119e 0x21cc0cf88e30a7a) (w 0x43c64288270072 0x882003c0ab1086 0x14f400387710106 0xec0878c85104e)) (q (w 0x2f2c2a1853b11c6 0x2234467867f0a7e 0x1e3ee80ab1086 0x1544393804f07d1) (w 0x1c44688cf024e 0x210c01c8873033e 0xee34587dd0156 0x2262d0811b160d)))) (q (q (q (w 0xd340ed82671929 0x345c6fb87110692 0x201c44688cf009e 0x2ac421803910e6) (w 0x67c29c803b0f26 0x2ac421803910e6 0x1044f3403b8fba 0x12cc3c988a5022e)) (q (w 0xec47489370a9e 0x1c45a85390d7a 0xe4439819f0502 0xee3ee80ab1086) (w 0x16ba10bc091091d 0x238a110c4ab0aea 0x11c43c9403b8076 0x22d447482070a9e))) (q (q (w 0xa160558843000e 0xd340278d9d0c81 0x67c4e789510692 0x81c5f586cc8707) (w 0xe4302888f11a2 0x2ac42188730d7a 0xf340c8858a87db 0x23444a68cc51312)) (q (w 0x1af401c8605111e 0x14e4055884310e6 0xa143a543ed87da 0xe4302894d198a) (w 0x1684452888f0d7a 0x210c43985530fba 0xa161f686770156 0x238a1f6c5771c59))))))))) (q (q (q (q (q (q (q (q (w 0x46438c4285850a 0x11be259890c88c3 0x2532238c4730991 0x128e0558843111e) (w 0x22d40038d631185 0x210c5ad80651492 0xa143ee819f0156 0x46c2304551813a)) (q (w 0x18345f8834688c3 0x105454c85e90b6e 0x81c1988c7b1b56 0x154423088b5000e) (w 0x2ac421888f0c72 0x118614287dd033e 0x25642f58c0711c5 0x81c1988c7b006e))) (q (q (w 0xa8c0558843111e 0x154623088a50946 0x2d6c04985df1219 0x81c67e85b7049e) (w 0x210c45a80070c6e 0x2c14287dd0156 0x15242a683828bbf 0x223446784b308de)) (q (w 0x1f7425182a3100e 0x45c3c988a5050a 0x210c23085510bbe 0x210c64288e30156) (w 0x41c00443838156 0x1f7460489ce88c3 0xedc0558843022e 0x67c3ee446f850a)))) (q (q (q (w 0x154629e88e28947 0x13ac2d8854d0075 0x131447183fd0a7a 0x17a430685b689d7) (w 0x12a42d845df868e 0x2c009811e8c43 0x1b3625182848d5f 0xb7420184d50a29)) (q (w 0x23604687150e22 0x8ec4618a370719 0x18fc14386b111de 0x1e140ed821f0426) (w 0x23438187330e72 0x19fc403888d119e 0x12f470981051a82 0x1f7400385b10972))) (q (q (w 0x14f41e183c50612 0x1b3435e8383104e 0x8ec1c6408d850a 0x18fc733857f11de) (w 0x76c36787010e6e 0x97437186e113b2 0x2344ed82890426 0x12e41e283c30612)) (q (w 0x233c2d88e13097a 0xa1435e8807111a 0x1f74003867f0d9a 0x238c1c188270a7a) (w 0x131c275408d916a 0x1b3444788d10952 0x210c04681170f26 0x209c04888a50156))))) (q (q (q (q (w 0xea143c7dd0706 0xe0c413854d0a92 0xa1c31a84d28077 0x209c04888a50b42) (w 0xa1e04687dd0706 0x4b6096830d1869 0x1b3470985731185 0x76c795895085bb)) (q (w 0x100e1a4834d186a 0x100c237812d0781 0x209c1428807119e 0x23408b87930706) (w 0x41414380ab1086 0x4b635e87dd0d9a 0x4b438884bd11c5 0x16c4709846905ba))) (q (q (w 0x4b6366888d119e 0x1e4c09685510075 0x2ac421808d022e 0x97a046c383104e) (w 0x233c2c584c10076 0x84c190830911f2 0xa1423682ad13b6 0x209c04687710106)) (q (w 0x1af43ee86cd0706 0x9744a0408391c6 0x209c05588430d7a 0x34a046c0830706) (w 0xffc10b412d8bf6 0xec3c980410a6a 0x1c45a85390106 0xee3ee8383104e)))) (q (q (q (w 0x22d412fc5a113cd 0x162c29c8007800e 0xa1e3b888e30106 0x238c1438083010d) (w 0x15cc7094087850a 0x23aa143c6cf0e26 0x10463488dd0c32 0x233c143834d0f26)) (q (w 0x238c1428807111a 0x87c4ec42878706 0x230c143863f05bb 0xccc10582f10e32) (w 0x201c184808d066e 0xe0c413853d0106 0x12e425e84a9010e 0x238c2d884b3114a))) (q (q (w 0xa1468b80ab1086 0x21e4718383104e 0x21c42e837b11d5 0x238c1428df7050a) (w 0x2e22043c383104e 0x1274483879306a2 0x1684208825f0b6e 0x12a425988a50e46)) (q (w 0x21c34585b10cee 0x20c142888f11a2 0xe0c41388e30a7a 0x14f4259803a810f) (w 0x21c1c1882711c6 0xec00388a48077 0x128c04180870a72 0xee34c8007850a)))))) (q (q (q (q (q (w 0x614041c8f70291 0x50447b80d4810f 0x2ae061818c811b 0x3520a0c0131b69) (w 0xa1e03c8185027a 0x38ea201c3a70d31 0xe2c6fb446d8122 0x1cb424d829e88df)) (q (w 0xa3c2ef449d83fa 0x63c442428f8522 0x63e35e851b0912 0x21ca251c0850f91) (w 0x71a263c4d11cb2 0x218c4e582050df2 0x134e1d78849125a 0x21bc4d38e6114b5))) (q (q (w 0x1356436843d088a 0x34540ef82050741 0x13ae11f84bb072e 0x2124431886d14b6) (w 0x145649689cb075e 0xebc424824b09a5 0x33cc43b453d9396 0xe5443a88730f4a)) (q (w 0x14a43538e5906e6 0x296c549836b0a46 0x7e46768def0a7a 0x272c1d7884910da) (w 0x162c438453d925a 0x24c43a875d0a9e 0x1fbc3c18c0914f2 0xa840178523022e)))) (q (q (q (w 0x1b0c4e5886d14b6 0x2124496853d1752 0x368c0e44551875e 0x14f45d485510496) (w 0x272c1d7884910c6 0x1354558453d925a 0x1fbc04b811b0eba 0x1f245d48aaf0542)) (q (w 0x168443286c3125a 0x21244e5853d047e 0x24c76f4551875e 0x134c558875d0aff) (w 0x1f241d7884909aa 0x2194361892d1396 0x134e2a8853d0b42 0x4641968bf503bd))) (q (q (w 0x14f42a8820509a6 0x272c1d7884910c6 0xdc2269c6c3125a 0x8fc2758bf51b62) (w 0x396460144d58d86 0x1e0c5d085430632 0x814433882b1a52 0xcb426a8ced020a)) (q (w 0x212443484d30b46 0x272c0fc8863075e 0x131c61e44eb925a 0x131e1d788490b2e) (w 0x131c29c854105a9 0x3b941b887a50296 0x1354275824b0f66 0x218c4368105065a))))) (q (q (q (q (w 0x168c43383af1092 0x272c0fc886909a6 0x2f3c3ae42d5925a 0x27452d8edf10e2) (w 0x272c1d7884910da 0x1e942bc86c3125a 0x27940e344c78a2a 0x218c10282d5098e)) (q (w 0x24b44e583af1092 0xb5643484d30b46 0x131e1d0809d0395 0x1e0c26b85430a2d) (w 0x31ec179891d10e6 0xebc42486bd10c6 0x134c433892d1396 0xcdc4348331020a))) (q (q (w 0x168c16a86e9125a 0xebc424886909a6 0x354216ac6c31396 0x2a6408f44d385e2) (w 0x21c425b875c89ab 0x111443789a1058e 0xebc4248491091e 0x2532275c92d1396)) (q (w 0x14564318dd90456 0x13ac040891b031d 0x219c26b87c90a2a 0x272c0fc8b8710e6) (w 0x63e1d78849125a 0x1fba275cc4b1969 0x92c275809f1ae6 0x2194728816505aa)))) (q (q (q (w 0x24b44e581f9031e 0xcba275c3af1092 0x28ec3f782f109a6 0x24b44e581f90742) (w 0x13ac28ac3af1092 0x13ae1ff818f10ca 0xbc419781050a35 0x135c35e809f0fde)) (q (w 0x92c4968b8710e6 0xcbe1d788491396 0x13ac1978d710f19 0x59428a824d0b6e) (w 0x2e1c728818f10ca 0x212449689cb03f2 0x63e4348867075e 0x1d72197c4b7091d))) (q (q (w 0x24c15189a713e2 0x7e448d89a100be 0x92c4388a3b10ca 0x24b44e583af1092) (w 0xb5616a86c489af 0x12dc275ccf70919 0xb1c3ae80850a2b 0x21c451d88650f92)) (q (w 0x272c1d788490496 0x24c28a875c8a7b 0x21bc29e82990102 0x28ec432887109ae) (w 0xcdc08d87ef0496 0x21240fc818f0df2 0x63e49689cb075e 0x1e941b98dc310e1))))))) (q (q (q (q (q (q (w 0x21b46338bf310ee 0x92c005892d10c6 0x135e4e583af1092 0x57c3d28e2310ed) (w 0x21a41d7884909ae 0x3b1415044d7831e 0x92c1968def0536 0x16c5ad45158c66)) (q (w 0x135c437851506e2 0x92c0c7892d10da 0x32144e583af1092 0x19320c7c92d1396) (w 0x336449644d78af6 0x154608d87ee8a7b 0x16dc2efc6370bd1 0x212401780371236))) (q (q (w 0x14f46dc89cb075e 0xebc4248863141e 0x63e0c7892d1396 0x24b40c7853d066d) (w 0x63c0b282d4831f 0x280443841659ca2 0xb5657086a6831f 0x25c229ec4450add)) (q (w 0x1dca2fdc015001e 0x306450f46b1874a 0x1ba64fc882e8d9b 0x21fa375c0850919) (w 0x56c2b746fd9b4e 0x1c0e72781648e03 0x362a38ac0811435 0x7e44dd471b832e)))) (q (q (q (w 0x1b0c664829e8e3f 0x185c4d887688e4f 0x1cde3618cae8e6b 0x22a43b486b509fd) (w 0x1ce638186988d6b 0x1dc618c83110cbd 0x37cc7018bc10795 0x7e45ff80a28f0b)) (q (w 0xe3c3c2479393be 0x20543d647b383da 0x1f761c98c708f73 0x1aaa403c20912d5) (w 0x34a413c337177a 0x1eb242ec0970086 0x1d863b087d10326 0x22363b081911a59))) (q (q (w 0x13cc4468abf0ff5 0x219a3b0c1910ec2 0x1f42153c761054e 0xa9e1538765033a) (w 0x6123b0c3970fd5 0x1e452c47eb81f2 0xc72117c0cb045e 0x34544a9488d8ce2)) (q (w 0x27bc6ef488f8126 0x228c70388a0914b 0x2a2a45ac84f10ca 0x1a1c41f48cf8436) (w 0x3b40f048d19162 0x186445c48dd9646 0x10452b878891d3 0x112c44c86350d8a))))) (q (q (q (q (w 0xa0441b86bd054e 0x15dc45c48eb8fa2 0x92c20a81c891df 0x2c241b78c530e5a) (w 0x1fe429c8696925b 0x105430986ab0f5a 0x181449a872d0be6 0x24de0a986bd11d6)) (q (w 0x1d944a0c4c10b5d 0x8fc68a8b350586 0x134459189370ff6 0x52c31b82a71636) (w 0x1af44758605125a 0x22bc49a8837060e 0x168c51e815310fe 0x23ac302893b054e))) (q (q (w 0x23ae45988ab0d7a 0x23ae47588ef1155 0x17ac45988e90c7d 0xe441608ce491df) (w 0xcc20c492d847e 0x2bbc393842b0936 0x24b43fd81fd0e5a 0x22bc43f893b0c6e)) (q (w 0xa9c58b8cbc8067 0x24d43fc8aef0a72 0x162c2e687648833 0xa9c4598a370f5a) (w 0x10643fd8cbd0a72 0xc1c47588671256 0x2262215c935106e 0x22cc31a88e915b6)))) (q (q (q (w 0x23a42ff47278d8a 0x19541b582311166 0x1c9c3618b930b66 0x1fec1c8842b0d46) (w 0x219c49580330832 0x24d441b830711d6 0x1fea215c7d102a6 0x1c22393c38f0722)) (q (w 0xcc5848b231e12 0x10aa474c727115e 0x1cdc1fe442b91de 0x2e4c3fd85f1048e) (w 0x18bc57688af10fe 0x23ac4338c5f0066 0x16e4653866f02a6 0x20dc183842b1162))) (q (q (w 0x1042b048ef926a 0x23bc5778437126f 0x317c65380330cde 0x10ac45885b915da) (w 0xc1c49a88eb10ce 0x2bea019c153106e 0x19c41768c0f1722 0x23446e18cbc8857)) (q (w 0x9ec3d689b10ff2 0x3b7c4478373072e 0x310421587fb047e 0xa8c43f82bb0eca) (w 0x23a443386370066 0x24d441b83070832 0x1ee465e442b82a6 0x22643e883950ff2)))))) (q (q (q (q (q (w 0xa7c46e809b1612 0x3a042e888d117fe 0x10ac457887f18be 0x22cc15d87651882) (w 0xc1c20c88e910ce 0xa8c0a98935106e 0x305a3dcc6370066 0x17444a9893f1ada)) (q (w 0x223c14d8093072e 0x1ee43fd823f1dbe 0xaec21587651882 0x18dc47488671166) (w 0x20dc183893510fe 0x106401982a302a6 0x219c39383ca860f 0xc1c30288b3055e))) (q (q (w 0x1af401982a30832 0xecc3e8403382a6 0x2045a785e682a7 0x18dc63082a10456) (w 0x9dc5a1430783fa 0xcc34c441984f6 0x1aaa019c83702a6 0x8241d041538ba2)) (q (w 0xebc3f3882c8857 0xa345618c928d7b 0x14fc38947278516 0x16e421f453f8a76) (w 0x3ba422286ea887f 0x1d963b788db1146 0x1ee60ae815f0e51 0xd6241bcdfb1c31)))) (q (q (q (w 0x32845ad488f84e6 0x24c16b48dd8c6e 0x92c474cbff0542 0x154c5ba873891d7) (w 0x23be6d682f30d86 0x21c43ed819b12a1 0x24c1518ccb0ede 0x23bc150829b151a)) (q (w 0xdcc6d682e5065a 0x321426988cd1116 0xa8402d8a8c89a7 0x332c39c48ef865a) (w 0xdbc31b88ee92d7 0x321444584d306d6 0xd4437c894489a7 0x34a455487910e52))) (q (q (w 0x92c438836111ca 0x17ea477c88b09a6 0x222c477838f13be 0x134c507823f119a) (w 0x26ec2a9873891df 0x222c47782950522 0xa462698a0f16ea 0x1ca419c810f1741)) (q (w 0x92c14a802f18f6 0x25aa477cc851116 0xa7c19882f105ca 0x283c5ba888b119a) (w 0x23be269829111de 0x81439488370e71 0x2dd4125829111de 0x2302148c4d3141e))))) (q (q (q (q (w 0xd841e587031b2e 0xa5c14983311146 0x283c5ba82910c72 0x46c394429189a6) (w 0x1a0c39c42938232 0x238c64282931166 0x31ec6d64297941e 0xa62269cc851116)) (q (w 0x37bc6658e0306c2 0xd4017833105ca 0x222c6f984d3001a 0xa5e14b8c85119a) (w 0x134e57789390e59 0xa5c1258c851476 0x9cc4a642918522 0x233444582911bde))) (q (q (w 0x265449d42918662 0xa4610382970522 0xa5e38183c50f91 0x1e643d787470f45) (w 0x1c0c4c78698906f 0x23be33f869891c7 0x2516460815b10b5 0xf424b5c68502ad)) (q (w 0x2f52207c3cd081e 0x93c608497186ea 0xecc12c499588aa 0x26860d78d648767) (w 0x35024d3c2af0c81 0x44c61b49b795fe 0x17d62fa843a93b3 0x50a4efc0eb1e91)))) (q (q (q (w 0x60a05ac145016a 0x32405549e582ba 0x279e0da80d48157 0x1d5a4f7c7451151) (w 0x374c05049f18072 0x37cc1c8826b1392 0xbc17281231786 0xb941798cdd13c6)) (q (w 0x134e04e84d28143 0x253447582731af9 0x16c00b802f0c6e 0x134e050832d09a6) (w 0x273431a86370151 0x23ae17881cb065a 0x273249bc523126d 0xbc40e5832d0d86))) (q (q (w 0xbc44e88698943f 0x1fda4e8ca1f1276 0x1dec29c872916de 0x254c61b86fd1492) (w 0x1c1c50f89d10d06 0x72c1ee82f30e32 0x4d238cc8eb05e2 0xbcc4788a990da6)) (q (w 0x278c361871905ca 0x30244e483d08da7 0x272a3bdc19105f6 0x22e2475c6050eae) (w 0x1c5274953962e 0x293a2cbc9530b2e 0x230e46188ab0d06 0x35722cbc2f30b2d)))))))) (q (q (q (q (q (q (w 0x52c1b7895386e6 0x12a419d83469397 0x2efc2bb89cb0b5e 0x165c29c86a70cc6) (w 0x41417985a31186 0x1dec01b811b1b56 0x91c08988eb13c6 0x3aac2f985b71bda)) (q (w 0xbcc36186d30bd2 0x1c6401b832d05ca 0x1f3c6de87da8677 0x291a369c7d90b2f) (w 0x1a0c00348c3855e 0x22ca4e5c739000f 0x46c17989cb1d62 0x22cc66d88b09397))) (q (q (w 0x2746048859f000e 0x287e3bc85910fa1 0x27443c385911131 0xd4c4344591943e) (w 0x1f4c44d88ab1182 0x22ec44087fd0f16 0x18d431789cb0b22 0x1b14381868b063e)) (q (w 0xcec08989e30ef6 0xd4e17987190236 0x1c0c1a9893b0c09 0x2e0c14c433b8676) (w 0x33745cf42999996 0xb94179868b1786 0x164601c860486a7 0x36ac19d89e30532)))) (q (q (q (w 0xb9419687190022 0x278c14c849f05e2 0xcb417282f10676 0xcee38c8dab0022) (w 0x219a24fc0070d31 0x47a38cc87312fa 0x38723fec557173a 0x592439cd3b1a6e)) (q (w 0x1c52743a7874e 0x22e466a87ac92fb 0x272e45988b110ce 0xa643ab497d92fa) (w 0xcb417282f10142 0x2864f1833b002e 0xcec12584d316b5 0x28438186050533))) (q (q (w 0x3fc09983008143 0x1cbc0af806d0306 0x6441e6877b12fe 0x2302180c9e30676) (w 0x1f04269c8db0b32 0x287e122827e93a3 0xc042b88d3b05a9 0x4ec28181009463)) (q (w 0x21cc0c581890d4e 0x337209dc2e505e2 0x17a2281c2f305ca 0x21ce3618cfd0a5a) (w 0x22a43b480391981 0x52c69189d11146 0x1b5412285eb06de 0x57c038813a9477))))) (q (q (q (q (w 0x28c428181231476 0x278c19d82e505e6 0x239a09dc3010142 0x198c180c6b30c7e) (w 0xf2c09686a70d1e 0x168c737863b0a46 0x2bb431781230082 0x17ac14089e30be6)) (q (w 0x256c30b8d531a46 0x2df41b7805b00c6 0xbcc36a813b04a2 0x28419d800b05ca) (w 0x22a423788648277 0x21da237c8a30f56 0x1a9a281c8e7055e 0x272a359c9eb08ca))) (q (q (w 0x14bc1c889cb893e 0x278c57785d30246 0x1b1435586b31ca2 0xb94050813b1a46) (w 0x174e57682f305e2 0x2e24adc45312b5 0x6e4013868f0786 0x48c1c8827304f2)) (q (w 0xfcc1fb84c915de 0x174c020877b1c3a 0xdcc72889e30d4e 0xb9405082810276) (w 0x1edc51b88c0804f 0x32cc0fa88648ba7 0x25fc57689970ba6 0xfc449b853906e6)))) (q (q (q (w 0x5c4f187fd07ee 0x4ec691800b004e 0xbc419d80a10502 0x9e050828113e2) (w 0x319a050cd6f132d 0x278c172802719ba 0xbcc09d836106c6 0x228c6188864804f)) (q (w 0x1cbc0af8b5e8277 0x11c20fac19112fe 0x2c9c3f043638866 0xfc63ed87cf0f92) (w 0x11c60c880cb0e5d 0x323452484550b6d 0x1042d0811e8ba7 0x24de23f83468ef7))) (q (q (w 0x9a518c2af1bcd 0x9c14c877b141a 0x9e178833b0016 0x32c2498e6f1395) (w 0x1bc69181b9019a 0x1b0c2f981231212 0x2c020863b0b42 0x28c445842998e06)) (q (w 0x327a19dc8b91166 0x124e36182511452 0xa6617982e50531 0x35ec14c89c906a5) (w 0x242214cc5a10082 0x103c19b81b7044e 0x124c691897c86a7 0xcdc11385d11212)))))) (q (q (q (q (q (w 0x35ec1a987030c0a 0xa621a9c0410b42 0xb941798353012a 0x1bc21a4299804e) (w 0xa6436a406f8016 0x2d6a14cc2e505e6 0xa641258353813a 0x22c61038aae8533)) (q (w 0x9c45889e314b5 0x25f601383369163 0x1afe01389e30d7d 0x24445486970f55) (w 0x3d2c26949cb9b66 0x14cc29c89cb1146 0x134e38186b31a46 0xcee00385eb0675))) (q (q (w 0x2e419d84d30141 0x25fc38186050d32 0xbcc36a802705e2 0x27240db433b85ca) (w 0xcec2078bc30082 0x1b542e885d70926 0xa6417282f303e2 0x22c435f84bb03d6)) (q (w 0x27c214cc027066e 0x1714594433b9be6 0xe43ab8785058a 0x37b4594440f8796) (w 0x134c1628d6a89a7 0xd844f882e50d86 0x2e2a207c33b081e 0x1afc2074785849a)))) (q (q (q (w 0x7e42af433b8676 0x2e040f0440f8f66 0xe3c5c282511206 0x103c361855f13c2) (w 0x2aa4100868b192e 0xcec19889990666 0x266420789f08d7f 0x1752207c33b0662)) (q (w 0x2a7471b83730726 0x79c4cc81ed0b8a 0x175646a85cb11b2 0x20842ea8bab0795) (w 0x1afc19d840f0072 0x1b0c5f780288677 0x1756162871e881f 0x33e445385a11d5d))) (q (q (w 0x6440d981b10ee6 0x23b4462857715be 0x13bc32482e28d7f 0x15dc55386b701b2) (w 0x1eec18f8b670702 0x217c47688c50d7e 0xb2462a40d98676 0x644277c3d105c7)) (q (w 0x31444bd84d28d7f 0x24f40c889310d7e 0x2e6c72a89ba8d7f 0x134c3d9c2c503f2) (w 0x20861748dac89a7 0xedc0ab867d050a 0xcec49e84d301b2 0x15dc35f8e12850b))))) (q (q (q (q (w 0x134e19d828510c2 0x134c2a086d11815 0x1afc14288610aee 0xa1619d893d01b2) (w 0x1d6c05184831285 0x1f1c0da827b1472 0x24742d083d10796 0x150457f82111816)) (q (w 0xcec16080d90d86 0x1afc43085771c26 0x84619d893d050a 0xe0c72a82c11299) (w 0x84406c81570cfa 0x36619d893d050a 0x239a108cee90b61 0x16bc1c1c8a90966))) (q (q (w 0x1afe69184d38d6e 0x1b0c1e5826d12cd 0x16dc59448b18582 0x36b42268a5305d2) (w 0x2742d148d9840e 0x45c09b81e111b2 0x373c64281e5123a 0x4de10386c3139a)) (q (w 0x17e4289840b0421 0xa3c108440b8f3a 0x17c429c8561099e 0x17a4306840b0d4e) (w 0x36ac01b8a1b12b2 0xcec08f86af09aa 0xba418a8dcf03ca 0x64464281371b5a)))) (q (q (w 0x1b0c4e6894d0592 0x14c0c54211840e 0x17e446c805b1c56 0x46c4ac844d03c2) (w 0x6dc108852d0a46 0x373c1648313026e 0x27344a68dad1312 0x7943618c85040e)) (w 0x2dac1e8413783da 0x9bc1ed026e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2312459641490674760760891007164447),(3,16241320023),(4,15089733908562725388294),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(19,1121499123834839191),(20,133605495595214),(25,14362787926),(28,12953509935),(29,16241279038),(32,14966702233),(39,62127574745120),(40,12175328513094859710491),(52,105563317731361),(55,435807186068978857755702050955),(65,564567458777279922725404704904),(67,37887237383846363645360515631344091272),(68,972895730905047175),(70,310374242490502703344517289643383903584392),(80,13824688158),(82,113261375783055),(83,117659959230615),(85,66498631664601462463430801),(87,113260166905886),(90,7969682573058819367055),(92,122607827943471),(108,9150589469391994970158),(111,864793943195303969),(113,16309379102),(119,117657945636953),(121,1026919682631073959),(125,64383048328715367900954771),(132,1012654900665982928595003260938),(144,8781713157805590560972),(145,1026919683100868776),(150,515041091276092816812334497928),(151,105563317084191),(154,1026919682966642856),(155,1004408832058106031),(157,62266763611192566787465248),(160,8781523974182225010827),(166,601710797263290781109953585216),(168,70729761370807568561832000),(169,136904433139879),(171,966715),(177,12483526811),(178,12885426239),(183,7158183480145871257746),(184,481935193209561117),(185,70729023050632425674235962),(188,62871116281940435107168392),(189,1491062),(199,7084112738036744945728),(208,10470228001),(210,85769423691809),(212,50582836731921),(213,7600923349562549714991),(223,20771540470983943131799324541116284994),(225,71939720181063231424790694),(226,23757406307),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(247,107214464712872),(250,8117432186374928293921),(251,1324087979945549830),(255,8412557571358731853959),(262,819750800968704134),(263,10201079841),(266,136351656632432),(267,360331405596942367),(269,74960116133576808027775008),(270,15973810371),(272,50033081294880),(274,111612913737874),(279,2542573546809656607102101497795490148166779016),(281,136351656575038),(284,1116992773615968284),(286,10994736881380184383498),(297,837765199746654346),(298,1053937981860438154),(299,1053944578930204810),(300,516126),(303,118761685901462),(306,1053941280395296874),(322,74961628933259228231721006),(323,36558171682014199202284711022618157201),(328,102816619552880),(329,968374535333167216),(331,864721918002200606),(332,9187482954240879911051),(339,14362001441),(347,58639654268582988851150880),(358,68915893003518413089505425),(359,4929214851785857893864218459160710),(360,1053959970750283865),(361,105564995960976),(362,136905572974624),(366,36271648728984866989113378),(369,869292046606893089),(380,837769598330101906),(381,10201727009),(382,1089973376486105234),(383,1089973376620322962),(384,522476937382953008),(385,282282671080314557490545287182),(386,8412557569709464420508),(387,788223404620251215),(389,4612100385331395076128),(391,20771621605574722358532351492748804162),(400,292766964282286097),(407,508950193299922958),(410,73450176591913750581526678),(412,532372856547274895651708911754),(413,122608500039863),(415,927784408554283055),(417,4612230989720387510303),(419,936862535504150670),(421,4787193422950786419182440184782988),(425,932345739925078155),(427,510087820219908679208912601166),(428,98967590600816),(429,7084031659497677651982),(430,1053944575707963435),(431,32438948806682),(433,128107132076235),(436,5905842206),(444,292766414190911514),(446,7121217917909726273660),(449,13825441873),(451,106114214764689),(464,932341341542989959),(465,292766414929133593),(466,544971292731113504),(467,12885418031),(468,37783396389389903293841439),(469,562982392705753130),(470,70728875764892618084179994),(471,516155),(472,102266258841655),(473,516151),(489,27203930336646697224339496),(492,119304595562528),(500,14794739153262386675778),(502,4612167953620597694495),(504,1053955575387643934),(506,1117005967487270944),(508,100059920646177),(512,1012665177679264893948108488729),(513,7919378479),(514,1468220762355195910),(516,486447589735653418),(519,133605629862103),(521,1089989321216409735),(524,1067482316853862573),(531,100617059377302),(533,113811198918791),(534,294663884419202946561789394975),(535,963872585039945786),(538,435805674616520401644369838214),(539,133606435135689),(540,1116998272918487102),(543,8966176088344646467722),(545,819705165866516512),(549,294653608033182348305372545055),(550,1121515066753458342),(555,128656686547147),(556,113263389532298),(557,130305953980587),(558,128656552321162),(559,128656686538890),(560,1012654900665982928595003195398),(562,134706416476306),(563,117660630597718),(565,1094492919233421465),(566,355825057190502431),(567,7600923335263932244000),(568,7084342435913606955041),(571,1071985919098724522),(577,481935193209561105),(578,1941645),(581,481935193277063238),(582,43985767317518),(583,43985767284750),(584,43435675926542),(585,1058470172212813963),(590,75264413925606280041717929),(591,16241057854),(592,1121520566996230313),(593,864734563459538959),(598,118209782341785),(600,71939277558301698171216011),(605,102815948316811),(607,73450139590326017630290058),(609,58337017233056073467043871),(611,512565815771121345115649622159),(613,14027440272),(614,134702725243019),(615,14295900304),(617,927805301087240224),(619,73448811145478948190920730),(621,282280555275775397087943393298),(626,117661972979858),(627,133055135768722),(628,133055269986450),(629,7084031653450363699214),(631,869290946088632353),(633,869297544030847121),(635,914289554805448751),(639,1053955569079664682),(640,136355885498585),(641,105561438167087),(642,1094478076094898315),(643,465519862336850895076083253388),(645,73752592532275843088703636),(648,963856092365529116),(650,4766930814040091064588401508540555),(651,531473140380483606),(652,133602945179814),(653,531472590289027094),(670,481935193411280922),(671,15052993573043837698114),(674,1053967119656853683),(675,8966144558197707735208),(680,64986847178252377344000064),(681,136354341593271),(683,9187505488733838868674),(687,1026921332435419304),(689,1117005967486844960),(692,136355683680375),(693,601707171592830304607492587702),(694,50583642390554),(695,50033282596890),(703,8781492448434943303819),(705,851283145185796126),(708,1810588),(709,62128312811537),(710,133602676686911),(711,8965680619808069476383),(712,106115154427966),(713,7919493182),(714,562999986569347103),(715,113256879161374),(716,481935743771074586),(717,102265051037754),(718,71939425199808280782037158),(719,64876488024095),(724,1071980968410489001),(725,6174736464),(726,7600900817820719300686),(727,6174670880),(728,5906235424),(730,999917329071677587),(731,16242262243),(733,124259243778183),(734,282282671080404632232341659679),(742,106114483200145),(745,8929192519405902348427),(746,8228121661317324333225),(748,36574175367826899372212256),(751,124258102927526),(758,1010195646232350740450671951938),(759,1621361843598065704),(762,7969930299079226892424),(763,1121530462131003561),(764,136355079848104),(765,589328374629706489465985630350),(768,486447588594638895),(769,999913480378261639),(770,11677450286),(772,7158160957197448724614),(773,810742502202245148),(777,7896048723000072126550),(782,153825742750172195953045889649568328777762),(784,14026473504),(785,1121529913449144499),(786,307042076882487431396084695084),(787,10470252679),(788,1067481765285863566),(789,15906717868),(790,15906472108),(797,128103306305670),(805,98967590600794),(806,73448811145479500027363354),(821,13724918087124272185396),(822,13724936103172250435636),(826,873798942822842502),(827,136355683942519),(828,134706416484532),(829,136355885252788),(836,15053083661530871545910),(838,869281050014130300),(839,105562780344367),(840,8121114686),(842,5838979127),(843,68725382848541),(844,966718),(845,589328375662890811123247399054),(846,927784408554381371),(854,12214837311),(855,117657945956491),(856,74958713771164452752982032),(857,136905439731858),(858,70729761348285169694163022),(861,535990485312413728),(862,100066296062006),(863,927827292930408480),(864,3948044634570407501871),(867,14351864145614343323654),(868,563016481593065532),(869,950361788171845811),(870,1116998272919207993),(871,15089887040847405711394),(872,837720113527865376),(873,128656685727774),(874,136905439903924),(875,414381199000559647),(876,824242854582894622),(877,3350797),(878,3350805),(879,14499591230488700059682),(880,14647165183078376472610),(881,14794739135668052885538),(882,14499591248083033849922),(883,14757935756351518720054),(884,58035154474294176209395738),(885,360331405865246737),(887,3186987),(889,3350827),(891,3350833),(892,118210050842771),(893,133606435012778),(894,122060287795286),(895,14967029839),(896,409872651033993247),(897,1572927),(898,3350845),(899,80273610948638),(900,136905506881717),(901,3187043),(902,14647165200672710262850),(903,3187015),(904,14942313105852063088706),(905,15052993570294320398402),(906,71939720181062681064718351),(908,8929188007554702639126),(909,292764215570325529),(911,8228121655819296432297),(912,12483518599),(913,1117025763663208655),(914,2434136767347830231678982132613144),(915,70729023284803661029752846),(916,80273610948720),(917,133606435012781),(918,136902486646953),(919,12886081569),(922,8966045454812958269518),(923,1094503917034250410),(924,1572982),(925,1116972981198831736),(927,297140974714950986839901093940),(928,16711983320),(929,1053922586415644778),(930,62127709175822),(931,414381198463688735),(932,966686),(933,48383813476369),(937,1121529912375271603),(938,869293696008462448),(939,12953436206),(943,9150639005139001606187),(944,7896057746692873887830),(946,8634004047191662616607),(948,1053955570891857998),(949,4612194984013179781153),(952,133604757184693),(957,8228180197664971964550),(958,128100688592944),(960,102265991053375),(962,1062978719843836079),(966,127558516924591),(969,4827723575302706235039292647932038),(973,846779546229506194),(974,136353804386393),(975,106114214723617),(979,66498483964537087903039633),(980,1099011914909532372),(984,129204831051806),(985,74961628933260878238048425),(986,4746593925703395521247078032826394),(988,842259452384034928),(992,62128581632032),(993,8634004073578532175919),(1006,869297544165040273),(1009,70729244699791686139117599),(1011,102816552321087),(1013,66496823744058005826723980),(1014,133606032531671),(1015,864771402066083904),(1017,481935743771099215),(1019,927821796849270862),(1020,117659959001207),(1021,963869287847886934),(1022,616563056342643179739413627014),(1023,65289927079803932852248712),(1024,8633923006042299809964),(1026,562985691509030944),(1027,1058448728514502791),(1028,6641625096038660710431),(1030,824256598813925514),(1032,98967590600828),(1033,8966176069101918019757),(1034,4612167953620597465117),(1036,12282175623),(1038,33853022344527157685223464),(1039,70729761325719340385222670),(1040,133602945179823),(1041,1071984268556034183),(1042,9150679564477307355334),(1043,75264192524144450668519590),(1044,999917878961709191),(1045,116009685147786),(1051,837755298772500508),(1061,1117025762320244814),(1064,869298093518225553),(1070,62870636662092568835793031),(1081,8338932737294459920518),(1086,544971293066715167),(1090,8634004073577928196122),(1091,4746529559774594979481672800354320),(1092,15704342621),(1094,9187573026783048908948),(1095,851279297499168880),(1096,1089988768037789724),(1106,8634004070284359319583),(1110,292766964349526048),(1112,1004408832058056877),(1114,70729761370807563326971918),(1115,4462605538907061055616509398958228),(1121,4612194984014522097711),(1127,9150404801462012600352),(1128,1053959972763656298),(1134,1017914132845117575),(1137,136353804714014),(1140,589317493596317651456383828107),(1141,1425454),(1143,8120885310),(1144,1004403334030155911),(1145,43985767317574),(1146,117657945710681),(1147,1026942225639678146),(1148,2287612463763440263185),(1149,292764765259038737),(1150,102262903136283),(1151,136349643309145),(1152,783720353071489158),(1153,103366643605651),(1154,133606435258566),(1155,8412692696941886718105),(1156,8412557569709195894923),(1157,48383880593439),(1158,48383880863775),(1159,9150657042630745587910),(1160,8781623074816718921863),(1161,1026940026280878283),(1162,8412692696942423695502),(1163,8412670175645416308881),(1164,4787213233618450788608549353701516),(1165,1058448728514674830),(1166,100617059246215),(1167,1094478076094898346),(1168,100063545024542),(1169,10469900381),(1170,1058439924568932382),(1171,1116971880411979792),(1172,1071985919098454186),(1173,136905507012789),(1174,8781523983528879317165),(1175,9150679564477307453650),(1176,106114617516192),(1177,136351656632407),(1178,136353804632183),(1179,7637875395503328444557),(1180,119310837670039),(1181,1818799),(1182,12483674158),(1183,8965991420966902775942),(1184,62128581246993),(1186,102262097829915),(1187,292766964819157017),(1188,37781330218942360132517913),(1189,1053947873034772511),(1190,106664910258351),(1191,136904768675993),(1192,292766964349403167),(1193,103912238383195),(1194,292766965087731744),(1195,50582903848991),(1196,127556637876399),(1197,1062978718434410635),(1198,707150362641645626),(1199,80273610948732),(1200,869296994744795292),(1201,1103450635766685788),(1202,118211460325578),(1203,1071957328440713386),(1204,999901383602323514),(1205,7718002743),(1206,136353804157047),(1207,1117005969500332110),(1208,1012669107979486760398422941730),(1209,963875885588340800),(1210,117659958960158),(1211,819735405792378934),(1212,589328374592813001318297878667),(1213,869290946961080477),(1214,1121499123834839206),(1215,12886179873),(1216,100617260753046),(1217,4929214864178786508055403566620806),(1218,136905573982361),(1219,1121529912374952103),(1221,14315123807345938333762),(1222,1117010367815278650),(1223,136353804115998),(1224,136347428249630),(1225,136351656632350),(1226,1058470171138973835),(1227,113255871938590),(1228,106115422896301),(1229,16309330098),(1230,103366643826827),(1231,133605831123122),(1232,65289410557456870878118033),(1233,122060220686486),(1234,7516913696),(1235,508966136890007599),(1236,1117025761380720704),(1237,1116998272918937664),(1238,1089988770453708864),(1239,8412584596254762442891),(1240,133606502391978),(1241,3948013091778883608607),(1242,133606435078322),(1243,74960263689511699854344224),(1244,27808651550405142558015519),(1245,8228121655819296432294),(1246,589326561757607511420547760262),(1247,103916131229862),(1248,481935193277063182),(1249,12483674175),(1250,8191291231261269811339),(1251,85766269542459),(1254,15973507238),(1255,292764765326147615),(1256,1053892895641436186),(1257,116560246309013),(1258,13825089566),(1259,8781492448984833335435),(1260,824242854582894678),(1261,216198623187427342),(1262,70730277951709674915332236),(1263,98416760938639),(1265,2040037),(1266,56826413324833400558870668),(1267,62871263855890825760309384),(1268,4612194984015730270287),(1269,133055471313042),(1270,9664438288),(1271,927809700543152142),(1272,12953510062),(1273,4611978786491785805853),(1274,544971293200973849),(1275,8375632554165831827623),(1276,517946946456313882),(1277,6494024117452704669832),(1278,563012083009732650),(1279,133605092679827),(1280,563013732679901276),(1281,73450656274817509529845928),(1282,62129655111697),(1283,133053121749022),(1284,3947882487389488463886),(1285,43435675492366),(1286,1818831),(1287,133603213631663),(1288,102816283836477),(1289,58034896359533268515733537),(1290,54407565543407564495143048),(1291,563012083009683516),(1292,1053947876390469691),(1293,71939720181062681064751242),(1294,292759816852725777),(1295,71333560175304735051579531),(1296,869297543158366241),(1297,1049407440238239823),(1298,35738087718941),(1299,134704335896755),(1300,1071985919098314891),(1301,130300517449788),(1302,1071985919098216587),(1303,50033148026909),(1305,869298643206905886),(1306,864757652734271518),(1307,50033684897821),(1308,1071960626908471438),(1311,95667175825457),(1312,837769598330101899),(1313,136353804116058),(1314,684615868742893592),(1315,563012083009585200),(1316,118211393175694),(1317,1026942225639629000),(1318,864790646137094288),(1319,966703),(1320,1121515067424448672),(1322,563012083009781840),(1323,2398355982998929932313),(1326,15772401839),(1327,1094477526070542490),(1328,128656685768782),(1329,12953428128),(1330,134698563764284),(1331,136353804116080),(1332,68915892953972218776461451),(1333,71939277553793147855814795),(1334,133603213631638),(1336,1094499516503900218),(1337,1094498968359362743),(1338,100617461899411),(1339,4612095881731566354463),(1341,7919591486),(1342,130855911104678),(1343,134156727967954),(1344,123617277192009961460531234),(1345,73449401725068867697614982),(1346,109412682498185),(1347,106115489833113),(1348,9150679560625795203240),(1349,136351656632410),(1351,481939042305957930),(1352,68915929865478613935382674),(1353,134702725243050),(1354,14564352151),(1355,118211594543254),(1357,1067478468093370536),(1358,1099011914909311159),(1359,50583642456138),(1360,9187573048223659794598),(1361,62129655578703),(1362,1117026313418997970),(1365,1117010364996706320),(1366,563012083009314833),(1367,8228090126223656927371),(1368,43435675607057),(1369,16376553667),(1370,1053939631262097546),(1371,74962182484199677600530566),(1372,1053910488633172043),(1373,4612194984014454841361),(1374,58337386217489789554409592),(1375,106114214789265),(1376,106115422724249),(1377,70729023284802011896602667),(1378,5903647236803349586055),(1379,927847082529128480),(1380,15772401871),(1381,292768064666525721),(1382,562985691509096473),(1383,79168125919262),(1384,927847084743720992),(1385,999917878962176135),(1386,562999986166915101),(1387,133603750527158),(1388,13356163207),(1390,1094478076094898330),(1392,14563377184),(1393,8781717661405217792170),(1394,67103352950408151153991754),(1395,927827290380312637),(1396,14161469587),(1397,124258706972807),(1398,1925342),(1399,16711876777),(1401,35967941480513217115717658),(1402,1121527164267061417),(1403,1121529913046130869),(1404,68725584314442),(1407,1116994972370542650),(1408,1116971880411488272),(1409,1121529911972389045),(1410,614085362801592058547415859383),(1412,73450656103665879947215002),(1413,118209782366361),(1414,7158178974346951868550),(1416,360331405596811281),(1418,96768768688270),(1419,68725584363552),(1420,7969961827574884720778),(1421,50583642456090),(1422,118761685926095),(1424,9150679551831715512498),(1425,1121529911972421813),(1426,1022419930287661190),(1428,1117016964684177576),(1429,999917328870326407),(1430,58337017233059922631131160),(1431,106115422748829),(1432,563013731270271005),(1434,71938244396500788295458962),(1436,9150422815860588953631),(1437,508957340729597977),(1438,563013732679901244),(1439,70727916394618887042883616),(1440,133606502392010),(1441,1058449279075877039),(1442,100061799997494),(1444,8597155608787634299030),(1445,12282306710),(1446,563016481593196636),(1448,999917878961135687),(1449,8929224049554385174726),(1450,133053390708905),(1451,18777373889420711876228171802628988962),(1452,1121527164267323593),(1453,100617059385486),(1454,8191327264457341984921),(1455,66496823744058005491163275),(1456,869282699550007326),(1457,8191322758108935299207),(1459,1116994972639232050),(1460,12282364079),(1462,15052993573043099418649),(1464,118211392790675),(1465,130857051955366),(1467,136355885252797),(1468,999917878961684615),(1469,846779546028187787),(1470,1058449279075721355),(1471,8191327264454456033427),(1475,133603213631654),(1478,79172421263441),(1482,16712106073),(1483,1026938926433222798),(1484,136904365957321),(1485,1089973376687399081),(1486,9187505488733100589209),(1487,810746350761476216),(1489,8597182656227613008022),(1490,9187478466586318659737),(1491,1117023564639969478),(1494,68725584298016),(1496,842273747780214938),(1497,7969754636150751019153),(1499,563012083009781839),(1500,53199119357155448965939336),(1501,842270998732841130),(1503,117657945735257),(1505,106115422879917),(1506,1121529913650372809),(1507,127558517186767),(1508,8228216246803560079508),(1510,56825896815999337094086801),(1512,648567827518971919),(1513,8781650092566125043851),(1514,123616834470152191827386402),(1516,819750800968704143),(1517,97314363244648),(1519,8966117537701804040339),(1520,1121529913046393045),(1521,851282596369686674),(1522,133604757094517),(1523,1094477525197996179),(1524,1099011913835520147),(1526,16712106153),(1528,114904870944799),(1530,8781492450084345192587),(1532,71334740848004539675189385),(1533,134706416558269),(1534,1058442681200550027),(1535,1071953480082833547),(1538,111611974123661),(1540,12886147105),(1542,16308322334),(1546,4612230989720387313689),(1547,7084391996402779259034),(1550,66497856761726133561598091),(1551,1058448728716075162),(1552,7516725281),(1553,563016479981961241),(1554,58639839069354975732777094),(1555,4827792908710577778856812633768074),(1556,71939498950755776856178823),(1557,7651278878),(1558,4169256928723025002513),(1559,136351656673399),(1561,9187505488733570433170),(1562,122105197422654854925770786),(1567,133605831155925),(1568,1071953480082661511),(1569,10469998625),(1570,71939277553795349765021835),(1571,119311374639250),(1572,1071984269831037097),(1573,589330189051575192122328989834),(1574,1053944574902657067),(1575,1053911039798272026),(1578,10470162465),(1579,7121294492848293650486),(1580,8117414157133615882380),(1582,7637771781922016583734),(1583,1121529913046163637),(1584,96768768688297),(1585,103366643761299),(1589,1116994974384054330),(1590,128651249950750),(1591,5792966772361025167496),(1592,869298093920854161),(1593,752135225852944398),(1594,508963937799643153),(1595,67103352950434546278785162),(1596,864795044317896860),(1597,873796744135131270),(1598,8966135548799832473746),(1599,563013732276863021),(1600,9187577552375190749378),(1601,4612194960923368357905),(1602,12282355862),(1603,71938244391981243870298246),(1604,8781668101465398689926),(1605,49482385727535),(1606,124259244040358),(1607,8338896709048270700678),(1608,5755676919061979529248),(1611,1876088),(1612,4169256924873861890073),(1613,15369691343),(1614,1071984269093101734),(1615,8781708649255543324826),(1616,130857051480199),(1617,1053944577855447070),(1618,98410250453018),(1619,1121530463943221474),(1620,71032620078056829302931594),(1621,113259361722383),(1622,106115422855328),(1624,864759853837975584),(1627,106115020071065),(1628,563012081935835168),(1629,56825306493165181198278796),(1630,117659958960218),(1631,62871226962395530910769183),(1633,927847080649941007),(1635,927843781712404495),(1636,71939498851661743459262606),(1637,564559297937638673671957897362),(1638,62871558931738411075223692),(1639,98967590600734),(1640,837768498281513018),(1641,8117436682278578372756),(1642,4612194984015327404061),(1643,71939498793112749145948328),(1645,508965587872505870),(1647,100061799694365),(1648,1117023564774260931),(1649,12483739711),(1650,71938244450550581296488618),(1651,71938244450550581296488621),(1652,1089973376687440038),(1653,113262583201825),(1654,864790096045736000),(1655,824256600088977543),(1656,133606435029194),(1658,563012083009675324),(1659,864749957629435968),(1661,102816283992218),(1662,8781668110263102259334),(1663,563008783400951834),(1664,864771402066083873),(1665,1094505567106941094),(1666,1094505567107219622),(1667,121510397894802),(1668,71937949244090909535092874),(1669,13825089553),(1670,10469744731),(1672,136349643128921),(1674,846779546028318867),(1675,508942495779250208),(1677,68725584314394),(1679,846779545893945483),(1681,1278045),(1682,136347495440417),(1683,999912930287337614),(1685,133603213631623),(1686,106115422920864),(1688,7195099482442733838508),(1689,1026919682631098536),(1690,562999986703786015),(1692,5608355169700904665118),(1694,6457018031068129869854),(1695,124801818386474),(1696,62128313196576),(1698,67103352950441142543122578),(1699,1071970522580246663),(1700,1071980967940710535),(1701,8781442908838773792903),(1702,589315982623528591052822945822),(1703,788210208870621214),(1705,130307765969102),(1706,1071953480082710663),(1707,1004399485672153223),(1708,1022435325195247754),(1709,534848131166699065170480726152),(1710,68727262109756),(1712,1067475718978773158),(1715,9003105586046356045980),(1716,136351656165406),(1718,133605830647955),(1719,761886),(1722,846779546430816403),(1723,66800715464475091397607563),(1724,8634004018602950508570),(1726,58639839069350577686372486),(1727,7084360466806669058079),(1728,113261912137782),(1729,7121262966551994310710),(1730,4612167936026263937053),(1732,562982392370028573),(1734,927841582420713487),(1735,15369502753),(1736,8965680619808405020703),(1737,119311374590104),(1738,106114214731921),(1740,837755300987019325),(1741,1117026313418735794),(1743,1049400840886288401),(1744,113259362353233),(1746,103916131229846),(1747,122060287959235),(1748,130857656164558),(1749,12282093703),(1750,12282380463),(1751,62266542461941661187833888),(1752,85772310077578),(1755,1117023564639568038),(1757,67103352950439494080872582),(1759,4612231017211802509372),(1762,71939794188743396533059756),(1763,508966138500620335),(1764,1099011915781652647),(1765,1117021362663121002),(1766,932341339932188702),(1768,1053955570824609818),(1770,563012083009577008),(1771,869287097797943326),(1775,70729761343769473827946527),(1776,8634004070284359598138),(1777,133603213631657),(1778,58033051536459823407415313),(1780,950310105017442335),(1781,7084112706696703639582),(1782,124806650757288),(1783,8412557571359201657000),(1784,12885639201),(1785,106115422871725),(1787,508942496047685664),(1788,128656686153840),(1790,7121285486199667286183),(1791,7600621570451344588830),(1792,128655746220065),(1793,106115489980585),(1794,9150143542651550826528),(1796,927840490828922958),(1797,8670843516337842946223),(1798,13825163345),(1800,1491007),(1801,6174736416),(1805,968374535332282392),(1807,8633940986350176780347),(1808,1071985919098495146),(1810,10201464865),(1811,85765866643483),(1812,481917598943272974),(1814,3948017612972643278879),(1815,85768014356507),(1817,265738769448386574),(1820,579413970219510251416828993567),(1822,1022423230030520473),(1823,32989308665882),(1825,67103352950441142543343768),(1826,1117005970171936846),(1827,7932973744041330139274),(1828,1103488573884522677),(1829,355810761995763743),(1830,648568929178091550),(1833,869298093920878737),(1834,16644989123),(1837,1094492919501873287),(1839,73449401725068868234485894),(1841,105565598990369),(1843,14942425704639981224002),(1846,15053106169082238533698),(1848,100616455266439),(1849,837770148085809267),(1850,1071980970021085319),(1851,9150657041527811129486),(1854,914281307998478367),(1859,8781582520977380950155),(1864,1121529913650045097),(1866,1094498968627724434),(1867,106114684526737),(1871,68916594056362102688456841),(1873,9002857884217955819673),(1874,589330187723269991831885389990),(1875,24179697096512638378147847),(1878,4169256927623446265873),(1881,4612194960923368480800),(1886,37783101309053013278023727),(1887,32989308665898),(1888,136353804632126),(1894,16643981405),(1896,977381183086575648),(1902,134702188167317),(1903,8781492448434943303822),(1908,13825605713),(1909,1004420376393031823),(1917,1049431081818857606),(1920,8781474434036165386382),(1934,508966136822898735),(1942,102260823253050),(1947,15369650290),(1955,85769423691837),(1957,85769423413275),(1960,7600409874877357883424),(1961,2914864813214439620639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c4108c9e30abd 0x844142428f826e 0x22c414089310c96 0xe1c3c94211826e) (w 0x380c162839f11e2 0x1b0c3458c970abe 0x1ecc32542858b42 0xcec14280d981b2)) (q (w 0xa1609b88b10502 0x22c4140833b01b1 0x6c408f40d9826e 0xe7c47883370036) (w 0x380c16281f90baa 0x84414280d9051e 0x36619d88b1026e 0xcec06c80391279))) (q (q (w 0xabc30c886e8073 0x4de321863d0a06 0x247c17980611019 0x20141b987a315ba) (w 0x8463db82af1bee 0x25d43e682b70fb5 0xadc3f242858a1a 0x1cf437187f11006)) (q (w 0x9a427a85c30cd6 0x5ac598830b0d72 0x1a1c142814f02da 0x8642bd867f0d06) (w 0x5ae4f9838b0786 0x10f454e8ad51091 0x21c20b6cb410b72 0x5b443782698c32)))) (q (q (q (w 0x1ae435b86170cc6 0x63c437416d8af6 0x35b432f85b90cc6 0x2b74282816101da) (w 0xdcc1c0884905e6 0x15ec0b5882f02da 0x1c343870302d2 0x13e4112818a82c3)) (q (w 0x29fc3d484fd09c2 0x1344380416b8b72 0x19820b6c43d0f92 0x21240ad816d194a) (w 0x2bdc501816d848e 0x2d042dc823115ea 0x9a4437862f1362 0x21d4003850d0c2e))) (q (q (w 0x21b4343882f0cfe 0x8c40b6418f8f92 0x1434501872b0f92 0x2bdc3178af510da) (w 0x20bc33f88750b72 0x18120b6c0070d0e 0x1e3443283ff08da 0xff42f88b99120a)) (q (w 0x9ec409816b0cde 0x5b4308847704fa 0x2bdc501872b087a 0x1c0c31785b915ea) (w 0x19fc43a80070a1a 0x218c4368687105e 0x15dc4dc416d8f92 0x8c469f8e9484d3))))) (q (q (q (q (w 0x143456e891f02ba 0x33b2142c00705e6 0xa12147c801072a 0x283c6f1828f072e) (w 0x21bc134884905e6 0x20bc3e4818f02da 0x1c34387030f4a 0x57425f416d82c2)) (q (w 0x14341cb8add0a0a 0x36c20c7c00705e6 0xa1631b898117ea 0x305c14282110c09) (w 0x5b40b08703031e 0x63e00382f303d2 0x2c6c30c871d00a1 0x143c187870d153e))) (q (q (w 0x1f0425c84bd0a76 0x19fc34185af1c26 0x15dc343883b1062 0x1a1c0c780519082) (w 0x1d6431b8ede831f 0x20404880850c0a 0x18fc21182dc8423 0x8f430c88c3051f)) (q (w 0x1bb437881f70002 0xe1410986df0dc2 0x345c6fb828913b6 0x1a1c02841f7855e) (w 0x29cc5748e9480a3 0x283c003421385e6 0x102e2dc8006870b 0x34cc15783950f6d)))) (q (q (q (w 0x2e1c1b982010786 0xbcc400860514be 0x2a543544423800e 0x1eec5498da51606) (w 0x8042e88b250a8e 0x108c1b28b870416 0x14341c2840b1002 0x171400382f30cfe)) (q (w 0x1c0c0c780510426 0x5b40b080070a1a 0x17444958dec80a3 0x2a842a3418f8402) (w 0x63e0c788570a32 0xd9634383311059 0x25321c2c09d18f5 0x371c302440b97b6))) (q (q (w 0x1a1c41685eb0816 0x217c42d86a5109a 0x195442d86190cfe 0x1c2dc885906ca) (w 0x15dc2178e1286cb 0x5b438183648817 0x1434205436580a2 0x129425488c28817)) (q (w 0x7dc040840b0082 0x215433f87e90d0e 0x27a4427440b8c0a 0x21642d987c70816) (w 0x177442d80070b72 0x96c1b282070bb6 0x1c2868703031e 0x217c343882d02da)))))) (q (q (q (q (q (w 0x2c5a0c7c0510cfe 0x217c35583658a72 0xd4c63d440b8cfe 0x2534642833104d6) (w 0x81c2f48415109a 0xd4e31a8687105a 0x1c1a98af719a1 0x19fc42f863515ea)) (q (w 0x216a1a9c687105a 0x19bc0b544239b8e 0x113c137826d07fa 0x186442c872b0c22) (w 0x18d442b884d0c2e 0x108c1a9860482d7 0x17ac286885b02d6 0x102c2f98cd10be2))) (q (q (w 0x20b433f885f15ee 0x34220b5c0070d0e 0x18dc67e800b1942 0x331c0fb4353840e) (w 0x96c0b583530c0a 0x2bdc20585f319a2 0x217c42a818f10b6 0x20b43d187c70fd2)) (q (w 0x1a1c286870300a2 0x5b40b0867f000e 0x5861d9869880a3 0x22a20b5cd230b5d) (w 0x37f4704416d948e 0xed440d81f91be6 0x1d5a0c7c2590e06 0x7de12c8703076a)))) (q (q (q (w 0xd4e31c80d90d89 0x63e0c7870303ee 0x1c0c01380390aa5 0x9c0c78330804f) (w 0x270c1d78968804f 0x9c4e180d9004e 0x37ba013ce110e06 0xcdc1998df303f2)) (q (w 0x38440138353113e 0xcec38140278e06 0x9c40d8a0d1c22 0x213a013c259076a) (w 0x384401389c306a6 0x1a64013c3af0e06 0x129c23984a4831f 0x9c49d859083ef))) (q (q (w 0x20dc1c088c68677 0xd4e7138e3f0ada 0x38fc36b86491ab9 0xcea205c57702b6) (w 0x25f419840398072 0x108e59887ba8677 0x29ca25fc5410b61 0x240c0e481cd07be)) (q (w 0x150c34b44d5923e 0x1d743a687750e9e 0x22a426b889a89eb 0x305c0a583730f56) (w 0xe40f482f3072e 0x37244df40398c6a 0x378c70444f98632 0xe417984f90c6a))))) (q (q (q (q (w 0x34ac26a40398d8a 0xe653680390a0a 0x2a6a26ac50509a9 0x345c3ed44f98b92) (w 0x144e25889bc8a1f 0x214228cc62f1a09 0x18e4622453b836a 0x157e31b8c408aa7)) (q (w 0x351a0a0c0170281 0x18dc624457b8c6a 0x17566d38c768b23 0x2b0a31fc3af1411) (w 0x10643c2464986aa 0x1be0f1806e8833 0xa32335c3b50511 0x16846dd4697876a))) (q (q (w 0x1bb634186988dbf 0x17ea1dac3b511f1 0x2c28945fb83de 0xebe1d789b88a27) (w 0x1a62143c1af050d 0xcd454b46f182ca 0x179449c86aa866b 0x8042f18635066e)) (q (w 0x18cc14e470d8be6 0x59421c471d849a 0x4ee1d3813a8e9f 0x5221dac2ad0769) (w 0x28d43e247858376 0x7ee0fd81c68f27 0x23121bfc37f18fd 0x23b43dd88df102a)))) (q (q (q (w 0x1ece11d86968f4b 0x523ddc2a31c51 0x1fa63618ca91b52 0x2da23f8cc730c09) (w 0xb04698480d8546 0x27c406c893a9027 0x115e239845681b3 0x21da037c05b00dd)) (q (w 0x2c5c429481b9962 0x212438087c89063 0x4640ef483790d2 0x18e4743484d8236) (w 0x348c3e08df890a3 0x1814458c8b510ab 0x3644bf87030b42 0x21a43f18864916b))) (q (q (w 0xb6c39f86b68fc7 0x153c2a48d890702 0x1e2c3d788390956 0xb6e21088811136) (w 0x384c16d87b50b1d 0x1f8c06c8dd10b5e 0xb6e7138d230c8a 0x1f7a2a7c1a11bc2)) (q (w 0x15e44cb458f9846 0x1f4c3cc85a10342 0x1c0c06c8e108e7f 0x23660d08e128f6b) (w 0x2c522efc2070bbd 0x72c1278a2d1c42 0x16e4271865d0b76 0x23c655986c314fe))))))) (q (q (q (q (q (q (w 0x138c0f0824f1251 0x7a4339892f1caa 0x16ec2d086c31b52 0x29046cd48f98b72) (w 0x2ca41218419087e 0x3d1a3f4c5b90fd2 0x22b41a98ae7136e 0x2e4542812d0d1e)) (q (w 0x181469181a101b2 0x62c3c082f90082 0x28b451484930fd2 0x78c13b827b0026) (w 0x121421e845b08b2 0x243c678862d0992 0xfec1f9840f01c6 0x14245f0899f05b2))) (q (q (w 0x168409084dd0cb6 0x2b32090c6c307ee 0x1f843ef87c706a2 0x163c3f044598ef2) (w 0x20e222dc7790fa6 0x36da242c78b0216 0x1b0c08b82071696 0x28a249c04117c2)) (q (w 0x21822c7ca1b016a 0xea2316cc2f02ae 0x1fa631687819b32 0x2d9c481c151015e) (w 0x12c0c881af1a46 0x163c0fe81450286 0x124c63e801301ce 0x168436180410b76)))) (q (q (q (w 0x267c16c8c3f07e6 0x137432d850917c2 0x15dc61744938242 0x158c284c17b1516) (w 0x30245f085a10b1f 0x1540c649298926 0x22d20b1c16702c6 0x22d639f86050122)) (q (w 0x81c439c8731909 0x250e2d0892f8b76 0x218245bc8b7030d 0x1f8447088c70006) (w 0x1b4442740039152 0xc05c86b706f6 0x1c0c604831f0c0a 0x198c4a186450b42))) (q (q (w 0x124c09084dd0cb6 0x305442946d19252 0x2e400185770f16 0x25366b7831f0e06) (w 0x3b344a6892f0c09 0x1c0c24989290da2 0x4845f085a10c8a 0x332416480a28927)) (q (w 0x24a617d85628da3 0xedc2d0854f0e7d 0x1b444948e970a9f 0x24a61fd85a10d86) (w 0x24a455b879f0ac5 0x2f842d086c30a12 0x31f4009800d0242 0x24a626e849301b2))))) (q (q (q (q (w 0x394c1b986b70c59 0x25ba497c0d9036a 0x315434c8a8b0436 0x10406c8e11125e) (w 0x24be0d8897a8437 0x1044978d230435 0x2a2412b8c608437 0x24a402086d10436)) (q (w 0x36463e800d0026 0xfec2d086c30926 0x137432d866317c2 0xbcc0bd41218242) (w 0x8e41c589aa82f7 0xdcc6728a831996 0x1b0c0bd8c2f1aba 0x24fc12582f705e6))) (q (q (w 0x86e545869882f7 0xfbc1fd85bb02f6 0x137432d866317c2 0x267c09082f31c22) (w 0x6445108c0882f7 0x104284856307f7 0x2f8409082f302f6 0x158a090c5a1133e)) (q (w 0x7f4484817b9a46 0x24fc29385e91912 0x16843618e55154a 0xbcc1fd87ed0242) (w 0x8ac4e682ce8927 0x260a167c1fd0b22 0x1a0434c45098d86 0x24a635085328da3)))) (q (q (q (w 0xf7c1ed821d1566 0x24a432d421d8d86 0x24a428e87529253 0x47436185e10ea7) (w 0xc024b4c2f705e6 0x1bc50f868f0c2e 0x2284254816c8603 0xa8c16989d1019a)) (q (w 0xdbc0a589df0602 0x18146fc8d23048a 0x4ea0b6c1b90342 0x348c0b683730f82) (w 0x5b60d086051bf2 0x2f0c1e682cd036d 0x175c557816d0722 0x384435586630bd6))) (q (q (w 0x25a429085270cb6 0xff4484850900ea 0x48c026821d127e 0x47424984a116b2) (w 0x1fb409085a10d86 0x356a0b6c2f705e6 0x12c3c2421d8096 0x1b0c484857f1dba)) (q (w 0xb3609180411be6 0x1fdc4af8bb70e51 0x253c2f582cd0e86 0x2d6417b85a10cb6) (w 0x48c20c855b0d86 0x5b402087ed0942 0x15fc4e9821c859b 0x14a449f892d1212)))))) (q (q (q (q (q (w 0x156c09182cd07be 0x48436184a116b2 0x8760b680410fda 0x274c0dd8bc91549) (w 0x5c484857f125a 0x48c02081210d86 0xb34670893e859b 0x8740b687ed0d86)) (q (w 0x1b0c0b68041059e 0x1d1450582be82db 0x21ac370814d0dea 0xcf41a28abd10d2) (w 0xcac19386810682 0x392c34b82a30382 0x42c12d82d90122 0xcac3a9896e829b))) (q (q (w 0x42c0a682d90b42 0x7c42f082f705e6 0x33a0a6c6c30bd2 0x1d643d081c180ee) (w 0x20fc25484b502e2 0xa8c118843f103e 0x20e441a828b051a 0x16840a688350422)) (q (w 0x1b0c2f481f105e6 0x12a40e0874c829b 0x5c42468a0b0eee 0x8c421f878f088a) (w 0x244145828d0546 0x2c0a6878b0f0e 0x48c01a802b1942 0x17a40f887ed0406)))) (q (q (q (w 0x10430286c3082e 0x16840b685bb0b1a 0x38c2f586d2829b 0x5b420b85e1029a) (w 0x30320a6c5a10d86 0x5b63e787d30a7a 0x70667d814b0a79 0x80e4638bb71181)) (q (w 0x2c6a0e0c5eb0382 0x52c0e088bf1112 0x346c45441c199f6 0x52c0e082119136) (w 0x1b0c29385e119f6 0x7062d0866109a2 0x1b0c5148247087d 0x89c0798cfb0382))) (q (q (w 0x198429385e10bd2 0x1fb42d086c3029a 0x9dc2658486829b 0x90402a8b350586) (w 0x1c8411281671912 0x1d74402877480ab 0x1bac10841c18eb6 0x37ac3f0421d82da)) (q (w 0x201443242bf8f8e 0x23f455882cd909e 0x3ba40e0821d057e 0xa7415182c30e5e) (w 0x70621e805f12f2 0x1f3c44d815b109d 0xb3e31e8944843b 0x1f4c6068d6f0fe5))))) (q (q (q (q (w 0xb3e774821d059e 0x84455187651181 0x121c30b82cf02da 0x70403380930996) (w 0x17ac00580751912 0x17a42f0822701e6 0x11144f788e680eb 0x70658d88890aee)) (q (w 0x2440e08203117d 0x5b62f5816d0422 0x70645f87b310a5 0x7040ad857702e5) (w 0x30320b9c8fd0122 0x5cc0b642038b2e 0x77a0b9c5eb0406 0x13442dd8a9100ea))) (q (q (w 0xff4294833300aa 0x89c079812116b2 0x149c2f487ed0bc2 0x53433083df09c6) (w 0x1d636185a1081e 0x18140b681730439 0x338c0f884d100ea 0x17a42f085290666)) (q (w 0x16840a686610a4e 0x38cc2cd40758d86 0x4b40c58a3f1956 0x32840158101106e) (w 0x72402086050796 0x8c4121826b04da 0x10f4239847908a6 0x134403a872b0e6e)))) (q (q (q (w 0x14a4199805519c6 0x3cc0908b5907fa 0x17a43f685e1044e 0x19841ef84e30a4e) (w 0x1b0c2d0840f029a 0x1560ad853c8057 0x166a015c02b1b35 0x9ec0c58d2306a6)) (q (w 0x92421e80591362 0x1d6071872b1452 0x63402d80cf0379 0x348c1d440cf8316) (w 0x33c45a8b6715ce 0x354c22c8cbf0006 0x1684322827704fa 0x2e4020831f081e))) (q (q (w 0xea2067c0d90c0a 0x1cfc59c88a915ce 0x168469188b512fe 0x36430280b90082) (w 0x2847a98dae82db 0x64413f80030546 0x33c0c5818d00c2 0xc7c20785a10c8a)) (q (w 0x5b403886050172 0x236c2de885a80e3 0x22b415780cf9182 0x27d43c341738c8a) (w 0x22da0b9c173114e 0x1be0c882fb00de 0x1bc0b98d390fbd 0x5b4038837304e6)))))))) (q (q (q (q (q (q (q (w 0x147435381f1063e 0x40431d80750172 0xf7c10586750242 0x18143f682010246) (w 0x81c0208a270f6a 0x138c17c80d90bd2 0xb6426885270bc2 0x1684207814d0056)) (q (w 0x14b419b406f8d86 0x1aaa038c6c30bd2 0x178203ac5210bae 0xcb403a81019252) (w 0x48433d86c300e2 0x1c6037865b0056 0x5b60c883d11811 0x216a080c6c30201))) (q (q (w 0x214c430885919ea 0x324450c41739d7e 0x348c4bf80af1bbe 0x846121843e8407) (w 0x5cc6f089c70fc5 0xf340c28d230e7e 0xa6c05d823104da 0x1ec16180b5090e)) (q (w 0x1b0c6b08a1b0146 0x1ee2d0845f081e 0xd0445880910f0d 0x377c0d082031432) (w 0xeb42a78d231946 0x348c6518ddf1c4e 0x4ea05dcce30b42 0x5e425483f1042e)))) (q (q (q (w 0x6f41b9819104e6 0x1f40c28cd30316 0x1814054804d0176 0x103c2d0807b0082) (w 0x32ac335407b99c6 0x134096807d8d1e 0x10430280a90796 0xd8c118826b04da)) (q (w 0x38c395843f0422 0x148403a85e300f6 0x48c1fe810107fe 0x39c55284a116b2) (w 0x340098d6d01c2 0x1c456b8c7d19c6 0x53401582d900de 0x4842d086c30fda))) (q (q (w 0x216c6c888708057 0x59a026c8e71182 0xbdc330406f9452 0x10ec48c407189c6) (w 0x1ee02d816680eb 0x2ee50d82410541 0x231c430805511c1 0x21ba071c8a90fc2)) (q (w 0x1f6445f88591b22 0x486774816a8203 0x16c205dc6c30175 0x17c22f412d8a72) (w 0xa6c13683ca8277 0x53636180410582 0x5ae00680130145 0x1e920b9c81f1071))))) (q (q (q (q (w 0x231a0bcc38b0752 0x239c4f782039572 0x253c0b642119152 0x3ce07982270446) (w 0x109a0b6c04105f5 0x25fa10ec041022e 0x21d2120c1910312 0x1e4c3ef42499a4a)) (q (w 0x25bc67f8dca84fb 0xb3e34c8a8b185e 0xb4e1b7814b05e6 0x30bc4b789e91b95) (w 0x1a64180c2151516 0x16842dc82d28657 0x27b2169c02b0f6a 0x11142d78d6f0dd6))) (q (q (w 0x231c52388c0865b 0x6a219ec72f065a 0xcf43ec88871112 0x228a19ec2a305ee) (w 0xcf445487350c82 0x37b416182a31dd2 0x1b0c673892d0b72 0xac6f683e10b42)) (q (w 0xd162dc802a867b 0x15dc3518a231181 0x16c42d785391112 0x1d8a1a9c48d0406) (w 0x22a439a88a3140a 0x32ac17d8ee906a6 0x12e41878b1686c7 0x228c2bb8957097a)))) (q (q (q (w 0x226c44e88a90e6a 0xeb632287cf10f2 0xd4c2598c4f11cd 0x173439f43538122) (w 0x1a2c1d6835307e2 0x30221a9c5a106c6 0xd8c1a9819109e6 0x10430283450b42)) (q (w 0xdbc0a582d3067a 0xac32a87b51bda 0x80c4fe888885a7 0xcf604887450f82) (w 0xcf44608a8f11b5 0x303219ec5a109fe 0xd4e3e787d3151e 0xbea19ec5a1067a))) (q (q (w 0xcf40c88c0909e6 0x91c11f80410c0a 0x37b42d982d30462 0x2362169c02b0f6a) (w 0x16842b1833d972a 0xcaa1b1c97f1a46 0x132c24389070d46 0xc42e881cd0afe)) (q (w 0x10451c829b0276 0xf842d086c306c6 0xbcc17b85c50b66 0x9e463c83610f6a) (w 0xe5c207865504f6 0xac6f682d30722 0x1f209dc02b0b72 0x8c41378135086a)))))) (q (q (q (q (q (w 0xdcc4ce836b0152 0x1cfc19e866309a6 0x168402086050372 0x33ec3138d230b8a) (w 0x1f60158ded0276 0x138c32f866309a5 0x2fd41b581cd06e6 0x1684361807d047e)) (q (w 0x4ec67d86271a46 0x230203ec02b1bda 0x222435a8a8f026e 0xff424384a912ae) (w 0x17ac2f886630cde 0xf8420786ab0d4e 0x16841f885c50b66 0x155c31084868153))) (q (q (w 0x9bc30280a90a72 0xdac118823f04e2 0x1f425d839708be 0x4ec2e283e10b42) (w 0xac1a2840f1bda 0xac6f6813b1332 0x10404b8ede80fb 0x32b406f8c090e5e)) (q (w 0x2a667d86c30322 0x1684054807d059d 0x37b409d8cfb0296 0x228a03ec02b068a) (w 0x22844548ae7142e 0xa1430280b910aa 0x396c5928d2312fe 0x33ec2d0807d01b2)))) (q (q (q (w 0xac1a28ded0276 0x364671407d8f6a 0x1f42a741378e06 0x54c0a6413b9a46) (w 0x233c34c414d8ab6 0x53403e80d9026e 0x2c820a9c02b1bda 0x55a0dcc51d0aaa)) (q (w 0x54c137c84f12de 0x53403e80d90b42 0x4ee09d802b1bda 0x5363e78d6f1c99) (w 0x6a43b68e2d0eb5 0x11146d086ea82a7 0x54c444857713da 0x15dc685895684e3))) (q (q (w 0x9e613888a90ec6 0x1c3c0358ea70809 0x15345b6898b0db6 0x16c422484410afa) (w 0x214505848f0b5e 0x231c3b3878b096a 0x220445d88bf1136 0x53413cc25b04f2)) (q (w 0x5a41cd8c71125e 0x1f42d0850d0276 0xac2dc802b1bda 0x8ec54784fe8277) (w 0x22942e68270829b 0xb6a0b4c7c7109e 0x228444481530b9a 0xedc0b4814d0fb2))))) (q (q (q (q (w 0xb6c2e68278829b 0x1f4c46388531b0a 0xedc2d9814d117e 0x4ec020893d0b72) (w 0xac6f685a10a1a 0x25ec0b6413b80fa 0x25820a6c1910b9a 0x4ec0c8814d00fa)) (q (w 0x22a209dc02b1bda 0x291c0804153859a 0x23820b4cee9009a 0x5a40b6c8c7065a) (w 0xafc39781531dd2 0x5a615182c30e5e 0x230213cc87d1189 0x214c43487671906))) (q (q (w 0x213c6c88864850b 0xa165d68284859b 0x3ba4142816d1151 0x6240a081cc82db) (w 0xa160d7807718b2 0x12cc42d8e2d11b5 0x38341c182cf859a 0xa140578d230b5e)) (q (w 0xb4e0b4816d0abe 0x1cbc4bf855f0509 0xb6e16688a8850b 0x103c361828505a5) (w 0x1f409d804102d2 0xa162d0802b1bda 0x253c169c1370655 0xa14136829b0ba2)))) (q (q (q (w 0x16cc2d086c302d2 0x4ec03e802b1bda 0x1343ed426d8082 0xac2dc826c850b) (w 0xbec2dc816c84db 0x4ec03e802b0b42 0xd0456642f784da 0x1f843e387c90ef2)) (q (w 0x80c3a2432d8f8a 0x252443443639152 0xe0e41c88530f16 0xe0c2bb87c10599) (w 0xcb4166c13706c6 0x9b409d807d050a 0xa162d0802b0b72 0x1e1c1b1c37b128d))) (q (q (w 0xeb641a884f10ca 0x1e2a20cc37b1595 0x20fa213c78f19ea 0x109c20c883919ea) (w 0x32e4429441986f6 0x10642ca8868884f 0x4dc1d684b3084e 0x231c54788e08833)) (q (w 0xfb446d44359152 0xeb420c885b1182 0xa74118832d086a 0x16cc36182850102) (w 0x16e403e826d0276 0x168417b8ded0586 0xd7421a42858056 0xb36166804c85ef))))))) (q (q (q (q (q (q (w 0x16e417b83ad0122 0x24f41968c090b66 0x1f401585a1050a 0x9b609d826d1812) (w 0x372c340875f151d 0xa1649e859f1516 0x1f4c3e386c11819 0x4dc34c435d8f9e)) (q (w 0xdec67a87da875b 0x1f843e387c9181a 0x364470f43ed8fa6 0x21a471c88648833) (w 0x5a44dd44198832 0x33a21ac5a1040e 0x21a421a893d1d66 0x191420c85771136))) (q (q (w 0x216a067c31f0b42 0x33c20cc84f084e 0x33e2dc83e10b42 0x5a414f80810421) (w 0x33c0018605040e 0x4dc2d086c30c8a 0x54a067c5b9063e 0x40402682af1baa)) (q (w 0xdec4a683a882d3 0x4dc18f80030172 0x2bfc58b43a99812 0xc1d4868b10a6) (w 0x302406743a9927a 0x321402040cf87da 0xaec3a843ed822e 0xafc213c7c90fb6)))) (q (q (q (w 0x9b41f680ce886b 0xac6f6807d0276 0xb1c3618d4a80fb 0x4ee0888c6e819f) (w 0x188a136c9070ffd 0xf8438f83310456 0x168405041f983f2 0xfc40b480028893)) (q (w 0x1f2001c7030c8a 0xc05c43f19696 0x8ac5ff8b870c0a 0xfc42968d590bce) (w 0xc7c10e82011812 0x1c0c03e85a10d86 0x20b2001c02b068a 0x1f1441c883f0b7a))) (q (q (w 0x5a417b421d906a 0xac2d98c09068a 0xac2d9835d0b42 0x32643c341698b42) (w 0x5a43e1886886bb 0x1aaa0b4c3450b42 0x17cc1f8c72d0a42 0x5a430282d308b3)) (q (w 0x1c0c03e85b30b42 0x5a6001802b068a 0xa8c16386b10eb1 0xb4e0408085053e) (w 0x1a6410a8cdb1b95 0x391416987030436 0x1c0c21c87031ad2 0x318409d81c88437))))) (q (q (q (q (w 0xb1c2af804717fe 0x116410d872f12fe 0x1b0c0b4804103fa 0xd1403e83e10b42) (w 0x28520b4c0030056 0x16cc195421b8376 0xac1a285a10e06 0xb4e03e84590006)) (q (w 0xcae434835b10dd 0x5cc1adc42d0d31 0x1f1452b877882e7 0x12cc15781730873) (w 0x302419587030b42 0xc9c16c880082e7 0x2a3c4a3828306e6 0x2104085871b0682))) (q (q (w 0x1f6c46088db0f22 0x78c2d9832b02e6 0x5a4015834500fa 0xb4c02087030c0a) (w 0xc2d081ab0006 0x1c0c16986050082 0x5a62bb88a88217 0x10e20b9c35d1069)) (q (w 0x1c0c15781730122 0x5ce2d08cc31812 0x6ae3ed80911145 0x104302810b02e6) (w 0xc38185a105a6 0x14cc26e81028007 0x6e420b8045028a 0x391c1b080a302d6)))) (q (q (q (w 0x318422c8bff053e 0x1684361839f13ee 0x38f46ca81e307c2 0x10416283cb0056) (w 0x3a92081c07d0006 0xb140f186c313ee 0x5ce142826e8217 0x35741c38bd10381)) (q (w 0x88c1e58373073e 0x148433185e703e2 0x5cc2f98aef0d4a 0x3640f186c305ee) (w 0x1d420b9c5a10eae 0x1f6c3f083871576 0x5cc3e780af181a 0x16cc2d08645043a))) (q (q (w 0x1f4085875701b2 0x1f82057c0030056 0x1f4c60687db19ea 0x40c3cf80ae8217) (w 0x1afa057c07d0006 0x200407983730726 0x116433186550bce 0x17cc57786a50a42)) (q (w 0x2bc0f185c50d86 0x1684015807d0006 0xf340d983f480fb 0x1f41fd817b0726) (w 0x2bc00181030b42 0x2084001c02b0b72 0x1f629483328057 0x1ef2057c51d0e11)))))) (q (q (q (q (q (w 0x1d2c51b87750366 0x14e428e8771079a 0x1c243f088c71152 0x1a62079c0030b42) (w 0x1ed40798103985e 0x6440d9817a81e7 0x19c41fa8319079a 0x5ce18c83cd0322)) (q (w 0x5cc65b81b50241 0xc641e681910b42 0x2cec47241738006 0x229c76687950fbe) (w 0x5ec35686d082f7 0x1dfc0cc8c228373 0x5ee0bd81b91072 0x5ec3e789930b25))) (q (q (w 0x6441b2417b8d5a 0x1c2428e8771079a 0xc2d080f302f6 0x23045db88be8373) (w 0x17ac0dc889b14fe 0x5ec384851d1256 0xc2d080f302e6 0xbb41c78d6682f7)) (q (w 0x23c440a8dca8373 0x25bc54589930472 0x3cc35685a10d32 0x5ec0208cb7130a) (w 0xb3a079c00302e6 0x16840798d2311e2 0x5ee5fc890682e7 0x348c02081730b5d)))) (q (q (q (w 0x214a0b9c0f312fe 0x5cc43487af144a 0xa8c079897f057e 0x70618b8bc882e7) (w 0x22a469187c111cd 0x3cc4bf85a102e6 0x16cc2dc830082e7 0x9be55282238d32)) (q (w 0x19c4339831b1792 0xc2d081730507 0x5ea0b9c0f30e06 0x50c09f862b08be) (w 0x2a4c72a8e47049a 0x1684338831b099a 0xc0f681e9081e 0x7043cd417b8082))) (q (q (w 0xa1632f81c189c6 0xc0b982ed02f6 0x1474294814482e7 0x1684111865a828b) (w 0x19720bdc0f30e06 0x5ec0a283130446 0x1c0c00185a1130a 0x514137417b81e6)) (q (w 0x5ec33886730636 0xc2d08173018a 0x522062c0f30e06 0x51a0b9c13f0a46) (w 0xc4c32f851d0a52 0x5ce00181730636 0x26ac11c88f102f1 0x54c34c8c2f1326))))) (q (q (q (q (w 0x3cc4bf87030b42 0xbb414241539a46 0x104001898502a6 0x3cc06281bb0546) (w 0x50c2ac804a818b 0x2a4c3cd8e47001a 0xc6c18a81e5099a 0xe2c1e141538632)) (q (w 0x1a6461789ab0472 0x1c0c00180c50ce2 0x31607982a312fe 0x5e600182ed0381) (w 0x2c8c32f8e5502a5 0xc176817302f2 0x3c608880f082a7 0x1c0c00185a10505))) (q (q (w 0x5b20bcc0f30376 0x25fc2d0817911e2 0x3cc0dd81530082 0x5b6381822282a7) (w 0x5e600184e317d1 0x5b607985a102d9 0x2ff4316878102a1 0x10c11881e106a6)) (q (w 0x2d9c05a8145053a 0xbb4189851d0a52 0x5b432e865b05b2 0x25fc00185a10d86) (w 0x54c062804101e6 0x5b60bc8d231566 0x10c0f08bfd1205 0xbb41898b67028a)))) (q (q (q (w 0x16cc32e865b05b2 0x25fc00185a102da 0x54c062804101e6 0x26140bc8d231566) (w 0x18b43f48422828b 0x54638181511ad2 0x14cc05a85dd053d 0x1e6c27180710222)) (q (w 0x3142d086c302a2 0xc6418d831502a6 0x19c46918e130a72 0xc0a286630082) (w 0x19c447c80f312fe 0x1c60018041028a 0x30bc4d589f30471 0x1b344bf87030e72))) (q (q (w 0xcf205ac07101e6 0x348c001867100e2 0xe2c4304071816a 0x17a205ac9c70f46) (w 0x1b0c2dc8a7f0a4e 0x1040488315059a 0xc17680f30502 0xd6c02640c58b42)) (q (w 0x94c21f821d0656 0x244062820d0016 0x7942d086450502 0xbb4079870303d2) (w 0xe0c463404d8006 0x20bc402882c818b 0xe9416a885e828b 0x21220a8c577100a))))))))) (q (q (q (q (q (q (q (q (w 0x15dc0a281511c72 0xe9464088ec82a3 0x121c0a8884710ee 0x89415180c90c56) (w 0x1b40c6818b0282 0x7a42d086c304e2 0xbb4207807103da 0x2acc17783110626)) (q (w 0x1343028003062a 0xc9a0a8c0f30e06 0x21a43c584850682 0x82450d41539072) (w 0x2040a9815103c2 0xb642d086c3059a 0x23c455982ef05da 0x3cc381804d0c0a))) (q (q (w 0x2c020a9c003062a 0x40434c81450906 0x381443b41018e06 0x5161518101108e) (w 0x61c10481af0536 0x7a412b816703c2 0xbbc188831305da 0x62a0b6c3151566)) (q (w 0xa72029c05300f6 0x62c0d78057028a 0x4040814145830e 0x5040b182a3035e) (w 0x5b40298703028a 0xbbc188831305da 0x214c1a188c480a7 0x14c41c8869118e)))) (q (q (q (w 0x1b0c4788153130a 0xbb418a840f00e2 0x1c0c02686050006 0x3cc39c410181e6) (w 0xb340a887148207 0x7c417685a10d86 0x13430288f10202 0xc18a80f30e06)) (q (w 0x4044c280528203 0x103c03886c311e2 0x1343028003062a 0x20e2026c0f30e06) (w 0x2614062405384f2 0x231c429837b00a6 0x3cc381804d10d2 0x13600182ed062a))) (q (q (w 0x3cc2d082db1135 0x61a062c00305da 0x134062410182c6 0xc4417781010322) (w 0x1c400182ed0626 0x2614196404d881e 0xc54176804d1ad2 0x13600180f30e06)) (q (w 0x1f843e3837b0215 0x1a643d887d8818b 0x42e62f85b3151e 0x116c020824d1af1) (w 0xdac0a582310216 0x35bc062839506da 0x1c0c3e787d30f92 0x42e0b4889a818b))))) (q (q (q (q (w 0x166426889b51b95 0x30bc2bb81459636 0x1684081896f1516 0xc1ca836d0296) (w 0x2c8a0a8c04d00e2 0x2be0018151015e 0x251c33889850f15 0x231c429837b00a6)) (q (w 0x134062883910d2 0x168400180f300e2 0x11145384053815e 0x25ba0a8c6d7153e) (w 0x134428e81510d4e 0x134062865d0cbe 0x168400180f300e2 0x5120a8c103015e))) (q (q (w 0x19c44b78c6b02b6 0x1c402680c502a2 0x2bc2d0800301e6 0x38a062c0530206) (w 0x197432f85b909a2 0x14c2bb8c2f0ce2 0x16840578103018a 0x2612029c04d0006)) (q (w 0x5ca057c0030ce2 0x63433980791d3e 0x1340f687710cbe 0x395407e872f0322) (w 0x3cc0298c09015e 0x2f24207800300e2 0x14c0c88c0901fa 0x13600180f300e2)))) (q (q (q (w 0x1f2029cc0908b5 0x1c6026800305d2 0x3b3401585b90751 0x27fc0b780530ac6) (w 0x1dc458186611caa 0x11ac3818c0900e2 0x13418f80d905d2 0xe32285a10006)) (q (w 0x3152015c4c70541 0x14e17d804d996e 0x1c630784f90c29 0x1f653a891d0ce9) (w 0x2be23380d90065 0x31643884b310c9 0x1cba071c4b310b5 0x329a079c1911262))) (q (q (w 0x93c47441038ce2 0x16c42578e6c828b 0x95448f41519c26 0xb1c66741538a0a) (w 0x38409f41638586 0x25d434c40e181ce 0x2f542f6869e82d3 0x285c1df85810b4e)) (q (w 0x1f6459e86690cce 0x1f543df87cb04b2 0x307a0b6c7db0f92 0x25c6a680df01c2) (w 0x24c4023871d0c66 0x5b2070c19102c6 0x25d439687df04fa 0x4ec0a486d91272)))))) (q (q (q (q (q (w 0x4c02387e118de 0x644498897f01f2 0xa7a0b7c09b02db 0x3846a6816f03fa) (w 0x5220b9c16306e6 0x11fc264817d0862 0x5b46a780d30196 0xdcc07081730c72)) (q (w 0x58c498897f008e 0x37fc3ed40e18322 0x1f243f0816f0776 0x26c3ec81911262) (w 0x382c04b80930e0e 0x20c0c3416d8f9a 0x1f5c6a6815d01f2 0x58c02380d30f9a))) (q (q (w 0x8bc07c81fa8107 0x13241f984310292 0x11fc03680830c72 0x3840b680d30196) (w 0x11c3e687d712fe 0x20e0c881631262 0x38660483930341 0x3840c883cf1811)) (q (w 0x3841648c0881c3 0xe3c1c88cce81c3 0x5b61648931079e 0x20e07081e50105) (w 0x5be0c8816d12fd 0x2df463188070e0d 0x5ce1aa8281124a 0xca41de83b90ed5)))) (q (q (q (w 0x1c1c021813f020a 0xbac17687c5140e 0x9640c882d905ca 0x39d20bcc0fd0f92) (w 0x16dc20487cf0c72 0x22344c9417b8fb2 0x1c1c0bd874919de 0xdb4118815d0fa6)) (q (w 0x1f6c636817906d6 0x1f643f0819102da 0x20c2c18b7b02e6 0x386070816f01fa) (w 0x9fc68a8d3d0c51 0x58c667823f00ee 0x5cc0c88b7b01c2 0x20e0b780830b06))) (q (q (w 0x2ee2070c0f913c9 0x5be04b816d8086 0x2e8a0b9c6a70fbd 0x100c3024179822e) (w 0x53c71787a282f7 0x121a0c3ce2710a6 0x66c75641bb80be 0x129402f86de8337)) (q (w 0x2ba0e0c91112ca 0x7ee00386770676 0x82617a80e51301 0x14c2106c5b91ad9) (w 0x87600184dd0aaa 0x103421b85d516e5 0x88e31785b90006 0x340a112c5410a2d))))) (q (q (q (q (w 0x55c424422f8c5e 0x9561168efa84a7 0x208a12bcd4b127d 0x150c2c542598c6a) (w 0x36440c878310e2 0x1d7440c8783032a 0x13dc302419581b2 0xe425388491436)) (q (w 0x17a42d98489004e 0x8bc43780990c6a 0x9be06c84150416 0x1814138ca0f1435) (w 0x65404c826f0172 0x82c20a822f0f92 0x122401389ad0c6a 0x26606c87ef10ce))) (q (q (w 0x2640cac489031d 0x9be06c8c088133 0x335213cc0d905ad 0x34ac2db42838b0a) (w 0x19dc0c7428595d6 0x82c20a822f0912 0x63e105833b050a 0x3a142c5771699)) (q (w 0x2c0c78d0913c6 0xafe31c809f040a 0x3ba166cd231c25 0x13d405a82cd185a) (w 0x24dc03f40b5815e 0x1c8405a8507180a 0x3c0456c81bd073a 0x3642448027057e)))) (q (q (q (w 0x63c684800d0132 0x18e404f82050016 0x30c0c1407f84de 0x183457540b58192) (w 0x36416b80b5068e 0x18e404f829f0742 0xc4c56c89bf03ca 0x1c8468482050662)) (q (w 0x27c10286391436 0x1fe0c7800b00fe 0x150c2178d890ef1 0x1fc1668bbf0a22) (w 0xcc416c826f015e 0x8147388205031e 0x356419a841280ff 0x2d6575820b0016))) (q (q (w 0xd1c254826f0259 0x20642b083f708ba 0x82c11780b50be2 0x9646d584150016) (w 0xcc432a86a6837b 0x6f60de8aeb0416 0x2bc003807f02f5 0x2c0068099037a)) (q (w 0x122401380b5031e 0x1fe2d08ac8800f 0x293205ac2af0c85 0xe9c2ec417b83ca) (w 0x18420c7c2af076e 0x29543ed41bd95c6 0x37943ed41e58fc2 0x32242958c7c84b3))))))) (q (q (q (q (q (q (w 0xafe1bd8af284df 0x323c5ec80351851 0x7dc1fe42cf991a 0xb4e0018a0c83ef) (w 0x7de2088c9b03ed 0x7da16accb910d1 0xb6e0018b1d09ba 0xb961cc839b0031)) (q (w 0x1af217bc24b16b5 0x162a180c7e70762 0x38845a143138a72 0x6f61268633037a) (w 0x1c0c06c83b31085 0x8a41e8403b8076 0x109410f861c8453 0x162c2788643134e))) (q (q (w 0xab4260804f1282 0x126430a404f91f6 0x2db2156c6c3053a 0x2924092431588c2) (w 0x2ffc04e8065040e 0xc1a18bc57b0026 0x24c28a875d096e 0x21946428dab0cea)) (q (w 0x21b443182f10056 0x21c4103891b0c6e 0xae6d680d9049a 0x219c3e4810d0e31) (w 0x364433854301b2 0x81c1738ce8821b 0x36440b802b1b5a 0x72c0f48144849b)))) (q (q (q (w 0x218c5cd824d05fa 0x24746d68637040e 0x205c015810d0f06 0x9dc4d8410d81b2) (w 0x2da4115813519da 0x364436851905d2 0x31ea126cdad040e 0x218c19b8dab028a)) (q (w 0x3646d68637040e 0xbc40f48ce885e3 0x9345cd820716b6 0x154419b42f18056) (w 0xbc4127813505ce 0x81c06c886d1736 0x2da41268dad0056 0x36440b824d021a))) (q (q (w 0x219467b84908057 0x177c1ff802b10de 0x1bc2086c0d9102e 0x3234086424d81b2) (w 0x81c040824d135a 0x36440b802b0b6e 0x81c49c844c821b 0x127c433424d8bbe)) (q (w 0x5941268c8d05cf 0x205c103802b0b6e 0x4d419b8db701b2 0x21b45aa810d053e) (w 0xac2db8637040e 0x3552086c0d9102e 0x37bc19b8d7d0b52 0x43411f836106ce))))) (q (q (q (q (w 0x18dc103886d10c6 0x36440b802b0b6e 0x43606c88171b5a 0x3640b2811905cd) (w 0x2194197875c82cb 0x5943f7809d0126 0x23742ef83ff10e2 0x2d6c040802b0b6e)) (q (w 0x321406c8817021a 0x36b2086c0d9102e 0x27c04e87ef05ea 0x59606c8817021a) (w 0x35242d989fd10ed 0xa6c5ff82310fde 0x21bc40b8637040e 0x93606c88710056))) (q (q (w 0xb9e3ae8d9f10e1 0x2564178c3ff065d 0x21c440b82a305ce 0x3643ae816510ca) (w 0x5960b2816b049a 0x12fc43a83130d51 0x3643ae84c10e5e 0xbc4432841110ce)) (q (w 0x8ac4ac8dad0caa 0x43443882d70b52 0xa7c5ad826b0eba 0x205c31b820702ca) (w 0x292408f416581b2 0x5ae03280130016 0x9c2126c08510c9 0x92c12942718102)))) (q (q (q (w 0x81c31b810d04e2 0x205c0b2808116b6 0x219c33f80d90056 0x7e4362402b81b2) (w 0xac43a82790b52 0xa7c5ad826b021a 0x18dc10381650102 0x932015c0d9102e)) (q (w 0x8ac4ac87c90822 0x81c040829f01b2 0x128c43241f98c6e 0x11ac4c0833902d6) (w 0xac0fc8ced05d2 0x2045ad829f04d6 0x81c431875d02ca 0x43406c88170c6e))) (q (q (w 0xb1c4108cec8057 0x43406c88170586 0x36440b8b690056 0x43625489c08057) (w 0x1fba0b2c6351939 0x46606c811b0232 0x7020b5c2d30075 0xb646d641f98822)) (q (w 0x94e103833a849b 0x193a0fcc63503f1 0xb7c36489f90ace 0xea135c6810cca) (w 0x15d44c5422f845e 0x20241e742718ae6 0x2cb213cc191070e 0x20d2169c3870b9a)))))) (q (q (q (q (q (w 0x1dca16fc759010a 0xea173c7df033a 0xb2c1e842f18cc2 0xc1e6cd803a85fb) (w 0xea189c65d0075 0x2f9c01d431b933e 0xca61638cec864f 0x25cc195c0b90055)) (q (w 0x1a2c1628b9e865b 0xcbc194872e865f 0x218c4eb82568653 0xca41e8872f19da) (w 0x95e17681910d86 0x644097897b0341 0xf44409892c8653 0x5bc49f432f8d86))) (q (q (w 0x25fc431857f0586 0x95c194832f0e5e 0x67c17681910d86 0x1d341c9827884af) (w 0x95c020812f0342 0x4be1768199033a 0x1f9c097800302d1 0x1e0a097c19105e6)) (q (w 0x3a45f24169841e 0x1fbc1b98c6f167a 0x33c4eb8a8310e2 0x218c67682c7008e) (w 0x20c0cf894b10ee 0x1b0c397897f0152 0xe547514083825e 0x4bc041867112fe)))) (q (q (q (w 0xf4456082e28107 0xbea041c1910106 0x20c60481a10fba 0x2a60208c088107) (w 0x6841c9814d1001 0x4bc04180410152 0xb4c0cc8dd68107 0x6440d082fb070e)) (q (w 0x10460480410153 0x20e46868a16825f 0xf34420837318ae 0x36449888d10ff2) (w 0x95e15386870322 0x20e41bd8cf51081 0x20c46887f9105a 0x95c19682a70d0e))) (q (q (w 0x1cba041c003025e 0x36b45b482e902c6 0x95c196819f0106 0x58a041c12f0006) (w 0x4be6d68b6905d2 0xb0c1638d7f02c5 0x1ed4041869882c7 0x95e22288da8107)) (q (w 0x10213cc7b50d31 0xb0c2fd42d39dd6 0x259a171c6c3058e 0x69c12c42ed8d86) (w 0x1f243f087510f8e 0x23bc43a41a78ef2 0xb7c40f42598f6a 0xca64c7874885bf))))) (q (q (q (q (w 0xcbe05782130065 0x102a19ac5b90ced 0x16e4081433d86f6 0xba6174803a8207) (w 0xea177c2ef0075 0x197c01d43438ce2 0xd4e2dc803a868b 0xea1adc6450cf1)) (q (w 0x19142db435d927e 0xd9632a803a86c3 0xea1b3c6590075 0x1914273436b8ca6) (w 0xe1e26e803a8707 0x13a21c7c4e10075 0x138c01d43918c8a 0xe8632b803a873f))) (q (q (w 0xea17fc64505fd 0x19bc01d42f385e6 0xbd617a803a874b 0x26a21d3c9870075) (w 0x29cc01d43a98c8a 0xede581803a8763 0xea1dcc64516a5 0x2f8401d43bb920a)) (q (w 0xefe5e2803a877b 0xea1facb410075 0x2f7c01d43fb8f52 0x102e384803a8813) (w 0xea207c8250075 0x329c01d4413987e 0x10be3228bfa8847 0xea21bcd2b0075)))) (q (q (q (w 0x2e1c01d4439953a 0x11666f1803a887f 0xea22dcb230075 0x3a5401d446195ee) (w 0x11ae326803a88cf 0xea23cc6fb0075 0x191433b44859d22 0x126632288908927)) (q (w 0x1c8a24fc72b0075 0x191442544a18c8a 0x12ee6b6803a8947 0xea25fc6450ad1) (w 0x396c01d40298052 0x1336541803a898f 0xea269c56b0075 0x397c01d44dd8a0a))) (q (q (w 0x138e584803a89c3 0xea273ca5f0075 0x2acc01d44e98a8e 0xe601c803a89eb) (w 0x1b5227bc6450a01 0x191435944f98c8a 0x135e26b803a89ff 0x27aa26ac4d50075)) (q (w 0x19142e945018c8a 0x141e4cd803a8a0b 0x7ea232c64508c9 0x54c01d41fb8c8a) (w 0x6e60dc803a82a7 0xea001c0030075 0x88c01d45099b22 0x836106803a8447)))))))) (q (q (q (q (q (q (w 0xea137c26f0075 0x87401d42db85b6 0x826104803a843b 0xea109c2130075) (w 0x20c01d412f825e 0xcbe197803a8107 0x1a6201dc1030075 0x2c5c3cb41038d0a)) (q (w 0xb1c16180148a2b 0x146631b8e768a2f 0x147662c81670311 0x2d5a147c28f0c81) (w 0x1a444224521897a 0x211470886908a4f 0x14e466f8e128a53 0x14a42ad81a10f42))) (q (q (w 0x14a60c987c48343 0x14b641684bf02ad 0x14ce0198e110dd9 0x4f406641a18342) (w 0x149e35e85268a7b 0x20ba2a0c57115c1 0x153e0cf8547879a 0x315c6c1804713cd)) (q (w 0x20bc3ac81810732 0x67c0ce854f0efe 0x1f140d085410332 0x60641e883311ee) (w 0x1f120d0c1990f89 0x34b41824541833a 0x14a43d044f389e6 0x31e06381488a53)))) (q (q (q (w 0x360a279cd9509e5 0x14a41fc882f196e 0x15461fc882e8a9f 0x34a2abc0fd1b06) (w 0x15422a7c1910a9e 0x14a40c8817d0792 0xfe41e8882e8abf 0x360a061c0c30322)) (q (w 0x2ac2a885618732 0x20cc41e814911ee 0x32c2ab85290322 0x14a40c8854f0186) (w 0xf246ca8c568157 0x2ac05e83f9105e 0x32ea05ec1910a52 0x14a40c880d50ac2))) (q (q (w 0xf246ca82e48187 0xfe441780c30166 0x14a441e897701ca 0x64409f802f017a) (w 0x60401440b38156 0x25402d8125030a 0xbc059801300da 0x14a40c88149027e)) (q (w 0x157c06a40ab8156 0x2ce05580bd0322 0x2ac05985570a51 0x2ce139839c8157) (w 0x11c2948c570aa1 0xfe42a340ab8156 0x1d62055c0ab0322 0x1dfa055c0ab0a82))))) (q (q (q (q (w 0xf42055c0ab0342 0x12fc01440bd8322 0xd4c0de40c3926a 0x6060d98b2e81cb) (w 0x3402029c0530e5d 0x9b20d0c011002e 0x67400e41bd8036 0x40e1d98102803b)) (q (w 0x3b42136c931199d 0x20e21d9c8470156 0x2c5c47343f98886 0x116022813e8a53) (w 0x7b428386cb1e6d 0x1a143c6883c8a0f 0x17143178dc48a83 0x15022a3c1eb0b92))) (q (q (w 0x141a2a0c5c70b8a 0x17142a385410f1a 0x22f2283c7390b8e 0x20441bd88cd19ea) (w 0x7ac0f681e719da 0x141e28388c910ae 0x150641e8681192d 0x227c6c783d90e81)) (q (w 0x1a0c46a88af178e 0x172c2e284390cfa 0x150446685070b8e 0x14e42d543d98e72) (w 0x22f43a084b30aee 0x22bc46a8c9b113e 0x36441e86870d02 0x7ac0f3881107b2)))) (q (q (q (w 0x79e466827903da 0x34020f5c393079d 0x28320f6c72f012a 0x3a40178dcd0ef6) (w 0x12241c8803887b3 0x1f7c4c782248873 0x139427d86a70fa2 0x3a42688105188e)) (q (w 0x65433e8172844b 0x89428f838709f6 0x181431c84b082e7 0x1f6c21382af122e) (w 0x79c3e48489004e 0x181475987e0884f 0x9c48b84b10c72 0x168406c87c90912))) (q (q (w 0x1f1c0d381e70fb6 0x194031838309ce 0x5cc08b80d91812 0x3a428f80890e0e) (w 0x69e1ef82250a56 0x1f6414b8349009d 0x1d441ec84a70c62 0x1f243df87cb0faa)) (q (w 0x1f6c08b8c091c36 0xf7c06c8173084e 0x16840d385530c0a 0x3a428f80890e0e) (w 0x122401382250a56 0x25448b8346809f 0x5cc0d3804f052f 0x147c044852b0e0e)))))) (q (q (q (q (w 0x79c07483df044a 0x292404a86de809f 0x5ce28f808907be 0x77442682d70535) (w 0x18e404e882b0392 0x22406c80e907be 0x1df40b241a78a3e 0x276c33581f1189a)) (q (w 0xe40fc84790952 0x147c04489010102 0x9c0d386050d1e 0x13c0b980d90912) (w 0x16841dc85a107be 0x7e40b984cf0a3e 0x29242d0851f07be 0x1d9c380875a82e7))) (q (q (w 0xe426783b8834f 0x122443487011092 0x129406c843d09a2 0x147c02785a10c6a) (w 0x29f416d422582e6 0x249c34c42d78a0a 0x28740d3803909fe 0x1b7c11282d703e2)) (q (w 0x13441ef8489004e 0x5cc31a84a5087a 0x3a4027851f0112 0x1945ad42258b42) (w 0x18d41ef8c8705af 0x1814074851f0112 0x12240b98027044a 0x89402f8674844b)))) (q (q (q (w 0x147c04480e907be 0x1c04424422582e6 0x1a9c25043d990d2 0xe1c1b084fb0a3e) (w 0x16841ef84a5122e 0x5cc22a8225012a 0x22433a863503ce 0x22607483df0a3e)) (q (w 0xd1c254879d0b61 0xe441fb822f08ba 0x1c017811309ca 0x3a431a85e9039a) (w 0x2640cf882b0112 0x266044804f01d2 0x5ce02c80630309 0x1b0c063831710a1))) (q (w 0x311c26786af0082 0x22407484e509fa 0x3245b440c78132 0x13941a380c7099e) (w 0x1abc020809d01d2 0x27416b80990112 0x22404c86af0082 0x18f)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14967038066),(3,136903090692231),(4,15089733908562725388294),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,5387097863744825597983),(19,639039),(20,121510464962674),(21,12281446446),(25,14362787926),(28,999901933895303246),(29,136904969724018),(32,14966702233),(34,6235720156976914792583),(38,869294244153655329),(39,950373333110808606),(40,58033051563499017048899616),(41,12147884065),(42,3948013104425213583391),(52,105563317731361),(55,8781708649255476093074),(56,8781708649256550039720),(58,2631803753350576706432392227539197707133485192),(61,102264984453263),(62,7158160958848662446218),(63,15772344527),(65,1121524965041913889),(67,37887237383846363645360515631344091272),(68,7933050325029224898711),(70,310374242490502703344517289643383903584392),(76,7785458353092229783690),(80,13824688158),(82,113261375783055),(83,117659959230615),(84,12953255969),(85,12214255649),(87,14362820694),(89,864795044787683505),(90,508963937866752047),(92,122607827943471),(93,70730388533078430749868174),(94,12953452577),(97,1117014217448669303),(98,113262583226432),(99,8228198230208577724567),(103,1004398935513636999),(108,1581239),(111,864793943195303969),(112,56826413324833400894414988),(113,102260017848378),(114,129205167054962),(119,117657945636953),(120,64987511238522682488291475),(121,96218610008097),(125,64383048328715367900954771),(128,66497856892333821558685842),(129,942135),(132,1012654900665982928595003260938),(133,13825187918),(134,941311152100073486),(140,968374535333167168),(144,113260167823392),(145,1026919683100868776),(150,14563278880),(151,824254948807950366),(154,1026919682966642856),(155,1523775),(157,7932807100959110078600),(160,1071953480082743435),(162,589330490176081319124530413707),(166,1004408831386820641),(168,123315045737118949758746656),(169,70729097265501268822294642),(171,966715),(176,966711),(177,7084360469555918807073),(178,127557778923686),(180,105563317084184),(181,14430101618),(182,435807185773817442327222927495),(183,435807790716356108556700885127),(184,481935193209561117),(185,8117481711128026448011),(188,8597182656227613008025),(189,105565264421008),(192,106115422724241),(195,102265050619931),(199,4464621016580431929376),(202,1695862),(205,4169256927623446257681),(208,107215269806113),(210,85769423691809),(211,6862837358851237601296),(212,50582836731921),(213,113257214238735),(220,9002880405514828873842),(221,71334740861516985543000203),(222,564565645203929936007949082760),(223,20771540470983943131799324541116284994),(224,589326562052791450896692723906),(225,71939720181063231424790694),(226,23757406307),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(242,58830852063262),(243,229),(245,869297544232173725),(246,7637816817918155997217),(247,107214464712872),(250,8117432186374928293921),(251,589326562015884451400165900430),(252,8191327264458013270210),(253,963870936712274035),(255,8412557571358731853959),(257,128651182596171),(260,824254949479309426),(262,129203019341938),(263,10201079841),(264,128656685891598),(265,1017931176080760946),(266,136351656632432),(267,360331405596942367),(269,475423382503541968087664427144),(270,968391028141899890),(272,50033081294880),(273,1058464123422064754),(276,106114214789257),(279,129205905178738),(281,136351656575038),(284,1116992773615968284),(286,10994736881380184383498),(288,8117432186925086769185),(292,136352327729185),(294,12282355763),(297,136901748514991),(298,128102769434758),(299,1053903891563405387),(300,136352327458880),(303,118761685901462),(306,1053941280395296874),(308,37782289562225833249341471),(309,37783396492986988374745143),(310,7121253956603625078814),(311,39549117231542111155128222773744287858),(312,14315123812294747291714),(316,118),(318,1116998272918429726),(321,563012083009462301),(322,563016481593196635),(323,4462667441652123926058495919726737),(327,297139765567648832940522438690),(328,102816619552880),(329,968374535333167216),(331,564564738620434863205414740107),(332,9187482954240879911051),(339,14362001441),(342,71032730835097308901007530),(347,58639654268582988851150880),(351,37783322480813119646203930),(358,10469703712),(359,589328375810455753763212083368),(360,1053959970750283865),(361,1004420374916636815),(362,7084112736385598226464),(363,914331341415366795),(365,589324748627132507609573212274),(366,36271648728984866989113378),(367,579418204780531533265053859871),(369,68916999776635988869259406),(370,8412584596254762442899),(371,136349106503713),(372,100617462112370),(374,1004403334030155946),(375,99517816004722),(376,124258908258418),(377,102816619585650),(378,100617327632498),(379,842273747377438859),(380,837769598330101906),(381,10201727009),(382,106114483224721),(383,837769598262722675),(384,100067236380735),(385,282282671080314557490545287182),(386,8412557569709464420508),(387,1117016964482875506),(389,4612100385331395076128),(391,20771621605574722358532351492748804162),(393,134155586650226),(394,16617155269953007911884985071055224838),(397,124259109585010),(400,292766964282286097),(403,842266599142613106),(404,16644751390),(405,14966775872),(406,1004420377533669440),(407,124259176169558),(410,1117021915439612023),(412,532372856547274895651708911754),(413,136901748514982),(414,4612203982416677134367),(415,927784408554283055),(417,136905640812658),(418,134154512908402),(419,936862535504150670),(421,4787193422950786419182440184782988),(425,15772442738),(427,510087820219908679208912601166),(428,98967590600816),(429,134704402956403),(430,7158178972145177116786),(431,32438948806682),(432,15705333875),(433,4611978784842451247129),(434,134705409581170),(435,124808731189362),(436,5905842206),(437,134705409843314),(444,292766414190911514),(446,7121217917909726273660),(447,563013732276854829),(449,116562393710707),(450,62569069307998209798430854),(451,118211795902578),(455,117112149532786),(456,117661905338483),(463,118211661160562),(464,134704335839346),(465,292766414929133593),(466,136905641074802),(467,1121515066015146098),(468,1116998268691046464),(469,562982392705753130),(470,1523830),(471,3394610784961363705887),(472,1017928977057505394),(473,14564114486),(474,292759817121161233),(475,1121511768218574962),(476,8191327264458281631859),(477,129208187142258),(478,1121520566459342962),(479,1121525514261569650),(489,27203930336646697224339496),(492,7084387438920102051871),(500,14794739153262386675778),(502,122609976402073),(504,9187523506430882996393),(506,129758144315506),(508,100061464150048),(509,1099002568255373426),(512,1012665177679264893948108488729),(513,7919378479),(514,1468220762355195910),(516,8191327264456335057010),(517,136903694655602),(519,9150643531830118629490),(521,124259378307186),(524,927843786208788512),(529,1121530463406276722),(533,113811198918791),(534,294663884419202946561789394975),(535,134705007009907),(538,864793392700456990),(539,102816619225202),(540,67103279145448800263790738),(543,102816619479154),(545,819705165866516512),(548,122609975164958),(549,294653608033182348305372545055),(550,1121515066753458342),(555,128656887890123),(556,102816619503730),(557,1121511768487010418),(558,128656552321162),(559,128656686538890),(560,1121520564311597170),(562,134704335569011),(563,1017931175476478066),(565,53801811172330366824841242),(566,355825057190502431),(567,7600923335263932244000),(568,7084342435913606955041),(571,1071985919098724522),(572,129206173646962),(577,481935193209561105),(578,1121525511576952946),(581,481935193277063238),(582,43985767317518),(583,43985767284750),(584,43435675926542),(585,136353804116083),(588,963856090151149596),(590,75264413925606280041717929),(591,129206173671538),(592,1117016966831923315),(593,1117005965272440910),(598,118209782341785),(605,124255217016946),(607,136351656632435),(609,58337017233056073467043871),(611,968376736503881842),(613,14027440272),(614,58639839069350577887559794),(615,14295900304),(617,559616001109942325397215953010),(618,6936818045460558168178),(619,53801811172329814988398618),(621,282280555275775397087943393298),(622,846779546564911218),(624,58639839069354975934070898),(625,68915708536074926610923634),(626,117661972979858),(627,842273747041992818),(628,8412679166899403423858),(629,7084031653450363699214),(631,869290946088632353),(633,68915893003507416563916945),(634,16376160370),(635,136355885293683),(636,136904768389235),(640,119311172780147),(641,105561438167087),(644,4612199478817049763871),(645,73752592532275843088703636),(647,292764765259038750),(648,963856092365529116),(649,71939277558301698171453579),(650,684597177045221400),(651,8412526042863006523531),(652,1117016964147232910),(653,531472590289027094),(654,66497856892333821558620298),(656,2292159898610926715681485860773922),(659,1116992773884370998),(660,61578758783008),(662,1116994974384021558),(665,14362787955),(669,869298093518168209),(670,537328847096122236276697055372),(671,15052993573043837698114),(674,1053967119656853683),(681,8191286724913870004363),(694,50583642390554),(695,50033282596890),(705,851283145185796126),(708,1810588),(711,1117005969500602400),(712,127558516859049),(713,7919493182),(714,562999986569347103),(716,481935743771074586),(718,71939425199808280782037158),(719,64876488024095),(726,7600900817820719300686),(727,6174670880),(728,5906235424),(730,999917329071677587),(733,124259243778183),(734,282282671080404632232341659679),(742,106114483200145),(748,36574175367826899372212256),(751,124258102993071),(759,1621361843598065704),(762,7969930299079226892424),(763,1121530462131003561),(764,136355079848104),(768,486447588594638895),(769,999913480378261639),(770,11677450286),(772,7158160957197448724614),(773,810742502202245148),(777,7896048723000072126550),(786,307042076882487431396084695084),(788,1067481765285863566),(789,15906717868),(799,481917598876090382),(804,8633724777281293246507),(805,98967590600794),(821,216198623455862798),(822,13724936103172250435636),(826,873798942822842502),(836,15053083661530871545910),(838,869281050014130300),(840,8121114686),(842,5838979127),(844,966718),(845,589328375662890811123247399054),(846,927784408554381371),(855,117657945956491),(861,535990485312413728),(867,14351864145614343323654),(868,563016481593065532),(870,1116998272919207993),(871,15089887040847405711394),(872,8120680503),(875,414381199000559647),(877,3350797),(878,3350805),(881,14794739135668052885538),(882,14499591248083033849922),(883,14757935756351518720054),(884,58035154474294176209395738),(886,7718232126),(887,3186987),(888,12885868608),(889,3350827),(891,3350833),(892,118210050842771),(894,122060287795286),(895,14967029839),(896,409872651033993247),(898,3350845),(899,80273610948638),(901,3187043),(902,136904365760681),(903,3187015),(904,14942313105852063088706),(905,15052993570294320398402),(909,292764215570325529),(912,12483518599),(914,2434136767347830231678982132613144),(915,70729023284803661029752846),(916,80273610948720),(919,12886081569),(925,1116972981198831736),(929,1053922586415644778),(931,414381198463688735),(935,136352328237120),(938,869293696008462448),(943,9150639005139001606187),(944,7896057746692873887830),(948,1053955570891857998),(958,128100688592944),(974,136353804386393),(979,66498483964537087903039633),(986,63),(988,842259452384034928),(989,797195961876471822),(992,62128581632032),(1013,66496823744058005826723980),(1016,783718148544528398),(1017,481935743771099215),(1019,927821796849270862),(1020,117659959001207),(1021,963869287847886934),(1022,616563056342643179739413627014),(1023,65289927079803932852248712),(1026,562985691509030944),(1028,6641625096038660710431),(1030,12282355761),(1032,98967590600828),(1037,105559022370848),(1038,33853022344527157685223464),(1039,70729761325719340385222670),(1043,75264192524144450668519590),(1044,999917878961709191),(1045,116009685147786),(1048,837738256073703456),(1062,7932973750639742083210),(1070,62870636662092568835793031),(1081,68312536983925563128594566),(1090,8634004073577928196122),(1092,15704342621),(1095,851279297499168880),(1110,292766964349526048),(1121,4612194984014522097711),(1128,1053959972763656298),(1137,136353804714014),(1141,1425454),(1143,8120885310),(1145,43985767317574),(1146,117657945710681),(1147,1026942225639678146),(1151,136349643309145),(1155,8412692696941886718105),(1156,8412557569709195894923),(1157,48383880593439),(1158,48383880863775),(1159,9150657042630745587910),(1161,1026940026280878283),(1162,8412692696942423695502),(1163,8412670175645416308881),(1168,100063545024542),(1169,10469900381),(1175,869290946961055897),(1176,106114617516192),(1177,136351656632407),(1178,136353804632183),(1181,1818799),(1184,62128581246993),(1185,1017936125762134191),(1187,292766964819157017),(1191,136904768675993),(1192,292766964349403167),(1193,103912238383195),(1194,292766965087731744),(1195,50582903848991),(1197,1062978718434410635),(1198,707150362641645626),(1199,80273610948732),(1201,1103450635766685788),(1202,118211460325578),(1205,7718002743),(1206,136353804157047),(1207,1117005969500332110),(1208,1012669107979486760398422941730),(1209,963875885588340800),(1210,117659958960158),(1215,12886179873),(1218,136905573982361),(1221,14315123807345938333762),(1222,1117010367815278650),(1224,136347428249630),(1225,136351656632350),(1226,1058470171138973835),(1228,106115422896301),(1232,65289410557456870878118033),(1233,122060220686486),(1234,7516913696),(1235,508966136890007599),(1237,1116998272918937664),(1239,8412584596254762442891),(1241,3948013091778883608607),(1248,481935193277063182),(1250,8191291231261269811339),(1254,15973507238),(1255,292764765326147615),(1258,13825089566),(1260,824242854582894678),(1261,216198623187427342),(1262,70730277951709674915332236),(1266,56826413324833400558870668),(1270,9664438288),(1276,517946946456313882),(1277,6494024117452704669832),(1280,563013732679901276),(1285,43435675492366),(1286,1818831),(1288,102816283836477),(1289,58034896359533268515733537),(1291,563012083009683516),(1293,71939720181062681064751242),(1301,130300517449788),(1302,1071985919098216587),(1303,50033148026909),(1305,869298643206905886),(1307,50033684897821),(1308,1071960626908471438),(1313,136353804116058),(1314,684615868742893592),(1315,563012083009585200),(1316,118211393175694),(1317,1026942225639629000),(1319,966703),(1320,1121515067424448672),(1326,15772401839),(1328,128656685768782),(1329,12953428128),(1330,134698563764284),(1331,136353804116080),(1332,68915892953972218776461451),(1333,71939277553793147855814795),(1339,4612095881731566354463),(1341,7919591486),(1342,130855911104678),(1344,123617277192009961460531234),(1347,106115489833113),(1349,136351656632410),(1355,118211594543254),(1359,50583642456138),(1361,62129655578703),(1365,1117010364996706320),(1366,563012083009314833),(1367,8228090126223656927371),(1370,1053939631262097546),(1375,106114214789265),(1376,106115422724249),(1378,5903647236803349586055),(1379,927847082529128480),(1383,79168125919262),(1384,927847084743720992),(1385,999917878962176135),(1392,14563377184),(1394,67103352950408151153991754),(1396,14161469587),(1398,1925342),(1399,16711876777),(1404,68725584314442),(1410,614085362801592058547415859383),(1413,118209782366361),(1414,7158178974346951868550),(1416,360331405596811281),(1419,68725584363552),(1420,7969961827574884720778),(1421,50583642456090),(1422,118761685926095),(1426,1022419930287661190),(1429,999917328870326407),(1437,508957340729597977),(1439,70727916394618887042883616),(1442,100061799997494),(1444,8597155608787634299030),(1445,12282306710),(1448,999917878961135687),(1454,8191327264457341984921),(1455,66496823744058005491163275),(1456,869282699550007326),(1457,8191322758108935299207),(1460,12282364079),(1462,15052993573043099418649),(1464,118211392790675),(1467,136355885252797),(1468,999917878961684615),(1469,846779546028187787),(1471,8191327264454456033427),(1478,79172421263441),(1483,1026938926433222798),(1484,136904365957321),(1486,9187505488733100589209),(1490,9187478466586318659737),(1491,1117023564639969478),(1494,68725584298016),(1496,842273747780214938),(1497,7969754636150751019153),(1499,563012083009781839),(1501,842270998732841130),(1503,117657945735257),(1507,127558517186767),(1510,56825896815999337094086801),(1513,8781650092566125043851),(1514,123616834470152191827386402),(1521,851282596369686674),(1526,16712106153),(1528,114904870944799),(1535,1071953480082833547),(1540,12886147105),(1550,66497856761726133561598091),(1552,7516725281),(1554,58639839069354975732777094),(1555,4827792908710577778856812633768074),(1556,71939498950755776856178823),(1557,7651278878),(1561,9187505488733570433170),(1562,122105197422654854925770786),(1569,10469998625),(1571,119311374639250),(1573,589330189051575192122328989834),(1578,10470162465),(1579,7121294492848293650486),(1580,8117414157133615882380),(1582,7637771781922016583734),(1585,103366643761299),(1589,1116994974384054330),(1590,128651249950750),(1592,869298093920854161),(1594,508963937799643153),(1597,873796744135131270),(1601,4612194960923368357905),(1602,12282355862),(1605,49482385727535),(1606,124259244040358),(1607,8338896709048270700678),(1612,4169256924873861890073),(1615,8781708649255543324826),(1624,864759853837975584),(1627,106115020071065),(1628,563012081935835168),(1629,56825306493165181198278796),(1630,117659958960218),(1633,927847080649941007),(1638,62871558931738411075223692),(1639,98967590600734),(1640,837768498281513018),(1643,71939498793112749145948328),(1653,113262583201825),(1661,102816283992218),(1662,8781668110263102259334),(1664,864771402066083873),(1667,121510397894802),(1668,71937949244090909535092874),(1672,136349643128921),(1674,846779546028318867),(1675,508942495779250208),(1679,846779545893945483),(1681,1278045),(1683,999912930287337614),(1686,106115422920864),(1689,1026919682631098536),(1690,562999986703786015),(1696,62128313196576),(1698,67103352950441142543122578),(1707,1004399485672153223),(1708,1022435325195247754),(1719,761886),(1722,846779546430816403),(1723,66800715464475091397607563),(1728,113261912137782),(1734,927841582420713487),(1737,119311374590104),(1738,106114214731921),(1747,122060287959235),(1749,12282093703),(1750,12282380463),(1759,4612231017211802509372),(1765,1117021362663121002),(1766,932341339932188702),(1780,950310105017442335),(1782,124806650757288),(1784,12885639201),(1785,106115422871725),(1792,128655746220065),(1796,927840490828922958),(1798,13825163345),(1801,6174736416),(1808,1071985919098495146),(1810,10201464865),(1812,481917598943272974),(1823,32989308665882),(1825,67103352950441142543343768),(1828,1103488573884522677),(1829,355810761995763743),(1841,105565598990369),(1843,14942425704639981224002),(1849,837770148085809267),(1854,914281307998478367),(1881,4612194960923368480800),(1886,37783101309053013278023727),(1888,136353804632126),(1894,16643981405),(1903,8781492448434943303822),(1908,13825605713),(1934,508966136822898735),(1942,102260823253050),(1957,85769423413275),(1960,7600409874877357883424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32604c805f05ad 0x214c3d7823b06f1 0x61c2b78869117e 0x69c19083d8830f) (w 0x5cc0c581af06e6 0x18c0648605030e 0x9c21e845500b2 0x1abc06c84d10912)) (q (w 0x139427e8d07009e 0x22404c80c70872 0x25469340c981d2 0x18d42678512830f) (w 0x31c06484e50aa6 0x61c04c80e90112 0x22604c80c70192 0xed204cc1e7052d))) (q (q (w 0x2aac43a84790ebe 0x2d7a063c0af0cfe 0xbdc02040c9835e 0x62e05781878072) (w 0x1b5a0c3c489030d 0x1a9c462898d1d9a 0x19fc0c384fb09a2 0x13441ff8c470a36)) (q (w 0xe4427280950316 0x10f4380418b8912 0x1a64521898d018e 0x9c4e28bd30c0a) (w 0x36b2063c0d90912 0x126c103851906ce 0x134426780c70082 0x126c0c340c78c6a)))) (q (q (q (w 0x31a0c3c4890072 0x13ec0c581870d4e 0x41462384e50722 0x3a401b811f009e) (w 0x19d2027c0890a56 0x22401b804f07be 0x133c1a3404f81d2 0x117401a822e8113)) (q (w 0xbc005808907ee 0xe442728125006e 0x1172044c04f01d2 0xd400584a7045e) (w 0xfdc1c8802f006e 0x13c074812509ca 0xb8c2058ec0806f 0x18d401b80411aae))) (q (q (w 0xbc62383910112 0x12240138125014e 0xde0f3804f01d2 0x2eb4423407f80fe) (w 0x29e0d881848113 0x7da063c01d0e0d 0x7044158b1914fa 0xf7c31a852b0a3e)) (q (w 0x1aac4c841058b42 0x9c0fb84330d32 0xe1c31a85a10912 0x1df42f3411f87be) (w 0x37343028acf0fe2 0x245c3ed811f0102 0x3a42448027070e 0x704254804f0f8a))))) (q (q (q (q (w 0xf7c31a852b0a3e 0x47e0f380370b42 0x17ac25481e50fb1 0x70408f83610bc2) (w 0x147c2d083df0c6a 0x47e03f80370a56 0x61e463870110c1 0xd408e89850941)) (q (w 0xd840748465009e 0x25fa0c5c03700fe 0x32320b9c19102e6 0x1fc1b080370316) (w 0x69e1b383708317 0xb6c0328433178e 0xf7c31a81c1094e 0x69c64740658b42))) (q (q (w 0x194005809d00ba 0x19402d8a6a80cb 0x62c28f85a10c6a 0x19602780370a56) (w 0x18d40e084a90b5d 0x9ba04ec3df0b42 0x1a9c00a836b0582 0x21a45778a690816)) (q (w 0x348c46389ed1906 0x2a2c31a81c1122e 0xe1c2d088531182 0x2c08e809d07be) (w 0x14ac0c5806501d2 0x79c02780370a3e 0xd7c1928758834f 0x70632186490562)))) (q (q (q (w 0x210446d83251365 0x7c40b285eb0382 0x9c52480810e4e 0x154c302815b0912) (w 0x12240138701087a 0x10f404c41658b42 0x69c796870102ca 0x2741ef838709a2)) (q (w 0x1fc08f818b00ca 0x13c01b851f0a56 0x19425481f880cb 0xdc28f85a107be) (w 0x9e24480270d32 0x114402c8ccd07f9 0x79c48b80950132 0xdac49d8c8e80b3))) (q (q (w 0x65434082e70d4e 0x9c0c880ab00b2 0x3a41ef800b023a 0x14ac28f85a1009e) (w 0x41401b818b070e 0x9e01b818b070e 0x2c7201bc6351895 0x155434d404f804e)) (q (w 0x1960f385a10a4a 0x2ac41c8595108d 0x49204ac7c500ff 0x13e06c800b009e) (w 0x5c0d8808712c9 0x2660f3807308a2 0x114404c805b1491 0x13c0998139120e)))))) (q (q (q (q (q (w 0x2c08e8125002e 0xd12027c1e701b2 0xa40808be316ee 0x12fc0b0405b81b2) (w 0x57c06c805b0a4e 0x16e2aa855b0362 0x3642ad80c30759 0x6c40c18393014e)) (q (w 0x79c00b890700e6 0x49428f813300b6 0x13c06c800b023a 0x26634283ac80b7) (w 0x8a204ec2290291 0x364005811d0362 0x30e0f389ae814f 0x2c08e80a7150e))) (q (q (w 0x4740d8814901b2 0x29e02d80d90016 0x12fa074c1b114c5 0x622082c0d90d56) (w 0x1a6208fc0731aee 0x103421d4105820a 0x62403984cb07fa 0xb1418081050052)) (q (w 0x3a400a853b0456 0x6c409280170792 0x3f4098805b009e 0x2c08e80a701fe) (w 0x17d2039c1e701b2 0x3a626580c3081a 0x25bc54584830ee5 0x1a644c986811b96)))) (q (q (q (w 0x2641834105826e 0x114c03384870c0e 0x132c0528aef020a 0xff406c8ee9012a) (w 0xe4c061801701d2 0x6c4092893103ce 0x3f4098805b009e 0x2f8c005811d01fe)) (q (w 0x5fc06180d90726 0x3654053807302fa 0x2c08e80730186 0x5d404e404f81b2) (w 0x13c54381b10186 0x364005811d00b6 0x4546d381de809f 0x1ce0f383fc80b7))) (q (q (w 0x241a04cc1e71225 0x79c487409d83ce 0x660f38018814b 0x3a00ac1e70029) (w 0x79c47b400f83ce 0x3a60f38b9c814f 0x30a2082c1e7081d 0x79c5cb413383ce)) (q (w 0x48e0f38122826f 0x292a09cc1e71865 0x79c66b416583ce 0x5f60f381fe82eb) (w 0x34ca0bfc1e70609 0x79c48a418b83ce 0x7060f384e2834f 0x2320efc1e71211))))) (q (q (q (q (w 0x79c274408d83ce 0x21e0f3808683cb 0x245a09ac1e70269 0x79c3fe41f983ce) (w 0x1d60f3807483ff 0xb92112c1e7059d 0x79c28b422983ce 0xa5e0f384f284df)) (q (w 0x24ea0dec1e70379 0x32dc13641e78006 0x97a136c1b1125e 0x2be2013cb1d004e) (w 0xfea12fc3d707aa 0x125c68442b18826 0x1184038899503ca 0x18d41a984850bbe))) (q (q (w 0x29c4b24071840e 0x97c44a42c5804e 0xbd40e3425f9102 0x32ea167c3ef0636) (w 0xcb202bc06100ae 0x20ba16bc6850006 0x42216bc2d70656 0x35d2083c25f020e)) (q (w 0x17cc27c4109872a 0xb8e00185a285b7 0x2c9417883df0c11 0x10dc179815f02ba) (w 0xbde148885a85cb 0x944123817d0391 0x5f4149833682fb 0x3ea0bec6f904a2)))) (q (q (q (w 0xd9419840fb89be 0x32f4386820117da 0x1a520e4c2790006 0x36449880ab0602) (w 0x302400182a70322 0xb4c0f680a2848f 0x1045ff829f1aae 0x5240a380dd0d86)) (q (w 0xe9c355822d0456 0x6440f1800314a2 0x6c0d040a3848e 0x26c06981f901bb) (w 0xb8c07982c7008e 0x10449880410322 0x64412380a30aba 0x384c5c688e68147))) (q (q (w 0x28c0e485b1162e 0xb1c11586ab0a72 0x3cc361849c81e7 0x179a079c2e30082) (w 0x17cc3618201104e 0x91e3438278845b 0x1fe2149c0030561 0x14e422142b1962e)) (q (w 0xcc0e480a3048e 0x39c0ff43018006 0x8045a580070662 0x3cc6c98897045a) (w 0x2c5a073c3010006 0x72407385390146 0x1ed476040a395de 0x3ce0d6894081cf))))))) (q (q (q (q (q (q (w 0xeec08286a10845 0x2c5bc84170446 0x2bb20d6c3530006 0xe5c0f241c98006) (w 0x7fe00184e1072a 0x12e450085c3061d 0x23d421080ef0c32 0x83c70985af05a2)) (q (w 0x97c2bb80030656 0x88e1d28344841f 0x8b635582270675 0x6b401a8417045d) (w 0xde01b8a48835b 0x1b9458b84ed153d 0x1c5c0cc82210aee 0x11b44e0841b080a))) (q (q (w 0x239c49d86050356 0x1f6c01b88a3088a 0x232c01781150f22 0x2c00188c10a1a) (w 0x6b446d8417003e 0x389200fc7b504be 0x15dc10a8e130ab6 0x239c3da853914f6)) (q (w 0xc00f8b79098e 0x1a44d2401f9182 0x3ba2034c55b0a72 0x5c424687b70302) (w 0x111403487db0356 0x1814460862f11b6 0x8ca034c7b51146 0x1a436241718f6a)))) (q (q (q (w 0x1a60b884890006 0x5f20c0c411174d 0x18c64f417d9116 0x944317847906a6) (w 0x6ae3da86ec80c7 0x2102168c36310b5 0xcca180c8b3048e 0x269217ac10f05ea)) (q (w 0x1f6c06c8871033e 0xc1600184090a72 0xbd418280ef0a51 0x230406c8871033e) (w 0xc0618082f58fb6 0x8ce3da82f50465 0x15b217ac1110a61 0x2c6c4ab84db08c6))) (q (q (w 0x6642a4854d0aee 0x14c4088879111ce 0x230446580d70a72 0xe7c001850d0fb6) (w 0x66429440d78602 0x1e442ad82f4860b 0xe7c11980d7060a 0x1f6c46083010006)) (q (w 0x3c61cf80f081af 0xa22119c7b50515 0x1ed414642898f6a 0xa363da83c48517) (w 0xf0217ac7b50785 0x1ed42ec43018f6a 0xc1e3da8690860b 0x2218bc7b50b25))))) (q (q (q (q (w 0x97c1f4400984be 0xc8612f87108637 0x1c4a196c25f1315 0x97c372434784be) (w 0xd8e12f86c686bf 0xc2a187c25f061d 0x97c733430b8f6a 0xd9e12f862486cb)) (q (w 0xada0dfc25f037d 0x1ed447742b78f6a 0xdc612f8b6c86d7 0x14fa1bcc25f0e49) (w 0x1ed4134439184be 0xe9612f852084d3 0x5421d3c7b50da1 0x97c138415184be))) (q (q (w 0x97e12f831484e3 0x10f422283f511b5 0xf446968754862b 0x6940d188710ede) (w 0xf320d1c7b70322 0x69652883d1111e 0xd6416080411419 0x254c1e543ad8456)) (q (w 0x6a445183ad076b 0x6940da87db0ede 0x1aac35388e70cc6 0x14a429c840b1246) (w 0xed447341a98346 0x68a1d6c6a70cc6 0x14e4294819103d6 0x1d5417d43ad875a)))) (q (q (q (w 0x6440d18d2d1582 0x14e420581a48347 0x1d540d481b6834b 0x14a429c81a50816) (w 0x35120d4c3ad0346 0x6a456080ef0006 0x4d44cc8c630742 0x1a9c355822b06b2)) (q (w 0x14e420581a5078e 0x3641d681a30a52 0x15dc50886b6826b 0x390c1a288e70cc6) (w 0x68e0018ad30f72 0x23ac236817d04ad 0x68c148803909ce 0x14bc56983ff0f72))) (q (q (w 0x236a0bec7db0006 0x134439480630fe6 0x3bc4738577073e 0x228a0d1c0ef003e) (w 0x3bc29c81a3004e 0x69617284e68347 0x3640b881351181 0x5c66108870826b)) (q (w 0x236c2228af911cd 0x134401388a30392 0x6a646080030a62 0x23040d485390a51) (w 0x228a0d4c13502e2 0x1a60f3816b00d2 0x79c4758215149d 0x185c18a8a9e836f)))))) (q (q (q (q (q (w 0x12bc1bc830f09da 0x232c09382210b5e 0x35a093c5770a1a 0x1f6c08e817d1e96) (w 0x1a2c47381270346 0x7c0b885291146 0x6a40b58069036e 0x1b9a00fc8c1026a)) (q (w 0xa941a483510dc6 0x9e44a883010432 0x1e443ed8373032e 0x46c08b84d511d6) (w 0x6a400f831f0522 0x200c465813510e2 0x2eb4473401f8a1a 0x35e06c8c5680d3))) (q (q (w 0x2ba08dc613015d 0x4c02741278ec2 0x4d631a859c809f 0x5120b5c00309a5) (w 0x18d40fb41458c66 0x16bc2ba837082fb 0x6ac4594197921a 0x6a60d580ae8347)) (q (w 0x2aa0dbc6e91091 0x24cc13c41f78206 0x21dc0a6837c8433 0x67c62187750f2e) (w 0x5363f0819d0332 0x310c0cf868d10ed 0x6743ba81990f2e 0x67c43b41998fc2)))) (q (q (q (w 0x27c31c8132833b 0x1f842688186813f 0x22a410184170a6e 0x286a04fc003013e) (w 0x27c01780350c6e 0xe0018a5d0016 0xbd2017c0d90339 0x23ac06c88770a06)) (q (w 0x1354199403586e6 0xd404fc2f3086e 0x4ce1798dac806b 0xbc3f04035806a) (w 0xc84399402f806a 0x7ec13c40358bde 0x25e04b8a1283f7 0x5220cec19d0fc1))) (q (q (w 0x27640a140e981d2 0x92405580af0ab6 0x64436489f90356 0x38fc16c846a8293) (w 0x25fc60480ff0292 0x398c009819d0aee 0x3ac5e680188293 0xe3c111425785de)) (q (w 0x2bc088821c8447 0x95c111824906d6 0x302407f872f0322 0x15540a1421d92fe) (w 0x8740d580af0222 0x3fc0c8814906e6 0x2aa0a4c97f1812 0x1b4680421d92d6))))) (q (q (q (q (w 0x30240c880d110ba 0x25e397809712fe 0x2961ed83eb0149 0x2ac06c80dd0671) (w 0x95e16b82788447 0xb72148cc8511d5 0xa346a08309084a 0x8ac1f842e585ea)) (q (w 0xc560a28d5885df 0x81c1b085bb10e5 0x16841718685106a 0x1d8c08580f28673) (w 0x168412182ed0586 0xbbc18a40f38656 0x250c0798b69190a 0x20d406c82070672))) (q (q (w 0x228c17186850946 0x2abc42640f38b42 0x168417183371ce6 0x3cc13c42ed83d2) (w 0x2e419f8f5081e7 0x213c0ab8685106a 0x168407988eb05c6 0x82c10083568173)) (q (w 0x2e42d0833b0df2 0x23ac2d0846e8173 0x2e605c80d901e6 0xb8c05c84a304f1) (w 0x40c41a40b98b42 0x2e62d082e30172 0x39cc079c5230899 0x82e0aa83628403)))) (q (q (q (w 0xbbe05c8d410a51 0x2c405682b300d5 0x1b6c3878405007a 0x8840cb8447065a) (w 0x2145178a0b091e 0x2e4224850d096a 0x152413c80d905ae 0x2a8a01ec2ef0a9a)) (q (w 0xae415a85ef06ce 0x190413382e480d7 0x1403582f50c86 0x15dc3878731080a) (w 0x8842d7832d06be 0x15342a4848f1382 0xd9c32040058966 0x17bc321406b8916))) (q (q (w 0x1cc4202806b039e 0x15d4138835f0e1e 0x12cc2a685490aee 0x16bc035c005011e) (w 0x3d406d40858966 0xa8c103829e815b 0x20404888eb010a 0x21633e86c3000a)) (q (w 0x4a46d682d901b5 0x81c14f82a3051a 0x23ac12f836309b2 0x15d404080910116) (w 0x2c6247854d04e2 0x101405881590415 0x2c62a682710e1e 0x36b433682d90ca1)))))))) (q (q (q (q (q (q (q (w 0x8cc14688eb0692 0x30d41d1823c81b7 0x2da447582a50516 0x15940e280db0546) (w 0x123c24689c1004a 0x1b0c0588001011e 0x9e406c82d70cfa 0x168417184490172)) (q (w 0x1c2c19085770a1a 0xc6c39e82710dde 0xbbc2a4854d0aea 0xb5c17780851006) (w 0x112405c827901b2 0x16bc28685a105c6 0x191c0df88e68003 0x42d28b1b0b32))) (q (q (w 0x143406c82d7010a 0x9e417785490a9a 0x168417184490172 0xa3414582bc804b) (w 0x7540e88349047a 0x254413186b88163 0x36e1858a8103b6 0x36c1a6803f0255)) (q (w 0xfe36e830b01ee 0x8424884450161 0xe34186812b0046 0x86146830104c2) (w 0x30d4011cb6911d5 0xbdc47540b18546 0x2c417a825d0512 0x841a4834d03b6)))) (q (q (q (w 0x41c004808f007e 0x56c0ac8155029e 0xb5c042803d004a 0xb8c224827901b2) (w 0xc842d2850d0b42 0x1bdc379854d0a92 0x425583710e0a 0x21440182ef0172)) (q (w 0x143406c82d705de 0xb8c13c80b90892 0x1a1404440018b42 0x405c88410966) (w 0x168417182790d0a 0x2610382ec8003 0x9e433e84f91189 0x7a400085a105c6))) (q (q (w 0x230470680b48043 0xcac47580210bd6 0x9e434280011072 0x220c00485a105c6) (w 0xb8c13c86851072 0x802004c0010b42 0xb8c1038c850676 0x3cc19b40218b42)) (q (w 0x7c46458e4a804b 0x84475832b004a 0x192a012c4490172 0x2314004802505b6) (w 0x19f434280011072 0x62d082e304f2 0x16fc05c8aa31039 0x74c0eb83e50b82))))) (q (q (q (q (w 0x41f383e303b2 0x2601080408003 0x1e2c2bb87c10f21 0x2e400080090043) (w 0x2600080090f2e 0x96434815b1091 0x241f683070f29 0x600085a105c6)) (q (w 0xb8c3428b451071 0x413c85af0b42 0x12cc00088408013 0xb8c08180b90012) (w 0xabc47540018b42 0xf60f882328013 0x1cba01fc0d903ed 0xdb2042c2c30582))) (q (q (w 0x64469682eb01be 0x1e40de4089801a 0x1cbc02380f913ca 0x2241e6818b12fe) (w 0x40c88c631a2a 0x5bc00740898082 0x1cbc6808163019e 0x2c6020819112fe)) (q (w 0x2b1205cc191079a 0x340407e80cf822a 0x2e40298d2d12fe 0x14e04480010322) (w 0x2dec4bf829718a9 0x104000819100a6 0x3154261826c80a7 0xf3c044c2c9010a)))) (q (q (q (w 0x51a05cc1911262 0x248418b40db8086 0x1cbc0b182e300fa 0x168402080b919d6) (w 0x1f1206fc7cd0002 0x24c150896b040e 0xb8c36180df00ae 0x58c07e80531cc6)) (q (w 0x10405c872f12fe 0x95a02bc0010b42 0x10405c8057033e 0xb5c18b40578002) (w 0x10405c8ceb033e 0x92206fc0010b42 0xc5c67540f38d92 0x1f449080010172))) (q (q (w 0xb8c06f80410f9a 0x11c0de407d8b42 0x1b0c03b807902ea 0x15c397897f0322) (w 0x10405c807d0162 0x5242c340df8002 0x11c65d814b1be2 0x3e402b8111011a)) (q (w 0x14c06f851d0e5e 0x1f4058801b0322 0x402080b912fe 0xa544b5822281eb) (w 0x120423d827f01a2 0x3ac023801901ea 0x37c65d851d011a 0x2c400d811101f2)))))) (q (q (q (q (q (w 0x16840c882e300fa 0x2e4731872f12fe 0x15c00080530082 0x12407f807280a7) (w 0x11c40c1824108f6 0x1b40498141012e 0x15c02980170026 0x1b0c05c897f0e5e)) (q (w 0x14e02080010322 0x1a9c12486c90299 0x14c217857106e6 0x15e00085a105c6) (w 0xc5a03ec9310185 0x2362ad82490cfa 0x162403e8ceb00ae 0x40c885a105c6))) (q (q (w 0x62a02bc0530082 0xa740c2804701fa 0x24c0c8814108e2 0x25e4bf872f00da) (w 0x398c0a589f90155 0xc441ca80c91616 0x28e404b816301fa 0x1b0c4bf872f0126)) (q (w 0x10400085a105c6 0x15e02b805306e6 0x64402b807d09dd 0x15e02980410002) (w 0x64449880890179 0x9ac124407d8082 0x26140a68e630156 0xc4418c83951616)))) (q (q (q (w 0x1f44bf8df106e6 0x42d082e300a6 0x3e4046814280a7 0x64402980b10222) (w 0x1f44bf8ceb00ae 0x14e00085a105c6 0x14c00080a91811 0x14e4c882788003)) (q (w 0x9e202bc0011b4d 0x36540f740898472 0x772046ccb70b9a 0x2afa04bc115009e) (w 0xe6c40840b18322 0x1b5c66840b98732 0x37e56080a88187 0x13dc07ac1a70051))) (q (q (w 0x31640c180eb063a 0x50c05b80bf0ab6 0x42da81110276 0x155407a40bf81fa) (w 0xbfc27b831c81d7 0x6342ad80b701d6 0x13c0368143027e 0x3f406780bf03c2)) (q (w 0x37a417840b781b2 0x48c6f688110aee 0x3344667864b007e 0x2a404680df016e) (w 0x2f416580b10322 0x30c26882f0811b 0x37b43258577007e 0x28cc1148be30172))))) (q (q (q (q (w 0xb2c04683930732 0x23606c80b1017a 0x2c63058193199d 0x2c205bc19105f9) (w 0x23405480b71b2a 0x3644c28088816f 0x2e604680a90326 0xd0a044c1930111)) (q (w 0x36405c8089007e 0x55a01fc0b7011a 0x29944c240899322 0x2ac1c085850112) (w 0x1f1c62180a901b2 0x34b4046803f0f32 0x13401fc191016e 0x194013404d8152))) (q (q (w 0x743e64065826e 0x7600880170036 0x11608a8045001d 0x2a4088804f018d) (w 0xb9a044c03f18aa 0x6440a1855b074e 0xfc05480d90156 0x2b0439040898112)) (q (w 0x1141cd82750306 0xfc62a8191009a 0xe6c1e780a90112 0x31540268089008a) (w 0x11601f80a90322 0x2260078015018d 0x2d22046c3a70155 0x25e2ad86ab012e)))) (q (q (q (w 0x51c29a802d04a9 0x13c02d402d8002 0x1aac04b8089005a 0x740c880010ab6) (w 0x2a402280f9009a 0x23200ec03f18aa 0xfc00e82e701b2 0xb60008aec803b)) (q (w 0xfe069847f0195 0x1cba022c01d1811 0x644022811501b6 0x36ac0664045803a) (w 0x1cbc4bf80790322 0x10c2ad8249011a 0x743978011013a 0x13600e8c09008a))) (q (q (w 0x3022027c01d0e5d 0x10e00e804f0086 0x400e8b631811 0x17f42228df0809f) (w 0xc42fc85e50b66 0x2cc1ce803f03c6 0x61470080fd0c32 0x6441c181670392)) (q (w 0x156c218897f0086 0x5c40fc8ceb08fe 0x2c0cc872f0aaa 0x13c006804d014e) (w 0x44022809d082e 0x232018c01d1812 0x1142ad8249098e 0xc600e80311812))))))) (q (q (q (q (q (q (w 0x3401885011655 0x746048045022a 0x27c04640318002 0x3420b85370706) (w 0x42ad8249022a 0x302402280310aaa 0x11fc018851d003a 0x25fc02280a7013a)) (q (w 0x2c008804d1812 0x2ca006c01d0322 0x1b4064818901fa 0x11fc3f583828063) (w 0x380201fc3f708f6 0x3b41c140438916 0xb4700403f807e 0x33ac25483ff0916))) (q (q (w 0x14da016c01d1be2 0xe9c12440458002 0x13600e8c090ab6 0x111430c86010521) (w 0x6746f881c91c02 0x5c402680ab003a 0x644022803f003a 0x302404e855512fe)) (q (w 0x45c046403f803a 0xb46758e63007e 0x74604855b0492 0x41c3852e807f) (w 0x1360008b5c808b 0x30aa027c1030089 0xee40cf8d6f0fe6 0x14bc2688ceb1be2)))) (q (q (q (w 0x400e80dd007e 0x134055804f005a 0x302401680dd007e 0x2dfc0c2402d803a) (w 0x2684060807308f6 0x4440c880010ffe 0x85c015403f81f2 0x834021404d836e)) (q (w 0x37c425483ff009a 0xb43e4802519d6 0x29c0c68373030a 0x64406e809d08fe) (w 0x744bf8c0901f2 0x11fc0c280ed0a6e 0x3e401f809d014e 0x30240c880010222))) (q (q (w 0x7406e872f12fe 0x1361d48316807f 0x13e00e8c090ab6 0xc5a02dc1051109) (w 0x16c2688b051356 0x1f240128001009e 0x156c2ac8ceb005a 0x10a012c01d1812)) (q (w 0x33ac6f8804387ea 0x11f401283ff009a 0x12a42ad8099013a 0xb406e8ceb1812) (w 0x45c10e4025803a 0x10c00083830a62 0x10a4039847308fa 0x398c60484a907fe))))) (q (q (q (q (w 0xfc06e8ceb1be2 0x67201fc025003a 0x1f246f88e631a6a 0x14bc268801d005a) (w 0x9601f8001004a 0x941f983f70991 0x131404e8026804b 0x74604872f01ba)) (q (w 0x3b43d34025804a 0x3e42da853100e6 0x50a016c0010222 0xfe07c81110322) (w 0x156c021c3070491 0xb14014803f009b 0x6c00e807308ea 0x268201fc0010b6a))) (q (q (w 0x824046404f8ab2 0x121c30b860111d6 0x834700845f088a 0xc1c6758df10026) (w 0x156c5b88e630492 0xfc03c802d030a 0x740c8804f00e6 0x16d4088801b004a)) (q (w 0x7439780f90002 0x10a016c01d12fe 0x5e410e403f803a 0x4014803f0d56) (w 0xfe013801d1cc6 0x7dc027c0011749 0x112021c01d0086 0x18a424340458a16)))) (q (q (q (w 0xc640a1804500e6 0x11c0248273002a 0x18406680d108f2 0x6140b9810100f6) (w 0x143437e80250322 0xb4680806d0002 0x74397897f001a 0x3802022c043007e)) (q (w 0x17447584791c52 0xa8c137808100be 0x64409880d5019a 0x34040368e63004a) (w 0x10c397800d005a 0x744bf804501fa 0x9ec0dd80d08087 0x1cc5d980150166))) (q (q (w 0x6440218535081a 0x428686fd004a 0x340168d0100da 0x3fc07e803f0e5e) (w 0x10e00e897f008a 0x5403982770695 0x33406880470092 0x3fc021824100f6)) (q (w 0x1b401f804501fa 0x1bf44bf872f1a02 0x740c880010a1a 0xfe0168025001a) (w 0x9040c6807b0a79 0x10e397897f0322 0x59416283070051 0x3742ac80250086)))))) (q (q (q (q (q (w 0x3404036855b0492 0x1cbc4bf800d005a 0x672021c01d007e 0xa1a022c5710d92) (w 0x25fc0c880450062 0x1eec70040318e5e 0xc40148479050e 0x174049807b11d6)) (q (w 0x9404081ed00be 0x15542ac80731cc6 0x34042ad824901ba 0x1cbc4bf800d005a) (w 0x10c1b9801d007e 0x7240b989dc808b 0x1cbc4bf806d0052 0x185c1424049803a))) (q (q (w 0x1b40b9848680b7 0xc2030c72f12fe 0x12402d806102ee 0x34409e8273033a) (w 0xdcc022817d019a 0x1cc124806d0086 0x1cbc6f880dd1a02 0x15542ac855b12fe)) (q (w 0x644000802d007e 0x3024012800d003a 0x3e40784025803a 0x34680835d02ba) (w 0x3744bf8c09004a 0x94031802d803a 0x1cc20680748063 0x354243822b013a)))) (q (q (q (w 0x7d407f80dd0322 0xe5c1ca8015008e 0x19c0f680290482 0x1b40af8013001a) (w 0x3024012897f005a 0x18ac086801d0e5e 0x2040188e011be2 0xa4120839719d6)) (q (w 0x4c006806703da 0x1cbc016806d02be 0xfe00e897f004a 0x10e07e83950305) (w 0xdcc6b78a170339 0xa414482410122 0x21c07f81f919d6 0x27ec06682a302e2))) (q (q (w 0x1744758015008e 0x37411882450496 0x1b402180311c02 0x25fc016815f0e5e) (w 0x644012801d1812 0x7e407f8086808b 0x12602380cd08ae 0x3fc02c840700e5)) (q (w 0x6240c1811f0052 0x17c0248015072e 0xc40218045007e 0x644016815f00da) (w 0x1cbc4bf8c09004a 0x347a016c01d01ba 0xe5c0708d0102be 0x94006819100ee))))) (q (q (q (q (w 0x74397897f1812 0xfe1b780248063 0x74604804d0059 0x3804515895a808b) (w 0x922024c6651b7e 0x5c401680490d4e 0x6741fb835b003a 0x7d2024c01d005a)) (q (w 0x3024217835b01fe 0x15c4079404d92fe 0x3740c881f501d2 0x16e3978c09008e) (w 0xb436485771be1 0x17dc1244061803a 0x16c07f807300c2 0x6740228049009a))) (q (q (w 0xb406e803f06e6 0x25fc0af8043002a 0x644012801d1812 0x291c0ce402d8062) (w 0x33415184a902e2 0x94402e89fb1c02 0x10c00a8047005a 0x3024012819102be)) (q (w 0xc400e872f12fe 0x64023813a802b 0x54680815d0086 0x3024012800d0322) (w 0xc400e872f12fe 0x6417580fa802b 0x3e44d0804700e6 0x2740de815d0222)))) (q (q (q (w 0x5403680791a02 0x25fc39780dd0062 0x3400e81911812 0x1054613400d804a) (w 0x9e2005c00b0c06 0x380400680d911a2 0x298c0d88b3e802b 0x99447088a111b6)) (q (w 0x156c577840b004e 0x5434288d11b96 0x6613c80d9107e 0x9e434281e711a1) (w 0x384a00ec0d9107e 0x5401385391112 0x544688a4e802b 0x5600e88eb01b2))) (q (q (w 0x5445088891675 0x236c3ec80190f1e 0x21fc72486a6802b 0x660008033015e) (w 0x2c3200ec001177d 0x2a40b440258532 0x3640288278805b 0x43c4877904d2)) (q (w 0xc4123877e8063 0x400e878b0f12 0xadc0774031805a 0x33ec08d85110716) (w 0x1e742d18007004a 0x364433887f015e 0xc42a180010066 0x1e7400c87fb003a))))))))) (q (q (q (q (q (q (q (q (w 0xc42a180010a72 0x150c01980af045a 0x14e4000879d0062 0x760d582a68033) (w 0x135a00cc0010032 0x1c0ff85110716 0x364433887f0b46 0x102c3fd8cfb0296)) (q (w 0x2bc01982f3045a 0x22ac29c879d177e 0x6401885430002 0x9634381568033) (w 0x9e2018c2470155 0x20b201fc0010926 0x32f413c4043848e 0x11e4ba8278808b))) (q (q (w 0x9e419a820f1171 0xfc00088ab065e 0x2634134896c8093 0x9e402480011486) (w 0x16e00088e2809b 0x3645218051005d 0x16c026827906aa 0x12406c803f0002)) (q (w 0x1261bb8954807f 0xfe06c8c09007d 0xfc026c00101cd 0x16e33f8156807f) (w 0x309202ec0010dfd 0x2ec416d812703be 0x1c51b84990236 0xfc00c805d1132)))) (q (q (q (w 0x1a0c43f80af0066 0x434188ab0002 0x7fc3d6405d84f2 0x28c2d18a37000e) (w 0xcc01f80191156 0x174000887f015e 0x364c574813880c3 0xfc000840b076e)) (q (w 0x1cc167822e80c7 0xf742278455092a 0x1c1a9849f1732 0xa34200834680eb) (w 0xe8c47383a5097a 0x242c1d784690ae6 0x83c40788d710c2 0x31ea03bc25b0032))) (q (q (w 0x23ac6428dad0d5e 0x220c00388c11d66 0x403b8853118e 0x18c0f2803f00ea) (w 0x18400082d70b46 0x18e01f805d0146 0x230403ac37b056d 0x1c0ff82cc80ef)) (q (w 0xfc05180190b46 0x4031821307c2 0x9a4028403f80ba 0x1a1c41c80010ff2) (w 0xfe13c8061007e 0x2abc14d835d1775 0x14202ec23f0d86 0x1f343e8897500ea))))) (q (q (q (q (w 0x9e43ed87e10f92 0xfe01f80010fa6 0xfa030c5eb0169 0x364158403f9812) (w 0x36402282790002 0xc40008019007e 0x401f80d90066 0x1e2c00c85148063)) (q (w 0x66018802d0062 0x104000820703f5 0xb600085330032 0x422018ce210559) (w 0x40c423403f82ba 0x1b0c121803080c7 0x3e0078cfc8063 0xb410382e90661))) (q (q (w 0x1e842bc83ae80f3 0x2bc3438cbd105a 0x263413c407b84f2 0x3b341d740878002) (w 0x654000867f1486 0x21e0438001015e 0x32140f283850175 0x1c05180711b5a)) (q (w 0x81c03c89cd010e 0x10401680010d86 0x1e01682e30032 0x7f42c8822b0269) (w 0x41a9803103ca 0x10c0574031805a 0x16450d40438002 0x70c0bd81af05a6)))) (q (q (q (w 0xa4c35285cf0ba2 0x102c1a1803b0aba 0xb8c00086c303d2 0xee00c8041005a) (w 0x1140128269108d 0x1c0218001015e 0x2bc1b58248800f 0x20a012c0070002)) (q (w 0xb8c020803b0062 0xc600c80dd12fe 0x1e0168025000e 0x9600380010651) (w 0x10d201dc97502ad 0x401d802d025e 0x1c3e380190082 0x1c0188024800f))) (q (q (w 0x3640264007805a 0x1f400c4025800e 0x32dc49781e48063 0xee01680190002) (w 0xc406c800100f5 0xb401280a30076 0x11c00c8041000e 0x1e000800701b2)) (q (w 0x1c026802d0265 0xb32012c0190082 0xb44bf840b0a72 0x2b843554031804a) (w 0x25fc1f0805d0ba2 0x40f2823f0856 0x348c01682e30146 0x9400c80410062)))))) (q (q (q (q (q (w 0x12ec193403b800e 0x12c10d4043805a 0x79411f8043024a 0x64020802d0146) (w 0x3b7a021c001000e 0xec5cc804305a6 0xc40f2823f0856 0x94c00086c305c6)) (q (w 0x28c00c80070082 0x102a018c02d004a 0x422d803f188e 0x15dc4b1403b805a) (w 0x25744af874309ea 0x39421584cd0f72 0x8fc0ef835505c6 0x1041cb8d150382))) (q (q (w 0xc401d81e50032 0x940518001000e 0xd0c0124031805a 0xc4003802d0372) (w 0x7940518218804b 0x37cc06c8033004a 0xc401680190082 0x62000c001000e)) (q (w 0x1c01880011582 0x1e12380ae8003 0x23b200cc247054d 0x7240574025867a) (w 0xc61268a76805b 0x19f41d4802510bd 0xee0e38c8c804b 0xdd463a841f05b9)))) (q (q (q (w 0x2c440cd828d06ee 0x202c3b982bb096e 0x19f401288c4807f 0x204032402584f2) (w 0x236c2de82908083 0x230447f85288087 0x45c0e48042808f 0x8545338681008e)) (q (w 0x2394460885b1146 0x24ea021c279004a 0x12e47580478002 0x213c42f84b3031e) (w 0x12cc1728642809b 0x2f541c8868880b3 0xadc1bb837500b2 0xc7c4ab890b0aea))) (q (q (w 0x224c453805d8966 0x23aa038c8d31016 0x12cc0c78305101a 0xc8203cc04d00e2) (w 0xd3c70981db0ae6 0x345c25c84bd0d26 0xdd402388eb031e 0x227443d82b706ee)) (q (w 0x13403880790fea 0x93c5168066808f 0x1cec037843d00da 0x5ac268839f0e02) (w 0x13631b8353035a 0x237c02a8b510915 0x15e429c8239009a 0x31ac49a89571216))))) (q (q (q (q (w 0xfc21688eb0002 0x31ac4b784b3108a 0xc044b88346807f 0x15d4349854b060a) (w 0x1f944ab890b0ae6 0x12cc01f86811076 0xfe023896f18d6 0x3502023c00115d9)) (q (w 0x63c47584ad1a22 0x23145218a8b1c1a 0x10c13c803f1136 0x1a7415b403f804a) (w 0x13643d884f0087 0x273a02ac181004d 0x45064067855e 0x47201fc03f00db))) (q (q (w 0x4dc03280370026 0x431a809b0016 0x4e31a80548017 0x16f433f802d10dd) (w 0x21a418f802b04f2 0x94432874f1092 0x1292016c03f10ea 0x21bc181808117e2)) (q (w 0x1044009853906a6 0xac18f8635004e 0x16c05740138002 0x212443480250026) (w 0x1d3c016803f10ea 0x9640cf8013807e 0x4e009800d054e 0x9625585810b5d)))) (q (q (q (w 0x1b3c015c37102a1 0x1b12016c0250692 0x12402c40378002 0x1262ef88ea807f) (w 0x1562df85c11545 0xc4a02cc63711d5 0x187c33185ff0b66 0x230202dc23706fe)) (q (w 0x40c6c0406980d2 0x136417080ac80df 0xd1c12f836317aa 0x16bc035857504e2) (w 0x142a4808b011e 0xcf442d40058a9a 0x228a035c4b311ce 0x3834035804d809a))) (q (q (w 0x1c65d6886080d7 0x13c3cb407990a6 0x203c4858539000a 0x1434345803111ae) (w 0x203c01f400582b6 0x1447582af100a 0x1d446340058d16 0x1e403480051106)) (q (w 0x16035804d0352 0x18c2ca81031071 0x16009800500de 0x239a026c0e3109d) (w 0x21ec021404f8a12 0x3834026804f0966 0xc400488048087 0x225c02e82788013))))))) (q (q (q (q (q (q (w 0x2445488d7101e 0x4c3458071009e 0x220c03b88c68013 0x14021800910a6) (w 0x239c15f82788013 0xafa018c15b0966 0xc413c88a902b6 0xc66c08e0d009a)) (q (w 0xe7c23b824f12bd 0xefc1de816b00e6 0x10e31b889706a6 0x80c0c38b5111e5) (w 0x10b447580030086 0x165448581570a72 0x1fe413c40038002 0x239c45485950006))) (q (q (w 0xc4038807f0b2a 0x251c35d83788007 0x16042be890d06f6 0x72445f86190b5e) (w 0x22ec009868b04f2 0x20e428688531182 0xc400188c7008a 0xe0048013000a)) (q (w 0x268c6d3855b0239 0x1600080110036 0x16bc278841d07a5 0x2704220805b0b62) (w 0xffc297839f05f2 0x26000848f091a 0x7cc00489b31c19 0x8ec31f83ab064a)))) (q (q (q (w 0x23ac0488211002a 0x420580d91276 0x3832004c00115da 0x239c018c5b1162e) (w 0x2600485391a82 0xc3c30b83f50ed1 0x12e425e843d1c26 0x228c2ca85770e8e)) (q (w 0x2444d889d1152 0x106443040098d16 0x10c00482788087 0x3b344ab4007800e) (w 0x1a044b782150966 0x1e13c800701b2 0x1c06c8d810129 0x14b2004c103000f))) (q (q (w 0x3646c0404381b2 0x297463882de808b 0x207a026c00101b2 0x134475809115da) (w 0x255c2bc87a101ae 0xecc0218aef008a 0x1c0048839106a 0xea003c00101b2)) (q (w 0x28340034009839a 0x45400440078002 0xf8405240098222 0x6600680188077) (w 0x36400380438156 0x76006801c800f 0xda2022c4b9061d 0x2bc0138539000e))))) (q (q (q (q (w 0x1f12026c2790d0e 0x13602680d9000e 0x1f02027c0011051 0x1c050405b9ade) (w 0x429a404d809a 0x18e000853080bb 0x2b92034c0011345 0x401c406b8002)) (q (w 0xe610288ea8003 0x23aa037c20711d5 0xa0455a4071858e 0x1d66d688ea80e7) (w 0x23aa03bc28102a5 0xa041124079828a 0x1f604288ea80f7 0xa9a005c00b11d5))) (q (q (w 0x64026407f801a 0x3e6f6800e809b 0x1c06c804d0f89 0x136123887e800f) (w 0x2122041c0070869 0xa3a042c0070006 0x20c2043c6190712 0x1a1c01980270a72)) (q (w 0x218418f80850806 0x1f1c00388490096 0x4c02940858032 0x1c0014013800e) (w 0x2262ad802680a7 0x22e006897304f1 0x23601385391961 0x2b42047cbad10d1)))) (q (q (q (w 0x21dc13c8973011a 0x22c003831f011b 0x1e42045c31f000e 0x39f43b3409385a2) (w 0x12a42608b8d12ca 0x9c00585390b62 0x11c00380030822 0xc7c34380330116)) (q (w 0x20a04ac08502c2 0xcc02384110016 0x2e0b0831f0d0e 0x254005805b0f9d) (w 0xc04480928017 0xcc00588e70fb6 0xc7c00381610d0e 0x1f82005c08b0026))) (q (q (w 0x16e04487970e36 0x203c02d803f1151 0xabc009868b010a 0x1a1c019800b0116) (w 0xabc402831f02c2 0xfe005808b010a 0x2243c882d10fb5 0x4e473808b0026)) (q (w 0xcc00980530fb5 0xc7c01f8a4f0d0e 0x2e00c800b0116 0x21da009c309010d) (w 0x21da00cc0c5011e 0xc00c403f85aa 0x1b4050806d000e 0x44c01c83368007)))))) (q (q (q (q (q (w 0xc003872e8033 0x3c03c85448073 0x1f4038810f0396 0xa4403a801919fa) (w 0x1b402c806f0046 0x1c6048039001a 0x2e00580030156 0x33ac7318ebd1be1)) (q (w 0x11c700800b00da 0xc0038171033a 0xc00380dc8017 0x9401540038016) (w 0x2e1aa8002800f 0xa006c2f30005 0x2b04001400f8762 0x8e21f80028033))) (q (q (w 0xa015c4590005 0x16b400140398b06 0x1be26e800280a7 0xa038c4e10005) (w 0x2c028407582fe 0x600080028017 0xa028c33b0005 0x34b4001407780ee)) (q (w 0x1f60f5800280f3 0xa041c1a50005 0x7c001402f805e 0x7e02a889c8007) (w 0xcc3fc800b1979 0x2afc17e8e0880ab 0x14e4035408580f2 0x2f1c113807a80d7)))) (q (q (q (w 0x20e203dc635191a 0x20d442388411972 0x14ca045c103010f 0x40c1d9808b004e) (w 0x23e25184028117 0xd201ec03d00a1 0x13c430d821f084a 0x16c42d789a70c86)) (q (w 0x237c46984b31a2e 0x23c15782790cfa 0xfe06c803e806b 0xf615780910079) (w 0xabc45680131a2d 0x23e54083008027 0x228201fc03d007d 0x22a406c88650026))) (q (q (w 0xfc025868b0fea 0x4e023804b0116 0xd443283a90b3d 0x12c045801301b2) (w 0x175c0284013808e 0x14e43c8805d129e 0xd6465815106e2 0xfe06c830110e1)) (q (w 0xdc401a81170f21 0x9601288cb02a2 0x232c0128a81007d 0x21c415488e71006) (w 0xd6451804b01b2 0x253c08b85d700b9 0xb43c8403f8ab6 0xaa401a8051007e))))) (q (q (q (q (w 0x200c465804b054a 0x36443888e71146 0x14401f8790806b 0xbd41468a81069a) (w 0x200c4658035004a 0x36443888e71146 0x9418388e4804b 0x4e04580130346)) (q (w 0x1f644ea88c30fc1 0x22c06c87c9008e 0x4e02580130fb6 0xa94154802d011d) (w 0x1b40094007800e 0x315417e80b08027 0x202403e40258322 0x64403c80250032))) (q (q (w 0x4e00e8012806b 0x760c88abf0069 0x315401ac01905f5 0x2afc012401d803a) (w 0x960c8807918aa 0x6440128b610069 0x1f6c68b804a804b 0xfe06284ea806b)) (q (w 0x2194661804710de 0x3604523405d8096 0xabc216883f108e 0x9e402580130006) (w 0x12c64c800280fb 0x1e1c02e8c090026 0x3024023807d106a 0x8d4016407d80ba)))) (q (q (q (w 0x1c4e7866b069a 0x20ec6c688350efe 0x1fe446886870fca 0x11c03e803304f2) (w 0x1e02e8c090096 0x1de43e283410a1d 0x12c604805d000e 0x12c048803e800f)) (q (w 0x11c43780130002 0x7c4011402d800e 0x12c15782330047 0x4c001403f8026) (w 0xb401f800280bb 0x4c000804b0122 0x3bc018407d800e 0xb401f807d005e))) (q (q (w 0x302400980010122 0x1f6a016c04b000e 0xb43e48c6d1e3a 0x4023804b005e) (w 0xfa003c013000e 0x4c000804b0122 0x16c38d8a44805b 0x41fc80270a72)) (q (w 0x9c29c80130912 0x1de464c87c48063 0x14e440d82af0062 0x402580270006) (w 0x9e00980070912 0x4013805504f1 0x9e00980070912 0x1c24480010e9e)))))))) (q (q (q (q (q (w 0x19c00140318026 0x401880270d9a 0x1c02580130912 0x4c2448001126a) (w 0xc613c8007004e 0x9c018899304f1 0x4c00384890002 0xaac2f740079812)) (q (w 0x1aec1b286410e66 0x2cec00f84b3176e 0xc13c82110c32 0x12c04880130d16) (w 0x560038047002a 0x5401986870b3d 0x5600380d90096 0x28dc2a6804512ad))) (q (q (w 0x1d8c04281b30f56 0x12c44d810b155a 0x22a444e868b0026 0x228c02388a1000e) (w 0x56023801514c2 0x543c380210f2d 0x1c06c80a1010e 0x1c06c858e802b)) (q (w 0x9200ac06d002a 0x1c00a801d803a 0x276c19189ce800f 0xe7c0888062802b) (w 0x2b1a00fc013000e 0x1bc2010c0070112 0x21dc2bb802100aa 0x112c454402190d2)))) (q (q (q (w 0x2282012c2af04f2 0x100c22587ab0506 0x22400182af004a 0x9e0258013000e) (w 0x9c018c055149d 0x9e01080470096 0x285c3b183731839 0x14c45087f7155a)) (q (w 0x94201844b0216 0xc0278029055e 0x1c2ad8089003e 0x12c018804b0026) (w 0xe0108027008e 0x3c7402a80891069 0x210442386190806 0x11c41f882f000e))) (q (q (w 0x1f3a001c0030096 0x31b44ba80891e3a 0x1c3ed87e10806 0x11c00187c90096) (w 0x5431a80408007 0x85421682af12de 0x1c0468279126a 0x2a5a00ac04b0006)) (q (w 0x17c62e8009073e 0x1c009896500ca 0x13043ac80e70c6a 0x21040c784a91b02) (w 0xc00a882f108a 0xd43e440098096 0xe001800904fa 0x26016805d14cd))))) (q (q (q (q (w 0x5643a867f10cd 0x43c23385db006d 0x1c19980511616 0x7e0018013001a) (w 0x11142bb811700d5 0x21bc4348015162e 0x293c017801f0012 0xc0008047000e)) (q (w 0x9e2004c04b0026 0x1f4401787d30016 0x4c00680071616 0x10c001c0030012) (w 0x12c011828a8013 0xaa005c2310026 0x1cc0b6400d8026 0x12c037807700e2))) (q (q (w 0x560098083000e 0x52006c00d0011 0x2c04080910072 0x240008083001a) (w 0xc0c8897f0e5e 0x602380130096 0x2afc03c82fd00e9 0x1c00081b50032)) (q (w 0x6400e81208007 0x1b40018001000e 0x2001c3e10003 0xf7c00040078022) (w 0x2e1ed80008013 0x2006c0170001 0xf7400040118036 0x164002803a8027)))) (q (q (q (w 0x2c00180010092 0x21fc0968056800b 0x4259824700fe 0x63c01e8892802b) (w 0x20cc06c81a110c6 0x1ca443d84b3002a 0x3400880010f9a 0x1344194015800e)) (q (w 0x400a8049000a 0x20ca005c0030016 0x43438683001e 0x462004c0030012) (w 0x1ec5e384a900c2 0x21fc394806912ca 0x4c001800b001a 0xe00380110002))) (q (w 0xe001800904f1 0xc000800510fd 0x2790012 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h48 h55 h61 h64 h79 h92 h95 h109 h112 h115 h120 h123 h125 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4008,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u115 Z952 115),Z1764,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨Z300,(R Z4083 u109 109),Z300,Z300⟩,Z1129,(R u98 Z1948 98),(R u63 Z3025 63)⟩,⟨(R Z509 u66 66),(R u18 Z1290 18),(R u98 Z2157 98),Z3602⟩,⟨Z717,Z1510,(R u48 Z2343 48),Z3924⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z986 18),(R u34 Z1810 34),Z2767⟩,⟨⟨(R Z347 u79 79),Z4109,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1181 u95 95),Z2007,Z3111⟩,⟨(R Z561 u79 79),Z1345,Z2201,Z3690⟩,⟨(R u48 Z790 48),(R Z1552 u126 126),(R u127 Z2425 127),Z3944⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4046 u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1052,Z1855,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z392,(R (R Z4129 u109 109) u120 120),Z392,Z392⟩,Z1210,(R u48 Z2031 48),(R (R (R u63 (R (R Z3247 u55 55) u61 61) 63) u64 64) u191 191)⟩,⟨Z613,Z1400,(R u48 Z2229 48),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1629 u64 64) u160 160),(R u34 (R u18 Z2560 18) 34),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4064 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),Z1905,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),(R Z4161 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,Z2100,Z3489⟩,⟨(R (R Z666 u79 79) u109 109),Z1478,(R Z2271 u112 112),Z3905⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1695 65) 98),(R (R u115 Z2641 115) u123 123),(R (R Z3980 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z962 115),(R u115 Z1778 115),Z2736⟩,⟨⟨Z314,(R Z4095 u120 120),Z314,Z314⟩,(R (R Z1153 u55 55) u151 151),Z1958,(R Z3042 u51 51)⟩,⟨Z517,(R u18 Z1299 18),(R u98 Z2163 98),Z3632⟩,⟨Z721,Z1515,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3929⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R u98 Z1826 98),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R Z352 u79 79),(R Z4113 u126 126),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1187,Z2011,(R (R Z3121 u92 92) u123 123)⟩,⟨Z581,(R Z1364 u155 155),Z2209,Z3756⟩,⟨(R u48 Z795 48),(R u63 Z1563 63),(R u48 Z2450 48),Z3948⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,Z1059,Z1868,Z2922⟩,⟨⟨Z399,Z4144,Z399,Z399⟩,Z1216,(R (R Z2058 u112 112) u120 120),Z3318⟩,⟨(R Z617 u92 92),Z1406,(R u48 Z2236 48),Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1653 u92 92) u95 95),(R u98 (R u82 Z2586 82) 98),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4069 u109 109),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1095 18),(R u34 Z1916 34),Z2978⟩,⟨⟨(R u65 Z447 65),Z4165,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,(R Z2116 u109 109),Z3496⟩,⟨Z671,(R Z1494 u95 95),(R (R Z2297 u61 61) u173 173),Z3910⟩,⟨(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),(R (R u115 Z2646 115) u123 123),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4016 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z971 18),(R u115 Z1789 115),(R Z2748 u125 125)⟩,⟨⟨Z320,Z4099,Z320,Z320⟩,Z1158,(R (R Z1984 u55 55) u167 167),Z3079⟩,⟨Z542,(R u82 Z1319 82),Z2178,Z3639⟩,⟨Z777,Z1528,(R u63 (R u48 Z2388 48) 63),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,(R u98 Z1836 98),(R u127 Z2846 127)⟩,⟨⟨(R Z378 u136 136),Z4119,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1192,Z2017,Z3197⟩,⟨Z593,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2219 u123 123),Z3794⟩,⟨Z815,(R u63 Z1571 63),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3953⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z1882,(R (R Z2937 u61 61) u185 185)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R Z1231 u120 120),Z2064,Z3353⟩,⟨Z628,Z1413,Z2247,(R Z3897 u79 79)⟩,⟨(R u18 Z891 18),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u115 Z2624 115),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z281,(R Z4075 u120 120),Z281,Z281⟩,(R u82 Z1109 82),(R u34 Z1923 34),Z2995⟩,⟨Z455,Z1273,(R u34 Z2128 34),Z3521⟩,⟨Z700,(R (R Z1499 u95 95) u125 125),Z2329,Z3915⟩,⟨Z917,(R u98 Z1735 98),(R u115 Z2681 115),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4021,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z1794,Z2755⟩,⟨⟨Z333,Z4103,Z333,Z333⟩,(R Z1176 u95 95),Z1999,(R (R Z3092 u64 64) u188 188)⟩,⟨Z554,(R u82 Z1332 82),(R Z2195 u171 171),Z3649⟩,⟨(R u48 Z784 48),Z1538,(R u63 Z2396 63),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u98 Z1841 98),(R u127 Z2852 127)⟩,⟨⟨Z387,(R Z4123 u126 126),Z387,Z387⟩,Z1200,(R u48 Z2025 48),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z600,(R (R Z1393 u95 95) u123 123),Z2223,Z3816⟩,⟨(R (R Z826 u79 79) u112 112),Z1618,(R u115 Z2525 115),Z3958⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4060,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1075,(R Z1900 u109 109),Z2958⟩,⟨⟨(R u1 Z426 1),(R Z4152 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2083,Z3378⟩,⟨Z633,(R (R Z1469 u61 61) u157 157),Z2258,Z3901⟩,⟨(R u18 Z898 18),(R u34 (R u1 Z1669 1) 34),(R u115 Z2632 115),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z288,Z4079,Z288,Z288⟩,(R u82 Z1119 82),(R u98 Z1938 98),(R Z3016 u126 126)⟩,⟨Z486,Z1282,(R u98 Z2148 98),Z3553⟩,⟨Z711,Z1503,(R u48 Z2333 48),(R Z3919 u79 79)⟩,⟨Z948,(R u98 Z1740 98),(R Z2699 u120 120),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4009 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z953 115),(R Z1769 u51 51),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨Z308,(R Z4084 u109 109),Z308,Z308⟩,Z1130,(R u98 Z1949 98),(R u63 Z3030 63)⟩,⟨(R Z510 u66 66),(R u18 Z1293 18),(R u98 Z2158 98),Z3603⟩,⟨Z718,Z1512,(R u48 Z2344 48),Z3925⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z997 82),(R u34 Z1811 34),Z2776⟩,⟨⟨(R Z348 u79 79),(R Z4110 u120 120),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1182,Z2008,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z563 u79 79),Z1350,Z2203,Z3697⟩,⟨(R u48 Z792 48),(R u63 Z1557 63),(R (R (R Z2430 u79 79) u109 109) u112 112),Z3945⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,Z1053,Z1860,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z395,(R Z4130 u109 109),Z395,Z395⟩,Z1211,Z2034,(R u127 Z3260 127)⟩,⟨(R Z614 u92 92),Z1401,(R u48 Z2230 48),Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1630 u64 64) u160 160),(R u34 (R u18 Z2561 18) 34),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4066,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),(R u34 Z1906 34),Z2965⟩,⟨⟨(R u65 Z441 65),(R Z4162 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1259,Z2106,Z3491⟩,⟨(R (R Z667 u79 79) u109 109),Z1479,(R Z2275 u112 112),Z3906⟩,⟨(R u82 Z906 82),(R u34 Z1721 34),(R (R u115 Z2642 115) u123 123),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u115 Z963 115),Z1779,Z2739⟩,⟨⟨Z315,(R Z4096 u120 120),Z315,Z315⟩,(R (R Z1154 u55 55) u151 151),(R (R Z1979 u55 55) u167 167),Z3071⟩,⟨Z518,(R u18 Z1303 18),Z2166,Z3633⟩,⟨Z722,Z1516,(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4033 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R u98 Z1827 98),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z353,(R Z4114 u109 109),Z353,Z353⟩,Z1189,(R u48 Z2013 48),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z586 u140 140),(R Z1367 u155 155),Z2211,Z3765⟩,⟨(R u48 Z796 48),(R u63 Z1566 63),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3949⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4051,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,Z1875,Z2928⟩,⟨⟨Z400,(R Z4145 u120 120),Z400,Z400⟩,Z1222,(R (R Z2061 u112 112) u120 120),Z3325⟩,⟨Z618,Z1407,(R u48 Z2240 48),Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4071,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1103 82),(R u34 Z1917 34),Z2989⟩,⟨⟨(R u65 Z449 65),(R Z4166 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2117,Z3498⟩,⟨(R Z694 u142 142),(R (R Z1495 u95 95) u125 125),(R (R Z2299 u61 61) u173 173),Z3911⟩,⟨(R u82 Z912 82),(R u98 Z1730 98),Z2647,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4017,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z1790,(R Z2750 u125 125)⟩,⟨⟨Z329,Z4100,Z329,Z329⟩,Z1159,Z1986,Z3081⟩,⟨Z546,(R u82 Z1322 82),(R Z2191 u171 171),Z3641⟩,⟨(R u48 Z781 48),Z1529,(R u63 (R u48 Z2390 48) 63),Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,(R u98 Z1837 98),(R u127 Z2847 127)⟩,⟨⟨Z382,(R Z4120 u120 120),Z382,Z382⟩,Z1196,(R u48 Z2019 48),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z595,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2220 u123 123),Z3799⟩,⟨Z817,(R u63 Z1572 63),Z2488,Z3954⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4055 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1070,Z1888,Z2946⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,(R Z1232 u120 120),Z2065,Z3355⟩,⟨Z630,Z1418,Z2252,Z3898⟩,⟨(R u18 Z893 18),(R u34 (R u1 Z1663 1) 34),(R u115 Z2626 115),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨Z282,Z4076,Z282,Z282⟩,(R u82 Z1113 82),(R u98 Z1932 98),Z3001⟩,⟨Z459,Z1274,(R u34 Z2131 34),Z3525⟩,⟨Z701,Z1500,(R u48 Z2330 48),Z3916⟩,⟨Z922,(R u98 Z1736 98),(R u115 Z2682 115),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z983 18),(R u34 Z1800 34),Z2756⟩,⟨⟨Z336,(R Z4104 u109 109),Z336,Z336⟩,(R Z1177 u95 95),Z2002,(R (R Z3093 u64 64) u188 188)⟩,⟨Z558,(R u82 Z1334 82),(R Z2196 u171 171),Z3661⟩,⟨Z785,Z1540,(R u63 Z2398 63),Z3941⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1038,Z1850,Z2878⟩,⟨⟨Z388,(R Z4125 u109 109),Z388,Z388⟩,Z1202,(R u48 Z2026 48),(R u63 Z3242 63)⟩,⟨Z604,Z1395,(R u48 Z2224 48),Z3823⟩,⟨(R (R Z827 u79 79) u112 112),Z1620,Z2539,Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4061 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,Z1901,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z429 u137 137),(R Z4158 u120 120),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1236,Z2088,Z3380⟩,⟨Z634,(R (R Z1470 u61 61) u157 157),Z2259,Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1689 65) 98),(R u115 Z2633 115),(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨Z289,Z4080,Z289,Z289⟩,(R u82 Z1120 82),(R u98 Z1942 98),(R Z3017 u126 126)⟩,⟨Z489,Z1285,(R u98 Z2151 98),Z3561⟩,⟨Z713,Z1504,Z2339,Z3921⟩,⟨Z949,(R u98 Z1742 98),Z2710,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4010 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,Z960,(R Z1770 u51 51),Z2727⟩,⟨⟨Z309,Z4090,Z309,Z309⟩,Z1132,(R u98 Z1950 98),(R u63 Z3031 63)⟩,⟨Z512,(R u18 Z1296 18),(R u98 Z2160 98),Z3604⟩,⟨Z719,Z1513,(R u48 Z2345 48),Z3927⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4030 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z999 82),(R u34 Z1813 34),Z2778⟩,⟨⟨(R Z350 u79 79),Z4111,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1184,Z2009,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z564 u79 79),Z1356,Z2205,Z3726⟩,⟨(R u48 Z793 48),(R u63 Z1560 63),(R u48 Z2446 48),Z3946⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,Z1057,Z1866,Z2912⟩,⟨⟨Z396,(R Z4131 u109 109),Z396,Z396⟩,Z1213,Z2041,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z615 u92 92),Z1402,Z2233,Z3855⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1631 u64 64) u160 160),(R u98 (R u82 Z2577 82) 98),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4067,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1093 18),(R u34 Z1910 34),Z2966⟩,⟨⟨(R u65 Z443 65),(R Z4163 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,(R Z2112 u109 109),Z3493⟩,⟨(R (R Z668 u79 79) u109 109),Z1481,Z2281,Z3907⟩,⟨(R u82 Z907 82),(R u34 Z1724 34),(R (R u115 Z2644 115) u123 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u115 Z1780 115),Z2745⟩,⟨⟨Z317,Z4097,Z317,Z317⟩,(R (R Z1155 u55 55) u151 151),(R (R Z1982 u55 55) u167 167),Z3073⟩,⟨Z519,(R u18 Z1305 18),Z2170,Z3635⟩,⟨Z723,Z1525,Z2382,Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R u98 Z1828 98),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R Z375 u136 136),Z4116,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1190,Z2014,Z3194⟩,⟨(R Z588 u140 140),Z1381,Z2214,Z3774⟩,⟨(R u48 Z797 48),(R u63 Z1568 63),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4052,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1064,Z1877,(R (R Z2934 u61 61) u185 185)⟩,⟨⟨Z401,(R Z4146 u120 120),Z401,Z401⟩,Z1225,(R (R Z2062 u112 112) u120 120),Z3327⟩,⟨Z621,Z1411,(R u48 Z2241 48),Z3895⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u115 Z2621 115),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z275,Z4072,Z275,Z275⟩,(R u82 Z1107 82),(R u34 Z1918 34),Z2991⟩,⟨⟨(R u65 Z450 65),(R Z4167 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,(R u34 Z2119 34),Z3500⟩,⟨(R Z695 u142 142),(R (R Z1496 u95 95) u125 125),(R (R Z2300 u61 61) u173 173),Z3913⟩,⟨(R u82 Z914 82),(R u98 Z1731 98),Z2664,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z973 18),(R u115 Z1791 115),(R Z2752 u125 125)⟩,⟨⟨Z330,(R Z4101 u126 126),Z330,Z330⟩,Z1167,Z1995,Z3087⟩,⟨Z547,(R u82 Z1323 82),(R Z2192 u171 171),Z3642⟩,⟨Z782,Z1532,(R u63 (R u48 Z2392 48) 63),Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,(R u98 Z1838 98),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z384,Z4121,Z384,Z384⟩,Z1197,(R u48 Z2020 48),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z596,(R (R Z1391 u92 92) u123 123),(R Z2221 u123 123),Z3800⟩,⟨Z820,(R u63 Z1573 63),(R Z2511 u51 51),Z3956⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1072,Z1894,Z2947⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,(R Z1233 u120 120),Z2068,Z3357⟩,⟨Z631,Z1447,Z2253,Z3899⟩,⟨(R u18 Z894 18),(R u34 (R u1 Z1666 1) 34),(R u115 Z2627 115),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z283,Z4077,Z283,Z283⟩,(R u82 Z1114 82),(R u98 Z1936 98),Z3007⟩,⟨Z462,Z1277,(R u34 Z2137 34),Z3547⟩,⟨Z703,Z1501,(R u48 Z2331 48),(R Z3917 u126 126)⟩,⟨Z934,(R u98 Z1737 98),(R u115 Z2683 115),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4023,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z984 18),(R u34 Z1801 34),Z2757⟩,⟨⟨Z342,Z4106,Z342,Z342⟩,(R Z1179 u95 95),Z2005,(R (R Z3094 u64 64) u188 188)⟩,⟨(R Z559 u79 79),(R Z1337 u92 92),Z2197,Z3665⟩,⟨(R u48 Z786 48),(R Z1548 u126 126),(R u63 Z2401 63),Z3942⟩⟩,⟨⟨⟨Z146,Z4043,Z146,Z146⟩,Z1048,Z1852,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨Z389,(R Z4126 u109 109),Z389,Z389⟩,Z1205,(R u48 Z2028 48),(R u63 Z3243 63)⟩,⟨Z606,Z1397,Z2227,Z3847⟩,⟨(R (R Z828 u79 79) u112 112),Z1623,(R u34 (R u18 Z2551 18) 34),(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),(R Z1903 u109 109),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),Z4159,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1247,Z2093,Z3420⟩,⟨Z650,(R (R Z1471 u61 61) u157 157),Z2265,Z3903⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1692 65) 98),(R u115 Z2636 115),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z293,Z4081,Z293,Z293⟩,(R u82 Z1121 82),(R u98 Z1943 98),(R u63 Z3019 63)⟩,⟨Z497,Z1286,(R u98 Z2152 98),Z3582⟩,⟨Z714,Z1507,(R u48 Z2341 48),Z3922⟩,⟨(R u115 Z950 115),(R u98 (R Z1745 u66 66) 98),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3997 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4011,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u115 Z961 115),Z1777,Z2733⟩,⟨⟨Z310,Z4094,Z310,Z310⟩,(R (R Z1151 u55 55) u151 151),Z1955,(R u63 Z3037 63)⟩,⟨Z513,(R u18 Z1297 18),(R u98 Z2161 98),Z3613⟩,⟨Z720,Z1514,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3928⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R u34 Z1814 34),Z2789⟩,⟨⟨(R Z351 u79 79),Z4112,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1186,Z2010,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z565,(R Z1362 u155 155),Z2207,Z3729⟩,⟨Z794,(R u63 Z1562 63),(R u48 Z2448 48),Z3947⟩⟩,⟨⟨⟨Z184,(R Z4049 u126 126),Z184,Z184⟩,Z1058,Z1867,Z2915⟩,⟨⟨Z398,(R (R Z4132 u109 109) u126 126),Z398,Z398⟩,Z1214,Z2044,Z3317⟩,⟨(R Z616 u92 92),Z1404,(R u48 Z2235 48),Z3857⟩,⟨(R u82 (R u65 Z859 65) 82),Z1646,(R u98 (R u82 Z2583 82) 98),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z244,Z4068,Z244,Z244⟩,(R u18 Z1094 18),(R u34 Z1911 34),Z2977⟩,⟨⟨(R u65 Z446 65),(R (R Z4164 u120 120) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,(R Z2115 u109 109),Z3495⟩,⟨(R (R Z670 u79 79) u109 109),Z1490,Z2283,(R Z3908 u109 109)⟩,⟨(R u82 Z909 82),(R u34 Z1726 34),(R (R u115 Z2645 115) u123 123),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4015 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u115 Z1782 115),(R Z2747 u125 125)⟩,⟨⟨Z318,Z4098,Z318,Z318⟩,Z1156,(R (R Z1983 u55 55) u167 167),Z3074⟩,⟨Z541,(R u18 Z1306 18),Z2173,Z3637⟩,⟨Z736,Z1527,(R u63 (R u48 Z2385 48) 63),Z3935⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1021 u92 92),(R u98 Z1829 98),(R u127 (R u115 Z2843 115) 127)⟩,⟨⟨(R Z377 u136 136),Z4117,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1191,(R u48 Z2016 48),Z3196⟩,⟨Z592,(R (R Z1388 u92 92) u95 95),(R Z2217 u123 123),Z3793⟩,⟨Z814,(R u63 Z1569 63),(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z194,Z4053,Z194,Z194⟩,Z1065,Z1881,(R (R Z2935 u61 61) u185 185)⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,(R Z1230 u120 120),(R (R Z2063 u112 112) u120 120),Z3328⟩,⟨Z622,Z1412,(R u48 Z2242 48),Z3896⟩,⟨(R u18 Z890 18),(R (R Z1656 u95 95) u128 128),(R u115 Z2623 115),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z276,Z4074,Z276,Z276⟩,(R u82 Z1108 82),(R u34 Z1922 34),Z2994⟩,⟨(R u65 Z452 65),Z1271,(R u34 Z2125 34),Z3517⟩,⟨Z698,(R (R Z1497 u95 95) u125 125),(R (R Z2302 u61 61) u173 173),(R Z3914 u120 120)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1732 98),(R Z2671 u51 51),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4019,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z974 18),(R u115 Z1792 115),Z2753⟩,⟨⟨Z332,(R Z4102 u126 126),Z332,Z332⟩,Z1168,Z1997,Z3091⟩,⟨Z548,(R u82 Z1331 82),(R Z2193 u171 171),Z3644⟩,⟨Z783,Z1534,(R u63 Z2394 63),(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1032,(R u98 Z1839 98),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z385,Z4122,Z385,Z385⟩,Z1198,Z2021,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z598,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2222 u123 123),Z3813⟩,⟨(R (R Z825 u79 79) u112 112),Z1606,(R Z2512 u51 51),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1074,(R Z1899 u109 109),Z2948⟩,⟨⟨Z406,(R Z4151 u126 126),Z406,Z406⟩,(R Z1234 u120 120),Z2076,Z3375⟩,⟨Z632,(R Z1468 u157 157),Z2257,Z3900⟩,⟨(R u18 Z896 18),(R u34 (R u1 Z1668 1) 34),(R u115 Z2630 115),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z4078 u126 126),Z287,Z287⟩,(R u82 Z1115 82),(R u98 Z1937 98),(R Z3012 u126 126)⟩,⟨(R Z484 u2 2),Z1280,(R u98 Z2145 98),Z3551⟩,⟨Z707,Z1502,(R u48 Z2332 48),Z3918⟩,⟨(R Z941 u51 51),(R u98 Z1739 98),Z2693,Z3994⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4024 u109 109),Z88,Z88⟩,(R u18 Z985 18),(R u34 Z1802 34),Z2762⟩,⟨⟨Z345,Z4107,Z345,Z345⟩,(R Z1180 u95 95),Z2006,(R (R Z3096 u64 64) u188 188)⟩,⟨(R Z560 u79 79),Z1341,Z2200,Z3670⟩,⟨(R u48 Z787 48),(R Z1551 u126 126),(R u63 Z2402 63),Z3943⟩⟩,⟨⟨⟨Z149,Z4045,Z149,Z149⟩,Z1051,Z1854,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨Z391,(R Z4128 u109 109),Z391,Z391⟩,Z1208,(R u48 Z2029 48),(R u63 Z3246 63)⟩,⟨(R Z612 u92 92),Z1399,(R u48 Z2228 48),Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1628 u64 64) u160 160),(R u34 (R u18 Z2557 18) 34),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1082 18),(R Z1904 u109 109),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1248,Z2094,Z3488⟩,⟨Z652,(R (R Z1473 u61 61) u157 157),Z2269,Z3904⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1694 65) 98),(R u115 Z2639 115),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,(R u98 Z1944 98),(R u63 Z3024 63)⟩,⟨Z498,Z1287,(R u98 Z2154 98),Z3586⟩,⟨Z716,Z1509,(R u48 Z2342 48),Z3923⟩,⟨Z951,Z1746,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3998 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
