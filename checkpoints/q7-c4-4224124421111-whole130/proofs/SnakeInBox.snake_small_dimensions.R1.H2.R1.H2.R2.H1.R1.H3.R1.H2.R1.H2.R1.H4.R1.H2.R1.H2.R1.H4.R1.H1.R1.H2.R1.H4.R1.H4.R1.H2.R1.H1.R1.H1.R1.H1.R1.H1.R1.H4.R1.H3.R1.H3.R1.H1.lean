import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2577395 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113261375242286) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11611234445) (lf 50033618231379) (lf 1925339)) (node (node (lf 385031) (lf 128656685744206) (lf 385031) (lf 385031)) (lf 1548469) (lf 53332287332377) (lf 3211569)) (node (lf 119307280490633) (lf 811075) (lf 133606435250403) (lf 3359083)) (node (lf 1876137) (lf 120410416455883) (lf 7315742797) (lf 102264782405656))) (node (node (node (lf 581639) (lf 119858981978166) (lf 581639) (lf 581639)) (lf 96768768688294) (lf 133605092909203) (lf 1056889)) (node (node (lf 3422724115) (lf 126458467762266) (lf 3422724115) (lf 3422724115)) (lf 1499289) (lf 51133398212635) (lf 3522875)) (node (lf 102814874558603) (lf 47834058006599) (lf 1612345848116068390) (lf 3309941)) (node (lf 127005875314855) (lf 5436448781) (lf 13577380161131920359472) (lf 95667980976156))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 16443416787) (lf 3514795)) (node (node (lf 86321931657363) (lf 16107044965) (lf 86321931657363) (lf 86321931657363)) (lf 11584834533905444192282) (lf 6241869853) (lf 3490127)) (node (lf 990895282651824268) (lf 127008023044231) (lf 66528037642313) (lf 3359103)) (node (lf 15637815465) (lf 5436465227) (lf 1666395090623021106) (lf 11677319203))) (node (node (node (lf 9887797121270329483274) (lf 15435874371) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 92484965266054652776169490) (lf 119311441748167) (lf 3440927)) (node (lf 5838659591) (lf 103916399665309) (lf 6376087631) (lf 3408225)) (node (lf 1335331) (lf 13490512009) (lf 59930564976683) (lf 113259361976336)) (node (lf 102816082649227) (lf 62128917192781) (lf 136905641320629) (lf 1335397)))) (node (node (node (node (lf 1597575) (lf 11677769774) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 50033618214931) (lf 7852630109)) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 30239992635415) (lf 66526963769369) (lf 3309875)) (node (lf 3959660571) (lf 1859779) (lf 827491) (lf 3309933)) (node (lf 1026919682631073954) (lf 129207314800843) (lf 110016382146554406048989228) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 8929206034056095482002) (lf 8658034785)) (node (node (lf 3422773267) (lf 136354072559706) (lf 3422773267) (lf 3422773267)) (lf 2039989) (lf 12765570287405265141786) (lf 3195205)) (node (lf 120409073868939) (lf 56630151012359) (lf 128108608413863) (lf 3424633)) (node (lf 6715398561535624495238) (lf 14832738507) (lf 132506990739664) (lf 13087506460))) (node (node (node (lf 352267) (lf 133053390143546) (lf 352267) (lf 352267)) (lf 11879653521) (lf 14564368533) (lf 3244303)) (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 12550758555) (lf 53332555702301) (lf 3359063)) (node (lf 270359) (lf 1646665) (lf 136905372803303) (lf 3473791)) (node (lf 32438747504683) (lf 114912858300615) (lf 16309182643) (lf 12482723875))) (node (node (node (lf 95118293049483) (lf 16107044931) (lf 95118293049483) (lf 95118293049483)) (lf 133602945179827) (lf 118761685926086) (lf 3227941)) (node (lf 118207768879239) (lf 851282596235411612) (lf 53332555800657) (lf 3514795)) (node (lf 811043) (lf 14564270217) (lf 1630361895557480490) (lf 9664503824)) (node (lf 8633913990596238000266) (lf 62128917192721) (lf 2039929) (lf 15704342563)))) (node (node (node (node (lf 1335443) (lf 131953073193006) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 102158438002440724053245970) (lf 1711438234930479196)) (node (node (lf 114358941221000) (lf 126458199326806) (lf 114358941221000) (lf 114358941221000)) (lf 11437260579116744491030) (lf 136903762043081) (lf 3473719)) (node (lf 6107127827) (lf 1679555) (lf 1876195) (lf 3441009)) (node (lf 30239724199943) (lf 8634004080183119200394) (lf 1080994218402152620) (lf 15369175064))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 7852433491) (lf 3195139)) (node (node (lf 10403094675) (lf 15704342624) (lf 10403094675) (lf 10403094675)) (lf 1116992775226982552) (lf 990912328639266970) (lf 3342661)) (node (lf 981886983751221386) (lf 98531217821732469624815622) (lf 127558852591782) (lf 3187075)) (node (lf 3288670247) (lf 15906513101) (lf 1085497268139327664) (lf 10469769244))) (node (node (node (lf 5033517067) (lf 14362001475) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 1761367) (lf 3375385)) (node (node (lf 1677910035) (lf 133056342933606) (lf 1677910035) (lf 1677910035)) (lf 4094124085) (lf 121510733389981) (lf 3359067)) (node (lf 2214830097) (lf 5973352521) (lf 136904835915945) (lf 85771570872336)) (node (lf 58827831894059) (lf 13960339654) (lf 66528306159701) (lf 13825064995))) (node (node (node (lf 918828892453707914) (lf 16643981379) (lf 918828892453707914) (lf 918828892453707914)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3326247)) (node (lf 819738705199775878) (lf 4228309039) (lf 106390194929471084095537232) (lf 3342691)) (node (lf 1859747) (lf 58829979623499) (lf 130307900137643) (lf 131951059927056)) (node (lf 4094009387) (lf 114912858284177) (lf 1693423836756607064) (lf 16241279011)))) (node (node (node (node (lf 73735) (lf 12214362166) (lf 73735) (lf 73735)) (lf 3154468903) (lf 118211795902611) (lf 1056863)) (node (node (lf 936845489248239752) (lf 136353804124246) (lf 936845489248239752) (lf 936845489248239752)) (lf 100617260679318) (lf 136903761928345) (lf 3391803)) (node (lf 50031738707979) (lf 1745101) (lf 1892455) (lf 3359091)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 62129722695729) (lf 133051108442136))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 11879702697) (lf 6241820693) (lf 3326211)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 32439015923739) (lf 6510321755) (lf 3162443)) (node (lf 990878240020267148) (lf 118210990497927) (lf 62129454243913) (lf 3416479)) (node (lf 1384615) (lf 15906480269) (lf 63228563054643) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 786499) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 12617996333166656897094) (lf 3490077)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 4094074909) (lf 6510338139) (lf 3490139)) (node (lf 6509830161) (lf 7047028745) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 90068884478223274941366282) (lf 53331750412361) (lf 8121131093) (lf 14630469667))) (node (node (node (lf 647185) (lf 13825212494) (lf 647185) (lf 647185)) (lf 7852171315) (lf 66526963769431) (lf 3326251)) (node (lf 10330573015638421454856) (lf 1540272) (lf 1859683) (lf 3457383)) (node (lf 1417379) (lf 58829979607051) (lf 1941613) (lf 10200834072)) (node (lf 7315365933) (lf 1080978823360118984) (lf 136905574121688) (lf 100067235512366))))) (node (node (node (node (node (lf 1138823) (lf 117659421818926) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 63227757764691) (lf 1925307)) (node (node (lf 647175) (lf 131955220676686) (lf 647175) (lf 647175)) (lf 1482901) (lf 66526426865689) (lf 3244337)) (node (lf 14563877013) (lf 1630403) (lf 8634112179769926238370) (lf 3391851)) (node (lf 1482925) (lf 129206509478091) (lf 7315742765) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 12214599734) (lf 2617434119) (lf 2617434119)) (lf 11812593834) (lf 8043744303020015894674) (lf 1056881)) (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 2039991) (lf 12765570287955625001034) (lf 3350935)) (node (lf 120407060603019) (lf 56630151028807) (lf 1612345298024710182) (lf 3252619)) (node (lf 127005875364007) (lf 7315628109) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 106507) (lf 126456320278586) (lf 106507) (lf 106507)) (lf 11879686289) (lf 14295916693) (lf 3547567)) (node (node (lf 117108257235091) (lf 16108003440) (lf 117108257235091) (lf 117108257235091)) (lf 12685107379) (lf 6510321749) (lf 3162451)) (node (lf 2214813719) (lf 7896134315035445444742) (lf 66528037642281) (lf 3383707)) (node (lf 1384585) (lf 5436465223) (lf 134706483716307) (lf 11678277678))) (node (node (node (lf 86321394720907) (lf 15436636262) (lf 86321394720907) (lf 86321394720907)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3490079)) (node (lf 5838921751) (lf 103916399599773) (lf 778331) (lf 3440993)) (node (lf 319523) (lf 14564335817) (lf 1630362445917470794) (lf 117657408552976)) (node (lf 129205167055019) (lf 53331750395921) (lf 136905641074869) (lf 1876131)))) (node (node (node (node (lf 1204363) (lf 15369355310) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 63227757748243) (lf 7852630077)) (node (node (lf 97316510998665) (lf 14362083414) (lf 97316510998665) (lf 97316510998665)) (lf 1396149973036711974) (lf 66526426767385) (lf 3359031)) (node (lf 6107144219) (lf 630857) (lf 860261) (lf 3285391)) (node (lf 1368103) (lf 120410416439435) (lf 132507057873101) (lf 119856968712216))) (node (node (node (lf 13355786375) (lf 128655075131446) (lf 13355786375) (lf 13355786375)) (lf 62125695688749) (lf 1744981) (lf 8657969249)) (node (node (lf 5570256915) (lf 827488) (lf 5570256915) (lf 5570256915)) (lf 1384601) (lf 14832853203) (lf 3227973)) (node (lf 981870491076804746) (lf 56630687883271) (lf 127008828350631) (lf 3449251)) (node (lf 8486322024707362447522) (lf 15906480331) (lf 132506990739632) (lf 113260167282716))) (node (node (node (lf 614411) (lf 136351925076026) (lf 614411) (lf 614411)) (lf 16174686377) (lf 16443482325) (lf 3178773)) (node (node (lf 810733705035423890) (lf 16644874360) (lf 810733705035423890) (lf 810733705035423890)) (lf 846779546229620890) (lf 6510321693) (lf 3408215)) (node (lf 221207) (lf 5436416071) (lf 132506789404873) (lf 3506559)) (node (lf 58827026571307) (lf 114363102478534) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 95118293082253) (lf 16107724912) (lf 95118293082253) (lf 95118293082253)) (lf 102816485367955) (lf 972895731106496662) (lf 3309861)) (node (lf 118209782161559) (lf 4228341815) (lf 53332555800609) (lf 3539297)) (node (lf 1368227) (lf 1663051) (lf 15906726115) (lf 15369109520)) (node (lf 8633913991695749628042) (lf 132505178595533) (lf 66528306077785) (lf 15704809578)))) (node (node (node (node (lf 1597587) (lf 133052584837166) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 102158438020455122562727954) (lf 1711438234930479164)) (node (node (lf 936845489248239752) (lf 128657222615126) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282388647) (lf 119311441666201) (lf 3506487)) (node (lf 3959644171) (lf 1745091) (lf 1908965) (lf 3457393)) (node (lf 56628540203047) (lf 8634058123378647646346) (lf 1067481769849749676) (lf 126454038577176))) (node (node (node (lf 891803995751907463) (lf 12482797626) (lf 891803995751907463) (lf 891803995751907463)) (lf 11216124826914660876304) (lf 6241853525) (lf 3227907)) (node (node (lf 10403111059) (lf 16107044960) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 1810525) (lf 3162439)) (node (lf 85837127663781805736280084) (lf 118211393167559) (lf 127008761233574) (lf 3219847)) (node (lf 7046766631) (lf 14027432077) (lf 1990771) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 14362894422) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 48934106587207) (lf 3490073)) (node (node (lf 1677910023) (lf 136354877866086) (lf 1677910023) (lf 1677910023)) (lf 33539064438813) (lf 121510666338508) (lf 3391835)) (node (lf 6509830173) (lf 7047094345) (lf 136905372803273) (lf 9663963152)) (node (lf 58827026554891) (lf 13893189830) (lf 66528306159669) (lf 13825761358))) (node (node (node (lf 139275) (lf 16644595832) (lf 139275) (lf 139275)) (lf 8929061900174174208146) (lf 1777753) (lf 3162411)) (node (lf 963870385950048390) (lf 516151) (lf 106390194929471084095537184) (lf 3359079)) (node (lf 368681) (lf 58829979639883) (lf 15772442827) (lf 133050571571216)) (node (lf 7315234859) (lf 132505178595473) (lf 1693423836756508760) (lf 16241680498)))) (node (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 11142112670088899674150) (lf 120410819158163) (lf 1056831)) (node (node (lf 1204243) (lf 14630518874) (lf 1204243) (lf 1204243)) (lf 1499317) (lf 977398781112287384) (lf 3440955)) (node (lf 85232590957988797898440714) (lf 1876181) (lf 57731273482279) (lf 3391859)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 13577380161132188991568) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 119859250413626) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 7852433429) (lf 3350935)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 11584834534455804051498) (lf 53332555816989) (lf 3195211)) (node (lf 990895282651873428) (lf 127008023109831) (lf 62129454243881) (lf 3441021)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 1666395641519816786) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 1597536) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 12617996333166656897046) (lf 3522845)) (node (node (lf 3691175955) (lf 133057014022256) (lf 3691175955) (lf 3691175955)) (lf 12685107381) (lf 6510338127) (lf 3539291)) (node (lf 53328528777241) (lf 14027399367) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 102816082665643) (lf 62128917192783) (lf 8121131061) (lf 14631067738))) (node (node (node (lf 5301985297) (lf 13825253454) (lf 5301985297) (lf 5301985297)) (lf 7852236853) (lf 53332287348761) (lf 3457327)) (node (lf 10268893333) (lf 581699) (lf 63229100089443) (lf 3539303)) (node (lf 1482915) (lf 99739700883462732043010058) (lf 7584194667) (lf 10939990040)) (node (lf 7315234829) (lf 941365585509941392) (lf 1990891) (lf 102266258800686))))) (node (node (node (node (node (lf 1204359) (lf 119858445107246) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 63228026200147) (lf 1794235)) (node (node (lf 647215) (lf 133054732320846) (lf 647215) (lf 647215)) (lf 2007221) (lf 66526963769417) (lf 3162419)) (node (lf 972861642219094152) (lf 1663171) (lf 8929278099347788546210) (lf 3457387)) (node (lf 1876141) (lf 113813212455051) (lf 7584194637) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 11812593830) (lf 8929188018558074372242) (lf 1056865)) (node (node (lf 3422740499) (lf 131956025983066) (lf 3422740499) (lf 3422740499)) (lf 16711606425) (lf 12765570287955625000986) (lf 3547567)) (node (lf 120409073885339) (lf 56630687948871) (lf 128108608643271) (lf 3375481)) (node (lf 127005338427527) (lf 7315496973) (lf 132507057660081) (lf 102265050841116))) (node (node (node (lf 2885787659) (lf 128655343566906) (lf 2885787659) (lf 2885787659)) (lf 16174686381) (lf 14832836821) (lf 3383707)) (node (node (lf 99516339626131) (lf 16241279077) (lf 99516339626131) (lf 99516339626131)) (lf 12685107371) (lf 53332555767837) (lf 3277139)) (node (lf 270363) (lf 8486430125394151096454) (lf 108807751456828358694338600) (lf 3408255)) (node (lf 1908905) (lf 5302214727) (lf 16309313747) (lf 12214255651))) (node (node (node (lf 95117487743115) (lf 15704342595) (lf 95117487743115) (lf 95117487743115)) (lf 92487031319405306755432466) (lf 119311441649815) (lf 3522847)) (node (lf 84023517546404981246148614) (lf 12685058205) (lf 778327) (lf 3473761)) (node (lf 352291) (lf 15638077641) (lf 1630362445917470762) (lf 119856431841296)) (node (lf 8633913991695816810658) (lf 62128917192777) (lf 1103514964915290292) (lf 15435874339)))) (node (node (node (node (lf 1335435) (lf 126455514972206) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 63228026183699) (lf 7852499005)) (node (node (lf 114910844559501) (lf 14362124374) (lf 114910844559501) (lf 114910844559501)) (lf 1396149973036711958) (lf 136903762043093) (lf 3408183)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 893029) (lf 3375473)) (node (lf 30239724216359) (lf 129206509461643) (lf 132507057873069) (lf 10201333784))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 5973385299) (lf 3162371)) (node (node (lf 5570453523) (lf 1876064) (lf 5570453523) (lf 5570453523)) (lf 2039977) (lf 14698569931) (lf 3260741)) (node (lf 981886983818403986) (lf 98530627489893313900199942) (lf 127558852821190) (lf 3473785)) (node (lf 8486285992611741450374) (lf 13758980237) (lf 132506990543024) (lf 117658213859356))) (node (node (node (lf 2885902347) (lf 13825065027) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 16443416725) (lf 3277077)) (node (node (lf 954862087250813074) (lf 128658296356966) (lf 954862087250813074) (lf 954862087250813074)) (lf 1548349) (lf 6241755165) (lf 3424599)) (node (lf 10551960982613844508694) (lf 5973286983) (lf 132506789404841) (lf 3539327)) (node (lf 58827831877675) (lf 114363102478534) (lf 2007157) (lf 1597475))) (node (node (node (lf 112710479126669) (lf 16241279043) (lf 112710479126669) (lf 112710479126669)) (lf 102816619585683) (lf 118761685926038) (lf 3326245)) (node (lf 118209782145171) (lf 4228341807) (lf 53332555735073) (lf 3162467)) (node (lf 1400995) (lf 50033081294923) (lf 15906726091) (lf 126453501706256)) (node (lf 1417261) (lf 114912858316945) (lf 13872528070710125199448) (lf 16107044899)))) (node (node (node (node (lf 873787397950750854) (lf 136351119769646) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288719399) (lf 120410953392339) (lf 1711438234930348092)) (node (node (lf 114361021636748) (lf 131955757547606) (lf 114361021636748) (lf 114361021636748)) (lf 12282388631) (lf 136903762043033) (lf 3522871)) (node (lf 6107127819) (lf 1679561) (lf 1941733) (lf 3482023)) (node (lf 56628003266567) (lf 1679437) (lf 1974385) (lf 128653061865496))) (node (node (node (lf 84122371432583) (lf 13087752250) (lf 84122371432583) (lf 84122371432583)) (lf 11879702701) (lf 7852466261) (lf 3260675)) (node (node (lf 12013723795) (lf 16241279072) (lf 12013723795) (lf 12013723795)) (lf 33539064487979) (lf 53332555817045) (lf 3211591)) (node (lf 85837127663781805736280076) (lf 127007486189767) (lf 1908841) (lf 3375485)) (node (lf 7046832169) (lf 15906611405) (lf 64329148555347) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 14630469699) (lf 11476770955) (lf 11476770955)) (lf 63225610018867) (lf 48934106587159) (lf 3522841)) (node (node (lf 3691192343) (lf 131957099724906) (lf 3691192343) (lf 3691192343)) (lf 4094124077) (lf 121510666338460) (lf 3440987)) (node (lf 2214797329) (lf 5436416009) (lf 136905372803241) (lf 10939924496)) (node (lf 58827831861259) (lf 1712209) (lf 7852679253) (lf 14362001443))) (node (node (node (lf 139271) (lf 117661569302606) (lf 139271) (lf 139271)) (lf 1482805) (lf 53332287348821) (lf 3244331)) (node (lf 1253401) (lf 516143) (lf 106390194929471084095471648) (lf 3408231)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 15772246187) (lf 136349106503696)) (node (lf 4094042157) (lf 132505178579089) (lf 16712114409) (lf 16643981347)))) (node (node (node (node (lf 188423) (lf 113261912113206) (lf 188423) (lf 188423)) (lf 97318524510375) (lf 133605361377491) (lf 778303)) (node (node (lf 1543675923) (lf 14630559834) (lf 1543675923) (lf 1543675923)) (lf 16711606453) (lf 1117012018828214424) (lf 3473723)) (node (lf 102814874558611) (lf 1026937276964864194) (lf 1612345848116297798) (lf 3424627)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 13577380161132188991536) (lf 10469269532))) (node (node (node (lf 900812294115631238) (lf 12483035194) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702673) (lf 14564368595) (lf 3449251)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 11584834534455804051482) (lf 6241869909) (lf 3342667)) (node (lf 990895282651873420) (lf 118211393151111) (lf 66527500755017) (lf 3473789)) (node (lf 15637749927) (lf 1695823) (lf 1666395641519816754) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 1597541) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 12617996333166656798742) (lf 3359007)) (node (node (lf 5838659603) (lf 136355548954736) (lf 5838659603) (lf 5838659603)) (lf 12685107373) (lf 794719) (lf 3318163)) (node (lf 53328528777233) (lf 14564270279) (lf 1925227) (lf 9664225296)) (node (lf 96218878664843) (lf 53331750412305) (lf 112434528969722038816768052) (lf 786467))) (node (node (node (lf 385035) (lf 15369617486) (lf 385035) (lf 385035)) (lf 1482931) (lf 66526426882073) (lf 3522863)) (node (lf 10268893321) (lf 614467) (lf 106993846205060452603936802) (lf 3178857)) (node (lf 1417385) (lf 99740291179273090748661770) (lf 62129722712141) (lf 95667712540696)) (node (lf 11879686315) (lf 1080978823225868432) (lf 1990875) (lf 11677491246))))) (node (node (node (node (node (lf 1335431) (lf 11677728814) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 63228026216531) (lf 133056612221114)) (node (node (lf 9961593105863934033926) (lf 136353267253326) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1499191) (lf 53332287234073) (lf 3277107)) (node (lf 1269787) (lf 1728707) (lf 1876069) (lf 3244397)) (node (lf 1876149) (lf 129207314784459) (lf 7584194605) (lf 113259898847256))) (node (node (node (lf 4765048839) (lf 15369420854) (lf 4765048839) (lf 4765048839)) (lf 11745444006) (lf 8929206032956583854226) (lf 8658034801)) (node (node (lf 5570224147) (lf 133055537627226) (lf 5570224147) (lf 5570224147)) (lf 1482905) (lf 12765570287955624935450) (lf 3178821)) (node (lf 120409073868947) (lf 47834057990151) (lf 128108608643239) (lf 3408249)) (node (lf 127005875298439) (lf 14027432139) (lf 132506789224625) (lf 10469531676))) (node (node (node (lf 221195) (lf 131953878499386) (lf 221195) (lf 221195)) (lf 132503030833297) (lf 16443449557) (lf 3244301)) (node (node (lf 99516339658901) (lf 16242221170) (lf 99516339658901) (lf 99516339658901)) (lf 12550824091) (lf 6510321741) (lf 3342675)) (node (lf 4228128795) (lf 8486466154191170060422) (lf 108807751488355205353373736) (lf 3441023)) (node (lf 1400875) (lf 12322848423588720623686) (lf 16309313715) (lf 12215148598))) (node (node (node (lf 112709673787531) (lf 15705071722) (lf 112709673787531) (lf 112709673787531)) (lf 100617462112403) (lf 118211661586583) (lf 3178789)) (node (lf 118207768879251) (lf 12684992669) (lf 778319) (lf 3490145)) (node (lf 417827) (lf 15638143177) (lf 1630362445917274154) (lf 9664462864)) (node (lf 8633859947400709554314) (lf 53331750363153) (lf 1117027413064843444) (lf 15436374118)))) (node (node (node (node (lf 1597579) (lf 128654538260526) (lf 1597579) (lf 1597579)) (lf 15906218125) (lf 102157552558725185994768402) (lf 7315628093)) (node (node (lf 96766755176584) (lf 15369683030) (lf 96766755176584) (lf 96766755176584)) (lf 1396149973036613654) (lf 119311441764505) (lf 3424567)) (node (lf 3959644179) (lf 1646787) (lf 958565) (lf 3408241)) (node (lf 56628540153895) (lf 8043708269824413548682) (lf 132507057627309) (lf 10201374744))) (node (node (node (lf 13355901063) (lf 133053121708086) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 6241820755) (lf 3187075)) (node (node (lf 10134659219) (lf 15435874400) (lf 10134659219) (lf 10134659219)) (lf 2039961) (lf 14698504347) (lf 3293509)) (node (lf 981886983818403978) (lf 98531217785703672605851654) (lf 127558852821158) (lf 3506553)) (node (lf 8486322021408760414342) (lf 14832771277) (lf 132506722107568) (lf 119857237147676))) (node (node (node (lf 5033385995) (lf 13826023502) (lf 5033385995) (lf 5033385995)) (lf 16174686353) (lf 9003002018649834406036) (lf 3211543)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 121510733455517) (lf 3490135)) (node (lf 2214830105) (lf 7047028807) (lf 136904835915977) (lf 83572547584016)) (node (lf 32438747488267) (lf 13960339658) (lf 8121131123) (lf 1597603))) (node (node (node (lf 112711552966797) (lf 16241942642) (lf 112711552966797) (lf 112711552966797)) (lf 6863008549520194945170) (lf 118761685827734) (lf 3309863)) (node (lf 118209782145159) (lf 516155) (lf 53332287299617) (lf 3309923)) (node (lf 1466531) (lf 58829174317131) (lf 15906726059) (lf 128652524994576)) (node (lf 3288703019) (lf 132505178595529) (lf 1693423836756607080) (lf 16107462768)))) (node (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 34637770743847) (lf 133605092925651) (lf 1711438234393477180)) (node (node (lf 114361021636744) (lf 133055269191766) (lf 114361021636744) (lf 114361021636744)) (lf 12282290327) (lf 136903762026649) (lf 3359035)) (node (lf 6107389979) (lf 1745097) (lf 2007269) (lf 3506545)) (node (lf 56628540137479) (lf 5436448843) (lf 62129722695761) (lf 131951596797976))) (node (node (node (lf 110511187370119) (lf 113262180548666) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849709) (lf 7852499029) (lf 3293443)) (node (node (lf 14161207443) (lf 16643981408) (lf 14161207443) (lf 14161207443)) (lf 33539064422427) (lf 53332555817037) (lf 3342663)) (node (lf 846763051944411276) (lf 127008023060679) (lf 66528037642343) (lf 3391869)) (node (lf 11879653543) (lf 14832738445) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 14631329882) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 48934106488855) (lf 3244315)) (node (node (lf 5838675991) (lf 133056611369066) (lf 5838675991) (lf 5838675991)) (lf 4094124061) (lf 121510666272924) (lf 3473755)) (node (lf 6509830169) (lf 7047159881) (lf 8855486620552901755048) (lf 95667175669776)) (node (lf 90067113590792198824411146) (lf 53331750412365) (lf 7852679221) (lf 14362632278))) (node (node (node (lf 385041) (lf 119860592590926) (lf 385041) (lf 385041)) (lf 4094074931) (lf 53332287348809) (lf 3309867)) (node (lf 10330573015638421454868) (lf 1548465) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 1384611) (lf 58829174300683) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 7315267629) (lf 132505178546321) (lf 16712016089) (lf 16644333688)))) (node (node (node (node (lf 319495) (lf 117659958689846) (lf 319495) (lf 319495)) (lf 96768768688294) (lf 120410953375891) (lf 210015311609918)) (node (node (lf 1812111379) (lf 15369715802) (lf 1812111379) (lf 1812111379)) (lf 1499305) (lf 1794139) (lf 3506491)) (node (lf 120407060603027) (lf 1630279) (lf 1612345848116297766) (lf 3539315)) (node (lf 127005338443943) (lf 7315529805) (lf 13577380161132188794928) (lf 10940022812))) (node (node (node (lf 900812294652502150) (lf 12483076154) (lf 900812294652502150) (lf 900812294652502150)) (lf 16174686383) (lf 14832804051) (lf 3482023)) (node (node (lf 10182981059645553156114) (lf 15705350250) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11584834534455803985946) (lf 6241869901) (lf 3359055)) (node (lf 8117414155484147122316) (lf 127007486173319) (lf 66527500754985) (lf 3539325)) (node (lf 1450153) (lf 44535523139655) (lf 1666395641519685682) (lf 136349911810076))) (node (node (node (lf 909820593553113227) (lf 1876163) (lf 909820593553113227) (lf 909820593553113227)) (lf 63225878437907) (lf 12617996332616565440534) (lf 3408159)) (node (node (lf 3691175943) (lf 136355683172466) (lf 3691175943) (lf 3691175943)) (lf 12685107357) (lf 6376087639) (lf 3375457)) (node (lf 53328528744465) (lf 15638012103) (lf 59930565173323) (lf 13087408144)) (node (lf 129204361732267) (lf 62127843434513) (lf 136905641320661) (lf 1335392))) (node (node (node (lf 647179) (lf 126457662455886) (lf 647179) (lf 647179)) (lf 12685058227) (lf 66526963769429) (lf 3178801)) (node (lf 10268876937) (lf 680003) (lf 106994141352965631956762658) (lf 3309929)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 62129722712109) (lf 100065759117336)) (node (lf 12684992683) (lf 1728595) (lf 1990843) (lf 13087653934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc72470c41d08d1 0xf541e748e386c6 0xf4c1ad83ce91cb 0x23a603b876c91cf) (w 0x1972475c7430de5 0x14dc45b465d8e86 0x12243c948ed915e 0x22cc244879691df)) (q (w 0xfb41e748f191ba 0x234c47788ae91e7 0x23d6395872891df 0x23de394872b0e21) (w 0x127247cc1171079 0x140429648fb86c6 0x23fe249831c91fb 0x1ca4480c72b0dc5))) (q (q (w 0x17b2481c4f70e53 0x45c42149058a6e 0x197436f49079142 0x19143a0861e9213) (w 0x242e3a187248c8b 0x1d02486c7430dbd 0x244636f890f8e86 0x245627b89138c3e)) (q (w 0x241428e88eb0e49 0x1d0c34b49178a6e 0x233c1f4876c8d2f 0x1abc36e866a9233) (w 0x1be248dc30d02ea 0x247e291891d8c7e 0x187c487c90f0e49 0x17ba491c9051243)))) (q (q (q (w 0x242c34549258e4a 0x249e18f83d29217 0xf4a494c1bd0ab5 0xe9c471492b867a) (w 0xf42497c3d1125b 0x1d0c3864931874e 0x168449ac7411267 0xfc418e49378c3e)) (q (w 0xe1418e43ed87da 0x24e6321866487e3 0x86a49dc1e3044d 0xf541e8493d8326) (w 0x25063a5861e927f 0x250e30f86430e99 0xc7c1e846658cca 0x13da4a3c459128b))) (q (q (w 0xf4a4a4c3e902be 0xe2c1e9492f925e 0x1374271889a9297 0x1d8c19d876c929b) (w 0x1a163988684929f 0x25460ba82630cce 0x254e1af85290ab1 0x184a4aac2850bcd)) (q (w 0x255e31085db05a2 0x25662d783b10b55 0x256e11685430b39 0x11ba014c029007d) (w 0x1bca4aec35b06c6 0x1672379c59b1266 0x15ec29b85f311ee 0xfac18e48f78c42))))) (q (q (q (q (w 0x88a499c35b068a 0x25860ef895f846e 0x14ba4b1c27d04dd 0xa9c0c449658346) (w 0x1cdc39c86e092cf 0x214c3eb801492d3 0x25b637486e692d7 0x1a3a360c6e90d81)) (q (w 0x242427a463d8c7a 0x25be3a186d08d1f 0x190434f49718dbe 0x1a6639c869892e7) (w 0x25cc36c49758cbe 0x215c3ed801492e7 0x1f7c42d80148fb7 0x20d43e580148fbf))) (q (q (w 0x25de31d86b08f97 0x187a4bcc33b0795 0x250c34a47478e8e 0x259e15589669287) (w 0x87a47fc48f11fd 0x18fc33d497b8346 0x4bc005812c8cf7 0xc743f18014825b)) (q (w 0x1a2e3a1868a825f 0x198c14786410d25 0x25f639586cc8fc7 0x1982364c7430d91) (w 0x1f1c00a497f8c7a 0x1c543a447c79036 0x19f6321867c9303 0xbe24c1c1dd0445)))) (q (q (q (w 0x68c14c4985846a 0x207c23c8830930f 0x1ce439b49899046 0x190632086629317) (w 0x622331c2350311 0xc323ebc88f0fae 0xbcc3fc498d8d4e 0x18ec336498f85ea)) (q (w 0x8e4331463b82ea 0xc0c18384708cc7 0x26460d182248cdb 0x1d0c35f4993847e) (w 0x265639c86d28d7f 0xf424cbc33b07a1 0x16e429149998666 0x22542a488909337))) (q (q (w 0x189431088b6933b 0x268612282f8933f 0x1fea1a3c303068d 0x269617a89a385de) (w 0x22224d3c4e71001 0x22824d4c4e509c6 0x14ca4d5c8d1080e 0x14824d6c3030612)) (q (w 0x1ffc00a49af8a6e 0x1f4c00a49b18f86 0x137444547d3909e 0x137445749b389ca) (w 0x22d427d88b0936b 0x137445649b789ba 0x1ec4085889a9373 0x26f649985ae9377)))))) (q (q (q (q (q (w 0x15620d6c16b0359 0x26fe2d685ab06ca 0x270642181090f6d 0x16ba3a5c6e90e95) (w 0x1c4a1b1c36306ce 0x11e440a463f8c7e 0x130444d47139006 0xc641fe49c38f62)) (q (w 0x1d0c38049c5862e 0xb5c0e882be8e03 0x5f40c182b0938f 0x1c76395871c9393) (w 0x16aa38cc7430e31 0xcf41e849cb8af2 0x273e20a846a939b 0x2282019c33d0065))) (q (q (w 0x1a324e8c8210326 0xba2346c71b0e72 0x14542c949d38502 0x275e4c5872693ab) (w 0x249a4ecc1db0445 0x1cc4316492786d6 0x5d4000866713b7 0x277e0e581d313bb)) (q (w 0x17c24f0c5d10be1 0x1ce438d49e38912 0x16f438c87248e37 0x16f4346828c93cb) (w 0x18b4000468d8c3a 0xd6c1a3462d8c5e 0x1c3e4c5870e8c5f 0x16fa4f3c02f07a1)))) (q (q (q (w 0x242c2f949e98b9e 0x18bc1e749eb851e 0x7f40f4462f87a6 0x6ae0b581aa93db) (w 0x27be42581d11029 0x1a824f8c3ef0639 0x173c30a46438c86 0x27ce0c985228d43)) (q (w 0x18424fac6970e69 0xe341e949f78996 0x27ee1c483d293f3 0x21e24fec5370be5) (w 0x88a4ffc4dd09ce 0xfa42d04a0183c6 0x281626e88229407 0x1f7a503c25b0b81))) (q (q (w 0x39c2354a0989ba 0x199a505c01311fe 0x28360ba86c30e62 0x1d9a507c4dd100d) (w 0x13744584a1180ee 0x1c1638a87049427 0x81411147158d3a 0x6dc1114a1583fe)) (q (w 0x286612d82bc942f 0x1592381c7390e05 0xaea38ac2bf0e2a 0x15e42d44a1b8c86) (w 0x1b0e39886c2943b 0x14d428e4a1f8d4e 0x1ae639886b89443 0x288e186837b0d4e))))) (q (q (q (q (w 0x167a512c57b0c2d 0x1cac37b4a278af6 0x1cae19d83d28def 0x28a6016803108e1) (w 0xf2a515c4450639 0x1641114a2d8666 0xb4018846e945f 0x16b40e085589463)) (q (w 0xcf42384a338b52 0x17e414285e4946b 0x28e623e85f0946f 0x11a238ac61d0e29) (w 0x16c1e74a3b8792 0x14d42e685f8947b 0x17e40e28556947f 0x290e38285669483))) (q (q (w 0x291614c81b90359 0x1dee3c2877b0029 0x1a9a3c2c28105f1 0x1a9e186800113b6) (w 0x276e129825913b9 0x291e03482e7026d 0xac20bbc1770029 0x28da158c2f9037e)) (q (w 0x1c52524c5f90a2e 0x14442814a4b83a2 0x135418c84d68a07 0x135e1f484f689ab) (w 0x1c5a526c05b07a5 0x1dc3ac47178dd2 0x88a528c7f9149f 0x24242794a53847a)))) (q (q (q (w 0x53252bc14d14ab 0x198a52cc4e501ae 0x1ce432f46638536 0x187c48785f094b7) (w 0x13ca52ec5cf121f 0x26543a24a5f9226 0x298e30f84a314c3 0x299626c86250972)) (q (w 0xdd61b683750d4d 0x17022c9c3b50b25 0x158a533c5690572 0xd8401f4a698af6) (w 0x29b60e18a6b8056 0x532537c5490b5d 0x1b4a538c11705de 0x129c53886d394b6))) (q (q (w 0x10043534a5b822e 0x8242c94a738812 0xc7253ac5af0b52 0x29de1b185ab0b1e) (w 0x532484c90909ed 0x17ca53cc2ef0212 0x240e29b84891206 0x129a53dc33b08e1)) (q (w 0x285c1134a7d8972 0x29fe1b583ce942f 0x2a06252897109e5 0xf2541c3f31421) (w 0x1a8c35e4a858386 0x2a1e000837d0c72 0x166a373c7170dcd 0xa3238bc53907ca))))))) (q (q (q (q (q (q (w 0x19940a649439286 0x1b3448084f29513 0x2406484814c8d9b 0x13da484c3db0b35) (w 0x12242794a8b87b2 0x2a3e0ab877c951b 0x1d2e30f874b0d9d 0x19945384a9188ba)) (q (w 0x2a563a2861e9527 0x2a5254bc4cb14bd 0x184454cc7370e72 0x2a7625c8a5e9537) (w 0x2a7e39b87390e89 0x2a42358c6b10619 0x1be2548c0e305e6 0x14dc28e861f1302))) (q (q (w 0x3f404746f99022 0x2a861ea84f49303 0x13c2379c6f30a39 0x1b3a486c741121a) (w 0x2a7c30b46cf8dd2 0xf541e34a9f8c3e 0x2a96321874c9547 0x1a52553c61f0582)) (q (w 0xbc23646958d4a 0xf541e54aa988d2 0xb5c15e4aab863e 0x2abe1e78800955b) (w 0x2ac62cd86e709e1 0x11a2559c6950521 0x53255acaa9068a 0x24d430f4ab781c6)))) (q (q (q (w 0x13d40a384a4926b 0x1d1437086d10c3e 0x1cdc39a87390e86 0x1b4629b851c828f) (w 0x1f0c0ab89670ef9 0x6e429747379016 0x68429747398aa2 0x1aae355830c8343)) (q (w 0x1d162cd870f0c21 0x14b429780310685 0x14b449485328687 0x259e2a485f89253) (w 0x13d255cc3d514fd 0x39c5474abb8dbe 0x1f0e3ff87c3002a 0xb0255ec383079d))) (q (q (w 0xabc3be4abf822e 0x13d4561c1571583 0x1d043a186df158b 0x129a3a0c4b90c3e) (w 0x3ac24e4743822e 0xc32563c46908e2 0x138c30f46af8d5e 0xc344bb86709593)) (q (w 0x1d263a4861e92ef 0x151a565c3eb079d 0x151e28e85230366 0x122423680e70ef9) (w 0x243430f4acd88e6 0x287e50f830c921b 0x2b3e0ac824f0ead 0x187a36cc6e90db1))))) (q (q (q (q (w 0x38c1464aa5954a 0x2b4e491881095a3 0x203237cc6f91019 0x24fc2784ad395a6) (w 0x2b5e55282bc95ab 0x1cdc567817d137d 0x244427a4ad99016 0x13d2488c4b91592)) (q (w 0x29842524ac99226 0xf544864a618c3e 0x2b7619283c695b7 0x11a256fc5350bd9) (w 0xa8c3fc4ae18676 0xa2572c2f315c7 0x5c428140298376 0x9ce0b782728377))) (q (q (w 0x108a0d4c16b0351 0x145c2f24423860e 0x14160b885048a07 0x109a138c16f04e1) (w 0x5b40f24427860e 0x7a60b681e883cb 0xe3a0f3c16d03cd 0xc1c212438f860a)) (q (w 0x10a61838428884b 0x254a0d7c16b035d 0xc0c1a245e58a26 0x9be0b7826e868b) (w 0x179a4a9c51712a9 0x5b40f545e78a2e 0xe4e182839283d7 0x24b21c8c3050721)))) (q (q (q (w 0x144c2ab492d860a 0x156e289855a8aaf 0x15622c8c5150b21 0x5bc4b145598a26) (w 0x258e0b689ec92ab 0x24120ecc16503b1 0xbec19849058c4e 0xdfe17e837e8663)) (q (w 0xdea1bec2fd06f9 0x142c2a2437b85fa 0x177628785dc8a8b 0x98a132c16704c9) (w 0x59c130426382ce 0x6660b1819884c3 0x104a2c4c50d0b11 0xbfc207441385fe))) (q (q (w 0x104617f8410881f 0x6720ebc16503ad 0x58c0cd419d82c6 0xcbe17d832e8337) (w 0x13fa196c2fb0659 0x5a427e44ff82d2 0x278e31489e289fb 0x29f24f6c4e314e1)) (q (w 0x18ac4a44a7189b2 0x256e313895a9293 0x245a499c3031265 0x18ac26b49178c4e) (w 0x29f61798ab689af 0x198a4a8c16712a1 0xbf454346638022 0x277e0b289de950f)))))) (q (q (q (q (q (w 0x2a721bac2fd06e9 0xbfc5394a9d89b2 0x240626e890094e7 0x2a02558c62b1561) (w 0xc0c4de4a8189b2 0x244626e8910937b 0x27b2481c6291205 0x18dc0004ab782aa)) (q (w 0x18e631c80008c6f 0x2318c6310001 0x18d400046338c66 0x18d633381748003) (w 0x5d2333c66902e9 0x1aa418641758cd6 0xc36356830c8cd3 0x194a30fc74d0c3d))) (q (q (w 0x1ba432c46538dd2 0x195635286548cb3 0x1bb232dc6a50cb5 0x1cc4359466b8e62) (w 0x19ce39886728d4b 0x18c2354c7330d75 0x1ccc33446318e66 0x18ce39186328cd3)) (q (w 0x1aaa333c7230ccd 0x1c2c00046ab8e46 0xc36385830c8003 0x1aba31bc6dd0c6d) (w 0x1a8c33846ad8dba 0x19e635186788ce3 0x5231cc6a30c71 0x5ec00a416b82d6)))) (q (q (q (w 0x5c60b8801482f7 0x520b0c1610029 0x5bc00a416d82da 0x5e60bc801482df) (w 0x52351c7e10029 0x1fcc00a46af8fce 0x1aee3f780148d67 0x5236ec79f0029)) (q (w 0x1fac00a46e98fee 0x563aa80148ddb 0x622003c0070311 0x440c4400d801a) (w 0x6263e781888023 0x13f227fc30109fd 0x142427f44fd8602 0x13f628484fc89ff))) (q (q (w 0x1412385c3090375 0x6f42f245058a22 0x5c618481708bcb 0x1a8a0b0c7cd02c1) (w 0x217c0c446a390ba 0x1abe43186ae8313 0x1aea359c86f0d65 0x1ea436e46bb90d6)) (q (w 0x1ba643986e88dbb 0x52376c8670dd9 0x139453e40158ebe 0xbb617689c68e47) (w 0x2a72398c4e314b5 0x139454847338c4a 0x1d5631289108e9b 0x25f4254814b08bd))))) (q (q (q (q (w 0x1e7e54a8747132a 0x166a3d4c37315b9 0x15642d747cf8af6 0x1f864ea820902fa) (w 0xbac57147e79466 0x1fbe0868aac8fd7 0x5be006800702dd 0x2a523f9c385079d)) (q (w 0xdcc53147f7932a 0x217e49a859e90bb 0x1a22437c2b70acd 0xe041e748738c6e) (w 0x296e0238a72938f 0x16a42d7820913a9 0x29a4382874894c7 0x18e2539c80f1022))) (q (q (w 0x259a53ec0e101ba 0xb9c17c4a918bbe 0x24d649a859a953b 0x26c2556c6390d8d) (w 0x2b760068011000e 0xbe415582a7048a 0x15ec54f4ae39016 0x129a54fc80f1022)) (q (w 0x152453a4ae78fee 0x2ba62bd881094eb 0x116a42fc57b10bd 0x1441bd4aeb87fe) (w 0x2bbe2fe880495db 0x8a4578c2cd05f1 0x2bd6150877c95e7 0x2b7257bca990c29)))) (q (q (q (w 0x2be640582a9055a 0xf3a57dc8f50bdd 0x1fac3fd456d8ada 0xc1a383d08fd7) (w 0x1fbc2db84a495fb 0x23417c47ef8c2a 0x246a57fc2df027a 0x255c2a0854303ea)) (q (w 0x1cd42cd859f0c26 0x1ab437f4b018e1a 0x162435687089607 0x1172582c1f90e13) (w 0x1852583c97d128a 0x161448d4b09859a 0x297440a4b0b8b0e 0x91416e82f8961b))) (q (q (w 0x18e435b832e961f 0x2c4e1ff846c9623 0x11b258ac58d0b55 0x4343f74b17852e) (w 0x130425247ef8982 0x1c7436a4b198216 0xbcc15087f89637 0x2c7e11482f8963b)) (q (w 0x16a2590c2df1349 0x202c56e4b238a6a 0x287e50f841095bb 0x116425183bf09e1) (w 0x25044be899512da 0xcc2592c747152a 0x20c35343318042 0x2ca61ed890c964f)))))))) (q (q (q (q (q (q (q (w 0x13d2595c4071649 0x26544b684a7028a 0x2cb61b98a951282 0xcc2597c24715b9) (w 0x13a433483c70d6a 0x150c2f74331890a 0x17bc29b84fc9663 0x2cc40ba82770b7a)) (q (w 0x161c2c286ad0dde 0x121423f86110c2a 0x2ca438e88f51316 0x2cce2e78747152a) (w 0x2ccc59ac57b0c21 0x2a544c584b90b9e 0x20243fe87c1102a 0xc7c1ff84689667))) (q (q (w 0x2dc2134b378946 0x17ba59cc46f08d2 0x15e456785ab0a6a 0x1d1c47a85cf0c22) (w 0x2cee40a8a951316 0x184430a81f90b11 0xf5c35587070b9e 0x1ff44048b3b09ea)) (q (w 0x121454a898b1022 0x14b22c4c81508fe 0x18e2383c3370a96 0x1f043fe81150106) (w 0x250436c8373094e 0xf5c358885d081a 0x121423f8589165a 0x25b459987fd1012)))) (q (q (q (w 0x28722c4c8151282 0x2cee2f686110a6a 0x262c3a388f50b9e 0x25b427883d5152a) (w 0x204440a85891282 0x3ac0d445899666 0xbe259ec02d1667 0x12e42c44b3f849e)) (q (w 0x2d0619b852c8b13 0x10425a1c5fb101d 0x129c18681110d8a 0x2a54596899507ae) (w 0x1ff4404837310ba 0x121423c847f1686 0x17ec4094b2d9026 0x20542c48b2c968b))) (q (q (w 0x2d1e0ac8756965b 0x2d262d683650b55 0x129a5a5c24f0b5d 0x2a5452f8995028a) (w 0x16245a2880f06e6 0x7422e4589965a 0x12e42c44b2d864e 0x1ac403f86388b13)) (q (w 0xf1a5a2c3d907ae 0x18e25a6c39d0732 0x2d3e1e3804b003a 0xe425a8caef1025) (w 0x9a456e4b538756 0x205452e8b5084d3 0x2d563898b518b12 0x103a5abc95703ad))))) (q (q (q (q (w 0x2d662de85bb015a 0x325adc1231361 0x12c1bf4b5d85ca 0x3a4547437f878e) (w 0x107c4d847c38f86 0x2d861668ae296bf 0x13ec198855f0c26 0x1ff44048601101e)) (q (w 0x173c263847f08a2 0x2d8e40284890efa 0x157c3028b010ff5 0x11443e0833109fa) (w 0x131c35686ef09d2 0x121423f87fd1012 0x13ec300880e8663 0x2d645b188110662))) (q (q (w 0x191438e898b0d82 0x1b0c3a38a951282 0x202426385cf131a 0x121422888050ffa) (w 0x2d5440a8b5108fe 0xc7c23743318b12 0xe8c1cc85628abf 0x17f419888129603)) (q (w 0x2012198c589100a 0x93c2d64b558c02 0x1224571877c96c7 0x262c2e78615059a) (w 0xcc42fe8813152a 0x20545a88589100a 0x2d640568aac96a3 0x17ac0cb85bb0b7a)))) (q (q (q (w 0x1fe428e85230082 0x2aa4075831f1362 0x1ff4566846d08d2 0x11fc23c84730f82) (w 0x18b2556c4890efa 0x16245aa4b658082 0x2cd62e78b3496cf 0x262c4098b67101e)) (q (w 0xcc45a88811152a 0x162440285fd102a 0x14cc1af852e8663 0x2c8e591851c8b13) (w 0x5325a8c34108dd 0x39c4d8468f8d1e 0x21bc2534b6781d2 0x2da6070837490df))) (q (q (w 0x2da25b5c32508b1 0x129422f84a30222 0xc5c19b8b3896d3 0xc542a58a6296db) (w 0x2dc60678b1296df 0x2cee4c588f51675 0xc72198c331100d 0x2b225b9c4d1099e)) (q (w 0x2c0c2a24b7587b6 0x6d41ab84c3098e 0x166c2cf84f509ee 0x1d244a0863f12da) (w 0x2c0e30485628a8b 0x12c25bbc20b0129 0xeac51b8b7988c2 0x16a453183430632)))))) (q (q (q (q (q (w 0x14142a4852d16de 0x14b401881a896f7 0x9f41394b7d8a5e 0x29d440842738532) (w 0x29d640583d507b6 0xfea496c43d1259 0x16ac2d481bf165e 0x102c06e845e96ff)) (q (w 0x2e0e2a9831c9703 0x11641e384031689 0x2d161928b2d1702 0x2e16248848d0639) (w 0x2d025c3c54f0a59 0xd741a1454f8a9e 0x125c18e4b418a5a 0xa943fc4b898932))) (q (q (w 0x2e2e06b80e30efa 0x2d1423a807f164d 0xf5c1ec83251702 0x2d162258a36964f) (w 0x238e22283af11c5 0x2e3618b8553146d 0x14bc5be8415162d 0x2e3439c8a370686)) (q (w 0x2b0c2a243438a92 0x14642f487fd1012 0x2d7e5af8468962f 0xd0c40883db162d) (w 0xcc43ff880b077a 0x1ffc1a188110af6 0x2e3e19883bd1016 0xf545bd811f16b5)))) (q (q (q (w 0x1b7c26584f70f42 0xef4405864514be 0x14142a4852d0682 0x1df40ab83310ffe) (w 0xef42a48b41092a 0x14145c784730662 0xcc25a0c80f0ffe 0xf6c2bd85451586)) (q (w 0x202428c8b411022 0x203c19885e90ffa 0x2a403f862c9683 0xad43094b5b9512) (w 0x2dfc2de85790aca 0x17e418c85e30b9a 0x202c5c68813146e 0x2a241e28a66856b))) (q (q (w 0x1c0c3a3871d09f6 0x2d944c64a67952a 0x97c1ca8a670f86 0x16ec2e0831d0baa) (w 0x11bc1ff8415019e 0xca4191880308d2 0x14d428e831f064a 0x18145c687fb056a)) (q (w 0x1ff4404880b0ffe 0x13ec19883bd0f82 0x1c7437b86450e6a 0x203454a87030e8e) (w 0x203c40988071682 0x175c12b85bc84bf 0x202433c863b03ae 0x175430842b58f82))))) (q (q (q (q (w 0x14ec15a86b10986 0x15942cd859f03de 0x15ec1bb836f0e2e 0x20244088a7307b6) (w 0x1cd438684fb0ffa 0x1c0c3a3871d0c8a 0x2d6215ac80f152a 0x151c19283bf1606)) (q (w 0x263437f86c3077f 0xf641eb84c30d5a 0x1b7c27d84f714be 0x1d1c38e86f70c8a) (w 0x11cc5618a950e06 0x203415a859504be 0x17a43fe88091682 0x201c40288130662))) (q (q (w 0xf1a12fcb55101e 0xc9436786c1164e 0x66431b866e94cf 0x11741bb81b30046) (w 0x14742918b810e9a 0x1ff4404832514ce 0x66636784fb0f82 0xd0c408857b162d)) (q (w 0xcc41de880b14ea 0xd0e40787ff0a0a 0x11d435686ff0a8d 0x299c0cc836f08ee) (w 0x1f043fe8809064a 0x33c5ad419989f6 0x263418f832908de 0x14d41ca83d90a3a)))) (q (q (q (w 0x28dc18e84f50baa 0x10fc0a985bb0b82 0x2dcc55a87a107fe 0x1c740cc8803171a) (w 0x1d1c2ca86df0dee 0x13ec15a86451282 0x202c3ff8343101a 0xef43e087fd1012)) (q (w 0x203c40983310bd2 0x29d448643438966 0xdbe23984b30662 0x6643be84951005) (w 0x297c59486f702ae 0xdbc40689410e8e 0xcc42f4834308e6 0x97c259880f1026))) (q (q (w 0x666403880516aa 0x97e31a867303ad 0xd0e3a3871d0b75 0x9b6076826d0531) (w 0xc9c1ed8b4f08bd 0x2a44b383751022 0x13f42dd85c10b9a 0x1ac420387c10a32)) (q (w 0x20241b686ad0dde 0x14d4290436d8ffa 0x166a1bbc5f906df 0x1b9431f8611147e) (w 0x1292337c6e11316 0x1b3c36c871d06da 0x25043a38a650d82 0x101c595847708ea))))))) (q (q (q (q (q (q (w 0x12e42ae88130662 0x2b721b6c8070332 0x2dfc2b5858d0e72 0x259c51b85e30632) (w 0x1d022b5c80b0a92 0x15ac51fc81107b6 0xef41b6880316da 0x201c0cc849f0662)) (q (w 0x11dc23a8b6886db 0x20242038b2b064a 0x250436c86cf0f82 0x2ad22b5c8130332) (w 0xf6c1ff8811171a 0x200c08b8741094a 0x20344a086d90ad6 0x12e430187fb06da))) (q (q (w 0xcc41de880b0ffe 0x140a1b6c8070332 0x1d122abc55702fe 0x29cc1ed857b0b6a) (w 0x12e442e83731022 0x15ae40788130332 0xc8c02685810d4d 0x14742b485630652)) (q (w 0x15ac2a4880d09f6 0x1b6437b870314e2 0x1d1c54a8405081a 0x1ff4404885d1282) (w 0xdcc40983310f82 0x14d40cc84b9101e 0x15ec5bf88108647 0x17342f186110af2)))) (q (q (q (w 0x28dc2fc83170632 0xef440586450e6a 0x66425c880f0662 0xdb61b688070646) (w 0x57c3ab83f51695 0x2e1424a877d0e66 0x2cac40888030a92 0xcc440587ff1652)) (q (w 0x12e41b684731026 0x2d8a2b5c8070332 0xf745c287570b16 0x13c4408880307aa) (w 0x1ffc25c8b291656 0xdb423983311016 0x66432286df100e 0x101c5b547459026))) (q (q (w 0x201c3a2832294cf 0x1d5c12785b08647 0x1ccc278815f07aa 0x1b7c40384b9056a) (w 0x200c24a877d0c8a 0x11cc4a086cf14ce 0x15e4191836d0662 0x2a5438184fb0ac6)) (q (w 0xdcc2b5880d1026 0x6660cc8745101e 0x1d1a15ac74b14cd 0xf542d643238e3a) (w 0xdb627984f1159e 0x2b722b5c73916f9 0x3540a647398b1e 0x1d2e0ab87328e8b))))) (q (q (q (q (w 0xcc4533c4950efa 0x296a53ac473100e 0x2cb453883d907ae 0x1b3c36c837309e2) (w 0x19144a0880f0dbe 0x6643e088090bf6 0x12e453a8803164a 0x66252dc473100e)) (q (w 0xf6c3e74a758bf6 0x66452d8aee959f 0x18441ea8a1c94b7 0x12e436f873509e2) (w 0x259c2e68645143b 0xcc459488110a92 0x2c0e40384b914b6 0x20443868acf1685))) (q (q (w 0xcc429a85490c8a 0xf1a58bc8070332 0x2ac50f83d9069a 0x21742c08a71085a) (w 0x18442fd880f06e6 0x1b0436c85f90b9a 0x202432289410e6a 0xcc40cc85b30ffa)) (q (w 0x2c0c40384b914b6 0xffc55a4b03962e 0x201a55ac80f10ba 0x2ad251fc331147e) (w 0x1ffc51f85530bf6 0x296c1988199077a 0x2c0c40188070972 0xf6c3a08330947f)))) (q (q (q (w 0xd3450f4ab5900e 0x2c0e27883c7085a 0x16c43ab81bf165d 0x2ac58183d507ba) (w 0xdcc42e858114e2 0x2ad44088a75101e 0x17342f086110af2 0x1b0436c8a3f0bf2)) (q (w 0x19144a086df0e6a 0x6642d987fd1012 0x201c25c8a5b0662 0x11c00f86a68b63) (w 0x100420483d907ae 0xdcc42e87a914e2 0x250436c86c10972 0x1bdc19285211686))) (q (q (w 0x14d458b8747101a 0x6643e087fd1012 0x17e41984a3f900e 0x114c551433194b6) (w 0x18442bc8a1d0b52 0x15ec40884b90e6a 0x29d4407837310ba 0x1b0419885cd0c22)) (q (w 0x12e432289410e6a 0x2bbc2d88a3f100e 0x1ac04741998332 0x16c6280854e8663) (w 0x1fba51fc14b0949 0x25f44a347ef85ae 0xe241e746d58daa 0x251e0a184a48713)))))) (q (q (q (q (q (w 0x250436786d908b6 0x29d62038a5b8e66 0x271c18e4aa39006 0x2aba24bc497156b) (w 0xcec2964aaf8332 0x2a8c2398a669607 0x126424b4a6788e6 0x202c3ff81570efa)) (q (w 0xf5452f81991002 0x201432286df09e2 0x125e239881314ce 0x201a24cc0511445) (w 0xc2c1974497892e 0x28c31c8a870d6e 0x128c2528025009e 0x1b244b7845b08b2))) (q (q (w 0x1472051c4f10dbe 0xc2e18f880d09f6 0x11a2511c3cb12f2 0xc2e1ff8ae10616) (w 0x299e511836b14ca 0x2abc1b5811714e1 0x250436c86030ff6 0x20045338aa3901e)) (q (w 0x1d1c37b85350332 0x15ec5514a679026 0x18442bc85a91022 0x17e42e686450e6a) (w 0xc2c2514a6794ce 0xf4a185ca2306d6 0xf543a04aa386d6 0x1d06403849714ce)))) (q (q (q (w 0x15442378b3d0a65 0x128a2a8c33b1606 0x299e23483ff1546 0x129258bc0cf13d9) (w 0x11b41ff8b25822e 0x25bc30187fb162e 0x13d437586df1272 0x1ae41be4b1787aa)) (q (w 0x1f3c408437d931a 0x15aa3e7c5350a92 0x14723e7c7cf0546 0x17e431685350656) (w 0x16ec2e085cd0152 0x11ec560432b89f6 0x2cae4098a75164f 0x2b02596ca7f0945))) (q (q (w 0x2cac4014ac182be 0x20023a0c8070e82 0x288a595c19913f6 0x1bdc0ab83811542) (w 0x1df418e85350dbe 0x153c58186450e8e 0x2cac40785050aa2 0x200c570833b082a)) (q (w 0x2004409880b0ffe 0xa942b54aa18332 0x15ae5618a5e854b 0x125c4038aa1164e) (w 0x2ba2550c741100a 0x173418c861114c6 0x203c40585f9146e 0xe2c18f8b5e9587))))) (q (q (q (q (w 0x273427d8a230a3a 0x10412e863895d3 0x1f0c35b85c10ff2 0x11bc19683ff01d6) (w 0xc7c1a6802708d2 0x1f043fe851d0a3e 0x1f0c52f40eb9006 0x14d44a2851c9657)) (q (w 0x6644008ac3165f 0x1bdc322873509f6 0x1804409880f0e8e 0x2b12561c805101a) (w 0x191436f8ac307aa 0x125c40387411542 0x1d064ca8b2c892f 0x16f2550c6e70b3d))) (q (q (w 0x2002561c5d704aa 0xcba562c199132e 0x2cb622d8459004a 0x2cf6401871314e9) (w 0x200424b8807132e 0x24325a0c8130332 0xf4a486c3d508e6 0xcec5b689290ae6)) (q (w 0x101c0514b439016 0x24345a188030e26 0x1ff428c8b4107aa 0x201c0cc88010f82) (w 0x204c402855d092e 0x1df455e88fe8147 0x297c1ea880302ae 0x1ffc23984f114ea)))) (q (q (q (w 0x25b40cc88011016 0x2caa486c8131282 0x26c41ff846d159a 0x2abc1b5838d0946) (w 0x1b640cc8801139a 0x2c2417c4a759282 0x1f0c2374abd8b9e 0x16841148abc959b)) (q (w 0x2a544c58a7507aa 0x2cf440987490c7e 0x28c4068537121a 0x125c40a88071022) (w 0x2b12051c8051026 0x29d6239890d95b6 0x20044a086d914cd 0x200419d8a750332))) (q (q (w 0x2872533c8050332 0x1d1c32288f515be 0x1b8459d86e2943b 0x204c2e78a1c94eb) (w 0x2ce255ec81508e6 0x28ca56fc3170666 0x664400880b0ada 0x1d5c0ac8b168adb)) (q (w 0x664400856d07e6 0x299c55e8adf157a 0x2cf440281991002 0x125c40388050146) (w 0x1df2051c6011026 0x11cc244846f16ce 0x23d42e785ec8adb 0x205440384f10dc6))))))))) (q (q (q (q (q (q (q (q (w 0x125c1ea85351026 0x28c2828b03158a 0x299e3ff81991002 0x11bc3be80031665) (w 0x15b623984890ada 0x2c0c29981bd14ce 0x125c40a88070676 0x20043ff80a30a0a)) (q (w 0x1b542514a678332 0x20041e7840706d6 0x128a36ac8050332 0x1b244b78459124e) (w 0x1b541ea84f10dbe 0x6644008805080e 0x191439a8b348d93 0x185236ac80f1022))) (q (q (w 0x55c4c5877d16c2 0x29d42f684f30e4e 0x1b5453185cf0a6a 0x6644008aaf0702) (w 0x2b6c40988030d92 0x20544038a670e26 0x24a2364c0a3092e 0x1ca427946d586ca)) (q (w 0x9c35a832c8e53 0xf842e8851f0cd2 0x1be4569853707ca 0x6643fe88091022) (w 0x17463a386f7101a 0x28cc2bc8a7f0ac5 0x202c1e886f98666 0x200427885d1124f)))) (q (q (q (w 0x191436f84fb0332 0x20544068a950e06 0x14dc1854a6788a2 0x1b640cc88011022) (w 0x20343a386f71282 0x249c23988051026 0x13ec0cc880114ce 0x20544068a950e06)) (q (w 0x23fc566430b9026 0x1ffc1e583810716 0x1be40ab877d1016 0x202c52f84f10ba2) (w 0x1b7c27d81991002 0x203454a87030c8a 0x2ba22e8c451102a 0x2ab41ff85bb0bd6))) (q (q (w 0xc2c24f85d108e6 0x1bdc27d81991002 0x205440687470e3a 0xfcc5a3430b9026) (w 0x3ac29b88110ba3 0x13d423984890efa 0x114418583d509e2 0x1b7c27d81991002)) (q (w 0x1d1c38e86f70c8a 0x3ae4098815101a 0x191439289fd1021 0x144353430b901a) (w 0x15e42b18565072e 0x8c29a853d0b52 0x117428e84030816 0x2b5418f852308b2))))) (q (q (q (q (w 0x1c4c27883d50616 0x1ff440480eb1006 0x13ec0cc88010f82 0x250436786450dbe) (w 0x2a5438187470dee 0x204c4078815101a 0xc2e33486b481d7 0x201c05186c901d5)) (q (w 0x63c28f40a3892e 0x17ec05140eb8a7e 0x1ab439085dc892f 0x20542b588068bbb) (w 0x1b26199893e8ad7 0x28aa37cc021065d 0x150c31d43a98752 0xf841f286b10be6))) (q (q (w 0xb5436f872509e2 0x2a7c322840105a2 0x1ff4404880314b6 0x1672200c8110f82) (w 0x1914166870d163e 0x24344068537153e 0x2014407857b0802 0x17fc2fe85fb0ff6)) (q (w 0x1b5456244019022 0xcec405850111fa 0x15aa36ac1991002 0x100640380a30802) (w 0x2b9a2b5c0cf15d5 0x2a3c27a4721822e 0x265c2e283d50aa2 0x2c9c401455195c2)))) (q (q (q (w 0x200423989130aa2 0x17722a8c8150332 0x1844437843506e2 0x1cd436c87030e2e) (w 0x250454a82d10e1a 0x203c2bd8a9f0c8a 0x17f42fd87fb100a 0x16cc3fe88090bfe)) (q (w 0x15462a8880d1022 0x10d613d84350bb9 0x177621080ed08d9 0x10d630b84350c21) (w 0x201c05185510801 0x1c342f5859a8aa3 0x15ec0a386450c22 0xffc40886d5101e))) (q (q (w 0x20144cb83d515c2 0x664400833b11c2 0x51e2f4871308e6 0x6c429080210659) (w 0x1ab433481750d6a 0x18441f081f50bb6 0x1cd437b859b0b3a 0x19143a38a9f0e1a)) (q (w 0x202424b880f0af6 0x11e424287c10ffa 0x203429b819908fe 0x201c0518401028e) (w 0x23ca0a3c5511022 0xeac2d443838706 0x125e1d583ce8803 0xdac3a145518b52)))))) (q (q (q (q (q (w 0x25041ea86d9079e 0x1fec40286df09e2 0x20042ff85fd0c8a 0xfac4f846d58332) (w 0x28c36a880691c3 0x2b842e18b028dab 0x172a47ec54912ce 0x105c2ef846d052a)) (q (w 0xfbc2a98a62921b 0xfbc5164553863a 0x26c4210846c924f 0x1f0e1e783850f86) (w 0x298c2f081bf0e71 0x15244b385a90b5e 0x2bf42fe83928bc3 0x1ce62a98317079e))) (q (q (w 0x24344d887f30aa5 0x1ffc0dd880b0bba 0x273440a85fb11fa 0x17760cc880108e6) (w 0x128c04d842d143d 0xe041c288051362 0x13d41a883cf06d6 0x11442d987fd1012)) (q (w 0x1b6432286df139a 0xe540cc88011282 0x200423989cd0f86 0x2d44aa409b8332) (w 0x1f0e23685cb0bfe 0x26c2a984170bbe 0x17ec0dd880b0bba 0x205423988fd0ffe)))) (q (q (q (w 0x1f0a04dc1991002 0x154c20b85df121a 0x17ec0dd809b07d6 0x200440587ff11fa) (w 0x26e23988150332 0x1fec08c801f0c71 0x14843e087fd0bfe 0x16a420484530a6a)) (q (w 0xdac1d584a3094e 0x271c1e786b1100a 0x11dc3fe8809072a 0x1ce4406880308ea) (w 0x25043a386d90dee 0x202c3ff85fb0bc2 0x200440a84730136 0x2b04564409b8332))) (q (q (w 0x26c1ea83f30eae 0x200405188070daa 0x26e0a388150332 0x238208cc4730da9) (w 0x1ffc5708997082e 0xdac55741bb9016 0x28cc2bc861710de 0x17a440584f507aa)) (q (w 0x177654a8703132a 0xb3430b857915b1 0x177e0ab877d15c6 0x177c27a86c90bb9) (w 0x203c32286df0e6a 0x17f42fd87fb100a 0x20040dd85e90bfe 0xeac3f041bb8332))))) (q (q (q (q (w 0x177e51983cf0bbb 0x15462e585250aa1 0x17ca13fc27f04dd 0x9a40d445e18a6a) (w 0x16a4297824b0412 0x15442e385e112b2 0x29d42e686e311ea 0x66440083d1067e)) (q (w 0x9a42f08a6284d3 0xdb2134c6e311ea 0x17a438987370b1e 0x15462e68a1c86db) (w 0x9142d6820d05f1 0x15442e5827d15ba 0x298c1e8854d0a4a 0x200452f826906da))) (q (q (w 0x17ec2f487130332 0x1b2a134c5fd100a 0xf4418f84590e82 0x17f4402826907fe) (w 0x1c4c40181991002 0x100453142698bd2 0x10062ee8a3286db 0x200440582690bbd)) (q (w 0x2b6c2fd85e90332 0x298a134c5e90e26 0x17ec2a8c3d106be 0x9a42eec3ef062a) (w 0x28c40381190376 0x26c0cc8801028e 0x28e1ea85de8137 0x13da08cc68704c1)))) (q (q (q (w 0x265c1ea859b0dce 0x12620a3cb030a6a 0x1c0c31f85650e2e 0x13ec54a874914e6) (w 0x15ec0cc87fd1012 0xf4a0ddc80f1022 0x11cc2348269895a 0x2004403833b028e)) (q (w 0x1be422e41478332 0x159a24cc74712fa 0x12622efc1d50096 0x1ac44c686a514fa) (w 0x131c26184e907ca 0x151423c84f68933 0x1c0c36f85df0932 0x51c4018a950c8a))) (q (q (w 0x20442bd81bb101a 0x6643e087fd1012 0x18143fd84c70986 0x12e44028601101e) (w 0x2c0a0a3c8070136 0x14d453144998a92 0xf3c18f83810a3a 0x203427d854587a2)) (q (w 0x13dc1ea84990bbf 0x1d1c32286f70dbe 0x18042828147101e 0x201c04d84b9100a) (w 0x66440088130ffe 0x12c22f0c813161a 0xfac2a984151476 0x1bdc54481070a8a))))))) (q (q (q (q (q (q (w 0x14d451146878e8e 0x12b419e8a371266 0x33c236846f082a 0x203437b84fb0d0e) (w 0x203c40584990e8e 0x204c3ff86010a0a 0x15b224cc1991002 0xcec58185330a9a)) (q (w 0x13ec1918b588adb 0x2634361856d101a 0x126440a85cf090a 0x202440185e108e6) (w 0x131c26184b30ffa 0x51c40781991002 0x12e440286010a0a 0x204c3ff88070136))) (q (q (w 0xc7c5c5845c8647 0x1ffc28285490a5a 0x15b61a9851c8933 0x13dc1ea84990bbd) (w 0x19144be86f70dbe 0x203c0cc88010e8e 0x14140a38b0d1026 0x26c25c88050c02)) (q (w 0x204c19187ff100e 0x2a24089832a8933 0x13ec2a3845308ae 0x1bdc31f87cf101a) (w 0x2a543a387490e36 0x11cc3e087fd1012 0x11dc228871308f2 0x11dc4c686ad0dfe)))) (q (q (q (w 0x1654191849909d2 0x1fec4078505028e 0x20243ff86050c02 0x201426384c30ffa) (w 0x204c403809b0972 0x26c25c88050bfa 0xcfc1e84147900e 0xcae21e84268647)) (q (w 0xcfe05d80b314f5 0x126629683671251 0x2e1a2efc7250bd9 0xf5448a45e1866a) (w 0x1b261d8831c8d0f 0x14140ab82a50ef9 0x14d458687ff0c02 0x13ac322870d0b36))) (q (q (w 0x15ec409814709da 0x2014300880f1022 0xa96403809b0972 0x4e409d820b0e6d) (w 0x12c41c0831d0192 0x55c3be880b0ffe 0x12be25783ce8d97 0x12bc36584ad079d)) (q (w 0x132c3d084b316de 0x12e440281470c02 0x66440088070136 0x51c15285d1054a) (w 0xa960cc8801100e 0x1d1c37b85d10a89 0xa9440681bb09f6 0x131c2618601101e))))) (q (q (q (q (w 0x26c25c8805028e 0x204c0cc8801100e 0x26c25c8aee828f 0x116a04dc147100e) (w 0x101c22c4147880e 0x6ee49085f28333 0x26a152c643057d 0x28da04dc8070c4a)) (q (w 0x111c28144af8bfa 0xfa455084d68ba3 0x1b56572809a8d97 0x1be62658b210f41) (w 0x252456e82430ead 0x2c743fc877d0536 0x1c4e0df809b05e6 0x17fc2b281cd0ff5))) (q (q (w 0x1ac4335863b09fe 0xf842ed85d9131a 0x167c2f885430a82 0x1c0431f88f50b3a) (w 0x202436f86e50dc6 0x15ec30d87c10ffa 0x1fe239bc81311ee 0x1fec56e82eb053e)) (q (w 0x1ce614082df05ce 0x166630b85990be5 0x1d062ed85d91615 0x1f0e30d85430be5) (w 0xbcc0ab8af50ff1 0xf942a085a08f9f 0x43425247e18c36 0x1d5c3a086ca8fe7)))) (q (q (q (w 0x90c3e187e10be2 0x1b8c56e863f11ea 0x1fe4279829b0dca 0x1ff440482f30f9e) (w 0x8a404d861b0f82 0x1cdc4074741837e 0x17c42e788130bf6 0x26c30d86e311ea)) (q (w 0x1b543a088148e6f 0xb7457c474185f2 0x23d42cc47c18fd6 0x1b8437187371316) (w 0x2b722ccc09b0c36 0x1d5c3be82ab16ee 0x13c40ae815b07aa 0x1f0440a859909e6))) (q (q (w 0xbdc14087390f42 0x26c30d8741059a 0x205439b871282bb 0x1be417c822915ca) (w 0x576408809b02ba 0x20542448b1d0ef9 0x201c04d815d0daa 0xb405b816a82bb)) (q (w 0x1b5616b86168b33 0xafc371c1c70445 0x11bc21e892e8df3 0x2c2a389ca35067a) (w 0x207239bc5410a86 0xfcc1e74739810a 0x43c08986388e83 0x44408a86368eaf)))))) (q (q (q (q (q (w 0x1f0603c87588f43 0x209c008800d0f8d 0x1f3e2e785ba8f87 0x20723e1c0070f85) (w 0x90411147e180f2 0x285c0d782268fd7 0x20060258a868ff7 0x89a402c031044d)) (q (w 0x892404c22512c6 0x67c297480b8482 0x23f61d3839290df 0x2a723e1c8270f85) (w 0xb943e1490d8486 0x2c40a0493385ce 0x6f40d740b1827a 0x26c62f5861092c7))) (q (q (w 0x1f0a4f8c19f043d 0xbb24fec2dd05b6 0x8a45134a1d821a 0xa9c15587c29447) (w 0x28b619a831c9457 0x28ee507818b044d 0x282252dc2991409 0x292a533c4b10166)) (q (w 0x27d45124a4b85ae 0x2c8a539c2d705da 0x292c34e8579123a 0x17f450989b705da) (w 0x282234ec94d0c02 0x29d64d980ed01de 0x27fc4d9892b14cd 0x17e2495c8e3129a)))) (q (q (q (w 0x96c2de4a67968a 0x28dc2ab8a4094fb 0x94412d8a5a8aaf 0x1c6428f85c10316) (w 0x18642cd870d11d6 0x175c2ea891a946f 0x2a3e230892e94b7 0x27fa54fc6011299)) (q (w 0x16642374aa187a6 0x62c4f54aad88d2 0x27ae29685330a6a 0x22dc4f585fd0a09) (w 0x180430e8619091a 0x29d45028473019e 0x216c19d8ae11296 0x26cc53d894d09ba))) (q (q (w 0xcec570892f13fe 0x26cc4dc84dd10b6 0x24ac1e549eb93fe 0x26cc234894b08e2) (w 0x27fc4a684dd10b6 0x181441e492b9372 0x33c30e828d04b6 0x11c44a58a75140a)) (q (w 0x26cc26e894d13fe 0x1c942e785f09297 0x252c23986190d16 0x24ac1c08b85116e) (w 0x137442d88b508d2 0x26e44d989ff129a 0x2532345c94d0bfa 0x2a0c34e492b8bfa))))) (q (q (q (q (w 0x27fc083811f0f62 0x13744a68605107a 0x252e1e484008d3b 0x1694541c2030445) (w 0x8dc4df45a593aa 0x198c1114aaf82fa 0x169455781e90ff6 0x12c434e8a0f0fce)) (q (w 0x173c48b88b31296 0x11cc5c28445116e 0xc7c42d89b908da 0x26dc18c88b50666) (w 0x28244f589b51256 0x26cc4ff868b067a 0x169626e894d0c0a 0x2882331c5cf0d19))) (q (q (w 0x173434885f9123a 0x22dc30e868d051a 0x29d4502825b0cc6 0x20f42d280cf08ca) (w 0x1a2c18f894d0c0a 0x26dc26e88b51366 0x16964f589b51256 0x133c30a82d70f61)) (q (w 0x88c50746638966 0x1ec2346c1c703a2 0x41c08484b1099e 0x159430582be8d3b) (w 0x1c0c37d86430c3a 0x169c346460b8dea 0x1474520860b079e 0xe2c4da89b90a6a)))) (q (q (q (w 0x182e2e689ff129a 0x283c31f8a230445 0x15ec3098a4b0e7a 0x148a346c2d70c32) (w 0x190c47582ed1476 0x283a39ec73f0e6a 0x3411b891780ee 0x184c2bc85ab037e)) (q (w 0x22cc1f987670e7a 0x1ec41ea82d70d1a 0x12c402c8123147a 0x17e453385cd0bc6) (w 0x24ac4db831f0c32 0x1a7424689eb136a 0x26cc4ff868b0716 0x16944dc894d09ba))) (q (q (w 0x3ec06545e39426 0x12c422781230506 0x147437a898b0cc6 0x178c29a85f50c16) (w 0x284c18f86190d3a 0x27ac4da892b136e 0xccc2d2838b0016 0x13744a689ff0d16)) (q (w 0x32e4d9848d08da 0x73412b853f1419 0xafc15e851d16b2 0xb5c32188eb0e32) (w 0x198c3d8873f0e6a 0x139430e8619099e 0x1f74455894d093e 0x14fe2e7842b09ba)))))))) (q (q (q (q (q (q (q (w 0x148c0c58227122d 0x17d611f82228bc7 0x1bec32182ed141e 0x22cc1f987670bc6) (w 0x28f43d883d50d1a 0x14fc25880590246 0x1a7406588b70b9e 0x16941c58605107a)) (q (w 0x26d44a68a13136e 0x27fc345831f13d6 0x180426e892b116a 0xccc55a80cb929a) (w 0x216c4dc89b30d16 0x14fe26e89ff129a 0x1a3429d853914b5 0x73429f83d50de6))) (q (q (w 0x186416b8715038e 0xc7c3ee88ab10b2 0x26d44db8395116a 0x284c2bd8605107a) (w 0xccc065831d0c02 0x216c4dc89b30d16 0x25344f5892b09ba 0x47c50441cd93fe)) (q (w 0xcf45b984b10246 0xccc065831d0702 0x216c4dc89b30d16 0x14fe4a689ff09ba) (w 0x1ec408481cd1165 0x2534302883d0a7e 0xc741c08acb09ba 0x26e434583330196)))) (q (q (q (w 0x216c4a689ff1366 0x26e449740cb89ba 0x105426e885b13fe 0x32c4d98461129a) (w 0x23b42bd8a36839b 0x26e43028557107a 0x107445a841507fe 0x22cc4d9894d0196)) (q (w 0x284c4db89b509ba 0xcec23389b5153e 0x27fc1ea83eb1542 0x105418e81cd083a) (w 0x26e44a689b30196 0x27fc1e784dd10b6 0x73419983d2839b 0x32a0e6c9b313fe))) (q (q (w 0x32e0e6894d095a 0x11ba0e6c8fd07a1 0xd1220ec3d1125a 0xd16238846d06ba) (w 0x89a29fc3910961 0x6a22d2c16d02d6 0x178e2968533037a 0x11ba305c1d11161)) (q (w 0x186619e8a35087a 0x1814300860b1079 0x198e1b385308c17 0x178a345c33b0a65) (w 0xc2c196468d8676 0xebc1fe430b85f6 0x1a7638d85be87fb 0xa2a379c67d0435))))) (q (q (q (q (w 0x2c0c45d46f584b6 0x29ea37dc5110a26 0x107619d872b083a 0x277238ac43d151d) (w 0x11ba39ec3010a12 0x18242cc36706be 0x17a030c6330c8e 0x157a02fc203041e)) (q (w 0xfa446d455f88e6 0x216e4ae89988c8f 0x22ba47ec9d70c25 0xfbc2a849178326) (w 0x15462a4852e87df 0xbac12982d10575 0x198e19a86629257 0xd1a496c57b0c25))) (q (q (w 0x13ec2de494b86ba 0x21403b8760929b 0x269e4d3809a9367 0x116a48bc9171045) (w 0x55c3c549b581c6 0x20dc08487aa936f 0x211c08487ba9373 0x277626584f293af)) (q (w 0x269a2cdc6230b35 0x18ac48449a79366 0x27ae50d861e9213 0x27fe0eb86370ced) (w 0x1aca502c23d0ee5 0x2826463800d000e 0x283611c8235000d 0x210400680070f95)))) (q (q (q (w 0x284e17987c2941f 0x1c0b6816b043d 0x284a50dc189001a 0xaac15382a113b2) (w 0x288417a8b1c9443 0xbcc17788169443 0x28861508a211447 0x284a51bc011141d)) (q (w 0xaac15382a1046a 0x17fc1384a219442 0x28844c74a3b8596 0x4450d4a218542) (w 0x27964f285ee9437 0x14dc30d88fd0bdd 0xec44ea48fd8af6 0x17c2525c5ab0b5e))) (q (q (w 0x140429747298e52 0x296e01b81048a03 0x6fc533c1b90449 0xf741f4888294eb) (w 0x1efc2448776951f 0x22a4244878a953f 0x2ad642c85589543 0xe461c884b10c0d)) (q (w 0x240e0af83e91205 0x283e50782eb0f85 0x2af641e84bb0f49 0x443e182eb1081) (w 0x1f0e0dc81ae85d7 0x18ec560c6f109fd 0x2b2e1b983c6958b 0x2b3625c84cb0f5d)))))) (q (q (q (q (q (w 0x235a569c5cf1109 0x173c3b94ad58b9e 0x187430d872895b3 0x207c17888028e53) (w 0x2b8e192881c95b7 0x2d616580b51475 0x20a2366c6cd028d 0xecc0384ae589f6)) (q (w 0x1dfa038c08f012e 0x69411343b39442 0xece17983b29443 0x24ea573c2c5142d) (w 0x2b344e14ae9805a 0x2bae179882c9387 0x15ec41184890d95 0x187430d86031056))) (q (q (w 0x8a415488310766 0x8fc575823d0eb2 0x8f43ac8155131e 0xbe417983b3131e) (w 0x2b9c4fe43b385b6 0x1876179898f05f2 0x187411a82391425 0x3c21d9c98f0766)) (q (w 0x14ba30ec46d1552 0x27f630185ff0a0a 0x13d2509c31907f5 0x14dc2ce4ae787b6) (w 0x2bbe2a485aa95d7 0x129a57ac1ff0445 0xfdc18e4af986e6 0x188c2bd893495fb)))) (q (q (q (w 0xd9e1b3855a926b 0x1592584c5f7038a 0x16c0984b0d83a2 0x13ec48f8748962f) (w 0x2c7611a8222923f 0x2c86425847d0f01 0x1ba2591c3650ab5 0x1e32593c77b08fa)) (q (w 0x22da595c47908fa 0x2cce595879b08f6 0x2cee44584890f11 0x21d259ecb331132) (w 0x1e525a0c78708f6 0x22d25a1c8b108f6 0x26fa5a2c79908f6 0x7fc106821f0346))) (q (q (w 0x77c1114b4782fa 0x2d560de822483bf 0xc541f74b5b8382 0xc541c988e687df) (w 0x2d862aa8a4a96bf 0xf23a2c14f0e89 0xf6c40e4b6386c2 0x1f431c4b65905a)) (q (w 0x1f843ac4b678d62 0x141618485048fc3 0x288a2ccc3070b31 0x14542c94b698766) (w 0x28ae1508a2a8b27 0xea2595cb2b1675 0x138c3a143a9860a 0x289e3118a268e87))))) (q (q (q (q (w 0x1a820b7c01102dd 0x188c51246a18c42 0x139627289b4944b 0x283a0a3c4df028d) (w 0x13843d442eb85d6 0x26d62718b188f53 0x1cf20aec0cb02b9 0x18ac573473d82d2)) (q (w 0x287e17f8a1e941f 0xdf2567c62b159d 0x138415a437d85fa 0x29ce3118a72856b) (w 0x1c524ffc16513fd 0x5f45b04715860e 0x248e313892295cf 0x29da52ec62114b9))) (q (q (w 0x18ac5944a77830a 0x2ca63138b309633 0x1b2a585c50d1615 0x142c39b46cb8c56) (w 0x1c4e00487128e6f 0x19ba273c4e70f3d 0x6240b7466f8c46 0x1c5e315871682df)) (q (w 0x2b7a0ccc4df0331 0x136c50744918922 0x283e3138b348f3f 0x2c62557c185155d) (w 0x138442e4b1989b6 0x18cc324808690bb 0x28de4208a369663 0x258a59ac4fb0a3d)))) (q (q (q (w 0x286a59dc0310a52 0x88a5b0c29f0536 0xc544ea4b6b8ade 0x2dee0f4822296df) (w 0x8925bfc3250a41 0x15d41114b818316 0xa7c14d8adc8aeb 0x144c28a85aa95bb)) (q (w 0x7fc4bd8aae970f 0x2dbc2ac497b841a 0x2e2e5af834696df 0x156a5c6c05d0c5d) (w 0xbe22c4c52f0b12 0x13045124b8f942a 0x1d9c1ef88789723 0x234429b88de9727))) (q (q (w 0x3400885a4972b 0x8e40c48a0d172f 0x443574b99846a 0x8e411a8a0d001a) (w 0x2e6e45d829b141b 0x1c00680110dd1 0xa6c1518b9d9196 0x1b2a5cfc1bf046a)) (q (w 0x51c44546cb8af6 0x225a5d0c8b51136 0xdcc2b44ba38b9e 0x2e9e11f8a00974b) (w 0x25ea5d4c1db12bd 0xbe45b48b610546 0x14124bdc23f170e 0xbd456e4b618c06))))))) (q (q (q (q (q (q (w 0x25ec4c789a5161e 0x2eae20385ba92f7 0x1ca624484cb0e51 0x231a5d6cb9905f1) (w 0x28225d7c8cb0b9e 0x3400886e90b9e 0x27625d8cbaf000e 0x440b84bb3846a)) (q (w 0x2ed62888007001a 0x5aa5dbc1a30b11 0x11042814bb98022 0x2ef62e788da9777) (w 0x2efe3df84c11151 0x17ba5e0c5cf1061 0x34c31c4bc38a6e 0x28943878a26978b))) (q (q (w 0x2f1e16f82f88e1f 0x27925e4c1db044d 0x163c2d649e58c36 0x2dbe5b78a4a9797) (w 0x2f363108a990d41 0x25a627989690d41 0xa325e7c23913e1 0xaa45da4bd184b6)) (q (w 0x11045544bd3855a 0x1e02220c5d10a06 0x1dea281c2ef0766 0x1c3c8800d0022) (w 0x1c37645d18f22 0x1dee45f8011001a 0x2f56008800702d9 0x4400680070fa5)))) (q (q (q (w 0x64c40e487d90fa 0x268c04d4bd790fe 0x2f6608487ae9347 0x22825edc54916f9) (w 0xdcc44d4bdd89f6 0x45c5ec4bdf90f2 0x2f861b9873097b3 0x8925f1cb871435)) (q (w 0x3543c44be5835e 0x7444154be781c6 0x33c2364be9902e 0x4400387de97d7) (w 0x18a448a4bed801a 0x1bd617786f497df 0x1e925bdc00316f5 0x35c40f4bf18216))) (q (q (w 0x1e4a5f3cbe70efe 0x1d9a5f9c19301aa 0x525fac15502ae 0x22b45f64bf7801a) (w 0x4400386ae97db 0x2fee45d8bf9801a 0x1d6a504c0111411 0x1dc3b74bfd80ee)) (q (w 0x300603b876497ff 0x201e3b38077100d 0x1dca379c6f30c3d 0x1dc3ba4c0380ee) (w 0x301e1f985ae980b 0x302617786230e91 0x2b5a605c1090e89 0x21443c4ad785de))))) (q (q (q (q (w 0x2e863678ba0981b 0x1a542f7851b0de9 0xbbc322861f0e4a 0x145c28985f8981f) (w 0x304e2bd8b0c9823 0xbe260ac23d05f1 0xf7c42f4c178486 0x82404a43df8c46)) (q (w 0x62c2c44209841e 0x306e03b87629833 0x24842f74c1d9006 0x307e26186ac9243) (w 0x1ac24a2c9450a41 0x2a2a610c4c70986 0x131c60f4a8b890a 0x308e37784fe983f))) (q (q (w 0x67610d801f0339 0x1622011c0230335 0x13c20cdc52f16b6 0x2e8c2f749b19362) (w 0x225c5d18a7c984b 0x167c30784f494fb 0x30a63828564984f 0x1eb2615c4b909e9)) (q (w 0xb3416f8a250996 0x16661c58598985b 0x1042617c38b079d 0x44c3164c31885a) (w 0x30d617786449867 0x292a61bc1090f59 0x302261ccaef0406 0x187a61dc57b1852)))) (q (q (q (w 0x8dc3eb42a5854a 0x14d44e542378476 0x26a408b8ad69397 0x15842534c3d9112) (w 0x71c52945618c2e 0x2f9c1538bac94a7 0x30fe17387d6975b 0x2eb64478bad13d9)) (q (w 0x1f5a37cc2ef0df1 0xbe41738c418556 0x67c1124c43854e 0x1be655286f8988b) (w 0x1c3a623c18b043d 0x8f444a876307d2 0x12e437c8229047e 0x222c08b82ef0c4a))) (q (q (w 0x17ec2fe88891126 0x2254311861e8df3 0x2eb449c82f9047e 0x22244d486f9059a) (w 0x1be641c82ef0bfa 0xbe46218a1513a5 0x26a61578be68e1f 0xa9c11c82350fad)) (q (w 0x19e40ec4bad9886 0x131c1ab85870d62 0x16842cf82bb0866 0x190c48a8ac9144e) (w 0x187c1f481130c7e 0x32c4458ad71812 0x188c177888d10a2 0x18fc4b68c268cf3)))))) (q (q (q (q (q (w 0x222c604894107d2 0x309e31182ef0196 0x1d8a61fc2e5187d 0x8fc11e88950cf2) (w 0x207c12d82110452 0xbe453a8c3e8cf3 0xa2c0ff8c469887 0x1a6c31e82f913a6)) (q (w 0x310c3d68109057a 0x225c12d82ef0cf2 0x1d8a33cc839103e 0x8fc11e8895184e) (w 0xb5c3d68c430452 0x19e641c86f90cf2 0x1f5c0aa82a70f11 0x8e411e82350ec6))) (q (q (w 0x1be633c870f0d37 0x1e240a78c430f59 0x19e633c869b0df2 0x222c1f484cb1591) (w 0x18fc604469b8196 0x188c1f48c2a8df3 0x1a6e311869a8e1f 0x1a9a613c0df0c59)) (q (w 0x10ec04e801d06a2 0x13d430a83a10086 0x4d4099814d09e6 0x1964320896d0e6a) (w 0x132c15e869f0d2e 0x137417782d70212 0x12e434740438c4a 0x189426e82ef022e)))) (q (q (q (w 0x45c2fe8888813b 0xe8610381368267 0x19660658b3d121d 0x2b5a34bc2ef1431) (w 0xff41e7469f84b6 0x189c5e143fd91ce 0x2b5e04288749433 0xc72615c535180d)) (q (w 0xed62d68363076a 0x1d8a615c24f1855 0x93c6034c43849e 0x31260c6828a980f) (w 0x4ce1778133057d 0x86a625c89303a2 0xb340e882ef163e 0x43c12c8aa68437))) (q (q (w 0x63410d4c4d85de 0x1f4040862d0c6a 0x24ac62582d5189a 0x21442fd889303a2) (w 0x200c40f87d5111a 0x187c321867d0cf2 0xbbc065888b0c4a 0x52c148421b9072)) (q (w 0x6440c6873c9897 0xaec08982d51896 0x1a544958c4d154e 0x1cf6177861f0c86) (w 0x1bd261ec6011879 0x13f4378863b031a 0x157461e82d1181e 0x187c34a87d5111a))))) (q (q (q (w 0x96c39e81c905de 0x303c0e88892981f 0x2e8c53e825b0e7a 0x1d1c38e821b112e) (w 0x200c40f82ef1132 0x189406588390cf2 0x26a4147421b9116 0x1f4316473d903e)) (q (w 0x1cf40c8818d0c6a 0x190c495813305aa 0x214430f8c4d0d2a 0x207c17787d5111a) (w 0x189441c86791006 0x1cf60878c328267 0x224a4d4c57b0b39 0x222c09981d10bf6))) (q (w 0x19e440188390196 0x63439e86348267 0x24ac62582d50322 0x190c34a8aa70576) (w 0x15dc2ef0c3e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,10847144907794660253719),(20,109962371203209),(25,7933032288087505436807),(33,247617326743437667335059800093),(47,1067464173972308107),(48,1541626551262151097847801211600902),(56,6494028618853308776584),(77,95663820357678),(78,3579078221850168524822),(81,614091105900292577526325772369),(88,990895282651816076),(90,56826413423925238221193367),(101,95),(117,13208413748962376736809),(140,14757656497436332810258),(150,119859250954395),(151,64080595611984007657504902),(153,9187573041077035647062),(163,12618090910408166268950),(174,16107552814),(176,80273610948643),(181,873790146729820294),(182,873792345753075846),(183,1026919683100868776),(184,124804368777350),(186,14905419600110310195234),(187,873791246241448070),(188,873793445264703622),(189,873797843311214726),(196,107214464712872),(204,12618090910408166268998),(205,9150666051479267565734),(206,6126015639875800311292665824362536),(208,1044962122311065769),(212,819750800968704134),(213,1035927981531660455),(214,1035923583082487942),(215,1035927981128999046),(221,4722911475605470642238),(230,8634058125027915120778),(235,10994520702001000833034),(236,10994736874783114616842),(239,129204428857517),(242,1053944579064430763),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(260,130306087952529),(269,1117010367815794774),(283,8892294512816187367510),(303,2028384577127457100133599765872650),(304,11289668611578937106450),(305,11289920813158069854226),(306,11289920815357093109778),(308,120410684907718),(310,968376736504135827),(311,837769598330101906),(312,1089971177462849682),(313,8929061901822569136274),(319,851282596369686674),(338,38689094494810157191872538),(344,1116996073896181912),(346,316947410474810426097557692478),(349,21269676406271695972141966920209743906),(373,6863008549519725232191),(374,11585037195888474431514),(389,247614002861602096447494873094),(390,14794739153262386675778),(401,127007553347719),(405,1089990971155439762),(406,12027664488512367419398),(407,12027736546106405347334),(408,792728652710289544),(415,1040449725315375251),(417,38689906390261073732845630),(418,8486470663288824971398),(419,1035945575462789254),(433,132505715417264),(435,1117024664621359272),(438,1085496168627699915),(439,1612416766616059942),(442,2028466290842674116885172300431366),(443,108208048433055081739894822),(445,12175256455500821782538),(446,262473514573395310948597170186),(447,6775141880085588885621298107613254),(449,129206509478033),(452,129207314809039),(455,981897982156300426),(456,4908922546520758439733136129736842),(457,1053962173263995018),(464,6936773003967129141396),(468,1026942225639629000),(473,12550848575),(474,596756015861709604625290117296),(479,1247046469598402444110914919839952431605977935049799202810015844524104),(495,34156102430726847872761873),(502,8412670175645416308881),(503,132506856317129),(504,68916594069877852527411339),(510,1080985420496978064),(512,614091105900292577526392905928),(519,12470404365078758055954),(520,12470512451469814947858),(521,12470512453668838203410),(526,1040456872678252694),(529,981902380739747986),(530,1089988771796639890),(531,1089990970819895442),(532,1089990970954113170),(538,517250467801930458530140274575428035346498),(544,1103514964042612871),(584,9187568539678377894089),(587,130306088231117),(588,74962256293719262833090758),(599,9187523509179930837204),(618,14832844956),(619,106389641527148872540094481),(626,1540279456911474743),(627,316940156329556390618482655294),(638,194620672491619),(639,194621209362531),(640,1094503917638443174),(641,100065759191064),(642,16242262243),(671,579422437386256546727319519370),(674,886437914543026687413114953826),(675,7302553858654636807934968194465862),(679,1121523315976626377),(680,1121528813870399654),(681,616566985978854322080776290498),(683,616567288431679170618536394952),(684,1117020816129196200),(685,1117024664621220008),(687,118207567044679),(688,63145347830451359732031829871780257818),(693,12618523288958145331287),(694,13208332681419164295238),(698,129206240805039),(708,9150666051479267508390),(712,131957302050988),(713,130307833176236),(716,8080624277619236724887),(717,1657386792527921232),(722,873794544776331398),(728,9187573052624927908041),(744,810742502202212376),(750,133606837706953),(751,15200693644017212915800),(752,1121523315976560841),(753,8523413684433464967302),(754,136355079839911),(755,136355885252788),(762,16174669994),(773,120402966077483),(780,968391031765778567),(782,7969961829223346929810),(783,237503102304318),(790,14351864145614343323654),(791,1035945575932575878),(792,14499438098204019736582),(793,14647012050793696149510),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,3449143),(799,3481969),(800,3514655),(801,3547451),(802,227057741840446),(803,8929305058264664907793),(809,3514649),(810,3547417),(812,74961296707188076745490494),(813,3547421),(814,3383583),(817,1040450824827379878),(818,157788509290558),(819,14647165183078376472610),(820,14499591248083033849922),(821,3187043),(822,14430003350),(823,106696891032379381192032336),(824,3350823),(825,3186987),(828,963872587053916246),(829,3481903),(830,3547439),(834,3186995),(835,63171096878248090831142944),(837,1040455773166624934),(838,69823804979453883109982342),(839,2596388618048186500213983955599382),(842,3547447),(843,11585073225236054728730),(844,3416379),(845,64681700700886974167490577),(846,1878064824006098994),(847,38689869402176441069002778),(848,1711434386572542012),(849,80273610948709),(850,3187015),(851,2028448957264014187361744988487686),(852,3219787),(853,14647165200672710262850),(854,14942313105852063088706),(855,1035908187906162790),(856,15052993570294320398402),(857,1089951383434608754),(860,3187019),(861,1080944184179867760),(863,3383631),(864,3514703),(865,3187027),(868,8744783628215627874498),(869,279806791223262370503984414737),(870,21269980649851854681295169527417667606),(871,3514711),(872,13208413754460270772294),(873,2842911),(874,14020102016151365050397),(876,3514715),(878,702641815480746012),(881,11812593707),(883,3023201),(884,1116972981198831736),(886,1053922586415644778),(889,38689094494803559316799526),(890,1396179110363324454),(891,3449191),(892,202867479396411),(893,125908511481958),(896,3383659),(897,3416427),(898,3481963),(899,1085494518957662409),(900,2271899778577775247328590166507564),(901,15705358563),(903,106389641527148872741421073),(905,1026938926433222791),(906,1026940026482221263),(907,13577312604388663763017),(908,3383667),(909,3416435),(910,3449203),(912,38689094629935189450014779),(913,1288077325875019802),(916,36574286124851433769771033),(917,127008023109834),(920,3394610777814538125334),(921,436899197540089888),(923,299615645683329272013247643682),(924,113261911916591),(926,14351864159359312551942),(928,132505044336785),(929,1558296054712582203),(930,86441664369585258800300057),(931,230906032537662),(932,233105055793214),(933,436899197540089881),(934,576509136654090295),(938,436899197003218976),(939,15089733922307694616582),(957,1053941280395296874),(962,1482928),(975,12987016787981905813536),(976,14942272563556993163270),(980,100949254004974105169363023),(992,100065222451254),(993,126456052375686),(995,819735405792378934),(997,837749804301860922),(999,1666398390298886226),(1001,927821796849270862),(1003,963869287847886934),(1005,981864992377716826),(1007,80273610948704),(1008,113261912653878),(1009,1292567181607092246),(1011,614091105900292577526392914120),(1013,132502896590993),(1015,63145348290971401981518527232611934237),(1017,104575551798932480008347677),(1019,190773858123838),(1021,1035927981598785670),(1024,32039412254177977467813894),(1026,109413152407687),(1027,11678122080),(1028,1053944579131490442),(1029,132502896558225),(1068,128107534688406),(1069,118211393167510),(1070,38689574245281106435366974),(1071,38689795673765634493628464),(1079,1044962122311000233),(1081,11326598117525976858630),(1086,927840490828922958),(1136,8892357580805304344770),(1137,1026942225639678146),(1138,13893189713),(1139,13893189833),(1140,126453501706287),(1141,3383655),(1142,1117019159009239136),(1143,1117019161626460249),(1144,1117024659184681049),(1145,113813212446865),(1146,3449209),(1147,4464621031426389377072),(1148,102261024579611),(1149,1117012018828288152),(1150,36574286196933221828517948),(1151,8412692696941886718105),(1152,316941969755170284161741307926),(1153,36574175471427285135073297),(1154,13872496542763753201752),(1155,1035947773545725979),(1156,13577312604388730871887),(1157,3088695),(1158,11611119761),(1159,4722911482202540408894),(1160,4722803382066648432672),(1161,194072393007166),(1162,38689205319405182097276960),(1163,1035927976296177703),(1164,8855473062466563088465),(1165,2028448957264014187371642338213922),(1166,3481959),(1167,316947410622438425180156444710),(1168,4722911482203211546686),(1169,36574286196931022201487422),(1170,1855553423341944936),(1171,1085485721589465289),(1172,74962256293719262832951494),(1173,1414162722278776874),(1174,14020102020550821240892),(1175,8412692695292820635842),(1176,113813212455110),(1177,851280396406726710),(1178,4169446102999400841278),(1179,38689795660254835611516976),(1180,3547423),(1181,129205167055014),(1182,91277699689437103546294314),(1183,13893156945),(1184,235304079048766),(1185,4722789855323169898518),(1186,13208805619304965660710),(1187,104575551798932480008134679),(1188,106389641527148872540037137),(1189,1035947225669755014),(1190,13651113095330943262770),(1191,7637848342013284106256),(1192,282280554095039643588122443794),(1193,16645005524),(1194,102266796662930),(1195,1711434386102509621),(1196,132506722082992),(1197,13577348635934796931113),(1198,118211527385238),(1199,132502896615594),(1200,132506923163821),(1201,1049465169229701254),(1202,1044962122311065775),(1203,1121530463808970968),(1204,2596448045517117281951610592264224),(1205,963850593868234838),(1206,3514721),(1207,3383643),(1208,2892123),(1209,2842939),(1210,2580767),(1211,10884029409635961733186),(1212,1040449725382910154),(1213,1974335),(1214,3449175),(1215,2547999),(1216,792717657191358604),(1217,96768768712843),(1218,12617900205),(1219,1040432131183337622),(1220,1117010367546597430),(1221,3416445),(1222,14315123807345938333762),(1223,12215238719),(1224,127005875372207),(1225,132506654793903),(1226,3416411),(1227,127008023118031),(1228,118211460325577),(1229,108203104070562660382826534),(1230,9187528005075795230806),(1231,2031745),(1232,16174776493),(1233,102266259095598),(1234,12483674175),(1235,113261375782974),(1236,13577380161132121882672),(1237,8929260079443331440723),(1238,15503745190),(1239,13208413754460270542886),(1240,63145469524913213398990408917239693392),(1241,13825605679),(1242,190221619183645),(1243,981868288160776225),(1244,927843788289327131),(1245,119857237196827),(1246,596757225119620152176533700742),(1247,74962293209726508034556072),(1248,1035930179346415643),(1249,14631010397),(1250,131955691233424),(1251,120410483581133),(1252,136351657074840),(1253,132502963200105),(1254,118211460325511),(1255,8080646800016091431062),(1256,8486484158686758821927),(1257,103916332482716),(1258,130307833036972),(1259,1080966175620202523),(1260,102816149790893),(1261,16616688732438838669006218255830958086),(1262,106390194929471083826642973),(1263,2170465435547780508135207559380998),(1264,13872528070710057959509),(1265,1693419988130209817),(1266,36574286205938771480272946),(1267,114363102060679),(1268,1666398390298755122),(1269,38689094494810157191938090),(1270,1288079525166710806),(1271,9150422825756194070571),(1272,1040428282691272873),(1273,13208332681418425950255),(1274,3121467),(1275,14020102020550485614621),(1276,129206509420683),(1277,129207314800838),(1278,1044962120163614886),(1279,163425616307353245215308726278),(1280,129205167063215),(1281,111225898279992692725645329),(1282,1089968428347703312),(1283,13651108582383788974135),(1284,8929251051358054056050),(1285,68916704763853643288092819),(1286,8486529193589360418918),(1287,14020070494803673833564),(1288,9664462895),(1289,959381633421082768),(1290,12685009069),(1291,11745444009),(1292,1693419988130340967),(1293,8412526042313250930856),(1294,11585037213481465929757),(1295,282280555275775397087943393298),(1296,127005338452103),(1297,12483739711),(1298,1711429987989159996),(1299,1657386792460615728),(1300,118211594215559),(1301,11543978038),(1302,69823878752919380542677186),(1303,96768768565387),(1304,118761685573767),(1305,74962293209726508034818248),(1306,968389382498336903),(1307,837768498281513018),(1308,13872528070710125060121),(1309,56826413423925238221193362),(1310,114363102093451),(1311,12765570287955625000983),(1312,75264635363109006095352008),(1313,1914089222441615402),(1314,8486326530506415587462),(1315,779209057533853835),(1316,1121529363693240532),(1317,1085496168627437740),(1318,113812742299787),(1319,100065222246447),(1320,100067236249654),(1321,11745239083),(1322,86745150360733360006561824),(1323,2596388618048186536242780974563350),(1324,10551929457416452915225),(1325,7969898747490334834823),(1326,544998783139381310),(1327,38689205319407381657403424),(1328,38689094629935189986885658),(1329,1085496168627699916),(1330,436899197137535038),(1331,11812593833),(1332,1630365194696540234),(1333,109412682498185),(1334,13355909257),(1335,1121528813870252208),(1336,1558298803491651610),(1337,34156102421708652494954522),(1338,1433769),(1339,72846340898429289400500397),(1340,10551960980964577091606),(1341,1040449725517127830),(1343,13960339531),(1344,316941969902793790644325449754),(1345,130303940485293),(1346,109960827576454),(1347,262466865186225991416331452422),(1348,4722789855321626198038),(1349,871548477747684348346489184288),(1350,871548477747684348347361263641),(1351,1080977166776803345),(1352,9187573055923462799573),(1353,38689094625415645897162774),(1354,228707009282110),(1355,38689205319405180889071645),(1356,209465555796030),(1357,4722888959806357078078),(1358,11812577437),(1359,9150287705671201398812),(1360,9150566928848098377817),(1361,13893156939),(1362,173181672079422),(1363,38689094494809606832078874),(1364,118761685926023),(1365,113813010128967),(1366,7969961822627082592394),(1367,9150670557827942441133),(1368,279807093712985205293582057552),(1369,15975159621249294188566),(1370,9150634525731381903510),(1371,10551947470165225160721),(1372,13892198475),(1373,124524082223690521716064288),(1374,837755298839748666),(1375,11584965139944509423658),(1376,224308023312483),(1377,1666395090622799925),(1378,282281160255261575416230772770),(1379,74961333870937287085834423),(1380,38689205319407381120532512),(1381,100949253964441708053258310),(1382,119857237205085),(1383,13577312603838975057999),(1384,1396163717401862194),(1385,1089984367642452046),(1386,1089999760805240938),(1387,117661569302575),(1388,1089950282781990928),(1389,963870387493060671),(1390,100616992292910),(1391,8929206035155875651785),(1392,1040450275608510671),(1393,7600878270131204579382),(1394,8486321992267675230262),(1395,1121528814071316649),(1396,1058448728514551943),(1397,111225898316026438285582384),(1398,12175256455500821782571),(1399,1121528814205984944),(1400,1441853),(1401,499761),(1402,103915661418669),(1403,4722888952109641220156),(1404,104576031423286146071388186),(1405,1896085819988279400),(1406,72846193301957052991029393),(1407,8117508747569197695121),(1408,1630361895557636173),(1409,1044962122311327951),(1410,2271899778577775247328590166507581),(1411,127247117292271189629788182),(1412,16108036313),(1413,279807395206457740615961870370),(1414,13355929156955920621615),(1415,16174768301),(1416,2068998919981883390543564107759622),(1417,118761685434451),(1418,1085496718383251629),(1419,981896331680506002),(1420,4169401060405654708286),(1421,3039579),(1422,11745468586),(1423,1540145),(1424,9150422813659485626426),(1425,1117024664621293736),(1426,12765570287955625001019),(1427,74959009283906837427200087),(1428,1693419988130340905),(1429,117657945710681),(1430,6937391252185562137352696987500616),(1431,13208918209852317950050),(1432,193138595101796551330933850118),(1433,136349643120727),(1434,13208386729564038815782),(1435,856719797112265680849350508615),(1436,8929206035155875692742),(1437,128106460790951),(1438,136353804386393),(1439,16174776465),(1440,7896134288640320413774),(1441,1053925882802675799),(1442,1089954680358510679),(1443,614091105678746976315996758189),(1444,132506990485680),(1445,132506722107537),(1446,12322848430735546228806),(1447,67963555842068352477073370509482319890),(1448,1040450275608019079),(1449,1067481768373346442),(1450,128104917229737),(1451,7708053498225039626522321135951882),(1452,916177787583101432530488442964),(1453,15637799081),(1454,8412566572510404124811),(1455,1053962173465305226),(1456,16242204859),(1457,896308694488260742),(1458,8855364996965891448886),(1459,2028448957264014187368892887875590),(1460,1491007),(1461,130307899916463),(1462,8929264583050610270409),(1463,614091106010991057464523587752),(1464,118761684885527),(1465,8412710713539151020189),(1466,316946805790553202895824076832),(1467,936852638154465425),(1468,66499000730108219589451930),(1469,8633913992795529773191),(1470,8560329705972183711912),(1471,13208337187767973437478),(1472,11812593703),(1473,75264524651118265860980930),(1474,9187505488733838868674),(1475,16175112368),(1476,9187505488733100589209),(1477,579425459663930110100766802054),(1478,8486466158037581258886),(1479,11812593837),(1480,14020034461607131578397),(1481,927820695659610193),(1482,9150675058121249792105),(1483,68915929865478614002499718),(1484,125356406612143),(1485,1035928531488858214),(1486,1116991675178483832),(1487,100617193644152),(1488,129666223359703027364331542),(1489,1089988765688963158),(1490,13355924648408021327914),(1491,132506923262127),(1492,132503701938349),(1493,13651113095330339184727),(1494,963866538062061654),(1495,136355684065397),(1496,9150675030637351862389),(1497,12550791341),(1498,124806650757288),(1499,74962256293718160435437736),(1500,564559297457987292910505246854),(1501,134706416476340),(1502,1090003059340124272),(1503,1117012564825276509),(1504,1116992770998689846),(1505,13872528070710125273191),(1506,123615100178949695544115210),(1507,12550799517),(1508,102816082665638),(1509,1085481873164337325),(1510,4464630031478080127036),(1511,127005338452137),(1512,11437499273745889943574),(1513,16711966892),(1514,68915929865476964667949194),(1515,8486430115490425069607),(1516,119857236893723),(1517,75264524642109965081100456),(1518,8486484121854260568154),(1519,981897975645864011),(1520,32342160285471893740584982),(1521,8892141388229699272872),(1522,8486322025807343845510),(1523,117659959230487),(1524,8633913996085943459883),(1525,118761685925911),(1526,98967590600800),(1527,36573585135079581041541152),(1528,837755298705260571),(1529,8486186851289478258711),(1530,9663946777),(1531,564555065922452710034360025104),(1532,8486529193589024817254),(1533,1035926881885814886),(1534,102264245534767),(1535,128652524994607),(1536,119856431841327),(1537,133050571571247),(1538,136349106503727),(1539,132506722099345),(1540,233104049160251),(1541,86441664369587459568410649),(1542,13825212463),(1544,16711983320),(1545,13355951674954057474095),(1546,12617900177),(1547,12617883793),(1548,9150666051479267508263),(1549,117657408553007),(1550,117659422294102),(1551,14942313113000029519938),(1552,15052993577442286829634),(1553,222109000056931),(1554,113647956231747514967851094),(1555,117570471175457089647689738),(1556,1914089222441812010),(1557,132505043869801),(1558,940899114361949886706298396758),(1559,120410483581067),(1560,12470512453119216607250),(1562,227057741840443),(1563,963856087936098331),(1564,75264524655624065786445995),(1565,4169446099700865785898),(1567,963874235381686358),(1568,963869287847764054),(1569,1085485169819435024),(1570,127005405601961),(1571,96768768688167),(1572,11437260579116744564777),(1573,11437260579116744491035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577395,get4 s2577395 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577395 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec16ac2190de9 0x225c12d861f0d2a 0x222c312821b0266 0x1f5444688510196) (w 0x19e4401881f05de 0x36c61341339072 0x6440c689da8437 0x13c20c6c1c9039e)) (q (w 0xaa43eb4191890a 0xbbc0e889ea8393 0x13f42e985bc839f 0x18da2e9c6ef02ea) (w 0xed233cc08100fa 0x19e40ba43b5888a 0x29f603d876293d7 0x16b42d7858f1705))) (q (q (w 0x2bf61fa8afc8b1f 0x13ec61d458f8b1e 0x303e27d85c09707 0x16ba0d0c1c50341) (w 0x24da1fbc54b07ee 0x1c0c2b4454b8a6e 0x159a49bc4fb152a 0x7ec0304a7f94fe)) (q (w 0x34406983a5008a 0x29e409a82bf0c2e 0x24e432d86431316 0xb5c17786eb0dc2) (w 0x305c3eb40458212 0x4cc14d829f187e 0x4d62e787bc80c3 0x22a20fdc87304c9)))) (q (q (q (w 0x76c52543a58972 0x21ce027837c8cb7 0x46a613c201027d 0x117a08dc6330cae) (w 0x26a32bc2fb05fe 0x8a40c58215044a 0x59c05481fa9867 0x15602a813e83f7)) (q (w 0x220261ec4b90c29 0x1dc3b84c3f810a 0x313e03b8750989b 0x314641485491059) (w 0x2a3c3b083db0ee1 0x295e0858a5698a7 0x22ca3d0c0810f41 0xf7443b4c558c46))) (q (q (w 0x315e27984f70972 0x16ba57bc4b915ed 0x9361f98555049a 0x2f560c4800d17a9) (w 0x115636c84550949 0x4ae008800d0255 0x10b41cb808116cd 0xd4425284a7081a)) (q (w 0x2a545648a5f132a 0x2a225b3c10b0976 0x115652f894108aa 0x282252bc4bb14ad) (w 0x21443e4a09918e 0x316e1ed891498b3 0x15c602e857116a5 0x22925a9c4b90ec9))))) (q (q (q (q (w 0x1ac262ec7bb0216 0x1152262c4c9098a 0x1dc5a94455822e 0x317e04288368993) (w 0x26e604289b91511 0x17b2630c1d10549 0x1d9a631c50f0a16 0x38c4104c6580f2)) (q (w 0x4443534c679112 0x18541cf8b0498d3 0xc0c29646158c22 0xe5c2534b058612) (w 0x12dc54a8ac9132a 0x1c0088bf698d7 0xc002813097ef 0x31be08b881698db))) (q (q (w 0x4e201dc03b0121 0x27bc46c40918192 0x21ce1cb887298e3 0x1f7a072c64f01c9) (w 0x1ee2327c121023a 0x642639c7ab06e6 0x64c5bf419187b2 0x22042bd888296ff)) (q (w 0x1c00886dc98eb 0x4435d4c77801a 0x246a63cc00d000e 0x31ee3f688c110d2) (w 0x31f62d5820d1495 0x1a9a63fc4b91145 0x74455f44038806 0x101c4a38146957f)))) (q (q (q (w 0x4541bc84a8928f 0x32060fe8bd486f3 0x2cd2641c1530f49 0x2144414c858326) (w 0x32263128c0c990f 0x21da645c18b0de9 0x2f0c4254c8d810a 0x1d42647c843108e)) (q (w 0x22a23a8c15302b2 0x212c46c87bf143a 0x324e08482ec9923 0x235264ac84b0f7e) (w 0x1d9a64bc84703a2 0x54c53c43df87be 0x326e0a887b09933 0x305a61bcc371071))) (q (q (w 0x1dc3a74c9d85ba 0x92414d8b9c993f 0x1f6a650c2f90486 0x328e008800d000e) (w 0x55c3a782430ba1 0x54c3bb4ca582b2 0x230c63c4ca782ae 0x26e617a89b898f3)) (q (w 0x32a63c38489110d 0x45c4254cab810a 0x227c6514cad9152 0x32be244884a9947) (w 0xf743ba84890e9d 0x32c627984f51952 0x297a659c76b17ed 0x32bc3c04cb59386)))))) (q (q (q (q (q (w 0x32de26587be995f 0x11265cc4cb0f55 0x32ee04287ab0fa2 0x31e265ec4b91961) (w 0x13ca65fc243049e 0x23c25a0cb411972 0x13cc27a8ca907b6 0x5640ab874e9973)) (q (w 0x330e52e8a089983 0x33163cb815b0f75 0x27b2663cc750c2d 0x314a52ac4b914aa) (w 0x21f454e8243048a 0x21407a84511682 0xbd448984f70536 0x35c58387469683))) (q (q (w 0x1ee454e877a81af 0x24541ea80d6960f 0x35e0ab82f51682 0x2d0617382e51945) (w 0x295641b8a5510ed 0x31fc452822f0d95 0x21fa365c4b916a6 0x11ec06b4cc9810a)) (q (w 0x27b464640d7853e 0x1bac49c8ccb98be 0x3232666c9c31972 0x32e436f896f147e) (w 0x2a8251fc9c3199a 0x317a666ccaf013a 0x32e4667c2ff1976 0x1ac51fc9c3147e)))) (q (q (q (w 0x26cc04482430126 0xdac39843f987f2 0x2d4c5508c569973 0x4fa62bccb1197a) (w 0x2a346484cb189a6 0x197c32e86990dbe 0x45c5404a8d9386 0x270c6558c5f191a)) (q (w 0x2a02646c15701ea 0x2e7425c81170912 0x32460ab8ca3146e 0x29521d0c2e70741) (w 0x50252ac0851952 0x32ea654c2e700d2 0x32ee17f8c5f00ee 0x32f614b84670a65))) (q (q (w 0xc74237852912b1 0x6143838245093a 0x26cc121809892b3 0x134c1d783150052) (w 0x69c0b580691952 0x32440668cbd0532 0x108420b85c5191a 0x2b5c07a830707fe)) (q (w 0xa8c14d80d70bfa 0x55c07a8a548843 0x127422385ca94ab 0x11c423683370a56) (w 0x2b5c07a84210532 0xa8c52a80cf01ae 0x32ec27944218bfa 0x91454e89c3191a))))) (q (q (q (q (w 0x11b4289847302de 0x172414985890a5e 0x295406784210b8e 0x17f456b829b0546) (w 0xbe2149c15701ae 0x324406682e70742 0x28a41ff8417191a 0xa64522800518da)) (q (w 0x35c56b80f50422 0xa6c52a80cf0526 0x3232210c5fd0546 0x83409f89c3199e) (w 0x26fc27b8089041e 0x1f9c12283d507f6 0x11140b783f902ae 0x127418d83190892))) (q (q (w 0x29ac19c847318da 0x1724238846d068a 0xa6c52a80cf0842 0x3d42fd82930546) (w 0x55c06b85fd15ae 0x121c50f420f853e 0x129427980ad0902 0x1a644ca86df157e)) (q (w 0x27432f865d072e 0x12e40ab89ed0e62 0x1b2c2794293822e 0x1d6c55f876e8673) (w 0x1bac32180770eca 0x301219cc33907f3 0x55c19c84218912 0x141e28382928673)))) (q (q (q (w 0x297c6578c99153d 0x28da295c9c3151a 0x32e43ad45c7813a 0x270c03b83d30eca) (w 0xfcc4cb46cb82ae 0x2afe24c846e951b 0x224a56bc8fb07a1 0x222444688390526)) (q (w 0x2404083813e991b 0x11141ea82e700d2 0x12741e886cb0892 0x11cc5848663151a) (w 0x17140b88bb515c2 0x3d419d868b0a62 0xa5c151829b02ae 0x33c64680ed01de))) (q (q (w 0x16cc2fe820f0bf6 0x2382224c2f501ae 0xffc20b8c91030a 0x111c5634663860e) (w 0xf4433185cb08d2 0x171e2e38ca2958f 0x17c0838ccd1201 0x171c0bc8245137e)) (q (w 0xc6453183d50792 0x119c2e5851712a6 0x17742ac8ac70606 0x33c14d815701ea) (w 0x17ec38580ed01de 0x32c202fc2a3052a 0x134a1d3cb17074e 0xe9c1e94901875e))))))) (q (q (q (q (q (q (w 0x172c183817900d2 0x171c4a980cd05ce 0xf4436583d5138a 0xa4a066c15701ea) (w 0x328c3bd8a370d46 0xbd42954293801a 0x4fa1d3c15701ea 0x5e451e82e700d2)) (q (w 0x113422589c50526 0x119c2e5851712a6 0x33c64680cd0606 0xa4a034c2f50b66) (w 0x328c3bd8a370a0e 0x17c1d38069121a 0x3bc07684490e16 0xbd40678295191a))) (q (q (w 0xa6c2fe85b301ae 0x17e10785fb0546 0x1d8c022890d0f59 0x2cf425c807709e6) (w 0x1f5442888390fae 0x1160ab80f51112 0xcec034c66307a1 0xcf403440cd94f6)) (q (w 0x13da034ca45146a 0xc6453183d507f2 0x17242368473093a 0x2ad4603806904a2) (w 0xbd410885dd019a 0x83c2fd815701ea 0xa6c151804500be 0x24a2034c0d70bfa)))) (q (q (q (w 0xcec37d885b0b8a 0x28c2066c51914f6 0x291419e861915ae 0x52c16041798532) (w 0x5e412883388527 0x83c2fe80f505ea 0x2d7c24e41798422 0x291400186191462)) (q (w 0x243465a42958532 0x127418d816f0673 0x216c2e4846d08e6 0xda423743a785ea) (w 0xa5201fc03f14da 0x1a40668179074e 0x8442fd805f008a 0x17f406b815701ea))) (q (q (w 0x17e151829b041e 0x1dc3b281170eb5 0xa7c02f4069829a 0x424539405f8bfe) (w 0x1aec37686dd0996 0x15cc39541798f96 0xa566618b9c841f 0x1a21b4c0f51955)) (q (w 0xa521d3c1570cca 0x2a4c55043398672 0x18041d38339195e 0x55c07a82f50536) (w 0xe9e15180cf00be 0x23621fcc2e716b9 0x30dc5444449992a 0x1a2c60d450780c2))))) (q (q (q (q (w 0x29743ba45178a0a 0x108417a80770ee6 0x171e02f82a30a57 0xda414a890d1371) (w 0x33c2e4c15705ea 0xd8c25684688bbb 0x1a2c2ac89270666 0x177460386070a0e)) (q (w 0x55c17a85c7049e 0x141415180cf01ae 0xa5c14d805f074e 0xf34535809286c7) (w 0xe2c032891507aa 0xce4121890d02f2 0x2e0a0bcc2f5052a 0x23bc46f88d913de))) (q (q (w 0x5e4657848911e2 0x3b407785c90d16 0xa5c1b1852b0a0e 0x8441d385050536) (w 0x35c0ab80f505ea 0x3b615180cf00be 0x1dca077c1230961 0x317a0bcc88507ba)) (q (w 0x1bac0e386430526 0x29541c784f70aee 0x16ac53d83d50a4a 0x9142c689bf0b5a) (w 0x127418d831902de 0x11c4236835d08e6 0xa6400580bd04a2 0x180402282f504e6)))) (q (q (q (w 0x17c07682a30536 0xa4e06b80f502ae 0xf44237843d11c1 0x146453d833b0df6) (w 0x186421343638cda 0xd8c0d680051452 0x23a1c7c2111366 0x93c5c3800d00ca)) (q (w 0xc7420c847080cb 0x16b42d583f50bca 0x1940b580110b1a 0xa6c0d383f7007e) (w 0xfe1278b870cda 0x6b44df858d000d 0xe3c1278b87007e 0x84430080450526))) (q (q (w 0x35c02f80ed0546 0x225a01fc29b01ea 0x11644c8b3d14ba 0x196282868b0721) (w 0x16bc30383c90961 0x9140328345156a 0x111418d831902de 0x11c4236835d093a)) (q (w 0x1400580b9017a 0xa52032c2730532 0x16ba0d3cb9d0912 0x10541fd84710a52) (w 0x69c12289590632 0x19b407a82f506c6 0x2d2a149c5050e0e 0x11b429484730d0e)))))) (q (q (q (q (q (w 0x69c4ac841508e2 0x19b428280f505ea 0xa6c03286070526 0x10f453b429381ea) (w 0xc4514824508de 0xa4c0d68ab5034e 0xfc02280650cda 0xa8c17a82110536)) (q (w 0x55c06b805f01da 0x243451f403f81ea 0x244c26484f280cb 0x180465a890d0527) (w 0x69c022846d08e6 0x9cc14c8267017a 0x17c07682a305ea 0x11607a815701ae))) (q (q (w 0x99e59e87331111 0x22414d8065034d 0x17c151803f1366 0x19617a80f502ae) (w 0x10f42b988fb12f1 0xcec37d846f0932 0x1804133806514f6 0x3b415182f50a32)) (q (w 0xfc07a815701ae 0x22445d1892280cb 0x9ce44c8b3d112a 0x109a18dca5d11b5) (w 0x28a4237843d0c02 0x6b4002803104e6 0xbd4108804500ca 0x35c02f80ed0546)))) (q (q (q (w 0x2afa022c03f01ea 0x2b62032c33b0df6 0xc6c48a890f07d2 0xa8c17a8421180a) (w 0x3b601f805f02ae 0x32dc48784cb0269 0x29cc46c413589e6 0x23c454f8109196e)) (q (w 0x244c09a8caf0912 0x3b414d81a7121a 0xbd4151803f008a 0xfe02f815701ea) (w 0x25e2022c2f50c89 0x2c8c5708b6d0b32 0x1bec58184991252 0x3b62c485190676))) (q (q (w 0x23646388b8311b9 0x4d642588df11a6 0xfa032c51900c9 0xa5c28b403f853e) (w 0xfc02f860301ae 0x55c19c8292834f 0x181414d805f05ea 0x23720d6c03f0546)) (q (w 0x3b413342738636 0x99e30185050c0a 0x11ba0d6c29f0359 0xda419d8a8d034e) (w 0x11cc07a82a3167a 0x28c3aa41a7835a 0x180c3028aa115be 0xa8c59e88cb06d2))))) (q (q (q (q (w 0x55c07a82f5034e 0x1224239803f00be 0xa8c65540a3835a 0x11ba0d3c1ad01ea) (w 0x2cf413382938676 0x3d417a81a70546 0x11cc01f805f02ae 0x69e05180d7035a)) (q (w 0x148c2cf83e10615 0x15ec2b282190426 0x180c46c426789f6 0x232404082670637) (w 0x1c0c322870d11ba 0xef43a386f7152a 0xa8c47788df06d2 0x3d417a80a3034e))) (q (q (w 0x121c240803f00be 0xa7c06b81ad0912 0x6240038bb8807f 0x14dc0dd405f801a) (w 0x211c481875a8147 0x24ba06bc84b1086 0xcec39580f5860a 0x6b655e883a834f)) (q (w 0x92c133c54d1495 0xa9c5fb433982fa 0x30621a2c1590ed6 0x74461d86f309f2) (w 0x3d607a83d286bb 0xd8e17a8aa50891 0x2baa1b4c03f193d 0xe3e3b787710af6)))) (q (q (q (w 0x236c46a8bbd1299 0xe9e2bd8ad48723 0x327a1e4c5cf1259 0xa7c14d85d1121a) (w 0x31821fac03f0542 0x17ec3cc43f785ae 0x4241fb8795179a 0xfd43bb84cb05ae)) (q (w 0xa8415187810f36 0x1dd21fac03f05ea 0x1eba1fbc88700f2 0x2a6a1fdca7913da) (w 0x17fc1fa44198af6 0x2d9c302878a8843 0x24343bb84210f32 0x1e3c1fa82f506d2))) (q (q (w 0xa7c2e887830ef2 0x17421b4c03f0536 0x1d3c14d829f121a 0xfc1b48159194e) (w 0xda63da8c76807f 0x229201fc2a1007d 0x2d0c44943f5944a 0x1e0423d88388843)) (q (w 0x35e06b8780884f 0x1aec29b82ef0375 0x112635786e90f96 0x1efc46f87ef1151) (w 0xb9c4d044999096 0x13261248cbe893b 0xafa15ec2ef0579 0xbbc16042bf85de)))))))) (q (q (q (q (q (q (q (w 0x12be60884ae8583 0x2b2a283c8bb1419 0x137464c451789c2 0xde627183788a4b) (w 0x302a271c2f30e89 0x136c545452b85e6 0x156631289f68a9b 0x1c3a2b9c62715d5)) (q (w 0x18a40c8457789b2 0x16665c389be8323 0x1ca212fc16504bd 0x1434384415b82b6) (w 0x6360b3818c8b8f 0x2a9a2e4cb871379 0x137434745dd85de 0x10e0a9804289bb))) (q (q (w 0x163a30cc16713b5 0x189457b458f830a 0x199626c8a568cc7 0x1b32152c2ef0549) (w 0x137c4a3468789b2 0x1a3e17a8c4a89bf 0x1512365c6291361 0xbbc5e843898712)) (q (w 0x1536314854c8a8b 0x642366c2f11891 0xbcc568419189b6 0x1c263128c3c89b7) (w 0x217a270c4e115f1 0x2e1c1da470f8c46 0x163e123858e876b 0x199226cc4d90cc5)))) (q (q (q (w 0xc5c509466382a6 0x23741c888ce8ccb 0x1ca61018bd48723 0x1d163ad815f0f01) (w 0xaf20fec1fd03cd 0x22c23dac6db0c86 0x15fc0ba47d58af6 0x1fbe300883a8aff)) (q (w 0x13ec2b282170a3d 0x217e29a89a8842f 0x23ac38082170c89 0x85e2bd85730e1a) (w 0x2c3c47dc29b17d9 0x2c8441c4903853e 0xbbc23e890e9227 0x17445d88b9d0fae))) (q (q (w 0x2c9c2244927946e 0x22d44e18bcc8893 0xa7c493492d916e 0xb7416d8b9c925f) (w 0x24341728b9c928f 0x22d459e8a5c92b3 0xa8417a803f116e 0xc9445049a18546)) (q (w 0x23b24d4c45d028e 0x17ec0dd88b106ba 0x22cc59e883d05de 0x25da1aec229116e) (w 0x159c0ce83970602 0x15ec0e88a271826 0x17ec3bd419d85de 0x14dc2a085d9033a))))) (q (q (q (q (w 0x19ec382850b0a86 0x30240dd890f0c7e 0x174451b847d05de 0xa1c5ce87d718f2) (w 0x25de150829b1342 0x14dc2a085d90339 0x6ec4878c630a86 0x1c0c32287250e1a)) (q (w 0x26c63a4867b152a 0x2b124dcc57b0ae5 0x304c4ad89570a12 0x17fc1ae49bd8af6) (w 0x268414f82f90542 0x15ac14c435d807e 0x1dc3b542998b96 0x62c14c816f0ad7))) (q (q (w 0x1d1c37985cd12fa 0x11f417781d1121e 0x2ed43eb8a370ef6 0x8a412285d1173a) (w 0x2cfc17c829b0542 0xa7c1ae85fb0bfe 0x73c46a42999342 0x11439a435d908e)) (q (w 0xbde17b8298808b 0x20f232bc65710a1 0x26fe4d085ff007e 0x22dc4588b2b1361) (w 0x26fc01f82ef050e 0x275c15f49db8542 0x25dc17389db192e 0x2a5434c829f059a)))) (q (q (q (w 0xa642ff89bf05de 0x14244a849779342 0xafc60989570152 0x255e2bd81cf03a2) (w 0x1cdc35684cd0da9 0x17640dd81750a82 0x1e5451c847d0bb6 0x1fa443288bd160e)) (q (w 0x1cd439289571126 0x2a5438186990c8a 0xb9c1b144cd85de 0x13342ff829f173a) (w 0x16cc143822d0456 0xa8414f8785059a 0x25421b1c9a10532 0x176c05481bb036a))) (q (q (w 0x28e415f81ed08fa 0x325c1ae8c790f2e 0xd8c46e88951182 0x2a54392869912ee) (w 0xa1c4df82ef0c8a 0xa7c3c282cd0b66 0xa6417b85ff0542 0x23b40dd40a99342)) (q (w 0x17ec05442999656 0x28743d840a99342 0x22c45f6889b093a 0xfc54a86990bfa) (w 0x268405485fb053e 0x2a614d89bf05de 0x1c00680110891 0x56c1b442f78fae)))))) (q (q (q (q (q (w 0x20f20adcbb10ba2 0x4621aec83908f2 0x29745ca41198002 0x264c4d141bb8376) (w 0x11265b7859886c7 0xa54266c15b17d9 0x8d411c829b173e 0x56c14a4839967a)) (q (w 0xb7414f8bed173a 0x2cf441c878505f2 0x16220adc15d0542 0x14144fe8295838a) (w 0x20e630181a3135a 0x180c63c88f70ef5 0x8a411a8b9b167a 0xa8414d81bf173e))) (q (q (w 0x20e40ad82df05f2 0x249a0adc0a902ba 0x20e611a82390536 0x8e45db829b1769) (w 0x326c3b34927846a 0xa8441c47518ea2 0xbe450a82e89073 0x24ba4a8c8390f0a)) (q (w 0x1e1417c82e70542 0x5740ad89511072 0x6ec139415b8152 0x8fc3c28be284e7) (w 0x268a41cc29f15ba 0x91458782f9168e 0x2a40ad8839030a 0x1ccc2fe88a482b7)))) (q (q (q (w 0x8f457848399166 0xfa44c5875b144a 0x12e42798ab10dc2 0x21142bd85fd1076) (w 0x14dc41e81570bf6 0x211c42589a31086 0x17fc17789130f02 0x2642489c0a902b6)) (q (w 0x268c489892f924e 0x244e054815b0bfe 0x307c17b81ed02e9 0x1f9443088bb14be) (w 0xa642ed85430a82 0xa7c32c85f30146 0x19143928c630536 0x17f44544541967a))) (q (q (w 0x17fc2a088b70e66 0x20e459e891302b6 0x150659e891302b6 0xbda14cc299116d) (w 0x28c45d8b9b153a 0xbde59e829b053e 0x1dd4650829f12b1 0x329c17b879b1292)) (q (w 0x1b7c05489a30532 0x56c2ff8b3d0c8a 0x31e214cc5411226 0x8f414f890d0f0a) (w 0x22cc0af8cc50ee2 0x268c2a082990f2e 0xa66054815b0bfe 0xbde36a85fd177d))))) (q (q (q (q (w 0xa622a0c2e71309 0x17fc4d1892f0542 0x112214cc15b0152 0x2aba32cca4b16aa) (w 0x268c11f86591506 0xa642fd80a90bfe 0x17fc1b1483982b6 0x56c14c80a91072)) (q (w 0x22c447682168153 0x22d445988af116e 0x1c420adc229007e 0x15ec2e7859d15f6) (w 0x2034409880f0a6e 0x8a40ad8811102a 0x22cc1e488b082b7 0x14dc4744217916a))) (q (q (w 0x16741d385ee8533 0x1914392870d0532 0x147c013830a8533 0x15ec0228612804f) (w 0xa7c63c877b1762 0x1e1417c82cd05ba 0x1ec2022c15d02b6 0x23b4490415b829e)) (q (w 0x22d445988b70b9e 0xe9e1218c5886c7 0x1162ff86030089 0x23da1e4c0791105) (w 0x31e42e88bed0912 0x8d45cd8b9f0ef6 0x1c4614f829b0452 0xb7c266480d85f2)))) (q (q (q (w 0xa7c14d880d05ba 0x20364ec8b9c899b 0xa6c14f8711099a 0x26e463c44cd808a) (w 0x8e411485070ef6 0x14dc5fd4711846a 0x203e63c8bb10bde 0x191439280451766)) (q (w 0x133614f829b099a 0xa7c2668b9f1019 0x180c2ff80450536 0x1be438840458542) (w 0x8d411c8a3718f2 0x1ade35b832c899b 0x203c12182991899 0x268c4d286450e4a))) (q (q (w 0xa7c14d8045099a 0x2e7c09a42998452 0xd8a14cc0450532 0x1144d1803f134a) (w 0x6c4028825e8df3 0x147c2b185650ae6 0x9dc47587010c7e 0x323c4f287250e5a)) (q (w 0x15ec27d88fd03da 0x210c51b85cf0a6e 0x2124423883f108a 0x12241b141b185de) (w 0x17bc13985cf0f32 0xa8429b86450e4a 0xa7c37c82110362 0x23bc47880450536))))))) (q (q (q (q (q (q (w 0x1be410881b104e6 0xa7c150829b008a 0x10dc2eb891a8363 0xb5c36a86131602) (w 0x10dc54e87be886f 0x21c43fa853b0a72 0x7b427d857b1192 0x30243828c350e6a)) (q (w 0x7b4623851e83db 0x24743828565038e 0x2e74604857b09f6 0x234c42588d9026a) (w 0xa640d888df11ba 0x4d6022829b053e 0x6c630b85fd0359 0x1b5426085fd1141))) (q (q (w 0x1c343ea857283db 0x5cc0ce42998c8a 0x26c44de848b0906 0x22e442188cd0f26) (w 0x1cd438182990fca 0x191454a867d0e1a 0x268c4d2803f0c3e 0x16cc0228287099a)) (q (w 0x8a4150829b026a 0xb3417381b082e7 0x15ec0b9813505f2 0x11414f829b146e) (w 0x17cc244883c833b 0x1e040ce873b11ea 0x67629b82a1008a 0x270c27482e717d9)))) (q (q (q (w 0x17f417c82cd144a 0x191405189350e6a 0xa6c09a819d05de 0x67629b8173053e) (w 0xbbc05184891161 0x1140ce88450f2a 0xb9c5fc419d8542 0x1cd40f687b705f2)) (q (w 0x2334177857b0c8a 0x1140ce88bb1086 0x5cc14f829b026a 0x4342b082a482e7) (w 0xb5c2fe88a50982 0x2654322873511aa 0x268a0cec2ef152a 0xbe411a81b180ee))) (q (q (w 0x7b6173890d0ee2 0x211c63c819d0f76 0x11414d829f02e6 0xbdc3df4173826a) (w 0x304c28d86f2833b 0x8d42ce89a318e2 0x2e7417382f90452 0x1cd40ce829b053e)) (q (w 0x3024322863f0e0a 0x23642bd884b05de 0x4d40b988d311ba 0x6b43504135808a) (w 0x8d417c8601059a 0x1c9c322898b134a 0x28dc2e78c8f0e4a 0xfc1b141739092))))) (q (q (q (q (w 0xa6c14f817305de 0x77a0cec045026a 0x6744d18299846a 0xbbc3228725101e) (w 0xa6c022813502e6 0x5ce09a85fb053e 0x35e06b890d146d 0x6ec24485410ba1)) (q (w 0xfc4d180d705de 0x20f4177836281af 0xa6c022817301ae 0x31e206bc29f0542) (w 0x35c14d829f03da 0x4d42fd804502e6 0x4d4300849881af 0x191439a861f0c86))) (q (q (w 0x212c1778a95132a 0x1dd20b9c0d7008a 0x2e7448685410362 0x1140b9829b053e) (w 0x11609a85fb01ae 0x1a2c03281bd01d9 0x2a6410b40659606 0x35e3d8883d05ae)) (q (w 0x1ec441e82d71259 0x26cc107806481db 0x35c30080ec826b 0x141403289b281af) (w 0x29cc2fe89c282e7 0x1ec441e88b10212 0x1944d9815c833b 0x2a402286030a0a)))) (q (q (q (w 0x6c464e8bec8363 0xa7c14d815d007e 0x269401f80d68363 0x22ca06bc1b11346) (w 0xa5c066419d833a 0x672066c33b0a62 0x17ec2ff89a3007e 0x7fc4e940d781ae)) (q (w 0x249c17c821f058a 0x35e02280d70346 0x22c443c83df1165 0xfc17a82f90452) (w 0x67616f860302ba 0xfc0ce890d17d9 0x19414d829f02ba 0x2a430185ff0a0a))) (q (q (w 0x2a20aec0d7008a 0x1140ae89a302e6 0x1140ae89a3026a 0x19462c41358152) (w 0x4d4486829b176a 0x35c02280a9053e 0x265a09ac15d1346 0x26cc066c0cd1646)) (q (w 0x268c02280a9053e 0x33614f80cc82e7 0x2434066829b18b1 0x268c09a8173053e) (w 0x35c02280a902ba 0x22da054c045125e 0x2a440a80a9007e 0x2c4a022c045125e)))))) (q (q (q (q (q (w 0xfc48140a988e6 0x212464988d6819b 0x127447d40d78f7a 0x3b430582a4826b) (w 0x1ec416b8109107a 0x25ec4d1803f107a 0xfc09a8045019a 0x25ec04d8045053e)) (q (w 0x17f444d40cd808a 0xb5c0e882a5021a 0xfc41e87b11162 0x3342ff85fb1346) (w 0x268c01f829f026a 0xfe02280cd0bfe 0xa7c2cc8a830cb1 0xa7c2cc8b6b047e))) (q (q (w 0x2644022803f047e 0xfe022803f047e 0x116181830507a5 0x237444a84791165) (w 0x3b61ae884a819b 0x135a09ac18b1011 0x280c1c7415d82b2 0x219458541738a6e)) (q (w 0x2a4c43b419d8fd2 0x2a425241b1906e 0x33c4a086d914be 0x11cc5f540a99512) (w 0x59c0b485c08377 0x7b62038c0e837b 0xf42107c34b0a41 0x23841e5421791c2)))) (q (q (q (w 0xa5e25c84de843f 0x100a14dc4fb1749 0xfcc617429f8816 0xc1c181846885ef) (w 0x1004289836c86bb 0x298c28987e686c7 0xf7e1b183ce871f 0x100628985150b51)) (q (w 0x14fa201c5930b59 0x1512205c00b0166 0x15ec0ce44379216 0x11f623e8786833b) (w 0x5de0b581770b11 0x120e0018a311011 0x20ac3d182ed102d 0x122e200855285db))) (q (q (w 0x14bc24cc1b715cd 0x172a266cbdb0a92 0x1fea26bc43f0896 0xe4c1e944df83c2) (w 0x14fe06586448a37 0x228a2a9c7f709c1 0x93c5fe43f587ea 0x188431188dc8baf)) (q (w 0x185e31188828c17 0x32c54980790ec9 0x209c06a87908df3 0x32c37c81b08e03) (w 0x1be60658b248363 0x2402388c9ed0da6 0x93c20146658cca 0x2cdc28b4403893a))))) (q (q (q (q (w 0x32c1b986bf12de 0x2a608b80a88d7f 0x1c9e6608bf50f19 0xa9c396c34517d9) (w 0x269a3f3c24b0e4e 0x164c2d687f5847e 0x199417784d5093a 0x135c09747f78bf6)) (q (w 0x345a4816f075e 0x100c0088007176a 0x1e142c98a4b038a 0x17ec127890d170e) (w 0x135e26a87f70807 0x1fde06586bf1575 0x1be2406cb751149 0x1b7c236896f07fe))) (q (q (w 0x189404e84f5019e 0x1894054480f8196 0x32c177887910ee 0x159c52989a28153) (w 0x1e43828767010a 0x2f7c2bd87430dae 0x32c459889b1162 0x25611e80948daf)) (q (w 0x21426989a3076e 0x2f84067846d087e 0x12cc3fb83d518a6 0xbbc259880d0196) (w 0x203a406c0cb0c4a 0x203445188d507b6 0x17ec25980a90dae 0xaac43e40a98bfe)))) (q (q (q (w 0x1e1c3b082a7121a 0x203643c815702b2 0x167c407caf31449 0x20462bd870d0e6a) (w 0x1c8606582ef0e41 0x1afe1ed86bf1021 0x1894390c3730e41 0xf6c3228810902b)) (q (w 0x18941778815114a 0xaac3bd46458196 0x1e543b782a7121a 0x191440ac15702b2) (w 0x12cc054880d0dae 0x135c26a85ff0bf6 0x28dc12585ac8153 0x1d1424e82a70b26))) (q (q (w 0x1d6c33283dd0fee 0x20ec26a84b30806 0x18942fd8845106e 0x135e2ff80a9107a) (w 0x189426b86bf108d 0x20f441d8837108a 0x17fc2fd84b30152 0x21e42018c648153)) (q (w 0x1b5c43c44d789aa 0x17fc2fd84b309ae 0x32c3128a5e89af 0x100c3fa83b48c8b) (w 0x134c1d784d505de 0x19121dac0a9088a 0x100e17784730966 0x21f401c82490131))))))))) (q (q (q (q (q (q (q (q (w 0x1d843c3890d054e 0x1354201815902ae 0x111426983b7075e 0xebe39088a48073) (w 0x18fc4c5880f144d 0xf6c27886e50dc2 0x23521d7c0cb075e 0x11cc25983af1632)) (q (w 0xed4312803905de 0xe605485fb09ae 0x1e44d180950eb5 0x238c26983b718be) (w 0x111401c8841106e 0xe606585ff0152 0x134a01fc0cb007d 0xe601c83130622))) (q (q (w 0x45c37c8973057d 0x21e42a988b0812b 0xb3459f40a98196 0xebe3c28bec8623) (w 0x29021dac3c50da1 0x32c61a44039822 0x13560658ac8888b 0x229226bc7d51165)) (q (w 0x29a22a9c87707b6 0x1f8c0a6466586e6 0x39c08246bf8196 0x305439346d18182) (w 0x20c408584e28daf 0x1b86065879b0f7e 0x1d62372c9b50f55 0x99a390c76d0326)))) (q (q (q (w 0x11fc50f426782fa 0x18c03581e68e8b 0x1f8e0038b968fab 0x15923fac62510f1) (w 0x1f4a3fbc88118ea 0x8c2406c121023a 0x189462a46818d02 0x20e60ab8780901f)) (q (w 0x29823a3c0cb0e8d 0x2b4c44348e98196 0xaf44fa86a091d7 0x536065814c91ef) (w 0x13da22cc0cb08b1 0x32c27944f78196 0x129e06584a689e7 0x128a252c0cb0949))) (q (q (w 0x32c27a44a38196 0x13c606584f089eb 0x117a22ec0cb08b9 0x32c22d445f8196) (w 0x12a606584a888b7 0x297a1e3c0cb078d 0x32c52e48fb8196 0x2406065894291fb)) (q (w 0x187a481c0cb121d 0x32c54a461f8196 0x243e06589409217 0xdfa3a4c0cb0e91) (w 0x32c5a7437f8196 0x177606585dc9227 0x2d3248dc0cb1511 0x32c04d49218196))))) (q (q (q (q (w 0x249e0658b2c8137 0x1fca48ac0cb1229 0x32c49a47f38196 0x247e065891e925b) (w 0x248a1a1c0cb0685 0x32c27149238196 0x24be0658a9a89c7 0x2f3249ac0cb1345)) (q (w 0x32c29549418196 0x250e0658bee8a57 0x15824a4c0cb1875 0x32c0e745618196) (w 0x1c3e065870e839f 0x1b2a15dc0cb0575 0x32c49b46cb8196 0x1bce06586f2926f))) (q (q (w 0x30ca22ac0cb08a9 0x32c63549518196 0xa9606582a492af 0x9ca34fc0cb0d3d) (w 0x32c05142738196 0x106606584188147 0xfea4acc0cb1351 0x32c03443fb8196)) (q (w 0x25de06589dc80d3 0x2a5a4c2c0cb18ad 0x32c32b49918196 0x25a606589688caf) (w 0x152a4c9c0cb18b5 0x32c549454b8196 0x32e065815c932f 0x1dcc0aec0771025)))) (q (q (q (w 0x268e111809a9343 0x11724d2c0851025 0xdb41e749a98d9e 0x26c6042809a935b) (w 0x213a4dac32508bd 0xaa450d49b9810a 0x101c37249bd855a 0x2fc2372c87510ee)) (q (w 0x26a4dfc14d13da 0x188c63c49d380ee 0x1dc24ebc2ad0552 0xe044bc43c98792) (w 0x2776031813893b7 0x279624084870d61 0x12644fe49ef8eae 0x167a24cc5490c06))) (q (q (w 0x1b7c38684f50746 0x12dc27a43a387c2 0x34431c49f587ae 0x10bc05586a693ef) (w 0x10e404f86a68157 0x10e60e28a08813f 0x11e4487896d09e1 0x64c1474a038c52)) (q (w 0xaac1538a08941b 0x1dcc3de890d1427 0x1e6250ec15902a6 0x287645a8a1d02ae) (w 0x287e17783b31091 0x262514c53f0e69 0x26603681390202 0x1772080c1c70549)))))) (q (q (q (q (q (w 0x7341e94a3583a2 0x28f60d18532839b 0x28e251fc0310399 0x101c4744a398b9e) (w 0x291620384a89483 0x12a2529c4fb11b1 0x25843f146d38da6 0x79c0018b8c8fc7)) (q (w 0x138636c84e092c3 0x5252ac5491609 0x286a52bc00f0026 0x18140f24a5d94ce) (w 0x298620384a494bf 0x117a15fc975057d 0x26ec48d4975880e 0x26fc41d49bb89aa))) (q (q (w 0x38c48d43fb87f6 0x299e367845e937f 0x184a535c6950c3d 0x1a7448546139452) (w 0x12a41bc8c688d3b 0xc844ca84bf097a 0x139c485885d064e 0x14241a1432186e6)) (q (w 0x5a42b443278a1e 0xbec190437982ca 0xde420384e7064e 0xc861b9890b0e06) (w 0xc9e25483c508bd 0x16b21e2c10b09c5 0xd404b44bd87e6 0x29b60a787889453)))) (q (q (q (w 0x4cc03087ad0542 0x1eb41558a6c80c3 0x1e240ab888a8543 0xb7c1504a6d854e) (w 0x29b43eb824905f2 0x1d22030c061193a 0x2eb460e42a19486 0x5443d64a4380c2)) (q (w 0x54603087631486 0x1d8c0a881550f11 0xa9c51d406180c2 0x55625c84f282a3) (w 0x184a3c4c7050e91 0x4ca309c57b0c46 0xbcc40f4a438bfe 0xf441c08a2c94db))) (q (q (w 0x9c2516c3ed079e 0xfa427a40bd817a 0x14140dc8b7c94e7 0x31024fec60313fa) (w 0x327460d4a77854e 0x29de53b81331006 0x224a10ac2151005 0x4cc30189fd10be)) (q (w 0x2b6c3a4863f10a6 0x224452182150c46 0x856401881f0326 0x8545f38a6b051d) (w 0x188c56d881f14ee 0x18fe3018132842b 0x129a42fc31f123d 0x2eb45f349fd8976))))) (q (q (q (q (w 0x30b460a87629487 0x1eb444580610d36 0x207c099828f1486 0x224c3a3863d042a) (w 0x188c179853f0e6a 0x1a6e0998603103e 0x62c099893b0429 0x12e444547638d36)) (q (w 0x225c4498899141e 0x14fc39a86051112 0x17fc311876314da 0x2f243eb47638266) (w 0x8543b182ad0552 0x85634d818b0266 0x1a6e3eb82371889 0x1d8e11285a30a5d))) (q (q (w 0xaa411b89d90d35 0x85444a81331132 0x85411f8894846f 0x24923ebc2230d37) (w 0x25ec29f49258a7e 0x292c29a85ef0e4a 0x18fc3eb81db0d36 0x4cc11b86211746)) (q (w 0x196211bc215112a 0x8fc2f481e303b6 0x85444a81330bea 0x1b044874237846e) (w 0x223c0ed89bc8cb3 0x226411f8223047e 0x85444a8133046e 0x1eb40928afe846f)))) (q (q (q (w 0x12cc25c84cb1112 0x184099888b09aa 0x29f411b83d515b6 0x1a6e11b880310ea) (w 0x1a6c1f982371839 0x310a34dc215112a 0x309444c407b80f6 0x85403d88948f5b)) (q (w 0x1eb203dc2371006 0xdcc2b184fb133a 0x14d42bc86051112 0x225403d85af0b5a) (w 0x224c34d8897042a 0x1d24382853f0e4a 0x8dc43a8adb0c7e 0xdb434d83cf0266))) (q (q (w 0x157434d8215112a 0x1ec31f889280f7 0x2b6c5d1892480f7 0x152444c8535046e) (w 0x18fe10a889500f6 0x224c64286f70e8d 0x18fc4488603112e 0x207c099807b0a6a)) (q (w 0x1ee11b880315b6 0x226458782ad0391 0x2254099807b0c42 0x1ee09985ff042a) (w 0x88a099c3730541 0xdcc25441c98cb6 0x20744158407042b 0xecc40b42379042))))))) (q (q (q (q (q (q (w 0x12c35342a185de 0x1fcc3a180a7085a 0x243c00e86d912ae 0x23ec1a881091236) (w 0xe5c1bd43b389aa 0x11d423b86b0872f 0x196e32c87a88c7f 0x1a6e17c81bf1901)) (q (w 0x1a9e31284cb09a9 0x243a086c10d13f9 0x1ea619287439352 0x26323d6c5cf125d) (w 0x1ee23ebc3e307ce 0x1e242b448038982 0x664633845c8f13 0x229408b8846903f))) (q (q (w 0x2226559861e90eb 0x1772445c04b0c59 0x10b4209488f84b6 0x225a209c45d08be) (w 0x231c06780e3083a 0x225603c88849123 0x249617780d5132d 0x1c3a49dc11d026d)) (q (w 0x55c3c9499d87b6 0xc944ba49a9915e 0x24c10081e692eb 0x229c4a688a28403) (w 0x21da2dfc5bf080e 0x2e4c459495992b2 0x8fc5c349d998a6 0x265e177899693fb)))) (q (q (q (w 0x146a22ac4b908a9 0x2954435451b8632 0x290e151803e90d7 0xf4a535cb690c36) (w 0x29b618e89319262 0xa8e52182a3133d 0x269e11f824f134d 0x290e19e838107a5)) (q (w 0x16ba53bc47909e5 0x145439445558aaa 0x25de31289768e53 0x29ca49ec2f11279) (w 0x18940aa4a738c56 0x29e61ae8aac82ab 0xe8a51cc6211471 0x100451943a38c56))) (q (q (w 0x1a617a80688803 0x1afa205c0b70815 0x185c66346bf85e6 0x106631184188c2f) (w 0x25a24c8c6251321 0x189c2a549698c42 0x1f9e12787e68a97 0x207a055c2ff0155)) (q (w 0xbfc14f481f88a2 0x155e6088556853f 0x5ca408c6231021 0x188413941738c52) (w 0xece17783b284e7 0x1262305c9d70c15 0x189c051449994aa 0x188631087ac8147))))) (q (q (q (q (w 0x1f9a314c62b1325 0x17a413947ad848a 0xaac153800684e7 0x264e07189b48fcf) (w 0x29e24dac2a70d35 0x1a2c19d8003034e 0x1b241e741a78d1a 0x170c23446c991ce)) (q (w 0x275e11a8b8e8b87 0x26aa519c9b31269 0x16fe34e871b0b7e 0x56e653815b0f19) (w 0x20824d5c2ab1351 0x240253cc78b01aa 0x29f6411878d01aa 0x4c409680530281))) (q (q (w 0x4c6166813a825b 0x99a541c2df0561 0x27c20d4c1a9036e 0x20da0dbc86f0382) (w 0x8520e0c877022e 0x249441e4215822e 0x99e44d88230f1a 0x246a437c0d50d7d)) (q (w 0x27c6411878d01aa 0xa921d9c4bb0765 0x111c2f34a89822e 0x288e1518a22888f) (w 0x4ea368c8ff0da1 0x12e443b412d825a 0x16741ed8c749517 0xa9c3934a8d8b42)))) (q (q (q (w 0x57e0af89149527 0x1ea54ac0e31051 0xf6c4234a978546 0x8ee11d85549533) (w 0x11642728ae31529 0xf64610445988b6 0x85a272c4f309ee 0xaac39345558666)) (q (w 0x2a7659d83d09537 0x2a2439a89950ac1 0x158608b853f1216 0x1e922cdc57b0b35) (w 0x2f6441d810b022e 0x62615581889513 0x151254fc1d10549 0x2082550c6610c7a))) (q (q (w 0x2143ff4aa598de 0x9e013851c8fff 0xec657783b114dd 0x2a9e20b848f08d9) (w 0x2ab642284fb1085 0x2452557cae51055 0x74449e4ab188f2 0x2ad61aa809e9567)) (q (w 0x57a501c4b91405 0x45c254415f87ba 0x41255ec4071577 0x7f41004abf887a) (w 0x23145d5888c83fb 0x8062878509113a 0x2e82287c5bf1215 0xf422dfc90f122a)))))) (q (q (q (q (q (w 0x17fc5b0488d87da 0x2360468136958b 0x104255fc443157d 0x1b6425484a7085e) (w 0x18ac4ab890f150e 0xc26f441194d6 0xa5614a852e885f 0x1b7c27885970c41)) (q (w 0x23f43df44df8a7e 0xa34053840e8b2f 0xa8c13b87a313d2 0x184c38781f50c76) (w 0x1a5438e8b5909fa 0x2f0c2a1861f0e8e 0x1b0c29f87250bde 0x308460f898d0dde))) (q (q (w 0x165c23c848509d2 0x1ecc25c84c3098e 0x173c31387a70f3a 0x174a27ec7b10f7e) (w 0x2f0c2a1873704ee 0x161c2e786270bde 0x188438e85850d5a 0x1e743d987471282)) (q (w 0x173c20c86270f4e 0x11fc242853f0e4a 0x13f43d887bf0c4e 0x14fc26f85de8a87) (w 0x189c3d884fd0a86 0x23f227ec7bf0b9e 0x19e4611454388e6 0x27aa2c2c1d1127a)))) (q (q (q (w 0x304c2c2822b045a 0xd6c2e187068b0b 0xc742d88a63063a 0xec45c28a9112ce) (w 0xd6e2a48a55170e 0x161e02f8bb50aa1 0x1a2c346802d0e25 0xcec37d8a6c805b)) (q (w 0x16c64b884a28b2f 0x170e17282e70021 0x5940b48ba50fd1 0x2c3c0e28a1a8ba7) (w 0x177e0e48b870f0a 0x1a6a313ca6b0ea9 0x88c57a862b8552 0x1cf231dcb87137a))) (q (q (w 0x1a36177814d00ea 0x5940288b570ccd 0x19cc27f85650ac6 0x8c433f86830cd6) (w 0x7d40da850b0a6e 0x1c3c49687051316 0x8c62bd87491216 0x284a333c2a3143d)) (q (w 0x2a0c038466b993a 0x282412482ad0386 0x26843358c9d0546 0x9c2038c00b04d6) (w 0x1c6151807104fa 0x187a0e1c47912ed 0x19ac3b946838cce 0xb2a335c81300ee))))) (q (q (q (q (w 0x4da356c2df136a 0x180c34d87d50506 0xb7c48d81070596 0x187c49c83c50f7a) (w 0x3540388667118e 0x1dc3b982a3105e 0x19ac3cc8813143a 0x2cfa038c605114e)) (q (w 0x24e434143c585be 0x1b0e31288b48cd7 0x4343de407180e2 0x284c54f82e7150e) (w 0x1b643f882f9059a 0x236a086c667121e 0x8a41278ab30822 0x436282a3105e))) (q (q (w 0x2344086886d0fe2 0x38c06d87991122 0x255c33e801d00fa 0x287430f891b124a) (w 0x2214151882f0cce 0x22d43618813022e 0x300c45380711092 0x43640980851026)) (q (w 0x1a64087892b0b09 0x242c48d867b0e0a 0x236c06a86230e92 0x199c462886d0fe2) (w 0x74450e82a3105e 0x1c1453f441191ae 0xb9421c46238e92 0x24342088b3f180e)))) (q (q (q (w 0x20bc29587bd0c02 0x1dcc361866b0546 0x1c4424881302ba 0x5764d28885021a) (w 0x190c509890d01ad 0x204c36186010d06 0x5743cc810d00e2 0xf6435840719342)) (q (w 0x279447d8915096a 0x35e487896d13ea 0x44448d80a70951 0x29c2086c90f0db2) (w 0x8fc2ef415d86d6 0x10e610e8a4a8823 0x159c0e38a050445 0x177e03883cf06d6))) (q (q (w 0xb5c03881010445 0x212436187bd0212 0x19ae1ed86a68203 0x1a0e08f81230d65) (w 0x1354386860f0b3d 0x236c1f482a50a7e 0x199c114823f140a 0x183e45a86c300e2)) (q (w 0x1e62359c54100e1 0x20bc46389b510de 0x6e450446c38546 0x88c0c586c305ca) (w 0xacc08086b3044a 0xc9a080c60f00e2 0x191a193c40901ba 0x10260388a05047e)))))))) (q (q (q (q (q (q (q (w 0x1761e9805d0399 0x189450e86671221 0x191e4fb89e48c1f 0xb343418c270445) (w 0x225c30984411412 0x173414282ad089a 0xabc2fc8a49168a 0x229c259847300e2)) (q (w 0x14d435387bd0c1e 0x235c49684d5122a 0xa163338a1d0c4a 0x184c58188950461) (w 0x2e5423c85eb112e 0x24b429a828511be 0x1c4108850511ae 0x189450e8667122a))) (q (q (w 0x8c630788a70c02 0x135425c8601114d 0xa163128a1d0cce 0x3082220c5491871) (w 0x14841a680210eae 0x1fc410185ab0a6a 0x8940c588c510da 0x212411181c70202)) (q (w 0x12e445380710c0a 0xa8c0d74101943a 0x1104468810116f6 0x181437b8223044a) (w 0x1d1c48a828515ce 0x229c11888db00e2 0x287433384d50972 0x150450941018c4a)))) (q (q (q (w 0x40446f84890f32 0x245403886a70f7a 0x4063128a1d0cce 0x16842cf82750e6d) (w 0x8d411c88db1412 0x1c443687f1047e 0x10cc29f870d0452 0x199c48a810109aa)) (q (w 0x8c646f8a1d0c4a 0x8d411c82a91411 0x406118810100e2 0x16b411187850e51) (w 0x8e603882318476 0x15d446b857b0bbd 0x236c1ed8885079e 0x1d2438280710472))) (q (q (w 0x10241ea86670c4a 0x8c446d42398202 0xf54038823907d2 0x2822118c1010812) (w 0x5e43c28b3f041a 0x22141ed88db0b5a 0x2d6c08083d50812 0x22141ed88db0b5e)) (q (w 0x40420483d500e2 0x225c23c874c82f3 0x236c4d788d10676 0x62c18f85e50b5e) (w 0x1bdc038822507a2 0xf5433386250e8e 0x237c151882f0812 0x1c60bc81010462))))) (q (q (q (q (w 0x4062d78a9d0449 0x248a038c0711169 0x1c20bcc5cf14d6 0xb5c4a042318bfa) (w 0xa162e786128473 0x1552204c5ff00e1 0x2724525444d862e 0x1c22aac2a3047e)) (q (w 0x196428b45758bf6 0x177e27d86648a2f 0x26a2f2c3ff13d1 0x12dc4c645eb8bea) (w 0x74415d45f9896a 0x94c12c85848577 0xaec33e870504b6 0x1742129c61f0e92))) (q (q (w 0x1cdc3654585855a 0x17bc27784eb08fe 0x1c9436f85cf11fa 0x183e312853f0e6a) (w 0x1df411e878514b9 0x1e043ca825b0576 0x1814300890d00e2 0x1e0c3bc86250bfa)) (q (w 0x1dfc3c687910f1e 0x1e3465387270546 0x1966653878c8bfb 0x5243958a0d0f25) (w 0x1a5436c84a706d6 0x140c3bf861f121e 0x45c3c686250546 0x2143c385fd0f16)))) (q (q (q (w 0xa940e38a168a07 0x1b5c3c282cd0ba2 0x17f43c58117121a 0x8f43c686250cb2) (w 0x12e428146598efa 0x17f43c5878d0cb2 0x1966312878c8a07 0x19963ba8159116d)) (q (w 0x20f2333c6251161 0x199c0e886838c4a 0x181e2d986068ccf 0xaa4359c62517d9) (w 0x267c58786c3855a 0x22ba333c667101e 0x17fc28246cb8c4a 0x1bee31287668daf))) (q (q (w 0x1c1e15186251045 0x93425e820d0d65 0x1dc3fa86fb049e 0x1bd2106c99f010a) (w 0x1dc37d46b38c7a 0x1df631287b08ee7 0x1dce17c824f0ee5 0x1df408482bf0a55)) (q (w 0x1c1c16d82e50d06 0x1dcc32c820d059a 0x8364cf82af0cce 0x532295c0771965) (w 0x83440746679542 0xb3c12b82bc841b 0xaf612784bc84af 0x2c52167c6251135)))))) (q (q (q (q (q (w 0x2adc37d4625848a 0xb3e30084bd059e 0x247406c8b7f0fea 0x1bd434986410d22) (w 0x180c34185fb00e2 0x1b2c0c982af0cb2 0x91457786250a6a 0x1b0c10687070b1a)) (q (w 0x163412282ce8df7 0x33c6448683041a 0xc7c37d807b08de 0x1a4c48e86410a42) (w 0x1a0c03886f50d22 0x17dc32c86030bf6 0x14d43658193055e 0x9142c6862515de))) (q (q (w 0x83415187070d86 0x17ac106c99f101e 0x8344d142cf8c36 0x8d4305458d8c36) (w 0x83404d858d059e 0x7fc4de42cf8c36 0x2e1c167899f05f2 0x186c106809b047e)) (q (w 0x293437441ff901e 0x1ba2106c33f0676 0x9b6136822703c2 0x11c418f891f0635) (w 0x2362167c1ff0176 0x16c30183d310be 0x9b40c582cf0dd2 0x234c53585ff00e2)))) (q (q (q (w 0x2d7c1a381ff041a 0x1430187fb039a 0x146409380b30016 0x1efc0a988b6800b) (w 0x22644df8830841b 0x14469833f130e 0x2cc05c811d041a 0x160ff8a6b020e)) (q (w 0x187a059ca3f044d 0x83634a80b983fe 0x9b61358b1d1739 0xb2c1408a151739) (w 0x160028a1704da 0x10ba059c0b30dd1 0x2c8a01fc1ff007e 0x9b629683d10b4e))) (q (q (w 0xf54387823f11b9 0x2364111822914d6 0x299445b42cf8c06 0x101c16783cf06d6) (w 0xfc136833b1132 0x1c428280b30446 0x18142ff86031152 0x165358a17000a)) (q (w 0x158c42e86090685 0xdcc53587490e0a 0x15b428b403f83fe 0x27fc33a83290d56) (w 0x1bdc1b9878903ae 0x101402481ff0e8e 0x16042c1803f081a 0x1d243c487050ac6))))) (q (q (q (q (w 0x13ec4548a6b06e6 0x1c430188d90c0a 0x232443888d30bfe 0x1444382110566) (w 0x15040ad403f83fe 0x20dc4ce88468167 0x444193426d908a 0xe2c5b980ee859f)) (q (w 0x96c10c888881df 0xc6e0ff82f1111e 0x1412193c5cb00e1 0x171403843438b66) (w 0x9c62d98270881b 0x13ca27bc1ff09ed 0x7fc2f844f383fe 0x15b60ff85f28a0b))) (q (q (w 0x17ba2c0c1ff0bd9 0x105c038458d83fe 0x10962d98424882f 0x167a214c5b30851) (w 0x7fc308459f83fe 0x16760ff859c8b4f 0x13c227ac1ff09e9 0x7fc2d044f183fe)) (q (w 0x17160ff89e08b43 0x2a022e5c1ff1201 0x7fc3a645eb83fe 0x17be2d98b388bdb) (w 0x14fa273c1ff09cd 0x7fc481453f83fe 0x17ce0ff87468be3 0x243a2fdc1ff1215)))) (q (q (q (w 0x7fc3a445ff83fe 0x182e0ff885c8c13 0x246a2eec1ff0bb9 0x16cc5b6461183fe) (w 0x10d60ff84348c37 0x111215ac1ff0569 0x16cc248444583fe 0x187e0ff89148923)) (q (w 0x247a2abc5b30aad 0x16cc56c462583fe 0x13560ff84d48cb3 0x2eba26ec1ff09b9) (w 0x16cc5de46838b66 0x1aae2d98bb08d23 0x73a361c1ff125d 0x7fc49b41cf83fe))) (q (q (w 0x1ba60ff86f28d97 0x1852331c1ff0cc5 0x7fc4ab461583fe 0xa960ff82a48de7) (w 0x1a7a343c1ff0d0d 0x16cc139469f83fe 0x1962d9806484e7 0xe4237dc1ff1309)) (q (w 0x7fc36a43918b66 0x1c1e0ff89968dab 0x23a201cc03900e1 0x7fc0d8474783fe) (w 0x1d262d988ea8363 0x29023a6c1ff13e9 0x7fc4dd477383fe 0x1e0e2d98bba8efb))))))) (q (q (q (q (q (w 0x1c23ccc1ff111d 0x7fc3d445018a02 0xc860ff83208f4f 0x4ca3c4c1ff0f11) (w 0x7fc1d9413383fe 0x196e0ff865a8767 0x1d0a3d4c1ff14ed 0x7fc22a474383fe)) (q (w 0xcae2d9832a88ab 0x158234ec1ff0d39 0x7fc51a456183fe 0x1ef60ff8a7c8f67) (w 0x99a272c1ff09c9 0x7fc4f8426783fe 0x1fc60ff8a8c8fab 0x2a23fac1ff153d))) (q (q (w 0x7fc26f40a983fe 0x16cc0ff850e89bf 0x8062d982008a1f 0x1c206bc1ff01ad) (w 0x16cc05e480f954e 0x1c61ad8070817b 0x16fa0afc1ff02bd 0x188a1adc1ff0b66)) (q (w 0x7fc08645b383fe 0x16fe0ff8ab0821b 0xaea28bc1ff0a2d 0x7fc12942bb83fe) (w 0x94e29f873483ff 0x29ac26084e10bfd 0x12a44ca85fa89c3 0x204e2e7858c8c47)))) (q (q (q (w 0x172a106c20d051d 0x16402a482f84b6 0x182427d8c2880ab 0x29ac43f88811093) (w 0x4cc5ee856490bb 0x22a242fc6090e0a 0x217a436c89b08f2 0x71c2bc885f94d6)) (q (w 0x8944b18a4a90df 0x221600182a3047e 0x22260f481e50b22 0x80c2b7886f0c0a) (w 0x15e40e3856f10ba 0x188425c88b090df 0x223e30288a314d6 0x1454447862b11b1))) (q (q (w 0x15bc43782c50af2 0x18ac10188888c57 0xa745db462b8ade 0x68411287290b46) (w 0x7941a181a312ca 0x8920d0c56f0406 0x30fc04d486f9916 0x15bc3038a6b03c2)) (q (w 0x2226062813e8c0f 0x79c2c883430ec5 0x15bc31586070406 0x223e47a858c8ec7) (w 0x222440185a70e76 0x1ca446c85350b9e 0x6940b584411496 0xee43b1821d033e))))) (q (q (q (q (w 0xb142c989d50b22 0x181c0f481e70592 0x18ac10185791146 0x1bd20b5c56f10ce) (w 0x23644f4871f0d2a 0x8fc11284410316 0x6841ff882b04b6 0x164c2c880590962)) (q (w 0x18140f481e5108a 0x15c4101856f02d6 0x874220416b8c56 0x10e4297419f8aa2) (w 0x2f042c68830834b 0x17cc34a88f50dea 0x173c44743b98172 0x288c1dc884b0be6))) (q (q (w 0x14d42d182250316 0x16440d0819f034a 0x80c0f2862b0686 0x4cc41d41a18ade) (w 0x125407843b9906e 0x14bc2d182f88873 0xc31583430352 0x6842c881e1058a)) (q (w 0x26a0d0c2030ade 0xa8c0d041a994d6 0x221c09988a88343 0x15e42f988f51026) (w 0x67c302816b038e 0xd0c0f381a50a6a 0x6840f485910c56 0x5ae53582030ade)))) (q (q (q (w 0x1eaa0d0c3b91089 0x130440181a58266 0x1fcc63984a283c3 0x1b540d287b883cf) (w 0xffc0f3896f0e6a 0x7841128527064e 0x221411f82a70aaa 0x16440e385790342)) (q (w 0xc644a9823114d6 0xa0c02a827d13aa 0x1ca414081e90b26 0x15bc10181e514ea) (w 0xa920d0c16b0812 0x20ec3d782d717b2 0xa0414180550342 0x7940e38a750e52))) (q (q (w 0x80c2b781e90b26 0x1560b584090462 0x1540f28bd3033d 0x5ac20482030b22) (w 0x7940f488850ade 0x5ac10185910812 0x261c63340558ade 0xfac24b416b819e)) (w 0x154101856f13aa 0x2114312884280ab 0x80c02a85908343 0x558ade))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(2,9150517408498885935224),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,10847144907794660253719),(19,59485062437019639940397353020015870024),(20,109962371203209),(22,69823878815974173573562542),(25,7933032288087505436807),(28,995415378846400626),(29,936859233680498828),(31,9150620991290315456632),(33,30226724455986043375861789),(34,1695939),(42,1941675),(46,1053962173465280683),(47,1026919682631073959),(48,14362001441),(50,74962256293718162583183475),(52,86446239720610822038487062),(56,9187564043225575850098),(61,14362787926),(70,63173310847859545213141137),(72,8117526745474831425676),(74,3394610782212651966506),(76,4462667441652123926058495919726737),(77,11677450286),(78,3579078221850168524822),(79,16617236399593237087901235419493253126),(81,544997684231733310),(84,70729760938410322925436954),(85,2028471242300489109506482273075206),(88,990895282651816076),(89,96218878509089),(90,56826413423925238221193367),(92,3539006),(94,950359589014364275),(101,1585329197751664657),(102,1117024663345430617),(107,8275470735617547397922289581555737),(114,118477903405421912725274630),(117,13208413748962376736809),(118,1117010367815032890),(119,564566854351322172346376364171),(122,1026940026280861894),(128,8892267506062165672111),(134,409868252181954579),(140,1338782651207984607975840436797446),(141,1825580289944514897476308764278790),(149,68916815309192502525001883),(150,66498963705999737037684882),(151,64080595611984007657504902),(152,990878240020267069),(153,3984978655114472964138),(154,1053944579131260967),(163,12618090910408166268950),(166,1288063580436119574),(168,56826413423919739589304466),(170,1585320401255989280),(173,10470228001),(174,1558357078010716186),(175,3579064710501731868689),(176,80273610948643),(181,69823509827029160740732951),(182,873792345753075846),(183,1026919683100868776),(184,124804368777350),(185,7464521016090145353291259355865136),(186,14905419600110310195234),(187,614090803558139176332473483398),(188,544998784414572632),(189,873797843311214726),(196,107214464712857),(198,247607957310063223079140941863),(200,12987052816778924777545),(204,12618090910408166268998),(205,9150666051479267565734),(206,70726329902555008782991400),(207,75264524655623515695079595),(208,579425458482892557694504747046),(211,571997215260460432665081200814),(212,1425454),(213,1035927981531660455),(214,981886983817895994),(215,1035927981128999046),(216,539804123670973301113630228502),(219,1040455770481967273),(221,118211593576471),(222,203417369329699),(224,981897980947316763),(225,12987052816778588848157),(228,8892384613396708196527),(230,1053962173465280650),(231,481918149437308975),(235,10994520702001000833034),(236,10994736874783114616842),(239,129204428857517),(244,1053944578930204810),(245,1053944579064422538),(246,111829881547431942942285874),(253,282270278373146871828672757766),(254,70729835076710823032340616),(255,2292177234606626569123943017734178),(256,1666451723256750181),(260,130306087952529),(262,34088551759894),(263,13208337187767570735142),(266,12765628834200420999227),(267,8892357580805170053314),(269,14351864157160289263626),(271,72846193301955953345216706),(280,1794162),(283,7018293144695921571928420030791706),(284,4464630030376555208733),(285,1121528812326477993),(294,1121528812259319953),(297,3121214),(299,11585073224685896048666),(303,247605539200129040543652315146),(304,11289668611578937106450),(305,11289920813158069854226),(306,11289920815357093109778),(307,8043618185733814878240),(308,120410684907718),(310,594281948618326268987801288752),(311,837769598330101906),(312,819754100241612915),(313,8855473049823051710526),(319,851282596369686674),(322,4464630041924447223868),(329,1040450275608486038),(330,1117024664487215270),(331,856757874586248237175368507425),(332,15772016813),(333,109412029908202684592807978),(335,2332724718724998253256490438705158),(336,12214329398),(337,183),(338,32989308600346),(344,1116996073896181912),(346,34760417753075723381891134),(349,264949393987797704905381503010),(350,132506990534801),(351,1292566082363932698),(352,1414162721943142426),(359,12766687180113188610067),(362,11437499272096354000939),(373,6863008549519725232191),(374,777497073694674804761036185626),(379,1085487920612253835),(389,247614002861602096447494873094),(390,14794739153262386675778),(392,16174424125),(397,4243016879570935824406),(400,4243233072146943696958),(401,127007553347719),(403,1099002567986659442),(405,981904029939548275),(406,12027664488512367419398),(407,12027736546106405347334),(408,792728652710289544),(412,132506856513705),(415,1040449725315375251),(417,15705333875),(418,6346436650215787995169),(419,1035945575462789254),(429,539806538902922680221896540182),(430,14497276099),(433,74962293200719307437859016),(435,1117024664621359272),(436,810742502202245148),(438,1085496168627699915),(439,1612416766616059942),(442,2028466290842674116885172300431366),(443,108208048433055081739894822),(444,199018785882147),(445,12175256455500821782538),(446,262473514573395310948597170186),(447,827043686533867342118183862342),(449,129206509478033),(452,108207753172555520635887714),(455,74962293200719307437867208),(456,916150591327488634579128811570),(457,1053962173263995018),(459,12175256457150223441930),(464,797232252337733780),(465,15200626076826045120544),(466,1117012562409168989),(467,7600869303619316490287),(468,1026942225639629000),(471,96768567345248),(472,1121528813870227632),(473,247617327665806401165731299357),(474,108203325476538538166706251),(479,1247046469598402444110914919839952431605977935049799202810015844524104),(482,132503701790865),(483,1504246261309063238),(484,131955220938864),(495,74962293200719307437891784),(502,8412670175645416308881),(503,132506856317129),(504,68916594069877852527411339),(506,114856808354507317928738876),(507,136353267449976),(508,1026924630164873355),(509,86446239720617420114886678),(510,1080985420496978064),(512,9150670557827942711496),(513,9187577558973267247304),(516,1532018),(517,70730278001249820706267283),(518,15235440754),(519,12470404365078758055954),(520,132506856153263),(521,846853145309220564801958363154),(523,118211795902578),(524,522479686363349054),(526,1040456872678252694),(528,1053959970750283865),(529,981902380739747986),(530,963886882650996851),(531,7896044216647773003834),(532,981902380672106611),(535,1035930730847658123),(538,63140763971218915807341201539184787522),(539,1697920285397147670),(540,75263639126312641648279686),(546,3383355),(547,136355885293748),(548,74962293200719305290121384),(550,8892357582454437519554),(554,3579078225698660769824),(556,103371644007166285533864018),(557,1540279456911474710),(558,1540279456911376406),(559,1540278906820018198),(574,7600743172038122463310),(577,8634049122225565851783),(581,616566985978782262287715107010),(584,9187460451637516640371),(588,1121528813870080169),(590,16174653597),(593,1558296054712647754),(594,1558296054712647706),(595,1558296054712582170),(596,1558295504352788506),(599,1121523865262686420),(606,1085497266461343889),(610,123314123386407213708361757),(612,98967925956720),(614,75264524655623515695136942),(618,436899746759032864),(619,131957099700320),(620,522470889196339260),(621,170430141227058),(622,29319845686886377241919510),(623,299616250293813039066082115646),(624,481935193209544730),(625,1288059731944095769),(626,1010265461218782103974638534688),(627,27506272499040244306853950),(632,1585320401323098192),(633,1585320401323098144),(634,1585320401323032608),(635,1585320401054597152),(638,9150287685331309805596),(639,194621209362531),(640,1058473471284396146),(641,7932784578557020217368),(642,206716307144792),(643,1035926882221416550),(647,579425459663488706752232800306),(651,3948013103325702045758),(653,8634058128326718439562),(658,1288082823701569558),(661,810742502202146863),(671,3383358),(672,11745468573),(673,119305132728382),(674,1396179110363324438),(675,7302553858654636807934968194465862),(677,4464621029225822404656),(678,12987052816778052313120),(679,1121523315976626377),(681,8855419053355559501905),(683,75264487744112722489966707),(684,1711431637323751453),(685,1117024664621220008),(687,118207567044679),(688,3948017612971502436411),(693,15369109551),(694,206716307046488),(697,13577348635934797389872),(698,1925234),(699,12987016787981838319633),(703,1000289707918863523600560095266),(704,1693419988130267224),(706,1121495274805723160),(707,75264524642111064458494120),(708,9150666051479267508390),(710,206716307144808),(711,9187564032778806075537),(715,69823399137573463825858662),(716,9150670557827942449320),(717,1657386792460812368),(718,1657386792527921200),(719,1657386792527724592),(720,1657386792259289136),(722,873794544776331398),(723,208914994790492),(728,1589821252104241226),(729,7674777839166848221226),(735,4464548962835691454496),(737,1026924630164873363),(738,1693419988063027285),(739,277331515939597768003812868140),(740,72846340956976084891861126),(741,34088551858198),(744,810742502202212376),(745,1630431714076123171),(747,1085469776656416815),(750,32438948806682),(751,109412029935226482185691215),(752,1121523315976560841),(753,8523413684433464967302),(754,1666447868724928562),(755,136355885252788),(757,29319845736440270149648410),(758,48384350666807),(759,8043753311868605218931),(760,66528238829630),(761,3440702),(762,16174669994),(764,117269494288334069109948482),(765,3407934),(766,120406724059160),(767,3506238),(772,3473470),(773,3948017612972844769342),(775,2454456322406621128496081799495713),(776,34087008157718),(777,522479686363103292),(778,63140682836628136580608174587552268354),(779,114856808354500720858873916),(780,2028404386284037923462673126735878),(781,8523377665534265466995),(782,7969961829223346929810),(783,436897547735777312),(784,544998784078938174),(785,409872651034017818),(786,4243233078742872473638),(787,53332421509152),(788,4169401058206027333664),(790,14351864145614343323654),(791,1035945575932575878),(792,14499438098204019736582),(793,14647012050793696149510),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,136905372336303),(798,3449143),(799,123314123386405015691821122),(800,3514655),(801,3547451),(802,436899747295903776),(803,16617317561419301641822431885672923142),(807,842259452384034912),(809,3514649),(810,3547417),(811,188030850195478),(812,648584874647511056),(813,32342566113845914806902846),(814,3383583),(817,3579078226248416337942),(818,136349106503713),(819,34758904975928345489522710),(820,14499591248083033849922),(821,4169401053257083912221),(822,14430003350),(823,106696891032379381192032336),(824,3350823),(825,3186987),(828,1823994136123162642),(829,3481903),(830,3547439),(832,14462468055461750177808),(833,136354810732659),(834,3186995),(835,284755528881373903497283764246),(837,1040455773166624934),(838,963203791195364248659031146513),(839,11437229051170372501531),(840,1080930438875078768),(842,3547447),(843,11585073225236054728730),(844,3416379),(845,125356943507627),(846,522480784197009458),(847,517946946456313882),(848,1711434386572542012),(849,80273610948709),(850,3187015),(851,436893148481060893),(852,3219787),(853,9150395803062139527283),(854,8412557568608946045081),(855,1035908187906162790),(856,15052993570294320398402),(857,1896078669001449510),(859,15052930516600733884422),(860,3187019),(861,1080944184179867760),(863,247718872374001686),(864,3514703),(865,63778922922046),(868,8744783628215493673154),(869,4243233078743140909098),(870,1396146124410445865),(871,3514711),(872,564565645204083058395279679624),(873,1292583126337929242),(874,1711427238203187229),(875,15705333947),(876,3514715),(878,702641815480746012),(880,86447346507247450219020379),(881,11812593707),(882,104580127140965141401460814),(883,3023201),(884,279249568330498086),(886,1053922586415644778),(889,3579078220201102409754),(890,1396179110363324454),(891,3449191),(892,1558296054712647739),(893,871584749101432061770966245408),(896,125906296438807),(897,3416427),(898,3481963),(899,50031738748950),(900,1711431636585504828),(901,15705358563),(903,508965587134169136),(904,3394610782212584636438),(905,1026938926433222791),(906,1026940026482221263),(907,13577312604388663763017),(908,3383667),(909,3416435),(910,3449203),(912,8486322008206566809616),(913,1288077325875019802),(915,10201727009),(917,127008023109834),(918,6641602578040591876129),(920,3394610777814538125334),(921,436899197540089888),(923,299615645683329272013247643682),(924,113261911916591),(926,14351864159359312551942),(928,132505044336785),(929,396364600662540310),(930,20106885878558996460207921833785753618),(931,414381199000584218),(932,1117005965138223182),(933,436899197540089881),(934,12986944727088460570656),(936,10470162465),(938,436899197003218976),(939,15089733922307694616582),(953,4243165518152533000218),(957,1053941280395296874),(958,65892212967523437745799190),(961,134704335847539),(962,1482928),(964,481939041164967978),(972,517946396431958042),(975,12987016787981905813536),(976,14942272563557865635867),(979,3800425643785434152982),(980,12987052816778924843040),(982,16174686241),(985,481917599077490714),(986,1562782060006227994),(990,819738701508100146),(992,100065222451254),(993,126456052375686),(995,819735405792378934),(997,837749804301860922),(999,1666398390298886226),(1001,927821796849270862),(1002,6715299442754356248602),(1003,117269494288329120636485649),(1005,981864992377716826),(1007,80273610948704),(1008,113261912653878),(1009,72846451628423431014703272),(1011,125355869544583),(1013,132502896590993),(1015,129205099249722),(1016,911196413097220790224933363760),(1018,481918149437284378),(1019,109416642166234889975349290),(1021,1035927981598785670),(1023,13087653967),(1024,32039412254177977467813894),(1026,109413152407687),(1027,11678122080),(1028,1053944579131490442),(1029,132502896558225),(1030,7600900817820719300686),(1031,968391028141899890),(1032,1855545176065015888),(1034,1053928631581810721),(1039,103371201177185291808202822),(1047,517948045967941654),(1052,837753100084658209),(1060,4243237584543737692202),(1068,128107534688406),(1069,118211393167510),(1070,70730646877534465519370282),(1071,69521277926230652866912298),(1077,136904701403248),(1078,1117012560395837527),(1079,11437774055449324642359),(1081,262473514573408822846990909467),(1082,1080983769819512859),(1086,927840490828922958),(1090,8892384612296391229579),(1093,14351904695604249509894),(1094,8412670174545300701329),(1136,8892357580805304344770),(1137,1026942225639678146),(1138,13893189713),(1139,13893189833),(1142,1117019159009239136),(1143,1117019161626460249),(1144,1117024659184681049),(1145,113813212446865),(1146,3449209),(1147,36574249208843640758485018),(1148,102261024579611),(1150,66528171720766),(1151,8412692696941886718105),(1154,13872496542763753201752),(1155,1035947773545725979),(1156,13577312604388730871887),(1158,11611119761),(1161,8296332496021207130562548075782162),(1163,1035927976296177703),(1164,8855473062466563088465),(1166,3481959),(1168,1504253408134668358),(1171,846849518089030855946956030024),(1172,74962256293719262832951494),(1174,508965588744929342),(1176,13893214406),(1177,851280396406726710),(1178,12483674158),(1180,3547423),(1181,6936818031166705787020),(1182,11142297321521979711530),(1183,13893156945),(1184,544998783004950588),(1185,4464548963385447268384),(1186,13208805619304965660710),(1187,1116996623987441784),(1188,508965588342104106),(1189,1035947225669755014),(1190,13651113095330943262770),(1191,7637848342013284106256),(1192,4161151015),(1194,102266796662930),(1196,6937153602761000305435512970862614),(1197,13577348635934796931113),(1198,118211527385238),(1199,132502896615594),(1200,70730646913613844503167147),(1201,1049465169229701254),(1204,36574249231379233027620896),(1205,963850593868234838),(1206,3514721),(1209,2842939),(1210,103367400792108542871592982),(1211,1585320401054203933),(1212,1040449725382910154),(1213,1974335),(1214,3449175),(1215,2547999),(1216,792717657191358604),(1217,96768768712843),(1220,1117010367546597430),(1221,3416445),(1222,14315123807345938333762),(1223,12215238719),(1224,436897546527571997),(1225,12618036865013211848759),(1226,3416411),(1228,118211460325577),(1229,108203104070562660382826534),(1230,4169446099150103363632),(1235,132504977023038),(1236,126454038577185),(1237,126455179427873),(1238,1085496168627699919),(1239,13208413754460270542886),(1240,11677589566),(1241,13825605679),(1242,125356943433881),(1243,981868288160776225),(1244,13826023471),(1246,1121521663353413804),(1248,1035930179346415643),(1249,14631010397),(1250,131955691233424),(1251,120410483581133),(1252,136351657074840),(1253,132502963200105),(1254,118211460325511),(1255,8080646800016091431062),(1256,8486484158686758821927),(1257,11677450257),(1259,1433773),(1260,131955220938833),(1261,8523382168583667310797),(1262,8117274542246028517515),(1263,2170465435547780508135207559380998),(1265,1693419988130209817),(1266,123314123386405014953541657),(1267,114363102060679),(1268,1666398390298755122),(1270,1288079525166710806),(1271,16617317561419301641935026824428068870),(1273,13208332681418425950255),(1276,129206509420683),(1277,129207314800838),(1278,16175112367),(1279,163425616307353245215308726278),(1280,129205167063215),(1281,4464548965035184619582),(1283,13651108582383788974135),(1285,68916704763853643288092819),(1287,14020070494803673833564),(1288,9664462895),(1290,12685009069),(1292,1693419988130340967),(1293,8412526042313250930856),(1296,127005338452103),(1298,1711429987989159996),(1299,1657386792460615728),(1300,936845489785151623),(1301,11543978038),(1302,69823878784447326914625681),(1303,96768768565387),(1304,118761685573767),(1305,113262181335184),(1307,837768498281513018),(1308,1693419988063019033),(1309,56826413423925238221193362),(1310,1040455772025577647),(1311,8634058125025498710151),(1313,986406529787338887),(1314,12765664862997775466522),(1315,779209057533853835),(1317,1085496168627437740),(1319,100065222246447),(1320,100067236249654),(1321,9150638968851158327395),(1323,107212048482320),(1324,10551929457416452915225),(1325,7969898747490334834823),(1327,1053962721006289067),(1328,12765664863547799822362),(1329,1085496168627699916),(1330,436899197137535038),(1331,1932092074401251350),(1332,1630365194696540234),(1333,63),(1335,1121528813870252208),(1336,1558298803491651610),(1337,12987016787981905428497),(1338,1433769),(1340,981884784526180375),(1341,1040449725517127830),(1346,109960827576454),(1347,262466865186225991416331452422),(1348,119859250954267),(1349,981897974974750798),(1351,1080977166776803345),(1353,12147884065),(1354,1035927976699158551),(1355,1753174),(1356,8855274878243026100282),(1357,11342577697),(1361,13893156939),(1362,981886985562406939),(1364,118761685926023),(1365,113813010128967),(1366,8634112156672665083962),(1367,8634112154473641828406),(1369,91277847448039477437923375),(1370,136128400686889749762659555718424179056646),(1372,13892198475),(1373,1558295504352788539),(1374,12765664862997775466555),(1375,959382729375531144),(1376,224308023312483),(1377,1666395090622799925),(1378,1859771),(1382,119857237205085),(1383,13577312603838975057999),(1392,1040450275608510671),(1396,1058448728514551943),(1398,12175256455500821782571),(1401,499761),(1406,8892357580805304238225),(1408,1630361895557636173),(1409,1044962122311327951),(1414,13355929156955920621615),(1415,16174768301),(1416,2068998919981883390543564107759622),(1421,3039579),(1423,1540145),(1428,1693419988130340905),(1431,13208918209852317950050),(1432,193138595101796551330933850118),(1433,136349643120727),(1434,13208386729564038815782),(1437,128106460790951),(1438,136353804386393),(1439,16174776465),(1440,981888633891168346),(1445,132506722107537),(1448,1040450275608019079),(1449,981863890114289680),(1453,15637799081),(1455,1053962173465305226),(1457,896308694488260742),(1458,8855364996965891448886),(1460,1491007),(1464,118761684885527),(1465,8412710713539151020189),(1467,936852638154465425),(1468,66499000730108219589451930),(1470,8560329705972183711912),(1472,11812593703),(1474,9187505488733838868674),(1475,16175112368),(1476,9187505488733100589209),(1477,579425459663930110100766802054),(1480,14020034461607131578397),(1484,125356406612143),(1486,1116991675178483832),(1490,13355924648408021327914),(1491,132506923262127),(1492,132503701938349),(1498,124806650757288),(1504,1116992770998689846),(1506,123615100178949695544115210),(1507,12550799517),(1509,1085481873164337325),(1511,127005338452137),(1514,1026919682631098536),(1515,8486430115490425069607),(1517,75264524642109965081100456),(1522,8486322025807343845510),(1523,117659959230487),(1524,8633913996085943459883),(1526,98967590600800),(1529,8486186851289478258711),(1530,9663946777),(1533,1035926881885814886),(1535,128652524994607),(1536,119856431841327),(1538,136349106503727),(1539,132506722099345),(1542,13825212463),(1544,16711983320),(1546,12617900177),(1547,12617883793),(1551,14942313113000029519938),(1552,15052993577442286829634),(1557,132505043869801),(1560,12470512453119216607250),(1567,128656685744175),(1571,96768768688167),(1574,131951059927087),(1575,85771571027996),(1576,9187527987483609186358),(1582,1080983767806246939),(1583,113262180384815),(1587,981902378725490711),(1590,119859250946183),(1594,1080992567254687822),(1596,1080962878159519856),(1597,594245071879327059109264850984),(1598,1085496168627544240),(1599,1053962166686457949),(1600,1026919682966642856),(1601,837755299107913761),(1602,108203104088588605979025455),(1603,131955220676655),(1614,12550774929),(1617,981883686357368922),(1618,6641625096038661234721),(1619,85772108308513),(1622,1117012566838542363),(1625,810742502202146832),(1627,1116978477548707933),(1636,126457662455855),(1637,86446239810705904330080278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577395 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aba0d2c5371669 0x321440b41e184b6 0x20da0f2c8451086 0x79e423883d0c52) (w 0x1ee2101c6291039 0x96c3d943b982a6 0x125e47e88308883 0x149e4188b690a85)) (q (w 0x8e22a8c6291059 0x2f9c3d342398996 0x54c4c845559052 0x2da43d184731046) (w 0x51c4be85f28adf 0x16460258a448ae3 0xd2c2fc862d022a 0x37407089430c8a))) (q (q (w 0xa5c2ff86d90ae2 0x1b6440f82af1062 0x209403d85ff0d9e 0x208c23988190f8a) (w 0x12e441142979042 0x2f0426f85808b27 0xb7c59f882d0b26 0x15bc23981590eb2)) (q (w 0x1ccc41882a11046 0xa5c24a853f0e4a 0x2084150882308e6 0xa5c3a5877e852f) (w 0x208c23986051042 0xabc3bf42978542 0x137e2a188308543 0x208a2a1c1591045)))) (q (q (q (w 0x1fe22c9c7a302a6 0x243451545a38e72 0x150c3ac45938b26 0x55c41145438b26) (w 0x25222a1c5430efe 0xa4c5f3459397d2 0x24743044607819e 0x1c7e084869e8c57)) (q (w 0x1842102c20516ed 0x8c145472981c6 0x4c3684023851a 0xa9c155800c8da3) (w 0x1f7c0a986dc8e77 0x1f7c0ac80148dbb 0x1d8e23c80a2802b 0xbe40df82830019))) (q (q (w 0x3c00986dc8507 0x54c44d47f38012 0x51418d47af8f5e 0x18145f448038292) (w 0x20a41e7836b0d96 0x125a365c6011056 0xd0c4168473099a 0x204e1ea861e892f)) (q (w 0x150c30084970d96 0x1b2e108882308e6 0x208c23985431025 0x296415b86129027) (w 0xdac53485670b6a 0x249c3e3811f0962 0x204c2bd85190646 0x20ac2ff86cf0c82))))) (q (q (q (q (w 0x1a942fd87030c02 0xe7426183e5131a 0x1ec40c88250c3e 0x3bc5c4877f170a) (w 0xc7421e8605102e 0x12cc2b7881b104e 0x150c23988230c8a 0xdea21ec3bd14d6)) (q (w 0x2abc424856303aa 0x181440b843d1052 0x1804415857b093e 0x263435c85fb0e06) (w 0x19141ce84c307ca 0x29ac23985430c3e 0x20644128823077a 0x21245768562887b))) (q (q (w 0x20ac5358829155e 0x263441686b90af6 0xc5c1a485e10916 0x207440d8819104a) (w 0xe22245c3431056 0x298c2a48c51155e 0x1804245843d105a 0x187c1ce8813103a)) (q (w 0x17ec38185f30dee 0x1ccc41086450986 0xe262a184731046 0x10f6239855500f5) (w 0x204c21e824f14dd 0x206c4138b89170a 0xf743ac83db105a 0x11cc2a1861f0712)))) (q (q (q (w 0x101c49343899046 0x20c45e08504887b 0x155653587328917 0x208c2a184731042) (w 0xe261c485268b6b 0xe241778605102d 0xbd426f43898b6a 0x271c10142f58ff2)) (q (w 0xf5439988210712 0x208c23985430c3e 0x180424b8aae8407 0x11cc41187331042) (w 0x20a226fc2030a86 0x17a44158497077e 0x17cc38e86f705ea 0x1bfc26f85fb0e06))) (q (q (w 0xf6418686c5183e 0x1fe410186cb103a 0x209430f87331042 0x150c23986450986) (w 0x20641c483951046 0xe1c2c583ba85eb 0xf743ac806d05ea 0x80c41686cb103a)) (q (w 0x187c41084b307aa 0x150c23987330c8a 0x1fe41c488230ade 0x9041d84203931e) (w 0xf6c1ee882d0eb2 0x48c3e342f5903a 0x2645148387823e 0xf7441687590482)))))) (q (q (q (q (q (w 0xf5432284b30c52 0x26623985430c3e 0x15bc04c89c71039 0xc6418a849b0406) (w 0x150c30f83d50712 0x266411847314d6 0x3744c6888b1489 0x12d408b834b004a)) (q (w 0x264410881f0ae2 0x17ec30f897d132a 0x11cc03d86450be6 0x150c40c87c5104a) (w 0x29ac1c483951046 0x20aa012c297102e 0x12a41c185b90f12 0x12c3ac881d0582))) (q (q (w 0x45c039807f0092 0x2662fd89950d32 0x18b406b87d71661 0x34c06880990c72) (w 0x191430f8707096a 0x150c40c87c5104a 0x205c01284950efe 0xe241088a6b052e)) (q (w 0x26610184731046 0x34e1ea89db05e9 0x207403f863909c9 0x53400b8a4301a2) (w 0x1f144128107070e 0x1dfc1c4856f1032 0x2644108025092a 0x1b7c41184730a86)))) (q (q (q (w 0x29ac2ff86410a7e 0x884014809285eb 0x1804120858f03d2 0x18a43ac882d00da) (w 0xc521881d02be 0x1dfc18c83151036 0xa62a1861f07aa 0x24e11d824117c9)) (q (w 0x18a440e838111e5 0x24e2a18093105a 0x20741c08b790795 0xa4049875907ba) (w 0x187c1ea80d305ea 0x125404c882109a2 0x15bc2a18473004a 0x29ac10183891046))) (q (q (w 0x208a012c527052e 0xa62a1881d0aa2 0x17ca049c7331045 0xf0c30f40998e3a) (w 0x57e53385fe81a7 0x2122101c2531449 0x2acc04d42218af6 0xbe46598229182a)) (q (w 0x210441384f107d2 0x2e433e853f0dbe 0x227c25c8203059a 0x22fc15182eb0462) (w 0x61c0c281810aea 0x232c58f85728477 0x1c3411d84731822 0x80c166857b0a7e))))) (q (q (q (q (w 0xbac118889f0972 0x6042ba88bf0546 0x204211dc187030a 0x2df460a876b07d2) (w 0x80c166823b1176 0x14fc25c85130a22 0x15d445f8231113e 0x6140c082a305d6)) (q (w 0x2acc5fd423b830e 0x8a411f809b16fa 0x19f411d88c3170e 0x209c28985110172) (w 0xa8c0c282eb1082 0x15d445f8181030e 0x151415787008477 0x8ec05c8695104e))) (q (q (w 0x60442082a305d6 0x2862120c187030a 0x2fec12088cb0d06 0x144437a818b0a5e) (w 0x111439288270a26 0x2e434a823b1082 0x61c151818505d6 0x64c37a423b8302)) (q (w 0x93c2b5809a8483 0x8ec4618b8713fa 0x6140c082a305d6 0x1eb43aa423b830e) (w 0x144c2d48b8707aa 0x181444f8a6b0a2a 0x1d2c3c842538476 0x1aac60882af08e6)))) (q (q (q (w 0x12e412988c30832 0x180c44f88bf14d6 0x60411d86050812 0x6064568187030a) (w 0x87a0c2c5b109e9 0x61e0c0844d07e2 0x1b4a11dc3ed0799 0x4e2129c9ed022e)) (q (w 0x20f209cc05700b6 0x8ea129c89b04a6 0x313404d423b8302 0x3cc0178268852f) (w 0xe4a134c2a3016e 0xbc00183d30aea 0xc6421482a301e6 0x9a605b82690846))) (q (q (w 0xbae3b38b5309e9 0xf4c1ea836b0309 0x2232017c02f13ce 0x9a420b8467060e) (w 0x10243e541858302 0xe343ed80150e0e 0x2dc06780e907a6 0xbd60c2826908ce)) (q (w 0x3004017c4b9005d 0x29ac04d87271422 0xbd4078818507fe 0x263218ac0b70546) (w 0x1f6444e883b0d1a 0x190425c84c710aa 0x17fc30f843316a6 0x33c535826709aa))))))) (q (q (q (q (q (q (w 0xd241ea81850e4e 0x105c2338931063a 0x2ba413489cd060e 0xa8c17a80f1062a) (w 0x1f2a0c2c181016e 0x1f6c25c87110c06 0xffc06780e90fbe 0x20ea133c269016e)) (q (w 0x1f6444e878b13de 0x187c01784c710aa 0x33c535861109aa 0x180c0678253002e) (w 0xf4c1b589cd07aa 0xa8c13380f108ce 0xbe1ff8269016e 0x96c37c82cd0f69))) (q (q (w 0x180c3e5812d022e 0x1f7c3ed86dd0972 0x150c22183ff01d2 0x119c2f7843f005e) (w 0xa8c134818508c6 0xdac5324253816e 0x94c1e98a6b136e 0xffc1348467005e)) (q (w 0x4ec083862284cf 0x25cc25442f585be 0x20f416681170d2e 0x226c0ad82f5025a) (w 0x94c1e9836b04ce 0xffc535802f0a86 0x10fc22182a3016e 0x118c23381850bde)))) (q (q (q (w 0x9a423389f904d2 0xbe134846713f6 0x12b4134846707a5 0x94e23381cc830b) (w 0x1fea133caa30945 0x4e41e942f580ba 0x119c28d85ee862b 0xbc0c2826908c6)) (q (w 0x1ebc4e182668693 0x29ac2ff86d9062a 0x270c49f877c84cf 0xd24133831514d6) (w 0x33c2f78443087e 0x614233846307fe 0xc56204826784d2 0x190403482f50135))) (q (q (w 0xbd60018a6b0bfe 0x165c1b2840d1605 0xc1c1f682f50a32 0xc541e88181082e) (w 0x99c0178185019e 0xbd6151826908ce 0x1da43a981ff0edd 0x313403b875b0eba)) (q (w 0x88c0638b98862b 0x6041e9805d0272 0x17418a809a80bb 0x29ac1f6805d8ea2) (w 0x105c0c3802f030a 0xc1c134846704ce 0x150c05b800301e2 0x31e0c082a305ea))))) (q (q (q (q (w 0xc7202eca6b00b9 0x8ec1c280570076 0xbc0c280c700ba 0x119c1338417030e) (w 0xc078830704d2 0xa8c17a8543016e 0xe14269403b8302 0x105c0c2803b07a6)) (q (w 0x1024134846704ce 0xbc129403b84ce 0xbe134803b030a 0xee21184250461) (w 0x17651386e70aed 0x17205bc66f09e9 0xa9c006405d87d2 0x542063c181121a))) (q (q (w 0x4e60c082df136a 0x2b843fd81dd0e75 0x60401780030546 0x119424780f482a3) (w 0x5460a880f58302 0x3bc199849308d1 0xc6a0c2c181001e 0x20a44508843022e)) (q (w 0x211c4d7884a830f 0x64c148825b055e 0x208438388168477 0x18f40c3823b0a86) (w 0x61e15185f30dee 0x90c0a0824507f9 0xbe407d873b040e 0x1c2c193423b8302)))) (q (q (q (w 0xa8c4aa81870aea 0x94e173873a830f 0xa8c00180f10476 0x112c048423b8302) (w 0xc7c1998187063a 0x29ac151813908d2 0x3c067818115c2 0x15c1c2805b030a)) (q (w 0x29ac07881510136 0xc079802f0476 0x94c09b40918546 0x244226831d0192) (w 0x8ec02d838500ae 0xc07980f1001e 0x3cc07a81810546 0x15e151800301e2))) (q (q (w 0x1cea02dc18107f1 0xa8c00180f1148e 0xc07880fb0302 0x60412940918546) (w 0x88c11a873a81eb 0x16402b8a330302 0xc07880910242 0x3c415580c70546)) (q (w 0x26c202bc2a30006 0x286a048c7d312f6 0x242063c1810a82 0xa9c063805701d2) (w 0x1f9c19889b28123 0x31c04d809101e6 0xa9c07e897b0546 0x2464bd89a70302)))))) (q (q (q (q (q (w 0x93c122852b0135 0x83207ec97b047e 0x3cc3458bfb0326 0x1c515805f176a) (w 0x60415380cf0546 0x3f4063809b093a 0x2464bd82a70122 0xc7204dc2451795)) (q (w 0x60447f40f38302 0x4e60c08a0a81fb 0x420a8c1811251 0x60400640118302) (w 0x1e0c08006801b 0x238a0c2c1811709 0x6045b941878302 0x8ee0c08712841b))) (q (q (w 0x5ba129c1810839 0x60438a416f8302 0x9a60c088e084cf 0x286a17ac1810751) (w 0x6045cc43158302 0x4ae0c0812a863b 0x87a199c18117a9 0x6043f1421f8302)) (q (w 0xd960c08afc8693 0x1a6a1c2c1811379 0x60464043898302 0xe4e0c083ec871b) (w 0x69a02fc18100bd 0x6044da41a78302 0xec60c086c88753 0x28b21ddc1810fcd)))) (q (q (q (w 0x60401643bf8302 0xf0e0c086ac805b 0x85a1e5c1810b0d 0x6042e142178302) (w 0x3be0c080ee879b 0x1cea1f6c1810da1 0x60414143f18302 0x1e1453a83148303)) (q (w 0x20f408487d48507 0x2cc17c87b105ba 0xab45f682350a82 0xfe615182a9055e) (w 0xfe2206c71f1079 0xfe6151882305e6 0x8a42b9819b115d 0x13e43c288b71166))) (q (q (w 0x135c11381c70aca 0x1c34381828f0316 0x17cc29f85fb0c7a 0xbcc153878d01aa) (w 0xfe415188b11046 0xfe64eb8bec8337 0xfe20cdca750336 0x66c11f878514ea)) (q (w 0x3dc55a80f88337 0x11844a543f9873a 0x106636b802c882f 0x106442880e30cad) (w 0x8441438085109a 0xbfc18087ce8833 0x74420c8832883b 0xbf42ff87890d9e))))) (q (q (q (q (w 0x10662ae82f10602 0x1c942c685350391 0x10743fe8719047e 0x157420484190b9e) (w 0xd0c2088bda8393 0x157419c82870812 0x1e220e4c1c910e2 0xc0417e893503a2)) (q (w 0x1e22143c83305de 0xbbc18082fd0dc6 0x7244198287047e 0xa0e2a082828393) (w 0xa1e570802f0525 0xa9c0634293830a 0x281a20cc23f0556 0x219220ec2ff0602))) (q (q (w 0x2192211c1c90c06 0x2aea0e4c1c90aea 0x26217fc2ff05fa 0x72404cc41d05e6) (w 0x72421188328393 0x64c31585228393 0x1bdc5c08522883b 0xbcc18082fb0be6)) (q (w 0x108e11f81c910c2 0x108c3fe82f10839 0xc0417d81c910c2 0x18243828a688393) (w 0xcec498818485e3 0xbcc2ff42fb850e 0xbc61788864883b 0x21a418082fd0c06)))) (q (q (q (w 0x20ca211c2f30392 0x215204cc4230132 0x107436c82ff0462 0xbc404c86031066) (w 0x724434830105fa 0x61c4bc409985e6 0xa8c40c41c9850e 0x3445e240998132)) (q (w 0x16944d840d18132 0xbbc33342f18fa6 0xafe15f814c85df 0x1ea179c0ab08b5) (w 0xbf618f833b0bda 0x1ec17fc0cf04a5 0x2643d0814c8603 0x4440108b10883b))) (q (q (w 0x18440af8477008e 0x108e04c84070ae2 0x109606f8197051d 0x14f428e834d0b01) (w 0x2de2bd80b68853 0x2e221fca6b0bfd 0x29ac29f40b994d6 0x113623d84f68897)) (q (w 0x118626582d712d1 0x17e2231ca6b0c3d 0x19141ec807f0436 0xf6653580990c3e) (w 0x13a42fc834d0a2d 0x532232c09914d6 0x119e535828d12fe 0x1dc2234ca6b14c9)))))))) (q (q (q (q (q (q (q (w 0x8d414b449782b2 0xbe415582a718f2 0x19214bca6b05be 0x22ca24dc287092a) (w 0x172a254c7bb02a6 0x34c3a144ad94d6 0x29ac4d840d394d6 0x134e27d88d4896b)) (q (w 0x137e15582a718f1 0x1dca274ca6b0c89 0x29ac4e944f994d6 0x144e53587288a23) (w 0x55228aca6b0c21 0x29ac0a6865d0dbe 0x536535814c8a37 0xa3a146ca6b0519))) (q (q (w 0x29ac145428f94d6 0xa4653582908517 0x23f228ec09913bd 0x29ac273452794d6) (w 0x14ae53585f089cf 0x17ea297ca6b0be5 0x29ac304453f94d6 0x1596535860a8aa3)) (q (w 0x22b5c0990c65 0x26431b40018132 0x15ce04c86388adf 0x2632186c0990619) (w 0x26435845878132 0x163e04c86688b17 0x18c22d4c0990c59 0x26448945b18132)))) (q (q (q (w 0x10d604c84348b6b 0x1cda15aca6b0569 0x2643ab45c38132 0x17be04c89fe8b97) (w 0x18922f8ca6b1259 0x29ac26a45f394d6 0x137653584dc89ab 0x1b0a2e3c0990b8d)) (q (w 0x29ac4a045fb94d6 0x182604c8c208bff 0x10a305ca6b0e1d 0x26433c40438132) (w 0x86e04c821a8c23 0x1cf2309c0990c31 0x2640c646198132 0x187e53586e8831b))) (q (q (w 0x131226cca6b09b1 0x26408d44c58132 0x188e53586628237 0x254230ac0990c29) (w 0x29ac379462594d6 0x7ee04c81fa8c57 0x28a139ca6b04e5 0x29ac4c840a394d6)) (q (w 0x18a653586288c5b 0x1d1a2a5ca6b0a95 0x29ac0d8463194d6 0xfee53583fa8363) (w 0x27a319c09913c9 0x29ac310409f8132 0x18de53587a68c43 0x18fa190ca6b0641))))) (q (q (q (q (w 0x29ac3c446398132 0x4ce53581328c7f 0x1a9a1d9c0990765 0x29ac32d464594d6) (w 0x196e53587428caf 0x2cc222aca6b08a9 0x29ac34e46638132 0x158653585608ccf)) (q (w 0x1392334ca6b0f79 0x29ac05444e58132 0x143e535850e8153 0x35e04c8a6b01ad) (w 0x13f2337ca6b1405 0x26408c44fd94d6 0xd6e535835a8233 0x4322d9ca6b0b65))) (q (q (w 0x29ac335410d94d6 0x26453581fe8cd7 0x19e6535899c83ff 0x17e2136ca6b04d9) (w 0x26432345f98132 0x145e53585168c8f 0x183a2dfca6b0b7d 0xa12307c09914d6)) (q (w 0x26415d428594d6 0x8e653582388577 0x882341ca6b0ec5 0x29ac0af422194d6) (w 0x1a2e535882e82bf 0x79a2b8ca6b0ae1 0x29ac10141e794d6 0x1a3653588488407)))) (q (q (q (w 0x8a0d0ca6b0341 0x29ac014402394d6 0x26604c83f88053 0xafa178ca6b05e1) (w 0x29ac04942bf94d6 0xfe6535841c8127 0x109220eca6b0845 0x1a54147442394d6)) (q (w 0xa8c49944258172 0x15e00580568d37 0x31a158c2a30561 0x54c1d940c78556) (w 0x5ce2ca81728767 0x29ea0d8c2b30361 0x15ca195c2870656 0x18ba34ec01d01ba))) (q (q (w 0x6ba317c38b0006 0x1643fd417d82fa 0xa8c1c5872b0006 0x774300888480b3) (w 0xe2c39582a30ff6 0x8f41fe41dd8006 0x14ec0ce46a78716 0x23bc2cf85a10a72)) (q (w 0x135427b843311e2 0xa9c0cd82751526 0x10fc4b68229063a 0xe4c2ab844b0e1a) (w 0x1a9c2588415082e 0x239c1e9800303ba 0x8c430083cf07aa 0x3c1c580590e56)))))) (q (q (q (q (q (w 0x6763e1822480b3 0xe2c395800300b2 0x2a1455f40598546 0x14541f88be683bb) (w 0x8f411a831d1526 0x1641518107145e 0x1e1414182e8882f 0x12c2353c23d182a)) (q (w 0x2c4e283fd0076 0x105c02c838b079e 0x8f44c186a680b3 0x292a02cc60500b2) (w 0x8fc11289831676 0x18041e982a300b2 0x38c0af40598716 0x1dc32c877487fb))) (q (q (w 0x199c0f08aac882f 0x155c38e84170b76 0x105413382690a5e 0x180402c81a90e56) (w 0xe2c47383cf0c0a 0xffc00782a30462 0x57c0ee8be683c3 0x78401d807b07fe)) (q (w 0xc7c0058003005e 0xa8c1c588e707a6 0x1d4426a8a10805f 0xbc25880ef0966) (w 0xf3c1ea80590352 0xbe007838b11ce 0x135c3d886d51079 0x12a440883b88077)))) (q (q (q (w 0x112c39a803b09aa 0x3bc25983cf07aa 0xbdc1c586050962 0xee0078601005e) (w 0x105403d80e308bd 0xf4c1e7831f0726 0xe2c2a1843f0d9e 0xffc007802f0546)) (q (w 0xabc65b40ef8076 0x208a0eec4d50b7e 0x2f9c4ee81dd01c6 0x1054367807b08be) (w 0xf541c9843f0886 0xe2c1e983cf063e 0xffc007802f0546 0xec07784ab0076))) (q (q (w 0x4f2017c38b11ce 0x17cc3b6403b81ea 0x8c403b876f0e42 0xe2c17b83d3063e) (w 0x1640d486010546 0x1dbc220875a81df 0x3d60d4807714a2 0x18fc35e857d06f5)) (q (w 0x2fa440b8573161a 0x1f14557882b105a 0x14fc38180e301ba 0x48c08382ec827b) (w 0xbc09480b90c86 0x1640d486010546 0x14e435b85f283bb 0x1f240f281930ae6))))) (q (q (q (q (w 0x78622088471086 0x78446682411089 0x7409e81dd01b6 0x14bc28a86950dee) (w 0x127c1de82310172 0x1640d481070082 0xbc094860101de 0x974148413d8546)) (q (w 0x2114040819303c2 0x2e434a831b1086 0x11440a4852f0dee 0x4f42a182310c5e) (w 0x1041de860101de 0x41c02c81a90546 0x20f2077c02f0252 0x41c18d87a502a6))) (q (q (w 0x1640d481230252 0x1cac03d854301c6 0xa8c017838b01de 0xb5c152413d8462) (w 0x6a45f487a3102e 0x48c08380590a26 0x1cac03d813d0252 0xa8c017838b01de)) (q (w 0x1fc2b9402f8c02 0x9742d4858680b3 0x83a077c28d0b8a 0x157c4d7413d8a7a) (w 0x7cc2f741dd8146 0x7861b98ba50ac6 0x7ce59a891d0aa1 0x841a5839d0155)))) (q (q (q (w 0x1c8c22684e9008e 0x190422586df02ae 0x10fc36780d908b6 0x3661298a968157) (w 0xd5400c84b7013d 0x3e407b84f309ee 0x11c349865312da 0x3540ab828d08ce)) (q (w 0x6408a8098813f 0x3e40a684f309ee 0x55c329864112da 0x16dc2f5401981aa) (w 0xc341328115096e 0x192c32686850b52 0x6c050843b017e 0x55c07c80f706b2))) (q (q (w 0x3bc0fd401b84f2 0x45400f84b706a6 0x1bac0a684f309ee 0x6c32886550cba) (w 0x278c2b6828f04f2 0x27c00c872f0d26 0x66244815701aa 0xd1200dc7850ba1)) (q (w 0x266393849d0556 0xa9c2a082ab1965 0x2860f185e2813f 0x179c435857b0265) (w 0x11413787d3064e 0x7a437687db0306 0x5c40e385750462 0x3be0b68313060e))))))) (q (q (q (q (q (q (w 0x33c071866d152d 0x96c297863d0522 0xc0c299818b0f96 0x206a07cc17102da) (w 0x3e60b680f90546 0x3bc51e857503d5 0x5b4181817101f2 0x2141e9884e81df)) (q (w 0xc0c51e81a9060a 0x3ba07cc16d02e2 0x33c14841338c0a 0x25ac31e85b90cda) (w 0xc842b2852f0c7e 0x1143e983730812 0x28429986ed0316 0x5b41818171038e))) (q (q (w 0x12e407c87c701de 0x28609987db0fbe 0x5b402287ff0fa5 0x5b4022884e81df) (w 0x51c27584f881f3 0xdd2099c149028a 0xb3c273847708ea 0x1b3c19282b5080e)) (q (w 0x20220a3c43f0db2 0x6720bec1e902fa 0x3bc05082a3047a 0x3e40b680790ebe) (w 0x20c08885a88143 0x3be03f80d10a2a 0x841a685a90bf1 0x1fc08884a1078e)))) (q (q (q (w 0x3962d880e481f3 0x13a20b6c4b90c41 0x161a0cec58708fe 0x1fc10d83d908fe) (w 0x8f411a834483d3 0x23da0f5c2ab05f2 0x285418a41fb84b6 0x906244852a841f)) (q (w 0x99615188030a85 0x1c9c11e82ad0035 0x55c15485848037 0x9be6538727121a) (w 0x18c2146c2a31391 0xc2c0a289050862 0x13b41ed83e10042 0x152c290813d09de))) (q (q (w 0x112c39281930a6e 0x1e0209ec52f0dee 0x10240ab87270a06 0x96c25c88f6854b) (w 0xb3416f8781022e 0x1e2c3cd82a505f2 0x92415185430bfa 0x329c137828d0ba2)) (q (w 0x1e12146c72702ae 0x1c9c13281a9047a 0x1e5a15ac28d054a 0xad441c83c50c1e) (w 0x1e6c152828d04ea 0x1de43938ca704de 0x130427e426f82ae 0x66a146c5e90bfe))))) (q (q (q (q (w 0x280441e868b0aea 0x1c9c0cd823d01aa 0x9bc3c682a30a86 0x9bc48683ae854b) (w 0x7fc63e88b2856b 0xab415882df107a 0x22ac3ee81a9038a 0xa8c2a188b102fe)) (q (w 0x5fe15a82a504de 0x109216bc61102e9 0xa8c3458501122e 0xbb45e3883c85db) (w 0xad40bf81c50372 0x1e34151854301aa 0x5fe15281a904de 0xb940318181026d))) (q (q (w 0x180c0fe82ca80c7 0x24ec135808d0116 0x193c03187df018a 0x90c1248bed05ca) (w 0xd9c30d855a80c7 0x62c48b83410a62 0x181405c8695051e 0x10243c680d50546)) (q (w 0x93c5f682a900c6 0x18e12182490352 0x22ac3ee81ff1161 0x1a2c2ba883d1166) (w 0x93c06a8063107a 0x1e34151854302fe 0x56c15281a904de 0x16c435a40638e4e)))) (q (q (q (w 0x23627e87ba8117 0x622062c31b18bd 0x18a0bfc2a7121a 0x257409741818556) (w 0x25c1f883bb00da 0x3fc07d8331011e 0x1ac058812d0192 0x2d041538ca300d7)) (q (w 0x2fb4173806a80db 0x5fc03684b9054e 0x1ae259818100c6 0x13ac15785271739) (w 0xb941738bed0462 0x604031806b05f2 0x50c34a854480d7 0x2e7435088f70e7e))) (q (q (w 0x28dc118825b055e 0x18c16682e505ce 0x1ac0c082a30a86 0x7ec2ba406d85f2) (w 0x2e7463c82030dda 0x45c00382af0122 0x7440d4408f946e 0x1a5c2ba86a70ef6)) (q (w 0x1be404a86db0c86 0xc9a048ca37022e 0x12542238b9d0bfe 0x23c04883ff08da) (w 0xf345a0827f176a 0xb3417282e700b6 0x150c035806d05f2 0x2f1c0c080630546)))))) (q (q (q (q (q (w 0x4f414a8bfa80b7 0x328c5f68b9d0d46 0x2ed4006800700be 0x8a415185430992) (w 0x8f40d48243049e 0x60422882a70c0a 0x1ae03182af00b6 0x474008826b0785)) (q (w 0x90c0c0806300d6 0x7fc3bd406b80b6 0x340b086a30aea 0x132413280070022) (w 0x18c03582a7146e 0x90c0c082a30a86 0x16e02d823d0352 0x1ae1b4815317d9))) (q (q (w 0x1b629381bb0a89 0xa3a047c2d90bfd 0x64c0ee8091819e 0xaac60b806a812b) (w 0x1aa058c05b00c6 0x22c207dc05b0302 0x10343d840ff8772 0x320c0a2869e825b)) (q (w 0xa8c2a182cd025a 0x2c407d805b05ba 0x66c0ef82e881f7 0x15d4458412d847a) (w 0x1f74151854303fe 0x4b40d4883d1156 0x4b602d80b101f6 0x270a097c2ab00d5)))) (q (q (q (w 0x4b4459413d8462 0x3fc09e8202825b 0x54c3dd82cd0aea 0x3ec058805b025a) (w 0x3fc16e812e81ff 0x3fe058805b00c6 0x8141b28981101d 0x3fc12780fb0fe6)) (q (w 0x16c058820b00c6 0xa9c02d8063025e 0xa9c031405b80c6 0x3c00980148163) (w 0x5643b740fb8012 0x39c02b801481ff 0x4b602d875100c6 0x1d4417382ab0e59))) (q (q (w 0x31b41038bc6825f 0x2d8c09c413d8776 0xaac008806f07da 0x14c09e80150176) (w 0x1d44031813b0282 0xf32029c0b100b6 0x16c3a880530556 0xfc400a40bb80c6)) (q (w 0x14c17383bb0176 0x14e031805b0ea2 0x1d44091811f0029 0x16c09780628177) (w 0x273c07941238162 0x3f408280370056 0x2ec07483bb00de 0x14c091813b0282))))) (q (q (q (q (w 0x16c07d875100c6 0x124c0748a5a8057 0x541d083f0806f 0xd84235841f05f2) (w 0x4b405d8105025e 0x18c1068493006e 0x2c402d80fb0ea2 0xd8423740378056)) (q (w 0xaac01e40538926 0x4b402d806300a6 0x2c409782f8807b 0x2fb2029c06300b6) (w 0x1be3a882450132 0x99445789790071 0x8d441e80a30352 0xdc5f6864f1166))) (q (q (w 0x124c17a818708e6 0xedc09b82af0cca 0xac07d810501fa 0x14c037812f0ea2) (w 0x18c096803d0556 0x13c205dc05b0162 0x112c05186df1232 0xe2051c4b30392)) (q (w 0x2ec24b80a30a4e 0xbd4332805300de 0xaac15784730926 0x18c096803d020a) (w 0xac058805b01f6 0x182c07f403d806e 0x2732029c9d90c06 0x3a419e846f030e)))) (q (q (q (w 0x188430184d68147 0x1994051803900a6 0x4dc63682af052e 0x12cc1148207048a) (w 0xac1dd82e7006e 0xf402d875101f6 0xeec17382f900c6 0x16c0318751007a)) (q (w 0xde125806e8057 0x1e003800d0029 0xdc0638099100d 0x2c402d875100c6) (w 0x5619b80f2801b 0x4b201cc2af00c5 0x253a01ec06301d2 0x1bdc04a89b302b2))) (q (q (w 0x114405c852f0d2a 0x150c23784970cca 0x40c01e80390546 0x1c2a081a9001a) (w 0x18c01580c10556 0x3602d87510162 0x343b385410a21 0x2c406082ab000e)) (q (w 0x18c015805b0ea2 0x129458d89e8801b 0x89c0df838c8057 0x47c2584039844a) (w 0x1fac0d4403d883e 0x16e2e6840280a7 0x18e237826708e1 0x18c2037c8150771))))))))) (q (q (q (q (q (q (q (q (w 0x1bb204ac51516e2 0x11b455480e700ae 0x14fc38d85e50133 0xa8c415884504b6) (w 0x19dc36681d88147 0xb4c10d856f0c6a 0x1e6434f82570092 0x149408480df01b6)) (q (w 0x28c3dc40b184b6 0x22f43f488450162 0x1a5449c82a31056 0xabc46c80b90c86) (w 0x13c3cf837c8147 0x11fc1cf81f90b8e 0x169c2348095090a 0x173c2aa862709b2))) (q (q (w 0xffc30288a318fe 0x236403788bd0132 0x112c39a86df055e 0x170c2c640998146) (w 0x132c242847f0c2a 0x173c31686450ab2 0x1c9403788bd0fd2 0x132c047844b0e6a)) (q (w 0xabc46c80990f72 0x106423087b8811f 0x11cc15788d900de 0x69c61f4099811e) (w 0xd0c15180990352 0x220204cc08f091e 0x1bc46a849b0c52 0x31fc27440a38686)))) (q (q (q (w 0x28c04c88450c0a 0x266047847300de 0x93c15587850ef5 0xf541ee809b0ede) (w 0x26e037888108c6 0xfac20083630761 0x124c43380fd055e 0x26c04c808f091e)) (q (w 0x219c04780fd08e6 0x26c0bc88d48137 0xabc46c8099119a 0x31fa047c08f08e6) (w 0x23c03784e90462 0x26e04784088133 0x228c63f81170129 0x11cc04d88450462))) (q (q (w 0x23e047806f0132 0x1bc20487071089 0x20ac047889301c6 0x236204cc8a30546) (w 0x31fc3438479055e 0xa8c41580e300de 0x23c44988a30132 0x38c34588448133)) (q (w 0x23c44982a31056 0x26411880990c0a 0x2662b98638811f 0x162c04dc0830b95) (w 0x3cc44083950a2a 0x3c43768859005e 0x1fa430e8415095e 0x18144228867117a))))) (q (q (q (q (w 0x28e3ca882b01aa 0x2e434a81350521 0x354051800b0163 0x96c243848100de) (w 0xa8c4158231108a 0x122446c86050906 0x11cc04784210f2a 0x28e11e82828017)) (q (w 0x18b41f487b90ede 0x2c46a806f08c6 0x18b414187b88177 0x2c03780bb047e) (w 0x108405585ec8017 0x1bc2aa40ab9126 0x18ea05dc00b1146 0x17e2060c8d9047e))) (q (q (w 0xf6c06b84d501de 0x1bc45e87e91102 0x30446a84871146 0x2ec04787950912) (w 0xab40d740c78016 0x1dba073c2a31462 0x39c112823d0aee 0x31c143844b0dbe)) (q (w 0x122446c80c111aa 0x1bc05d84730842 0x2c451808f0f2a 0x2ee49882928017) (w 0x11a2060c86705f5 0x11b41ff863110e6 0x11cc24084870122 0x1a5463f85550c4e)))) (q (q (q (w 0x1bc45e88a30172 0x64c1de808f0f2a 0x2c0d480c1119a 0x1bb2063c2a31056) (w 0x11b4237841f067a 0x1a5404840e7805e 0x118a048c0e70172 0x11cc0c2838111ca)) (q (w 0x64c03788670122 0x2c0d480c1119a 0x2ac06382a31056 0xa8c41588bd0fd2) (w 0x6a461f808f0f2a 0x45c28d40918016 0x22f43f480d50032 0x1224151882b00de))) (q (q (w 0x23c3ca809111b2 0x278c30684f28033 0x197415f88f50dbe 0x1afc0a6818d0cc2) (w 0x2ae06a848908ce 0x1e54048824111b1 0x112c32840c1811e 0x186432580bf01ee)) (q (w 0x6a403787e90102 0x24446c84890016 0x1e54151882b01aa 0x176c2ec810f011e) (w 0x2c0d480ab0182 0x20ac45e809111b2 0x1bc04787950546 0x2c30288448017)))))) (q (q (q (q (q (w 0x18b2005c0191146 0x24446c848900de 0x2e04787950016 0x145200cc2250351) (w 0x842f9408f8222 0x13c31f40ab803e 0x96c148404d809a 0x37422b85b4809f)) (q (w 0x3060ed81a8817f 0x221a063cba70351 0x39e45488d90642 0x84023839d05e5) (w 0x145427486cf0696 0xd6c44d843f0cb6 0x3a62b887d9113a 0x17e2077c0210cc5))) (q (q (w 0x6641a5843d0d4a 0x10fc27484630d9e 0x3ee31b887881ef 0x22c207fc57112b1) (w 0x257c0d440918122 0x4161ea84628207 0x291208fc8f91135 0x10fc36c862b1002)) (q (w 0x13e071804e8247 0x1074315869d0c71 0x2a5420e40f781ee 0xa7a096c7e51142) (w 0xf94231412f8746 0x1a344e581f2826b 0x3da09bc1c70316 0x1b644118aa50b22)))) (q (q (q (w 0x14fc38d81bd087e 0x107408f40f7880e 0x6f407b80e30e46 0x14fc320871b0402) (w 0x3de03d8407087e 0x8da003c011000d 0xecc3d141398e46 0x20943e28823102e)) (q (w 0x2a5c28a80e318ce 0xf6c32b413b9512 0x22a446e88d311b2 0x88c0d4413d910e) (w 0x1e8c1d988208283 0x50e41287c5102e 0x58626a83c1094d 0x7a20a1c1431045))) (q (q (w 0x20fc42588170a9a 0x5e621f896d0e9a 0x162a0b0c4b902c1 0x5e441e417f88fe) (w 0x6443a2856482f3 0x20fc42588450f52 0x4443a684b902aa 0x19ba0c0c11f022e)) (q (w 0x1a220c3ca710782 0x9dc05282630c22 0x1ecc3fa87070313 0x64618f8412831b) (w 0x45c21f86d902c1 0x11cc14380ec82c3 0x33c07180d88333 0xf5c26384f481b3))))) (q (q (q (q (w 0x7642b78676834f 0x6e651e81a8835f 0x6ee285850d1211 0x15342c5847f09c9) (w 0x6cc01141bf834e 0x6fc338858d0dea 0x8e12d85cf0576 0x14520d9c2bb0351)) (q (w 0x36c2b9409b8136 0x226a0e2c09b01be 0x311c0d440a98152 0xe6440041c98452) (w 0x7427c8abd01ba 0x77611381a883b7 0x77e1ed80f90f3d 0x7a61c9899901e5))) (q (q (w 0x12e42aa84730129 0x1840a4863683f3 0x340308479001a 0x7ee313883a8293) (w 0xdfa0feca99106d 0x163c1a683570b36 0x45c0fc42058d52 0x43403f85a8840f)) (q (w 0x13541b984650652 0x7f442284630a2e 0x20fc3e48843106e 0x7ee0fe81fa8417) (w 0x11a211bc1f9152d 0x90622885551862 0xc94071863908b9 0x15cc3628241152e)))) (q (q (q (w 0x1d3403f80830002 0xdcc36f86cf021a 0x205c422844b087e 0x20fc3e48843106e) (w 0x91625984b08483 0x4c336843906b9 0x25243f442498012 0x1a2a0b4c16502d2)) (q (w 0x5542a9424b81c6 0xab45a0425789ee 0x27b41fd8765182a 0x7f405b884684c7) (w 0xab451b824300e2 0x28c0d440718552 0x1bac49c8ccb0147 0x11cc31181550f4a))) (q (q (w 0x1e43ad809100e2 0x20f441d84b9106e 0x1c43ad40b78aea 0x2443c08079092a) (w 0x12e405b857501aa 0x1c641e883b106e 0x332c04482630351 0x2de21f86410362)) (q (w 0xffc10a82af14f1 0x10fc36c82a308da 0x15543c64155819e 0x6c6239849514f2) (w 0x21dc43c84b90df1 0x6c4236815507fe 0x33c2ba80d50122 0x1c421f86d9016e))))))) (q (q (q (q (q (q (w 0x1d3404c40718546 0x20ec0698083011e 0x11c36f883f0f92 0x112c05b811f0382) (w 0x1c454b80e30a2a 0x26c36f81be80e3 0x1c1c44e87d90896 0x1c1c454889b10ee)) (q (w 0x1b7c0c0409980e2 0x20dc2ba844b0a2a 0x26603880991076 0x2140aac19b0351) (w 0x6fc03f81c48303 0x58445487d9113a 0x6040d8c44b0dbe 0x7040fc41818aea))) (q (q (w 0x1c40c0887710f2 0x20ec0bc88368303 0xa8c04c81810f92 0x34c43b409980e2) (w 0x606383889b10da 0x3b441e80d3106d 0x26454b80e30302 0x58440b407180e2)) (q (w 0x2664118821103a 0x1e32038c2a300e2 0xa8c1578a79040e 0x38c06a8a9702c3) (w 0xabc3c040b7816e 0x23c2b980d70303 0x35e03f87c9107e 0x35c0e2c0d50301)))) (q (q (q (w 0x20f441d88370106 0x15740cd40b7816e 0x2140d481d90362 0x15ac33a869f03e2) (w 0x59406d80df0092 0x21e206bc1170f32 0x35e08b80d703f2 0x35c44d81b110ed)) (q (w 0x1c434580e3152e 0x17e40ce4071816e 0x1fc0bc808f0b52 0x20dc2a6874d0106) (w 0x1f24425883d1076 0x1b7c05b8071107e 0x262038c2a30896 0x2d2c3ac40998546))) (q (q (w 0xf545b283dd0a92 0x26205bc2a3103a 0x6cc458407180e2 0x22ac3ee86010336) (w 0x35e038883d04b6 0x7641fb87690045 0x15ac1118675047a 0x5940e381f10092)) (q (w 0x37c06d87990d3e 0x18f422287250dbe 0x1de2011c1a90a5e 0x5e63f6879d0832) (w 0x1e428c814b0045 0x1640df4023810a 0x112c36f87c9107e 0x8c42580df01b6))))) (q (q (q (q (w 0x105400a402381ae 0x6fa00ac46d08de 0x62c148825d0ae6 0x6a43ad823d044a) (w 0x18f403f80790106 0x112c29780850dbe 0x1a2c42587c9107e 0x1b2011c0d70046)) (q (w 0x96c44389e907fe 0x14bc38e863d106e 0x12b401180e3152e 0x8c4011883704b6) (w 0xabc3c6402380e2 0x1b604f874e80b3 0x1b6036890d0d4d 0x1e3c3bc80430eed))) (q (q (w 0x96c25a806d055e 0x35402c818100f2 0x62c14740438046 0x8f406bc225013f) (w 0x1e40d485450eb6 0x14bc31e8043010a 0x35415787868087 0x18f402188370a8a)) (q (w 0x2c32011c0230a5e 0x8c2021c83d09ae 0x1dfa011c0710046 0x1e8c06884d10076) (w 0x8f45178239037e 0x10415187c5104a 0x107c3e385a300ce 0x1e400a846d0eb2)))) (q (q (q (w 0x9440e881b16a2 0xa8c22586df1062 0x2624245403b819e 0x1c9440b80710076) (w 0x8c15188230896 0xec04d81be8077 0x208c418844b0dbe 0x1f1440b8825103a)) (q (w 0x1f0201dc2a30046 0x12bc2948225047a 0x11bc18c85a30546 0xa8c40e881b002a) (w 0x2fc490858a802b 0x1b0423a847708ae 0x2a5c21f84d508c6 0x207403880cf002a))) (q (q (w 0x2dc01287c5104a 0x8c15188230076 0x26e34d8c1480cf 0x2fe08484cb09b9) (w 0xf420583ad027d 0x83402b87c7015e 0x2fc3d183870d36 0x18041a184830a9e)) (q (w 0xab405b88171036 0x542d182a3004a 0x208c01d802500e2 0x5603380230546) (w 0x2a5c069847b0541 0x208c01d8067002a 0x8c41518023103a 0x8e06c801580e2)))))) (q (q (q (q (q (w 0x11cc1e88105023d 0x3a201dc2870676 0x2a5c28a811f08f2 0x5428a8cad0076) (w 0x4140cd403d8046 0x11cc19d89fb07a2 0xfcc0324057850e 0x27ec1e887670686)) (q (w 0x118a033c33b00ee 0x6a40338071927e 0xa1c19d847300ae 0x18040cd4057802a) (w 0x2be17e807080cf 0x1804058825b0332 0x541518067005e 0x4c2033c023007a))) (q (q (w 0x19a43d884cf0192 0x96c08483bf039e 0xa8c41e87671162 0x1dc02281070c02) (w 0x8c01e80150a2a 0x3b2033c0670352 0x14bc31e80af0a8a 0xf402b80150546)) (q (w 0x20ea011c0670046 0x145401d80f70a8a 0xef428c82a301b2 0xf6297863d002a) (w 0x61402c810513b5 0x2a5c143824908e6 0x5415180e301aa 0x165a02bc03d0046)))) (q (q (q (w 0x11428c8287091a 0x6a412d82ba808b 0x66c41e87dd1156 0xabc21340598122) (w 0x164057854500cf 0x18041a185e1008a 0x14bc31e803d00ae 0x8e00a82a30046)) (q (w 0xf615180f71041 0x30c22785cd0a09 0xe0419a80f30836 0xc8c1e783d10f8e) (w 0xbc15180251036 0x16fc3d484b307aa 0x181c01e88231312 0x1c9436f83bd0a32))) (q (q (w 0xa1c54b8817088a 0xa8c4188015004a 0xc7c038403d8046 0x208c4c480458cb6) (w 0x941438a97007a 0xf61518023002a 0xf400a82af0c0d 0x15e1518023004a)) (q (w 0xabc3bf847b0089 0x2a5c01e80571046 0xa8c0118025050e 0x11544104023802a) (w 0x8c441182a3102e 0x94c54b82a30046 0x2a9201ec015019e 0xf428a80458462))))) (q (q (q (q (w 0x8c201ec2a30046 0x11e405740238046 0xf402bc0150546 0x8c38388a91136) (w 0x16601e8a9701c6 0x212c01e8057152d 0x15e02c883d00b2 0x15c17f803b0a29)) (q (w 0x2b0201dc0150046 0x7441bc863f0ae6 0x1e2a02bc53f0e06 0x45c0334059855e) (w 0x47c057847b00b2 0xa8c54b80e30a2a 0x8c01d803d002a 0xcec12480ba8047))) (q (q (w 0xa8c00a803b0046 0x2ccc20c87b0802b 0xee23e88868047 0x1e2c2e7843713c5) (w 0x2a2201eca791152 0xc0c0a840598832 0x182033c309061e 0x1c62a1800d0496)) (q (w 0x149a048c2a3002a 0x2be048884b0332 0x1c205bc4730a55 0xabc41c40bb8546) (w 0x2bc00a8091107a 0x6e059801a8123 0xaac003823d0629 0x312003c541054e)))) (q (q (q (w 0xa8c2a180e3028a 0x24400a800d00c2 0x212c07685268123 0x2be00a800d0176) (w 0xaa42a280b3146d 0x14bc31e82af055a 0xa8c2a180e3015e 0x6a400a800d00c2)) (q (w 0xcc41dd40918122 0x1bc45840af806a 0x2ce048823080df 0xbf4286839b0c71) (w 0x13fc1e98043161a 0x15cc02b86ef06d6 0x1ecc0b382590c22 0x20429f87030a32))) (q (q (w 0x1842a1814500fa 0xa8c04881a9001a 0x2442ba801500de 0x7ac16685608087) (w 0x1b43d7815b159a 0x66c0ab815900de 0x2cc02180bf802a 0x7fa021c0910aea)) (q (w 0x321c042816910f6 0x150c0d4804300de 0x2442ba82a3002a 0x276451384968167) (w 0x35a061c229047a 0x184297863d01c6 0x30c1518543001a 0x66c037844b0e1a)))))))) (q (q (q (q (q (q (w 0x15d40598043002a 0x6441e940438122 0x15c000836b0d8a 0x20403e816704b2) (w 0x10fc36780e30f66 0x1da431c87668167 0xf3c1e983f305fa 0x15c2b9836b06e2)) (q (w 0x1f403b816704b2 0x14643d980b30102 0x150c0068061028a 0x6a402180910546) (w 0x26ca059c01500de 0x2cc0a287f50622 0x6a4021801500de 0x2fa021c0910aea))) (q (q (w 0x24402185750462 0xa9c1558a368087 0x5643ad890d00df 0x20f4048cc831072) (w 0x20b200ac0150086 0x10e557882b0b26 0xaea005c00b1161 0x1a3c0b181931172)) (q (w 0x10c059c25b0882 0x1a3a021c52f0c7a 0xa8c02140bf93a2 0x7fa021c00b002a) (w 0x8ac30940c39172 0x10c11840c5845a 0x30c46740c98352 0x34e0c9828e81a3)))) (q (q (q (w 0x5143d9816701a2 0xa8c2a1852f0c7a 0x20843e2818c81a3 0x10c00582a3154a) (w 0x7fa021c0c90352 0x45c43a87d9113a 0x142c284851e81b3 0x14bc37b80c3018a)) (q (w 0x30e0e8861f02ce 0x22cc062c1f91149 0x37c144807d0186 0x1c8c28a87b3152e) (w 0x10c21f864101b2 0x3240d4800b002a 0x150c07180d08087 0x6a4021800d00c2))) (q (q (w 0x10e00580150546 0x170451283ff0489 0x29a415c82b706d6 0x41c4148aaf0442) (w 0x1cd4416800b0462 0x1c0c297871d0896 0x30e15180150a7e 0x3261e988050ff5)) (q (w 0x14dc3bf82af1061 0xa456781a70c8e 0x7541b580c9103a 0x2abc1108a69038e) (w 0x20a4021819b0016 0xa8c41687c5104a 0x1c0c225870d0dbe 0x8c400e80150a7e))))) (q (q (q (q (w 0x2a5a014c0c30a2a 0x115425c8473012a 0x2a94021819b0126 0xa615180291042) (w 0x30e14182a70a0d 0x34600a89c10f26 0x17042de8431081d 0x1b1c06884fb01b3)) (q (w 0x38c06f80d50b96 0x43c08b852f0e3a 0x18f42a2816904b6 0x108c00040d18a5e) (w 0x136c218840f0d8a 0x1fb427d85c10b7a 0x18f412d80d1119e 0x45c00a852f0e3a))) (q (q (w 0x2c118810f0226 0x159a068c0290086 0x13543cf82b7072e 0x1b7c35e860907ea) (w 0x14fc381844b0e6a 0x32b2076c57b113a 0x1d40108263135e 0x3b42e580df032e)) (q (w 0x21d43ec857b0e2e 0x45c08980d1120e 0x1c34021819b0016 0x1bdc21f86410896) (w 0x1d600a80290a5e 0x2ca2068c2af11a5 0xb4431a80d10b9e 0x13ec46788b90f26)))) (q (q (q (w 0x16a400086c501b2 0x1e640f8816503aa 0x127c118869f04b6 0x14bc38e844b0e4a) (w 0x3460fc88a08003 0x18243cf8a73010d 0x21e2b585730c92 0x21c02580490acd)) (q (w 0x15ec0fc8717113a 0x1c0c225870d0dbe 0x2c0b480ed8a7e 0x37c06d819b0422) (w 0x406880c50a2a 0x2a5c06d80df01aa 0x2c03a87230a2a 0x10fc32080430336))) (q (q (w 0x1eda000c0150052 0x6a014c9a90186 0x150426f401b855e 0x1efa03ac4a90f2e) (w 0x6c03a868300da 0x5640a9802902ae 0x400680610336 0x241a000c0150086)) (q (w 0xa600080150c02 0x582021c6010001 0x14e42d0406d81aa 0x7c31283e9010e) (w 0x844036829104c6 0x1904222870d0dbe 0x96c297863d087e 0xa9c1558ca280db)))))) (q (q (q (q (w 0x1f64151806d007a 0x44c0008299113a 0x10c43a8029021e 0x7c0434029822e) (w 0x319c074804f08ee 0x1f6444e8029152e 0x45c108804310ea 0x111436f810f0226)) (q (w 0x7e151852f0c7a 0x7c014c6011549 0x26ba00fc0010546 0x14bc37b81970042) (w 0x400f85748043 0xf6300811e803f 0x6ba00fc001003e 0x36c0b2804903e2))) (q (q (w 0x12600e869f0f32 0x12441182371041 0xa8c2ae82110a2a 0x3740a38122809f) (w 0x1f144118821009e 0x740248829104a 0x157400a82a30a2a 0x10c00f82110002)) (q (w 0x2fa00fc0010aea 0x18f40d482a3022e 0x13e12d80150a5e 0x10c02782d50f31) (w 0x7c297863d0352 0x245c359852e8087 0x40218574809f 0x11b43c184028087)))) (q (q (q (w 0x4d2036c3170552 0x4342b94075890a 0x20c403a858b06fa 0x2a5c0f4842b00da) (w 0x1804410862b03b6 0x33c040807d0706 0x1dc28a881d0eb2 0x10fc36c8029010a)) (q (w 0x540d4855d004a 0x20b43e288251036 0x7c41185750546 0x1c415180430002) (w 0x18f406b401f8546 0x1a0c03040438a5e 0x7c2ba4071801a 0x10643c940018002))) (w 0x1b1c06c84fb1382 0x37c06a81790b96 0x96c00a859501c6 0x7e08781170212))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107651131),(2,9150517408498885935224),(3,96217804775457),(5,1917034),(6,1761313),(8,98967590600851),(10,1892538),(12,11812519982),(13,136900941979672),(15,61481683326333428536375904667003215895),(16,544997684231462919),(17,74962292934933254157033500),(18,119309226369078),(19,59485062437019639940397353020015870024),(20,1058448179227705371),(21,36574249208860684732219418),(22,8523413693780991590574),(23,14698537099),(25,7933032288087505436807),(27,1085466478122237985),(28,12081029286),(29,9150512885652033036366),(30,129205099298843),(31,9150620991290315456632),(33,96768767746070),(34,837769593899892763),(36,34760528289406832869589015),(38,58830448975883),(39,69519949760650745488007215),(41,132502560841774),(42,1941675),(43,2312459644815036283742985773989894),(44,8892312530513097334811),(45,9187559539076259971189),(46,34156102444244242884984849),(47,98967590600871),(48,14362001441),(49,118211393142934),(50,74962256293718162583183475),(51,136355549864131),(52,86446239720610822038487062),(53,810742502202245153),(54,616566683599771424287947407475),(55,102266125361210),(56,544997684231807009),(58,544997683828957216),(61,14362787926),(67,479136349998602960988286626364798808440838),(69,1472695771055865862),(70,1117024659453141020),(71,50029926727699),(72,102261091418145),(73,819705165866516512),(74,7969961764346053001242),(76,981897980947120160),(77,788222304303849526),(78,3579078221850168524822),(79,170435509936150),(80,94018043199622),(81,10537279534),(84,8634058124470977789978),(85,63229100089351),(87,792719856348831879),(88,70729023424457031457062934),(89,93700237040380452413038639),(90,56826413423925238221193367),(91,14563614836),(92,432),(93,7718002721),(94,950359589014364275),(96,102815948431406),(99,132506923261998),(100,8486434630092149088426),(101,1585329197751664657),(102,1117024663345430617),(104,69521278376587316397604890),(105,1396172513025056790),(107,1396212653252599830),(114,212942008510136900825406062598),(115,74962034874231481420374103),(116,65894352893423179207540758),(117,13208413748962376736809),(118,2431073888252905842840465468550285956407771142),(119,23576673127328011427905546),(121,116561924391106),(122,70729023456002026031177754),(124,55497297305169081365154438718316363803),(125,7600522481912418852886),(126,977399330331181209),(127,846820508149536170096974290966),(128,8892267506062165672111),(129,132502762373166),(140,143617366974359995321851920390),(141,222846737750257574251306500102),(143,119859250462747),(149,8043591158639566749851),(150,4665494005707380626330798604795936),(151,37634949607943912820396177889016576816700924706822),(153,12618090913706902478881),(155,72844274655902706757886055),(156,57494912166266088324436146942078353434),(157,8043744288724418265120),(158,5030631863655118179298559530901591),(160,11812552750),(161,981886985563242550),(164,544992186270867489),(166,157232310468630),(168,9150666051479267770566),(170,15704260654),(173,10470228001),(174,1558357078010716186),(175,47834259308566),(181,69823509827029160740732951),(182,544998784078979163),(183,98968060395688),(184,124804368777350),(185,911194596387694629045058412592),(186,14905419600110310195234),(187,614090803558139176332473483398),(189,873797843311214726),(190,579425458483194356601214550150),(191,123314898163171308555829320),(194,1121515618656944322),(195,104576547945630458796695578),(196,34456636605016344623333399),(205,15704907872),(207,75264524655623515695079595),(208,70730646787462470421659686),(210,108203325485551235583762470),(211,1585320400450592800),(212,1425454),(213,1035927981531660455),(214,981886983817895994),(219,1040455770481967273),(220,1040455772025577518),(221,1657386792058101839),(222,203417369329699),(224,981897980947316763),(225,12987052816778588848157),(226,1121498565689401367),(228,93461777072167),(230,1053962173465280650),(235,10994520702001000833034),(238,11409866798),(239,479173070185665279334429849109688018534427),(240,60149737269758787654810196241998233606),(242,7261682063565781206096727329161263),(243,8855364999164310536224),(244,7933054828629255012497),(246,111829881547431942942285874),(249,517972787999858726),(252,968327252305772570),(253,72543592885137672176615456),(254,8855364999164914704442),(256,1666451723256750181),(257,62129588371516),(258,534985032062125982989581180713570436505676),(260,130306087952529),(261,4868357730335621983838402091892768),(263,851279297432117416),(267,1085484072321990850),(269,1751930493898776586),(271,8892285520462017511618),(272,517976086736068650),(280,1794162),(285,118211392749703),(288,38884584341005147117950924416277233696),(292,136903627661494),(294,1121528812259319953),(299,106394327545140722933628960),(303,247605539200129040543652315146),(304,11289668611578937106450),(308,1085484072456282306),(310,72544183180948030882267184),(312,819754100241612915),(313,1080990362527227992),(322,544998784414605372),(323,127008090284239),(325,170427993702438),(326,5755929149781794578492),(327,170427993604118),(328,1396146124410372118),(330,1117024664487215270),(332,15772016813),(333,109412029908202684592807978),(337,183),(344,136352059785368),(350,132506990534801),(352,1414162721943142426),(359,12766687180113188610067),(362,11437499272096354000939),(363,30225064163442769587879954),(373,12987489691780497276944),(375,4243016879569929191446),(376,927848185665241222),(381,1121523315238363330),(384,1040445325590577175),(389,247614002861602096447494873094),(394,810744701695393960),(398,12081045679),(400,517972787127312463),(405,69823509831548701609443443),(406,12027664488512367419398),(407,12027736546106405347334),(409,98967590625448),(412,132506856513705),(415,1040449725315375251),(417,15705333875),(419,1035945575462789254),(420,8892389096105144869032),(436,810742502202245148),(438,1085496168627699915),(439,1612416766616059942),(443,108208048433055081739894822),(445,12175256455500821782538),(446,262473514573395310948597170186),(449,129206509478033),(450,136901010251948),(452,12617941163),(455,74962293200719307437867208),(456,916150591327488634579128811570),(465,15200626076826045120544),(466,1117012562409168989),(467,7600869303619316490287),(468,12617867417),(474,108203325476538538166706251),(481,842270997390508185),(482,132503701790865),(484,131955220938864),(485,9187564043223227007144),(495,74962293200719307437891784),(503,132506856317129),(508,122414291183444772698456086),(509,10552519497145680920598),(510,47834259308599),(516,1532018),(520,132506856153263),(523,1116971880277762095),(524,132502896484505),(526,2332729673507765141262236760932374),(532,113652235457531251960594505),(535,1035930730847658123),(538,7707612789455434058513330266013768),(543,428),(548,74962293200719305290121384),(549,413),(556,103371644007166285533864018),(559,1540278906820018198),(561,53332220182560),(564,53332421525578),(584,9187460451637516640371),(587,1080943082923106337),(588,1121528813870080169),(589,72544072590571531473723507),(593,1558296054712647754),(598,3691397142),(602,1425487),(606,1085497266461343889),(610,15052993577442286829597),(614,75264524655623515695136942),(617,8855491060922825105507),(618,53332488618016),(619,131957099700320),(624,481935193209544730),(625,1288059731944095769),(636,517964540790104090),(639,194621209362531),(647,70730646931578211273465906),(649,47832447057946),(650,2147696662),(654,264949393471234821048244518918),(663,420),(671,416),(673,12214255649),(675,7302553858654636807934968194465862),(678,12987052816778052313120),(680,424),(681,8855419053355559501905),(682,53332421574688),(684,1711431637323751453),(695,1823976541990764550),(696,517963990832963606),(697,1841990940500246534),(698,1925234),(699,12987016787981838319633),(703,1000289707918863523600560095266),(704,1693419988130267224),(707,1747451636638908488),(708,9150666051479267508390),(710,206716307144808),(716,9150670557827942449320),(718,1657386792527921200),(719,1657386792527724592),(722,873794544776331398),(724,1751918947952836614),(729,936862529195171882),(740,72846340956976084891861126),(741,1842004685469474822),(745,1630431714076123171),(747,1085469776656416815),(750,32438948806682),(751,109412029935226482185691215),(753,8523413684433464967302),(757,29319845736440270149648410),(760,62129588469840),(761,517972787932479526),(762,16174669994),(765,7785513052),(767,66528171753532),(772,1837523630058872904),(778,7707602885330583078687521311957064),(779,114856808354500720858873916),(783,26391433527334),(784,66528171884636),(786,401447),(787,53332421509152),(788,508960090113040416),(789,436899196801646618),(793,15052993577442018426905),(794,14315123789751604543522),(795,463919145969901590),(796,15052993577442018517068),(798,3449143),(799,58830449360938),(800,3514655),(802,53331682918429),(817,23575750736072334194589702),(821,508960089508675613),(825,3186987),(828,508965588275159088),(829,3481903),(830,3547439),(832,14462468055461750177808),(834,3186995),(838,517973337956999210),(840,1080930438875078768),(842,3547447),(844,3416379),(855,1035908187906162790),(861,1080944184179867760),(864,3514703),(871,3514711),(876,3514715),(880,86447346507247450219020379),(882,104580127140965141401460814),(891,3449191),(893,871584749101432061770966245408),(897,3416427),(898,3481963),(900,1711431636585504828),(904,3394610782212584636438),(907,13577312604388663763017),(910,3449203),(913,1288077325875019802),(915,10201727009),(920,3394610777814538125334),(924,113261911916591),(928,132505044336785),(932,1117005965138223182),(936,10470162465),(957,1053941280395296874),(961,134704335847539),(962,1482928),(972,517946396431958042),(975,12987016787981905813536),(985,481917599077490714),(995,819735405792378934),(1008,113261912653878),(1013,132502896590993),(1015,129205099249722),(1016,911196413097220790224933363760),(1018,481918149437284378),(1019,109416642166234889975349290),(1021,1035927981598785670),(1028,1053944579131490442),(1029,132502896558225),(1030,7600900817820719300686),(1031,968391028141899890),(1039,103371201177185291808202822),(1052,837753100084658209),(1069,118211393167510),(1070,70730646877534465519370282),(1071,69521277926230652866912298),(1078,1117012560395837527),(1079,11437774055449324642359),(1086,927840490828922958),(1142,1117019159009239136),(1143,1117019161626460249),(1144,1117024659184681049),(1163,1035927976296177703),(1166,3481959),(1180,3547423),(1182,11142297321521979711530),(1186,13208805619304965660710),(1187,1116996623987441784),(1190,13651113095330943262770),(1197,13577348635934796931113),(1200,70730646913613844503167147),(1201,1049465169229701254),(1206,3514721),(1210,103367400792108542871592982),(1211,1585320401054203933),(1220,1117010367546597430),(1221,3416445),(1225,12618036865013211848759),(1229,108203104070562660382826534),(1236,126454038577185),(1237,126455179427873),(1238,1085496168627699919),(1241,13825605679),(1244,13826023471),(1249,14631010397),(1253,132502963200105),(1256,8486484158686758821927),(1273,13208332681418425950255),(1287,14020070494803673833564),(1290,12685009069),(1296,127005338452103),(1301,11543978038),(1304,118761685573767),(1308,1693419988063019033),(1309,56826413423925238221193362),(1311,8634058125025498710151),(1314,12765664862997775466522),(1317,1085496168627437740),(1319,100065222246447),(1320,100067236249654),(1321,9150638968851158327395),(1323,107212048482320),(1327,1053962721006289067),(1328,12765664863547799822362),(1332,1630365194696540234),(1336,1558298803491651610),(1337,12987016787981905428497),(1338,1433769),(1340,981884784526180375),(1347,262466865186225991416331452422),(1349,981897974974750798),(1351,1080977166776803345),(1353,12147884065),(1355,1753174),(1357,11342577697),(1361,13893156939),(1362,981886985562406939),(1365,113813010128967),(1366,8634112156672665083962),(1367,8634112154473641828406),(1369,91277847448039477437923375),(1372,13892198475),(1377,1666395090622799925),(1378,1859771),(1383,13577312603838975057999),(1401,499761),(1408,1630361895557636173),(1415,16174768301),(1431,13208918209852317950050),(1434,13208386729564038815782),(1438,136353804386393),(1449,981863890114289680),(1453,15637799081),(1455,1053962173465305226),(1458,8855364996965891448886),(1470,8560329705972183711912),(1472,11812593703),(1477,579425459663930110100766802054),(1480,14020034461607131578397),(1492,132503701938349),(1504,1116992770998689846),(1507,12550799517),(1511,127005338452137),(1515,8486430115490425069607),(1523,117659959230487),(1526,98967590600800),(1529,8486186851289478258711),(1530,9663946777),(1533,1035926881885814886),(1535,128652524994607),(1536,119856431841327),(1538,136349106503727),(1539,132506722099345),(1542,13825212463),(1557,132505043869801),(1574,131951059927087),(1575,85771571027996),(1582,1080983767806246939),(1583,113262180384815),(1587,981902378725490711),(1594,1080992567254687822),(1596,1080962878159519856),(1597,594245071879327059109264850984),(1601,837755299107913761),(1602,108203104088588605979025455),(1614,12550774929),(1617,981883686357368922),(1618,6641625096038661234721),(1636,126457662455855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577395 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c7400f8b810521 0x96c11f852f0c7a 0x2fe000800b003f 0x88c061c1c70bb9) (w 0x411f825b017e 0xc4551863e817f 0x88c112817d038e 0x8fc55287e1005e)) (q (w 0xc600a82a3155e 0xe6c1a784570615 0x17cc59a84630856 0xf54134868d0c7e) (w 0x89408081c70316 0x1e400e87e10446 0x14bc37b80310a2a 0x206c4128aaf0eb2))) (q (q (w 0x5415180bf1052 0xc6000823f0016 0xa8c118805914f1 0x16411f804280b3) (w 0x10e0008031022e 0x2d6c51885f70b31 0x89402a85ab12c6 0x14540718a970446)) (q (w 0x15600a823f0546 0x112021c0010086 0x106409d40458546 0x8c441081f917ce) (w 0x10c02285150546 0x402018c0010062 0x30c3f5404387e6 0x26a00fc25b003e)))) (q (q (q (w 0x272c346409b94ea 0x202c09b87ea817f 0x54151801f1052 0x27c405401f847e) (w 0x45c02c852f0c7a 0x8c40a1405580aa 0x7c02a809b0546 0x7e00580010062)) (q (w 0x54297863d0165 0x52c11880688063 0x6a4018843f0c82 0xc7c1b785c880ab) (w 0x18c11d8229101e 0x35454b861f0e9e 0xa243b68761019e 0x21403b85150e46))) (q (q (w 0x19040e880550f66 0x5429786f7087e 0x70202ac1a90062 0x16601880850462) (w 0xfcc25e85790b65 0x16612781d100b2 0x1484031c31f00c5 0x6d40fc88a110ee)) (q (w 0x8c433f81f50466 0x2a5c03e821b0c3e 0x1c8c0b38289019e 0x1ecc04287f50a2a) (w 0xc402a808900b2 0x10fc29786410dee 0x6a40e880150b2a 0x1ce46158a5080ab))))) (q (q (q (q (w 0x1660d482a3166a 0x172c35e808506f5 0xe6c3e281170226 0xa8c0e888290d1a) (w 0xaf440e4069802a 0x654034808501ea 0x18fc2bc86f700b2 0x744557868d0a5e)) (q (w 0x5402a88290352 0x15402240598546 0x62428a404580b2 0x16402287b30fea) (w 0x7c0d480550f8a 0x7e00082a30016 0x18f4000823f10dd 0x11600f85750a5e))) (q (q (w 0xa2024c04905dd 0x156022801f0546 0x39202cc23f0709 0x7403980a50912) (w 0x11b41ff802b0bd6 0x1f1425c80cf08a2 0xa8c02c8831004a 0x18542db82c08057)) (q (w 0xdf434c898b00a2 0xf9c1f1865f080a 0x2740a687110e62 0x10c3ac802b0972) (w 0x18044108099077a 0x411f855d0b2a 0x114412801f0532 0x2f9a015c2a300aa)))) (q (q (q (w 0xac28a82a31456 0x154022801f0532 0x2742015c01f0aea 0x52c0d482910c02) (w 0x96c08b852f0c7a 0x1e6431e82d4808b 0xac02281a90a5e 0x15d41518015003e)) (q (w 0x5741e74045803e 0x1d6430083f31042 0xa40428077103a 0x1140d4843f0db2) (w 0x7c15180010056 0x66c01881a8803f 0xa615188230016 0x122015c01f007a))) (q (q (w 0x157415188230422 0xa6015801f0052 0x208c014804f0351 0xa600a801f0546) (w 0x7c0148231023d 0x1fd45798ab28057 0x66c05c81a90cfa 0x22bc15188230016)) (q (w 0x15d40158015003e 0xa605d801f8052 0xbe43c28a75041d 0xdac3a0402b847e) (w 0x34c02b876d10fe 0x21412c808100fa 0x14bc31e81450f66 0x4005802b0352)))))) (q (q (q (q (q (w 0x3403080e3002a 0x7c0ac82a30a86 0x18dc3c340298052 0x2a6c1558043167a) (w 0xa643c283151356 0x184071823f0036 0xc61518543001a 0x18f41518bd7051d)) (q (w 0xd41a3403d8a5e 0x301c1e8809706be 0x26a43b6824f07e6 0x21401e80d3001a) (w 0x184071852f0c7a 0xf61518543001a 0x55c01480310352 0x7c000801502b2))) (q (q (w 0x6a431e80d28053 0x38c0cd80458a5e 0xa8c2a1800d00c2 0x10c07d4049915e) (w 0xe145fa814f0046 0x38c11f80310532 0xa8c2a1800d00c2 0x1dc01e4023915e)) (q (w 0xa402480230352 0x60008015003e 0x8140f7853b0d01 0x20fc1368221159e) (w 0x1b04225870d108a 0x7f441b8847087e 0x1e7c03c84331602 0x20f441b820b03ce)))) (q (q (q (w 0x14fc381844b0dbe 0x210c4228aad108e 0x131200fc0150002 0x68459a8a73069e) (w 0x62c33185730236 0xbc058880904ba 0x1b7c3e4883f093e 0x84429786f70896)) (q (w 0x21140558aad009a 0x198a011c3bd1086 0x8c41d808f0aee 0x52c055801f077a) (w 0x210c3e48aad009a 0x1b7c422883d102e 0x211c00a82a30896 0x5fa00fc2110002))) (q (q (w 0x15ec2aa884b0e2e 0x54421883f055e 0x205c06a8781107a 0xe54000883b0546) (w 0x15cc0fd885b01e6 0x1e0441d880f022a 0x35411880db152e 0x20d406780e301be)) (q (w 0x211441e88170f92 0x211c151844b0e1a 0x20ea011c01f0002 0x20dc31481df0462) (w 0x112c36f87c9107e 0xa6423843f0d82 0x198c1f080210869 0x189c2aa84b90e2e))))) (q (q (q (q (w 0x1c3436f857b0aee 0x20ec047844b0e6a 0x11c01483bd0462 0x1f2441f801f0046) (w 0x20f415188171086 0x44238845002a 0x1534425401f8422 0x2c0410d82af0b0e)) (q (w 0x79c3cf807f0866 0x20f43e4883f106e 0x1c0c22586df108a 0x3543c088470a7e) (w 0xa8c40b801f0a2a 0x860008015155a 0x15fa011c0630341 0x10413a868d0ade))) (q (q (w 0x89c404831d038e 0x8c0c5818f044a 0x210c3e4883f0042 0x37c0678847108a) (w 0x1c8c54b851501b6 0x10fc320801f102e 0x8600a82a30002 0x2a5c010823101d9)) (q (w 0x145439180df01b6 0x210c3e48211003e 0x1904422883d102e 0x211c00a82a3087e) (w 0x22c196401f8002 0x8607180df01b6 0x20412e82550a39 0x714297863d0522)))) (q (q (q (w 0x69429d884b0442 0x1bdc422883f03ca 0xa8c40b81930a5e 0x7e2011c0151086) (w 0x2a5c118883b0296 0xa8c40b883d01c6 0x211c00f81a90046 0x6a40c9828f0002)) (q (w 0x18f440b8843003e 0x400a82a30a5e 0x7e000883d0122 0xeac290831f043d) (w 0x16bc2d680f30a6a 0x20ea011c26910b6 0x8a014c2310482 0xa454b8781101e))) (q (q (w 0x20d406780e301aa 0x64c29786f7107a 0x5442182a3102e 0xa3c000801f0bae) (w 0x18f440b88430326 0x5415180010a5e 0x203c5c08022805f 0x3540148a970f02)) (q (w 0x210c41a80cf01c6 0x14bc37b883d102e 0x8fc00a82a30002 0x35c00f802f0352) (w 0x205c01781a9047e 0xa8c000852f0c7a 0x301c3ad4023803e 0x79462f80770a6a))))))) (q (q (q (q (q (q (w 0x2cd2014c0150546 0x88c0c581c7017e 0xa40d4823f044a 0x1bdc42288430046) (w 0x7c00a80010a5e 0xa606981a88047 0x34030802b01c6 0x14bc31e801f0046)) (q (w 0xa8c40b80151086 0x8e2ba801f8002 0x18ac42580750b0d 0x7a441d842b00da) (w 0xe0c10d860101fa 0x1d6c0a5807d18be 0x1f2441f883500ee 0x211c011801f107a))) (q (q (w 0x38c54b80cf002a 0xa8c40b80d50f02 0x1bc3c040238002 0x6a414c881701aa) (w 0xa8c000801f0046 0xb941d487808047 0xe8c18e80cb0c66 0x89411386630ae6)) (q (w 0x20fc0c581970c4a 0x205c00a88430f92 0x1b7c000883d0546 0x211c40b828f0422) (w 0x11c297863d0896 0x10fc32083fb077a 0x7c300883b011e 0x8c15180010a2a)))) (q (q (q (w 0x18f440b88430052 0xa8c00080230a5e 0x77c3f74029802a 0x1454014883703ce) (w 0x20f43e4883f0046 0x112c36f8847003e 0x244000843f0d82 0x6b2011c001107a)) (q (w 0x4041ea84d50c02 0x8c41e823f0832 0x205c06a8781003e 0x2a1a014c0010546) (w 0x20ec3158a7100fa 0xa40d486010296 0x157441e87c9077a 0x37c21f86d9003e))) (q (q (w 0xa8c000881701b6 0xaac3c283488053 0x8c00f8835047e 0xa8c40b80d50f02) (w 0xa441b84b50002 0x8fc06b401f8002 0x14bc31e8023102e 0x7e1518001003e)) (q (w 0x301c1f985351289 0x64c62f80770eb6 0x14bc37b801f0352 0x440b80151086) (w 0x11200fc0230546 0x320c41c800701c6 0x210c00f800d00c2 0x20f41518817002a))))) (q (q (q (q (w 0x2ae431340018002 0x56117805c800f 0x21fc44385cf1299 0x8e3138820803f) (w 0xa6239828711dd 0x2cf2015c5f50351 0x8f40d440298052 0xc60b88176805f)) (q (w 0x6a201ec2110355 0x8fc0d4404183c6 0x1160d181a88087 0x6a2024c21d0351) (w 0x28540d4404d846a 0x1461088b7c809f 0x6a202ac7fb0351 0x8442f140578b4a))) (q (q (w 0x18e18e81a880b3 0x1332034cb5b0351 0x8444b0406d8422 0x1ce1088a5e80df) (w 0x6a203ac3850351 0x6dc0d440899442 0xb6108802c8123 0x6a204bc42f0351)) (q (w 0x140d4403f807e 0x2660b581a8800b 0x6a204dcba90351 0x10440d4409d833e) (w 0xe601c81a8813f 0x6a2058cbcf0351 0x6c0d440b38192 0x18600680608037)))) (q (q (q (w 0x77205dc4c10405 0x134c46740bf8316 0xc7c1b7836c8187 0x3161348217079e) (w 0x31ea064cb8b0399 0xa7401c40d78b06 0x10fc36780fe8073 0x396159800081b3)) (q (w 0x2076c6030001 0x2fc0d240f38c0a 0x3d611088d2817f 0x13ec3fb83b50c7d) (w 0x3de2a88705123a 0x3dc07dc66b10fd 0x19141e0863e81ef 0x3de07b88830186))) (q (q (w 0x1a3207ac0f511b9 0x1fc207ec8af09ae 0x1c3429b81a50392 0x3ec2a8891d0896) (w 0x156423f80d681f7 0x15344bb80eb04aa 0x30c1c88691034e 0x3ec4168883119e)) (q (w 0x247422587350dbe 0x35e297871d0aa2 0x22c200dc1570035 0x9ac00040fb81fa) (w 0x3fe16d800081fb 0x2080c2e10001 0xb1c00040418082 0x4260948000820b)))))) (q (q (q (q (q (w 0x2086c1270001 0x484000410f824a 0x45e16480008227 0x208dc2df0001) (w 0xb2c000411d823a 0x4860728260823f 0x2091c0e503ad 0xb1400041258812)) (q (w 0x3060608000824f 0x2094c2dd0001 0xb8c00041318586 0x4de5878000826b) (w 0x205ac0b50001 0x39412f413b9476 0x50e4a38000827f 0x20a2cc9d0001))) (q (q (w 0x12640004147901a 0x31e0638000829f 0x20abc3c50001 0x25c00041598786) (w 0x4660728118812f 0x201fc03f0001 0x26c0004005800a 0x5765e380008137)) (q (w 0x204fc09f0001 0x3940f04001958a 0x29c55785c081cb 0x2ca052c0db014a) (w 0x6c0aa40a786d6 0x1a60348a4a8167 0x11e44698993110d 0x36e03d84591312)))) (q (q (q (w 0x5865578bc10b75 0x234a0b1c0430891 0x28fc00c416794a6 0xa611080288033) (w 0xcca0b4cb53141d 0x23c20b5c2a70556 0x3d4139816b0052 0x1744504029838e)) (q (w 0x2a02ec17302d2 0xa607680c10052 0x5a6450857b02d9 0x217a0b5c2211051) (w 0x1c741c8801f0af6 0x28c37d41718a5e 0x2340b8825102b2 0x3b422586df01ee))) (q (q (w 0x319c06c40a381ea 0x18406d8479080e 0x2c07a80a3001a 0x3b407d843f0d9e) (w 0xa607981c70052 0x47a051c0bf02d1 0xe443848251059a 0x55405188a50d22)) (q (w 0x1cd401f80ed0016 0x1c742a8891d0896 0xa607980290a5e 0x8a01fc1bb10f5) (w 0xa4092402396ca 0xc2a05fc1170053 0x148c2aa80df085a 0x1c8c21485bb0512))))) (q (q (q (q (w 0xe4406185150c56 0x233c452882d0d22 0x41c00580a31182 0x1405c8939077a) (w 0x154448e844b0e4a 0x2fc076852f0e3a 0x36e09280f30052 0x247401780a3092d)) (q (w 0x2c08d855105f2 0x140a980ed011a 0x3cc05f80db024a 0x229414d88828147) (w 0x1741e440db919e 0x46c17c8229005e 0x1cd438680d7011a 0xe943cf405d8896))) (q (q (w 0x2c02e88dd110e 0x3b405f844b0dbe 0x17609280f30146 0x1c4450818710fd) (w 0x2fe030843f0db2 0x2fc46781491105 0x18408380ed027a 0xa407980a300ba)) (q (w 0x17607681548053 0x291463340298052 0x1ec21f85150db2 0x1f6409788a48147) (w 0xc7c114815f080e 0x3240e680170032 0x38c074804708ee 0x14bc38e82010896)))) (q (q (q (w 0x18ac31c80ca802f 0x1f1441686630ae6 0x12c63380dd01c2 0x1ec051814d0e46) (w 0x112c36f80b91272 0x66297871d0402 0x18a43cf85d301f1 0x1b0422586df07b6)) (q (w 0xfc2a88705087e 0x392023c44b0e1a 0x29a025c8d50106 0x13ec1108a69038e) (w 0x1c1445288a11146 0xa42051c0ed0aa2 0xdac0cb84691336 0x1fa445e83cf010e))) (q (q (w 0x189c11083d507ca 0xc7c19e8055038e 0x1a5404b814b039a 0x247422586df0172) (w 0x45408880ed0aa2 0x11cc02d40558146 0x15ec2aa84b90bf6 0x1c534405b919a)) (q (w 0x16c02a882b155e 0x28c07685510e0a 0x1bf42a340078922 0x16e10d802100ab) (w 0x7342d4831f00a9 0x189c2aa83510156 0x230446780c311aa 0x44408a80070fda)))))))) (q (q (q (q (q (q (q (w 0x154448e80970bd2 0x28c0fc80a301da 0xdc43428586800f 0x11dc23a82790242) (w 0x24c0f68a690b76 0x444416882b155e 0x640968407002e 0x28c003807b0402)) (q (w 0x15443828097077a 0x3cc076852f0e3a 0x48a003c1250052 0x1c5c0f785870ce6) (w 0x8842bd86790986 0x228c0d3879f00fe 0x21dc44e88a51142 0x5e225870d0dbe))) (q (q (w 0x235200ccc7510b9 0x15600c83db01b6 0x175409f853b004d 0x17ec27d81f104f6) (w 0x21fc63a88810c2e 0x3b401f804707c2 0x247422587350e1a 0x45425c86270aa2)) (q (w 0x30c0258882804f 0x7e40888115004e 0x154438280ed08a2 0x117c1e080ee804f) (w 0x38c08881150946 0x9c03d8139080e 0x2a3c1a8805502ca 0x95c00b86270972)))) (q (q (q (w 0x1b7c36786d90e0a 0x10fc2a880231272 0x49407680b90896 0xa400d80f3000e) (w 0x1a40b1400780ba 0x3b4003809b0086 0x6e0218074802f 0xa8c003809b002e)) (q (w 0x44c08e817a800f 0x8e59789ac802f 0x52c27c402789f6 0x13e2014c4b9083a) (w 0x884451403f8976 0x20b2023c8a51142 0x1ea025c82b02d6 0xab419940558a26))) (q (q (w 0x233202ec0c10552 0x11c00c89750642 0x7600e85148033 0x1a608681090d5d) (w 0xff203ac4c10bfd 0x207c4368989080e 0x21e21f86cf00f6 0x49c17c80490529)) (q (w 0x4940768343000e 0x3fc094805e8093 0x4d4080805e8127 0x244049858880bf) (w 0x1c024811f0002 0x4402682f88127 0x9f4138409781fa 0x2c40498131012e))))) (q (q (q (q (w 0x1260928049000e 0x1382020c041013e 0x207441087a30216 0x17c0ee40939056) (w 0x104015804880bf 0x208a020c1170057 0x38c04c87a3007e 0x1f1a01fc07b0a2a)) (q (w 0xd0c044806500aa 0x12404482f08093 0x41c003810d0212 0x15607680410056) (w 0x41c08e81130091 0x15ec26086208093 0x144c416882b1042 0x19403d8049011a))) (q (q (w 0xac0838007000a 0x15407683430082 0x55415386fa800b 0x10fc4b6802f00c6) (w 0x4740898030805f 0xbc0a04031800e 0x3b400280550082 0x10c0208140800b)) (q (w 0x54c0aa4005800a 0x2240768031011a 0xac0028041000e 0x14063809e800b) (w 0x174002c2a3024a 0xcac24d80f08057 0x328c05d8368805f 0x17c0278c790ef6)))) (q (q (q (w 0x244076813b059a 0x1c079802b0002 0x502018c0050552 0x2440088041809a) (w 0xac00380ed0686 0xa0408f40118062 0xac018801101fa 0xc613e811e8023)) (q (w 0x44c02b404381fe 0xba024c011023a 0x41401f402f867e 0xd0c0798049005e) (w 0x44083800701da 0x47408982f0805f 0xfc020812a807f 0x1c07683430122))) (q (q (w 0xac00880f3005e 0x13540fc8552807f 0x1ec08389c30152 0x24c21f86410e46) (w 0xfc00b80ed020e 0x46008802f01e6 0x4407680b30009 0x494003802b0112)) (q (w 0x53c08183ca8023 0x3b40928343013a 0x60c00d4017800e 0x460028011002e) (w 0x1400880450071 0x1b844544005800e 0x462608c00800f 0x303200bc1270711)))))) (q (q (q (q (q (w 0xa34451401b82a6 0xaac0a1402b850a 0x1e08d80f3000e 0x1c01580751149) (w 0x1904166811b011a 0x5ba003c0f3087e 0xac415582f90486 0x3012003c007023e)) (q (w 0xb3408d8c4d0056 0x1ec05b846c8057 0x105c2de850f02ce 0x47c05a8251017a) (w 0x5c07980070056 0x14076852f0e3a 0x328c5c88368800f 0x46c16682ad0ef6))) (q (q (w 0xabc3cb402b8252 0x20b462e87bb09c6 0x12b2015c11b0056 0x14bc31e828b17e6) (w 0xab40a2816e805f 0x10fc320802b023e 0x3cc076844b0e6a 0x2ffc00882028057)) (q (w 0x313408d82cd189e 0x20ac00a882c8023 0x150c41088230eb2 0x47c12882af005e) (w 0x3b4079802b0022 0x1e0028017000e 0x1dc3b6824d1991 0x5612a828a8023)))) (q (q (q (w 0xf541f980f305d5 0x3141f78319071e 0x154448e843f12da 0x7dc3e882d6802f) (w 0x3ac28e868d0c3e 0x7c43d84fb04ba 0x21403b80171102 0x154448e80150102)) (q (w 0x64c297871d0c7a 0x301c3ba4015800a 0x14d40428077110e 0x64c00a81670a3e) (w 0x560028551123a 0x1db41f783f307bd 0x54042807710fe 0x18242ff4015800a))) (q (q (w 0x4642b9882304ee 0x10a4056808100fa 0x2abc4188bc10b7a 0x1f14412882902c2) (w 0x1c9448e871d002a 0x3b422585510a5e 0xdda00bc007000a 0x11b42378783063e)) (q (w 0x33c071807b030a 0xbaa00fc0050326 0xae1e883d507e6 0x31418c801f051d) (w 0x14bc31e8551123a 0xa3a00fc0050326 0x32142f9834f00b6 0x220443d87d109f6))))) (q (q (q (q (w 0x64c042807d003e 0x154448e85e90b2a 0x7e002852f0c7a 0xfcc12382090b59) (w 0x4443f876d17f6 0x1400f808500ee 0x46003801701da 0x1ce452783f3004d)) (q (w 0x154448e80ed1056 0x1c00280111052 0x150c07180d28023 0x14297863d00c2) (w 0x1e4c51c88d2802f 0x4dc5fd82ab055a 0x1c2258725002e 0x1e12003c01100c2))) (q (q (w 0xc2008c93d0452 0x19ec0088017838e 0x3ea008c0ff0aa2 0x15ec079804702da) (w 0x2282013c8cf119a 0x18d4079821b07f2 0x9c0e581d302ea 0x2334469857b12b6)) (q (w 0x443f288b9119e 0x1c3421f864104ea 0x82008c2a90896 0x5c0254027869e) (w 0x14076801101fe 0xaa400a4011800e 0x560768011000e 0xc7c2b482190be5)))) (q (q (q (w 0xfcc1e783d106d6 0x15443828739149e 0x544158aaf1052 0x46002801101da) (w 0x1c3c2824f1525 0x1bc00c40158022 0x10c0e3807301c6 0x18400680070306)) (q (w 0x10fc36780110a86 0x1e002801501da 0x46156814510f9 0xd4155803d0065) (w 0x1a406888ae802b 0x21fc3b68793002a 0x3540678077010a 0x1904391807b0a2a))) (q (q (w 0x560838005087e 0x1d4c3ba853d0041 0x2c1f98c850be6 0x5e1f78193071e) (w 0xc6400b82a9003d 0x64c2a8891d018a 0x9c28f4017800a 0x24743f680c313e6)) (q (w 0x1de200cc1930aa2 0xc7c010846f092a 0x2c64285f30a72 0x7e0c980d5019e) (w 0x2b0c285853b0a39 0x13ec64281a501ea 0x5c00c801f0016 0x740428551123a))))))) (q (q (q (q (q (w 0x14bc38e80a500ee 0x1c8c03d807d0a2a 0x64c083843f0c82 0x1400380ed002a) (w 0x321401385f2802f 0x64c00b88810fa2 0x2142a8891d002a 0x41c076807d0a2a)) (q (w 0x148a00ac005000e 0x84c2cf836b1556 0x12c2bd8a690432 0x1bdc225870d105a) (w 0x2abc29f87030a5e 0x8a00bc82b1052 0x1d6440e801707e6 0x2abc4148077010a))) (q (q (w 0x3b429786f7002a 0xbec0324015800a 0x14543918300802f 0x21e200cc0b91272) (w 0xaa4008401d8386 0x144d980850023 0x30340798a8a803f 0x221c63a8621000a)) (q (w 0x14076801f010a 0x42c2608094803f 0x3cc2c0887708e6 0x112c39280510a6a) (w 0x8400e807a8043 0x1d2444383390f56 0x1b44d9808502ae 0x25b41a18015003e)))) (q (q (q (w 0x760768005087e 0x23c19781bd0115 0x21c436834d08a6 0x1ec297871d01d2) (w 0xf5410985b2803f 0x1c342bd85f10b3a 0x107445940218896 0x3cc01087ed114a)) (q (w 0x146415680510a6a 0x3cc00f4021877a 0x20403e83bd0a32 0x640a5800b0042) (w 0x3b41a1801700f6 0x2e0028015003a 0x1b7c03b831f0055 0xb4036844b010e))) (q (q (w 0x2c07680f30686 0x2e00a801d000a 0x208c07980291041 0x1ec1de87c50a32) (w 0x5400e8025050e 0x232005c2a30016 0x51403540158036 0x32945f640178ea2)) (q (w 0xabc0ae87270486 0x6615682a9002e 0x14d42c6401b8016 0x1c94043831f0a5a) (w 0x39c00685cf0896 0x2c03080f30036 0x5a00dc0ed0686 0x56c12782ab0f0a))))) (q (q (q (q (w 0x2a4c01b40178ea2 0x5e00b815702ba 0x1d4404280110029 0x6c0038005021e) (w 0xaac1d340158016 0xec0a380af054e 0x26cc04286e50022 0x5406c843f0db2)) (q (w 0x1842a180e3001a 0x6c00380050016 0x46151800b002e 0x1640a8800316bd) (w 0x21c18f80ed0686 0x3400c82a30022 0xe002800b01e6 0x229444d80711151))) (q (q (w 0x245c0f940159142 0x12fc1be88af11da 0x4cc066834d0866 0x542b88a61148a) (w 0x1b643678019010e 0x14bc38e8201087e 0x150c071807d001a 0x1c08380610546)) (q (w 0x1407980030546 0x5c00883bd0016 0x3cc0e640038016 0xc092400581da) (w 0xa003c0090007 0x3c00140098606 0x3600980028017 0x282007c7cd0005)))) (q (q (q (w 0x460058007001a 0x19a009c9b90005 0x400181b90492 0xc8427f40018012) (w 0x20c07285730de2 0x1b6438182cf00fe 0x214c21f853f0d9e 0x4c076800110ce)) (q (w 0x146442780f310ae 0x492000c00f0006 0x1c0c07988570bbe 0x213c07688670a7e) (w 0xc00088630d76 0x6003800b001a 0x1e44dc805314ad 0xc0088001109e))) (w 0x2c0048005000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h55 h59 h61 h62 h79 h80 h92 h95 h96 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577395 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4022,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1108 82),Z2065,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z4109,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,(R u92 (R u82 Z1325 82) 92),Z2236,Z3546⟩,⟨Z606,(R u34 (R u1 Z1669 1) 34),Z2525,Z3801⟩,⟨(R u82 Z909 82),Z1880,(R u62 Z2761 62),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1178 u71 71) u119 119),Z2106,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R u1 Z414 1),Z4127,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 (R u92 Z1426 92) 96),Z2285,Z3596⟩,⟨Z652,Z1751,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨Z952,(R u34 Z1918 34),(R Z2884 u55 55),Z3943⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,Z1218,(R u98 Z2151 98),Z3337⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,(R Z1473 u61 61),(R u62 Z2339 62),Z3686⟩,⟨(R Z723 u80 80),Z1792,Z2664,Z3880⟩,⟨(R u82 Z1009 82),(R u7 Z1962 7),(R (R Z2938 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4091,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1256,Z2198,Z3463⟩,⟨(R u15 Z530 15),Z1532,(R u63 Z2396 63),Z3759⟩,⟨Z830,(R u98 Z1829 98),Z2710,Z3906⟩,⟨Z1063,Z2025,Z2995,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),Z2077,(R u62 Z3194 62)⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,Z1355,Z2242,Z3560⟩,⟨(R u15 Z621 15),(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),Z1892,Z2776,Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2116,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z423 1),Z4131,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 (R u92 Z1433 92) 96),(R Z2302 u61 61),Z3633⟩,⟨Z664,Z1765,Z2630,Z3860⟩,⟨Z964,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4062,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u96 Z1225 96),(R u98 Z2158 98),Z3385⟩,⟨⟨Z498,Z4149,Z498,Z498⟩,(R u125 Z1493 125),Z2344,Z3716⟩,⟨(R u15 (R u7 Z729 7) 15),Z1799,Z2678,Z3884⟩,⟨Z1025,Z1985,(R u125 Z2957 125),Z3985⟩⟩,⟨⟨⟨Z281,Z4095,Z281,Z281⟩,Z1265,(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨Z547,(R Z1551 u126 126),Z2446,Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),(R (R Z2726 u55 55) u61 61),Z3910⟩,⟨Z1074,Z2031,Z3071,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2088,(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z4118,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R Z1367 u59 59),Z2257,Z3577⟩,⟨(R u15 Z631 15),(R u98 Z1731 98),(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨Z934,Z1901,(R Z2801 u126 126),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1203 u32 32),(R u34 Z2125 34),Z3319⟩,⟨⟨(R u65 Z437 65),(R Z4136 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1444 92),(R Z2324 u111 111),Z3641⟩,⟨(R Z670 u79 79),Z1770,(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R Z2911 u128 128),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4081,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,Z2170,Z3432⟩,⟨⟨(R u15 Z513 15),Z4155,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u62 Z1507 62),Z2364,Z3733⟩,⟨(R u15 Z779 15),(R u34 Z1810 34),Z2682,Z3896⟩,⟨Z1038,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2968,Z3993⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4099,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨(R Z559 u79 79),(R u63 Z1571 63),Z2456,Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2736,Z3914⟩,⟨(R u18 Z1081 18),Z2044,(R (R Z3094 u28 28) u59 59),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1141 7),Z2094,(R u63 Z3235 63)⟩,⟨⟨(R Z405 u80 80),Z4122,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1393 u95 95) u123 123),Z2269,Z3591⟩,⟨Z638,(R u98 Z1739 98),Z2594,Z3833⟩,⟨Z938,(R u34 Z1910 34),Z2872,Z3937⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R u96 Z1213 96),(R u34 Z2135 34),Z3327⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1464,(R u62 Z2332 62),Z3661⟩,⟨(R Z719 u80 80),Z1781,Z2653,Z3875⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1950 98),Z2932,Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4085 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,(R Z2191 u59 59),Z3456⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R u62 Z1519 62),(R u63 Z2385 63),Z3739⟩,⟨(R u15 Z786 15),(R u34 Z1815 34),Z2697,Z3901⟩,⟨Z1046,Z2016,(R u62 Z2977 62),Z3997⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),(R Z4105 u112 112),(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,(R u18 Z1297 18),Z2229,Z3525⟩,⟨(R Z590 u28 28),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2488,Z3789⟩,⟨(R u82 Z902 82),Z1872,Z2753,Z3920⟩,⟨(R u18 Z1094 18),(R Z2058 u112 112),(R (R Z3118 u123 123) u128 128),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4023,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z2067,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z4110,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,(R u92 (R u82 Z1328 82) 92),Z2239,Z3547⟩,⟨(R u92 Z607 92),(R u98 (R u65 Z1689 65) 98),Z2537,Z3803⟩,⟨(R u82 Z910 82),Z1881,(R u62 Z2762 62),Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4041 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2112,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R u1 Z417 1),Z4128,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 (R u92 Z1427 92) 96),(R Z2297 u61 61),Z3613⟩,⟨Z653,Z1752,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z961,(R u34 Z1922 34),Z2898,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4059,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u96 Z1222 96),(R u98 Z2152 98),Z3339⟩,⟨⟨Z489,Z4146,Z489,Z489⟩,(R u125 Z1480 125),(R u62 Z2341 62),Z3697⟩,⟨(R u15 Z725 15),Z1794,Z2665,Z3881⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u7 Z1965 7),Z2946,Z3982⟩⟩,⟨⟨⟨Z275,Z4092,Z275,Z275⟩,Z1259,Z2200,Z3465⟩,⟨(R u15 Z531 15),Z1534,(R u63 (R u15 Z2398 15) 63),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3907⟩,⟨Z1064,Z2026,Z3007,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4027,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),Z2080,(R u62 Z3195 62)⟩,⟨⟨Z391,(R Z4115 u112 112),Z391,Z391⟩,(R (R Z1363 u28 28) u59 59),Z2243,Z3572⟩,⟨(R u15 Z622 15),(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z917,Z1893,Z2782,Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1186,Z2117,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z424 1),(R Z4133 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 (R u92 Z1437 92) 96),(R u125 Z2308 125),Z3635⟩,⟨(R Z666 u79 79),Z1766,Z2636,Z3861⟩,⟨Z965,(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4063,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u96 Z1226 96),(R u98 Z2160 98),Z3412⟩,⟨⟨(R Z506 u66 66),Z4150,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1494 u95 95),(R u62 Z2345 62),Z3718⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1800 34),Z2679,Z3885⟩,⟨Z1027,(R (R Z2005 u111 111) u119 119),(R Z2962 u123 123),Z3986⟩⟩,⟨⟨⟨Z287,Z4096,Z287,Z287⟩,Z1267,(R Z2218 u111 111),Z3495⟩,⟨Z548,(R u63 Z1566 63),Z2448,Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R u125 Z2731 125),Z3911⟩,⟨Z1075,Z2040,Z3085,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),Z2089,(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R Z402 u71 71),Z4119,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u92 Z1369 92),Z2258,Z3578⟩,⟨(R u15 Z632 15),(R u98 Z1732 98),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z935,Z1903,(R Z2804 u126 126),Z3934⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4051,(R Z139 u71 71),(R Z139 u71 71)⟩,(R Z1208 u32 32),(R u34 Z2128 34),Z3321⟩,⟨⟨(R u65 Z443 65),(R Z4137 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,Z2329,Z3642⟩,⟨Z694,Z1777,(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),Z2912,Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4082,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,Z2172,Z3437⟩,⟨⟨(R u15 Z517 15),Z4156,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1508,(R (R Z2376 u112 112) u126 126),Z3735⟩,⟨(R u15 Z781 15),(R u34 Z1811 34),Z2690,Z3898⟩,⟨Z1039,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2969,Z3994⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4100,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1286,Z2223,Z3517⟩,⟨(R Z564 u79 79),(R u63 (R u15 Z1572 15) 63),Z2458,Z3784⟩,⟨(R u18 Z890 18),Z1866,(R u125 Z2743 125),Z3915⟩,⟨(R u18 Z1083 18),Z2047,(R (R Z3096 u28 28) u59 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1151 u55 55),Z2097,(R u63 Z3236 63)⟩,⟨⟨Z406,(R Z4124 u112 112),Z406,Z406⟩,(R u96 (R u92 Z1421 92) 96),(R Z2271 u112 112),Z3593⟩,⟨Z643,(R u98 Z1742 98),Z2598,Z3835⟩,⟨Z940,(R u34 Z1911 34),(R Z2880 u55 55),Z3938⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,Z1215,(R u34 Z2137 34),Z3328⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1469 u61 61),Z2333,Z3663⟩,⟨(R Z720 u80 80),Z1789,Z2654,Z3876⟩,⟨(R u82 Z999 82),Z1955,(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4086 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,(R Z2193 u59 59),Z3458⟩,⟨⟨(R u15 Z524 15),Z4162,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u96 Z1527 96),(R u63 Z2390 63),Z3741⟩,⟨Z790,(R u98 Z1826 98),Z2699,Z3902⟩,⟨Z1051,Z2019,(R u62 Z2978 62),Z3998⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4106,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1306 18),Z2230,Z3540⟩,⟨(R u92 Z594 92),(R u34 (R u1 Z1663 1) 34),Z2499,Z3792⟩,⟨(R u82 Z903 82),Z1874,(R u62 Z2755 62),Z3921⟩,⟨(R u18 Z1095 18),(R Z2059 u112 112),(R u127 (R u125 Z3161 125) 127),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z2070,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z4111,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,(R u92 (R u82 Z1329 82) 92),Z2240,Z3553⟩,⟨(R Z613 u80 80),(R u98 (R u65 Z1692 65) 98),Z2539,Z3806⟩,⟨(R u82 Z912 82),Z1882,(R u62 Z2767 62),Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2114,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u1 Z420 1),Z4129,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1430 92),(R Z2299 u61 61),Z3620⟩,⟨Z654,Z1763,Z2623,Z3858⟩,⟨Z962,(R u34 Z1924 34),Z2901,Z3945⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4060,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 Z1223 96),(R u98 Z2154 98),Z3341⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R u125 Z1482 125),Z2342,Z3703⟩,⟨(R u15 (R u7 Z726 7) 15),Z1795,Z2671,Z3882⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u7 Z1971 7),(R u125 Z2955 125),Z3983⟩⟩,⟨⟨⟨Z276,Z4093,Z276,Z276⟩,Z1260,Z2205,Z3467⟩,⟨Z536,(R u96 Z1538 96),(R u63 (R u15 Z2401 15) 63),Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3908⟩,⟨Z1071,Z2028,(R Z3016 u126 126),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4028,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),Z2083,(R u62 Z3196 62)⟩,⟨⟨Z395,Z4116,Z395,Z395⟩,(R (R Z1364 u28 28) u59 59),Z2252,Z3574⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z922,Z1894,Z2783,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,(R u34 Z2119 34),Z3317⟩,⟨⟨(R u1 Z426 1),(R Z4134 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 (R u92 Z1438 92) 96),(R u125 Z2319 125),Z3637⟩,⟨(R Z667 u79 79),Z1768,(R (R Z2641 u119 119) u123 123),Z3862⟩,⟨Z966,(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4079,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,(R u98 Z2163 98),Z3417⟩,⟨⟨(R Z509 u66 66),Z4153,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1500,(R u62 Z2349 62),Z3719⟩,⟨(R u15 Z747 15),(R u34 Z1801 34),Z2680,Z3886⟩,⟨Z1032,(R (R Z2006 u71 71) u111 111),Z2965,Z3990⟩⟩,⟨⟨⟨Z288,Z4097,Z288,Z288⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨Z554,(R u63 Z1568 63),Z2450,Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R u125 Z2734 125),Z3912⟩,⟨Z1076,Z2041,(R Z3092 u59 59),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4032,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u7 Z1135 7),Z2091,(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z4120,(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,(R u92 Z1370 92),Z2259,Z3579⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z936,Z1905,Z2859,Z3935⟩⟩,⟨⟨⟨Z172,Z4052,Z172,Z172⟩,(R u96 Z1210 96),(R u34 Z2131 34),Z3323⟩,⟨⟨(R u65 Z446 65),(R Z4138 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1452,Z2330,Z3644⟩,⟨Z695,Z1778,Z2647,Z3873⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z2920,Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4083,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1239,Z2174,Z3439⟩,⟨⟨(R u15 Z518 15),Z4158,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u62 Z1509 62),(R (R Z2378 u112 112) u126 126),Z3737⟩,⟨(R u15 Z782 15),(R u34 Z1812 34),Z2691,Z3899⟩,⟨Z1043,Z2011,(R u62 Z2971 62),Z3995⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4103,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,Z1288,Z2224,Z3521⟩,⟨Z565,(R u63 (R u15 Z1573 15) 63),Z2459,Z3786⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,(R u125 Z2746 125),Z3916⟩,⟨(R u18 Z1087 18),Z2053,(R u92 Z3112 92),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1156,Z2102,(R u63 Z3246 63)⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1424 92),(R Z2275 u112 112),Z3594⟩,⟨Z650,(R u98 (R Z1745 u66 66) 98),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z941,(R u34 Z1916 34),(R Z2881 u55 55),Z3941⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4056 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1216 96),(R u98 Z2145 98),Z3333⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1470 u61 61),(R u62 Z2335 62),Z3670⟩,⟨(R Z721 u80 80),Z1790,Z2655,Z3877⟩,⟨(R u82 Z1000 82),Z1958,(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4089,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,(R Z2195 u59 59),Z3460⟩,⟨⟨(R u15 Z525 15),Z4163,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u96 Z1528 96),(R u63 (R u15 Z2392 15) 63),Z3756⟩,⟨Z792,(R u98 Z1827 98),Z2700,Z3904⟩,⟨Z1052,Z2020,Z2989,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4107,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,(R u92 (R u82 Z1316 82) 92),Z2233,Z3543⟩,⟨(R u92 Z599 92),(R u34 (R u1 Z1666 1) 34),Z2511,Z3793⟩,⟨(R u82 Z906 82),Z1875,Z2756,Z3922⟩,⟨(R u82 Z1103 82),(R Z2063 u112 112),(R u127 (R u125 Z3162 125) 127),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4025 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),Z2076,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R u7 Z323 7),Z4112,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1341,Z2241,Z3559⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),Z2541,Z3813⟩,⟨(R u82 Z914 82),Z1886,(R u62 Z2768 62),Z3928⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2115,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z421 1),Z4130,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 (R u92 Z1432 92) 96),(R Z2300 u61 61),Z3632⟩,⟨Z663,Z1764,Z2624,Z3859⟩,⟨Z963,(R u98 Z1932 98),Z2904,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4061,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1224,(R u98 Z2157 98),Z3375⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,(R u125 Z1492 125),(R u62 Z2343 62),Z3706⟩,⟨(R u15 Z727 15),Z1796,Z2673,Z3883⟩,⟨Z1023,(R Z1979 u55 55),(R u125 Z2956 125),Z3984⟩⟩,⟨⟨⟨Z277,Z4094,Z277,Z277⟩,Z1264,Z2211,Z3488⟩,⟨Z542,(R u96 Z1540 96),(R u63 (R u15 Z2402 15) 63),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨Z1072,Z2029,(R Z3017 u126 126),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4029,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1121 82),Z2086,(R u62 Z3197 62)⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4117,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R (R Z1366 u28 28) u59 59),Z2253,Z3575⟩,⟨(R u15 Z630 15),(R u98 Z1730 98),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨Z926,Z1900,Z2795,Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,(R u34 Z2122 34),Z3318⟩,⟨⟨(R u65 Z434 65),(R Z4135 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 (R u92 Z1439 92) 96),(R u125 Z2322 125),Z3639⟩,⟨(R Z668 u79 79),Z1769,(R (R Z2642 u119 119) u123 123),Z3863⟩,⟨Z967,(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4080,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1228 96),Z2166,Z3424⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1506,Z2362,Z3722⟩,⟨(R u15 Z778 15),(R u34 Z1802 34),Z2681,Z3895⟩,⟨Z1037,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u62 Z2966 62),Z3992⟩⟩,⟨⟨⟨Z293,Z4098,Z293,Z293⟩,Z1282,(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z558,(R u63 (R u15 Z1569 15) 63),Z2453,Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R u125 Z2735 125),Z3913⟩,⟨(R u18 Z1077 18),Z2043,(R (R Z3093 u28 28) u59 59),Z4010⟩⟩⟩,⟨⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z1140,Z2093,(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z4121,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,(R u92 Z1375 92),Z2265,Z3589⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨Z937,(R u34 Z1906 34),Z2871,Z3936⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,Z1212,(R u34 Z2134 34),Z3325⟩,⟨⟨(R u65 Z447 65),(R Z4139 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1455,Z2331,Z3651⟩,⟨(R Z718 u80 80),Z1780,Z2652,Z3874⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z2922,Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4084,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,Z2179,Z3445⟩,⟨⟨(R u15 Z519 15),Z4159,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u62 Z1510 62),(R (R Z2379 u112 112) u126 126),Z3738⟩,⟨(R u15 Z784 15),(R u34 Z1813 34),Z2696,Z3900⟩,⟨Z1044,Z2013,(R u62 Z2972 62),Z3996⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4104,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R u18 Z1293 18),Z2228,Z3524⟩,⟨(R Z588 u28 28),(R u96 (R u92 Z1643 92) 96),Z2460,Z3787⟩,⟨(R u82 Z901 82),Z1868,(R Z2749 u119 119),Z3918⟩,⟨(R u18 Z1089 18),Z2056,(R u92 Z3117 92),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4039,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1177 u95 95) u119 119),Z2103,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z411 1),Z4126,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 (R u92 Z1425 92) 96),Z2276,Z3595⟩,⟨Z651,Z1746,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z950,(R u34 Z1917 34),(R Z2883 u55 55),Z3942⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4057,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1217 96),(R u98 Z2148 98),Z3335⟩,⟨⟨(R Z484 u2 2),Z4144,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1471 u61 61),(R u62 Z2337 62),Z3680⟩,⟨Z722,Z1791,Z2656,Z3879⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1959,(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4090,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1254,(R Z2196 u59 59),Z3462⟩,⟨⟨(R u15 Z529 15),Z4165,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u96 Z1529 96),(R u63 Z2394 63),Z3758⟩,⟨Z795,(R u98 Z1828 98),Z2706,Z3905⟩,⟨Z1053,Z2021,Z2994,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4108,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,(R u82 Z1319 82),Z2235,Z3545⟩,⟨(R u92 Z605 92),(R u34 (R u1 Z1668 1) 34),Z2512,Z3799⟩,⟨(R u82 Z907 82),Z1877,Z2757,Z3923⟩,⟨(R u82 Z1107 82),Z2064,(R u127 (R u125 Z3163 125) 127),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
