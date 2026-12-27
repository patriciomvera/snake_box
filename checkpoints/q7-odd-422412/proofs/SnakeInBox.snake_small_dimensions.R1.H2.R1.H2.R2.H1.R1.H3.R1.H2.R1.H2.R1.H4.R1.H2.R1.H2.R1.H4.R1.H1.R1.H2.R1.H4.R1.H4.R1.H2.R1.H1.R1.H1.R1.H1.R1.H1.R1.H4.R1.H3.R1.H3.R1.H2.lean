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
private def s2577395 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879702701) (lf 66526426865689) (lf 3539287)) (node (lf 114361021636744) (lf 33539064422427) (lf 893029) (lf 119856431841296)) (node (lf 102814874558611) (lf 127008023044231) (lf 1080994217999302828) (lf 16241680498)) (node (lf 127005338427527) (lf 16174948559) (lf 3227907) (lf 126457662455886))) (node (node (lf 2617434119) (lf 1466419) (lf 1794139) (lf 3359083)) (node (lf 15944596496403) (lf 12685107357) (lf 127558852821190) (lf 113259898847256)) (node (lf 121506572181645) (lf 50033081294923) (lf 1666395641519816754) (lf 136351119769646)) (node (lf 1400875) (lf 63228026183699) (lf 3490079) (lf 128657491050586))) (node (node (lf 614411) (lf 8929061900174174208146) (lf 6241869901) (lf 3252619)) (node (lf 3691175943) (lf 680003) (lf 132506789404841) (lf 113260167282716)) (node (lf 1335331) (lf 6241787981) (lf 2039929) (lf 113262180548666)) (node (lf 8633913990596238000266) (lf 6241820755) (lf 3309875) (lf 133056342933606))) (node (node (lf 918828892453707914) (lf 100617327796375) (lf 14765719760) (lf 3408255)) (node (lf 10330573015638421454856) (lf 1026937276964864194) (lf 15906726091) (lf 1597475)) (node (lf 1876137) (lf 114363102478534) (lf 7852630109) (lf 1876035)) (node (lf 26941189349415) (lf 12617996333166656798742) (lf 3293509) (lf 26941189349415)))) (node (node (node (lf 1138823) (lf 132503030849705) (lf 119311441764505) (lf 3490139)) (node (lf 5570224147) (lf 11584834533905444192282) (lf 1941733) (lf 128652524994576)) (node (lf 120409073885339) (lf 1646665) (lf 13577380161132188794928) (lf 102266258800686)) (node (lf 8486285992611741450374) (lf 14027432081) (lf 3449251) (lf 136353267253326))) (node (node (lf 13355901063) (lf 32439284424723) (lf 12765570287955625001034) (lf 3539307)) (node (lf 117108525670547) (lf 12684992669) (lf 127008761233574) (lf 126454038577176)) (node (lf 990895282651873420) (lf 58829979607051) (lf 16309313747) (lf 113261912113206)) (node (lf 58827026554891) (lf 133605092925651) (lf 3326245) (lf 15435874405))) (node (node (lf 13624254603) (lf 1482931) (lf 14832853197) (lf 3449251)) (node (lf 118207768879239) (lf 1728707) (lf 132506789159081) (lf 15369207836)) (node (lf 811043) (lf 15906480331) (lf 1693423836756508760) (lf 15369453626)) (node (lf 7315234859) (lf 14832804051) (lf 3473719) (lf 136355146301546))) (node (node (lf 647185) (lf 1499305) (lf 14765719760) (lf 3539327)) (node (lf 14563877001) (lf 56630687948871) (lf 1062978719843958954) (lf 14362001443)) (node (lf 1026919682631073954) (lf 13960339654) (lf 1711438234930348092) (lf 15704342595)) (node (lf 11142112670088899674150) (lf 119311441649815) (lf 3342667) (lf 11142112670088899674150)))) (node (node (node (lf 1204363) (lf 11879686289) (lf 136903762043081) (lf 3162467)) (node (lf 12013707411) (lf 846779546229620890) (lf 57731273252903) (lf 85772107743256)) (node (lf 981886983818403986) (lf 14564270279) (lf 132506990739632) (lf 117659421818926)) (node (lf 7046832169) (lf 8855378520966094717072) (lf 3383707) (lf 126458199326806))) (node (node (lf 40133852274697) (lf 92487031319405306755432466) (lf 121510733439179) (lf 3457393)) (node (lf 954862087519248530) (lf 516155) (lf 62129454243881) (lf 136349643374616)) (node (lf 221207) (lf 113813212455051) (lf 66528306159669) (lf 15369420854)) (node (lf 102816082665643) (lf 133605361377491) (lf 3244331) (lf 16107044965))) (node (node (lf 909820593553113227) (lf 1499191) (lf 995415378645057692) (lf 3219847)) (node (lf 819738705199775878) (lf 1679555) (lf 9150634525732254580904) (lf 133051376877596)) (node (lf 1859747) (lf 14027432077) (lf 1990891) (lf 133053390143546)) (node (lf 15906218155) (lf 14564368533) (lf 3391803) (lf 15906218155))) (node (node (lf 385031) (lf 2039989) (lf 106994141352965631956762658) (lf 10939924496)) (node (lf 6107144219) (lf 118211393167559) (lf 7315742797) (lf 1876003)) (node (lf 30239724199943) (lf 62127843434513) (lf 778303) (lf 16241279043)) (node (lf 11812593834) (lf 118761685926038) (lf 3490127) (lf 11812593834)))) (node (node (node (lf 1597587) (lf 16174686377) (lf 16711885001) (lf 3424615)) (node (lf 12013756563) (lf 4094124061) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 1990771) (lf 126455514972206)) (node (lf 1450153) (lf 63228026200147) (lf 3375389) (lf 136353804124246))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 14698569931) (lf 3391859)) (node (lf 30238247673863) (lf 1548465) (lf 66528037642281) (lf 100066027552796)) (node (lf 2214830105) (lf 8634058123378647646346) (lf 136905641320661) (lf 133053121708086)) (node (lf 129204361715851) (lf 8929206032956583854226) (lf 3440943) (lf 16643981413))) (node (node (lf 95118293082253) (lf 1396149973036613654) (lf 6376054863) (lf 3441021)) (node (lf 963870385950048390) (lf 1876169) (lf 1630362445917470794) (lf 12214255651)) (node (lf 1417379) (lf 52232104534087) (lf 1925307) (lf 14362001475)) (node (lf 12684992653) (lf 1761367) (lf 3350935) (lf 12684992653))) (node (node (lf 114910844559501) (lf 2039961) (lf 8929278099347788546210) (lf 9664225296)) (node (lf 3959644171) (lf 118210990497927) (lf 132507057873101) (lf 15704809578)) (node (lf 96218610196615) (lf 114912858316945) (lf 8658034801) (lf 117661569302606)) (node (lf 62125695688749) (lf 1777753) (lf 3408215) (lf 62125695688749))))) (node (node (node (node (lf 286727) (lf 97318524526737) (lf 66526426767385) (lf 3359067)) (node (lf 936845489248239752) (lf 11584834534455804051498) (lf 958565) (lf 9664503824)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 1974385) (lf 16643981347)) (node (lf 127005875298439) (lf 14027448465) (lf 3293443) (lf 128656685744206))) (node (node (lf 10134560903) (lf 32439284441139) (lf 52233044189267) (lf 3391851)) (node (lf 29139004497941) (lf 103916399665309) (lf 127558852821158) (lf 117657945423896)) (node (lf 846763051944411276) (lf 58829979623499) (lf 1666395641519685682) (lf 102266795671606)) (node (lf 32438747504683) (lf 102157552558725185994768402) (lf 3522847) (lf 131956025983066))) (node (node (lf 5033517067) (lf 1482805) (lf 6241869853) (lf 3375481)) (node (lf 5838659591) (lf 811075) (lf 136904835915977) (lf 117658213859356)) (node (lf 319523) (lf 7315628109) (lf 13872528070710125199448) (lf 117660227125306)) (node (lf 8633913991695749628042) (lf 7852466261) (lf 3359031) (lf 136354877866086))) (node (node (lf 5301739531) (lf 100617260679318) (lf 1802456) (lf 3441023)) (node (lf 10268893321) (lf 1630279) (lf 15906726059) (lf 1597603)) (node (lf 1482925) (lf 114363102478534) (lf 7852499005) (lf 1876163)) (node (lf 3288719403) (lf 12617996332616565440534) (lf 3342661) (lf 3288719403)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 14564384969) (lf 3539291)) (node (lf 3422773267) (lf 12685107379) (lf 2007269) (lf 131951059927056)) (node (lf 120409073868947) (lf 7047028807) (lf 13577380161131920359472) (lf 11677491246)) (node (lf 8486322021408760414342) (lf 16174948553) (lf 3482023) (lf 119861129461846))) (node (node (lf 13356032135) (lf 63225878470707) (lf 12765570287955625000986) (lf 3375473)) (node (lf 99516339658901) (lf 851282596235411612) (lf 1908841) (lf 128653061865496)) (node (lf 990895282651824268) (lf 99739700883462732043010058) (lf 1099011914909499570) (lf 117659958689846)) (node (lf 58827831861259) (lf 118211795902611) (lf 3309863) (lf 15436914790))) (node (node (lf 11476885643) (lf 1548469) (lf 14832853149) (lf 3473785)) (node (lf 118209782161559) (lf 1859779) (lf 136904835670185) (lf 126454307012636)) (node (lf 1368227) (lf 13758980237) (lf 16712114393) (lf 126456320278586)) (node (lf 7315267629) (lf 16443416787) (lf 3506487) (lf 133057014022256))) (node (node (lf 5301985297) (lf 1499289) (lf 1859683) (lf 83572547584016)) (node (lf 972861642219094152) (lf 47834057990151) (lf 1941613) (lf 14362632278)) (node (lf 1368103) (lf 13893189830) (lf 1711438234393477180) (lf 15705071722)) (node (lf 97318524510375) (lf 118211661586583) (lf 3359055) (lf 97318524510375)))) (node (node (node (lf 1335435) (lf 16174686381) (lf 136903762043033) (lf 3309923)) (node (lf 10403111059) (lf 1548349) (lf 1612345848116297798) (lf 10200834072)) (node (lf 981886983818403978) (lf 15638012103) (lf 132506990543024) (lf 119858445107246)) (node (lf 11879653543) (lf 1728595) (lf 3375385) (lf 128657222615126))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 14832853203) (lf 3482023)) (node (lf 1237015) (lf 4228309039) (lf 66527500755017) (lf 10469269532)) (node (lf 778267) (lf 129207314800843) (lf 7852679221) (lf 126456051843126)) (node (lf 129204361732267) (lf 120410953375891) (lf 3309867) (lf 16108003440))) (node (node (lf 15944059559947) (lf 30239992635415) (lf 6376087639) (lf 3375485)) (node (lf 963853893275631750) (lf 1745091) (lf 9150666052578913616040) (lf 136349911810076)) (node (lf 368681) (lf 15906611405) (lf 1990875) (lf 136351925076026)) (node (lf 12685025453) (lf 16443482325) (lf 3440955) (lf 12685025453))) (node (node (lf 647175) (lf 16711590041) (lf 133606435250403) (lf 95667175669776)) (node (lf 50031738724379) (lf 127007486189767) (lf 7315742765) (lf 15435874339)) (node (lf 56628540203047) (lf 62127843418129) (lf 210015311609918) (lf 16241942642)) (node (lf 11812593830) (lf 972895731106496662) (lf 3162451) (lf 11812593830)))) (node (node (node (lf 873787397950750854) (lf 132503030800529) (lf 14564270233) (lf 3457383)) (node (lf 14161240211) (lf 4094074909) (lf 128108608643271) (lf 102264782405656)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 64329148424243) (lf 128654538260526)) (node (lf 15637815465) (lf 63228026216531) (lf 3522845) (lf 14630559834))) (node (node (lf 1138699) (lf 6863008549520194945170) (lf 990912328639266970) (lf 3424627)) (node (lf 47832447000599) (lf 1540272) (lf 108807751488355205353373736) (lf 102265050841116)) (node (lf 2214830097) (lf 1679437) (lf 136905641320629) (lf 136351656640566)) (node (lf 6862972516324592599178) (lf 8929206034056095482002) (lf 3457327) (lf 16644874360))) (node (node (lf 112710479126669) (lf 11437260579116744491030) (lf 778327) (lf 3473789)) (node (lf 48929945346069) (lf 1745101) (lf 1630362445917470762) (lf 12215148598)) (node (lf 1482915) (lf 5302214727) (lf 1794235) (lf 14362894422)) (node (lf 15906349229) (lf 48934106587207) (lf 3547567) (lf 15906349229))) (node (node (lf 96766755176584) (lf 1116992775226982552) (lf 1876069) (lf 13087408144)) (node (lf 6107127819) (lf 127008023109831) (lf 132507057873069) (lf 16107044899)) (node (lf 127005338443943) (lf 14027448521) (lf 3162371) (lf 119860592590926)) (node (lf 62125695688745) (lf 66526426882133) (lf 3424599) (lf 62125695688745))))) (node (node (node (node (lf 548871) (lf 132503030849709) (lf 14564384981) (lf 3391835)) (node (lf 1204243) (lf 11584834534455804051482) (lf 1876195) (lf 15369109520)) (node (lf 102814874558603) (lf 8486430125394151096454) (lf 13577380161132188991568) (lf 16644333688)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 3326211) (lf 131955220676686))) (node (node (lf 13355786375) (lf 63225610018867) (lf 51133398278219) (lf 3441003)) (node (lf 46731190542357) (lf 103916399599773) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 990878240020267148) (lf 58829979639883) (lf 1666395090623021106) (lf 12214362166)) (node (lf 58827026571307) (lf 102158438020455122562727954) (lf 3178789) (lf 133055537627226))) (node (node (lf 10403029131) (lf 4094074931) (lf 6241755165) (lf 3408249)) (node (lf 5838921751) (lf 1630403) (lf 136905372803273) (lf 119857237147676)) (node (lf 352291) (lf 14027432139) (lf 1693423836756607080) (lf 119859250413626)) (node (lf 1417261) (lf 7852499029) (lf 3408183) (lf 131957099724906))) (node (node (lf 5301739527) (lf 1499317) (lf 1802448) (lf 3473791)) (node (lf 14563877015) (lf 47834058006599) (lf 15772442827) (lf 13825064995)) (node (lf 1876141) (lf 114363102478534) (lf 1711438234930479196) (lf 15435874371)) (node (lf 3288719399) (lf 119311441748167) (lf 3211591) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 16174686383) (lf 16711885015) (lf 3318163)) (node (lf 5570256915) (lf 12685107371) (lf 1892455) (lf 133050571571216)) (node (lf 120409073868939) (lf 7047094345) (lf 132506789224625) (lf 13087653934)) (node (lf 3288670247) (lf 14027399313) (lf 3514795) (lf 14362124374))) (node (node (lf 891803995751907463) (lf 63225610002451) (lf 12765570287955624935450) (lf 3408241)) (node (lf 117108525703317) (lf 4228341815) (lf 66528037642343) (lf 131951596797976)) (node (lf 270363) (lf 120410416455883) (lf 2007157) (lf 119858981978166)) (node (lf 90067113590792198824411146) (lf 133605361361107) (lf 3326247) (lf 15704342629))) (node (node (lf 13624369291) (lf 1482901) (lf 14832803997) (lf 3539321)) (node (lf 118209782145171) (lf 11953940565911115726914) (lf 9150666052579048063144) (lf 128653330300956)) (node (lf 1400995) (lf 14832771277) (lf 16712016089) (lf 128655343566906)) (node (lf 11879686315) (lf 14832836821) (lf 3522871) (lf 136355548954736))) (node (node (lf 385035) (lf 2039991) (lf 63229100089443) (lf 85771570872336)) (node (lf 1269787) (lf 56630151012359) (lf 7584194667) (lf 14630469667)) (node (lf 30239724216359) (lf 1712209) (lf 1056863) (lf 16107044931)) (node (lf 96768768688294) (lf 118761685926086) (lf 3408207) (lf 96768768688294)))) (node (node (node (lf 1597579) (lf 132503030833297) (lf 16711885013) (lf 3342691)) (node (lf 12013723795) (lf 4094124085) (lf 1612345848116297766) (lf 10939990040)) (node (lf 1286173) (lf 14564335817) (lf 132506722107568) (lf 11677769774)) (node (lf 1384615) (lf 50033618231379) (lf 3424537) (lf 131955757547606))) (node (node (lf 110511187435657) (lf 102816619585683) (lf 14832853195) (lf 3539313)) (node (lf 3691192343) (lf 516151) (lf 66527500754985) (lf 10940022812)) (node (lf 778263) (lf 120410416439435) (lf 8121131093) (lf 128655075131446)) (node (lf 102816082649227) (lf 133605092909203) (lf 3359023) (lf 16241279077))) (node (node (lf 24740957921293) (lf 1396149973036711974) (lf 6376087631) (lf 3391869)) (node (lf 963870386017198226) (lf 1679561) (lf 1925227) (lf 11677319203)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 1990843) (lf 13825065027)) (node (lf 11879686285) (lf 14832803989) (lf 3506491) (lf 11879686285))) (node (node (lf 647215) (lf 1384601) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 3959644179) (lf 113812943986823) (lf 7584194637) (lf 15436374118)) (node (lf 88858040197222780681601030) (lf 14027448525) (lf 1056889) (lf 16643981379)) (node (lf 11745444006) (lf 118761685827734) (lf 3342675) (lf 11745444006)))) (node (node (node (lf 188423) (lf 16174686353) (lf 16711884953) (lf 3506535)) (node (lf 14161436819) (lf 12685107381) (lf 128108608413863) (lf 10201096216)) (node (lf 103914386186381) (lf 14564270217) (lf 63228563054643) (lf 131953073193006)) (node (lf 1384585) (lf 50033618214931) (lf 3408159) (lf 15369715802))) (node (node (lf 221195) (lf 8929061901273753084066) (lf 1810525) (lf 3473779)) (node (lf 3691175955) (lf 581699) (lf 136905372803303) (lf 10469531676)) (node (lf 2214797329) (lf 5436448843) (lf 1103514964915290292) (lf 12482797626)) (node (lf 8633913991695816810658) (lf 1744981) (lf 3522863) (lf 128658296356966))) (node (node (lf 112711552966797) (lf 12282388631) (lf 778319) (lf 3359103)) (node (lf 48930482233367) (lf 1876173) (lf 1630362445917274154) (lf 12482723875)) (node (lf 1417385) (lf 12322848423588720623686) (lf 133056612221114) (lf 14630469699)) (node (lf 15906218125) (lf 12617996333166656897094) (lf 3178821) (lf 15906218125))) (node (node (lf 114358941221000) (lf 1531963) (lf 827491) (lf 113259361976336)) (node (lf 6107389979) (lf 118211393151111) (lf 132507057627309) (lf 16107462768)) (node (lf 100617059360903) (lf 132505178595529) (lf 3187075) (lf 13825253454)) (node (lf 62125695688721) (lf 66526426882121) (lf 3473751) (lf 62125695688721))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879702697) (lf 136903762043093) (lf 3440987)) (node (lf 3422740499) (lf 11584834534455803985946) (lf 1908965) (lf 126453501706256)) (node (lf 120407060603019) (lf 8486466154191170060422) (lf 13577380161132188991536) (lf 100067235512366)) (node (lf 8486322024707362447522) (lf 16174948557) (lf 3350935) (lf 133054732320846))) (node (node (lf 11208417415) (lf 63225878454323) (lf 51133398278171) (lf 3457387)) (node (lf 86321931657363) (lf 12685058205) (lf 127558852591782) (lf 15369175064)) (node (lf 990895282651873428) (lf 50033081278475) (lf 16443662547) (lf 13087719478)) (node (lf 58827831894059) (lf 120410953392339) (lf 3309861) (lf 136354072559706))) (node (node (lf 11476770955) (lf 7852171315) (lf 14832853205) (lf 3424633)) (node (lf 118207768879251) (lf 1663171) (lf 136905372803241) (lf 10469810204)) (node (lf 417827) (lf 14832738507) (lf 1693423836756607064) (lf 12483076154)) (node (lf 4094009387) (lf 14564368595) (lf 3424567) (lf 133056611369066))) (node (node (lf 385041) (lf 16711606453) (lf 1769680) (lf 3506559)) (node (lf 14563877013) (lf 56630151028807) (lf 15772442795) (lf 13825761358)) (node (lf 1876149) (lf 13960339658) (lf 1711438234930479164) (lf 15436636262)) (node (lf 3154468903) (lf 119311441748119) (lf 3342663) (lf 3154468903)))) (node (node (node (lf 1597575) (lf 132503030849681) (lf 14564384921) (lf 3514795)) (node (lf 10403094675) (lf 12550758555) (lf 57731273482279) (lf 136349106503696)) (node (lf 981870491076804746) (lf 14027399367) (lf 132506990739664) (lf 113261375242286)) (node (lf 7046766631) (lf 16174948497) (lf 3547567) (lf 15369683030))) (node (node (lf 13745036271623) (lf 92487031301390908245950482) (lf 12765570287405265141786) (lf 3441009)) (node (lf 954862087250813074) (lf 4228341807) (lf 62129454243913) (lf 133051108442136)) (node (lf 270359) (lf 129206509478091) (lf 8121131123) (lf 12214640694)) (node (lf 90068884478223274941366282) (lf 120410819158163) (lf 3162411) (lf 15705350250))) (node (node (lf 13624500363) (lf 2007221) (lf 14832738461) (lf 3187075)) (node (lf 118209782145159) (lf 1646787) (lf 8855486620552901755048) (lf 131951865233436)) (node (lf 1466531) (lf 15906513101) (lf 136905574121688) (lf 131953878499386)) (node (lf 12684992683) (lf 16443449557) (lf 3359035) (lf 136355683172466))) (node (node (lf 647179) (lf 1482905) (lf 106993846205060452603936802) (lf 9663963152)) (node (lf 3959660571) (lf 98530627489893313900199942) (lf 62129722712141) (lf 14631067738)) (node (lf 56628540153895) (lf 62127843434573) (lf 1056831) (lf 16107724912)) (node (lf 96768768688294) (lf 972895731106496662) (lf 3457359) (lf 96768768688294)))) (node (node (node (lf 1335443) (lf 11879653521) (lf 14564368537) (lf 3359079)) (node (lf 14161207443) (lf 4094124077) (lf 1612345848116068390) (lf 95667712540696)) (node (lf 51131384569883) (lf 15638077641) (lf 1085497268139327664) (lf 15369355310)) (node (lf 15637749927) (lf 63227757764691) (lf 3244315) (lf 133055269191766))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 14832853147) (lf 3359091)) (node (lf 5838675991) (lf 516143) (lf 66528037642313) (lf 95667980976156)) (node (lf 10551960982613844508694) (lf 129206509461643) (lf 8121131061) (lf 131953610063926)) (node (lf 129205167055019) (lf 8043744303020015894674) (lf 3408175) (lf 16242221170))) (node (node (lf 86321394720907) (lf 1396149973036711958) (lf 778331) (lf 3416479)) (node (lf 963870386017198214) (lf 1745097) (lf 59930564976683) (lf 11678277678)) (node (lf 1384611) (lf 1695823) (lf 1925339) (lf 13826023502)) (node (lf 15906250925) (lf 9003002018649834406036) (lf 3522875) (lf 15906250925))) (node (node (lf 114908697043081) (lf 2039977) (lf 8929260084949279064226) (lf 102264245534736)) (node (lf 6107127827) (lf 127008023060679) (lf 7584194605) (lf 15704342563)) (node (lf 88859811120682653817520134) (lf 132505178595533) (lf 1056881) (lf 16644595832)) (node (lf 1450033) (lf 118211594469526) (lf 3359063) (lf 1450033)))) (node (node (node (lf 319495) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 3178857)) (node (lf 7748434236364146507923) (lf 12685107373) (lf 127008828350631) (lf 13087473688)) (node (lf 121506572230797) (lf 1663051) (lf 1666395641519816786) (lf 133052584837166)) (node (lf 1908905) (lf 63227757748243) (lf 3440927) (lf 126458467762266))) (node (node (lf 352267) (lf 8929043885775664726162) (lf 6241869909) (lf 3539315)) (node (lf 5838659603) (lf 614467) (lf 132506789404873) (lf 13087506460)) (node (lf 18143888220177) (lf 6241755211) (lf 1117027413064843444) (lf 13087752250)) (node (lf 8633859947400709554314) (lf 5973385299) (lf 3162419) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 12282290327) (lf 14832836817) (lf 3383707)) (node (lf 10330573015638421454868) (lf 1876181) (lf 1630361895557480490) (lf 12483584058)) (node (lf 1482921) (lf 114912858300615) (lf 8658002029) (lf 14631329882)) (node (lf 1433647) (lf 12617996333166656897046) (lf 3227973) (lf 1433647))) (node (node (lf 114361021636748) (lf 33539064487963) (lf 860261) (lf 117657408552976)) (node (lf 85232590957988797898440714) (lf 127007486173319) (lf 1067481769849749676) (lf 16241279011)) (node (lf 127005875364007) (lf 114912858284177) (lf 3195139) (lf 15369617486)) (node (lf 62125695672337) (lf 66526426882073) (lf 3490135) (lf 62125695672337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a3e8c3b107d9 0x12523e9c2bd0586 0xb823eac1430292 0xc3c1b347d7862a) (w 0x19c34347d986d6 0x1f7632f86168fb7 0x191a3efc37906cd 0x192431747e18c92)) (q (w 0x11cc25047e38c8e 0x16d632f85b488e7 0x1d2a3f2c4ad0a85 0x15ca3f3c79f01fa) (w 0x190a3f4c5910cba 0x191c2a347eb8cbe 0x197c32e47ed8b12 0x124c3ee86428fdf))) (q (q (w 0x173a3f8c4ad0fca 0x18342d345cf8cbe 0x1fce16681550bc2 0x12643fac58b0c35) (w 0x1fbe3f786428fef 0x1fee3f287f98ae6 0x170a3fec6430a89 0x65c26947eb8fd6)) (q (w 0x20061a287d68fff 0x197c315480386d2 0x142c32ec65d100b 0xdfc17048078ae6) (w 0x163c2d1437986f2 0x20260db81f486ff 0x18aa405c17303d1 0x15ca2dac1e90b6a)))) (q (q (q (w 0x163c334480d8cce 0x168e2d1880f8ae6 0xdaa408c2e306d1 0xcd41b548039006) (w 0x20561c183689027 0x8bc2d2864f0b7d 0xcc41b045bf82aa 0x2066127853e902f)) (q (w 0x15d429b82950acd 0x14541a785109037 0x7ec25c8506903b 0xc3c18a83f4903f) (w 0x141440286169043 0x15243f185068c2f 0x15d427684ad1047 0x209e10281f0904b))) (q (q (w 0x92411d48298366 0x20b61c0850e9057 0x119a417c17f0945 0x1bac00d48318702) (w 0x164432948338eb6 0x20d631985ee8b23 0x119a41bc2790f75 0x183c2f848398716)) (q (w 0x171e2c485c68be3 0x1752301c65f0c05 0x195c2e8483b8b1a 0x182241ec59d0ba3) (w 0x1bbc00d483b9076 0x180c32946ef8ebe 0x1cfc36f801a907f 0x21062c385e28dbf))))) (q (q (q (q (w 0xd82421c37b05c1 0x1124421484585f6 0x198e33185729087 0x7ba407c80f0b99) (w 0x2126106884782fe 0x4422ddc58b0b75 0xb82088c1130022 0x116c3bc411386ea)) (q (w 0x197c2e1484b88ba 0x21362c685ca8b87 0x17ea427c5a104b2 0x197c2fb45fb8c92) (w 0x171c2cf45f78c86 0x1c9c36d801a90a3 0x16f62c785bc8db7 0x98a429c2010575))) (q (q (w 0x195c32a485582fe 0x16362c685a090af 0x1c4414e820702d1 0x74c3a1878f0dd6) (w 0x1e3c37581688b43 0x21662ee82cc8dd7 0x216e15b82b50e0d 0x161e0aa85870b51)) (q (w 0xfda2d4c3b307e1 0x171242ec2c50592 0x2186142885f8ba2 0x16442f5486384b6) (w 0x21960bf81f28b23 0x195c3024867841a 0x10ac2fcc5f910d3 0x21b617d836890d7)))) (q (q (q (w 0x1e42437c2f106d1 0x17f2438c795097a 0x84c15d48738fea 0x21de2bb86ac90eb) (w 0xc1a43cc45b0e21 0x116c3c74307858a 0xb1c1a382e090f7 0xdd443ec46506c2)) (q (w 0x2206158870890ff 0x11743874883856e 0x116c22b878a910b 0x222622d875a910f) (w 0x1e7a445c17f03e9 0x12a2446c7c10736 0x7ba447c2c50596 0xe04102851303a2))) (q (q (w 0x224e22b87a69123 0x1e2244ac4ad092d 0x116c3cc489788ba 0x1b5c386801a9133) (w 0x1d5c373801a8daf 0x226e0da81f08dcf 0x102620483ab07e1 0x13420c4c14b0311)) (q (w 0x22762898511062e 0x1452333c60f0ccd 0x18c244fc3150636 0xd3c28046318b16) (w 0x197c31045018912 0x1522450c6430c43 0xa1a451c5050fc6 0x9ea452c299034e)))))) (q (q (q (q (q (w 0x18ea453c15d02c6 0x197c31b463b8c92 0x14441a784fe8c6f 0x197e0b0819f0a2a) (w 0xb2454c2fd06d1 0xb241f748ab85fa 0x188432948ad858a 0x22c632b85c4915f)) (q (w 0x1962459c24b0555 0x162632385690b12 0x228a323c48909fd 0x228e2b684ed095a) (w 0x7c245ac8570c89 0x193c2bd48b78362 0x55400385a51173 0x22f60d281a91177))) (q (q (w 0x190a45fc6570c71 0x230e29088c18c6e 0x15ee2be857b000d 0x19622bec30f060d) (w 0x215c31647ed8fda 0x231e0148368918b 0x1522464c52f0a45 0xd9a465c2590fd6)) (q (w 0x7022bec36b0afa 0x195c2db48cd839a 0x61e0a58186919f 0x23463a981a70e41) (w 0xa22469c37d05c1 0x175a46ac5710456 0x14bc2b4458f8b1e 0x235e0b984988baf)))) (q (q (q (w 0x11de0a8848508ed 0x172246cc5cf0ca5 0xcdc1b5458b8b16 0x2376256854891b7) (w 0x7c22f5c8050bd5 0x8ac2924805836e 0x18e6467863891bf 0x7c2313c6330c4d)) (q (w 0x7c20e9c1cf03a6 0x162c30d48cf8326 0x186e11582848b17 0x1ea311c6570c45) (w 0xdf41b448e1842e 0x23962c7828291c7 0xe8c2ee864f0be5 0x111c42143a3859a))) (q (q (w 0x118c421c4670be7 0x23a61c0846091cf 0x2372475c1f70a11 0x13b42b548dd8ada) (w 0x23be179836891db 0xfc4178840505c1 0xbc41fa48f187ee 0x13b428448f38816)) (q (w 0x1866324861891eb 0xb8247bc2fb06d5 0xac1fb48f98892 0xf3417048fb804e) (w 0xd3441083f111fb 0x2406178836091ff 0x1342481c04b03e1 0x241628785130336))))) (q (q (q (q (w 0x241e202840b05c1 0xb82484c2fd07ed 0x11841fa8345061e 0x24361c085129217) (w 0x1812487c41905c1 0x241c1fa48b19162 0x244e1e482e09223 0x24562a7824f0a79)) (q (w 0x151a48bc44711f1 0x10c41b1491987fe 0x2476178891b87da 0x247e22382e106f6) (w 0xd8a42fc85f04ad 0x162c12c4921865a 0x133a491c4970b17 0x1372492c54f033e))) (q (q (w 0xc441b449278c4e 0x141a495c4671253 0xdec089492d891e 0x24be1c083608227) (w 0x62613181950311 0x1a5634f86950035 0x235442fc22b10bd 0x92c15d48d58ae2)) (q (w 0x1c45c85dc9263 0xc401785dd859a 0x37c07080a50142 0x8a445d402f827e) (w 0xa8422840318446 0x37e1e48462814b 0x55c00d40e187e2 0xaec0cc827a82af)))) (q (q (q (w 0x24ce1c582e09173 0x24d62a7848b1229 0x24de233834d08c5 0x24e616a82db083e) (w 0x24ee232831508c5 0x24f638784590e21 0x24fe3c580f30d85 0x250638884530e25)) (q (w 0xdaa23ac48508e9 0xccc1b04943809a 0x251e0338674928b 0x82c0f849498e0e) (w 0x116c05b81369297 0x253e32b859c929b 0x151a4a8c38908c9 0x14bc3f7c5730fde))) (q (q (w 0x2556434866092a7 0x95a4abc5730852 0xe6c115842b1162 0xc9c2ee48b1855a) (w 0x10341f843218642 0x13fe1a984fe92b3 0x13624adc2190a21 0x12f428a495d89da)) (q (w 0x3f4158813692bf 0x18164a7860492c3 0x253e07e842d12c2 0x258e1ce83950bb9) (w 0x259620d841705c1 0x24ca487c415121d 0x3c42164933870e 0x75c27f4967864a))))))) (q (q (q (q (q (q (w 0x4da4b4c5150a1e 0x1a424b5c2b101de 0xfda4b6c66b0276 0x233c0fa496f85f6) (w 0x25c618f8366919f 0x95a01bc19d006d 0x21342ff480f901e 0x19ca4b9c257109b)) (q (w 0x168c09b497580d2 0x2146428825692ef 0x199c2ff4979826e 0x25ee1f086678ae6) (w 0x15ca2d1c5a312c1 0x195432b897d8cc2 0x19824c0c56512ff 0xb3232ac6550cae))) (q (q (w 0xad44bd45e38bc6 0xdb42304657818a 0x25ee1c083668cc3 0x17fa30bc6170925) (w 0x19542b545ff8c1e 0x163c33446558ae6 0x26162b982891307 0x1f8e3f287e30a09)) (q (w 0x203a2e6c5db0b99 0xa6435b49878176 0x262e1c083689313 0x19524c6c36d0a09) (w 0xa41f8498f8532 0xdb41b0499187da 0xe3c4ba499385c6 0x265e14c8284932b)))) (q (q (q (w 0x96a4ccc3670e1d 0xc141f6499b8b9a 0xfe41f6499d9322 0x26862068460933f) (w 0x220c15a82370e0d 0x268e0628136846f 0x26961a9834f08c1 0x124a32ec65d0ae5)) (q (w 0x177c16649a7895a 0x141446285648bbf 0x128c01583029353 0xbfc25449ab8942) (w 0x12843ff84a8935b 0x26be25e854e8fff 0xd9a4d8c33706cd 0x3f414449b3865e))) (q (q (w 0x26d61b684648513 0x1a5a1b2c2e306c9 0xfe420e83e1016e 0x26e607e842c936f) (w 0x16b22f0c5e10599 0x15ca166c2cd1082 0x18ce31985ad8cca 0x124c24c818f0975)) (q (w 0x12ee206899c831f 0x1822332c9750e1d 0x260c2b946098c1e 0x210606282568c1f) (w 0x260e38c87fb0e39 0x1c3449e84051339 0x26ee3078284927b 0xd742f7c6330bdd))))) (q (q (q (q (w 0x15cc4aa842a8c67 0x11941e6846692ab 0x26fe174835c937b 0x143a4e0c2fb07d9) (w 0x3c421549c3897a 0x271e1368706938b 0x11d223bc2cb08ed 0x53c120447582a2)) (q (w 0x6160a581848483 0x14f21dbc2c9076d 0x54423c453d8916 0xc0e162830288f3) (w 0xee211fc14f047d 0x5340dd43b98592 0x6f60a681bc8377 0x6fa0e0c14d0381))) (q (q (w 0xb241dd41bf829a 0x62e0a5818a8777 0x8f2182c2c50609 0x53c11d423d829e) (w 0x206624588188477 0x70a29fc48b0a7d 0xb1c19c41c3829a 0x200616388008673)) (q (w 0x133a266c4870999 0x121c26944cf890e 0x134624384d089a7 0x2332415c14f1055) (w 0x5140d748cd829a 0x1f962bc87e4835f 0x8c2195c2bf0655 0x51c1174231828e)))) (q (q (q (w 0x5d60a18174845f 0x6b21d2c2c10749 0x50c0bb41ad828a 0xbbe15e82ee82ef) (w 0x11ba238c14908e1 0x31c204446f8292 0x258622b89608813 0x1fc240fc579103d)) (q (w 0xad44d147f18af2 0x16fe0a385be9347 0x118a47fc85d11fd 0xab443149c9889a) (w 0x23c642e88f090c7 0xc8245ec1451179 0xb044b14321857e 0x21fe16a887e92c7))) (q (q (w 0x25824dbc45b136d 0x160c00349cb827a 0x16162c280068b07 0x1a2bfc57f000d) (w 0x16940aa40078b02 0x5562d381548b03 0x16522b9c6690ae5 0x176c2cd45958c92)) (q (w 0x169632786108b37 0x15fa2d3c64f0b5d 0x1904003457f8ca2 0x16be32085de800f) (w 0x17822c1c60d0b05 0x17642c245db8c1a 0x52e0a5801a8b0b 0x6a0adc15b0035)))))) (q (q (q (q (q (w 0x50400d415182a2 0x5360a6801a8283 0x6a0a7c14f0035 0x1bd400d415982b2) (w 0x177e380801a8bb3 0x6a2f0c6fd0035 0x1c1400d460d8d6a 0x190637c801a8c23)) (q (w 0x5a200dc6710035 0x4c0b4400d801a 0x5e00b81688027 0x11c20b4c6e302d1) (w 0xb0c23744718586 0x11c623e847088df 0x11d2237c47d08dd 0x121423c46498596))) (q (q (w 0x546165815088f3 0x5a20a0c6e10281 0x1d9c2ec41698ec6 0x177e3b985de8bb3) (w 0x18322f0c76f0bc1 0x1ddc308460d8d7e 0x19063b586408c23 0x268a00dc67b0035)) (q (w 0xabc452464f88b6 0x194622b894e855f 0x21fa32bc45b0cad 0x114c458466985ba) (w 0x1ad609883e28ce3 0x198c43485fb085e 0xc944df46e392fa 0x141237cc70f0deb)))) (q (q (q (w 0x154438d84ad09da 0x1c0643485ec8dfb 0x3cc14c82371375 0x1c16110844d0d6e) (w 0x1be243fc9b50df9 0x1452452c36d0702 0x191c0eb815d09a2 0x22944a7c9051163)) (q (w 0x20d4318887f0e3a 0x1c8438282370b5a 0x1c4c386871705c2 0x250438485510e36) (w 0x271a11bc7190e22 0x3cc4cb4705855a 0x118422686b710ff 0x25f441a85d1114a))) (q (q (w 0x105449287050b5a 0x1c643888941046e 0x1c4c386871705c2 0x1c2411085510e36) (w 0x25412e882a846f 0x8dc20283f1132f 0x1554295871705c2 0x8de2a8870d08ea)) (q (w 0x3cc14c886104ad 0x113438886b70176 0x24404a83d707e2 0x9e4383882b0d2e) (w 0x15d4390841504da 0x88438482370ade 0xb8423a852b0aaa 0x1544389870d0e2e))))) (q (q (q (q (w 0x8de2aa88828123 0x2441e783d308c5 0x246386871705c2 0xb8404883c701bd) (w 0x2462a9870d0e2e 0x37e009800d029d 0xdb41c386fd0e39 0xd9a1ebc465079f)) (q (w 0x113c1eb43318662 0x18c42e8887f0d6e 0x88422b85ad12fa 0x11d429585550e12) (w 0x154438980910e1a 0x11921ebc719046e 0x115c38946fd887a 0xc941b1870e90c3))) (q (q (w 0x268e07e842f063e 0x113c21580f30d6d 0xb8c4d149bf887a 0x271e1fc871107ba) (w 0x11844e383e51345 0x17fc30483cf137e 0x1c6c2d6880d0c62 0xf3e1c987210aa2)) (q (w 0xf941f583471215 0x1c3c1ba836906ce 0x1c241e784551282 0x1c3439083d70aaa) (w 0x24416d87190e2e 0x1be21e7c2370e26 0xf5e232836d06ea 0x174443f86b7089e)))) (q (q (q (w 0x25042d6897d106a 0x1c2449b840d0e22 0x1c6429585550442 0x1c4c048870d08ea) (w 0xf3c11b85510e36 0x1be6434897c88eb 0x242485c32512ad 0x6243834957926e)) (q (w 0x20342ff83df0176 0x1a5c0058097013a 0x10743888941076e 0xe4c4ab83f9081a) (w 0x24416d83cf08ea 0xd4c28943cf846e 0x268e2a6896888eb 0xe1c49b8465070e))) (q (q (w 0x15dc2ba871d0e42 0x154404883cf0e2e 0x260c22a870e879f 0x260a4e3c38706ea) (w 0x27361fc871308ae 0x12ce25984b50fe5 0x15942a18297087e 0x1fa442b86430ace)) (q (w 0x2414275845712fa 0x90c44189c7139a 0xfe42aa853f0e12 0x1c5438b872112ae) (w 0xb6c38c86d50e16 0x14b438980910676 0x17bc37a4957879e 0x1c3c4ce84550e22)))))))) (q (q (q (q (q (q (q (w 0x17be230836d06ea 0x194c3f484551331 0xd3435b82990ad2 0x1c4c21e8347089e) (w 0x1c6438682370bde 0x154438d87130122 0x155438483cf0a5a 0x26264c485688bdf)) (q (w 0x20d41eb843d089e 0x220c3f485ad0ca6 0x17bc20687111282 0x1c644ab85550e12) (w 0x154438d87130122 0x6221ebc3cf0a5a 0xf5a0c4c00b012e 0x14221ebc3cf0a4e))) (q (q (w 0xa0426e45ef8cba 0x271e2ba872092af 0x24da4e6c95112e9 0x24604889c70a96) (w 0xf5a4e3c5830b81 0xf7a048c3cf0122 0xd9a1e7c5470bee 0x199c1ef43d7865a)) (q (w 0xe1c2bb871c8bef 0x2462a98090939f 0x193a4e8c5cd04ad 0x270438749d381e2) (w 0x275e22a894113ab 0x143c28a81d70c8d 0x257431385ac93b3 0x25024edc71b0e3a)))) (q (q (q (w 0x25f21d6c3ad0752 0x3cc21688691106 0x1c2421e844d0d6e 0x20fc21649dd864a) (w 0xa6422180f30ad6 0x278617187fe93bf 0x276c2f8846b06ba 0x220c4f1c717101a)) (q (w 0x1adc4da89c9121e 0x1c2438e84ed13be 0x1c4c38789dd064a 0x1c5c17085550aa6) (w 0x154438d80910e1a 0x279e29c89ae93cb 0x11924f4c2a90575 0x1c3c4ee89e5132a))) (q (q (w 0x1c5c17085510e36 0x154c38985550e1a 0x215c11b897c93bb 0xa6438e84ed0ad6) (w 0x8844dd49e58e36 0x276411b849b0a56 0xc7c4f28381125e 0xa641e483d3087a)) (q (w 0x279622686b701e6 0x277c27688310e39 0x1c6c22686b713ca 0x27ae1d489c093cb) (w 0x15aa4f2c9e508c5 0xaec2f182930882 0x12dc0fb81ff0b0e 0x141428486730972))))) (q (q (q (q (w 0x1c54232836d0706 0x18ac40d86d50e16 0x8dc4be87e910ae 0x154438d871d09da) (w 0x154c38985550e12 0xe0423246738e42 0x27941e6890f0ce6 0xef4048855113ba)) (q (w 0x1c24386871705c2 0x19ce2a987130aaa 0x250422a840513a9 0x154c3898673075a) (w 0x1c3438b82e10122 0x197632e8504875b 0xd9a339c44312cd 0x113c4a849d5868e))) (q (q (w 0x2666192899893bb 0x1b5a2fac5850be9 0x1b5e0098017001a 0x2796255816b094d) (w 0x1cc03782e512c5 0xe241ba866492c7 0xe244ba49ed875a 0x27c6078894c93df)) (q (w 0x1c6c38e84ed0ca9 0x15444cc871a8cab 0x27ce1d6834d068e 0x8dc4f986f90859) (w 0x113c35b80f3087a 0x27ce1d685550e12 0xdd4387832513c5 0xeb4048836d070e)))) (q (q (q (w 0x119411b85510e36 0x12f44b4423793e6 0x13b44cc89de93c7 0x113c35b89e30e3a) (w 0x1c6c38b8465068e 0x1554384823713da 0x8de1d680910aa2 0xf7a2f7c4ed0bdd)) (q (w 0x154c38949998726 0xdd44364237846e 0x1c4c4a084550e1e 0x27b618083f69283) (w 0xeb411b85531281 0x10544f342378122 0x15dc2ba871d0e42 0x24438b870d05c2))) (q (q (w 0x278c39043ad846e 0x1c5c2bb871d0aea 0xeb44e780910aa2 0xeb44e78465046e) (w 0xa4c15d4091846e 0x10a21d6c1f7046f 0x11541cd88a50e02 0x22961c0870f064a)) (q (w 0xd724a0c83f0855 0x13b419285650b22 0x273e30189c48b23 0x1c4a4e2c39b1389) (w 0x2ec1e749d793ae 0x10a4304861c93c7 0x187619282e90926 0x1c5c13882770dad)))))) (q (q (q (q (q (w 0x27ce3f0854493cf 0x1c2414c85690cb2 0x26a4276871b0ab2 0x1c742978719095a) (w 0x11e44f085909353 0x14bc38b870d0e36 0x164638e871f0e42 0xa6407989410ad1)) (q (w 0x194c30189c49283 0x156438d84ed0aca 0x14bc1cd89410e12 0x1fa24e2c71d0e42) (w 0xa642b486531106 0x16442ac89e18e12 0x271438889c10e1e 0x14bc21e836d1352))) (q (q (w 0x2716048871f0e42 0x13b438d85590e11 0x27d62b485650532 0xf3422b89c508cd) (w 0x1c4c22686b70792 0x1c3438b82e1088e 0x13ac32c8564938b 0x229428f89050c76)) (q (w 0x1c242ac871b08da 0x14bc38b839b1282 0x1c64048871f0e42 0x13fc0ae84d093ef) (w 0xd9a4fcc90513b2 0xe0448289f909c2 0x27dc388899d09c3 0x1adc1e483cd087a)))) (q (q (q (w 0xb842238713089a 0x27de4e2870d0e2e 0x12ac21489f30c0d 0xe0438789ab064a) (w 0x14bc388839b0e1a 0x119c048871f087a 0x1c242ac871b08f2 0x10f4388839b1282)) (q (w 0x1c4c22686b7079a 0x1c7c390852f088e 0x1c3438b82e10122 0x27824a0c9f7138a) (w 0x21a433949e18a5e 0xc941b6835d0bda 0x27842ac871b08ce 0x27041f6870f05c6))) (q (q (w 0xf3421e89f71282 0x1c4c22686b70792 0x24438f8721088e 0x17b6386871705c2) (w 0x17b44eb84e11279 0x111c1e483cd138a 0x1386386871705c2 0x25f42f6c7050e11)) (q (w 0x1c24079842b10d2 0x18aa49ec39b0e0b 0x10f41b68505139e 0x156438d846709da) (w 0x1adc21e871d127a 0xc1c1b4493d8736 0x1c3c1b383390012 0x1c6c23688a50c3a))))) (q (q (q (q (w 0x26bc38c87050ab2 0x10f4388839b127a 0x111c389844d0d6e 0x153c25580910e3e) (w 0xb841e683d309c2 0x10aa30ec70d0e2e 0x1c162b4887f0a36 0x25f432985d110d2)) (q (w 0x17b407982990fd2 0x17ac1ae45ed8e12 0xdb423345eb8a0a 0x13b419285eb114b) (w 0x1c3c2f685590e36 0x1c5c38e89251382 0x12ac35b80910e3e 0x17ae1f682e30a9e))) (q (q (w 0x12ea2f6c51b0ad1 0x18742f589af1062 0x1c4c22683c9087a 0xf341e984e1088e) (w 0x115c386871705c2 0x1c5c17084470e26 0x1e415d44bb8e1a 0x25e2270c2a10252)) (q (w 0x2dc2fb45eb8456 0x16262c485468bef 0x17da30ec9950e1d 0x22844ae45f787f2) (w 0x2286297846d0fca 0x253249ec3a71339 0x101443c4941827a 0x18ce192863292f3)))) (q (q (q (w 0xf3a4cac4bb08c5 0xf3e297839b016e 0x271627b84f50fe5 0x1a5c1fc83cf0e41) (w 0x26542028711082e 0x1c7c386871705c2 0x190c2a443cf8122 0x1c7c4a98720939f)) (q (w 0x14bc44187ee93af 0x156c39080910e3e 0x26541fc83cf0e26 0x185a4f0c861079f) (w 0x1c6427684ad08da 0x221447489c10e3a 0x21e41d383ed05c6 0x1c6c4bc846106da))) (q (q (w 0x1c841e789e10aae 0x1c5c17080910e3e 0xaea1e7c4bb0e1a 0xfc225dc213053e) (w 0x3cc38249798726 0x10544ca47058886 0x1c3438b82e1079e 0x278620a8462932b)) (q (w 0x27de07884430855 0x6224fcc9371329 0x1c1a0c4c3b9013a 0xaea4fdc2b504d6) (w 0x156444149fd83ee 0x12ac4b4871c93ff 0x1f84329854313ea 0x10f438b86070c06))))))) (q (q (q (q (q (q (w 0x1adc4ff871b12ce 0x265421e844f069a 0x27e41fc87130e1e 0x1c84048871f0a5e) (w 0x26a44ff85908c07 0x1c8438f870f0886 0x23c12680ae8b23 0x220c150812b0252)) (q (w 0xe1c2c886b713f6 0x180c232836d06a2 0x1c4c4ca82db0122 0xfe404889d68b23) (w 0x1b5a2c8c9f90b22 0x5ac25146038e2e 0x12e42a246d78956 0x1514256846e92cf))) (q (q (w 0x275e27685649353 0xfd41f680970771 0x27fe10e82ba93eb 0x178e2f1806f0b09) (w 0xd061a0833f06b9 0xd74020801d0b09 0x27b606789ec8083 0x1362500c5570e35)) (q (w 0x275a19fc343067e 0xc4c25143438a5e 0xc041fa49d78952 0xbe617c82e09407) (w 0x15a2502c93308c9 0x215c291842b04fe 0x198c4be863b10d2 0xb6c502427f887a)))) (q (q (q (w 0x2622503c7170e1a 0x27624c4c43d0896 0xe2c2308a098636 0xf3e2ab8a07079e) (w 0x26d4475c8eb0575 0x1c7427685670526 0x1c8438f852f079e 0x16b4318897d10ae)) (q (w 0x215c4c485570e36 0x1c8438f852f12fa 0x164413f893a879f 0x14bc1e787130736) (w 0x1c4439083570e3e 0xf3e2a9827f8e12 0x119a4c4c55104fd 0x1c3449982d51412))) (q (q (w 0x9fc04882d70e2e 0x255c2164a0b9312 0x1c6c32a832509da 0xf3c38987091312) (w 0x1c744be862310d2 0x10f449d43cf9416 0x9fe13f8091079e 0x242a1e7ca071329)) (q (w 0x10f422487130736 0x26542ac871b079e 0x9fa1e7c71f0e22 0x156c13f46558ab2) (w 0x242c21e8a0492af 0x1c6c4ab87130736 0x1c341e782d70caa 0x1c7c13f87110e2e))))) (q (q (q (q (w 0x195617483dc879f 0xf3c4abc55504fd 0xd5c2ad8590879f 0x156438d498984fe) (w 0x262449d843d0686 0x1c744be885704fe 0x9fe390871f079e 0xf3e230838d12e9)) (q (w 0x141213fc95704fd 0x118a1b7c36f09ea 0x26524abca05080a 0x25d6230838b070e) (w 0x262616b830f13e9 0x1644503c40b1071 0xb5c17b89f49417 0x283e4c48466941b))) (q (q (w 0x284616a84bf13b1 0x26524bcc0b312f1 0x112450549cd939a 0x9fc1ab8995139a) (w 0x1642503c27f140e 0xd5c4ca89cd0892 0x28024e6c93b0b23 0x215c4e6843d0686)) (q (w 0x1c84503871d12fa 0x16442058a0f0e3e 0x29415d459184fe 0x142c0fb80fd0e12) (w 0x16b443486310856 0x1c4c21e84ad12fa 0x11cc485871a814b 0xec438980a50e32)))) (q (q (q (w 0xc5c18783ed0726 0x119c21e871d06da 0xb5439084631072 0x1644048840b05ae) (w 0x76403f40a584fe 0x1284015818484ff 0x92412044738946 0xf1c400424184c6)) (q (w 0x104420382e08b23 0x273626184a08823 0x280625083111355 0x26bc503c3d31229) (w 0xd343eb4a0b897a 0x131448a47d7879a 0x13e42874a0f85ae 0x285626189149427))) (q (q (w 0x16aa50bc1990c05 0x24520bac1750b06 0x26522d5c2d7062e 0x118438b85ab13de) (w 0x169c0d649ef814a 0x16ac23345a78b02 0x1c4c4f78449132a 0x147a4f7c717014a)) (q (w 0x178a50cc6630c76 0xbac1728397073e 0x1c5405b89b707be 0xcec1fc86d50e16) (w 0x20342ff841d0d2e 0x1c443868717121e 0x1c7c05289ef081a 0x33411a8262872f)))))) (q (q (q (q (q (w 0x178e2558496873f 0x26fc4ba49b78a9e 0x203430485590e12 0x29438b8a0f132a) (w 0x1c261cb871f0736 0x25d616b82db1329 0xb941f180870081 0x10630986150bb6)) (q (w 0x84129832702e9 0x125c1ae8087031a 0x10423782e907c6 0x14142b0851f0a46) (w 0x10f421f86610a16 0xe6c36a870b0e2a 0x28544fc402186de 0x10605289750e2e))) (q (q (w 0x10438c82e90d69 0x186431d80210856 0x18ac2f885ff0c12 0x12ac3f4880d0cc6) (w 0x1c5c38489150e3a 0xe6c4ba80a509aa 0x2682010c3970e3e 0x27e20bac345068e)) (q (w 0x27d438b89150626 0x8438889750842 0x14f2010c397014a 0x19820afc4cf02be) (w 0x27d43884253887a 0x24d2193c2e305d2 0x186419384930956 0x10438c846d0cc6)))) (q (q (q (w 0x8438d871f0842 0x864ba80a5072e 0x284a020c39b0ca9 0x17dc34b43279266) (w 0x1034388839b083a 0xe5c38f8021014a 0x10633380408043 0x4aa1b7c0b5026d)) (q (w 0x1544010439783aa 0x19561c9899c8bef 0x285a330c05900f5 0x1ad6287851509f6) (w 0x24420c831708cd 0x1c6a36ac0a50042 0x194c2b284ed0bee 0x1b542a7852d0fd2))) (q (q (w 0x29401080910832 0x14ec35a89d88bef 0x1c7449984c50a9e 0x25d438b870d0bee) (w 0x84048841905aa 0x10f41e745f7814a 0x8404884190bee 0xc7c1b24021814a)) (q (w 0xd9614c8704814b 0xd9a1e7c33105c1 0xbec25045f78666 0x1b5618f836a8d6b) (w 0x124a382c0fd0855 0x27d2384c4ab1022 0x125238ac2d705e2 0x23f225ac4b502de))))) (q (q (q (q (w 0x12ac2534811868e 0x27964f28548937f 0xd824ccc0b31331 0x3341f849ef8626) (w 0xcbc3ef49f9876a 0x284e1a4850e8fbf 0xd8250ac34906cd 0xddc4694a17865e)) (q (w 0x97612e852a86ef 0xb841be84c513b1 0x24061be890091a7 0x96250dc1990a29) (w 0xd2445849e593ca 0x284e50989d89163 0x256a458c8b11209 0xc4c4ec4a1d8982))) (q (q (w 0xd1c4894a1f86d2 0x288e21c836a9443 0x26b2186c30d0925 0xc7c4ed49ad8306) (w 0xbfc1b449db86ce 0x28961e383b885ff 0x270246dc2fb11b5 0x289e17d83f5012e)) (q (w 0x28a604d809312dd 0x28ae250831b0ffd 0xb824e6c2f31399 0x10e41b34a2d91de) (w 0x28c61cd83de945f 0x1522519c39b07b9 0x14bc4c147f98ff2 0x28d608984649307)))) (q (q (q (w 0x1c5c010870f12ea 0x44c4954a378e1a 0x1c5c010870f12ea 0x28dc22789950e1a) (w 0x28de2aa871e9257 0xda417186671465 0x28e608983688ccf 0xbec39089051305)) (q (w 0x1c3c4ba8113081a 0xfe438687170042 0x27564ea84509307 0xda44c184eb1301) (w 0x103420587210a5e 0x8438789750226 0x1c4c221870d0e2e 0x1c4235bc92b0d6e))) (q (q (w 0x44c1fc86b70cce 0x1c5c010870f12ea 0xa1a333c7130e1a 0x275423046b79076) (w 0x1c5c4ba81130cce 0x24ac010870f0e1a 0x1c4e1eb89068ccf 0x10d41b049838226)) (q (w 0x11244ca831113ab 0x8438789750226 0x1194333870d0e2e 0x8438789750226) (w 0x21ba51dc70d0e2e 0x8438789750226 0x11244ca870d0e2e 0x1c6c23689da947b))))))))) (q (q (q (q (q (q (q (q (w 0x25d408987190aae 0x84387870d0e2e 0xbcc4ea49db8cce 0x1184224899513b6) (w 0x1c5c4ba81131476 0x199c010870f0e1a 0x1c342fb88d285e7 0x44c2fb48d38e2e)) (q (w 0x17de386871712ea 0x124c28f83db0a85 0x198c30c863b0fc2 0x25a438c84ab08da) (w 0x14bc2fb871b1422 0x28f438888d30e42 0x1184224899505e6 0x25d408986671476))) (q (q (w 0x1c3438b80210e1e 0x1144494846085e7 0x8438789750226 0xb54495870d0e2e) (w 0x154c179871f0122 0x1c82010c2f30e3e 0xbce010857513ce 0x15dc38e85130426)) (q (w 0x13f417945f78042 0x1c7438b870d121e 0x842ba87210aee 0x1874179c5f708ce) (w 0x13f601085770e3a 0x143a2fbc58f050d 0xbca30ec2e106a6 0x13f42bb871d0702)))) (q (q (q (w 0xdd448740218042 0x15bc297858885e7 0x16262978a3689fb 0x199e29b85351389) (w 0x10aa1a5c34b00bd 0x25c0a5470f81e6 0x103c1fa4717804e 0x24ae035870691a7)) (q (w 0x15aa4eac20b03e5 0x6840f849db8532 0x200a51bc28713cf 0x242417e83f5078e) (w 0x12dc25c89c49213 0x28f603a87289477 0x28fe07b80fb0b05 0x2906227844d05c1))) (q (q (w 0x4c36d4a4388c2 0x147a522c731002e 0x345224a478a5e 0x29260348728948b) (w 0x7d2525c20f03e1 0x21aa526c8cf0316 0x7d2435ca330736 0xf3447c4a338056)) (q (w 0x7cc46681f491f3 0x1054193890e919b 0x293e0bd84a2864f 0x29121a2c3450671) (w 0xe0c2324a458e62 0x294e10889e894a3 0x295615482a71489 0x23e094808f0255))))) (q (q (q (q (w 0x7ba52bc1970315 0xa745224a5982f6 0x76402f4a5b853e 0xaba52ec125024e) (w 0x9d45224a5f81e6 0x281c2a74a6184de 0x298e1158520940f 0x2492054c0a914b9)) (q (w 0x200a0afc91502be 0x1c5c1fa4a6587ca 0x5ac4654a6787da 0x232e25084a90956) (w 0x2272534c1d103e1 0x7c2535c15d040a 0x230428f4a6d841a 0x78426d48c18fca))) (q (q (w 0x1fd43138507092a 0xfd20f0c56d0c62 0x2540a74a6f944a 0xd161a28368829f) (w 0x16461b4859107e9 0xfdc1f883110609 0x5f44664a718766 0x5340a581f494e7)) (q (w 0x12a40cb818494eb 0x285448241858942 0x29de17d84a8942b 0xfda53cc2fb0309) (w 0x11b428f4a6f94de 0x29f645f852294f7 0x95253fc5bd03d1 0x1ad43d54a818456)))) (q (q (q (w 0x25ba541c485090e 0x164617d88f70b22 0x22ea532c3c714c9 0x159a542c2c308fa) (w 0xbd447148b5916a 0xdf61be8a1e85eb 0xa0a471c4bd0945 0xab61568223052a)) (q (w 0x119c50fc44d0225 0x1fb63f68342950f 0x2a2623182f308c9 0x22ea545c4ed0acd) (w 0x1482029c05300aa 0x1314287405588da 0x2a36035868a9177 0x19f603a80670cf9))) (q (q (w 0xf7a547c8850041 0x3bc3604a91818a 0x3bc3674a938e82 0x23942b94a958e9e) (w 0x6b42c185b291cb 0x2a66105868c952f 0x1edc009800d0bbd 0x81c100800c9537)) (q (w 0x4c00686de953b 0xad45224a9f8e92 0x5340a581ee9543 0x2a8e0b48013001a) (w 0x9bc13588b71541 0xadc4fd4aa584ea 0xac439149fb954a 0x9ac4fd8aa5856a)))))) (q (q (q (q (q (w 0x2a7e00b8a9e93f7 0x9bc13582011541 0x8fa4fdc9fb04ea 0x216a553c2910aaa) (w 0x2a8a4fdc26b13f6 0xf241dc4aa3802e 0x230e46185449553 0x12b42b788b50a89)) (q (w 0xd3c32348b589da 0x7ba1a7c5110a2a 0xecc1f74aab851a 0xc0e4eb8302955b) (w 0x664557c19503e5 0x2ace19289de9563 0x145255ac43d08c1 0x1ac3a04ab79266))) (q (q (w 0x2aee0ca818a9573 0x11c205cc0b9005d 0xd7255ec5870c2a 0xd44095435d864a) (w 0x3255fc44f08ca 0x1dea560c27104ee 0x1e1a561c68100d6 0x14bc3e34ac58a5e)) (q (w 0x2b26297868c958f 0x1142537c55514dd 0x1c42565c463126e 0x2a9a566c72b0566) (w 0x1cca567c291012a 0xd440304ad188da 0x1142030c07b0102 0x5e40f94ad3879a)))) (q (q (q (w 0x2b560c081f482f3 0x119a56bc28d119d 0xb5c2284ad987f2 0x2b7649d8adb85aa) (w 0x1fb256fc2b50e6d 0x119c23283f9087a 0x118a3f6c52f0ade 0x151c570c43d07f2)) (q (w 0x18bc42b87e10686 0x1fb41b685090c5a 0x1cd439c84ed0a5e 0x1cec2b785590aaa) (w 0x83456f81f704e2 0xa7415d82b510b6 0xaec56b8a5a95bf 0x2a8252dc2b510b6))) (q (q (w 0x2b7c52d8201040e 0x11e42514a5b90b6 0xb82550c5590aaa 0x7ca56fc389071a) (w 0x154423b4ae3804e 0x12b4283447789d2 0xb3c4998a1089d3 0x12f42884ae585ae)) (q (w 0x2ba6499846095cf 0x2b2a575c3250859 0xc12576c46307a6 0xc161dc89f50016) (w 0x19762bb84ed0cb9 0x67c577c31b09a5 0x69c26d4af18a9a 0x278e1ff89e295e7))))) (q (q (q (q (w 0xd9a4dac43d1369 0x1fdc2d64af58706 0x8040f847f788da 0x1d4c1ff869a95ef) (w 0x1cec1ff869895f3 0x2bf618b84d295f7 0x2bfe34a83ff0c21 0x2c060b281db1139)) (q (w 0xe42581c43307d9 0x2672582c2d705b6 0x7b2189c3ed0626 0x44c1b341ed8342) (w 0x7bc0bf889c960f 0x2c260ae81cf03b6 0x7c2585c1b303e1 0x259441c4b0d8372))) (q (q (w 0xe3c33e4b0f85aa 0x65c0f94b118702 0xdf258ac19b1627 0xce43ec437d85aa) (w 0x131c1a74b1785aa 0xdbe09c836e9633 0x2b0400980170c81 0x2b0613b82710f5e)) (q (w 0x291258dc81106cd 0x19f258ec2190426 0x85c5224b1f92a2 0x10140894b218422) (w 0x241c2334b2388ca 0x29265248674964b 0x1c5a23cc2cb08f1 0x296c55247178592)))) (q (q (q (w 0x126024834a964f 0x29821a5c48909fd 0xb1c40844ff84d6 0x28861648a209023) (w 0x23d24dcc4571371 0x5c06f48f58aee 0x175e2ba85d681bf 0x2a42476c57711d9)) (q (w 0x114c5184a6188b6 0x1bd622a86f49463 0x19ca4fbc45713ed 0xc544c4467388aa) (w 0x283e16c8a0e9313 0x2a124f8c13913e1 0xb6c3344a858292 0x10622a80408cd3))) (q (q (w 0x2992548c145152d 0x57458c4a658592 0x1fee2bc87fa952f 0x259a4a9c57512a5) (w 0x12044e249678af2 0x28ee23f8a3a938b 0x2422240c4810ccd 0x11fc2594667801e)) (q (w 0x1b8e22e86e28967 0x35a484c579139d 0x37a06ac0d50016 0x156c53740d782d2) (w 0xd0e2bc834281bf 0x242a4e7c16514d5 0x114c435490b88aa 0x21ae3a48a9e88a7))))))) (q (q (q (q (q (q (w 0x2ada535c17d0481 0x11b424a4a6f841e 0xac24e8a56953f 0x9a41328aa294af) (w 0x2ca627181f09633 0xb543234b2b8a26 0x2cbe0e081f0965b 0x7ca24bc2e9092d)) (q (w 0x9943014b3182d6 0x1224288460384d2 0x211c4e74b33890e 0x1342423c1db039e) (w 0x2c5c1834b2d965a 0x2cde027857c966b 0x134a273c4e708f1 0x11924ebc4a313ae))) (q (q (w 0x74c15d4b399022 0x2cf622188ec9677 0x233259fc2990bad 0x12b43e74b418aae) (w 0x5c53a4b438f82 0x5a454e8b458026 0x17625a3c201040e 0x80454e8013002e)) (q (w 0x1eac1328b49840e 0x4c00b86109697 0x9b45a6c7bb001a 0x2d3e0cc820104ca) (w 0x1922181c3030951 0x14bc3cb4b518aa2 0x2d5619284de96a7 0x209a5abc20d1009)))) (q (q (q (w 0x9b44234b598362 0x2ccc15d8b271632 0xa745514847841a 0x156423c4b5b853e) (w 0x199633e866496bb 0x220c25d82b70c05 0x147a423c84710b6 0xdb447a4b5f8736)) (q (w 0x113c48347ed8fda 0x1c6c3f6871e96c3 0x192c31885590aaa 0xaec0fb88470e3a) (w 0x220c42d8603053e 0x208412f8aa08fdb 0x1c642338937132a 0xffc25584ad0e22))) (q (q (w 0x1fb42a3854507f2 0x211c38e88830ade 0xfb23f6c85b0e1a 0x1fb434b44318862) (w 0x10941a147ed93f6 0x1fb439044258a3e 0x1c8228fc85b04da 0x216c28f826d0b12)) (q (w 0x2d1c15d451f9106 0x1eec29787b68b13 0x18442978a9a8fdb 0x1fb40068013002e) (w 0x216e10088b69043 0x9a413682651042 0x147a5b1c51f0aaa 0x2d3c58c4b6590b6))))) (q (q (q (q (w 0x2c625b3c26d0f76 0x10944ae4b19968e 0x1914310863710ae 0x12b423685450c86) (w 0x1edc3ce87ab0f5e 0x2c642ac856f0f66 0x1554132884716ce 0x10965b28b630a3e)) (q (w 0x34009801702a1 0x156c2124b19890a 0x2d1e0bf89d6884b 0x9b428f8847084a) (w 0x9941348b651632 0x147e00b814a884b 0x1e1a1e5c3cb0a79 0x1f2a29ec68d06e2))) (q (q (w 0x110c3d34b638a5e 0x110c3d24b658da6 0x71c2d34b678da2 0x2dae297873a96d3) (w 0x1caa5b6c0b71461 0xf4c0af4afb95f6 0x133c18b89ee82bf 0x2dbe256854493df)) (q (w 0x46405080a300a5 0x231447a40538236 0xaea051c8ed0143 0x404148411b8542) (w 0xdb403f48c58542 0x2dce0d881f496e3 0x23f2461c56f1185 0xfc41fb885d0622)))) (q (q (q (w 0x2dd61ff8a3091fb 0xd9a596cb2d069d 0x25fc2eb4b77809e 0xe0428a4b798aea) (w 0x2df61038a5896f7 0x271451d83fd0a85 0x8ac12b49c58aea 0x2e0622d86a296ff)) (q (w 0x28b622384491459 0xb845c089071239 0x1a7c35384470892 0x2e0e22b86a49703) (w 0x17cc5c14b819702 0x2e0634f86a71702 0x2e065c0845d0d41 0x1a9c00980170d29))) (q (q (w 0x190234ac6a7001a 0x1ebc00b8013001a 0x5c006814c9707 0x4c00686e6970b) (w 0x1ca25c3c77f002e 0x825c4c78102e6 0x3bc36248819102 0x2e3625e84729717)) (q (w 0x18e6290863903d1 0x1e7a55ccab90ced 0x3f45c54b8f88da 0x194619286509717) (w 0x7b25c8cb331545 0x244c4c841ed82d6 0x1ac3c34913801e 0x2d43514b938d1a)))))) (q (q (q (q (q (w 0x5cc4914b95818a 0x1c8c0d387349247 0x49c022805e972f 0xac454040458256) (w 0x2a060048b2e80bf 0x62a597c0f10d75 0x2dc3954b999502 0x6a5cdcb950d32)) (q (w 0x342ec4b9d8026 0x1eac5cfc013002e 0x2a6e00b8a9a9743 0x1a225d1c0670ced) (w 0x19c3404ba580ce 0x29fe53f8572974f 0x1a3a5d4c0670d19 0xe1428a4bab80ce))) (q (q (w 0xc3c18a87d0975b 0xac42bb85ac975f 0x2ece06282589763 0xb24ddc2b11375) (w 0x18144fb402d85c6 0x1514247805e976b 0x1fa42b986430b9a 0x121c2a74bb78562)) (q (w 0x13b45794bb98916 0x2ef610582ba9777 0x17ba5dfc2110575 0x10b25e0c57706e2) (w 0x2e6c2f546b78d6e 0x1fa2f5c2b10e56 0x275a5e1c1dd03ae 0x19c33f4bc582d6)))) (q (q (q (w 0x221a5e4c711178f 0x184c2384bcb8aae 0x14bc29b8abc979b 0x7a400f8176979f) (w 0x128c58a89d682ef 0x2f4e5a9854497a3 0x298a5eac31f1371 0xe8a531c79716a6)) (q (w 0x136a1d1c4230782 0xcd438b43c18c4e 0x1c5e19a83668847 0x1fa25ebc0f90af5) (w 0x7441a74bd98562 0xf045d84ae795ce 0xe3c2894bdb89da 0x17de2fb857297bb))) (q (q (w 0x81610482050dd5 0x82626d88af0acd 0x221a457c31f12f5 0x119a5efc84b0666) (w 0x113456f4be18706 0x2f962338be388c6 0x26ea5f3c9dd12ca 0x2fa63c5888701fa)) (q (w 0x135e2b584d70859 0x16265cd826f0b11 0x25825f5c2a90dd5 0x28da2c4c78f0b12) (w 0x9d43754a378562 0x9bc15d82a917db 0x2fc60bd81f297df 0x2fce49c824d0089))))) (q (q (q (q (w 0x7ba5fac37507ad 0x163c51b4bf782d6 0xdb437e88ec946f 0x15dc4be85ef10ae) (w 0xac40fb820d0f2a 0x24c413b8bea8dfb 0x22bc4dc4bf98576 0x1b0c33984430ef2)) (q (w 0x15dc3cc879517f2 0x28dc30585730aea 0x3f43c982b10dfa 0x1bf62a885530f16) (w 0x8343ca85770ae5 0xa4c2c4837f0576 0x154c3c588870dfa 0x22ca2c4c7430562))) (q (q (w 0x1bf615d8bef03a6 0x2584457c2791735 0x15d42ea87990b1a 0x3f41588be9050a) (w 0x80437545d58f16 0x28de5f7826f040e 0x175414c86c30bd6 0x8ac3c5888701fa)) (q (w 0xa9c5f545d58e56 0x112c12681268bd7 0x3b407786c30bd6 0x2fac42f828497d7) (w 0x804375826f1736 0x1cac11582b1040e 0xaec55885ea90bf 0x2fe60e78bf697df)))) (q (q (q (w 0x171c15d88b304aa 0x1b0c07782850ba6 0x8ac158885f17de 0x217e3a1872b0f2e) (w 0x212c12683750089 0x2fac225897708ca 0x8043ca86eb0aee 0xac410682070416)) (q (w 0x2fbc14c86c30526 0xa643618a371736 0x16243cb85d510be 0x9bc35145898e86) (w 0x80433f86eb027a 0x1bf42eac2070416 0x2fbc36146fd8b12 0x175437e86a30272))) (q (q (w 0x18c45d845898b12 0x1bf656f84668bab 0x259242fc0c10af5 0x154c4434beb86ea) (w 0x3f42a9878a97df 0x2ff64b2846297f7 0x2ada5ffc11308c1 0x2b7c2344c01898a)) (q (w 0x30164f08a049807 0x186a603c3d10255 0x105c56f461b8562 0x26ea604c46308ca) (w 0x15e45b74c0b8456 0x303e27884b2981b 0x144c44f835305c1 0x304e1aa807e9823)))))))) (q (q (q (q (q (q (q (w 0x2eb260ac21d0cfd 0x27f40f44bad843a 0x27f614981a70562 0xac407a82291309) (w 0x27f60b689fc982f 0x2a1260cc13104b5 0xa5c60c817102da 0x305c4c2828301f2)) (q (w 0x15cc2c785cd055a 0x155c5f440f98562 0x161c0b6805e950b 0xa545db846f0c2a) (w 0x1ba43c684d5150a 0x68c15885730b9a 0x2f5a07cc22b01f2 0x13b428340f581ea))) (q (q (w 0x69c2a887928347 0x5b407a85808b0f 0xab460c829702e2 0x163c2e689850506) (w 0x19fa07ac2b10ae6 0x2f7c03383670706 0x17444be884b0e22 0xac42c487990aea)) (q (w 0xdf43ca416d8e86 0x119421e88f911da 0x19c33f838317c2 0x212c443816d0f26) (w 0x173c2e8865312fa 0xac43ad878f050e 0x1d0c5fd85890e22 0xc20b6c7990aea)))) (q (q (q (w 0x1e4c036807113fa 0x15cc4c285bd0aa2 0xac4374878d0eb2 0x2fec2c487110e56) (w 0x5b414b87990aea 0xe0c5e340318e86 0x212c443844b08ca 0x5b414c86c30062)) (q (w 0xc62c487110e86 0xc20b6c0bd10bd 0x1d0c2c487110b0e 0x26f460884648063) (w 0x1de433f8be1043a 0x1e5403a80671622 0x1e3c2e8897d0aee 0x277448741718eb6))) (q (q (w 0x19c3bc867f17c2 0xa1c14c86c300ea 0xac43ad878f02e2 0x1124487417197f6) (w 0x221c5e38be11512 0x1e3c0b882ad9096 0x243c5f041718eb6 0x19c3bc867f0fbe)) (q (w 0x161e3ad878f00ea 0xc40b881a70f26 0xc63a185890e22 0x3d409a813311a9) (w 0x1ba43c687590aea 0xd9a099c7970456 0x19fc1be8be11672 0x19c2c38b110ef2))))) (q (q (q (q (w 0x4d63c7879500ea 0x4d42bb82ad01e9 0x1e343ac81330f32 0x8ac3ad86e90f1e) (w 0x298a099c72b0f2e 0xac433180f90c76 0x2f2c5a985750f2e 0x3e42c3879881f3)) (q (w 0x4cc0d387930e56 0x16243a180310e22 0x3e613886ea8063 0x4ce15881a711c9) (w 0xd9a09ac1fb0901 0x243c41c41719022 0x161e4878466855b 0x1626226844f0226))) (q (q (w 0x1194233844f121d 0x11bc29885208b9f 0x160a237c61302aa 0x1192298c07100da) (w 0xf3460847df871e 0x2356298815490bf 0x19fa472c3f908c1 0x11b45ed49fd80d6)) (q (w 0x201e256880694c7 0xb82542c44b08c9 0x25c426e44c98992 0x2a26487846292e3) (w 0x2ce622689330b9d 0x9a42f58bbf0dd5 0x1b425dbc03104ca 0xe6c4644bcb8a5e)))) (q (q (q (w 0x8c64e3823097af 0x22da4e3c1b1069d 0x165c07f42038406 0x1d43604007800e) (w 0xaf416083e281ff 0x51c04582308b2f 0x314428864e8463 0x2fa603a878290a3)) (q (w 0x1a46bc2e911ad 0x1a2a003c06f00e6 0x19c3364bfb80ce 0x305e034868c9823) (w 0xe6c4fb4c198f0e 0x28fe0388a3e9837 0x145260ec0750f11 0x86e1c284c70436))) (q (q (w 0x2e1260fc3d91735 0x43a5c2c1690026 0x2a6a087c0170026 0x1d45c34a9b8f6e) (w 0x1b3c07887a29843 0x309603a87409847 0x309e03a8a9312ed 0x30a63bd80f30d81)) (q (w 0x30ae241847f0a85 0x1282616c0f70bb9 0x2e72617c2cb058a 0x1c8a5cec00d002e) (w 0x40c3734c3181fa 0x23443e44c33820e 0x3c162818491a3 0x28ec2854c358596)))))) (q (q (q (q (q (w 0x125e0b98496986f 0x30e61e683d501d5 0x176261dc2e90931 0x1e1261ec0150032) (w 0x183261fc78309da 0x3106009800d002e 0xf6e1ae83db1215 0x4c00680170bc1)) (q (w 0x14440ed834e9887 0xa260d38288988b 0x10ba623c1db0a21 0x2e1207dc0fb0652) (w 0x5cc54f4329839a 0x312603a8784953f 0x1f22625c0750ef5 0x31363de87c516de))) (q (q (w 0x1d2c3a78b6f0ea5 0x1b4c52f87a6989f 0xaba52fc7530f92 0x1d4c3698c5181de) (w 0x1d3c0d387c498a7 0x2efe14f8bbe98ab 0x2d3262bc0670cd5 0x84410b8c5984ca)) (q (w 0x343774c5b8576 0x310a62ec0170026 0xadc6134c438f66 0x317e17487be984f) (w 0x31863d380fd0ea5 0x2e7262ec79d18b9 0x8746214b9d8d0a 0x254c54d4c638422)))) (q (q (q (w 0x4a41ea80ae98cb 0xa9c54d4c678246 0x27a45c14c698552 0x1d43c04c6b8d9a) (w 0x204c0a88a2a98db 0x25bc17d89c1019a 0x2584625481393da 0xfac2544c4b984a)) (q (w 0x28ac1fa4c6f84be 0x23cc29487fe98e3 0x12344b782fb1506 0x1a0407e867698e7) (w 0x23da63ac13700ce 0x31945a644e589ca 0x314e62987c898cb 0x31c263bc9530f95))) (q (q (w 0x1fa2638c2fb1506 0x108c4224c79856e 0x1ffc57e89c1141a 0xbec54186b51456) (w 0x1f32211c9d7091a 0x1f0c3e488d114c6 0x31c2531c7530f9e 0x121c2504c71891a)) (q (w 0x31de63b87cc98f7 0x1f2263ec2fb07e9 0x3428f4c7f8ab2 0x1fe228fc01302d2) (w 0xb1c4014c81895a 0x320e17d88f71007 0x57410c84c1069d 0x204e1d888128983))))) (q (q (q (q (w 0x2f6c53f846b1789 0x200c1b54bc5834e 0x30de61b85089007 0x183e15b860f18a5) (w 0x11e023804b0245 0x152629c4ad0cb9 0x32163e587c516c6 0x2a2a563c4ed158d)) (q (w 0x1efc3e087bd0a5e 0x25ac4b086c49517 0x322647686aa990f 0x3102645c4ed1301) (w 0x1ac3c04c418d92 0x84c62382ba991b 0x1fc18c8038988f 0xac43fc403980f6))) (q (q (w 0x184436f85e1095a 0xd943d34c8f8bb2 0x32463a986d30f9e 0xe243ac2a910e9) (w 0x1ac3c44c9383b2 0x94460f4c958d1e 0x318e10b8c62983f 0xa1a142c2b10509)) (q (w 0xac414142878562 0x21fe158887e8507 0x2d22572c2d915c9 0x11541ae4b498f56) (w 0x3ee22b80fa86bb 0x2c3a1b7c2b506dd 0x15e42744b0f859e 0x2276599889c89d3)))) (q (q (q (w 0x10922d5c2d90b55 0x5142d34425856e 0x2da60a28b688b4f 0x1ada5e7c149179d) (w 0xb5c60046b78562 0xe8e16083a29803 0x2612428c2b510a1 0xacc49149858562)) (q (w 0x17de15885f69247 0xf6a1b2c2b106c9 0x15d461b43db88b2 0x14e09f805288b3) (w 0x2eca09fc2d9161d 0xac45bf4b0f856a 0x210615a884096ff 0x16aa22ac45515d5))) (q (q (w 0x120c5e745ab862a 0x2ece1678c0095d7 0x17ba144c2b10511 0x2ccc42f45ef8aee) (w 0x1f3464287be90bf 0x1e545b18918979f 0x2b22600c6ad0f9a 0x2eac15b87ef00ce)) (q (w 0x2f1c1ff8c56986f 0x2e8a61bcbab186e 0x1a43504c5781de 0x68e25581a2990b) (w 0x119c64bc9bd083d 0x326e49c83911933 0x1d0a570cae112a5 0xac427e8c9d95f2))))))) (q (q (q (q (q (q (w 0x110c5bc44fd96f2 0x1be2650c299193f 0xac464f4ca38562 0x1d0c3c585eb0d86) (w 0x1aea2f5c2930f32 0x116264fc7450886 0x2ec42f786310ed2 0x328c3874ca58562)) (q (w 0x1e9c5b287530736 0xac41ff87ee9947 0x1a544108b4d0dd6 0x2bfc6474ca790d6) (w 0x328e65186d295ff 0x326264bc89f192d 0x32a623385170636 0x231227ecae109f9))) (q (q (w 0x301c2314235846a 0x2dc5ba48c5889a 0x2a6c34a8b4d0dd6 0x17ec61b821118ba) (w 0x9a415d82b70cc6 0x4f43524ae184ca 0x27c43684b758d02 0x19b2603c6af0f2e)) (q (w 0x27c46204cab827a 0x9a462e86950dd6 0x163414f82a1053a 0x9ac15b880d15c2) (w 0x2b861b6845893e3 0xa54233869d0d26 0xfe457c83ff07f6 0x272a349c95309fa)))) (q (q (q (w 0xadc349469d816e 0x1d4434e87a49397 0x2f1c4e586af0d1a 0x300465382111756) (w 0xaec134826503ee 0x1fa4321862b13e2 0x1a7615b880d0b1a 0xaa44e5c269194d)) (q (w 0xa4c27e4cad854e 0xa9c1548b4c995f 0xadc2f58caf1946 0x1e946348c068bd7) (w 0x163434e82690bd6 0x9ac4f882b7101a 0x1a7609c86ce8bd7 0x319434a83ff0dd5))) (q (q (w 0xaec132821113e3 0xa745a64c0784d2 0xa7454d4c69853e 0x156c2f54ca3853e) (w 0x100414a8ae09963 0x1ba43ac874308ce 0x254c34983f90d46 0xaec0fb8c0109fa)) (q (w 0xadc3f486430c56 0xadc5d58caf1756 0x32bc60344fd9962 0x1a4e27e8cb1056e) (w 0x2d32374c13912d5 0x1b4c570ca53054e 0x1d4c62d80b70dd2 0x9a434987990d62))))) (q (q (q (q (w 0x32c4406858d09fa 0xe5c02244fd856e 0xf4465682bb180e 0x112c231893b083e) (w 0x24e405b86e90da2 0x1abc3cb87cf0ea2 0x20342c685eb09fa 0x119a1cbc2b71962)) (q (w 0x112456f84fd92ca 0xe5a2f5cc09088e 0x27c45a6439784d6 0x9a425d869384ca) (w 0x1a4a4f8c2b7072e 0x1a4e13482bb0426 0x25b64b681391955 0x30061cb821d186d))) (q (q (w 0x76c654838f186d 0x1a4c60089311396 0xe5e1cb82b713e2 0x1a4e23184171409) (w 0x119a1cbc26b072d 0x27c61c7821d192e 0xe5a494c9291931 0xba43cf439784da)) (q (w 0xb32600c3e11462 0x13740bb833d0586 0x13b40d388f51776 0x15445c141778562) (w 0x12b425b853502ee 0x16ec313847f0972 0x2ec43fc87ef0c62 0x1a5443583ff0562)))) (q (q (q (w 0x9445a686eb1886 0xb361358265072e 0x5544ae83230bb5 0x23b42b2829b15d6) (w 0x327c35d862110ae 0xef4462862b0c5a 0x1d1c1b6811311ea 0x13b436e873f0e7a)) (q (w 0x24a4233429b8e8a 0x1ac3a0829b0647 0x154c158874d0ea6 0x209441184b9096e) (w 0x1d3c3a9874d09da 0xac433b874315f2 0xdcc3f9429b8aa2 0x14dc29a84b9096e))) (q (q (w 0x1d3448c85490bde 0x1b743a78af90cee 0x1a6c3a987470e7a 0x208e3f486430e86) (w 0x12b425b853502ed 0x1fe43f78c2b0972 0x188c3f486430c56 0x24a62d685bb12fa)) (q (w 0xfe4233836d0bdd 0x24b45dd4c079252 0x29fc60387c309da 0x188c3f4862b034e) (w 0xffc640492d92fa 0x24b43e486ab0f7a 0x301e27684e8925b 0x24b43cc87910f26)))))) (q (q (q (q (q (w 0x2af2496c7e90c56 0x2eec40f881b08fa 0xdcc2ed4abd89da 0x12e425b815508b2) (w 0x24643fc85370a6a 0x1da435587ad07fe 0x1f243c986890dee 0x18ac128892d178a)) (q (w 0x208c5fd87e90c86 0x75414d855106e7 0xb340b281c50422 0xaec135855503ee) (w 0x98a14dc39704d2 0x1a1222cc52b1332 0x5ac22c80d700ce 0x198c53f852d0bf6))) (q (q (w 0xffc15881a70fde 0x2c64375886b1706 0x7dc1098695169a 0x27fc15d826504d6) (w 0x9a414d85510aaa 0x4cc3e2429b872e 0xdb464c44598e9e 0x28e64f8add0146)) (q (w 0xa6a411cc790ca5 0x165c3ac49998572 0xa4c2a980a28b2f 0xaa4135874d0e9e) (w 0x1554498826910d6 0x28e1cb829b1332 0x176a5e2c8830ff1 0x2bac4768155067e)))) (q (q (q (w 0x194c31185370a6a 0xadc3f4897d0fde 0x7ec5e284ad096e 0x1d3457c81c50146) (w 0x1cf436e874f10d6 0x77c3a187530e8e 0x9ac13489310526 0xe5c14d89990aaa)) (q (w 0xdce15883728147 0x2af2496c2b11259 0x3292575c133028e 0x246429b853516e2) (w 0x2bac3c986f70d56 0x1fa432986430c56 0x1234158897d0c46 0x9441b9860f125a))) (q (q (w 0xaa40ec81c50a32 0x15540518269059a 0xa4c4cc826b072e 0x2a5414343738536) (w 0xb34154837318aa 0x25f42e882690526 0xa6c2aa80a30562 0x11f42df42cd872e)) (q (w 0xa1c5dd881b0116 0x4ce2768133034e 0x176c1b9c44513b5 0x1fe40aa84b71476) (w 0x24641ff85370a6a 0x1da43d68c6b0d56 0x190c09987930dee 0x188c2e887e90ca6))))) (q (q (q (q (w 0x183a099c2b112fa 0x15541348b4d0552 0x9440fd81f90266 0x9a449882930a32) (w 0x4ce1cb829b04d6 0x22c3fc81910b7d 0xa1c0e283ff0a6e 0x116462186ad1232)) (q (w 0x1f343ca87b118aa 0x190c2e882cd0266 0x28c15887e912fa 0x24c4149851904a2) (w 0x26642aa826b04d2 0x176a045c3970536 0x22a051c155088a 0x2ae2045c3970aa2))) (q (q (w 0x76c654838f0702 0x99413582b910d6 0x22c13485550536 0x191c44e4133872e) (w 0xe5c2a889391602 0xae4135808b04d2 0x52c18141918536 0x5a40068013002e)) (q (w 0xf6c61442cd9632 0x69c2fb8ac3127e 0xf6e15885ad106a 0x11663c983ff0d55) (w 0xfe4231843d07b6 0x311c52f84ab0ff2 0xdb41c082cd10ea 0x2ccc57289f11932)))) (q (q (q (w 0x25f42e881910aa6 0x154413485550526 0x4cc15883970116 0xa6c15c826b04ca) (w 0x4c00b8afe8117 0x1e7a099c6eb001a 0x8220c8c6cb01e6 0x1e4c3c884ed08da)) (q (w 0x8265a987970f2a 0x2d0a14dc46d1181 0x1aa2166c7f912a6 0x2a2a1cbc79107fe) (w 0x2cfc35743db8532 0x1f945d045bf8d22 0xffc2b386590fc2 0x2084621869509da))) (q (q (w 0xa7414f8b830dd6 0x219c44046478526 0x206e596889c8f5b 0x2be41ff82990d21) (w 0x1b0c14c874290cf 0x67c4eb486790ce 0x223c23c8aa11183 0x329a447c55902fe)) (q (w 0x24b6100820704ca 0x81c5a382651631 0x74c155493f8402 0x272a4ccc9310576) (w 0x109401049cb84d6 0x1bac1ff882493e3 0x2d2c5c186951886 0x7dc2ac8265169e)))))))))) (q (q (q (q (q (w 0x27c44478201040e 0x191a52fc08b04d6 0x180c5a6888f0ab2 0xaec14f826b04d2) (w 0x191e0458a5f1262 0x22c323892d1101 0xb3463b488f84d6 0x22040e989ca925b)) (q (w 0xaec498808b0c8e 0x24c45c84647911e 0x180e1348603041a 0x12ec15d8b091101) (w 0x191c30181650426 0x94c47646478116 0x11641fc88670cba 0x8da129cc81095a))) (q (q (w 0x26d428248678416 0x215c318829311da 0x7dc322864b0576 0x12b427688250a92) (w 0x32743a78753111f 0xac43a585510e9a 0x21924dac6470aaa 0x22044da89cb927e)) (q (w 0x26d604586470aaa 0x2d2c52fc9e90265 0x7140514a8b8f56 0x1b2c240813313b6) (w 0x1bcc3b287ab0e96 0x12e425b85370a6a 0x9a42a485471902 0x194c3218c2b04ca)))) (q (q (q (w 0x26d432385550fd2 0x276c2a98b648147 0x1f2436984ed0903 0x94c1cb4ac38ea6) (w 0x194c2a88ac30146 0x191c2aa89b50fd2 0x9a41328a8a8147 0x119c1b6865c84a7)) (q (w 0x12b464083f908b2 0x94e045888104a6 0x9941348b4f14bd 0x154405182530f76) (w 0x191c04585551102 0x13c41b940a3936a 0x14dc29a81c50966 0x9a448c81330a92))) (q (q (w 0x194c32186cf04ca 0x1db437d89b50fd2 0x1f143a787bf0f66 0xffc32385550aa2) (w 0x28c3ca87cd0d5a 0xdce154885284a7 0x94c13282690266 0x155444080a30f66)) (q (w 0x1ab2051c6470116 0x9ac05141338d3a 0x22c2aa88811396 0x2c4c40d40a38c8e) (w 0x29a44e74253869e 0x1554440820d04a6 0x191c05185510116 0x11642aa87ac88b3))))) (q (q (w 0x22e32380a30116 0x2f3c3df82450965 0x17bc27886fb0eda 0x2de42a28c4d0aca) (w 0x87c5d481c50a5e 0xef41e4899d17c2 0x156c56e8acb05a6 0x119c231836d087a)) (w 0x190c32988bf07f2 0x10943f4897d125a 0x28e13481f70116 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222853085791537283609668050962),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(16,95663820357678),(22,747680010643497031),(23,381132868086438622483239765877504878977034),(24,117660227911766),(27,109960827576454),(28,6494010602255776055430),(32,316947410474810426097557692478),(34,66498447197157976588845200),(35,846770748727132299),(36,111611974123661),(41,3166841946425577600608726120151796729356886022),(42,13651113095330943262770),(47,1396179110363324454),(48,6494028618853308776584),(69,1117010367614025822),(71,990895282651816076),(72,133604085973038),(80,1715933587616432176),(81,185597739790401325186679833989935472325292145089691695),(82,114363101438023),(84,544758000112440531846423511178),(92,3122240455364105195389047207106953556619509767),(106,117659959230615),(107,1026919683100868776),(111,968382784086392978),(112,118761685950614),(122,21269676406271695972141966920209743906),(124,1121513966503526486),(125,1558304301049856011),(127,113260167028764),(135,68916815309192502525001883),(136,119859250954395),(137,1026937277300465858),(141,12550799517),(153,1080949682677350433),(154,2454461274167221018898747011489826),(159,16174882969),(160,80273610948643),(165,873790146729820294),(166,873792345753075846),(167,873796744135131270),(168,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,873793445264703622),(173,873797843311214726),(175,5050926655077383331691285249196232),(180,107214464712872),(182,14351864157160289263626),(184,8412710712440176369864),(186,136903627743435),(187,275403362341450366303255695384010518183786573726081064),(188,96768768680071),(194,8523413684433464967302),(195,1035927981531660455),(196,73148498570860252624249006),(197,1035927981128999046),(199,7302553858654636807934968194465862),(200,8486484144393913065499),(209,13577853047339735670832),(214,10994520702001000833034),(215,10994736874783114616842),(221,837765199746654346),(222,1053944579064430763),(223,1053937981860438154),(224,1053944578930204810),(225,1053944579064422538),(233,12685009069),(240,8620303888645783627377463232553007),(246,96768767647783),(257,102816082665617),(258,8892294512816187367510),(260,40214015230224041072210711570341658666),(269,1121528812259319953),(279,11289920813158069854226),(280,282270278373146871828672757766),(282,842273747042017427),(283,1441853),(285,837769598330101906),(286,1089973376620331187),(287,1089971177462849682),(288,8929061901822569136274),(297,74962293200719305290145964),(302,9003105606938620518551),(319,936852638154465425),(321,1414163272303001642),(322,1414163272303001626),(323,1414163272302936090),(324,11585037213481465954351),(333,299616552599090953313529299026),(342,9187564041575570415810),(343,11585037195888474431514),(358,5030636814202585928513700313628734),(375,12027664488512367419398),(377,9187505488733436240066),(378,132505044328583),(380,68916704772860842610278535),(383,127007553347719),(385,8523413693231168536710),(386,4908912642396202648349303235002568),(387,1035945575462789254),(390,13208332681419164295238),(393,70428415467721786926940354),(400,2028466290842674116885172300431366),(401,1117010369292394648),(403,75264524660127665212825794),(404,1026919682966642856),(405,12175256455500821782538),(408,114363102503051),(412,1053962173263995018),(415,1630361895557636173),(416,12322848430735546228806),(417,14020070494803673833564),(418,8634058125027915120778),(421,130307833176236),(423,1085496168627437740),(430,12322906976431257542726),(434,7708172398800219968447085843800093),(439,10551960978765352484889),(441,11745468573),(443,8892357580805304344770),(444,8412670175645416308881),(446,132506856317129),(447,3547423),(459,8486466127797655748697),(463,968376736504135827),(465,247616723276773655335487995922),(466,12470512453668838203410),(470,499761),(475,981902380739747986),(476,1089990970819895442),(477,1089990970954113170),(480,1914089222441812010),(485,134706416476340),(487,68916594074383651178037387),(491,120410483581133),(493,63143238737189537170682219542423756829),(516,118211795427475),(520,9187505488733838868674),(529,5030636817228700979763500968902807),(530,12550856767),(536,8154447287659701821638),(553,34760011924706101771681818),(554,12765628834750780792858),(567,549957784193497929607120731413282958934050),(568,194621209362531),(569,8560329705972183711912),(570,1085489020191482032),(571,1062978720112394410),(572,16242262243),(576,7707929741095119811982755447136285),(587,108202698242195238399959087),(601,2454431560583041301546289728946210),(602,13208413748962376736809),(605,16174768301),(608,132506856513705),(612,72846377841457033391915177),(614,1117024664621465768),(615,1080992019110232232),(616,1117020816129196200),(617,1117024664621220008),(619,63145347830451359732031829871780257818),(624,8117508747569197695121),(626,1058472921260548303),(627,16242204843),(628,13577348635934797389872),(638,1026935077941559449),(639,11543978038),(640,131957301846188),(655,1026919682631073959),(664,1823994136123162642),(670,8929151952371149840465),(671,136355885252788),(697,237503102304318),(701,14351864145614343323654),(702,1035945575932575878),(703,14499438098204019736582),(704,14315123789751604543522),(705,14942159955973048975366),(706,15089733908562725388294),(707,1121521665501135042),(708,9187505490932325171357),(709,1616826354777767958),(710,3514655),(711,3547451),(712,1040456872678252694),(714,3449113),(715,1540348726613663766),(717,3547421),(720,7896057741189812011054),(721,38689094625415645897162774),(722,3187043),(723,247605539200129040543652315146),(724,986407080079573139),(725,136905439715529),(726,233105055793214),(727,14647165200672710262850),(730,13613976375965979590694),(733,3481903),(734,3547439),(735,940907575625044458655772532760),(737,3383607),(739,3449143),(742,3547447),(743,1121521665501053085),(744,3416379),(746,202867479396411),(747,1711434386572542012),(748,1035908187906162790),(749,14942313105852063088706),(750,2028448957264014187361744988487686),(751,1089951383434608754),(752,1080944184179867760),(753,1612416766616059942),(757,1026941124584087697),(758,114852675747837181495312435),(759,4169446097500903030832),(760,3514703),(761,8412710713539755106498),(762,12507189738243388162054),(763,4722789854223926640666),(764,2842967),(765,3449175),(767,3514711),(769,132503433478190),(770,2842911),(772,3514715),(774,702641815480746012),(775,614088988508887499495306936367),(776,1116972981198831736),(779,316946806196426614562297086022),(780,3449191),(781,11585073225236054728730),(782,596757225045801650684908077250),(784,3383659),(785,3416427),(787,3481963),(792,3481969),(793,316944992291129799113852895294),(795,3383667),(796,2353044269853599608671035514503206),(797,3449203),(800,1053922586415644778),(804,15705358563),(807,1288077325875019802),(808,32342160285471893740584982),(810,69521204589668203077582931),(811,576509136654090295),(814,4169446102999400841278),(815,1085496164869308585),(816,792728652710289544),(817,230906032537662),(818,13825851536),(819,1026938926433222791),(820,13893214406),(824,284754017687187866719820660758),(825,1558304301049831453),(830,13825605679),(841,1085492869287395481),(842,810742502202212376),(858,1044962122311327951),(859,232760536037143348928926007322),(874,13893156939),(875,127008760471591),(877,819735405792378934),(879,837749804301860922),(881,316940156329556390618482655294),(883,927821796849270862),(884,10551960980964375732246),(885,963869287847886934),(887,981864992377716826),(890,100949254004974105169363023),(892,190773858123838),(894,1026939476524941457),(896,2842959),(898,12765570287955625001019),(900,13208918209852317950050),(903,104575551798932480008347677),(905,68916852369337478341583042),(906,8929206035155875651785),(907,120410483581067),(1000,1094495120471548102),(1001,196819561537603),(1002,196819561537571),(1003,1026942225639678146),(1004,13893189833),(1005,126453501706287),(1006,3383655),(1007,16175038609),(1008,3449209),(1009,2596448045819939095722619451408464),(1010,13872496542763753201752),(1011,1035947773545725979),(1012,227057741840446),(1013,3088695),(1014,136355684065397),(1015,4722911482202540408894),(1016,36574286196931022469922886),(1017,2028448957264014187371642338213922),(1018,3481959),(1019,316947410622438425180156444710),(1020,4722911475605470642238),(1021,36574286196931022201487422),(1022,1855553423341944936),(1023,74962256293719262832951494),(1024,1026940026280878283),(1025,1026940026280861894),(1026,129205167063215),(1027,316949224232528776009104212016),(1028,129205167055014),(1029,91277699689437103546294314),(1030,235304079048766),(1031,4722789855323169898518),(1032,1026942225639629000),(1033,5030639293108779559533449582338231),(1034,13893157009),(1035,936862535705477259),(1036,16645005524),(1037,74962293200719305290121384),(1038,132506722082992),(1039,13577348635934796931113),(1040,9150675030637351862389),(1041,209465555796015),(1042,4464621031426389377072),(1043,132502896615594),(1044,132506923163821),(1045,102266796662930),(1046,132506990739663),(1047,1044962122311065775),(1048,16175005903),(1049,963850593868234838),(1050,3481935),(1051,15369183352),(1052,16175005897),(1053,2842939),(1054,2580767),(1055,3121499),(1056,170430141227058),(1057,8412710713540224868546),(1058,1040449725382910154),(1059,1974335),(1060,1085494516071653546),(1061,14362984543),(1062,2810167),(1063,1292567181607092246),(1064,391843407506702362),(1066,1040432131183337622),(1067,3416445),(1068,14315123807345938333762),(1069,12550791341),(1070,14430003350),(1071,8892326058356624605360),(1072,119858445148206),(1073,18136064257745605194104854),(1074,127005875372207),(1075,11745239101),(1076,3416411),(1077,837768498281513018),(1078,127008023118031),(1079,118211460325577),(1080,9187528005075795230806),(1081,2941271),(1082,16174653597),(1083,131951596937240),(1084,117659421892654),(1085,15369683039),(1086,8412670175095660544198),(1087,1414180314733232157),(1088,102266259095598),(1089,12483674175),(1090,113261375381550),(1091,14631485535),(1092,14362894431),(1093,127005875364010),(1094,8929260079443331440723),(1095,4722911480554145505368),(1096,1085481321395232934),(1097,136354072559711),(1098,13208413754460270542886),(1099,136353267253343),(1100,136353804124255),(1101,102816149790859),(1102,9150670557827942449320),(1103,132505715417264),(1104,36574249303445074409619530),(1105,36574175489444982247063632),(1106,1769553),(1107,136351657074840),(1108,118211460325511),(1109,7933032288087505436807),(1110,118761685803158),(1111,136903560445975),(1112,614091105900292577526392905928),(1113,103916332482716),(1114,36574286196933221828517948),(1115,102816149790893),(1116,1116996073896181912),(1117,1121528814205796553),(1118,2170465435547780508135207559380998),(1119,3416435),(1120,9150666052579115155622),(1121,36574286205938771480272946),(1122,117110606110860),(1123,114363102060679),(1124,1666398390298755122),(1125,4685796227187843842207020829040662),(1126,1053944579131490442),(1127,11745444009),(1128,9150639005139001606187),(1129,118210788794518),(1130,247607957051772773401427722258),(1131,108202661326189092844003375),(1132,3121467),(1133,1058472920455176331),(1134,13872496541113814605912),(1135,13651108582383788974135),(1136,92918464479368),(1137,1121528813870399654),(1138,14765654105),(1139,1026941126060925122),(1140,132505916866767),(1141,13577650385356504006736),(1142,1711429987989159996),(1143,127007553347785),(1144,8412683686994054316182),(1145,118211393167510),(1146,1657386792460615728),(1147,127008023109834),(1148,8412710713540291920066),(1149,118211594215559),(1150,8412710711340798935190),(1151,8412710711340798976150),(1152,1085485721589465289),(1153,96768768565387),(1154,74962293209726508034818248),(1155,1026940026482163906),(1156,1855549574514278488),(1157,38689574245281106435366974),(1158,132506990534832),(1159,1121521666105114818),(1160,8412683683694915371158),(1161,68916926151810173283926151),(1162,9187568547375831777492),(1163,1026942225773822146),(1164,13872528070710125060121),(1165,66801232180508277658476742),(1166,66801232180508277658476745),(1167,564567459146313913631591989442),(1168,986402681496641734),(1169,3837386676579804241942),(1170,75264635363109006095352008),(1171,1914089222441615402),(1172,174244678729133972939874965528094473322543),(1173,819750794995089425),(1174,5030636817228663644870905437028414),(1175,132505044336838),(1176,1482928),(1177,1085492868750647490),(1178,1121529363693240532),(1179,1769677),(1180,136353804820632),(1181,1802441),(1182,569518614729860658275137683650),(1183,9150666051476381900975),(1184,10551929457416050253841),(1185,113812742299787),(1186,1058466322915647686),(1187,100065222246447),(1188,100067236249654),(1189,11745443985),(1190,10551929457416452915225),(1191,614091105900292577526392914120),(1192,14765629585),(1193,544998783139381310),(1194,38689094629935189986885658),(1195,1085492869287567554),(1196,136903627784342),(1197,132506990739625),(1198,1630365194696540234),(1199,1121528813870252208),(1200,1288079525166710806),(1201,247615514129579598823893295138),(1202,1026940025743884441),(1203,1693419988130340905),(1204,8892384613399460028624),(1205,10551960980964577091606),(1206,85772108693537),(1207,1040449725517127830),(1208,13356379571894910541866),(1209,1544768760739938326),(1210,117109666349102),(1211,4722789855321626198038),(1212,118761684885527),(1213,16174932170),(1214,228707009282110),(1215,209465555796030),(1216,4722888959806357078078),(1217,68916852369337478610018498),(1218,4722789853673566847002),(1219,38689094607401247119392793),(1220,1089990971021205705),(1221,16174932166),(1222,13577744960948678787176),(1223,38689611147777001522683933),(1224,118761685926023),(1225,113813010128967),(1226,918844286824349742),(1227,12483715223),(1228,102266393976988),(1229,15975159621249294188566),(1230,69521204589670402503540930),(1231,118211594469465),(1232,136903963369680),(1233,75264524655621866092437712),(1234,15906570445),(1235,13208413754460270772294),(1236,931037904200553343609918537827),(1237,70126220951341723301773506),(1238,1040455772629557383),(1239,1121530463808970968),(1240,129206576603275),(1241,129206576603341),(1243,108208048433055081739894822),(1244,1558296054712582203),(1245,4722789854223926706202),(1246,1745104),(1247,127006881923177),(1248,1040450275608510671),(1249,1121528814205984976),(1250,511804786775567017320404041085301027045410),(1251,72846414752945833545949355),(1252,14497259677),(1253,1117024664486863023),(1254,1121523315976560841),(1255,9150670557827942441133),(1256,1950092727203282966),(1257,10551947485560401297437),(1258,11745411217),(1259,9150666051479267508390),(1260,1085496168627699916),(1261,14020102016151365050397),(1262,13758603409),(1263,38689611147776452572176413),(1264,16711909589),(1265,316949224343168704206558650393),(1266,62480003920856322745138433435848073238),(1267,11812593707),(1268,11812577437),(1269,8966158070098450620623),(1270,1040449725516931207),(1271,8855486620551492485288),(1272,842273747309936686),(1273,1896085819988279400),(1274,8929206035155875692742),(1275,190221619183645),(1276,1094493471136735379),(1277,1253439),(1278,963849490866495535),(1279,16174776465),(1280,70126220951343373106135234),(1281,1040450275608019079),(1282,1085492869287542978),(1283,9187568547375831818456),(1284,8892384605151780503753),(1285,75264561580636860640370904),(1286,8929264583050610270409),(1287,1121529364297220297),(1288,1085496168560591049),(1289,1085496168627699915),(1290,614091105752709606742278381768),(1291,1058460275534569670),(1292,38689906390261073732845630),(1293,132506722107561),(1294,132506990731433),(1295,8412710708042062643357),(1296,1026942225236975816),(1297,120410684907718),(1298,1089990971155439762),(1299,1040450275608486035),(1300,1040449725315375251),(1301,74962256293719262833090758),(1302,69823878793458374527279298),(1303,120410684915919),(1304,12618090910408166268950),(1305,109413152407687),(1306,1026941675548303554),(1307,963866538062061654),(1308,1026937277166174402),(1309,299615645683329272013247643682),(1310,113261911916591),(1311,14942272563557865635867),(1312,1026942224498704541),(1313,8412688189493700214941),(1314,819754099772031030),(1315,1666398390298886226),(1316,113261912653878),(1317,132502896590993),(1318,1035927981598785670),(1319,1044962122311000233),(1320,14765645969),(1321,11611119761),(1322,851280396406726710),(1323,128106460790951),(1324,1040428282691272873),(1325,12550848575),(1326,66498447057536491931697290),(1328,1540279456911474743),(1329,5030636817228811678226396602105950),(1330,1026940026482221263),(1331,7969961822627082592394),(1332,130303940485293),(1333,73146875099735434166681735),(1334,16174669994),(1335,72846340947968885301567633),(1336,69521315270132641979064454),(1337,8633913996643820191879),(1338,873794544776331398),(1339,1040455773166624934),(1340,69823804979453883109982342),(1341,13651113095330943262802),(1342,1878064824006098994),(1343,38689094494803559316799526),(1344,8633913992795529773191),(1345,125908511481958),(1346,14698545309),(1347,8412710711890353340573),(1348,1121521666306441410),(1350,1080943082922958895),(1351,113261375111214),(1352,163425616307353245215308726278),(1353,927843788289327131),(1354,1080966175620202523),(1355,1121528814071316649),(1356,1089968428347703312),(1357,1089970077414260850),(1358,1026919682966675591),(1359,108203104088588605979025455),(1360,1044962120163614886),(1361,8412526042313250930856),(1362,12483739711),(1363,56826413423925238221193362),(1364,1089992620489990290),(1365,851283145722814630),(1366,8080646800015084404883),(1367,11812593833),(1368,1433769),(1369,316945295002213565533790887965),(1370,14497218653),(1371,8892375604000108069040),(1372,927843787483856943),(1373,126456052375686),(1374,4237642543514947281423974719777342669803847714),(1375,112712559599764),(1376,136904902541418),(1378,1089984367642452046),(1379,8929278040516533821549),(1380,1089950282781990928),(1381,119861264679068),(1382,963870387493060671),(1383,56826413423925238221193367),(1384,8486321992267675230262),(1385,995415378980602012),(1386,127005338452103),(1387,103916399616169),(1388,1704025),(1389,121510666248348),(1390,14631379100),(1391,1026937277300359313),(1392,9150436333259024638072),(1393,96768768532615),(1394,132506856513737),(1395,75264524655624065786445995),(1396,8892357585203820658882),(1398,134704805904540),(1399,1117024664621359272),(1400,16108036313),(1401,13355929156955920621615),(1402,13893189777),(1403,11745468586),(1404,9150422813659485626426),(1405,9150548930945954291766),(1406,1117024664621293736),(1408,74962293182682366792278184),(1409,995415928669397190),(1410,1080981022584717456),(1411,1026937277166207170),(1413,129204428857517),(1414,129204428857483),(1415,170430141227046),(1416,16174948399),(1418,15637799081),(1419,1053962173465305226),(1420,124806650757288),(1421,68916926156309924821926082),(1422,1085467577835462710),(1423,120960105160751),(1424,819754100107386934),(1425,8412706208841018761410),(1426,1026938926500774082),(1427,1491007),(1428,130307899916463),(1429,1085496716772638895),(1431,837755298705260571),(1432,11812593703),(1433,16175112368),(1434,579425459663930110100766802054),(1435,8486466158037581258886),(1436,9187564041576711209117),(1437,11812593837),(1438,14020034461607131578397),(1439,14020070494802264154141),(1440,986390584720933002),(1441,9150675058121249792105),(1442,68915929865478614002499718),(1444,1035926882221416550),(1446,1116991675178483832),(1447,100617193644152),(1448,16309338339),(1449,1089988765688963158),(1450,13355924648408021327914),(1451,132506923262127),(1452,132503701938349),(1453,8412566580757278351528),(1454,16242204859),(1455,13651113095330339184727),(1456,8412710712440646025373),(1457,1090003059340124272),(1459,1089990967061004381),(1460,247606446115881703097323814922),(1461,1116992770998689846),(1462,12618090910408166268953),(1463,13872528070710125273191),(1465,102816082665638),(1466,981868291314892833),(1467,114363102224523),(1468,4464630031478080127036),(1469,132506722099376),(1470,127005338452137),(1471,1396179110363324438),(1472,121506236194840),(1473,1053941280395296874),(1474,1026919682631098536),(1475,927840490828922958),(1476,8486430115490425069607),(1477,119857236893723),(1478,75264524642109965081100456),(1479,8486484121854260568154),(1481,1089984369185931311),(1482,117657945169943),(1483,8633913996085943459883),(1484,4746653355894328173782950527434919),(1485,117659959230487),(1486,810742502202146832),(1487,8486529193589024817254),(1488,1035926881885814886),(1489,102264245534767),(1490,128652524994607),(1491,119856431841327),(1493,136349106503727),(1494,132506722099345),(1495,1094495120404390089),(1496,233104049160251),(1497,1121528813668868272),(1498,157786026164253),(1499,963872585375948886),(1500,16711983320),(1501,13355951674954057474095),(1502,12617900177),(1503,12550774929),(1504,34156102430726847872761873),(1505,130306087952529),(1507,117657408553007),(1508,117659422294102),(1509,1089956879851757596),(1510,222109000056931),(1511,916150591401302634678472015922),(1512,9150666051479267565734),(1513,113647956231747514967851094),(1514,1558357077675171899),(1515,13651135613328006242354),(1516,227057741840443),(1517,4169446099700865785898),(1518,132506990280849),(1519,129206979223647),(1520,14497210513),(1521,8412688190043053072529),(1522,1026939475316678801),(1523,1026927378205712529),(1524,128656685744175),(1525,8412692693643553161369),(1526,963869287847764054),(1527,16309207135),(1528,127005405601961),(1529,5030582340007367972860350663164048),(1530,14698537165),(1531,96768768688167),(1532,851277098341736487),(1533,131951059927087),(1534,1026941675011326105),(1535,8412706208291061620930),(1536,6937153602757642903437406078885910),(1537,8412706208291061514385),(1538,1121528813669023938),(1539,13577348635934730281008),(1540,1026941674339901585),(1541,38689869402176441069002778),(1542,1693419988130340967),(1543,20106784483844557119990172721619501090),(1544,85771571027996),(1545,995409880616927377),(1546,1085485169819435024),(1547,133050571571279),(1548,133054732566642),(1549,1558308699096408093),(1550,136353267253295),(1551,83568722632727),(1552,927840490828922927),(1553,1080983767806246939),(1554,113262180384815),(1555,510087516992149416944947429398),(1558,16617195854582279560451134473835200518),(1559,15571148995),(1560,837769592356388891),(1561,8080601732130087682126),(1562,127006680727726),(1564,995412625906122888),(1565,13208332681419566997542),(1566,126456924520550),(1567,1080992567254687822),(1568,810742502202245148),(1569,1080962878159519856),(1570,1085496168627544240),(1571,16175136941),(1572,131955220676655),(1573,86446239810705904330080278),(1575,931005871798895159291025457210),(1576,1414189110826229789),(1577,36574175489444982179889214),(1579,837748698682466331),(1580,1116993324445925496),(1581,1116996073963004024),(1582,981883686357368922),(1583,8855473044873370263623),(1584,1117012566838542363),(1585,98967925956720),(1586,614091406139237879451667333182),(1587,56826155056903920744022156),(1588,1116996623987441784),(1590,126457662455855),(1591,8523413693781260034199),(1592,74962256293718162583183510),(1593,74962367014717750265897110),(1594,5801308944721869864794707848331286),(1597,127008962789574),(1598,1040450275608486038),(1599,136351992184938),(1600,38690090848697360352739390),(1601,8523422702080295076047),(1602,113259898404881),(1603,86446239585475346231984150),(1604,114856586624225539609034776),(1605,38689906381258822280511550),(1606,1035941170838364177),(1607,41210936217145906969877612866856271960),(1608,4237612590693866447093745742183917967482011710),(1609,57128239009920278980599942),(1610,1117005966950203439),(1612,1117010369292337304),(1613,74962256217145972794523792),(1614,9150548933144977547322),(1615,981886983817895994),(1616,36574249217867882644856861),(1617,1089975026223218802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577395,get4 s2577395 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577395 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae40518c5b1755 0x11664f9862e8147 0x12b4276852f0a0e 0x1c8438c871f0e36) (w 0x322c3d745358e3a 0xb1417087ed0f66 0x1134225898913ea 0x24dc2338463087a)) (q (w 0x8d40578abe8c8f 0x1eec3bb81cd05c2 0x1014205892d18ca 0x9a4212864707f2) (w 0x14d405182a104ca 0x1f6a051c08b03ee 0x2b1c2a24535895a 0x190c31585350a0e))) (q (q (w 0x208c2b345358fd2 0x310c5c1882109da 0xaec149829f04d2 0x28e4f880a31262) (w 0x28a34ec2111841 0x1a22051c5550ab2 0x1a43c2471980d2 0x1c7645b8b4c8e37)) (q (w 0x2d245c18c071885 0x1eb6100820703ee 0x20842a284ad1741 0x28c42d88239886) (w 0x99421287e90c86 0x2d3c38e442584d2 0x28c1328269084a 0x1eb2051c26b0aaa)))) (q (q (q (w 0x81c4358c430baa 0xf6c36544258402 0x179c17743db8e96 0x84429a8bfa8bab) (w 0x220c3f486431046 0x99405184251102 0x298a29ac1f704d2 0x14d60518535169e)) (q (w 0x55426e833d0bb5 0x207c2828403034e 0x2b1c35787c70ea2 0xf0c241852f0a6e) (w 0x12b43e987d50a8a 0x89c6078af2867b 0x1d3c2a2846d0802 0x2d8c3e286ad179e))) (q (q (w 0xcf43e586fb0eda 0x208c0e2864707b6 0x188c45f861907f2 0x24b431586430ca6) (w 0x220c3f4897d0cc6 0x994051808b1102 0x169a19ec26904d6 0x136c274818d0086)) (q (w 0x1884318849509b2 0x190c32582450fba 0x22d40e28c4f1186 0x14bc25684ed08da) (w 0x1d1c3a6874b10d6 0x63615887510e9e 0x18ac56388a50a09 0x190c2a2892d07f2))))) (q (q (q (q (w 0x77c0c684ad0fd2 0x28c1328269067a 0x194c32383da8787 0x2602274c3f90fd2) (w 0x12cc36784f1088a 0x151420082270c8e 0x1f143568bcf0e9e 0x1f2c37d876d16c6)) (q (w 0x208c0e284e90786 0x24b432188bf07f2 0x77c0c687e912fa 0x994051808b067a) (w 0x1fca0c6c26904d6 0x159c19f83c50a66 0x1b4a113c29913b6 0x12c4257822713d2))) (q (q (w 0x13b43dc87750e06 0x2f6432981c508da 0x12520e2cbb10c4e 0x136c0d081c517ee) (w 0x13b423687f50c4e 0x1f245318b4d1762 0x1f3c3e687c30ea6 0x9941348535031a)) (q (w 0x154c64f418d8146 0x154c3cf41c58ad6 0x2292113c9db0886 0x3204285833d87f2) (w 0xcfe3f4862b095a 0x100c200815302ed 0x1ef43548929157a 0xcfc37987a90e96)))) (q (q (q (w 0x16f431586530c46 0x220c2b987e912fa 0x28c12884251102 0x9ac132818d0a32) (w 0xaa40e2415383ee 0x54c0c682bb0526 0x9a4132886b09da 0xcf42a441778146)) (q (w 0x196431887e10a0a 0x13b425681770cb6 0x320419e865c82ef 0x5de25681770562) (w 0xea443f82210a55 0x118c15484510d9a 0x154c3d082bb126e 0x190c1fc85450a5a))) (q (q (w 0x15cc3f48c810b1e 0x5dc3a68b830562 0x63405186490116 0x12b40a9826904ca) (w 0xaec1548b9e82ef 0x1fa432982270d96 0x1d2c3de82b109da 0x63405181770f56)) (q (w 0x54e0a9826904ca 0x110c07984d70bed 0x1f1414c85530f46 0x25f443487e90ca6) (w 0x19c44041778562 0x1a2c15d8201038b 0x1b3c113c2a914a6 0x54c3a78c4302ee)))))) (q (q (q (q (q (w 0x634051826504d2 0x5de24086d282a7 0x23445dd848f14fd 0x7dc10085071102) (w 0x9a45a682a90576 0x189c329817704ca 0xac45d887e90c62 0x1f343e484ed0ea6)) (q (w 0x28c0c681530f86 0x5de5e5854482a7 0x155c1498c9f0bad 0x215c44182010576) (w 0x313c32186450fd2 0x6363a8886b0a5e 0x151428581350a09 0x4d625687d30faa))) (q (q (w 0x1f04365829916f1 0x10f42df8403026a 0x9ac233846306da 0x194c321892d07f2) (w 0x1fd431882b10fd2 0x994134818d1762 0x2c2a19ec0a302a6 0xcf4440833f8402)) (q (w 0xac43f486431046 0x9940518153031a 0x10f45bc433d84d2 0x1f2c36784630532) (w 0xac449683f9067a 0x9a41328153031a 0xdb409a418d8146 0x18ac321861908ce)))) (q (q (q (w 0x1fa433183f90806 0x2ebc23341359902 0x21fa19ec40b15ba 0x15440c643c38442) (w 0x220c09a418d82a6 0x1a6c43583731102 0xb1417041358e96 0x11340b2898913ea)) (q (w 0x119c23188230896 0x1fa41fc8643126e 0x63409a82b1059a 0x9ac132808b0146) (w 0x89c621413584d2 0x63409a826504d2 0x4d60a985510146 0x54c0c6c5571921))) (q (q (w 0x1fa432985730b1e 0x1d4c158897d10d2 0x1a3a113c1350146 0x2d345298373038a) (w 0x28c113826504d2 0x28e0a98551026a 0x29dc63881970845 0x19f427281358d6a)) (q (w 0x11e409a867c82a7 0xa640778284832f 0x1abc09c86d0838b 0x4d433e89f0844f) (w 0x22c051855908f2 0x118c21e8c8a859b 0x310c4108b8307f2 0xadc1668bbf18ca))))) (q (q (q (q (w 0x9a4132855913e2 0x2b7c48380e0859b 0xe2070c38910ba 0xe603f80e1019e) (w 0xaec45981d902ca 0x9a413582650d3a 0x11e409a83899102 0x220404580a3032e)) (q (w 0x97c48843c5859a 0x4d425386690596 0x19f424682fb1506 0x10062ab8add09a6) (w 0x2a6c4358ca118b9 0x76401c44039882 0x100c0b282110576 0x1004134826b04ca))) (q (q (w 0x220444183c50aae 0x28c0458269059a 0x2f843348ad28073 0x31ca166c2fb14a2) (w 0x97e17d84a704be 0x134c12f83890cf9 0x15544408269067a 0x28c0458039067b)) (q (w 0xa340e788b28073 0x5fc49f82bb03de 0x178201cc0a30072 0x6c37386411782) (w 0x41446283b913da 0x73411a8c670212 0x994135821f03aa 0xadc15d81f704d2)))) (q (q (q (w 0x736150855913e2 0x294c63283f90c8d 0x9a44f882b7039a 0x155423c813504ca) (w 0xe4051808b0ab2 0x22040cb808a839b 0x22040a980a3039a 0x54e04580a3039a)) (q (w 0x99458c81351841 0x22c134815314a6 0x73444080390146 0x97c57e886c82a7) (w 0x22c134867d032f 0x65a0eac8810146 0x994610419784d2 0x7541348a53032e))) (q (q (w 0x22c0e6888102a6 0x28c4e580390146 0x1e2403a87208073 0x1c820a9c479026a) (w 0x30720cbc0391756 0xe404580a3059a 0x155c0cb8c5b15c2 0x28c045826902a6)) (q (w 0x28c19e80390e42 0x316c1348ae10116 0xe439080670d1e 0x195201cc0a31396) (w 0x11b450c88311072 0x2a6c4108ba107f2 0x99463281691706 0x9a425d88470147))))))) (q (q (q (q (q (q (w 0x54e01c808b0ab2 0x15142558b110a29 0x22043f486430a5e 0x1d4462887c6832f) (w 0x31445c141cd8da2 0x65c109886b1882 0x734423888104ca 0x15cc2c782691102)) (q (w 0x9942014197908e 0x155c56e84d1188e 0xe44238269032e 0x28c045415382a6) (w 0x28e01c887504d2 0x118c4ce844d0311 0x31941fc88311072 0x5a442380a30aae))) (q (q (w 0x54c43a808b04ca 0x3162051c03904d2 0x183a0a9c2690976 0x6263a982b1031a) (w 0x6240c6c87518b1 0x15cc32986090b1e 0x1d4c1588bd9101a 0x28c390826902a6)) (q (w 0x21b433e40a38072 0xbec4c541899622 0x7362218b3e832f 0x2de414989ff0311) (w 0x156c62e8443108e 0x12ec1328a9b1882 0x77445941d584d2 0x8741c7807f0a26)))) (q (q (q (w 0x7540c481dd93fe 0x75601c808b0146 0x119c232821d10bd 0x5a40c4cb110312) (w 0x9a40ea887504ca 0x28e04580390146 0x111c2248ae505c1 0x7745d541d58aae)) (q (w 0x28c0c6803902a6 0xe413488470042 0x4c4157866c8147 0x2e9463a8ba300ce) (w 0x20342b9858d0b1e 0x220413581dd12da 0x15542a88553108e 0x98a098c0a30072))) (q (q (w 0x5ac1b4846707d2 0x7dc53f8b110cfa 0x88414989ff0576 0xe407e82890bee) (w 0xac42b9858f034e 0x154c62e408b8116 0x9944358b830116 0x2204134813110ea)) (q (w 0xe405185510aaa 0x227453482528117 0x2ca410682690147 0x22c1068269113a) (w 0x22c10688650072 0xb1c1b540398072 0x1a433b408b858a 0x54e034866a8263))))) (q (q (q (q (w 0x16a20c6c16b1199 0x75c28041dd819a 0xcdc0f8847706ce 0x168c3bd41b98372) (w 0x1c041ae41d78e82 0x8d61748786843f 0x97e0a381490a49 0x28c41f082350f81)) (q (w 0xa2627d89ce846b 0x10ea166c37706d1 0x11b45aa433d865a 0xee61c287168713) (w 0x5f4004855b1681 0xf1622d879282fb 0x1dea196c32d121d 0x22c2200c45708ba))) (q (q (w 0xbd64bd838105ea 0x15b436182990411 0x228a104c7430aae 0x239c23283f906da) (w 0x1e540d382090896 0xbd422d87910e86 0x9b444c887b001e 0x212c2ab83c510f2)) (q (w 0x154c23c89ad0aa6 0x156c0be884b0aae 0x13b40f0864a8413 0x1fb425687e508da) (w 0x1eac3d787b70f66 0x15b448389950f76 0xdd449041e187f2 0x154c136800f03c2)))) (q (q (q (w 0x33c17e83f511e6 0x7860048a730412 0xbe217ac45d0efd 0x241c4c883f5074e) (w 0x11743c042f9801e 0x29ac58f88848807 0x78417a82f90892 0x154c10480cf0016)) (q (w 0x108e22e878483c3 0x22a20f0c55b03c1 0x2c7a212c2090702 0xbd406782f90892) (w 0x78421288850412 0x11e4254417d82fa 0x60c4f683010762 0x2c1a0bec20902fa))) (q (q (w 0x1ac3bf4183801e 0x155c0be41e18d0a 0x1e7a104c88702fb 0x33c33342f988ae) (w 0x33e0be84010412 0x33c104c4570f39 0x117437340cf82fa 0xc0622b86ee82fb)) (q (w 0xda21d8c4570f45 0x541d4811307d6 0xfa440b8906884b 0xc041048467002a) (w 0xfa620080cf019a 0x241c23183d304b9 0x10941f483750226 0x5410485510c92)))))) (q (q (q (q (q (w 0x33c06684010602 0x23c212ec553110e 0xfa61ba81130752 0x14ac20684051031) (w 0x8e611c83b513f2 0xf3e42e83a9079d 0xc041e7833111e1 0xfa42a886490472)) (q (w 0x23cc42e80cf0412 0x10042a9888704ba 0x116c41942398aa6 0xcc622d879084bb) (w 0x267a1e7c45b0f29 0x29ec2a182e30726 0x1f7431b87e1134e 0x11b42b686530cb2))) (q (q (w 0x115c3d24425895a 0xec417c88a1088b 0x123e22b87a08903 0xd0a258c4570d01) (w 0x1fb43dd84e9884a 0x14063d987b70f5e 0x10942b245258f56 0x1edc2b687ed0f76)) (q (w 0x10345dc452d89da 0x14d622e87868a67 0x29ea29bc45d0f05 0x14bc14d456b8726) (w 0xa6e1fc840d112e 0x1c52274c52f09d1 0x15ac1f645a78816 0xd9c318898c8ad7)))) (q (q (q (w 0x22843f2831f0c96 0x12b4276856d07f2 0x116c5a9879711ce 0xcc41e783c51132) (w 0x8e4444887b1096 0x2943f843318aae 0x1fb423688a1014b 0xd822d4c7b70f5e)) (q (w 0x1c4c2dfc2c5058e 0x16a61fc85570b52 0x1ebc3f684ed0fc5 0xdaa2f3c4ad0ada) (w 0x179c0898801058a 0xfe42ab85a906da 0x1ddc4c145a9880a 0x16a620285a90f76))) (q (q (w 0x260c00a80190bc1 0x101406785a90f66 0x16fc3d587128b53 0x16a43d58c3d0226) (w 0xcc411c80cf080a 0x7f40f889748b53 0xfb2307c56d03ee 0xb82323c2c9058a)) (q (w 0x10cc1f682f10a02 0x155c21e8449088e 0x16a411c84630c8e 0x183c05045018662) (w 0x10ec083804b07b6 0xe0c0898687074e 0x156c2b6846106da 0x155c3de87ab0c8e))))) (q (q (q (q (w 0x247a050c3350f7e 0x1eac2ec80a10892 0x77432385010f86 0xcc411c80cf0b52) (w 0x30cc14c86c08143 0xd6418f843b0e82 0xa6c3f888a10726 0x776297846d07f2)) (q (w 0x18ac17186370ad5 0x11841b685050c2e 0x109421e856703ba 0x11b429784e909da) (w 0x14dc29a8897095a 0xcc405084030846 0x156c11c80cf0ada 0xc02050c26d0aae))) (q (q (w 0x33c40b83f7019a 0xc020eec401110e 0x123a14dc0150032 0xe4c1f28a7b142e) (w 0x123a198c401110e 0xb8c3f8846d1366 0x190c31b833103ba 0x241c089852f0a86)) (q (w 0x221c2b683f9080a 0xa6c22282090802 0x77617c84ad019e 0xcc61d881fd0961) (w 0x8e41d881dd08c5 0x117c0b841dd8142 0xd66510836682e3 0x169c0ee817108cd)))) (q (q (q (w 0x28444384010412 0xa640bb43db8472 0x215c3f08ba30bae 0xcc4285862d0c5e) (w 0x33418081b910c2 0x44c1e4844d07e2 0x5c41ed836d0706 0x10f4274848f0ab2)) (q (w 0xbe42b684ad03ba 0x169c22282090762 0xa6c11c88870802 0x224a0b8c0cf0142) (w 0x286050817104da 0x28220b8c5ab0721 0x11941b388f917be 0xf5c43d88891062))) (q (q (w 0x2840bbc8870702 0x22c42438a128373 0x2404178843083bb 0x121c4a7423985c2) (w 0x24141a9833193b2 0xd9a1ebc36905e2 0xd9a0bac2e102ea 0x103420581dd83ba)) (q (w 0x155c0dc80a10702 0x240424382e087b7 0x1124223843513b2 0x155c1ed88e90c8e) (w 0xf6e0dc80a10702 0x10342058a15120d 0x8240dc80a10702 0xf961ed80cf0536)))))))) (q (q (q (q (q (q (q (w 0x6e41c0826d07ad 0xf9447483db0412 0x26c418044258142 0x169c1ac83f1019a) (w 0xf9447484250aa2 0x33c0dc83db0412 0x143a0dcc0a10702 0x212a180c4870912)) (q (w 0x33453843598372 0x10cc1898968819b 0x119422489070aae 0x1004066817d002a) (w 0x6e405080cf05ea 0x110c4ed431386b2 0xf6e3bd86c10e82 0x5449989071279))) (q (q (w 0xbd420080cd02fa 0xe2c1ac81b9019e 0x2860508313070e 0x22244438a2d08c9) (w 0x336050884b10f6 0xcb20dccc7b1455 0x54453b4313858e 0xcb617d8a2714ce)) (q (w 0xd66066886d0141 0x5f600a801902f9 0x2c0a1c3c45d0e81 0x241c1f2c2e105ee) (w 0x5f42328449088e 0x33405080cf05ea 0x30fc1ed40cd86b2 0xd64066840087b7)))) (q (q (q (w 0xd665888884819b 0x3341c080a102fe 0x14340f98358884b 0x155c23c84250946) (w 0x3341c084010142 0x3341c084010aa6 0x2a3c578882e86b3 0x118c2028adf0cfa)) (q (w 0x2842b8855708f2 0xbd44258359019a 0x154c067817d0802 0x111c1f244258802) (w 0x5f4212845f0892 0x33c42582f50802 0x44a1f2c0cd0142 0x10344e08647074e))) (q (q (w 0x3342ab8479026a 0x2842468a8306b2 0x31bc4e0442587ca 0x10c427284788863) (w 0x109414d890707ea 0x12340678a8305f6 0x3341f283750142 0x15c42da88f4884b)) (q (w 0x7f422d867e8863 0x253434d41fd879e 0x18d40d3837f0e86 0x7f60fe88f50862) (w 0x25b4120887902d6 0x12c08380d31116 0x28406785710022 0x3341f2838306da))))) (q (q (q (q (w 0x3b41ac83cf110e 0x5fc0fe887881a7 0x2644b6826302d6 0x34c12e81030126) (w 0xf1c1af843b01da 0x15c417989650372 0xe0c050836d019e 0xd641e7888706ea)) (q (w 0xf9406688890226 0xf1423c846310f6 0x1094443855b0aae 0x191c2f98aa881a7) (w 0x12345418a271382 0x7f6066845f0142 0x221c444887b0be5 0x34c1f280cd03fa))) (q (q (w 0x204c20687d081a7 0x123454180d306b2 0x7f61f280a105f6 0xa6c089890713d5) (w 0x12340678a8303fa 0x3341f283750142 0x2860698bef01a6 0x336050845d0e51)) (q (w 0x212a067c00f02f9 0x34e06782f512ae 0x18c412a86d70a09 0x232431f863d0b9a) (w 0xe8a0bec5710ada 0x1414044847d096e 0x18c45bf85210686 0x192c2e6863710ae)))) (q (q (q (w 0x151c32686430c8a 0x225c19d852f02fa 0x118c1fc840d120e 0x212c1ec82f50ada) (w 0xdb4066822b019e 0x1194069842309da 0x14d42ad838708f2 0x225a044c5570a6e)) (q (w 0x118c1fc840d1146 0x34c21180890806 0x155c29b846506da 0x6406840899096) (w 0x28408988f1001e 0x33608982c906ea 0x1eac3d985e70f75 0x103c2028135019a))) (q (q (w 0xdb41fc8479081a 0x116c01840cd8702 0x2240508465019a 0x22623185570ab6) (w 0x1cb2066c45b16a5 0x2da2069c0a108ae 0x1364021847f02e6 0x89424984990ace)) (q (w 0x13ac25a84db0456 0x2414236805505c6 0x215c64182f906d2 0x19143ee86210c6e) (w 0x101420585470c86 0x221c2b688e907f2 0x14bc06982090802 0x22424784451126)))))) (q (q (q (q (q (w 0x100405284808087 0xbe423683b10a5e 0x10c09a88e5088a 0x123c4498401110e) (w 0x1412021c4790112 0x13b417c84ad08b2 0xdb41c083b1026a 0x15b424784790086)) (q (w 0x224c2978401110e 0x241a021c089088a 0xcb2052c2c7065e 0xb2c19b80a51152) (w 0xd9a0bec135108a 0x10041048887014a 0x90622b874483fb 0x22402181fd08c1))) (q (q (w 0x241c0c1829a83fb 0x10044438405014a 0x10c1ba84630412 0x10e044840103fa) (w 0x221c021840d08c5 0x3c14d40438112 0x2962a980428113 0x8242028c830801)) (q (w 0x10040ee80a5110e 0x29444389a10816 0x17343f089e48307 0x25bc31486250166) (w 0xc7c235852912ba 0x15b442282fb0372 0x2420dcc3f90ae2 0x22540b5817303e6)))) (q (q (q (w 0x2420fec36105c6 0x13740d081a703e2 0x1f7431081fd063e 0x2374412864303ee) (w 0xec427681b905f2 0x10042aa82410306 0x102c1fc848f0086 0x34c44389a11126)) (q (w 0x118a048c461014a 0x10040488375120e 0x29444380890412 0x2c92021c0430aa2) (w 0x10c22480cf05ea 0x241c162887c8123 0xc0422384490816 0x2943238238814b))) (q (q (w 0x60e22384490602 0x3c00c80d110b9 0x14b43d541b9920e 0x247417041fd8f5e) (w 0x1eec3bb82e08473 0x11e212ec40d0816 0x98e09a88450666 0x10f405085250371)) (q (w 0x103c20680430892 0x103405282630aae 0x246a050c0430122 0x2ee40fe40a585f6) (w 0x2942ab82390f66 0x112421e81830c8e 0x10c04880a1088e 0x117c58140918aa6))))) (q (q (q (q (w 0x112406782e1061e 0x24417a8043088e 0x155c2968b828143 0x5943d98bb91506) (w 0x191c2f9816702c2 0x2841c0845f087a 0x2462a980910086 0x15942768177079d)) (q (w 0xf142a3864510ae 0x15b41fc8311128a 0xb8442585f3087a 0x10c223844910f6) (w 0x210a050c0911112 0x212c444804310f6 0x24406680a10122 0x132c21a89ee8143))) (q (q (w 0x243c48a84c3141e 0x112417080a11132 0x2224021887b088e 0x2462a980911096) (w 0x10c1c0886d07ad 0x2441048401110e 0x4d427482f88143 0x123c23c80a10762)) (q (w 0x10042228893087a 0x2960488043110e 0xd1c1a988451209 0x3344de82e0819b) (w 0x82404488870702 0x33604884010086 0x19342e680b504ad 0xfe420787e51702)))) (q (q (q (w 0x34c44380430ae2 0x90411584670122 0xbe429780d30ab2 0x8240be80910762) (w 0x169c05280cd1126 0x24422288870802 0x15143f58b7e819f 0xbe42ac84ad0482)) (q (w 0xf2447f89c10166 0xec4067845f0226 0x169c29780a5019a 0x100444380430ada) (w 0x224c04480d30412 0xbe2052c091088a 0xfe44088845111e 0x221c44984010ada))) (q (q (w 0x82405083b1091e 0x21bc23380910086 0x2860488401110e 0x141411089d10c69) (w 0xbe432484ad0a56 0xf4c05989c109da 0x44c1f483b10752 0x2841b6845f0702)) (q (w 0x10c2b8856d091e 0x22406982090802 0x24444380a51126 0x2842a880a48143) (w 0x2960af89248143 0x284066c40d08cd 0x2492067c091110e 0x34e1e483d31382))))))) (q (q (q (q (q (q (w 0x33c1c0837b0226 0x82404480a1081a 0x10c04888870802 0x600080b88087) (w 0x275a044c3ff0d41 0x2ad2048c14b02ae 0x20ac29540a187f2 0x1c8a05cc5390752)) (q (w 0x33e39a86b9055e 0x2a5a0abc4bd1401 0x12f4251815f8326 0xf4c2954177971a) (w 0x2ee4069417d8792 0x6d452640d3881a 0x6e618783ec8307 0x7f615d88a71165))) (q (q (w 0x8263d9876f05c1 0x2c6075824d0161 0x115211cc0430fd1 0x1d043a6821f843e) (w 0x149c1f642418e8a 0x98e18b830f0a9e 0x1be214dc6f908a9 0x1aec3a786730aee)) (q (w 0x2a943a287410e9a 0x115436642af8086 0xa1c14c86c10d8a 0x321c2ce85d110d2) (w 0x1be217ac0431716 0x1f3217cc4550aea 0xe4199c5750aee 0x127c0be43378086)))) (q (q (q (w 0x15542a8814f119a 0x5f424f81f286b3 0xd64008882b041a 0xb7c4898b111102) (w 0x15541f8899d126e 0x2b2c1e483ed15b6 0x22021acc04308ce 0xd7e02180751296)) (q (w 0xf6c1c3c5770f09 0x68442b835f0747 0x10c64382f50b3a 0x1b1431986cc86bf) (w 0x2aca1d8c0430d82 0x1aac35086a509da 0xf1602181390266 0x10c199897f0745))) (q (q (w 0x1d44ea88808747 0x5f424f83a30086 0xec41e280c71056 0x2cc1af8aa50666) (w 0x154421e855505c6 0x2e404a817c8763 0xfb42aa854f0936 0xe4204ac3c907e2)) (q (w 0xdb449b83590762 0x2541f683f108ce 0x2bb456d83c9133a 0x3c412040959596) (w 0x212205cc7450d76 0x2c4417a88810342 0x15442aa836d0172 0x9061c7896d0086))))) (q (q (q (q (w 0x1b04362821f0d99 0x4cc2bb8b8b078a 0x32c120839106be 0xb8c05980b9012a) (w 0xf244ce83ed07e2 0x119c49b8acb06da 0x15542a8843d15b6 0x1eec07e82f8812b)) (q (w 0x1e743bf8bb90f5e 0x154421e84671266 0x15545528095089a 0x19443d740b98086) (w 0x1a02065c79d0efe 0x87e02185a300d2 0x90639880b50d4d 0x75e021821f03ad))) (q (q (w 0x1e7a10fc0430e09 0x1e843d187a718a6 0x12844068609043e 0xfb419983930a52) (w 0x154418b830f04c6 0x10c1b68555154a 0x15dc07e829a85eb 0x8243ce877f0f5e)) (q (w 0x10f423382f51482 0x254227844d0aa2 0x10c05c8555154a 0xa6e41c8a408173) (w 0xe4c48542f58e92 0x15dc233830f07da 0x1d3452082f50e9e 0x2e43a487450e82)))) (q (q (q (w 0x15542a8843d154a 0x1a434240b9812a 0x119c499838f0efe 0x98c19b42f5889a) (w 0x2ee419b42638722 0x1134233826315be 0x25417a80b9089e 0x2e61d688ec812b)) (q (w 0x1ada131c0430df1 0xc9402180f30532 0xccc158826285eb 0x1b14276898e85f3) (w 0x10c19982b10f46 0x115414088ec862f 0x189c304865309ba 0xac45d8880d0fd2))) (q (q (w 0xa0602184ed0aee 0x8342688189151d 0xc044b4885f0432 0x154422f840d0816) (w 0xc5a0c4c2b1012a 0xbe65c582f908aa 0xcdc39a80b50b45 0xbe43d086ab0666)) (q (w 0xc5e02182b10746 0x290406583370481 0x1034207840b062e 0x15542a88189087a) (w 0x8744b640cb812a 0x102c180885f1482 0x1b320c4c45f081e 0xe8c19982f9078a)))))) (q (q (q (q (q (w 0xc9414042418562 0x8243ce877f0f5e 0x102c120844f1482 0xf3421e840d081e) (w 0x15542a880cb0312 0x2e447a40cb812a 0x217c10e81308173 0x2543a087490fae)) (q (w 0xaba0c4c0cb0aaa 0x10342058a41066e 0x25406581890e92 0xe204ac5550aa2) (w 0xcc464740398086 0x15d401c86db1196 0x2cc158845f081a 0x217439f825d07f2))) (q (q (w 0x5400c82d10c8e 0x3c16782c505a6 0x15442aa80950596 0xd3423a40958086) (w 0x6261c684668197 0x906476883f08a9 0x304a140c04317b1 0xc944ae42af869a)) (q (w 0x584243847285f3 0x213c09b4317890a 0x4ec00d43378086 0xd7e55c888086b3) (w 0x1a821d1c46b05f1 0xdba1d6c6c10272 0x1ac4369873b01e2 0x27dc36043b18086)))) (q (q (q (w 0x1a1c0b98674878b 0xd7e021835e879f 0x6fa1ebcae31405 0x2d121edc05700b2) (w 0x40437343e5801a 0x6d40a64401820a 0xf241e6899c8807 0x1efc0b987368847)) (q (w 0x10c60218662884b 0xc12219c04312a9 0xc1604a899d0846 0x21fa21acac50f11) (w 0x2832222c1cd11b2 0x4da223ca4116c2 0x10c1ee41378086 0x10b6021842c87bb))) (q (q (w 0x10a2215c0430855 0x10c1f044298086 0xf8e02183e287c3 0x10ba1efc04307bd) (w 0x10c4a9442f8086 0x1166021896a88af 0x261a22dc043101d 0x10c3f7445d8086)) (q (w 0x1206021857288eb 0x2032247c04312f9 0x10c2d644938086 0x127e02189e28937) (w 0x25da258c0431309 0x10c1b244cb8086 0x139602189de86cb 0x821a0c0430681))))) (q (q (q (q (w 0x10c38740218086 0x1406021865c89d3 0x2862282c0430fed 0x10c3fd45258086) (w 0xdbe021836e8a4f 0x2202294c0431301 0x10c5bc452d8086 0x14de02189ba8a6b)) (q (w 0x2ec229cc0431781 0x10c5ed456b8086 0x135e02184d68adb 0x3d22b8c0430bdd) (w 0x10c53f40f58086 0x16a602185f68ae7 0x24b22d6c0431815 0x10c64045b58086))) (q (q (w 0x179e0218c8a8baf 0x321a2f7c0431801 0x10c63a45f78086 0x185e02186e88c1f) (w 0x309a310c0430ff1 0x10c2cb46258086 0x8d602182348b2f 0x168a314c043100d)) (q (w 0x98c33940438086 0x1a34033871e84c7 0x18b644880208b47 0x1dcc3db8b1b1061) (w 0x18be1c084650702 0x18be3178419141d 0x1c7a319c9170609 0x217c10e820d1726)))) (q (q (q (w 0x18bc3b9846708ca 0x18f60f880208c6b 0x1e1c31a838f182d 0x1d438f462f8c5e) (w 0x18fe2ff83e08c6b 0xe041b383010625 0xe3c0f089328627 0x15bc4b983de83c3)) (q (w 0x1e3c3ad8a048c8b 0x1ebc37a879c8c97 0xdb41c087ab0efe 0x17f441a8465140a) (w 0x14ac1648b9b07be 0x1924136841d07f2 0x10342a9864b0aa2 0x2ccc10680208bfb))) (q (q (w 0x1194502838103c2 0x7862b7882b0032 0x17f613685550bfa 0x17f41c981e10a55) (w 0x15542a8864904da 0x2c640b4815683c3 0x9c42328c470702 0x10340f084bd0982)) (q (w 0x2e640f941578aa2 0x17f6509836683c3 0x55e231854b02ad 0x1cd439488690ce5) (w 0x21442ce86b90e5a 0x110c328454b826e 0xba43de86cb0f3e 0x884295839307c6))))))))) (q (q (q (q (q (q (q (q (w 0x2e2c2cf854b0bf6 0x4c4324856f0bee 0x18bc4f081568b3b 0x13142a8896882af) (w 0x192e03a80208b3f 0x5740cc834b0a2d 0x55c1c5859e8ca3 0x2a4a2cfc62f1772)) (q (w 0x25b45cd854b0b3a 0xc4324852b0442 0x9e413689af0792 0x55c2b78aed1596) (w 0xe3c31785550aa2 0x20c42338875012a 0x2b2a2a5c62f02ae 0x35c0b4817d1482))) (q (q (w 0x9dc5dc854b1632 0x18bc0ab82710b3e 0x268a2a5c62f0aa6 0x117c31785510602) (w 0x1d5a0abc1570a96 0x9c4551454b80ea 0xe6c1e2459d84ee 0x1cb21e2c7790ef6)) (q (w 0x125e3cf878b092e 0x167e09b8961165d 0x18be305858f10fd 0x9c4324c5771885) (w 0x112c223465584ee 0x15640af8aa0888f 0x34c089415f897a 0x16443c340d386f6)))) (q (q (q (w 0x1d440a87868cb3 0x197642f84668cb7 0x2a6a03dc07b0d19 0xaa4153811d11c2) (w 0x9d41378a9a823b 0x3ac3eb80828cc7 0x117c08f807c8107 0x119403c812a80fb)) (q (w 0x290418e807c80f3 0x1e1c5de863480fb 0x67454d411f94a2 0x1f408f82a7023a) (w 0x4763db877317ca 0x27c32b802d0bbd 0xa9c54d823d032a 0x494093805700ee))) (q (q (w 0x2b7c27083d1078e 0x241c3cb83f908ca 0x1f3c2bc80390e72 0x1dcc4ee8be5121e) (w 0x196c38f402d8f6e 0xc7418880810416 0x474016845f1482 0x15e401c80d5114e)) (q (w 0x2f9448787cf120e 0xb63db877313ba 0xe3c040831d1931 0x241c01687cb043a) (w 0x1dcc4ee8be5121e 0x217c232402d8f6e 0xb409e868c80af 0x296c3a8402d8d5e))))) (q (q (q (q (w 0xb411340d58562 0x1c7c1b38b92805b 0xd4c289821d041a 0x119c23289651022) (w 0xb409f87730f6e 0x47e09d86d0823b 0x1a3420b84631482 0x4fc08e838f1266)) (q (w 0x47601687730f6e 0x1a32113c2390ca5 0xae41088abf023e 0x1dcc3db89650cc6) (w 0x302208fc02d01ce 0x1b4409d868d0106 0x47c15d81d90552 0x1dcc3db80e701d2))) (q (q (w 0x14208fc02d0cc6 0xcc2ef860917aa 0x444075809f0926 0x245c1ea83c90f4a) (w 0x4ec346838d15be 0xaa43a8823d0da2 0x1edc14f81d9039e 0x2e4a028c43d0ee6)) (q (w 0x4ec368844d0226 0x804108871f0d1a 0x118c23380510576 0x198c3e78579023e) (w 0x27ec135827904de 0x1f2c01687730f6e 0x8442d14051823a 0x44601686630402)))) (q (q (q (w 0xaa4368813b00f5 0x38c08882bb03b2 0xb6028802d0cc6 0x16a2028c41b0311) (w 0x2b7c03f407b8342 0x38e0d384b080ff 0xdaa088c96508d1 0x5fc254411d868a)) (q (w 0xae6015811c823f 0x10ca18ec52f1231 0xe6c21743458736 0xf5623687c8878f) (w 0x2cda20bc605085d 0x13860e084698012 0x274a0dfc469037d 0xf7a20bc0f1082e))) (q (q (w 0x5cc05d849510e6 0x1816304845488d3 0x15bc0b9822b0c71 0x18e625e8c2e8c6b) (w 0x1d6a322c22b0c89 0x30bc4d5465b8c8e 0x5400c801a8d6f 0x6f62ad81bc8037)) (q (w 0x1d1236bc39b07c5 0xf7a2cfc5f70b3e 0x132a2fbc3ff016e 0x17fc1f146e9818a) (w 0x1be62e684808deb 0x123a113c2270acd 0x3ec616470194fa 0x21a4220843f085e)))))) (q (q (q (q (q (w 0x123c48582eb05ca 0x149207dc3250dc6 0x137a172c48308fa 0x3ea175c1450292) (w 0xe6c37182e5057a 0xc94247862305d6 0x10bc1ad83e281f7 0xbae078836e85cb)) (q (w 0x2d6a371c2a11779 0x4e4351470384ea 0x2edc361826b0e0b 0x9d4382426b8062) (w 0x15641ed47058d86 0x93412481230522 0x1e403e8be48247 0x1b0c091878f0eb6))) (q (q (w 0x24c4105824d0272 0x9ac14e826f0d46 0xaec150870480f3 0x2efc03c86eb042e) (w 0x249c24d407984d6 0x1e451b8bc880fb 0x48c09d86c28247 0x1a8a091c0790cfe)) (q (w 0x1e433f8123027a 0x4fc520869280f3 0x85e313849a8247 0x89e2768577044d) (w 0x1caa135c5550061 0x27411f43db856a 0x11e40ca84728d47 0x2fb20cac5591542)))) (q (q (q (w 0x2efc5e3470584de 0x1c1638280310e22 0x1e4a0f2c1e50e21 0xc42ac81950346) (w 0x2b3424d86310eb6 0x1e4413581e50aee 0x68e388872b02e6 0x68c5cd86f904b1)) (q (w 0x15dc566872b0e0a 0x7962aa87968347 0x1412135c5590061 0x115c3cc463185c6) (w 0x1be623183f9083a 0x1c161a182790f31 0x1e4c382843d0df1 0x171c39582591736))) (q (q (w 0xad411c86530862 0xc40f2872b0aee 0x68a0f2c0310ab2 0x7940b580311012) (w 0xdcc5f988b88df3 0x110c3618a370dc6 0x68c3cc8343087a 0x156c3c587970f26)) (q (w 0x1be41ed82390ca6 0xf6e01885550aee 0x9dc1388b730dd5 0x5ac01881a307b6) (w 0x5ac55543db83ca 0x77c1ed85a103ca 0x68e018827d0346 0x22dc375820517e1))))) (q (q (q (q (w 0xc43cc8271040a 0x1e520f2c1a30f2a 0x7c4102c1a3041a 0x168611c87fc87b7) (w 0x151432188470471 0x6c4102834f0956 0x15d45a9826b07b6 0x68c3ca803103ca)) (q (w 0x6dc0d8825283cb 0xc4536820d0a82 0x7960f281a30f2a 0x1672102c5f10925) (w 0x7c4106878f0362 0xc40f28799041a 0x1e520f2c1a30f2a 0x1de44fe81a3071e))) (q (q (w 0x2f22129c1e50e22 0x1e54129838503ca 0x1ac60a42538346 0x1b0e5e9879887b7) (w 0x1c440d183db0f29 0x21c436143db83ca 0x1e2c19284d908da 0x144c25584eb0ab6)) (q (w 0x68c3ca83db0a2a 0x190c3c982530f2e 0x9ac24d86270472 0xc40f28779159a) (w 0x1e54509825306ce 0x94e26a82530346 0x94e129826b0f25 0x1682135c2390c85)))) (q (q (q (w 0x12ac0f28acd16a6 0x1e5412984bd0f32 0x186421843db8346 0x15643cb8793153e) (w 0x94c25583db0f22 0x1c44566872b0062 0x9dc07c41e583ca 0x7942ba87990976)) (q (w 0x15540d187950062 0xc9403e40318062 0x3e64e381f080fb 0x1cd41cd8325085d) (w 0x118a0d1c72d0e52 0x296c39141e5922e 0x66419442538562 0x18fc24943db8576))) (q (q (w 0x14a231fc2e90b43 0xe2c48b46c38a5e 0xda418888108717 0x15540ca46f986ce) (w 0x1c1637c8be0832b 0x137a387c4430d99 0x1be42324217842e 0x1b144dc86ba8e23)) (q (w 0x1e8c07e874e8e27 0x1c5e0ed834a8e2b 0x12c238ec99b0901 0x2ed417547218456) (w 0x1cae41e81c485d7 0x15d43e581570f9d 0x1c4441847438aee 0x1d1e14087508e23))))))) (q (q (q (q (q (q (w 0x10a3bcc0690f0d 0x217a3c8c2b1016a 0x277454447938fae 0xba436b47ad9482) (w 0x1e9402a87a08daf 0x1dea291c5230736 0x83459947d18bde 0x10e15880428fa7)) (q (w 0x1bf22dfc5bf0ead 0x24cc28746fd9772 0x1f5618f895c8a1f 0xf823eec6390edd) (w 0x9b401c47e18176 0x1f96593856f0fc7 0x1c161c1870514a1 0xcca395c72b08b1))) (q (q (w 0xb823f4c7e304da 0x15d45d547eb8cd2 0x1fbe2ba8b4c8fdb 0x119442f821304ca) (w 0x9b41c085bf1062 0x1c42132c7e30fd2 0x9923f1c3810602 0x15d43c4426584d2)) (q (w 0x994136803904d3 0x1fa62ba8c6884cb 0x972264c4c9156d 0xdec477425d880a) (w 0x1fce16c8bb28fe3 0x299a3fbc2b31015 0x110c17a47f98c8e 0xc762ba831c85eb)))) (q (q (q (w 0x25a23c9cb330f25 0xc0448247fb8602 0x2006323899c8ffb 0x183a403cbb9140d) (w 0xad419b42b7856e 0x108e16b8422866f 0xf92307c19f0ca1 0x15dc2f343e582d2)) (q (w 0x18a62bc86288bcf 0x292182c6470609 0x191c31940a59772 0x600180008c67) (w 0xcca001c5750b69 0x18e40af45b58caa 0x175e2bc85d682bf 0x1b0a211c2d30845))) (q (q (w 0x1400046398aea 0xe2a080028003 0x1613a826f0019 0x180a328c5750d1d) (w 0x19445de833303a6 0x99403a80690042 0x1ac32842658ade 0x19560348b9c8c07)) (q (w 0xe2361c2011675 0x15d43a9426584ca 0x202e09d86c49013 0x2a32406c5770d9d) (w 0x9b4132480f8aee 0x9b633e852c84cb 0x1c0445f85231119 0x293c0cd8a588a47))))) (q (q (q (q (w 0x1dec07e87408337 0x205e3c886a09027 0x1d0222ac12d08a9 0x205e3bd8729102e) (w 0x2dda40cc0c7013d 0x21341f148238702 0x317c3c2482584b6 0xf343eb861c905f)) (q (w 0x20f613280308c3b 0x1eb241fc2f10599 0x2042421c5cf071a 0x2bd45f08c0900a2) (w 0x2c944838be2908f 0x2542ae484993ba 0x27041e48a389097 0x1874505484d85f6))) (q (q (w 0x295c1b4484f897a 0x13a441d861a90a3 0x111611584448c37 0x20ee20688310c65) (w 0x641acc3590c19 0xf8a306c00f002a 0x214e1cd84e90bf2 0x216e174846d134d)) (q (w 0x1aea42fc655170d 0x1d14430c0f101fa 0x9d40b448659716 0x1a2409d86cc90df) (w 0x132c0628a4890e3 0x21d60d385a890e7 0x136243ccc310e59 0x216c3cf487b8c4e)))) (q (q (q (w 0x1e2e3d387a10f16 0x1c3242dc9071419 0x2bf4233470d80ea 0x2ec31f487f95de) (w 0x9dc1388b9c9103 0x19442bb868b0976 0x1a2a131c7e504c6 0x69c120802114da)) (q (w 0xbd414c80f30342 0x110c13186770562 0x98e56887348483 0x276427d81991741) (w 0x24cc16a88bb156e 0x14ec3b387ab05ae 0x106450784c50a9e 0xcb646d832c8a77))) (q (q (w 0x20c2441c0fd085d 0x133626684d10636 0x119c41885ab099d 0x1ed45af878c899f) (w 0x11f6241847d0f36 0x120e3408bd70d1d 0x1e362c482f308c5 0x1ac2291c523091d)) (q (w 0x1e643e787a716da 0x22162aa8b5c8f37 0x60a443c5ff07bd 0x1440f241838012) (w 0x6060c08bd083cb 0x11ba251c8c10945 0x2dbc25c8a3b048a 0x13dc29785790a8a)))))) (q (q (q (q (q (w 0x18e431d84f50bb6 0x1acc36384310a6a 0x14bc2f385790d7a 0x14bc2bc854688df) (w 0x9ae369857904d6 0x151e2bc84b70a89 0x259c2c085a51351 0x9142bc86b30d8e)) (q (w 0x11bc1df87010a4a 0x18e432184f70a8e 0x179c13582390a6a 0x9ae369852f0af2) (w 0x118c237c3f908ad 0x1b4c13584f7887a 0x151e2fc842a84d7 0x16962328beb08c5))) (q (q (w 0x69c3fb85311799 0x7e40fd88d48bb7 0x19120fccbbb0bb6 0x2c6447141fb8736) (w 0x9c33345db8a3e 0x2522fcca7714f2 0x131c50d464590da 0x6e60dc8800898f)) (q (w 0x199e17d8a830fd5 0x90634082410cd9 0x17ec08c80db07c5 0x10ac30586070b36) (w 0x21aa06dc39b08a6 0xf4c2a7411986e6 0x1bda2cdc4631596 0x181e0a2814916aa)))) (q (q (q (w 0x2a8a305c7030575 0x2ccc49884bb033e 0xf6a381c0f90d7b 0x52426d47eb84e2) (w 0x21b41914889828a 0xe04388486d84de 0x222e2ad87508e23 0x243a06ac26501a9)) (q (w 0x27fa447c46312a2 0x1be423348918542 0x1d438287868df3 0x168e38f87b70b46) (w 0x1a4e09f89170d25 0x301422482ad122d 0x126c3138970855b 0x224e02b88308e3f))) (q (q (w 0xa4232ec65d08c9 0x9c0a788959946 0x3b40f881f50326 0x168c06a87730996) (w 0x834381414f8166 0x3b43a184ca8e07 0x225e059802d01aa 0x1ce244cc89b0b45)) (q (w 0x354110826104b6 0x64c44a816b0166 0x12042e6889903ea 0x1d0c2d181b501aa) (w 0x1d0c0a74193912e 0x28120a7c193005a 0xd9c19c82db068e 0xdb447542618702))))) (q (q (q (q (w 0x13b426e831f06ce 0x1dcc3db82610f96 0xa340d081930f8e 0x8e4315855b029e) (w 0x3543a1849b0c4e 0xb9c23842618ab2 0x15ec2c188590c26 0x1a341de806300ca)) (q (w 0xdb41c7893306ba 0x1edc3da87710dfe 0x83c60b40638ee6 0x13c43e580630a26) (w 0x2d5403e84eb09da 0x1f1c2d182610f0e 0x6840c985df010a 0x17c42ad87a5029e))) (q (q (w 0x1d0c24d86270926 0x182031c55901aa 0x1a3454c86e3177e 0x23d43e540618b46) (w 0x2b8c1b6838103ee 0x18ac0348787118e 0x1f1c2d180d50472 0x2401180610ab2)) (q (w 0x7c2011c74300c6 0x3bc14c85a300f6 0x1863a887430da2 0x16a2031c3ff0fc1) (w 0xdec37c40658e86 0x1de455f80451482 0x81c54c8a9b049a 0xaec5de86d10402)))) (q (q (q (w 0x1edc03282930532 0xb92032c5a30ee6 0x1d4203dc39d017e 0x6840db806580ca) (w 0x13c08e40858b46 0x155c3d2404f86d6 0x64e25e8ae6829f 0x80410382711535)) (q (w 0x222c3d2420f8b46 0x145442881f284c3 0xb9e4988a9a85cb 0x7c440281a100c9) (w 0x8342d140658b46 0x216c5208044873b 0x2a6c153824d157e 0x1edc4248201040e))) (q (q (w 0x155c3cb85a30ee6 0x118c4268390877b 0x14a26ec907164a 0x16542cc84b90002) (w 0x1bfc21882391212 0x1ce406a87b50ee2 0x103435787cf04ca 0xcec49b83f9081e)) (q (w 0x1edc1058a9909ba 0x1f2c3cb85a30ee6 0x3cc14c8add073a 0x1e941de86d116ce) (w 0x63a887430aae 0x12ac10586b50a79 0x15c4276862b0a0e 0x423c87c70e8e)))))))) (q (q (q (q (q (q (w 0x7dc3cb85a301aa 0x63a1839d0f96 0x2a643e385390cb1 0x168c06a87b70ab2) (w 0x401187cb03ee 0x1882000c797073a 0x103440e87cf0956 0x1dcc3db83f9120e)) (q (w 0x1e5c3a1800101aa 0x1a34474877880a7 0x14e0298461071e 0x1d442ae80f300c9) (w 0xf2436883f10046 0x1e9450682e11482 0x14c0ea80cb0f26 0x43cb87730f6e))) (q (q (w 0x1634059859e8047 0x29041c8849301c2 0xcb42ac8557141a 0x1edc3eb834d07ae) (w 0xb42d180d50ee6 0x8c3a180010f2e 0x7bc0bf81fc80a7 0x2d8436880f3010a)) (q (w 0x1edc233840f081a 0x43cb85a30ee6 0x1e942ac875100a6 0x8dc47640538aae) (w 0x14c3e3848f10ae 0x1d0c00080d5087a 0x14e23180230f96 0x2bc446784e7149d)))) (q (q (q (w 0x449883731536 0x8e2d180530046 0x24c40fe8ad704f5 0x168c01182650576) (w 0x14c207840d0002 0x99439c40018f2e 0x5ac05d83368047 0x21433181f50d5e)) (q (w 0x168c01680fd0d86 0x99439c87510002 0x2c3a029c559029e 0x3c4130406582d6) (w 0xdcc173408581de 0x5ec19b80850da2 0x3142d1802d02d6 0x7cc13287390002))) (q (q (w 0x194252402d8b46 0x168424082e30b9a 0x1f3c43f83ff0af2 0x31413786af04e2) (w 0x1ce423c800101aa 0x81c1008a9b04ca 0xb42d1820d0f96 0x15c43e5400180a6)) (q (w 0x168c06a81f7041a 0x3112016c36d0f8e 0xe31080030956 0x1abc3cb88810f0d) (w 0x1f3c13c840d05e6 0x1dcc3db83f90006 0xaec00087c101aa 0x1af403040038e86))))) (q (q (q (q (w 0x1c5c47687cb0a22 0xc231843d1482 0xa4c3a182390ca6 0x3543b987b70576) (w 0xe01687c70b46 0x168c106877300ad 0xd2c230402d8006 0x144c0f881d1005a)) (q (w 0xb600185a3041a 0x14f2029c00308cd 0xa4c5de80b906ce 0x8e4315865311da) (w 0x1edc21e88110e86 0xc3e385a301aa 0x1194029802d0f96 0x132405140038006))) (q (q (w 0xb5c16a820d0fe6 0x14e56c85d6805b 0x1f3c00087c101aa 0x168c000802d0f96) (w 0x161c3db87730006 0x1edc3b9800305aa 0x14042d58b4280af 0xb43e5805706da)) (q (w 0x42d187730f6e 0xe06a80030f8e 0xb61c6837b1831 0x168c41c820d113d) (w 0x2161fc85d680af 0x1f2c2c380530f9d 0x1edc16a802d00ae 0x43e080d50ee6)))) (q (q (q (w 0x15640fb8060805b 0x118c1b68a410a16 0xc3b987b708ce 0x8e41fc862b005a) (w 0x3542bc84ad0bae 0x233a016c0010f82 0x2a6c0cf895b09c6 0xc00082891262)) (q (w 0xb43e585a3041a 0x83c3e740018a82 0x6cc2ce402d8002 0xb42d187b703e2) (w 0x600087cf0006 0x118a001c20d05c9 0x4011402d8896 0x1ac43f280848003))) (q (q (w 0x1ff43564023881a 0x102c20683490046 0x1a7c3508113120e 0x8e35484050d4e) (w 0x1a9c34f8b070d41 0x10146418023080a 0x149a011c6a70d42 0x2029c52f0fca)) (q (w 0x1ac41fc805788ae 0x1a6a030c551081a 0x18603082b10ab2 0x1ac41fc855500ad) (w 0x143a042c7e5081a 0x159c25586ad09d6 0x1a7c3538543044e 0x2e62a980008147)))))) (q (q (q (q (q (w 0x10141fc80a30a5e 0x194c321840d0d62 0x18435587e50472 0x7dc49880ae8147) (w 0x1ab41a88539011e 0x2afc3358a0508ca 0xa4c14c86911092 0x8c20289070146)) (q (w 0x1a6c3f280610d56 0x1a9c34f8917010a 0x103435885750816 0xb8c41a835c811f) (w 0x15e41b887ff0936 0x1d434b40a38a06 0x32e4a88152815f 0x1a9c34f8023120e))) (q (q (w 0x53e14c853481ab 0x290432286910002 0x1a9c49980d5087a 0x1ac4202840b0d3e) (w 0x21434d87e5081a 0x189c1d140d5811e 0x19ac2ba849b0146 0x13b427286911092)) (q (w 0xc942ba80d50d5a 0x21434d808f0d4a 0x1ac4205869f0d4e 0x8c03086ab081a) (w 0x14bc11340858fca 0x154c04a8950811f 0x241c28083710cd6 0x1aac1ab86a70d3e)))) (q (q (q (w 0x1ac425680610046 0x1ab404286a9081a 0xfe402940a38fca 0x420686b10d5a) (w 0x14e04286a90146 0x15e15880570d61 0xd5c2a980950195 0x241c011869b00ae)) (q (w 0xfe420686a70d3e 0x11b4192887a80af 0x4352849b09d6 0x15542ad87e50ffa) (w 0x1ac42ba86ab0d52 0x24cc04280230816 0x1a9c34f840500a6 0x8e206806100ae))) (q (q (w 0x14bc029c5550001 0xb5c41f40578d62 0x834453834e80c3 0x18c400040a384ca) (w 0x964059855507ea 0x12ac051869702e6 0x8e42e686430a8a 0x99434c82b50902)) (q (w 0x1aac35885750046 0x54a02bc0570d52 0x156402b40a3871e 0x32e2a8800080af) (w 0x15a414c829b0d21 0x8c34f86a7087a 0x8c11c865308c6 0x1a6c15886b10aea))))) (q (q (w 0xea40dc405780ae 0x356474846115d2 0x1ff44d285510661 0x3542a980950702) (w 0x1ac402b852f0002 0x184353869f0046 0x406a8553012a 0x1a7c35380570a5e)) (q (w 0x268202bc6b10046 0x28e35080570146 0x32143358a6f015d 0x1314350869f0d4e) (w 0x1a9c05186330846 0x51c0570046 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,1085481873298604207),(2,125355869544583),(3,222853085791537283609668050962),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,107212048482320),(16,11677450286),(17,119311441264664),(22,14698610845),(23,381132868086438622483239765877504878977034),(24,14362787926),(27,109960827576454),(28,16644497536),(32,316947410474810426097557692478),(33,576510784042172438),(34,66498447197157976588845200),(35,846770748727132299),(36,111611974123661),(39,1053962173465280683),(40,13490135185),(41,1532018),(42,13651113095330943262770),(43,9150670554528400736280),(47,1396179110363324454),(48,8892357582454437519554),(49,12618117929805699014681),(50,170435510198327),(60,14362001441),(61,104584701379487241093726227),(62,38689611206323248063561770),(63,8412670167396998324364),(65,37887480772766443021092091777892057224),(66,1040450825363849240),(68,7600743172038122463310),(69,1695939),(71,4464630041924447223868),(72,614090803558139176332473483398),(74,1094496220117393614),(80,13959405657),(81,8892366589653624750104),(82,75264561576132710787383496),(84,544758000112440531846423511178),(88,65289816381322892860866696),(92,1794162),(101,1925234),(102,16711868624),(103,777497073694674804761036185626),(105,616566683526006965990978085058),(107,1026919683100868776),(109,19109518646423085496001461745950605337),(111,968382784086392978),(112,1026938926567440529),(113,4722848400468722704410),(122,2596396037224723877487777549729826),(124,8892384613396708196527),(125,38689869460740280534294590),(127,113260167028764),(135,68916815309192502525001883),(136,8412706203892478132377),(137,1026937277300465858),(140,6862999539571422896186),(141,12550799517),(142,1053962173465280650),(143,1040455772025577647),(145,1085492867542261913),(152,102264245706810),(153,1080949682677350433),(154,74962330121229603585056975),(155,1288063580436119574),(159,16174882969),(160,80273610948643),(165,873790146729820294),(166,873792345753075846),(167,4464630030376555208733),(168,124804368777350),(169,83572548034584),(170,14905419600110310195234),(171,136905371951218),(172,873793445264703622),(173,873797843311214726),(175,1121528813870080169),(180,107214464712872),(182,14351864157160289263626),(184,75264561576121164908560528),(186,616563056268892239941934317762),(187,75264524655623515695136942),(188,96768768680071),(190,1094498969097773234),(192,9150666051479267565703),(193,1035930730847658123),(194,8523413684433464967302),(195,1035927981531660455),(196,14497161361),(197,1035927981128999046),(198,1053944579131260967),(199,7302553858654636807934968194465862),(200,8486484144393913065499),(201,9187564044875917033643),(202,8560329688380333277358),(203,132506655056079),(205,1040455770481967273),(209,7018293144695921571928420030791706),(214,10994520702001000833034),(215,10994736874783114616842),(220,8486475169637500330190),(221,837765199746654346),(222,1053962721006289067),(223,70730646913613844503167147),(224,1053944578930204810),(225,1053944579064422538),(226,172627285393437),(230,14020070494802197045277),(233,12685009069),(235,4422075381112613579962085317804054),(238,74962293200719307437891784),(240,579425458483194357151239078056),(242,8412701704690225848465),(246,96768767647783),(252,33069842112324193480306578057707459071900425404434),(253,319423290110645817527809531926),(254,9150422830157999079576),(257,102816082665617),(258,22482518078),(260,1080980472493310064),(267,4722848421910810181674),(269,1121528812259319953),(271,1558296054712647739),(279,11289920813158069854226),(280,282270278373146871828672757766),(282,846824135369716858559388114966),(284,27717009470),(285,837769598330101906),(286,1089973376620331187),(287,1089971177462849682),(288,8043483056851252797456),(297,12214329398),(302,119311441690744),(303,203417369329699),(305,8634112154473641828406),(306,183),(308,136353267327054),(309,9150287685331309805596),(310,113262181335184),(319,936852638154465425),(320,27717009467),(321,1414163272303001642),(322,1414163272303001626),(323,1414163272302936090),(342,1121528813669015746),(343,121509793628305),(347,86446239720610822038487062),(348,8634058125025498710151),(358,8892357580805170053314),(373,409872649758679065),(375,12027664488512367419398),(378,3948013102774603825181),(380,13355951674954057736271),(383,127007553347719),(384,16175112400),(385,8523413693231168536710),(386,69521389070625237620080840),(387,1035945575462789254),(390,13208332681419164295238),(393,1121528813065019599),(395,127008962429102),(398,1693419988063019033),(400,2028466290842674116885172300431366),(401,1117010369292394648),(403,75264524660127665212825794),(404,1026919682966642856),(405,12175256455500821782538),(409,16644964481),(412,1053962173263995018),(414,8117553796213210980506),(415,15772016813),(416,1504253408134668358),(417,14020070494803673833564),(418,38689869393186286123597850),(423,1085496168627437740),(428,5756041755717075517473),(430,12322906976431257542726),(431,927843789497827386),(434,940939013525417476616874319901),(439,1288059731944095769),(441,11745468573),(443,8892357580805304344770),(444,8412670175645416308881),(446,132506856317129),(447,3547423),(451,131955220815950),(452,109412029908202684592807978),(453,8892357585753777774786),(459,8486466127797655748697),(463,968376736504135827),(466,12470512453668838203410),(470,927827295346475041),(472,86447346507247450219020379),(475,981902380739747986),(476,1085487920612253835),(477,1089990970954113170),(480,1914089222441812010),(481,1414228695392411677),(482,104580127140965141401460814),(483,12765664862997775466522),(485,134706416476340),(487,8486322008206566809616),(490,9150638968851158327395),(493,125356943507627),(494,1540279456911474758),(495,1540279456911474710),(496,1540279456911376406),(497,1540278906820018198),(498,1026919682832433320),(500,73450656225275166661820566),(512,7600900817820719300686),(513,7158178969948368552070),(516,118211795427475),(520,9187505488733838868674),(523,27506272499037494252404765),(530,8855473083357954695207),(532,1558296054712647754),(533,1558296054712647706),(534,1558296054712582170),(535,1558295504352788506),(536,28186771518),(537,4722780864068645797914),(538,1117025762320228430),(546,4464630029826598035485),(547,73148535509389344387907741),(553,34760011924706101771681818),(554,12765628834750780792865),(555,66528171720766),(556,1288061931168702486),(557,576494840855281686),(558,4722758330125778305049),(564,2109625644049796111800782264066073),(567,119305132728382),(568,194621209362531),(569,8560329705972183711912),(570,576527280542253118),(571,1062978720112394410),(572,16242262243),(574,1666464917665529957),(576,28992077886),(577,916150590515426508145647042576),(583,27918336062),(585,28723642430),(587,7261672156419722481872720093634607),(589,28455206974),(591,38690090862199362336251929),(593,1117024664487215270),(600,576493191252230170),(601,2454431560583041301546289728946210),(602,13208413748962376736809),(605,16174768301),(608,132506856513705),(611,136905372598441),(613,576494839311581206),(614,1117020816129253544),(615,75264561544607513060171944),(616,1117020816129196200),(617,1117024664621220008),(619,7708172342584394489531290641326106),(622,594281042735748960481468498064),(624,70730646913613845308473515),(628,12765561280206010277917),(635,66528171761726),(638,1026935077941559449),(639,11543978038),(640,508965588744929342),(642,38689869460746876463071270),(655,1026919682631073959),(657,40213893525859268897552254628077748274),(658,4722888963654916128830),(660,576524531226345534),(662,12483674158),(664,1823994136123162642),(665,16711983319),(666,544998783004950588),(667,576493741612089370),(669,1121528813803085926),(671,136355885252788),(675,1544785255830536218),(677,13826023471),(693,28455084091),(694,508965588342104106),(696,508965587134169136),(697,4722645732437975711782),(701,14351864145614343323654),(702,1035945575932575878),(703,14499438098204019736582),(704,14315123789751604543522),(705,14942159955973048975366),(706,15089733908562725388294),(708,9187505490932325171357),(709,1616826354777767958),(710,3514655),(711,3547451),(712,1040456872678252694),(715,188030850195478),(717,1121523865195577500),(718,1121521663353413804),(719,86446239720617420114886678),(720,4722762847470307754006),(722,1026941675212652697),(723,1089990971021189321),(724,576493741612023834),(725,136905439715529),(726,4722884429816101527578),(727,14647165200672710262850),(730,16107536513),(733,3481903),(734,3547439),(735,13960241230),(737,3383607),(739,3449143),(742,3547447),(743,1121521665501053085),(744,3416379),(746,15052930516600733884422),(747,544997684231733310),(748,1035908187906162790),(749,75264524642111064458494120),(750,2028448957264014187361744988487686),(752,1080944184179867760),(753,1612416766616059942),(755,522479686363349054),(757,1026941124584087697),(758,114852675747837181495312435),(759,846820508149126327687409426454),(760,3514703),(761,8412710713539755106498),(762,12507189738243388162054),(763,1540297598853333017),(764,69823878815974173573562542),(765,3449175),(766,1085496168627699919),(767,3514711),(769,1116971881082773551),(770,15827788350986566361114),(771,1630431714076123171),(772,3514715),(773,1026923531190263961),(774,107212853870625),(775,1085496167889502377),(776,1116972981198831736),(779,1288061930967343126),(780,3449191),(781,2332704912893258541233834354253850),(782,72846340947973834647601346),(784,576527279736946750),(785,3416427),(786,62266542601580736218923030),(787,3481963),(788,4464621029225822404656),(790,8892262983769765953582),(791,1562799102436458525),(792,60148782410283459019259942),(793,69521647338553068435914952),(794,21436154476303134535663187721095340074),(795,3383667),(796,544998784078938174),(797,3449203),(798,96768432259118),(799,38689426653311919024750614),(800,1053922586415644778),(803,14497276099),(804,1080962878159519873),(805,11677589566),(807,1288077325875019802),(808,136349106577424),(810,810742502202146895),(811,576509136654090295),(813,14497112150),(814,132505111380144),(815,1085496164869308585),(816,792728652710289544),(818,13825851536),(819,69823399137573463825858662),(820,13893214406),(824,284754017687187866719820660758),(825,1558304301049831453),(830,13825605679),(841,1085492869220286617),(842,810742502202212376),(846,7600869303619316490287),(849,1089987120515678387),(859,8560329705974331457736),(865,1433773),(874,13893156939),(875,103367400792108542871592982),(877,819735405792378934),(879,837749804301860922),(881,102816082534545),(883,927821796849270862),(884,4722758330125778157594),(885,963869287847886934),(887,981864992377716826),(890,1932092074401251350),(892,125359158329551),(894,1121515068699721873),(896,4722888963653842223154),(897,132506856153263),(898,15302516881),(900,13208918209852317950050),(902,13087653967),(903,1053928081825964123),(904,16175104207),(905,104580127014836859749089308),(906,1080983769819512859),(907,130307833176253),(908,128652524994639),(909,131955220676625),(910,4722645736286467702806),(911,62871780148527365951569962),(912,4722884429266077171738),(917,265739867953274902),(965,59487983428382150590640564383324520527),(966,9187505484335255404701),(968,4722776342875020197913),(969,1085489020795371696),(973,846825949201222249091968204888),(982,9187505479386580361361),(1000,6937153602761000305435512970862614),(1001,16175112367),(1002,1630414673122517090),(1003,1026942225639678146),(1004,13893189833),(1005,126453501706287),(1006,136904701403248),(1007,16175038609),(1009,1974479),(1010,63),(1011,1035947773545725979),(1012,1116996623987441793),(1013,136904500019371),(1014,136349106577455),(1015,1116991675178483841),(1016,15503843529),(1018,3481959),(1019,11142297321521979711530),(1020,972895730300936330),(1021,1085496168627806416),(1022,9150670557827942711496),(1023,74962256293719262832951494),(1024,8486475169637500305608),(1025,1026940026280861894),(1027,1121529363693281496),(1028,136351925149754),(1029,981870486713802769),(1030,131951865372700),(1031,1080943084063809583),(1032,1026942225639629000),(1033,981897980947316763),(1034,13893157009),(1035,539804123671144487382124445728),(1036,64987511238522682488291475),(1037,74962293200719305290121384),(1039,13577348635934796931113),(1040,9150675030637351862389),(1041,132505044082827),(1042,215426352397781691466688806934),(1043,132502896615594),(1044,132506923163821),(1045,102266796662930),(1046,132506990739663),(1047,8855473096552094556231),(1048,16175005903),(1049,963850593868234838),(1051,15369183352),(1052,16175005897),(1053,75264524637607467582939336),(1054,1753174),(1056,170430141227058),(1057,1121521664561225873),(1058,1040449725382910154),(1059,1026934527514321041),(1060,1026938925560864913),(1061,8634071641874916556986),(1063,616567288468577162365918314690),(1065,284754017687187872767403073558),(1066,1040432131183337622),(1067,3416445),(1068,14315123807345938333762),(1070,14430003350),(1071,927840490828923024),(1072,102265051111451),(1073,18136064257745605194104854),(1074,119859250954267),(1075,11745239101),(1076,3416411),(1077,837768498281513018),(1078,1117019715141230773),(1079,107214464712857),(1080,1053928084376207393),(1081,510086307623607940699459420186),(1082,4722848401019082498074),(1083,131951596937240),(1084,981886985562406939),(1086,8412670175095660544198),(1087,136355549880488),(1089,1558295504352788539),(1090,1859771),(1091,1932092624492707862),(1092,199018853261347),(1094,8929260079443331440723),(1095,1121521666306359441),(1096,132503701790865),(1097,1085481873298702512),(1101,102816149790859),(1107,136351657074840),(1108,118211460325511),(1109,7933032288087505436807),(1110,118761685803158),(1111,136903560445975),(1113,103916332482716),(1116,1116996073896181912),(1118,2170465435547780508135207559380998),(1124,1666398390298755122),(1126,1053944579131490442),(1127,11745444009),(1128,9150639005139001606187),(1129,118210788794518),(1131,108202661326189092844003375),(1135,13651108582383788974135),(1137,1121528813870399654),(1140,132505916866767),(1142,1711429987989159996),(1144,8412683686994054316182),(1145,118211393167510),(1147,127008023109834),(1149,118211594215559),(1150,8412710711340798935190),(1153,96768768565387),(1155,1026940026482163906),(1156,1855549574514278488),(1157,38689574245281106435366974),(1158,132506990534832),(1159,1121521666105114818),(1161,68916926151810173283926151),(1163,1026942225773822146),(1169,3837386676579804241942),(1173,819750794995089425),(1175,132505044336838),(1176,1482928),(1177,1085492868750647490),(1178,1121529363693240532),(1179,1769677),(1180,136353804820632),(1181,1802441),(1184,10551929457416050253841),(1185,113812742299787),(1187,100065222246447),(1188,100067236249654),(1189,11745443985),(1192,14765629585),(1195,1085492869287567554),(1196,136903627784342),(1198,1630365194696540234),(1199,1121528813870252208),(1200,1288079525166710806),(1201,247615514129579598823893295138),(1202,1026940025743884441),(1203,1693419988130340905),(1206,85772108693537),(1207,1040449725517127830),(1212,118761684885527),(1213,16174932170),(1220,1089990971021205705),(1225,113813010128967),(1227,12483715223),(1228,102266393976988),(1235,13208413754460270772294),(1241,129206576603341),(1243,108208048433055081739894822),(1244,1558296054712582203),(1246,1745104),(1247,127006881923177),(1248,1040450275608510671),(1249,1121528814205984976),(1250,511804786775567017320404041085301027045410),(1252,14497259677),(1254,1121523315976560841),(1259,9150666051479267508390),(1260,1085496168627699916),(1267,11812593707),(1279,16174776465),(1282,1085492869287542978),(1285,75264561580636860640370904),(1288,1085496168560591049),(1289,1085496168627699915),(1294,132506990731433),(1295,8412710708042062643357),(1296,1026942225236975816),(1297,120410684907718),(1298,1089990971155439762),(1300,1040449725315375251),(1303,120410684915919),(1304,12618090910408166268950),(1305,109413152407687),(1306,1026941675548303554),(1310,113261911916591),(1311,14942272563557865635867),(1312,1026942224498704541),(1313,8412688189493700214941),(1314,819754099772031030),(1315,1666398390298886226),(1316,113261912653878),(1317,132502896590993),(1318,1035927981598785670),(1320,14765645969),(1321,11611119761),(1322,851280396406726710),(1326,66498447057536491931697290),(1328,1540279456911474743),(1330,1026940026482221263),(1334,16174669994),(1338,873794544776331398),(1344,8633913992795529773191),(1345,125908511481958),(1346,14698545309),(1347,8412710711890353340573),(1352,163425616307353245215308726278),(1354,1080966175620202523),(1358,1026919682966675591),(1359,108203104088588605979025455),(1360,1044962120163614886),(1361,8412526042313250930856),(1363,56826413423925238221193362),(1366,8080646800015084404883),(1367,11812593833),(1368,1433769),(1373,126456052375686),(1375,112712559599764),(1376,136904902541418),(1380,1089950282781990928),(1381,119861264679068),(1383,56826413423925238221193367),(1386,127005338452103),(1387,103916399616169),(1389,121510666248348),(1390,14631379100),(1391,1026937277300359313),(1394,132506856513737),(1401,13355929156955920621615),(1403,11745468586),(1404,9150422813659485626426),(1405,9150548930945954291766),(1406,1117024664621293736),(1408,74962293182682366792278184),(1410,1080981022584717456),(1414,129204428857483),(1415,170430141227046),(1416,16174948399),(1418,15637799081),(1419,1053962173465305226),(1420,124806650757288),(1422,1085467577835462710),(1424,819754100107386934),(1425,8412706208841018761410),(1426,1026938926500774082),(1427,1491007),(1429,1085496716772638895),(1432,11812593703),(1433,16175112368),(1434,579425459663930110100766802054),(1436,9187564041576711209117),(1438,14020034461607131578397),(1446,1116991675178483832),(1448,16309338339),(1450,13355924648408021327914),(1451,132506923262127),(1452,132503701938349),(1456,8412710712440646025373),(1461,1116992770998689846),(1466,981868291314892833),(1469,132506722099376),(1470,127005338452137),(1471,1396179110363324438),(1473,1053941280395296874),(1474,1026919682631098536),(1475,927840490828922958),(1476,8486430115490425069607),(1478,75264524642109965081100456),(1479,8486484121854260568154),(1482,117657945169943),(1483,8633913996085943459883),(1485,117659959230487),(1486,810742502202146832),(1488,1035926881885814886),(1490,128652524994607),(1491,119856431841327),(1493,136349106503727),(1494,132506722099345),(1495,1094495120404390089),(1500,16711983320),(1502,12617900177),(1503,12550774929),(1505,130306087952529),(1518,132506990280849),(1520,14497210513),(1522,1026939475316678801),(1523,1026927378205712529),(1524,128656685744175),(1530,14698537165),(1532,851277098341736487),(1533,131951059927087),(1534,1026941675011326105),(1535,8412706208291061620930),(1537,8412706208291061514385),(1538,1121528813669023938),(1540,1026941674339901585),(1542,1693419988130340967),(1544,85771571027996),(1549,1558308699096408093),(1551,83568722632727),(1552,927840490828922927),(1553,1080983767806246939),(1554,113262180384815),(1562,127006680727726),(1564,995412625906122888),(1565,13208332681419566997542),(1567,1080992567254687822),(1568,810742502202245148),(1569,1080962878159519856),(1571,16175136941),(1572,131955220676655),(1573,86446239810705904330080278),(1579,837748698682466331),(1582,981883686357368922),(1584,1117012566838542363),(1585,98967925956720),(1588,1116996623987441784),(1590,126457662455855),(1598,1040450275608486038),(1599,136351992184938),(1602,113259898404881),(1604,114856586624225539609034776),(1606,1035941170838364177),(1609,57128239009920278980599942),(1610,1117005966950203439),(1612,1117010369292337304),(1613,74962256217145972794523792),(1614,9150548933144977547322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577395 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18634f86a700c1 0x28c34f838102ea 0x5f2057c0570d4e 0x15544cb40d596a2) (w 0x2bc1e4895901aa 0x15c01180a311d2 0x1a54491862c815f 0x99413886990316)) (q (w 0x25641f680b305c6 0x1f9445486a90792 0x8c1c084c711d2 0x2bc40384ab02ea) (w 0x28c474838100c2 0x8c34f86a700ae 0x186011846680af 0x19ac02b81971909))) (q (q (w 0xd7202bc061071e 0x2ebc48b4061840a 0x2be23682f88147 0x14a0bac02308c5) (w 0x5d421e84ed0c72 0x15c35685590d56 0x2520bdc6b10fca 0x2efc34a40a38146)) (q (w 0x34c051817104e2 0x1a9c233893704ee 0x5ec02b80230d3e 0x118a0bdc02308c6) (w 0x1a7c353817d8146 0xd340b8418b8046 0xa6407985ac832f 0x245c34886a50aee)))) (q (q (q (w 0x5d40cb81891092 0x1a7c353818b0002 0x1a6c13286990046 0x119c02b86ad02f6) (w 0xa6429b41758046 0x1ab4000822b0aee 0x3bc132869900ae 0x1a9c34f85cf0d22)) (q (w 0x32220c5c17b0d36 0xa6411c86530aa2 0x10f4348818b0aee 0x1a7c35384610b9e) (w 0x1f9402b86ad0046 0x118a0c5c17b0d36 0x1a9c0ba818b01a6 0x5d602b80230d3e))) (q (q (w 0xdec1ba838309b9 0x62e02b869f0d4e 0x118c48b84450d49 0x1a9c16b89c90d22) (w 0x99434c80230d3e 0x5d4358817b0d36 0x6cc56f81528367 0x1a8434f86a70002)) (q (w 0x1a9c0c5817d0316 0x1a420a9c0230d3e 0x1a9452080d50786 0x28c2f9837b0226) (w 0x1a9c240858f08c6 0x1a6c3f280230d3e 0x5d4358857902f6 0x5f602b86ad02a6))))) (q (q (q (q (w 0x290435284450d21 0x1a7c353837b0be6 0x5ec34d82650d32 0x5f400081750d62) (w 0x23220c5c02308c6 0x411581b90726 0x5f4218863b0d36 0x15e4132869902f6)) (q (w 0x54c3f281750d62 0x62c01180570d5a 0x82011c02308ce 0x109c380405794da) (w 0x14bc11585350b5a 0x17c0f6828282a7 0x3d60d380f482eb 0x8ac111822903f1))) (q (q (w 0x126c07a85bd0c4e 0x2ec39b417b8902 0xffc3d3417d8d5a 0xf841f1839b0d4a) (w 0x6ce00483028317 0x7466088c570995 0x75620e883117d1 0x20ec43180bb0061)) (q (w 0x1b3456e80f30532 0x1ef40b98c051672 0x7543d081770d56 0x146411582ad08f2) (w 0x99439a81df02ae 0x7563e287af0ed6 0x1d340ea857511a1 0x12ec56041ed83be)))) (q (q (q (w 0x1f140f685750f92 0x15d43bb41ed8aee 0x59c0b087ee83f3 0x83e2ba8c94840b) (w 0x8743f787fd10da 0x255c1a985130432 0x7e410289071266 0x102c20283330976)) (q (w 0xc6c3fd4227881a 0xf34137841f0453 0x183c3f7423788be 0x117c19984bb046e) (w 0x12ac1cd8468846f 0x11b42ad87fb18ba 0x2c744e186951742 0x986132815704ee))) (q (q (w 0x77c2bb87dd0329 0x89c11b854d04ca 0x9642e185928513 0x5f4212880d005e) (w 0x1db439b86ad0d16 0xbe132856f0f62 0xd4c01784bb04c1 0x6a40a2833b089e)) (q (w 0x99401883f903da 0x89c11b841d08be 0x2764104402f98c6 0x106422f83cd005e) (w 0x15dc11382370a9a 0x145c2da402f8512 0xbc15d829f0e2e 0x89c11b845f0a9a)))))) (q (q (q (q (q (w 0xbe113823704e2 0x16d41c0838f041d 0x83e0b1846504e2 0x1fbc11bc2190cbd) (w 0x3172130c3330976 0x235c5188b870626 0x17242e587f50bfe 0x2e840b9846d04b2)) (q (w 0x1a5452281770176 0x15bc0ab84bb1632 0x10741fc81df04ca 0x8262bb82088513) (w 0x10641c3846506ea 0x19245df880f082a 0x7b413082770512 0x89c018802f041e))) (q (q (w 0x1ac134402f84ca 0x9a44ff8602841f 0x235a113c8310fd2 0x11b40b980bb0b16) (w 0x9e45228ba10d2a 0xa26132856f04e2 0x2e1a14dc1570976 0x11e40bb829b04e2)) (q (w 0x8dc11381570a32 0x12ec0f681df04ca 0x213a113c02f1062 0x196c5dc86330146) (w 0x14340ca81b8846f 0x12ec13287ef1262 0x130431941b983f2 0x81449983c90372)))) (q (q (q (w 0x118c41c823703f2 0x20c4113803108ce 0xbc0ef82650976 0x5c45df85b48373) (w 0x2ee406980a302e3 0x196c233893708c6 0x89e19982650062 0x119c1a681710665)) (q (w 0xa6e2bb868a82e3 0x1ab43d1839b05d5 0x15dc39b42d78aee 0x113410442e584ca) (w 0x130c2ad82d7101a 0x201c2678279126e 0x4231817104ee 0x155417282270666))) (q (q (w 0x1572017c02f0372 0x6e60ab81718a32 0x20242bb874f055a 0x69c017873f0e92) (w 0x15dc3b7402f83da 0x8262aa847883db 0x9a2113c0b50045 0x171c02f42d780ea)) (q (w 0x5cc11582830ba6 0x24c458087ee8507 0xb9e246827504f2 0x99413d88a70cbd) (w 0xbd4486872885e7 0xab40ed86b90e5a 0x1cc43938a4514aa 0x55c13b81d50506))))) (q (q (q (q (w 0x140c017826505e6 0x20220eac24b0526 0x1cfc3a482ad0372 0x6e617381d51012) (w 0x76e59987931809 0xa7c13b80671739 0x83a141c1b9053a 0x1fa4328819f16f6)) (q (w 0x20c20dcc1b90506 0x1d9c64681db83b6 0x146423c81770d0e 0x77c0dc826502ae) (w 0xa0e1c088928373 0xaaa0dcc1b90fd9 0xc20aec15d04c2 0x257c5c38289019a))) (q (q (w 0x1fbc5c1815703b6 0x9fc1c7826502d2 0x3360dc8931071e 0x334498827702b9) (w 0x1f0c0ea875282bb 0x13042ba827704ea 0xaec0ae82a1019a 0x5dc03383ce819b)) (q (w 0x9940ab851908f2 0x576066821d03be 0xc94171892f0e51 0x137c24c872d063e) (w 0x1cd43998263055a 0x55c13287310e4e 0x2e1c5aa8c5c82d3 0x18d20dcc55b04e2)))) (q (q (q (w 0x6e4138886b0abe 0x126418f82e3125e 0x55c23684df09b6 0x16e430c85b70c46) (w 0x2b043ed856f03d2 0x16e4311861902d2 0x5dc0ae81e90b6e 0x15bc0ab851908f2)) (q (w 0x84c10c81df04ca 0xbc066821d03ee 0x33410e8602805f 0x1c44134415d805e) (w 0xbc102815d02d3 0x1d5a017c0cd0426 0x33616282c7125e 0x5f20aec5770f45))) (q (q (w 0xe1a0bec2650aee 0x19c14d80750e0a 0xbc2bb87b3005e 0x5840b28648805f) (w 0x15dc3a741b982ce 0xba41cd882483ab 0x20020edc56f0176 0x7a616482cf081a)) (q (w 0x5cc0f481db0061 0x1d9c066892f0456 0x1cfc3af81ed0002 0x15642ab8551030a) (w 0xb1416387270d3e 0x77c13282cb001e 0xfe42cd41e9805e 0x2ce424b83e10956))))))) (q (q (q (q (q (q (w 0x172c60287f50bfe 0x76c12d879d0b92 0x155c2b7817305d2 0x2ec01785510002) (w 0x10aa0edc2650062 0x10f436581910c5e 0x223429d8c051482 0x1b020c8c7ab0f3e)) (q (w 0x182421e8b3909d2 0x1dfc2e5839b180a 0x5cc0ed825b0ef6 0x15bc05d822b0322) (w 0xbc2a880010aae 0x36a0c8c2650062 0x214c14c845301ba 0x10f459c86b901e6))) (q (q (w 0x1cb43998c0505d2 0x155c0c887310e52 0xc401785510002 0xbac35d40db84ca) (w 0x1d14602839b1672 0x7a406d87490e46 0x154400085570ab2 0x36e1328031005e)) (q (w 0xc5c1938a0b1809 0x15440ef8265097a 0xc0448740dd805e 0x36c1c088311366) (w 0x36e0f480dd005e 0x20c441c830508c5 0x7a406e80db081a 0xaea06dc02f0aae)))) (q (q (q (w 0x65c48982111926 0x9dc06985ab0b6a 0x1034231893708ce 0x3cc0ae40dd8372) (w 0xaec2e88293050a 0x95c108880d0b8a 0x16ac1c885b51482 0x15bc231893708ce)) (q (w 0x4172822b0372 0x76e079880c8323 0x19c20f6c1fb05c9 0x64421e858903b6) (w 0x6e4172800108c6 0xfe40f6419182ba 0xc40be815d0322 0x406d81d501ba))) (q (q (w 0x9942ac85570aa2 0x186a06dc1e9005e 0x1a6c34880f30532 0x30142ac843d1672) (w 0xab4352839b0d32 0x99401180310d4e 0x36c0f4802f02ae 0x5a206dc0db10ee)) (q (w 0x24c410e865100d6 0x1ae06d833302ce 0x197206ec21d17b9 0x57610e8157871e) (w 0x19440b4c381041d 0x84c27d80dd0a26 0xbc03583330fde 0x55c3f6406b81b6))))) (q (q (q (q (w 0x7e4199806b0432 0x1fbc137806b81b6 0x144a06dc333143a 0x194406d821302d2) (w 0x81206dc33301ba 0x20c416b40dd82ca 0x37406d84f912ca 0xccc035802f03f2)) (q (w 0x9d413787ee805f 0xbc09f84d1188e 0x9e4035833304ea 0x89c5ca402f80d6) (w 0x1034518803080d7 0xe6c20b40db87f2 0xccc1068aae81bb 0x55e2b7802f0042))) (q (q (w 0x83449886c30fdd 0x15bc01780210666 0xbc02b415782ae 0xbc31e40578ade) (w 0x8042da41698ade 0xbc010816900ae 0x73c2da40578ade 0x6e43f5416980ae)) (q (w 0x5a60ab816900ae 0x55c15d81cf0b39 0x841068b3300ae 0xbe0b4856f005e) (w 0x28a417d89430c21 0x7d40da861080af 0x141463f4157873e 0xbc04d83f705c6)))) (q (q (q (w 0xdac31887c88137 0x26c308804d0ab2 0x1554000815702d6 0xbc02b87c30fca) (w 0x293408e8b17060e 0x24c008800b0ab2 0x1a3a026c48d0216 0x4e409d86b1108e)) (q (w 0x15e36987770f76 0x21543cc86e90e75 0x15c02687c31452 0x3b404980990202) (w 0x7d2026c02f0fca 0xbc24040578572 0x8cc57b8b4c8127 0x92c0e98b4c8133))) (q (q (w 0x13446780990522 0x15e02b8610809b 0xe601780390305 0x12841b4850d15f9) (w 0x15c410687cc8133 0x7c40fb87e506da 0x10a204dc5590f92 0x17fc30483dd0142)) (q (w 0x26c1b3831f0926 0xb8c17d87990736 0x15c0f880390132 0x15643d3800108f2) (w 0x233c026855b0aaa 0x149201cc02f0fca 0x189c26c890b0ac2 0xbc19287e50936)))))) (q (q (q (q (q (w 0x16bc1868060809b 0x6b454885b105da 0x10c430c8325042e 0xe841cc803f005e) (w 0x136427884f3009a 0xc9424d82170c4e 0x156c23687a70fca 0x155400085590f92)) (q (w 0x9f43dc87750f86 0xbc01c878903be 0x4f413a86b0809b 0x25460440578d1e) (w 0x2662078be103ca 0x14dc21986530bd9 0x26204dc02f0472 0x134a050c3d90cb6))) (q (q (w 0x13d42944157833e 0x1ea0b4c02f0882 0x79c38e407b81ee 0xbc15987210456) (w 0x5f6295800081ef 0x8fa0c8c51908f1 0xbc2a4419f8a32 0x6e60178542835b)) (q (w 0x20eac02f0a89 0x14641dd41db8752 0x7b61da800083d3 0x15920fcc02f0a11) (w 0xbc28341fb805e 0x83e0178566840b 0x24d2113c5190479 0xbc22d423d8a32)))) (q (q (q (w 0x95e017845c847f 0x8e2130c02f0cad 0xbc23a4239805e 0x9fe017843084d3) (w 0x124a142c02f091d 0xbc24d4289805e 0xb5e017849e8537 0x132a172c02f0961)) (q (w 0xbc1b242e7805e 0xbb628c85aa85d7 0x102179c5191311 0xbc1404041805e) (w 0xbd601785048503 0x2082180c5191591 0xbc29b43058a32 0xc3601784d6860f))) (q (q (w 0x16a2189c02f0ae5 0xbc2d64317805e 0x4d628c81348637 0x1892193c02f0c41) (w 0x14642d3432d805e 0x8d628c82348663 0x2021c02f0085 0x254000433387d2)) (q (w 0xcde0178432812b 0x2920ebc02f03ad 0x146421a40a58a32 0xd1601783448677) (w 0x1c821a4c5190795 0xbc3c8434b805e 0xd4e017863e869b 0x85a07dc02f01f5))))) (q (q (q (q (w 0xbc03e4217805e 0xd7601785a080fb 0x1c021b2c5191449 0xbc4394371805e) (w 0x38e01780e2870f 0x21d21ccc02f102d 0xbc291439d805e 0x146423e439f8a32)) (q (w 0xe8e28c879a8743 0x1c7a1d4c5190d45 0x146422343b5805e 0x35606a80008777) (w 0x2030c02f00c1 0x14640cb40a38146 0x54e0178152832f 0x5ea07ac02f01e9))) (q (q (w 0xbc0e8417b805e 0x26604c8000805f 0xcda000c0a10001 0x194a050c3f10726) (w 0x181414441d18472 0xa1a1dec7e50886 0x3cc2218299061a 0xa1e115823e81e7)) (q (w 0xc3614d846d0781 0xf063f287810f06 0x189c03e8b8f09b5 0x64a1e1c7e50536) (w 0x3420c9c8e303d6 0x1f9401043cb8826 0x1d2c54f8722879b 0x8ac07143d78e9a)))) (q (q (q (w 0xfa622b873a87bb 0x1cec1fbcb2708dd 0x10745cd4415881a 0x156c30b8722882f) (w 0x163435c841d0d32 0xa242ff8a310e5a 0x10540188b2707f2 0x2c9c1f48415082e)) (q (w 0xcf439443e987f2 0x19d44a0806901da 0xf7c39683930f5a 0xa242c685ff1462) (w 0xc45cd844f0d32 0x10344878419083a 0x1cc459383f70e76 0xcf61f483f90e4e))) (q (q (w 0xf7e51885fb04fd 0x4ec34c8c090ce9 0x1ae439387310272 0x2efc0a7872287d3) (w 0x26413c84ff0e76 0x10f412987270e62 0xd1406587348133 0x1ca439680f1077a)) (q (w 0x1cc43eb838303ca 0xc421e82530e4e 0x1a6409d86750132 0x1ae41f484670272) (w 0x3a459080828133 0xd5413780e501ce 0x1a6433a809912ca 0x1cc41f481390276)))))))) (q (q (q (q (q (q (q (w 0x300a041c6b90e4e 0x44204cc0ad0242 0xd4520805b00ee 0x20c52984fe806b) (w 0x4ac02e8bfc80ef 0x1c9c39884ff0552 0xdcc495405d8106 0x1dc33a808309fe)) (q (w 0x1cc450f80778e52 0x39602e80830e4e 0x394073c44f09f9 0x20c393873100ba) (w 0x1cc43938a3480bb 0x1dc041805d015a 0x1c9c398811301ce 0x1dc041805d015a))) (q (q (w 0x259404c80ea80bb 0x674522405b80b6 0x258a03bc08314a6 0x2e439684550882) (w 0x17dc1f080cb0e6a 0xa242ff86091736 0x1a6412986d90e5e 0x1ca419e83f900ba)) (q (w 0xc4421873b0706 0x20c39887271092 0x1de59080770102 0x1dc040c13d0ce9) (w 0x20203bc05d0d32 0x118c2338a41071a 0x1a6404187270e62 0x2bea03bc07700ba)))) (q (q (q (w 0x4f433a84571092 0x1a6412987270e62 0x20c138873b00ba 0x24c403b408180ee) (w 0x1c8c5cb856c8133 0xe4c0be805308d6 0x17fc06585f70e6a 0x1cc442480310512)) (q (w 0x92404082530e4e 0x1cdc138873b049e 0x2ef43838099043a 0x1a64153813d0cea) (w 0x176041807700ba 0x258401086e30e45 0x1de02e80b700ea 0x156c39682890b1a))) (q (q (w 0x2f9c018869904a6 0x1ca439887271092 0x12b448440818706 0x94c11c873b0e66) (w 0xb8c23587fe8107 0x1cb2030c06105f2 0x32c39a80610172 0x1cc42b586270106)) (q (w 0x1ca439b833d04a6 0xe3c1c180810e46 0x2f9c57d836d062a 0x1c9c5f288491086) (w 0x1dc34c40618e62 0x1de12982890b1a 0x1cc403b88030e51 0x2e6c02140778062))))) (q (q (q (q (w 0x1dc396408180ba 0x26f464c844b0622 0x210c5f2806108ca 0x1c9c3988be71092) (w 0x1f941ef805280c3 0xc45cd80810e46 0xcf405c407795f6 0x1dc396844b08c6)) (q (w 0x206591846280ef 0x2904227837b1649 0x1cc403b80818102 0x18452440778e4e) (w 0x118c2c48a488107 0xcf4393873100c2 0x2b654384628133 0x94c11c86431819))) (q (q (w 0x26439d8b6b0e6e 0x20c452440998e66 0x26619e809900c2 0xdec520833d08c5) (w 0x39639887270106 0x1c9c39887f11485 0x20c0728099067a 0x3963c685ce8133)) (q (w 0x18452487270e62 0x39e225809480c3 0x1694056841b1481 0x1de393873100ee) (w 0xa6a030c08300c2 0x31417340838fea 0xde01b8c3881d3 0x4e13782750025)))) (q (q (q (w 0x8fc1ef822b0e89 0xe6c2a38a3081d7 0x4bc09680f68223 0xb6424386b68243) (w 0x67629782d68257 0x5d20f2c63b04fd 0x121409541758456 0x93e1fc83de8257)) (q (w 0xdc2129c6f50511 0xe6c18d83450ac6 0x74447642d78456 0xb6615a873083a3) (w 0x8f217cc4ed0619 0xb7c16e87bb04ba 0x121c416423d890e 0x156c3a443118912))) (q (q (w 0xd5603a877e862b 0x17a1b8c9a70f75 0x5ec18a405f82e6 0x1cc43b086f108f6) (w 0x1ebc3d9826505b2 0x5d218ac3110aae 0x15c40fb82bb0526 0x1b24225846506da)) (q (w 0x24c2e6858f038a 0x156c05c87490456 0x155c3d783150042 0x1ecc13282d90e62) (w 0x5bc2c041758622 0x6ac3c7816d1506 0x210411f8297052a 0x11ec18382e504aa)))))) (q (q (q (q (q (w 0x173439887610de2 0x3f413282d90126 0x9720b7c1750f3a 0x1e3c0ff8a830966) (w 0xdb453085010ae2 0x118c232868507f2 0x10f421f844114a2 0x88c0be8393043e)) (q (w 0xb7424584850442 0x17ec39887610de2 0x21a40ba879d04fe 0xb6418887b3050a) (w 0x9f40b8816f04ca 0x18e20b7c4d502ea 0x5c613282d909ee 0x20dc5dc8b9b01b5))) (q (q (w 0x14c0b887bb047a 0x9fc2fd816f0e92 0x5d43ce826505b2 0x5be18887b309da) (w 0x59c065830503a9 0x190c3dd816502c2 0x12b413282d90472 0x1e3c2998a83047a)) (q (w 0x99416c873105ae 0x15643a483110f66 0x15643a480fd0196 0x5d43ce816f0f5e) (w 0xb64010835502df 0x5d63e9817184ca 0x54c1498bbd0ca9 0x155c3a4879d0196)))) (q (q (q (w 0x5940b081670ab2 0x5c413282d90e62 0x5bc3bf85330f76 0x10f414981d082a7) (w 0x103c32a8463177a 0xb640b2816102ce 0x5c40b7877f04ca 0x54c3d781750f66)) (q (w 0x9940b0816704f6 0x5bc09541538a66 0x14c0f0412b82a6 0x5c4132820b0196) (w 0x1954095816102ca 0x1dfc0b2816102ce 0x19543bf417182de 0x59c0b0816502de))) (q (q (w 0x147437e83708357 0x98442083e307f2 0x1ecc0b881ab018a 0x4ac5d082e902ea) (w 0x9fc2e685fb0c32 0x1dfc0a986eb0126 0x99439882d902de 0x5840b282df0ec6)) (q (w 0x13f44b6412b82ce 0x2fec01041538256 0x3640148a2282c3 0xce20b2c265012e) (w 0xa4004836b0196 0xb6c0f4826501b2 0xa604b8165076e 0x1a0c337817b0d11))))) (q (q (q (q (w 0x118a06cc6770cf2 0xda41b5837b1442 0x4ac01483eb07ce 0x119c1e481128053) (w 0x59609582c90b4a 0x1764320817305e9 0xa41f641678db6 0x1cb4021872282df)) (q (w 0x5d6095884882e3 0x326064864702b1 0x21f20acc12b05c1 0x4ac47841ab8256) (w 0x44e0958112838b 0x1ffa0f0c12b120d 0x4ac49941e98256 0x87e095880283ff))) (q (q (w 0x2592111c12b121d 0x4ac00b423d8256 0x36095800c802f 0x255a14ac12b0821) (w 0x4ac50242978256 0xb6609587d685af 0x35a16ec12b0b21 0x4ac54e40d78256)) (q (w 0xb860958a6485bf 0x17ca182c12b15bd 0x4ac1bb43118256 0xce60958810862b) (w 0x2a8a1aac12b1441 0x4ac47e43718256 0xe36095891286ef 0x30221dbc12b0b11)))) (q (q (q (w 0x4ac2e743e18256 0xfa60958be687cf 0x2e12087c12b021d 0x4ac07043eb8256) (w 0xcce095833281c3 0x2d821fbc12b122d 0x4ac52044118256 0xf9609583e4882b)) (q (w 0x18ca20bc12b0b39 0x4ac09144238256 0x10960958b248247 0xca21edc12b07b5) (w 0x4ac1bc43298256 0xe2e095838a86f3 0x147a213c12b0f59 0x4ac002442b8256))) (q (q (w 0x10c6095861c800b 0x1be2219c12b1085 0x4ac2fc44358256 0x111e095860a8883) (w 0xb32226c12b0bb5 0x4ac5ff42cd8256 0x115609585a488a7 0xab222dc12b0d25)) (q (w 0x4ac44742ad8256 0x117e0958c0488bb 0x2230c12b0bd5 0x4ac1dd40018256) (w 0x1fe095807e8777 0x28a069c12b01a5 0x4ac59c40a38256 0x11be09584fc88d3))))))) (q (q (q (q (q (q (w 0x16a01ac12b0069 0x4ac5f2405b8256 0x206095808088eb 0x392056c12b0159) (w 0x4ac00940e58256 0xb5420a82d68027 0x962095c2d105b6 0x2ac41b842d58176)) (q (w 0x17d41d242d79262 0xd4c12983bf011a 0xb9c01e807305d2 0x8261048440811b) (w 0x8243ac80c50b2d 0x77c12880750eaa 0xb041618a468413 0x69c104873c874b))) (q (q (w 0xafc14482170bfe 0x82626a82b30586 0x190c0ea84ab01f1 0xe943858637041a) (w 0x135402982090a5e 0x6443818b8c81f3 0x1354260825100a6 0x85a07cc0f90eea)) (q (w 0xb0c15f852d034e 0x85a0d3c73d0562 0xac416182bf13ce 0x3e439e81a7041a) (w 0x69e1b982d681f3 0xa64e0802918f9 0xb0c46f41d5852a 0x15643b442098582)))) (q (q (q (w 0x32c3b442b181f2 0xafc44140f981f2 0xad40f242c18582 0x3e607c81e58412) (w 0x3e607c82b10e79 0x20e0b980830931 0x9fc30c8b310931 0x1d9415a82c3057a)) (q (w 0x20a104c20d01f2 0x1d94104870b0566 0x20e16182bd01f2 0x3e614d862712b9) (w 0xa417d86690529 0xac615a82888413 0x156407cc0f90ed1 0x20c3b682c3057e))) (q (q (w 0x79439e42b3856a 0x2e43ae41e58566 0x1cf415886090582 0xafc07c81e50ab2) (w 0xad4041876d0586 0xa4202821e8107 0x99439240f985f6 0x29d432540838106)) (q (w 0x98401841e58dce 0x78210fc2e305f6 0x28fc09b42b192a2 0x3141ef42b38106) (w 0x12b40d642b58f2a 0xf41a085dc857b 0xfec1908429085e 0xafe041839b07fa))))) (q (q (q (q (w 0x50c0a48c3b0de5 0xb063f282888287 0x8e2161c7e50125 0x104c09a42d78fca) (w 0x99439b43418052 0x1f9417380b5074b 0x8ac14c8306877f 0x1b3c085874f01da)) (q (w 0x2e413287370206 0x4ec230868a8207 0x8fa1fec6cf0266 0xff439544058fca) (w 0x92411344138d9e 0x2092113c2650172 0x156c17188cd02d6 0x8ac06287e506d6))) (q (q (w 0x156c42a874f0e6e 0x2c2ab84390afa 0x2741c980b90022 0x58404b83b30f2a) (w 0xde4517409d8fca 0x27600c83af013a 0x1d3c3d886fb01e9 0x99439b822b0106)) (q (w 0x155c3e280b90042 0x2e207ac7e50e9e 0x1ab405a874f050e 0x274113809f014e) (w 0x115204ec7e50206 0x2cc143409f8896 0x1f943a780b9013a 0x58654a83be813b)))) (q (q (q (w 0xb9617281a11499 0xd043ca80c50e55 0x9442ab819105ca 0x1ab4367874f0456) (w 0x2741fe8a9502c2 0x3d405c80190016 0x31c1bb409d874a 0x2762ad809c81eb)) (q (w 0x89a0b0c7e50c95 0xd402d42278ab6 0x29741a88464806b 0x29c2258125006a) (w 0x12201ac0110032 0x25c0ec843b07d2 0x112c01a8127024a 0x40c00c8413014e))) (q (q (w 0x95a01ac55b0e9e 0x1cdc11580498fca 0x8ac06280350d5a 0x156c3a782650e6e) (w 0x8fa01ac7950172 0x1cdc11586ad016a 0x219c010405b8fca 0x1a403a83070d16)) (q (w 0x16c40c80a7152a 0x40c13287370456 0x156c3a7809d0f0a 0xd41d982270172) (w 0x106c20a40358fca 0x25e3f2834480b7 0xb8c24884a70f7d 0x6b4031816b0956)))))) (q (q (q (q (q (w 0x1e543e683f905aa 0x1a2c0ba843308ea 0x4f432185cd0bfe 0xd3411c80930512) (w 0x1e8c00c80530e9e 0xfc2031c7e5006a 0x1e5406381ed081e 0x276056871a8127)) (q (w 0x1c6a053c0190d16 0x8f4227810388aa 0x18c356868b014e 0x18c35683e90032) (w 0x16c22a40638032 0x18e03183a480b7 0xfa202dc05b0159 0x103c15a40a78032))) (q (q (w 0x1cdc01a87a307f2 0x4963f2806304ca 0x49400c80ad0f09 0x29e053868b00d2) (w 0x104423283750e35 0x1a2c00c809d03c2 0x1f341db871a813b 0x99439b8019033a)) (q (w 0xe6c05386ad0d16 0x1e8c031809d0f2a 0x3b40544125806a 0x11944a083750226) (w 0x1a4300878506fe 0x49423183f91462 0x64345809d0f2a 0x18c01a87a30022)))) (q (q (q (w 0x1cdc053806b0d5a 0x93a008c7e504ca 0x29c132873700d6 0x1f9401a87a300c6) (w 0x18e008801908ea 0x4403181750f29 0x308c17340118032 0x18e3f280350022)) (q (w 0xfe420781110f29 0x1f34222874e813b 0x841058279088e 0x110c04e8be11892) (w 0x18c099813b0d16 0x4461186cf0f46 0x282010c7e5006a 0x103c05987a30886))) (q (q (w 0x1f9403580c50f2a 0xd40088c230d9e 0x1a2a010c3a50042 0x18e00c83e10206) (w 0x1b3c345813b05cd 0x99439b80c51846 0xd400880210126 0x32c3e2409d8fca)) (q (w 0x2741c18785077a 0x119c61186cf0f46 0x27601a80110042 0x3a2050c2e30cd1) (w 0xd6c3c240a78fca 0x18241718363085a 0xb6419c828904c2 0x1cdc04e83f90836))))) (q (q (q (q (w 0x1e8c00c809304ca 0x8401a80111846 0x863f28063087a 0x1ac031c7e505cd) (w 0x4cc1df86ac8127 0x4401a8c230042 0x863f281368023 0x95201ac7e504b1)) (q (w 0x1f9412d409d8fca 0x3a604188bc8153 0x9a2081c7e508ad 0x1f9413f41118fca) (w 0x4de3f28284824b 0x160a0cec7e50535 0x20c2c241ad8106 0x89e041885883db))) (q (q (w 0x15fa11cc0830af5 0x1f94020423f8106 0x93e0418a908083 0xbd2128c7e50a01) (w 0x20c4e242558fca 0x9663f2853484af 0x5b212dc0830a61 0x1f94189416d8106)) (q (w 0x8c6041823084d3 0x175a003c083000d 0x1f942f3427f8fca 0xa263f28326850b) (w 0xcda14dc7e50c51 0x1f940eb42b58fca 0xb663f2859e83af 0xd4a172c7e50c71)))) (q (q (q (w 0x1f9407d42e78fca 0x85e3f2821681f7 0xd7203ec7e500f9 0x1f941c342f58fca) (w 0xc4e3f2839e860f 0xed2135c7e504d5 0x1f9404d43278fca 0x20c3f2817a8137)) (q (w 0xbe3f2802e82f7 0x23a0b4c7e502d1 0x1f940b3408f8fca 0xbe63f282f882cf) (w 0x94a0a7c7e5029d 0x1f9414342538fca 0x3ae3f280ea850f 0x74219bc7e507bd))) (q (q (w 0x1f9418641d18fca 0x3663f280d8861b 0x23216ac7e505a9 0x792041c0830fca) (w 0x1f94159408d8fca 0xace132882a83cb 0x34a1a2c2651171 0x11a422f40d38702)) (q (w 0x7f613281fc86a3 0x25ba0ebc27d03ad 0x94a1a9c02906ca 0x242be435b8726) (w 0x12c526435d866a 0x99419a88f70012 0x44c1d3843a8097 0xd9c3ec801507ee))))))))) (q (q (q (q (q (q (q (q (w 0x2aec0f94377866a 0x12e025837686f3 0xdde03180131735 0x8041bb845512d9) (w 0x41c21b89030416 0x12c132801501da 0x24c40d382aa86ef 0xd6a1bfc20b177a)) (q (w 0xfdc22a843b1736 0xddc1b582e30fb2 0x12c0188015066a 0x364345404b84ca) (w 0x19c180868e81b3 0x2e6c129803086b7 0x10ec22a83a70726 0x5413283f70226))) (q (q (w 0xdac17183670fb2 0x11240a94377866a 0x1a1a0a9c44b0622 0x19c34483cf04aa) (w 0xee41b582e30172 0xf342ab8265066a 0x13bc19543878096 0x7b457982170bd2)) (q (w 0x1cd439b8b970e46 0x31405f86d904c6 0x33a05fc1370c46 0xb0c2c7810701da) (w 0x155c1328377021a 0x952067c04b079a 0x5cc0f684af0baa 0x1d3c3a586dd07ae)))) (q (q (q (w 0x17c3a6421787ba 0x33c05e82170f7a 0x173430c801d017e 0x2e4161812500c6) (w 0x3b401d842106ae 0x155c1c3804b079a 0x17e1328377021a 0x5cc10b822d0151)) (q (w 0x3dc3a5874d00e2 0x49430c82c30b9a 0x2e41ae83d9025e 0x155c1c3805f00ba) (w 0xf34132803b06ae 0xddc08680ed0096 0x19c1c186768077 0xd9c08680ed01ee))) (q (q (w 0x174062804b079a 0xcd401d88f70062 0x17e05c826506ee 0x1ae43918299062d) (w 0x12c05383cd172e 0x17c086810701da 0xcd401d88f70062 0xee2ab826506ee)) (q (w 0x2d5426c81c9049d 0xc44233404b864a 0x146c443405f88c6 0x2ec08884050582) (w 0x2fe02187a68177 0x2e72067c2dd1079 0x612083c2a9054e 0x13b403e41c9836e))))) (q (q (q (q (w 0x1b9c0be853f0fba 0x1bbc0b1808b0476 0x32c05c81c10c82 0xb4c16481510342) (w 0x217441e407d829a 0x171c05480b3018a 0x5ac36f822b024a 0x5440a682c50952)) (q (w 0x5f4132872682fb 0x32c0e1417d829a 0x5440be807d023e 0x1d5a03ec14d058a) (w 0xf34163807506d6 0x5340a882c5023e 0x7062ad807c82fb 0x2174323840f01a1))) (q (q (w 0x1b9c07d88330387 0xb140e48641023a 0x5f402981c10dde 0x1f60a8814d00fa) (w 0x534045870d0dcd 0x534045875682fb 0x99410583788383 0x19ec0be807d0393)) (q (w 0x1f60e0814d00d2 0x1720a6c21d03f9 0x1d4a090c2650242 0x2114266417d8206) (w 0x103421883390432 0x20c414b865d0816 0x110c13541c18702 0x16fa10bc54104b2)))) (q (q (q (w 0x7061ab81c10702 0xb441ec825d0cb5 0xbb411b81968477 0x12740f7419787b2) (w 0xf4c1e4854f07da 0x11745f081890846 0x73c0ec840d00fe 0x92c10582ab03fa)) (q (w 0x310203fc175177a 0x1fc5df813915ae 0x5d45de824b0046 0x1504467827a839f) (w 0x5400c823b00fa 0x2ef412581cf001e 0x4f433d41cf84ca 0x41e558810683b3))) (q (q (w 0x39c1dd829b0d0d 0x2afc212804506da 0x1a2c138824d0d1e 0x7dc103820d173a) (w 0xdcc09e81070576 0x25b401181d90102 0x96c0aa41cf839e 0x3c00c81c283df)) (q (w 0x32a0e1c26502ea 0x156435d41218242 0x70c01181390242 0x1aea090c1cf079a) (w 0x174135817b00a6 0x73c1e686c70d66 0x8c09c86cd04ca 0x118a090c1c30242)))))) (q (q (q (q (q (w 0x2f8407f42378562 0x73c1e68121081a 0x3fe01181c30272 0x8741c782af0849) (w 0x1afc11b80ff0266 0x3fe01181c30272 0x8c0ec80810cf9 0x73c1e680ff12da)) (q (w 0x48611f85e481ff 0x39e20a82f301cd 0x118c22584670102 0x4ce2078647081e) (w 0x21c20e1c26b0d9d 0x111433b82850ab2 0x1a2c34786810602 0xe4406981c30276))) (q (q (w 0x10f4233893715b6 0x4cc20784630c1a 0x34e132805d01fe 0x53c43885590ced) (w 0x4ec3478301050a 0x54c1fe81970386 0x183421e846701a6 0x3fc099840f08c6)) (q (w 0x3d4009835881a7 0x4fc49b84bb071a 0x4cc30681ff0792 0x3fc207846308ce) (w 0x4c4148664829f 0x212c1c680f506b2 0x7fc1e481c1126e 0x1834233838b029e)))) (q (q (q (w 0x118c069813f0266 0xaca009c0ff081e 0xa406380d500a6 0x118c05183330226) (w 0x1834009840f08ce 0x226a009c0ff0266 0x2a84239814b0416 0x322051c265110a)) (q (w 0x2ef410588b3161a 0x31e207846701c2 0x212a064c0f71849 0x219406483cd018e) (w 0x118400082750146 0x24dc1c68be10846 0x55c07080b30812 0xe3c231830504f2))) (q (q (w 0x6028840f08ce 0x3fc20780130c8e 0x21ba028c26500ba 0x1441f4826f14a6) (w 0xca2009c0ff0026 0x1460f981f50332 0x78405680e708c5 0x31e52583cc8147)) (q (w 0x34e47982f102dd 0xad2051c0a30849 0x2a206ac06312f2 0x38616185cd031a) (w 0xf32073c66903a9 0x8ac05440f583e6 0x3fe0d883cc81ef 0x2de1ff80b7017d))))) (q (q (q (q (w 0xf3205fc1810799 0x193418e413f96ae 0x53e19b87d08297 0x6ca0abc8270799) (w 0x3da0b7c0e102d6 0x306c35c40f7818a 0xcda0c0c0610e5a 0x34181418d87f2)) (q (w 0x68e32781a2832f 0xf320d8c0750789 0x96c2e041b383e2 0x21e1228087045e) (w 0x33e05980c5019d 0x6b60d781ad0b65 0xf32003c22d000d 0x5d433e411f823e))) (q (q (w 0xb419641af865a 0x1b740038740805b 0x454143840500c6 0x45623587d4800f) (w 0x2dfa0e7c3c30781 0x103c41e41d580d6 0x7c60fa83cc83b3 0x7fe1c0837d03b9)) (q (w 0x1ec36b80c3057d 0x17fc2f8804105d2 0x1e9a020c2c10c12 0x1b5a061c7c30dae) (w 0x1f0c3d38789025e 0x4c16085ff00f2 0x21741e58646825f 0x1bda117c00f0032)))) (q (q (q (w 0x5260a281490ada 0x171c0eac40f03a9 0xf24228423b824a 0xfc423189370146) (w 0x8fe1ec865b0166 0x8fc16c89370145 0x5f2051c3d90cb6 0x163405183f90476)) (q (w 0x63423a417d8582 0xa1c39f87450cee 0x193c16c881300d2 0x16340be883d018a) (w 0x73435c417d8582 0x1cec04c872d0e46 0x99416b865302fa 0x75c3af817482fb))) (q (q (w 0xdfc33b418d869a 0xb641e6818d06e6 0xe64035807500d2 0x1634231840f010a) (w 0x5f404a82650582 0xdfc0eb8676810b 0x312c03483cd06e6 0x163404ac8651026)) (q (w 0x20f406282c100c6 0xef435c4085810a 0x21e40308735031b 0x2140e6c72d0e52) (w 0x216132817d0196 0x234c23182f707ed 0xf6432d80b300d6 0x4942e38b7f02fb))))))) (q (q (q (q (q (q (w 0x171c04281d50477 0x118403f41d5824a 0x6bc1e680690cee 0x5f40d7c7410e7e) (w 0x6ba122c1d5010a 0x754122840f00d6 0x31414341d5810a 0x1a6c57c80ba848b)) (q (w 0x1cfc034867708c2 0x20f412287410ea6 0xfda0eac08503aa 0x29240c4c4630312) (w 0x754127c33d0e4e 0x21405c808504ca 0x28e20680a2810b 0xa1c33b873f0865))) (q (q (w 0x193c16c881300d2 0x1634051883d018a 0xbaa0eac0850582 0xb0c32986090b1e) (w 0x1ae439682d70582 0x1c8c132825b8132 0x193a0eac1d504ca 0x28c41e80c5012a)) (q (w 0x25604282c10b1a 0x28e3c180f30d81 0x73212ec6730d75 0x9940ea80cb012a) (w 0x6ba0e6c0b9012b 0x214206817d0476 0x109a0bec1cd012a 0xb4196867d0832)))) (q (q (q (w 0x5bc07b402d8a96 0x31409285c70456 0xdfa07bc191107a 0x1a433b816f8d86) (w 0xf342ab80f70e82 0x5f441e80c5005a 0x93c0e68095010a 0xb61328095039a)) (q (w 0x7cc042c16b0069 0x3de067802c812b 0xfe405d8b7f0d35 0x4942e3805b015a) (w 0x3e441e8c6110ca 0x3dc01680630116 0x6be07c802c82fb 0x1a6c22a83110869))) (q (q (w 0x2334115816b05aa 0x171c045855701c2 0xb441e803b024a 0x3de07b817d035e) (w 0x3620d7c3f900bd 0x87c1b488150702 0x22c2ab81af039b 0x5f4016826500ce)) (q (w 0x39207bc0f7079a 0x33c16c817d8116 0x3dc160858d005a 0x20f42068028819f) (w 0x6be07b802d018a 0x123401484070ccd 0x19446641d58116 0xfdc528802f079a))))) (q (q (q (q (w 0xec09285c701ca 0x6444e681d5107a 0x6bc067808b0aae 0x602032c02d01ee) (w 0x99441e82c10c12 0xcf4014872700be 0x1960328265005a 0x32c35c80f30e69)) (q (w 0x163c05c872d00ee 0xb0416186530c12 0x1c8c032802d05ae 0x10c396407784ca) (w 0x3de03280b8819f 0xb7403b8265115d 0x33a03bc02d0166 0x1dc132872301ee))) (q (q (w 0x5ac4df828880ef 0x1a941ff82d5043e 0x18c2e3886500b6 0x10c3af87a7024a) (w 0x31413280f7005a 0x8c2067c077107a 0x44416a8247003e 0x16c34d8af90092)) (q (w 0x18c2e3803d10c2 0x1cfc3a98745024a 0xb441e80c5019e 0x3e407b807700ca) (w 0x5f4432401f805a 0xb441e80c500c6 0xf607b801f00ee 0xf417d822f01cd)))) (q (q (q (w 0x7e132802d003e 0xc8a016c0890f11 0x52a01ec3810246 0x16c3528b7f0b9a) (w 0x314115872b0d8a 0x1963d380498ebe 0xb2c16782c503d1 0x8fc207806a80ef)) (q (w 0x21a42e880a28113 0x91403c40a390ae 0x7c067c05d0026 0xfe408840e784ca) (w 0x33e13280ce81ef 0x3e652883830869 0x4ec34d805b0d75 0x44639f8677027a))) (q (q (w 0x219407e875f01c9 0x1a04072880a8297 0xa1c088417d8ebe 0x99402e80c501f2) (w 0x6be00f801300f2 0x174062812d0191 0x7c009807904ca 0x2ec34d40c9835e)) (q (w 0x1e40c4846107f2 0x1cfc132805d0026 0x117420c83f6835f 0x24ec1c841d58312) (w 0x9bc08c41e988ca 0x4ec34d86bb04ea 0x7543a94119827a 0x25a0d7c73f035e)))))) (q (q (q (q (q (w 0x118c23a843d10ca 0x6bc075874507f2 0x39c39f81190cee 0x17406280c9079a) (w 0x7c009807904ca 0x39e06284048193 0x19dc35d838f1509 0x116c34d813d0272)) (q (w 0x87414140eb8e7e 0x19da0d7c73f0222 0x83408c865d071e 0x198400241f3879a) (w 0x1df40bd40058066 0x52662480750292 0x4942e380c50129 0x99402e801300f2))) (q (q (w 0x8ee1fc8be08463 0x17403381cd01b2 0x736132801f079a 0x2fa211fc0750759) (w 0xf340e681498292 0x736132801f00ba 0xa9c083813d0d29 0x9bc1f2424786e6)) (q (w 0x11a127c2750d86 0xf9446681f5049a 0x82c1238b0f02d6 0x171c0d38373040e) (w 0x1740098079024a 0x25b2023c265003e 0x734127804702de 0x11e06480cb003e)))) (q (q (q (w 0x28441fc821f0355 0x1741c08831137a 0x28c3bd416b84ca 0x4dc09180750147) (w 0x30d40b580b9079a 0x7c064804704ca 0x4c5888c9882df 0x5bc11f8ae506a2)) (q (w 0x7c1e68c3502d6 0x26620b5c265008e 0x11c0b5820d034e 0xd82023c0c90196) (w 0xfe410f8185022a 0x4445f0838305fe 0x4dc31180470e9a 0x3094132801f00ba))) (q (q (w 0x97208ac047079a 0x3e41058741034e 0x46405c86770e8a 0x1d341608609022a) (w 0x11c3a780c9003e 0x7ca064c0c90196 0x1cfc06481af184a 0x5ea00fc01f008e)) (q (w 0xd2023c7bf0f52 0x38c0a3804702e6 0x17409285c7025a 0x28cc526404784ca) (w 0x71c0d640c986d6 0xd2c05e8145007e 0x2a200ec01d0636 0x25201fc0751712))))) (q (q (q (q (w 0x25610681250b8e 0x38c1ce808700c5 0x2f409082ee810f 0xda05ec0c50182) (w 0xfcc56e80c185fa 0x103c02f8acb02ca 0x20f402d84550002 0x1cfc05980c500d6)) (q (w 0x9fa071c2650e46 0x20402d8753193a 0x38c2ab82d901ca 0xb042c6874b0e7e) (w 0x9bc4354115803e 0x1c8c0358275067e 0xdc2090c16104ca 0x2ef419f81790496))) (q (q (w 0xf3433b81c90416 0x4543a0807500d2 0xfca08ac74f003e 0x22b41bd81130182) (w 0x103c233846302ca 0x314035883d01f2 0x45412d80c18166 0x202096c55704ca)) (q (w 0x51607e88650ebe 0x4542ab812d00c6 0x1960218064828f 0x20f4032814b00c5) (w 0x4b42ab8115028e 0x9942ab812d02e2 0xcf45f0894880cb 0x2dc13f412d84ca)))) (q (q (q (w 0x1c543f38c610d4a 0x32a05bc0630086 0x103c02f406580ca 0x51e062806b107a) (w 0xc641878aad0161 0x119c49b8b050722 0x20f4230840f0266 0x2c605980c500d6)) (q (w 0x155c06280891079 0x1cb417586b882c3 0x163c2ab81610132 0xb0416186530c12) (w 0x32c08a82650502 0x18c143887882c3 0x4540b0855704ca 0x5d4041883c82cb))) (q (q (w 0x1f9c409875f0dda 0x18c02181d710ca 0x5842ab8165003e 0xaf2021c11500ca) (w 0x1e143c08789005a 0xe041068b2a80cb 0xadc21a87de8107 0x20c1e682c10b1a)) (q (w 0x10c1c0855701c6 0x994001812c822b 0xe04237806b0702 0xe0218357019a) (w 0x5143d380491079 0x99407e88790296 0x12400180628093 0x6ea001c557022a)))))))) (q (q (q (q (q (q (w 0x144c23b82131046 0xc27c832f0106 0xe0218381003e 0x34c0e281db02b1) (w 0x1260598b9b03c2 0x20f2001c0030195 0x1b5c091867700fe 0x17fc1e682d900d2)) (q (w 0xb0409080750b1a 0x7c3a587410e8a 0x10e02180030aae 0x1ae414c84430135) (w 0x1fe04c872d10f2 0x20f2041c089050d 0x1fc115808301ce 0x10e2ab82650086))) (q (q (w 0x3f403180750039 0x1cfc3ab875f0e4e 0x155c26a82650086 0xcda001c0cb0006) (w 0x1e43a281110476 0x3142ab82870026 0xc02e801300f2 0x62433b401d84ca)) (q (w 0x1d04173806907f2 0x17403c80c50e96 0x10e00f82650026 0x1d2c3a286d70e81) (w 0xb042ff8557048a 0x1e4062801f003a 0x994001805d0026 0x1a0402d880a8007)))) (q (q (q (w 0x9fc354401d96ea 0x1fe083813d0d5a 0x192001c0030195 0x46433b408380ea) (w 0xe5434183208133 0x1cc15a89b900d2 0x1ec0a18309087a 0x19464d81e901fa)) (q (w 0x4c03c893916ea 0x190c16086090bfe 0x26e092861905ae 0xb5c32183e90105) (w 0x3b452e40838866 0xdd4065c3d100c6 0x44c01d80f90182 0x336225846508c6))) (q (q (w 0xec06080851199 0x99439182c30b9a 0x1b0c54040858006 0x19dc069c20b0392) (w 0x7c042874100d2 0xa1c05c40858006 0x18406680e78162 0x2e2066c08504ca)) (q (w 0x30407080fd8456 0x122070c03b0006 0x1ae45fa8459047a 0x163402f80e1067a) (w 0x33404282650582 0x12407380848093 0x2140698a48810b 0x994001801f0092))))) (q (q (q (q (w 0x91c03f80568093 0x44c1b983d1008a 0x8f4111846512da 0x17c5fa815307f2) (w 0x91405c405781f2 0x1e402e80570086 0x7c13280490026 0x24e4065841e8087)) (q (w 0x2040a3893b14a2 0x112c04f80e5015a 0xee01d826500c2 0x21a017c0f9005d) (w 0x1cd435c833d01de 0xbc07181470db2 0xec132800300be 0x1aaa017c043079a))) (q (q (w 0x44402380d9027a 0x1e4062801f0006 0x2054132805d0026 0xfe411e826105c6) (w 0x1e402e805f17ea 0xf34132802f0026 0x3f4612402f8086 0xb0c2e680b1007e)) (q (w 0x10c1e6801f04ca 0xf341328a3d005e 0x3262017c02f0086 0x17c15684650452) (w 0xc1c0845b0382 0x33c075403b805e 0x18403580b9000e 0xbc22d82650842)))) (q (q (q (w 0x8340fe40078076 0x116c156814d0cca 0x1e003803b005e 0x1d2c3a7827f0ea5) (w 0xee1c18322805f 0x47402780091499 0xf3c01a400984ca 0xec00483cd00ce)) (q (w 0xb0c13085cd05c6 0x20403583f9107a 0x184072805b015a 0xc00f800704ca) (w 0x1ac06281d88013 0xfe06080628077 0x1cd439680f30d71 0x163c32980e3007e))) (q (q (w 0xb0c16b80630c12 0x219413280030582 0x1a9201fc009000e 0x10b4389823d0272) (w 0xb8c1b1831f068e 0x29441fc843d04c2 0x1c432838317c2 0xb04304807900ba)) (q (w 0x322021c2650026 0x10b4361831f09c2 0x1154023843d079a 0x744b688710222) (w 0x31416086090086 0xfc009807900ba 0x1c132800910ca 0xba004c003003e)))))) (q (q (q (q (q (w 0x20f45cd83f9016e 0x5d41f4843308ea 0x7600f8265000e 0x1ac06281331079) (w 0x204a017c26500c2 0xbc01081d70262 0x16340048007003a 0x82c118401d8582)) (q (w 0x7c0048083079a 0x8600e801300f2 0x217a017c09906bd 0xfe1b9827504de) (w 0x26c13b827110bd 0xbc1368373007e 0x7c003801d0042 0x441e401d8012))) (q (q (w 0x2194031806b018a 0x1ca200fc007003a 0x7c39a872d031a 0x2194004800304ca) (w 0x114200fc007003a 0x118c2338937160a 0x219400480630076 0x292400f8007003a)) (q (w 0x7e0048265003e 0x82c4598bf90069 0x5246124021977a 0xb0c2e68021079a) (w 0x1740098079018a 0x74004800304ca 0x1a41204021803e 0x84438802f0146)))) (q (q (q (w 0x2400e801f026e 0x9ea004c0070006 0x1f7c15d860f0496 0x48c132838f043a) (w 0x20401e401d86a2 0x2541e6401f86a2 0x7400f80218cfa 0xc030812300d6)) (q (w 0x22001c00904ca 0x941f7401d82ba 0x2b2c1e48c39006e 0x1ac41e84631072) (w 0x18c18380b30076 0x1f8c001886504ca 0x292400e80070012 0x243f18265003a))) (q (q (w 0x3140ae80208007 0xc009807900ba 0xe00482650fc6 0x252c33d40078116) (w 0x1f403a8069079a 0x2600a800f0032 0xc00480070ead 0x311c138844c8007)) (q (w 0x152003c277097a 0x263c087890a5e 0x2ea00eca6d0799 0x82c1e6402187fe) (w 0xbe0a88090804b 0xf3201bc1df030d 0x8341e6403b836e 0xfe0da83cc807b))))) (q (q (q (q (w 0xf32021c17f0799 0x8041e6404783d6 0x1560e983cc8093 0x11ca02bc8cf0799) (w 0x29341e6405f83be 0x20e53a83cc80ff 0xf32042c2df0799 0x80c1e64087962a)) (q (w 0x2461b983cc8117 0x6fa04ac1df02ed 0x77c0de409983be 0x27e1f283cc8137) (w 0x652051c4170799 0x2b541e640b183be 0x2e60cd83cc816f 0xf3205dc1df0881))) (q (q (w 0x1341e640c18306 0xe601c83cc809b 0xf32064c4030799 0x64c1e640cb96b2) (w 0x33e38183cc819b 0xf32069c1c90799 0x2df41e6405180a2 0x1e6009807881b3)) (q (w 0x742070cb19032d 0xbb405240e38886 0xb8c2f18a12814b 0x39e18a82cd06ce) (w 0x142075cb350239 0xb411a405184ce 0xe5c2f740ef8ef6 0x62c07782e90186)))) (q (q (q (w 0x17bc17483968187 0x53a077c0ef0316 0xa079c2c10bfe 0x156400140fd84fa) (w 0x4462ad8002820f 0xa08ac2330005 0xa8c0014119853a 0xee01d80028243)) (q (w 0xa086c10d0005 0x424001410b8216 0x41608280028213 0xa096c28f0005) (w 0x40400141318542 0x4ce14880028203 0xa029c0530005 0x3fc001413d851a))) (q (w 0xfe01f800281ff 0xa0a1c29f0005 0xa9400141458516 0x52625d8002828f) (w 0xa06fc0df0005 0x2a9c001414b959e 0x29b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7932973735794992881719),(1,186),(2,792719856348831879),(3,16712081639),(4,916150590958427589092915658802),(6,98967590600839),(8,16107331696),(9,1761313),(11,98967590600851),(13,107212048482320),(14,16174628910),(15,132505044271261),(16,544998782669348889),(17,14429650968),(18,11879456814),(20,127008090284239),(22,9150512885652033036366),(23,74962256293700565766062214),(24,14362787926),(26,170427993604118),(27,1035927981128998959),(28,9150517408498549981230),(29,15771983918),(30,16174686254),(31,11476754478),(32,299616249924855636294883729442),(33,127005875298350),(34,66498447197157976588845200),(35,97318256042030),(36,11879686190),(37,60149737269758787654810196241998233606),(38,9150620991289979502638),(39,1053962173465280683),(40,136901479940142),(41,114),(42,12684992558),(43,11409891374),(45,113812473880729),(46,12214255649),(47,8560329705972183662639),(48,12215099446),(49,2147696662),(50,931005871798895170287752110158),(53,10200997911),(59,136355549864131),(60,704545),(61,12766687180113188610067),(62,94018043199622),(63,1035927981262946350),(64,118211393110173),(65,873778601320824878),(66,98967925874734),(67,15637749806),(68,119861196283927),(69,102815948218414),(70,927848185665241222),(71,544998784414605372),(72,11611119662),(73,83566574960666),(74,75264524655623515695136815),(75,517964540790104090),(76,70730646913613844368941103),(77,1053962720872063023),(78,170427993702438),(79,98967590600750),(80,13893214279),(81,136901010227246),(82,75264487744115471537545331),(83,47832447057946),(84,1396146124410372118),(86,118761148924061),(87,109412029935226482185691215),(88,8560329688380333277231),(91,127005002620974),(92,1040455770146414638),(93,8523413693780991590447),(94,23576710133417695477161994),(95,9150666051479267237934),(96,1035930730847363118),(97,56829527426905171605481103130450649110),(99,132502560841774),(100,7158178967747667476526),(101,132503701921838),(102,75264524655623515695046702),(103,132506856153134),(105,126453569077294),(106,7969961764346053001242),(107,98968060395688),(108,127005002899502),(109,103372345032980684209872918),(110,34759975013195857113907229),(111,118210788769938),(112,69823362217048873356296358),(113,508965587872350237),(114,136903090782365),(115,886437914542995161665095131174),(116,264949393471234821048244518918),(117,70730646931632093517660294),(119,465547488681207165792101196847952131973142),(121,69521278336062065973321750),(122,11812519982),(123,14563614836),(124,1695889),(125,517972787127312463),(126,59),(127,11611234350),(128,10537361555),(129,8121114712),(130,10537361547),(131,235),(132,14698127515),(133,14698111123),(134,14698111115),(135,8043591158639566749851),(136,219),(137,116562259992770),(138,12148170899),(140,1548469),(141,12550799517),(142,1053962173465280650),(143,1040455772025577518),(144,12685058205),(145,132504171552921),(146,420),(149,16174915741),(150,1400987),(151,74961887300278891743961121),(152,1548445),(153,103366039781530),(154,74962256293718162583183475),(155,416),(158,1548459),(159,132506923261998),(160,80273610948643),(161,1548461),(162,1548467),(163,12684992669),(164,1974445),(165,6936795525814429106327),(166,6936795525814429106322),(170,14905419600110310195234),(171,132502762373166),(173,873797843311214726),(174,16174825617),(175,1121528813870080169),(179,4746653354684074017435684610555951),(180,63779258458189),(182,1751930493898776586),(190,9187460447235241361441),(192,12766128783789052846134),(196,120411020345489),(197,846825948315481241548315213846),(199,7302553858654636807934968194465862),(200,15705333875),(206,424),(207,819754100241612915),(209,57494912166266088324436146942078353434),(216,104580127140965141401460783),(217,11812552750),(220,1693419988130267224),(225,1117024659453141020),(231,579425459663894030720105799722),(232,62129588371516),(234,136903896088721),(238,74962293200719307437891784),(242,122414291183444772698456086),(246,1841990940500246534),(247,30225064163442769587879954),(248,11409866798),(252,1657386792527724592),(253,208914994790492),(255,1117025214444388559),(258,1657386792527921200),(260,1121523315238363330),(263,208914994790460),(267,5755929149781794578492),(269,1121528812259319953),(273,136903761952962),(275,1747451636638908488),(279,136903627661494),(283,120960709050513),(284,1751918947952836614),(287,927827295346221089),(296,62129588469840),(297,47834259308566),(298,517972787932479526),(299,62476170260689333168994633920605913122),(300,66528171753532),(303,203417369329699),(305,8634112154473641828406),(306,183),(308,26391433527334),(322,63779258589276),(330,1121515618656944322),(348,8634058125025498710151),(352,428),(363,413),(368,119311441748175),(370,66528171884636),(374,136903225057395),(378,48384350666774),(380,517976086736068650),(384,648584874647511056),(385,8523413693231168536710),(390,517973337956999210),(393,70730646931578211273465906),(403,936862529195171882),(408,981902930159935603),(413,1117005965138223182),(414,119309226369078),(416,72544072590571531473723507),(417,14020070494803673833564),(418,136352059785368),(420,134704335847539),(423,1085496168627437740),(425,69823509831548701609443443),(426,121510196502728),(429,1116971880277762095),(434,981904029939548275),(439,1288059731944095769),(446,132506856317129),(452,109412029908202684592807978),(464,1666451723256750181),(465,846825948315760485068392259672),(468,950359589014364275),(472,86447346507247450219020379),(478,481935193209544730),(480,70730646877534465519370282),(482,104580127140965141401460814),(483,12765664862997775466522),(490,9150638968851158327395),(493,12617941163),(497,1540278906820018198),(499,136903157891229),(501,98967590625448),(512,7600900817820719300686),(522,121509458231453),(533,98967590600871),(535,1558295504352788506),(537,136902218064017),(550,9187564043223227007144),(553,990910679506084034),(557,132505849577625),(560,120409543614609),(568,194621209362531),(577,916150590515426508145647042576),(593,1117024664487215270),(602,13208413748962376736809),(608,132506856513705),(677,13826023471),(704,14315123789751604543522),(710,3514655),(733,3481903),(739,3449143),(752,1080944184179867760),(766,1085496168627699919),(767,3514711),(771,1630431714076123171),(772,3514715),(780,3449191),(785,3416427),(787,3481963),(797,3449203),(800,1053922586415644778),(807,1288077325875019802),(825,1558304301049831453),(830,13825605679),(846,7600869303619316490287),(874,13893156939),(875,103367400792108542871592982),(877,819735405792378934),(900,13208918209852317950050),(903,1053928081825964123),(908,128652524994639),(965,59487983428382150590640564383324520527),(1009,1974479),(1018,3481959),(1019,11142297321521979711530),(1020,972895730300936330),(1037,74962293200719305290121384),(1039,13577348635934796931113),(1047,8855473096552094556231),(1080,1053928084376207393),(1087,136355549880488),(1090,1859771),(1092,199018853261347),(1096,132503701790865),(1109,7933032288087505436807),(1124,1666398390298755122),(1149,118211594215559),(1176,1482928),(1179,1769677),(1187,100065222246447),(1196,136903627784342),(1198,1630365194696540234),(1203,1693419988130340905),(1206,85772108693537),(1213,16174932170),(1225,113813010128967),(1243,108208048433055081739894822),(1259,9150666051479267508390),(1300,1040449725315375251),(1310,113261911916591),(1316,113261912653878),(1320,14765645969),(1359,108203104088588605979025455),(1416,16174948399),(1438,14020034461607131578397),(1466,981868291314892833),(1473,1053941280395296874),(1475,927840490828922958),(1485,117659959230487),(1488,1035926881885814886),(1490,128652524994607),(1491,119856431841327),(1493,136349106503727),(1494,132506722099345),(1503,12550774929),(1505,130306087952529),(1520,14497210513),(1533,131951059927087),(1544,85771571027996),(1551,83568722632727),(1552,927840490828922927),(1553,1080983767806246939),(1567,1080992567254687822),(1568,810742502202245148),(1569,1080962878159519856),(1582,981883686357368922),(1588,1116996623987441784),(1590,126457662455855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577395 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa045c08b0005 0x2efc001414f98d2 0x54e200800282a3 0xa0acc15f0005) (w 0x2c4001413f827e 0x57e44880028163 0xa060c0c10005 0xe4001404d809a)) (q (w 0x32606480028073 0xa065c0cb0005 0x33c001411b8236 0xe4428002819f) (w 0x27a025c0fd0095 0x21c1a7405780ae 0x27e01e881a810f 0x3d207ec3d50f85))) (q (q (w 0xd9447d41618572 0x2c07a802b0ff2 0x59617c873281eb 0x7c20b5c2e3009d) (w 0xe243c2416f8572 0x1e8a0b8c7bf0f46 0xe6c083877b0f16 0x2f430f818e82eb)) (q (w 0x30fc1e0417782da 0xf4043809e82f3 0x27e01e80a2810f 0x4040ad40a38196) (w 0x1c242fe40cb820a 0xd9a0bdc46d02b7 0xb84089845306aa 0xbe43d041138756)))) (q (q (q (w 0xcf41f8417f8f3e 0x18c08980b30112 0x20419881c301e2 0x3ac0d0801102fe) (w 0x444083803f0192 0xc45cd818a81d7 0x21613780848227 0x13c17182fd0226)) (q (w 0xb042ff80eb02c2 0x7fc01f8111020e 0x2bc343404f820e 0x674313871900d2) (w 0x13c0bc80d301d7 0x684064801102fe 0x3fc0438111020e 0x5fc3d14011820e))) (q (q (w 0xfe01f80f48193 0x9438c80eb02e1 0x5e40ce8627007e 0xfe08381a10192) (w 0x3ec3e480410f79 0x18ec01f80310742 0x5e40648607024a 0x41c0ce86270342)) (q (w 0x3fc0278011010e 0x1fa008c111020e 0x3ba01fc0c102de 0x21406f80311736) (w 0x7c40d980270056 0x13401f807f0016 0x41c16085ff0022 0x19cc39440118222))))) (q (q (q (q (w 0x1cb403087350d72 0x460088052804f 0xae39a81650e6d 0xfa020c2f90d0d) (w 0x29c018404d820e 0x17fc0b583e2809f 0x32416080c50736 0x1f8c0d0805d00f2)) (q (w 0xfc00881070222 0xfe02981070222 0x7ec4b3822504ad 0x118c29788c9087a) (w 0x94c1fc83fb105e 0x4bc0ba80f304be 0x4c06780c50222 0x190c008805d00f2))) (q (q (w 0x6743fa82d70ca6 0x41c01f81250c76 0x2144b6401180a6 0x18601281b2807f) (w 0x3fc138827707d5 0x532043c011010b 0x1fc005800d0286 0x44043827104ee)) (q (w 0x27c049802a8017 0x68401d80ff04f2 0x13400580ed0022 0x9e4035400d8222) (w 0xb04304802700c6 0x44408380ed001a 0x2e02980110016 0x5e436b80fb0f79)))) (q (q (q (w 0x294233400d8192 0x9e00880a308c6 0x2e6c07980a105e9 0x4441fc841d0446) (w 0x4c03c8011004e 0x1c3a005c0530016 0x4604b83c7064a 0x2a013c4830cfd)) (q (w 0x110c12c400b84ca 0xaec02384a2809b 0x41c0c8800b027a 0x50c215404780a6) (w 0x484215406b8232 0x1ac4eb407f828e 0x11c09980030172 0x12415d406b8016))) (q (q (w 0x67a043c115002e 0x1ac0a280870492 0x14c023800b01b2 0xee01d80cf008f) (w 0x1cb435c80f10779 0x7c2035c7350e52 0x74023407f80fe 0xee096801d8076)) (q (w 0x2dc09a804f0db5 0x2dc04640478322 0x2c085810d008e 0x41c01d801d01da) (w 0x4040828046809f 0x110c172404781da 0x1cdc39a872d09da 0xc402381c3014e)))))) (q (q (q (q (q (w 0x3b40058039026a 0x41c0c8803b003a 0x2245244047809e 0x4140174087804a) (w 0x6ca017c00b0202 0x18c0d18031010e 0x13c01d801d01da 0x11c16086090b1a)) (q (w 0xec0d94047820e 0xa1201ec047007a 0xc04438868b0886 0x70c09d80f90d02) (w 0xe40838111005e 0xf401d800b016e 0x2fc0174039803a 0x434041402f8016))) (q (q (w 0x18434040478216 0x3b41e2813b0022 0xb0430480790026 0x11c012803e8023) (w 0xbc0e180110366 0xf401c81910076 0x33a008c01d020e 0x9940298011027e)) (q (w 0x34200ec0850023 0x3102012c3530682 0x310c5c18c5d01c6 0x534149807f00aa) (w 0x7400180b9020e 0x44138800b0222 0xe602481b2805f 0x41c0c880b9002e)))) (q (q (q (w 0x5e017801d0016 0x5c08a824b0265 0x4ca00bc01d005e 0xee08c802f8492) (w 0x602012ca290049 0xb042c686090c9e 0x64408880250062 0x5c076800b020e)) (q (w 0x404082808c804b 0xf401c810e807b 0x2c08381910172 0x7400b8111004a) (w 0x2d413980228073 0x193c01880ed00c6 0x3b403582c10b1a 0x44401c80cb020e))) (q (q (w 0x5e0088017004a 0x25b2012c08b00ad 0x94072803984f2 0x54401c40258022) (w 0x94181842b0122 0x4c08381910172 0x4400e80b7002e 0x14c00882710016)) (q (w 0x5640ab844c802f 0x41c0298191019a 0x58c04f401d8016 0x5e0088017003a) (w 0x4400b804300a1 0xec43d3400b8016 0x5e2218ba68023 0x10200ec13d07b5))))) (q (q (q (q (w 0x965d28bfb00ce 0xf604782170f41 0x4440088275029d 0x1343d140118262) (w 0x4c40e18011007a 0x444160858d0526 0xaec10880d68023 0x44099834504ea)) (q (w 0x2fec01e8baa8023 0xfc201ec2930262 0xc4c07e803101ee 0x8841d4835b0a42) (w 0x4401e81330296 0x49431d801d0222 0x92008c00b020e 0xc40c080a903ce))) (q (q (w 0x3102012c9591736 0x9dc5c18c5d167a 0xf60a181310526 0x1b3c1b782790d59) (w 0x4c401e87371846 0x9dc0a880d6807b 0xb042c6803d0266 0x44408382d70ca6)) (q (w 0x2e9400b81d0807b 0x2fec09882931822 0x171c3048024802f 0xea413c82c1024a) (w 0x5c099814b0442 0x440838111007a 0x31b2008c00b003a 0x5e03386870436)))) (q (q (q (w 0x7ba00ec2250139 0xc3413481cb0dca 0x11b411684b501d2 0x7fc3c180090efa) (w 0x1fd400e807100ea 0x49431d85c7033a 0x1a3a004c00b02e6 0x1d40338789175a)) (q (w 0x2407e84950956 0x2c0ce87f502e6 0xdf41c281dc8013 0x1d403387810d0e) (w 0x28f2004c00b0012 0x2c083800903fe 0xb8c4db401d8022 0xa541f883f50692))) (q (q (w 0x5cc05980c50062 0x39c16d80350016 0x4942e3819d0fea 0xd2012c00b02e6) (w 0x2a7c12a830b02ee 0x1e0c3be86e508da 0x5cc03a806d004a 0x6743fa85410a06)) (q (w 0x9600581250b8e 0xe1410a8bc30a25 0x5c3c086871742 0x2c012807500ce) (w 0x5e008801d020e 0x28f44a3838502f5 0x6743fa81070e6a 0x4400580170e66))))))) (q (q (q (q (q (q (w 0x1fdc0fb89308023 0x760d0802e802f 0x4640ce85bb002e 0x44452881ce802f) (w 0x10f427680670d0e 0x194c3df87bd0686 0x7943cf402f85ae 0x5542c0811102da)) (q (w 0x207c01781a50352 0x1efc3de87c309da 0x90c00b86f30f52 0xb5c31582c10b1a) (w 0xc2c05e401784e2 0x46400e802a805f 0x440058107002e 0x441388008802f))) (q (q (w 0x952004c107002e 0xc7c17184df03ce 0x251c1c2836706d2 0x1ccc0ce8627147a) (w 0x41c004873504c6 0x30a004c00b002e 0x9bc08887e3183e 0x17fc03c801304e2)) (q (w 0x2402e80110582 0x31404c800c802f 0x58c01d81a10136 0x17403c80130022) (w 0x41c16085ff0012 0x2e1a004c00b002e 0x22aa006c27702a2 0x460198275006e)))) (q (q (q (w 0x1a1c35480810001 0x2d403380750f02 0x1634327803100c6 0x6076800b0582) (w 0x5e0ff82710049 0x178434580110d59 0x95425780bc803b 0x5cc344866f153e)) (q (w 0x460088022804b 0x2a7c18581410179 0x6743fa864102ce 0x43400e80250022) (w 0x1d40ce87f50216 0x18c05a80b300ce 0x1634327803100da 0x5c04480ed0582))) (q (q (w 0x1634327803100c6 0x41c00080ed0582 0x952008c00b0012 0x1e0c3728a9f005e) (w 0x1fd400081730022 0x1b40318075033a 0x2c00480ed020e 0xc7c4c984988003)) (q (w 0x25740f381e303f2 0x18ac39b802b09da 0x188c092861905ae 0x1cd43998263026e) (w 0x441c2815a8023 0x19c03a86750e52 0x186400082630e66 0x60058107024a))))) (q (q (q (q (w 0x2a008c2090269 0x116c3504017947a 0x9c4006401d8042 0x2c33e8075001b) (w 0x10f411b867c8047 0x1d43c48c3f05ca 0x9600581070046 0x49c02c80ab1841)) (q (w 0x45c13a86c10252 0x8432786a101da 0x10f414980250062 0xcec3c482e5041e) (w 0x8c33e8075187e 0xb5c32982c10b1a 0x352010c1070016 0x1dec1fc80f10886))) (q (q (w 0x17c25581110372 0xf12011c2d70c86 0x1b040118031003a 0x57c19d87890982) (w 0x8404a867d00ea 0xb0430481910002 0xc9a00ec1070016 0x944102836d03c6)) (q (w 0x8616b862b09da 0x2fea011c0f90d11 0x12ac010802581f2 0x89a015c27700be) (w 0x12dc0b48239087e 0xc04340822d0686 0x44407c80270d1e 0x84276847f1112)))) (q (q (q (w 0xb5c329807100da 0x4dc31181250c76 0x4403380230056 0x400e81070322) (w 0x7400580250016 0xc7c06e86808023 0x19c4bd80f90cda 0x2ec0188111003e)) (q (w 0x2c00881070322 0x5c008c001003a 0x6040c48946802f 0xc400582c10c12) (w 0xcf400080170052 0x6c2000c2650022 0x4616086090026 0x2dd41c880db126d))) (q (q (w 0xf9c13c843305da 0x17fc02e80c50022 0x2c00080790582 0x21fc05840178222) (w 0x5c008811b0332 0x4600580010222 0x9d4137842b01c1 0x5e0a4801312da)) (q (w 0x11420a84bf0161 0x4ac10c827b049a 0x5c098811b0246 0x2c0a4800702ba) (w 0xe2003c0110002 0x1184032401183aa 0xb5c321867d00ea 0x2c03c81090022)))))) (q (q (q (q (w 0x4600080070012 0x1413782750d39 0xf14006802d02a6 0xb04304867d00ea) (w 0x314009801101e6 0x2c000807900ba 0x8fa002c0070012 0x36005810908b6)) (q (w 0x3cc1fc8b1108cd 0x1c0048005001a 0x1e4005805d018a 0x10ba002c2650002) (w 0x1e16086090daa 0x5f4004c15118b9 0x2f8401c400b84e2 0x9dc072800b01b6))) (q (q (w 0x99402e80c5000a 0x22005c00100f2 0x1a94340826f04ea 0x94c17180068013) (w 0x4ec004839b01e2 0x99402e80c50272 0x40c1d1400780f2 0x70c056805b07f2)) (q (w 0xb042ff800b000e 0x400281110026 0x472000c0050fc6 0x14a002c1070222) (w 0x1e00780018002 0x2004c2c50001 0x64000400b802a 0x3e3708000801b)))) (q (q (q (w 0x2c003800d00f9 0x4e2a580008023 0x408f822f00ed 0x11c2001c0090006) (w 0x12c0f6861501f6 0x188c03d806f00e6 0xb0409b85ff0c12 0x41c001876b0eb6)) (q (w 0x1d5c088875f0026 0xe0078001091a 0x4443af80af00a5 0x41c3b581370c46) (w 0xc3b385e10eae 0x1c005800d0002 0x152c063801a8007 0x44001875700d2))) (q (w 0x2400280070002 0x16 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577395 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1210 96),Z2239,Z3724⟩,⟨(R (R Z404 u71 71) u80 80),Z1455,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨Z650,Z1792,(R Z2805 u126 126),Z4012⟩,⟨Z962,(R u112 Z2045 112),Z3321,Z4108⟩⟩,⟨⟨(R u1 Z102 1),Z1235,Z2276,Z3801⟩,⟨Z460,(R u96 Z1529 96),(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z715,Z1854,(R (R Z2934 u59 59) u61 61),Z4032⟩,⟨Z1023,Z2083,Z3465,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1286,(R u62 Z2337 62),Z3854⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1668 1) 34),Z2680,Z3949⟩,⟨Z830,(R u34 Z1916 34),Z3071,Z4053⟩,⟨Z1074,(R u34 Z2122 34),Z3560,Z4155⟩⟩,⟨⟨(R Z298 u66 66),Z1381,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3882⟩,⟨(R Z590 u28 28),(R u98 (R Z1745 u66 66) 98),(R u125 Z2734 125),Z3990⟩,⟨(R u82 Z909 82),(R (R Z2005 u111 111) u119 119),(R u62 Z3194 62),Z4088⟩,⟨Z1130,(R Z2195 u59 59),Z3639,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1215,Z2253,Z3739⟩,⟨(R u1 Z421 1),(R Z1473 u61 61),(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨Z654,Z1799,(R Z2883 u55 55),Z4018⟩,⟨Z966,(R u112 Z2052 112),Z3333,Z4112⟩⟩,⟨⟨(R u65 Z129 65),Z1247,(R Z2297 u61 61),Z3809⟩,⟨Z492,(R u96 Z1540 96),(R (R Z2646 u119 119) u123 123),Z3934⟩,⟨(R Z721 u80 80),Z1872,(R u125 Z2955 125),Z4038⟩,⟨Z1039,Z2093,Z3496,Z4141⟩⟩,⟨⟨(R u65 Z227 65),(R u92 (R u82 Z1316 82) 92),(R u112 Z2357 112),Z3861⟩,⟨Z547,(R u98 (R u65 Z1694 65) 98),Z2692,Z3954⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R (R Z3096 u28 28) u59 59),Z4058⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3577,Z4160⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R u96 (R u92 Z1425 92) 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3886⟩,⟨(R u92 Z611 92),Z1763,(R Z2749 u119 119),Z3995⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u62 (R Z3200 u61 61) 62),Z4093⟩,⟨(R Z1151 u55 55),Z2205,Z3670,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1222 96),Z2257,Z3765⟩,⟨(R u65 Z440 65),(R Z1494 u95 95),Z2604,Z3918⟩,⟨(R Z667 u79 79),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z4023⟩,⟨(R u18 Z983 18),Z2060,Z3341,Z4118⟩⟩,⟨⟨Z159,Z1260,Z2307,Z3829⟩,⟨(R Z510 u66 66),(R u63 (R u15 Z1569 15) 63),Z2654,Z3938⟩,⟨(R u15 (R u7 Z735 7) 15),Z1882,Z2969,Z4043⟩,⟨Z1051,Z2102,Z3521,Z4145⟩⟩,⟨⟨(R Z244 u71 71),Z1341,(R Z2380 u126 126),Z3868⟩,⟨(R Z559 u79 79),(R u98 Z1731 98),Z2697,Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1944 98),(R u127 (R u125 Z3161 125) 127),Z4062⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3591,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u96 (R u92 Z1433 92) 96),Z2512,Z3899⟩,⟨(R u15 Z622 15),Z1777,(R u62 Z2761 62),Z4002⟩,⟨Z934,Z2021,(R u63 Z3246 63),Z4097⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3686,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1226 96),(R u112 Z2266 112),Z3787⟩,⟨(R u65 Z449 65),(R u62 Z1510 62),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z694,(R u98 Z1838 98),Z2912,Z4028⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2070,Z3451,Z4122⟩⟩,⟨⟨(R Z191 u66 66),Z1277,(R u125 Z2319 125),Z3835⟩,⟨Z520,(R u96 (R u92 Z1643 92) 96),Z2665,Z3944⟩,⟨(R u15 Z778 15),Z1903,Z2994,Z4047⟩,⟨Z1065,Z2115,Z3539,Z4149⟩⟩,⟨⟨Z287,(R (R Z1366 u28 28) u59 59),(R u63 Z2399 63),Z3876⟩,⟨(R Z564 u79 79),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3983⟩,⟨(R u82 Z902 82),Z1969,(R u127 (R u125 Z3165 125) 127),Z4081⟩,⟨(R u82 Z1119 82),Z2170,Z3613,(R u82 Z1119 82)⟩⟩,⟨⟨Z395,(R u96 (R u92 Z1439 92) 96),Z2539,Z3904⟩,⟨(R u15 Z632 15),Z1781,Z2782,Z4008⟩,⟨Z949,Z2041,(R u63 Z3269 63),Z4103⟩,⟨Z1186,Z2223,Z3718,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1211,Z2243,Z3733⟩,⟨(R Z405 u80 80),(R Z1469 u61 61),(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨Z651,Z1794,Z2859,Z4013⟩,⟨Z963,(R u112 Z2046 112),Z3325,Z4109⟩⟩,⟨⟨(R u65 Z116 65),Z1236,Z2277,Z3803⟩,⟨Z471,Z1532,(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨(R Z718 u80 80),Z1860,(R (R Z2935 u59 59) u61 61),Z4034⟩,⟨Z1025,Z2086,Z3467,Z4129⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R u62 Z2339 62),Z3858⟩,⟨(R u15 Z530 15),(R u34 (R u1 Z1669 1) 34),Z2681,Z3950⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R Z3092 u59 59),Z4054⟩,⟨Z1075,(R u34 Z2131 34),Z3572,Z4156⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1393 u95 95) u123 123),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3883⟩,⟨(R u92 Z599 92),Z1746,(R u125 Z2735 125),Z3992⟩,⟨(R u82 Z910 82),(R (R Z2006 u71 71) u111 111),(R u62 Z3196 62),Z4090⟩,⟨(R u7 Z1132 7),(R Z2196 u59 59),Z3641,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1216 96),(R u112 Z2254 112),Z3741⟩,⟨(R u1 Z423 1),(R u125 Z1480 125),(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨Z663,(R u34 Z1802 34),(R Z2884 u55 55),Z4020⟩,⟨Z967,(R u112 Z2054 112),Z3335,Z4114⟩⟩,⟨⟨(R u65 Z130 65),Z1248,(R Z2299 u61 61),Z3826⟩,⟨Z497,(R Z1551 u126 126),Z2647,Z3935⟩,⟨(R Z723 u80 80),Z1874,(R Z2962 u123 123),Z4039⟩,⟨Z1043,Z2094,Z3505,Z4142⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1325 82) 92),(R u112 Z2359 112),Z3862⟩,⟨Z548,(R u98 (R u65 Z1695 65) 98),Z2693,Z3955⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1938 98),(R u92 Z3113 92),Z4059⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3578,Z4162⟩⟩,⟨⟨(R u7 Z310 7),(R u96 (R u92 Z1426 92) 96),Z2488,Z3895⟩,⟨(R Z613 u80 80),Z1764,Z2753,Z3996⟩,⟨Z917,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u62 (R Z3201 u61 61) 62),Z4094⟩,⟨Z1156,Z2211,Z3680,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1223 96),Z2259,Z3773⟩,⟨(R u65 Z443 65),Z1500,(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨(R Z668 u79 79),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z4024⟩,⟨(R u82 Z997 82),Z2064,Z3432,Z4119⟩⟩,⟨⟨Z172,Z1267,(R u125 Z2308 125),Z3830⟩,⟨Z512,(R u63 Z1571 63),Z2655,Z3941⟩,⟨(R u15 (R u7 Z739 7) 15),Z1892,(R u62 Z2972 62),Z4044⟩,⟨Z1053,Z2103,Z3524,Z4146⟩⟩,⟨⟨Z249,Z1355,(R u63 Z2394 63),Z3873⟩,⟨(R Z560 u79 79),(R u98 Z1732 98),Z2699,Z3959⟩,⟨(R u18 Z890 18),(R u98 Z1948 98),(R u127 (R u125 Z3162 125) 127),Z4063⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3593,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R u92 Z1436 92),Z2525,Z3900⟩,⟨Z628,Z1778,(R u62 Z2762 62),Z4005⟩,⟨Z935,Z2027,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4098⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2220 u123 123),Z3697,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1227,(R u112 Z2267 112),Z3789⟩,⟨(R u65 Z450 65),(R u62 Z1519 62),Z2623,Z3924⟩,⟨Z695,(R u98 Z1839 98),Z2922,Z4029⟩,⟨(R u82 Z1009 82),Z2076,Z3458,Z4125⟩⟩,⟨⟨Z194,Z1282,(R Z2324 u111 111),Z3837⟩,⟨Z522,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2673,Z3945⟩,⟨(R u15 Z779 15),Z1905,Z2995,Z4048⟩,⟨Z1070,Z2116,Z3540,Z4150⟩⟩,⟨⟨Z288,(R Z1367 u59 59),(R u63 (R u15 Z2401 15) 63),Z3877⟩,⟨Z569,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3984⟩,⟨(R u82 Z903 82),(R u7 Z1971 7),(R u127 (R u125 Z3166 125) 127),Z4082⟩,⟨(R u82 Z1120 82),Z2172,Z3620,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R u92 Z1444 92),Z2541,Z3905⟩,⟨(R u15 Z633 15),Z1789,Z2783,Z4009⟩,⟨Z950,(R u112 Z2042 112),Z3317,Z4104⟩,⟨Z1189,Z2226,Z3719,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1212,(R u112 Z2250 112),Z3735⟩,⟨Z406,(R Z1470 u61 61),(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z652,Z1795,(R Z2880 u55 55),Z4014⟩,⟨Z964,Z2047,Z3327,Z4110⟩⟩,⟨⟨(R u65 Z118 65),Z1239,Z2281,Z3805⟩,⟨Z472,Z1534,(R Z2643 u119 119),Z3930⟩,⟨(R Z719 u80 80),Z1866,(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨Z1027,Z2089,Z3488,Z4130⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),(R u62 Z2349 62),Z3859⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1689 65) 98),Z2690,Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R (R Z3093 u28 28) u59 59),Z4055⟩,⟨Z1076,(R u34 Z2134 34),Z3574,Z4158⟩⟩,⟨⟨(R u7 Z307 7),(R u96 (R u92 Z1421 92) 96),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3884⟩,⟨(R u92 Z601 92),Z1751,(R u125 Z2743 125),Z3993⟩,⟨(R u82 Z912 82),(R (R Z2007 u71 71) u119 119),(R u62 (R Z3198 u61 61) 62),Z4091⟩,⟨(R u7 Z1135 7),Z2198,Z3644,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1217 96),(R u112 Z2255 112),Z3756⟩,⟨(R u1 Z424 1),(R u125 Z1482 125),Z2594,Z3915⟩,⟨Z664,(R u34 Z1811 34),Z2904,Z4021⟩,⟨(R u18 Z971 18),(R u112 Z2055 112),Z3337,Z4116⟩⟩,⟨⟨(R Z139 u71 71),Z1251,(R Z2300 u61 61),Z3827⟩,⟨Z498,(R u63 Z1566 63),Z2652,Z3936⟩,⟨(R u15 (R u7 Z726 7) 15),Z1880,Z2965,Z4040⟩,⟨Z1044,Z2096,Z3506,Z4143⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R u82 Z1328 82) 92),(R u112 Z2368 112),Z3864⟩,⟨Z554,(R u34 (R Z1729 u2 2) 34),Z2695,Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),(R u92 Z3117 92),Z4060⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3579,Z4163⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R u96 (R u92 Z1427 92) 96),Z2499,Z3896⟩,⟨Z618,Z1765,(R u62 Z2755 62),Z3997⟩,⟨Z922,Z2011,(R u63 Z3235 63),Z4095⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2217 u111 111) u123 123),Z3682,(R (R Z1176 u71 71) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1224,(R u112 Z2261 112),Z3774⟩,⟨(R u65 Z446 65),(R u62 Z1507 62),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z671,(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z4026⟩,⟨(R u92 (R u82 Z998 82) 92),Z2065,Z3434,Z4120⟩⟩,⟨⟨Z185,Z1273,(R u125 Z2310 125),Z3832⟩,⟨(R u15 Z518 15),(R u63 (R u15 Z1572 15) 63),Z2656,Z3942⟩,⟨(R u15 (R u7 Z742 7) 15),Z1893,(R u62 Z2977 62),Z4045⟩,⟨Z1063,Z2106,Z3536,Z4147⟩⟩,⟨⟨Z261,(R (R Z1363 u28 28) u59 59),(R u63 Z2396 63),Z3874⟩,⟨(R Z561 u79 79),(R u98 Z1735 98),Z2700,Z3981⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R u127 (R u125 Z3163 125) 127),Z4079⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),Z3595,(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R u96 (R u92 Z1437 92) 96),Z2537,Z3901⟩,⟨(R u15 Z630 15),Z1779,(R u62 Z2767 62),Z4006⟩,⟨Z938,(R u112 Z2039 112),(R u63 (R u62 Z3265 62) 63),Z4099⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3706,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1228 96),(R u112 Z2268 112),Z3791⟩,⟨(R u65 Z452 65),(R u96 Z1527 96),Z2630,Z3926⟩,⟨Z705,(R u98 Z1840 98),Z2932,Z4030⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2077,Z3462,Z4126⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1283,Z2329,Z3839⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1663 1) 34),Z2678,Z3947⟩,⟨(R u15 Z782 15),(R u34 Z1906 34),(R Z3016 u126 126),Z4051⟩,⟨Z1071,Z2117,Z3543,Z4153⟩⟩,⟨⟨Z293,(R u92 Z1370 92),(R u63 (R u15 Z2402 15) 63),Z3880⟩,⟨Z572,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3985⟩,⟨(R u82 Z906 82),(R Z1979 u55 55),(R (R u125 Z3175 125) u126 126),Z4083⟩,⟨(R u82 Z1121 82),(R Z2191 u59 59),Z3632,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1447,(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R u15 Z634 15),Z1790,Z2795,Z4010⟩,⟨Z960,Z2043,Z3318,Z4106⟩,⟨Z1192,Z2231,Z3721,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1213 96),Z2252,Z3737⟩,⟨(R u1 Z420 1),(R Z1471 u61 61),(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨Z653,Z1796,(R Z2881 u55 55),Z4017⟩,⟨Z965,(R u112 Z2051 112),Z3328,Z4111⟩⟩,⟨⟨(R u65 Z128 65),Z1242,Z2283,Z3806⟩,⟨Z486,(R u96 Z1538 96),(R (R Z2645 u119 119) u123 123),Z3933⟩,⟨(R Z720 u80 80),Z1867,(R u125 Z2944 125),Z4037⟩,⟨Z1038,Z2091,Z3495,Z4131⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R u112 Z2356 112),Z3860⟩,⟨Z542,(R u98 (R u65 Z1692 65) 98),Z2691,Z3953⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),(R (R Z3094 u28 28) u59 59),Z4057⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),Z3575,Z4159⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u92 Z1424 92),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3885⟩,⟨(R u92 Z607 92),Z1752,(R u125 Z2744 125),Z3994⟩,⟨(R u82 Z914 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u62 (R Z3199 u61 61) 62),Z4092⟩,⟨(R u7 Z1141 7),Z2200,Z3651,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1218,(R u112 Z2256 112),Z3763⟩,⟨(R u65 Z437 65),(R u125 Z1493 125),Z2598,Z3916⟩,⟨(R Z666 u79 79),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z4022⟩,⟨(R u18 Z974 18),(R u112 Z2057 112),Z3339,Z4117⟩⟩,⟨⟨Z146,Z1259,(R Z2302 u61 61),Z3828⟩,⟨(R Z509 u66 66),(R u63 Z1568 63),Z2653,Z3937⟩,⟨(R u15 (R u7 Z729 7) 15),Z1881,(R u62 Z2966 62),Z4042⟩,⟨Z1046,Z2097,Z3517,Z4144⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u82 Z1329 82) 92),(R u112 Z2370 112),Z3866⟩,⟨Z558,(R u98 Z1730 98),Z2696,Z3957⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),Z4061⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3589,Z4165⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),(R u96 (R u92 Z1432 92) 96),Z2511,Z3898⟩,⟨(R u15 Z621 15),Z1768,Z2756,Z3998⟩,⟨Z926,Z2014,(R u63 Z3236 63),Z4096⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z3684,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1225 96),(R u112 Z2262 112),Z3784⟩,⟨(R u65 Z447 65),(R u62 Z1509 62),(R (R Z2619 u55 55) u59 59),Z3922⟩,⟨Z681,(R u98 Z1837 98),(R Z2911 u128 128),Z4027⟩,⟨(R u82 Z1000 82),Z2067,Z3445,Z4121⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R u125 Z2312 125),Z3833⟩,⟨(R u15 Z519 15),(R u63 (R u15 Z1573 15) 63),Z2664,Z3943⟩,⟨(R u15 Z747 15),Z1894,(R u62 Z2978 62),Z4046⟩,⟨Z1064,Z2112,Z3538,Z4148⟩⟩,⟨⟨Z275,(R (R Z1364 u28 28) u59 59),(R u63 (R u15 Z2398 15) 63),Z3875⟩,⟨(R Z563 u79 79),(R u98 Z1736 98),Z2710,Z3982⟩,⟨(R u82 Z901 82),Z1958,(R u127 (R u125 Z3164 125) 127),Z4080⟩,⟨(R u82 Z1115 82),Z2166,Z3596,(R u82 Z1115 82)⟩⟩,⟨⟨Z392,(R u96 (R u92 Z1438 92) 96),Z2538,Z3902⟩,⟨(R u15 Z631 15),Z1780,(R u62 Z2768 62),Z4007⟩,⟨Z941,Z2040,(R u63 (R u62 Z3266 62) 63),Z4100⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3716,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1231,Z2273,Z3793⟩,⟨Z455,(R u96 Z1528 96),Z2636,Z3927⟩,⟨Z706,Z1852,(R (R Z2933 u59 59) u61 61),Z4031⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2080,Z3463,Z4127⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1285,(R u62 Z2335 62),Z3841⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1666 1) 34),Z2679,Z3948⟩,⟨Z788,(R u34 Z1910 34),(R Z3017 u126 126),Z4052⟩,⟨Z1072,(R u34 Z2119 34),Z3553,Z4154⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1375 92),(R u112 Z2472 112),Z3881⟩,⟨(R Z588 u28 28),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3986⟩,⟨(R u82 Z907 82),Z1985,(R u62 Z3188 62),Z4084⟩,⟨Z1129,(R Z2193 u59 59),Z3635,Z1129⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1453,(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨Z643,Z1791,(R Z2804 u126 126),Z4011⟩,⟨Z961,Z2044,Z3319,Z4107⟩,⟨Z1198,Z2233,Z3722,Z1198⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
