import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2108206 : Store4 := (node (node (node (node (node (lf 90119) (lf 100617260679318) (lf 139103322218709) (lf 3285391)) (node (lf 7674566190327676371080) (lf 1663171) (lf 15235375275) (lf 11678220316)) (node (lf 10478020865789331144716) (lf 14832738445) (lf 136905573990584) (lf 12214362166)) (node (lf 12416524425) (lf 999917878962077846) (lf 3309867) (lf 136354877866086))) (node (node (lf 2617368583) (lf 136901614297257) (lf 1013431976714764448) (lf 3449251)) (node (lf 14161436819) (lf 6912925767) (lf 7315726417) (lf 12214255646)) (node (lf 123705863938193) (lf 6510223377) (lf 139104664527069) (lf 15369453626)) (node (lf 96218744414351) (lf 123709622509781) (lf 3522881) (lf 96218744414351))) (node (node (lf 2885787659) (lf 103366643826858) (lf 1892455) (lf 11678122000)) (node (lf 100615582834835) (lf 14027399367) (lf 133605898215603) (lf 12215148598)) (node (lf 10773348927599370633250) (lf 8929188018558074372242) (lf 3350935) (lf 14362894422)) (node (lf 32439284441139) (lf 9150562459341049888920) (lf 3440975) (lf 32439284441139))) (node (node (lf 112160656171146) (lf 35738222010417) (lf 7047274537) (lf 10939990040)) (node (lf 1269787) (lf 1679437) (lf 1135041812513980628) (lf 16912769148)) (node (lf 127005338427527) (lf 14832803989) (lf 3408159) (lf 133055269191766)) (node (lf 4094074901) (lf 53332555767837) (lf 3473761) (lf 4094074901)))) (node (node (node (lf 1335431) (lf 66524816023607) (lf 9298167940976408625308) (lf 3457393)) (node (lf 1812111379) (lf 11953940565911115726914) (lf 129757540335786) (lf 10469531676)) (node (lf 8117414157133615939732) (lf 183623811153934) (lf 1024059) (lf 12214640694)) (node (lf 1400875) (lf 66526426882133) (lf 3359031) (lf 138555109113976))) (node (node (lf 13355786375) (lf 136902151184537) (lf 1859683) (lf 3187075)) (node (lf 116558702747794) (lf 127008023060679) (lf 202317387923504) (lf 1597470)) (node (lf 123708011454617) (lf 1728595) (lf 139104597410012) (lf 138550948364346)) (node (lf 1071953480082866318) (lf 136904298930391) (lf 3227973) (lf 1071953480082866318))) (node (node (lf 5033385995) (lf 1548349) (lf 1612345848116068390) (lf 9664225296)) (node (lf 118209782161559) (lf 14564335817) (lf 133605831098546) (lf 12886237248)) (node (lf 1368103) (lf 7852433491) (lf 3547567) (lf 15435874371)) (node (lf 63225610002451) (lf 14832787659) (lf 3277139) (lf 63225610002451))) (node (node (lf 2080497675) (lf 175926222979120) (lf 136904835915977) (lf 105563317338136)) (node (lf 32437673615379) (lf 6241787981) (lf 66528306077753) (lf 1425475)) (node (lf 1384489) (lf 48934106587159) (lf 3522847) (lf 126458870415456)) (node (lf 31339772796951) (lf 68725718556701) (lf 3162467) (lf 31339772796951)))) (node (node (node (lf 1597579) (lf 66524279119897) (lf 1843297) (lf 3359091)) (node (lf 10134659219) (lf 1745097) (lf 8389500973) (lf 10469810204)) (node (lf 157232243359766) (lf 6510223437) (lf 8389566573) (lf 136351656640566)) (node (lf 11745452171) (lf 53332287348761) (lf 3359035) (lf 11745452171))) (node (node (lf 11208417415) (lf 4094124083) (lf 827491) (lf 3391869)) (node (lf 47830836387863) (lf 963880284776317062) (lf 7852679251) (lf 1875998)) (node (lf 352291) (lf 12470512450370236071954) (lf 1958111) (lf 123158187999296)) (node (lf 4362477613) (lf 136904298930389) (lf 3162439) (lf 4362477613))) (node (node (lf 11476787339) (lf 68723839311901) (lf 1071984270166999238) (lf 15369109520)) (node (lf 963870385950048390) (lf 14564270217) (lf 68727597867093) (lf 14362632278)) (node (lf 10847144904496058220550) (lf 6241820693) (lf 3424537) (lf 16643981379)) (node (lf 133602945163411) (lf 14966939803) (lf 3473751) (lf 133602945163411))) (node (node (lf 79174434898054) (lf 106115489988768) (lf 1117020815994978472) (lf 123155503644696)) (node (lf 10537361547) (lf 100344827939109294114947084) (lf 1693419988130136120) (lf 1425509)) (node (lf 3288670217) (lf 1540279456911376406) (lf 3260709) (lf 15435874405)) (node (lf 1396146674501730326) (lf 15101305037) (lf 3359079) (lf 1396146674501730326)))) (node (node (node (lf 1105927) (lf 106115288719529) (lf 193520556802128) (lf 3342709)) (node (lf 12013723795) (lf 1026937276964864194) (lf 138554371768524) (lf 138548935098396)) (node (lf 88521223381137) (lf 6510223377) (lf 8389500989) (lf 13087752250)) (node (lf 4094042157) (lf 53332287332377) (lf 3408193) (lf 4094042157))) (node (node (lf 110511187370119) (lf 103916399648939) (lf 1876195) (lf 85771570872336)) (node (lf 47832446984211) (lf 5436416071) (lf 13651113095330339110962) (lf 16912449566)) (node (lf 1400995) (lf 16309215443) (lf 3227907) (lf 133053792796736)) (node (lf 97318524493969) (lf 123709622395033) (lf 3293515) (lf 97318524493969))) (node (node (lf 13624500363) (lf 139101174472861) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 7969822190145161576596) (lf 5167996939) (lf 136905641320661) (lf 16241279011)) (node (lf 100616656707719) (lf 16443416787) (lf 3277083) (lf 123159664394326)) (node (lf 1089971177395601554) (lf 120960373571738) (lf 3318163) (lf 1089971177395601554))) (node (node (lf 88520417992841) (lf 614467) (lf 15906660555) (lf 136349643374616)) (node (lf 837755303000948874) (lf 13758980237) (lf 136905641107641) (lf 16644423800)) (node (lf 15637749927) (lf 122609976631495) (lf 3211559) (lf 16644874360)) (node (lf 100617327796375) (lf 14832803997) (lf 3539303) (lf 100617327796375))))) (node (node (node (node (lf 9518817198302440800262) (lf 1515577) (lf 123709890928797) (lf 3375473)) (node (lf 7674638247921714299016) (lf 1728707) (lf 130857723248842) (lf 100066027552796)) (node (lf 10478164998020038606860) (lf 15906480269) (lf 1121530463204868280) (lf 13087719478)) (node (lf 15637881001) (lf 999917328870719638) (lf 3309875) (lf 138553901154406))) (node (node (lf 4764852231) (lf 136901614297241) (lf 1013431976714698912) (lf 3473785)) (node (lf 46732801187861) (lf 5839052807) (lf 202317388120144) (lf 12482723870)) (node (lf 123708011454621) (lf 123709085556881) (lf 139104664527037) (lf 126456320278586)) (node (lf 792729753094504590) (lf 136903762043093) (lf 3547567) (lf 792729753094504590))) (node (node (lf 1812062219) (lf 103366643826842) (lf 57731273252903) (lf 100065222246416)) (node (lf 118207768879251) (lf 14564270279) (lf 134156727894226) (lf 12482723875)) (node (lf 1384611) (lf 1744981) (lf 3449251) (lf 15033172035)) (node (lf 30240126951443) (lf 14967087315) (lf 3457359) (lf 30240126951443))) (node (node (lf 1171471) (lf 1441187618913452080) (lf 66527500754985) (lf 11678187544)) (node (lf 17044376608787) (lf 5436448843) (lf 1135043461982748884) (lf 12215238710)) (node (lf 127005875298439) (lf 16443416725) (lf 3440927) (lf 136353804124246)) (node (lf 7852236853) (lf 68725987057741) (lf 3490145) (lf 7852236853)))) (node (node (node (lf 1597575) (lf 66524279136281) (lf 1843423) (lf 3482023)) (node (lf 3422724115) (lf 1646787) (lf 130857051963562) (lf 13087506460)) (node (lf 8117414155484147122316) (lf 183623811121166) (lf 942139) (lf 15369420854)) (node (lf 1342096881098178570) (lf 48934106603545) (lf 3424567) (lf 1342096881098178570))) (node (node (lf 10134610055) (lf 136901614182553) (lf 13060808269526108487714) (lf 3219847)) (node (lf 1237015) (lf 118210990497927) (lf 202317119488048) (lf 14362001438)) (node (lf 123708011454609) (lf 63227757764691) (lf 139104597409980) (lf 12885450816)) (node (lf 1071953480082833550) (lf 136903762043081) (lf 3260741) (lf 1071953480082833550))) (node (node (lf 80396297311661228071944203) (lf 35738222026805) (lf 1612345298024710182) (lf 13087408144)) (node (lf 118209782145171) (lf 15638077641) (lf 2007157) (lf 1335363)) (node (lf 56628540153895) (lf 6241853525) (lf 3391755) (lf 15436636262)) (node (lf 92487031319405306755432466) (lf 14832787611) (lf 3342675) (lf 92487031319405306755432466))) (node (node (lf 2080497671) (lf 106115557171377) (lf 136904835915945) (lf 10201096216)) (node (lf 32437673615371) (lf 7315529805) (lf 66527500640313) (lf 1597614)) (node (lf 3825541159) (lf 48934106488855) (lf 3178789) (lf 133055940280416)) (node (lf 30239992635415) (lf 68725718491165) (lf 3228003) (lf 30239992635415)))) (node (node (node (lf 1335443) (lf 35737953443865) (lf 53332555800657) (lf 3178869)) (node (lf 10403094675) (lf 1876169) (lf 7315497005) (lf 126454307012636)) (node (lf 157232243359758) (lf 663629) (lf 8389566557) (lf 138550679928886)) (node (lf 12550758539) (lf 66526426882121) (lf 3391803) (lf 12550758539))) (node (node (lf 13355901063) (lf 4094124059) (lf 860261) (lf 3416479)) (node (lf 47832447000599) (lf 1035937878814244998) (lf 7852679219) (lf 15435874334)) (node (lf 417827) (lf 14430150867) (lf 1949918) (lf 12885729344)) (node (lf 4362477609) (lf 123709622493337) (lf 3211591) (lf 4362477609))) (node (node (lf 13624270987) (lf 106115557187741) (lf 1071984270166999206) (lf 126453501706256)) (node (lf 1253401) (lf 15638012041) (lf 68727597867061) (lf 15033720928)) (node (lf 100617059377319) (lf 7852433429) (lf 3490073) (lf 16644595832)) (node (lf 133603213598867) (lf 122060556353738) (lf 3490135) (lf 133603213598867))) (node (node (lf 95667109314694) (lf 106115221553312) (lf 16040960227) (lf 15369175064)) (node (lf 12550643867) (lf 14027432139) (lf 13872496542763149099064) (lf 1876142)) (node (lf 7046832169) (lf 1540278906820018198) (lf 3309861) (lf 15436914790)) (node (lf 1396146124410372118) (lf 16980386013) (lf 3424615) (lf 1396146124410372118)))) (node (node (node (lf 1006706695) (lf 106115288719513) (lf 193520556769360) (lf 3252619)) (node (lf 14161207443) (lf 1630279) (lf 1958119) (lf 286750)) (node (lf 106113677893785) (lf 663569) (lf 8389369917) (lf 117660227125306)) (node (lf 7315267629) (lf 66526963769417) (lf 3440961) (lf 7315267629))) (node (node (lf 92919001391241) (lf 103916399648923) (lf 1908965) (lf 9663922192)) (node (lf 30238650327047) (lf 5973352521) (lf 134706483716307) (lf 1425443)) (node (lf 1466531) (lf 14430134419) (lf 3260675) (lf 136352327729216)) (node (lf 106114751783057) (lf 136904298930329) (lf 3342667) (lf 106114751783057))) (node (node (lf 42334217674763) (lf 105565801365660) (lf 1908841) (lf 85772107743256)) (node (lf 7969822186296669536392) (lf 1486229663507824650) (lf 139104664576213) (lf 16241680498)) (node (lf 127005875314855) (lf 14832836821) (lf 3326235) (lf 14362124374)) (node (lf 1089973376418857106) (lf 122059885199514) (lf 3375457) (lf 1089973376418857106))) (node (node (lf 97317584773263) (lf 680003) (lf 15906660523) (lf 138548666662936)) (node (lf 1286173) (lf 14832771277) (lf 136904835801273) (lf 16912859260)) (node (lf 12416589993) (lf 999917878962176198) (lf 3227943) (lf 16912449637)) (node (lf 101167352135846) (lf 16980353229) (lf 3309929) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 35737953558581) (lf 139103322218701) (lf 3408241)) (node (lf 7674638256168252850312) (lf 1859779) (lf 130857723248810) (lf 102265050841116)) (node (lf 88521223397525) (lf 5033746447) (lf 136904768684216) (lf 117659958689846)) (node (lf 15637749897) (lf 1777753) (lf 3326259) (lf 136355683172466))) (node (node (lf 4765048839) (lf 106115288604825) (lf 1013431976446263456) (lf 3506553)) (node (lf 10182981059645284720658) (lf 6912794631) (lf 202317388120112) (lf 12885426206)) (node (lf 106113677861009) (lf 123709085524113) (lf 139104664395965) (lf 133053390143546)) (node (lf 1071953480082866342) (lf 119311441764505) (lf 3178821) (lf 1071953480082866342))) (node (node (lf 2885804043) (lf 103366643761306) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 100615582834823) (lf 15638012103) (lf 134156727894194) (lf 12483584058)) (node (lf 1876137) (lf 5973385299) (lf 3482023) (lf 15033983072)) (node (lf 32439284424723) (lf 14967087307) (lf 3490127) (lf 32439284424723))) (node (node (lf 1140973579) (lf 175926223011896) (lf 8121032745) (lf 100065759117336)) (node (lf 17044376608779) (lf 6241755211) (lf 2039929) (lf 12483674170)) (node (lf 6715398561535624495238) (lf 9003002018649834406036) (lf 3473695) (lf 138552827412566)) (node (lf 93091568025198314593337364) (lf 53332555702301) (lf 3514795) (lf 93091568025198314593337364)))) (node (node (node (lf 1204363) (lf 35737953542169) (lf 15101321431) (lf 3506545)) (node (lf 5570224147) (lf 1745091) (lf 1941613) (lf 117658213859356)) (node (lf 17044242358287) (lf 183623408467982) (lf 207816020082746) (lf 126456051843126)) (node (lf 102816082649227) (lf 53332287348809) (lf 3506487) (lf 102816082649227))) (node (node (lf 11208351879) (lf 1116998273120665752) (lf 16309346531) (lf 3309947)) (node (lf 17044108140563) (lf 127007083520135) (lf 1990771) (lf 15033171998)) (node (lf 1008911880453062808) (lf 47834460741651) (lf 139104597278908) (lf 13087801408)) (node (lf 1071952929991475342) (lf 119311441666201) (lf 3293509) (lf 1071952929991475342))) (node (node (lf 13624254603) (lf 35738222026797) (lf 131407143526567) (lf 117657408552976)) (node (lf 118209782145159) (lf 14027399305) (lf 68727597867123) (lf 1597603)) (node (lf 56628540137479) (lf 7852466261) (lf 3457297) (lf 16241279043)) (node (lf 102816619585683) (lf 14967005387) (lf 3359063) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 106115490054320) (lf 136904835670185) (lf 13087473688)) (node (lf 10404224881745549475850) (lf 7315628109) (lf 1693419988130267224) (lf 14362722390)) (node (lf 7046766631) (lf 1540279456911474758) (lf 3195173) (lf 136354475212896)) (node (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3309923) (lf 1396146674501828646)))) (node (node (node (lf 1597587) (lf 66524816023593) (lf 1585320401323098192) (lf 3277173)) (node (lf 12013707411) (lf 1745101) (lf 13429788191944442740780) (lf 133051376877596)) (node (lf 157232243326990) (lf 6510223433) (lf 8389566525) (lf 105565599039546)) (node (lf 837765199679471754) (lf 66526426882073) (lf 3350935) (lf 837765199679471754))) (node (node (lf 13356032135) (lf 3959840795) (lf 893029) (lf 3383707)) (node (lf 30238650327059) (lf 1035945575395639430) (lf 64329148424243) (lf 16241279006)) (node (lf 811043) (lf 133605092925651) (lf 3162371) (lf 15369502784)) (node (lf 4362477585) (lf 136903762026649) (lf 3162443) (lf 4362477585))) (node (node (lf 11476885643) (lf 139101174472891) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 10330573028832560988180) (lf 8560262142083443769480) (lf 112434676543674628493180980) (lf 15435874339)) (node (lf 96218610196615) (lf 14564368595) (lf 3522841) (lf 16912449603)) (node (lf 837769598262853778) (lf 122060556353690) (lf 3539287) (lf 837769598262853778))) (node (node (lf 1187857) (lf 1597507) (lf 16040960203) (lf 126454038577176)) (node (lf 12550627475) (lf 14832738507) (lf 1693419987324829752) (lf 15436464230)) (node (lf 11879653543) (lf 119311441748167) (lf 3326245) (lf 16241279077)) (node (lf 101717107957927) (lf 15101304989) (lf 3457383) (lf 101717107957927)))) (node (node (node (lf 4764803079) (lf 136902151184567) (lf 1585320401323098192) (lf 3375481)) (node (lf 12013756563) (lf 5839069255) (lf 1958063) (lf 1335326)) (node (lf 123705863938201) (lf 6510223437) (lf 68727329366109) (lf 123157785346106)) (node (lf 97318524510375) (lf 53332287234073) (lf 3473729) (lf 97318524510375))) (node (node (lf 1138699) (lf 103916399583387) (lf 1941733) (lf 9663963152)) (node (lf 47830836371463) (lf 5436416009) (lf 134706483716275) (lf 1425571)) (node (lf 1859747) (lf 133605092909203) (lf 3293443) (lf 138551351017536)) (node (lf 106114751733905) (lf 136903761928345) (lf 3391821) (lf 106114751733905))) (node (node (lf 42334217805837) (lf 138551150198940) (lf 8121032807) (lf 10200793112)) (node (lf 7969822190145161576584) (lf 1679563) (lf 139104933028053) (lf 16644333688)) (node (lf 100617059360903) (lf 16443449557) (lf 3391773) (lf 15369683030)) (node (lf 7852171315) (lf 1810525) (lf 3408225) (lf 7852171315))) (node (node (lf 114910844559503) (lf 811075) (lf 15906463915) (lf 10469228572)) (node (lf 33537051025429) (lf 15906513101) (lf 136905574121688) (lf 102266795671606)) (node (lf 11879653513) (lf 8191327264458147414166) (lf 3309863) (lf 16913309820)) (node (lf 101167352135830) (lf 14832738461) (lf 3244397) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 35737953558553) (lf 139103322218653) (lf 3441009)) (node (lf 1204243) (lf 696397) (lf 130857723052202) (lf 105563585773596)) (node (lf 121508719730837) (lf 183623811153990) (lf 1024115) (lf 123157516910646)) (node (lf 8560118009301034123400) (lf 53332287348821) (lf 3424565) (lf 138554706460786))) (node (node (lf 9597689991) (lf 136902151184553) (lf 1013430876934635680) (lf 3539321)) (node (lf 86321931657363) (lf 98531217821732469624815622) (lf 1657384043480219696) (lf 548894)) (node (lf 123705863905425) (lf 114912656949392) (lf 139104127525053) (lf 136351925076026)) (node (lf 8781442908838841073806) (lf 123709622509769) (lf 3195205) (lf 8781442908838841073806))) (node (node (lf 5033287691) (lf 102816283967642) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 118207768879239) (lf 13490512009) (lf 134156727763122) (lf 12885426211)) (node (lf 15302197410) (lf 6241820755) (lf 3514795) (lf 1876163)) (node (lf 63225878470707) (lf 14967087259) (lf 3539279) (lf 63225878470707))) (node (node (lf 2080514063) (lf 175926223011888) (lf 108807751456828358694338600) (lf 102264782405656)) (node (lf 32437673631771) (lf 7315497035) (lf 66528306077785) (lf 12886327360)) (node (lf 8486322021408760414342) (lf 1761367) (lf 3490079) (lf 15369764960)) (node (lf 1499191) (lf 68725987057693) (lf 3539297) (lf 1499191)))) (node (node (node (lf 1335435) (lf 66524816023605) (lf 1827031) (lf 3539313)) (node (lf 5570256915) (lf 1679561) (lf 8389501005) (lf 123155772080156)) (node (lf 1288046537603203086) (lf 1712209) (lf 2072701) (lf 133053121708086)) (node (lf 12550791339) (lf 66526963769431) (lf 3522871) (lf 12550791339))) (node (node (lf 13355835527) (lf 1531963) (lf 8929260084949279064226) (lf 3375485)) (node (lf 30238650343447) (lf 127008023044231) (lf 7852679267) (lf 827422)) (node (lf 319523) (lf 63227757748243) (lf 139104060407996) (lf 117660629778496)) (node (lf 1450033) (lf 136903762043033) (lf 3342661) (lf 1450033))) (node (node (lf 10403045515) (lf 35738222026781) (lf 127008828350631) (lf 123154966773776)) (node (lf 963853893275631750) (lf 15638143177) (lf 66528306159669) (lf 14362001443)) (node (lf 10846928731713944436742) (lf 7852499029) (lf 3178773) (lf 16241942642)) (node (lf 133603213631667) (lf 14967005339) (lf 3424599) (lf 133603213631667))) (node (node (lf 96216999387271) (lf 106115490054304) (lf 1049465172316979368) (lf 117657945423896)) (node (lf 10537361555) (lf 6241755149) (lf 1693419988130267192) (lf 15033811040)) (node (lf 3825606697) (lf 1540279456911474710) (lf 3227941) (lf 138553498501216)) (node (lf 1396146674501828630) (lf 15101305045) (lf 3342691) (lf 1396146674501828630)))) (node (node (node (lf 873787397950750854) (lf 66524816023577) (lf 193520556802136) (lf 3309941)) (node (lf 10403111059) (lf 1876181) (lf 16980484301) (lf 136349911810076)) (node (lf 1288046537603203086) (lf 794705) (lf 8389501021) (lf 12482797626)) (node (lf 3020251149) (lf 66526963769429) (lf 3375425) (lf 3020251149))) (node (node (lf 92919001325703) (lf 11584825526706189451290) (lf 958565) (lf 83572547584016)) (node (lf 47830836371475) (lf 1646665) (lf 7718199347) (lf 16643981342)) (node (lf 1368227) (lf 16309199059) (lf 3187075) (lf 126456722931776)) (node (lf 106114751783081) (lf 136904298930377) (lf 3244363) (lf 106114751783081))) (node (node (lf 13624369291) (lf 139100906021021) (lf 1071984270166769830) (lf 136349106503696)) (node (lf 10330573028832560988168) (lf 1663051) (lf 139104933028083) (lf 15436374118)) (node (lf 127005338443943) (lf 14832804051) (lf 3244315) (lf 16913031292)) (node (lf 1089973376620322978) (lf 122060556288154) (lf 3244381) (lf 1089973376620322978))) (node (node (lf 10035389090457605750796) (lf 581699) (lf 16040960171) (lf 133051108442136)) (node (lf 12550627467) (lf 15906480331) (lf 136905641238745) (lf 16241770610)) (node (lf 12416524455) (lf 119311441649815) (lf 3162407) (lf 16242221170)) (node (lf 101717107957911) (lf 16980353237) (lf 3506535) (lf 101717107957911)))) (node (node (node (lf 1543626759) (lf 101717107875993) (lf 1013431976714764496) (lf 3424633)) (node (lf 14161240211) (lf 6912811079) (lf 16040911023) (lf 1425438)) (node (lf 106113677893777) (lf 6510223433) (lf 14020088509751603462204) (lf 12483076154)) (node (lf 97318524477583) (lf 66526963769369) (lf 3506497) (lf 97318524477583))) (node (node (lf 1812045835) (lf 102816351084699) (lf 2007269) (lf 10939924496)) (node (lf 47832447049751) (lf 7047159881) (lf 134706483585203) (lf 12214255651)) (node (lf 434221) (lf 16309182611) (lf 3326211) (lf 14362001475)) (node (lf 1466419) (lf 8265118743802991411352) (lf 3359055) (lf 1466419))) (node (node (lf 112159850864778) (lf 138551351550108) (lf 7047274569) (lf 10200834072)) (node (lf 7969822190145161560200) (lf 1663115) (lf 1117027414004498644) (lf 16912449571)) (node (lf 127005875364007) (lf 16443482325) (lf 3359007) (lf 126458199326806)) (node (lf 7852204085) (lf 68725987057749) (lf 3440993) (lf 7852204085))) (node (node (lf 6493974569610265067656) (lf 1630403) (lf 16040878283) (lf 10469269532)) (node (lf 51131384569883) (lf 15906611405) (lf 136905574121656) (lf 105565330604086)) (node (lf 15637815465) (lf 999917878962176150) (lf 3326247) (lf 133056342933606)) (node (lf 101167352037526) (lf 16980353181) (lf 3342701) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12523c5c33906f5 0x6d43734435886a 0xc5c183478d8c82 0x1e4616482988f1f) (w 0x12aa3c9c1b50cad 0x18d42f847958f1a 0x157e31a855e8f2f 0x11743b647998b2e)) (q (w 0x15242d0479b8ed2 0x9a42a3859e8b43 0x384121479d8ace 0x1e86310861e8f3f) (w 0x188430347a38b36 0x189a3d2c61f0c0f 0x1e9e2b484f10a92 0xa623d4c42d08a1))) (q (q (w 0x18842ef47ab875a 0x106c3d7c61f0f5b 0x13b23d9c4f10f63 0x157c2ed47b588ba) (w 0x1ee631a861c8f6f 0x187e2a1861f09e1 0x18723ddc6350bb5 0x1ed422287bd8f2e)) (q (w 0x18d42c847bf88ba 0x1f062a285f48b23 0x11c23e1c7b90b11 0xbcc3c847c582f2) (w 0x1e4631a860285e7 0x106a3e3c7af09e1 0x15242b447c98bb6 0x15a630d85fc8a93)))) (q (q (q (w 0x16a22fec4950ade 0x125614484950ad2 0x7fa2b4c18f0359 0x9123e5c0c502ba) (w 0x63c35147cd81c2 0x3040fe47cf8d3e 0xa0414284828fa3 0x1f5606383808fa7)) (q (w 0x12aa3cac45d0f29 0x180c134841b09d6 0x5a275c5970bb6 0x7b23ebc13b03a6) (w 0xb241c047d98412 0x1e442f847db8582 0x1e7e124879e8fbb 0x1cf23efc0af0229))) (q (q (w 0x114a3f0c73107e6 0x1e6408a47e382be 0x5a3f3c2670fcb 0x178a3f4c7410da2) (w 0x1fb62cf87eb8bca 0x17123f7c60b0b85 0x150c2c545c58bca 0x162e3db84188a87)) (q (w 0x5a2c9c6330b25 0x5a3f8c6e10eae 0x5a364c72d0d92 0x5a369c6d30e8a) (w 0xa62362c7190d8a 0x51a200c4050802 0xe943d54405844a 0x1eae0af81a4874b))))) (q (q (q (q (w 0x1fce140828307a5 0x7c23fac6350b11 0x1e8c27847f78f86 0x1fe63fa85968f47) (w 0x7c43fdc5470b19 0x10fc29447fd8ace 0x18842e747ff887a 0xdc4401c5631003)) (q (w 0x201e31a85cc900b 0x202e1b888098c3a 0x7ca406c5430ac5 0x5a407c5670ff6) (w 0x1702360c7030d82 0x8243b148119002 0x802409c72f0e0a 0xfec14c481582be))) (q (q (w 0x1c141c78710902f 0x201c2ed48198e0e 0x18c631986309037 0x51a2a3c5470acd) (w 0x8243b6456782f2 0x101240ec7070e62 0x207e12a877d0dc2 0x1b463ae86d1028d)) (q (w 0x902410c5a50511 0x14aa411c1390276 0x1014412c43d087e 0x1b840a344059046) (w 0x89420286e18efa 0x5042a08574880b 0x15d602781ac8a83 0x1402411c5cd06e1)))) (q (q (q (w 0x10fc2b3482789ae 0x159e09b85010a0a 0x90a414c43f0989 0x63c0d2482b84aa) (w 0x9fc1418382905b 0x20c60c78486905f 0x13122fec5fd0281 0x10b4242483389ae)) (q (w 0x20de31a85be906b 0x20ee18588398bb6 0xc2c41ec7ef0ac9 0x21063e085d0907f) (w 0x41e1b081070151 0xd8634f883f0229 0x1bb441fc8050229 0x24408348438d3e))) (q (q (w 0x41e31085c08123 0x21160af849f08ad 0x1a8a423c15f0359 0x141c28486b5039e) (w 0x93c39248498d72 0x94437d484b8d2a 0xa1422c484d8d02 0x1e7408a484f84fe)) (q (w 0x6342ba824490a3 0x1bac00b45758a62 0x10fc26148538d7a 0x6340d448558872) (w 0x1acc073869290af 0x10fc27f46938e46 0x7340fe48598876 0x1514304485b8182)))))) (q (q (q (q (q (w 0x1bb41c786f890bb 0x184631a861090bf 0x14d220ec7af0839 0xc2b588618c52) (w 0x116c27748638282 0x219e1cf84f090cb 0x14d629b85350005 0x14de0f887c309e9)) (q (w 0x1f0e10382090cf1 0x1b8c434c2090dcd 0x21b610584f090d7 0x1074433c20b10cd) (w 0x10e4217441d873e 0x15c245442f827a 0x14c245486f80aa 0x117427a487180a2))) (q (q (w 0x1e463c885be90e7 0x14a22a2c5450b39 0x151430448758996 0x132c124852c8a8b) (w 0x21de10486a48c13 0xf4c40bc3f7102d 0x1fe63fc81ee90f3 0x30c1be487b84ca)) (q (w 0x91243ec015074a 0x132c296487f8796 0x220e07a83d49103 0xd02442c1750351) (w 0x6e4041488786b2 0x16d631485b49113 0x180a445c2550a59 0x82c39d488d900e)))) (q (q (q (w 0x224619c83da911f 0xa62449c6210be5 0x1fdc277489587e2 0xc401a83828fef) (w 0x22661ad8298912f 0xa623dcc7b90b7d 0xa62168c35d05a2 0xa6244dc3a1074e)) (q (w 0xfbc44a489d876e 0x22861ca84f0913f 0x13f4280818308dd 0x22960bf85049147) (w 0x5a453c2df07b5 0x7ba330c66d0cc2 0x21842d248a98a86 0x138a430c2890006))) (q (q (w 0x50c00b48ab8a4a 0x22b621484c48287 0x91a457c1cf0401 0xb2421048b1839e) (w 0xd7429448b38846 0x22de16182b0916b 0x183245cc3210835 0xce41bf48bb8bca)) (q (w 0xfec16e83d6917b 0x1f561d287d4917f 0xf54460c35f0985 0xe4420b48c3866e) (w 0x231e1f9852c918b 0x232627e81830a01 0xdba41ac49b1069 0x105a465c1111006))))) (q (q (q (q (w 0x3841ee81110f6e 0xce4207889107a6 0xf6c17a83d4919b 0x23460588110919f) (w 0x130a469c1cf0991 0x203408a48d5885a 0x94413248d783de 0x1e8e3d1826484a3)) (q (w 0x107c2108121064d 0x13b246cc2950522 0x1144261845b0996 0x237640d841a91b7) (w 0xecc14c48df86e2 0xec444e48e18772 0x238e3db841a913b 0x19c18c88e58226))) (q (q (w 0x23a6073811091cf 0x11741cf87b109e9 0x2c41c888048f63 0x22140d648eb91a2) (w 0x23b63c68268910b 0x178a477c4970905 0x73c26248bb9176 0x117c18f84a291e3)) (q (w 0x23ce18b841888bf 0x23d628383390ded 0x14c447bc2df0915 0x64c0ea48f9885a) (w 0x1af421688f90992 0x20e418348fb801a 0x1fec2e948fd8836 0x20f408a47fb83de)))) (q (q (q (w 0x2406124824491ff 0x444406c80d03dd 0x241646481469207 0x116c27f820303dd) (w 0x17942c685f7088a 0x1b8c483c3710ba6 0x2cc3314909837e 0x1bb41508909076a)) (q (w 0x10a448283850746 0x1af426c84c3098e 0x242637a86e30de6 0x1eb62e787ad082d) (w 0xa8442f80bf06e2 0x1bb4377869f07ba 0x2424207840b07b2 0x242637188fb0dea))) (q (q (w 0x242e1b788030229 0x2412486c8e30221 0x128a487c4d90746 0x2cc4834911862e) (w 0x24141c283b50cc6 0x1af426c84c7037e 0x241e37186f50de6 0x2fc489c8050221)) (q (w 0x217c070869f122b 0x102c37749178dda 0xa8448389171233 0x10a4371840f0dda) (w 0x14c448480550916 0x22c247dc8fb0dea 0x136c24c49078326 0x1bcc484c42d0986))))))) (q (q (q (q (q (q (w 0xc5420d4917852a 0x247628486fa9237 0x1b9448fc3d907ee 0x248e47d89071243) (w 0x1bbc33188eb0d3d 0x1364482889d076a 0xa5437586f30d7a 0x245c37a82a101c2)) (q (w 0x11140b6814e924b 0x174c2f285f70896 0x15f42e5833106da 0x14f429f85d90b2a) (w 0x1ba405e80b70006 0xf434f89130d76 0x217c37682a101c2 0x79c1a184ad1232))) (q (q (w 0x14c402a848b0852 0x248c49289170dea 0xb7c47d840f0dda 0x132423d8246807b) (w 0x5b637589210fae 0x3d41a1c5090dc9 0x27426384db0df6 0x1bac01e801702da)) (q (w 0x1f5c1a1416d8d7a 0x130c26d86fb0992 0xf40b686eb08f2 0x5b631a8822807b) (w 0xf6434f80e111d5 0x198c37682a10dde 0x241444e83b506b6 0x1bcc35e84d9121e)))) (q (q (q (w 0x208e37a82950dd6 0x23ee0ac821f03fd 0x51a482c0830c81 0xa22487c8af02b2) (w 0x86412f45af8b5e 0x136c0fd80f3028e 0x131c0188241048e 0x234c0e7890f08f6)) (q (w 0x245e26d891c921f 0x198c06288fb028d 0x1af448f80e111d6 0x243c372869f0de6) (w 0xa8437986bd0dc6 0x384088490f8dda 0x24861ee8416923f 0x158c490891f07b1))) (q (q (w 0x173c31a86210bb6 0x1a7c05f83710b9a 0x1bb4150885f121e 0xf4411840f1232) (w 0x245c37248238dea 0x1a02487c4c311a6 0x147c43583e704a6 0x18d430e862f09e2)) (q (w 0x9141b882490b9a 0x243c37181d5017e 0x1bbc34f82a110be 0x103c20583d10dda) (w 0x136426d86f90df6 0x11f426184c90996 0x1af437a882308f2 0xf601e8007091a))))) (q (q (q (q (w 0x2422317c03508a5 0xf6379803d052a 0x13d2411c2170dcd 0x1bd422e84450f7a) (w 0x16263dd85888f7b 0x1eee05781ef082e 0x130c239c4730a65 0x243e05988de9213)) (q (w 0x1f7625187dd0889 0x174a48bc45d062e 0x64c3eb45d38bca 0x248e09383269243) (w 0x1092492c41f0842 0x340ca4927824e 0xacc1bd492983aa 0x1ede3db81109257))) (q (q (w 0x128a496c4750a65 0x168c2c747a58f4a 0xdec019837e8b1f 0xf4c1af8908925f) (w 0xf601e892d007a 0x24261b8860b0ba1 0x24c625188bb0829 0x8fc0ca4933862e)) (q (w 0x1e3c3c884a2926b 0x163c0f94937862e 0x24ae497892a9273 0x228a49dc2210a09) (w 0x24242fa493d8752 0x159c055844b070a 0x8840fd81fd0292 0x15449a4909828e)))) (q (q (q (w 0x24fe264848b126b 0x24324a0c0f30d01 0xd0a4a1c0e1017e 0xe144a186e3039e) (w 0x1bbc37984bd1146 0x1f724a2c6ed0d3e 0x8ac28287dd88b6 0x250c1c283910cc6)) (q (w 0x251448481470dc6 0x24fc21489170df2 0x1bbc34f82a1062e 0x14c4207840b0dda) (w 0x123435e83d307b2 0x125c37d82ff05ee 0x1bac01e82990dea 0x2484494493f8de6))) (q (q (w 0x1144229803502b6 0x122c0a384e308d6 0x10b424d84c30992 0xa6417b8497127e) (w 0x1bac37986bd007a 0x24a61ac88a2807b 0xa84251888d06d9 0x1be442f845d062e)) (q (w 0x24fe150836c911b 0x250e18b88dd06d9 0x17b4282842b0fb9 0x16b40a385d90456) (w 0xe441c386630512 0x250c1c28945871a 0x1aec37483170542 0x12b437986f10d7a)))))) (q (q (q (q (q (w 0x1bd401e8329091a 0x1bac19b829905c2 0xf419c86ed0de6 0x2fc08849478dde) (w 0x1bb44a3888c9293 0xca424686ef0672 0x107a4a3c6f5007a 0xea414c82ff05fa)) (q (w 0x234434f494b866a 0x253e1eb80e1129b 0x198c2e786210ac6 0x107c1c283bb06da) (w 0x1bb419482ff05fa 0x2274494495188ea 0xa844a849298532 0x252c49485330dda))) (q (q (w 0x1bcc375803d128e 0x23d437d494b8dea 0xc6c30384a692a3 0xdb4320878d0b9e) (w 0xf041508129024e 0x107c1c289510dda 0xf4194848d0846 0x125c14a86f908ba)) (q (w 0x198a1e0c2fd05fe 0x18a42d244a7824e 0x251a2d2c2890bd2 0xf0637a894b0782) (w 0xf04303c3370531 0xf0601e86eb0de6 0xcd414c849712a1 0x251e01e86eb0de6)))) (q (q (q (w 0x250c1c2894510bd 0x1ba417083170542 0x1bcc37886bd0d76 0xf4194848d095a) (w 0x25164a386ed0dea 0xd541ac88a31119 0x251c37689450532 0xca424686eb0de6)) (q (w 0x1112446c6f5007a 0x5ec0ff494588ba 0xf044468918928f 0x116401982008783) (w 0x114c0bb8504911b 0x56c229491988d6 0xc5c20a494b88d6 0x122c49a83d692a3))) (q (q (w 0xcdc14c82f705fe 0x14ca49ac49b085a 0x25561e089538936 0xe1c2d4c5a90511) (w 0x51a4abc61b071a 0x250c14d845108d6 0xf0424d842d0652 0x250e35e86f3007a)) (q (w 0x250c1c28919028d 0xce420586ed0dde 0xf437986bd12aa 0x250e1e0849b085a) (w 0x114422980350561 0x11443e2845892b3 0x256e22d84a28f8b 0x18d43018959062e))))) (q (q (q (q (w 0x1bb442f836d0b9a 0x1234375895506f2 0x1f1414d803d0652 0xf04216849b1286) (w 0x138c26243798de6 0x102c14c8935092e 0x250c1bc86ef066e 0xf437586f30d7a)) (q (w 0x99201ec3c1085a 0x135c2944379909a 0x1a7c05588cc8783 0x24ac1c282b30706) (w 0x94437349358dd6 0x2bc45786e29287 0x1b9434f88cd0156 0xe1449a8509112e))) (q (q (w 0xebc33186eb1256 0x205c37d86eb1256 0x1bac14c82dd07a6 0xea449548cd8de6) (w 0x103c37588cd0dde 0x2fc2c5891e919b 0xf4c1ee83170d3e 0x1bac14c88cf05ba)) (q (w 0x24d637186ed0de6 0x255616e83f107a5 0xa6449a895d8dde 0x24d646686f30dd6) (w 0x1bec4afc8170781 0x258e0bc846e92c3 0x3140fe49658a0a 0x1a7c47586630446)))) (q (q (q (w 0x3dc07a81cf002e 0x1bb435e85090dca 0x1bac14c88cf01c2 0x233437682a10de6) (w 0x1a7a475c9350dea 0x23ac4ae493580ce 0x258437986eb0532 0x23ae01e86f30dd6)) (q (w 0x25761b880b10cc5 0x259e1b8881b0829 0x17c431a85db0831 0x8ac282845b088a) (w 0xe141c88663028e 0x1bd437986bd12ce 0xf9c4a083d892d3 0x1424372896907ba))) (q (q (w 0x1bd41508317017e 0xd0c0e789089283 0x10a415089410dc6 0xb7437784830d3e) (w 0x1bac14c86bd0816 0xf446686ed0de6 0x258447585310dea 0xd0e37986eb007a)) (q (w 0xa7c2d6c5ad0511 0x10a42b984450bb2 0x134c0b784c30282 0x13d425584cb09a2) (w 0x18942fb860d0f6a 0x105424885e30bca 0x134e18b845d1262 0x134c1ee82dd07a5)))))))) (q (q (q (q (q (q (q (w 0x1ba4377892b070a 0xb8437a86f10d76 0x1be437986eb0532 0x85c33145e38686) (w 0x138e27184c2919b 0x1bac14c89550bc5 0x217c26945e38de6 0xf4c1ee83f10dde)) (q (w 0x1aec37485e305ba 0xa6417086f50de2 0xd0c37c86f30dd6 0x10541ee85288bc7) (w 0x17c426586350bb6 0x1bd422e84450f7e 0xf7443a48eb862e 0x176c30e84150f6a))) (q (q (w 0x242610b826490eb 0x178c37d82dd10f1 0x178e37986eb0532 0xe5c24ac19b0929) (w 0x21d425184ab0736 0x117437886e90c06 0x1ebc27648758df6 0xf74265841510f3)) (q (w 0x10524a0c52f0a56 0x18d42ed88750a3a 0x111448b87bf0be2 0x217c21482a1062e) (w 0x102c16e86ef0906 0x178c298840f0dda 0xf41a186f908ba 0x1bac14c82e10dea)))) (q (q (q (w 0x30c33143438de6 0x178e1c2839f06fe 0xc2443ac8390831 0x44a4b0c31900ce) (w 0x170e2e1860b0aca 0x106a4b4c0670616 0xd6c1e9483b9076 0x1bcc299847f1146)) (q (w 0x25ae1a184d90986 0x198c4b6c0b111bd 0x228c18b8385076a 0x25be37a82a10de6) (w 0x1a7a4b8c0bf03dd 0x102c37686ef12de 0xd0c26c896b081e 0x1e3c3dc87b492d7))) (q (q (w 0x1bb442f82a10f73 0x1bac1e982d71256 0x132c37a896b0df2 0x25be1a1835f06ba) (w 0x13b24b9c6eb1255 0x11741ca80b11016 0x2494331869f0542 0x25bc37789730dda)) (q (w 0x1bd44b586f9052a 0xd0c1af835d0996 0x249624789309017 0xd6c261847f07a5) (w 0x25be40583430a66 0xfbc377885f12a1 0x18d42ed83d307ba 0x117415084450be2))))) (q (q (q (q (w 0x1bac23f892b0dda 0x25ac37c83430dea 0x25bc40584c30852 0x25461fb85289017) (w 0x1bd2405c80b0a65 0xc5c492496f928a 0x1efa269c45d09a6 0xa8426989170a3a)) (q (w 0x1e3c08385f289a7 0x23ac37d410792de 0x1bc435d86e909a6 0x1bd415084c30852) (w 0x17ce29486fa8a3b 0x102c377885f0a39 0x25ac40586ed0df2 0xb5c241451d807a))) (q (q (w 0xa8426987b90852 0x1bd437886bb0dd2 0x102c377885f0a62 0x147426584db0df6) (w 0xd0c37c880b0dda 0x202c207896b007a 0x134e20085288687 0x65228ec2a10f1d)) (q (w 0x102c29947b98472 0x202e16e82988f7f 0x23ae1a1849b0f7d 0x256442f845b09d9) (w 0x5a48bc6f90dd6 0x103c1bf892f0132 0x16fc31a861d122e 0xb5c37586bd0f1e)))) (q (q (q (w 0x16437987c50536 0x132c377835d09b2 0x120c41a84c90986 0xd0c24d803d085a) (w 0x1bcc375880b11d6 0x126c01e842d0906 0x16fe19b83438686 0x1af637986eb112a)) (q (w 0xc8c41ac1290f29 0x107c2108663061e 0x17441b68385072a 0x17d431a860b0c06) (w 0x1bb4150896f0be2 0x16fc14c86bd0672 0x10a429886f50652 0x16fe37986eb0686))) (q (q (w 0x18842b183f1129d 0x198c150836d0b9e 0x24a41c283bb0dda 0x16fc37c88a3127a) (w 0x1bac37984bb08fe 0x14c437a83430652 0x17c6404836c8b7f 0x1e8a2fac0e1048d)) (q (w 0x19c08946bd842e 0x245e14d830a91d7 0x8fc269891d0dc9 0x134e37586f3097e) (w 0xc8c32089690d3d 0x1bd4150841f061e 0x198a48ec0e107e2 0x1ed437c83bb129a)))))) (q (q (q (q (q (w 0x18d4310861d0ac6 0xe141b685cd0b9e 0x134c26284cb123a 0xfc424483d701c2) (w 0x1bb414c82a105ba 0x1bac3798339066e 0x1bd41a18329007a 0x10ba269c5bf0a62)) (q (w 0x254054442f850a 0x76e09d81da8b7f 0x137a0b2c13702c9 0x10fc27044df887e) (w 0xad613f82b489c3 0x762158c27f0561 0x4e40ca41d98276 0xd061418340832b))) (q (q (w 0xaca0b3c13702cd 0x4ec0eb42b384fe 0x75609d81d483af 0x11ba179c28105e5) (w 0x10ec238446f8876 0x126621e849888e3 0xb422e6c40f1121 0xa0c44342d1887e)) (q (w 0x18d613f88b68b9f 0x1ee2443c35f1155 0x4c40c547b98276 0x62e21b84d48263) (w 0xb6a153c277054d 0x10cc23342db84f2 0x4ce09981ca8867 0xcc20a7c12f029d)))) (q (q (q (w 0x4bc0a841cb84f6 0x4d609a842a825f 0x10120a8c0c511f5 0x100c46c4331903e) (w 0x10161c8890e8807 0xa215c53d0005 0x14e400144378a7e 0xe29d800288cf)) (q (w 0x502025c54b0095 0x15b40a044d58ad6 0x14ee2b781408a73 0x50229ec5710281) (w 0x161c0f241418ae6 0x14fe2d3828883cb 0xbc2144c5ab0511 0x18b428642f18b7a))) (q (q (w 0x152e319855c8a1b 0xbc2025c6330095 0x18842a842f18c66 0x79631081e48aa3) (w 0x154a2a6c60b0a99 0x168c2aa45538bca 0x157631485e88aab 0x15da2b5c6290b61)) (q (w 0x18ac29c456d8c52 0x14fe315853e8a73 0x15ea2b7c61b0bd5 0x186c23345718c36) (w 0x14ee30d853a88cf 0xa2b9c61b0b51 0x180429e40038c02 0xa2630082888a7b))))) (q (q (q (q (w 0x10aa2bbc5d90b71 0x17642d6442b8bb2 0x156e2ca855a8af7 0x16122bfc5950afd) (w 0x165421b45858b2a 0x4de09b8016886f 0x5a09ec13d002d 0x4ec00b41398272)) (q (w 0x161e36580168277 0x5a2cac69d002d 0x1b6c00b45a38dae 0x16a636e80168b4f) (w 0x51a00bc63f002d 0x3c0a340098012 0x4e0098146801f 0x4d20a3c6cd028d))) (q (q (w 0x221a09ac43104fa 0xa1409e4431887e 0x161e13a8586827b 0x16520a3c747028d) (w 0x1d2c2d145958d52 0x169e3a785a68b47 0x5a2d4c7530b51 0x181c1a140178c96)) (q (w 0x15ea2d5c6f30dd6 0x1ed22d6c3930712 0x134c3df45b18be2 0x4ea269c40b12a6) (w 0x9a22dcc00f0012 0x151425445bd842e 0x20241b745d984ce 0x163c0f745e589e2)))) (q (q (q (w 0x17ae408830c8bd3 0x13222f8c3571181 0xc321acc4c506b2 0x213413346018b86) (w 0x217425446078f1a 0x7fa30dc31b0c17 0x10dc2f7462182c6 0x4c00488528c53)) (q (w 0x52422b462b801e 0xc6c2e183088c5b 0x6fc45645c380ce 0x18fe0b188528c67) (w 0xf52325c17503f5 0x1a761b780e10652 0xe0a365c0b11195 0xa6c18346cd855e))) (q (q (w 0xde62d083788daf 0x179236dc5a104c9 0xfbc14c45e58166 0x18aa1f7c6eb0de6) (w 0x99236ec6f3044e 0x123424147478f32 0x207e0e389029013 0x128a36bc6d706f5)) (q (w 0xb409b4887891a 0x179610585e49123 0x242a2fdc57b0bf5 0x13c2455c3950162) (w 0x1874456c2650c12 0x22de2ea88070b42 0x23061ca89230cc5 0xdfc497809710a5))))))) (q (q (q (q (q (q (w 0xf4c1ea805711b3 0xa64481c33311f7 0xfbc20586eb0de6 0x158c258861e9217) (w 0xde230fc8d10d96 0xca41b785d5116e 0x85c30f80e107aa 0x1a7c37386630162)) (q (w 0xc9c201812b024e 0x1bdc37586f30532 0x242c37688c109a6 0xfbc2058421083e) (w 0x12d427843278df2 0x19c455437983de 0x100e09486630d3e 0x1b92455c5070ded))) (q (q (w 0x1bec46382550a16 0x187c34f48c18a0e 0x1b9a485c0e1042e 0x102c1ea890b1182) (w 0x141c37d48c1870a 0x1bb446086629217 0xe841aa83b306ba 0x1bac3798299064e)) (q (w 0x134c37b86f907de 0x21f40638852864f 0x9cc0d784aa87df 0x187427a820309d2) (w 0x13a630e84ed0c06 0x1bcc26e88c90c55 0xc9c1d8890b10fb 0x1bdc37586f30532)))) (q (q (q (w 0x3841eb432789a6 0x137429443b185ae 0x9a42a284aa9183 0x132c26685f29217) (w 0x1e342de86628be7 0x484091811d0dce 0x243e01783828b7b 0x18aa48ec4df0a51)) (q (w 0x8c153462b8de6 0x248e03588608047 0x22d2492c2250c55 0x24a648e88b586b6) (w 0x1194255816f09dd 0xc24011830688cb 0x1ea624d87a88047 0xc3249ec42d09c5))) (q (q (w 0x25361518371003e 0x126c4a7c42d0905 0x13d40ef818a92d7 0x136c19a84c292e7) (w 0x25ce4b984ec866b 0x25d617482e5060d 0xc1c023801f086d 0x2340e549778616)) (q (w 0x172a4bcc36d06e2 0xdc404681cb12ee 0xadc144408d86da 0x25e419485c90686) (w 0x1bdc37486f106da 0xcfc15688528b93 0x175c1f6497b8f52 0xe9446c43ed8ae6))))) (q (q (q (q (w 0xf4c1ea82df05ba 0x175e20786f30dd6 0xb6a4bec40f0a65 0x25fe1858307008e) (w 0xa9a066c0cd0d99 0xbb424a46cd8002 0x117424ac4a30956 0x1be437486f11303)) (q (w 0x103c19c88fa9307 0x261616e85aa91f7 0xa6c19487ad06d9 0x173407884088f5b) (w 0x9943f68416930f 0x24f414883428fdb 0xb3c1bd49898de6 0x262e1a182a90f52))) (q (q (w 0xb7c1478291130d 0xdf24c3c3390686 0xaa440b43ef87de 0x1bcc375837b0bae) (w 0x3c42e645d7881e 0x44c0348436931b 0x2dc14e85490b5e 0x106c48688fd0bce)) (q (w 0x214c1f083e50032 0x3cc07a86810d3e 0xf5416b82df01c2 0x1ba437883dd07a6) (w 0x216c31f498f8d76 0x229e07b88a68c7f 0x115a4c8c50b0dca 0x13b4101845b0c7e)))) (q (q (q (w 0x18b43ec44ed89e2 0x13c427a84b308b6 0xf5a316c6e310d6 0x18b2435c0f705be) (w 0x1ed2316c6e70936 0x201c3d0836d0962 0x25ba4c9c5db0bbe 0x16c42e884af0f82)) (q (w 0x10544c7832906da 0x1bd415083171326 0x217c37686f912a6 0x16c637b850b0dca) (w 0x87c0ad803b030d 0x18ac22d81af0f1a 0x123412a84a30952 0x1bec26585f30a5a))) (q (q (w 0x61e28586e50a0e 0x17ce07b82df07b1 0x142c372818709d9 0xf6423e8244931f) (w 0x2fc12a891f0a5e 0x1bec4c786e30c5a 0x142c37285f30a0e 0x263e4bb85ba923f)) (q (w 0x25d4197899592fe 0x247c14d836d06e2 0x20dc403885d0f42 0x17842ef85490b1e) (w 0xf7420d85e70bb6 0x265e18b86bb0dd2 0x13c4101863f03fd 0x2ac05f84b10dc6)))))) (q (q (q (q (q (w 0x247c14d896706da 0x152428586e50be6 0x176c40385e70b1e 0x177c3d085e110ba) (w 0x11ec228463f882a 0x149c251824508b6 0x87c0fe491f891a 0xdbc3dc80ab0c56)) (q (w 0x13b426584b10a56 0x1b940c985070df6 0x137c29547b98a16 0x121c3dc862d04aa) (w 0x141c37d86f9123e 0x18b637b850b0dca 0x80c0fe85bf01b5 0x2fc25886e309e2))) (q (q (w 0xb1c4b3836d0156 0xf1c316829b0586 0xfdc40b83ff078a 0x201c42e87a10c7e) (w 0x176c2f085df0b1e 0x1bac4cb84150bce 0x217c37686f90de6 0x14c437b85070df6)) (q (w 0xb1e18b85b10d3e 0xf9402e849305e1 0x156410880ed09aa 0xc23284f11042) (w 0x12c4197832b0a6a 0x4541b783050086 0x1524403885d0f42 0x176c2f085dd0bbe)))) (q (q (q (w 0x106c14e82a30bce 0x142c05888df121a 0x6fc25c4003862e 0x64c24582470852) (w 0xa6c371818709da 0x1e841b7836d017e 0x177c403861110ba 0xf3c20d85db0bc2)) (q (w 0xb1c19483c3079a 0x1bc418b80030cc6 0x1bb437c86bb0dd2 0x1bdc28586e510be) (w 0xe2d8869f0a62 0xa8418b89930835 0x1be400186f500bb 0xe37b885f0dda))) (q (q (w 0x12620c3c4b106dd 0x126c4a7803d051e 0xb1e15684588423 0xb1a178c45b0f51) (w 0x74442982c782c6 0x236a182c49b085a 0x20dc3d0878f0536 0xb5c20d85db0bbe)) (q (w 0xc5c24d809d07b2 0xf62232c42d0992 0xc1447c82df00aa 0xd0c264846503aa) (w 0xa6c1784305885a 0x201c42e836d0946 0x123420d85db0bc2 0xbc619483cd129e))))) (q (q (q (q (w 0xc5c24d8953060a 0x189c0a48938860b 0xab405f88db08b2 0x17cc0df87d70dc6) (w 0x1bac1a184c911a6 0x1a7c178849b085a 0xc5c24d830512a6 0xc42f86ed0df2)) (q (w 0x26241e4821085e3 0x11641628452860b 0x253c1e2853288cb 0x10b424d84c30a42) (w 0x123422d89328973 0xf243d6894f0f52 0xbc41ee83050972 0xc42f86ed0936))) (q (q (w 0x2ac2a4811085e3 0x13b612a8244860b 0xc5c10187c70829 0x131c22684cb03f6) (w 0x113629981cf11a6 0x16ec034828705b5 0x25dc0708113011a 0xf642a48837100e)) (q (w 0xb5c2f385db016e 0xc5c47e841b11be 0x12b435d86e90d3e 0xc17886f50542) (w 0x14722acc6ed10be 0xd243da45b185ae 0x201c3d0808d06da 0x10542ed85df106e)))) (q (q (q (w 0x90a2dfc2a1062e 0x131c204843101e6 0xd0c0e7828f0522 0x177637d85090dca) (w 0x1ba42ac83dd0b7d 0x12b442f86f90d76 0x1bb417886f50006 0xf9e1f384168ab3)) (q (w 0x25d42f6857712fd 0x25bc18b85bf026a 0x1fbc25686bb0dd2 0xca41b685d10f82) (w 0x21822dfc6f50542 0x16fc37c461180d2 0xbc442f85590006 0x2ac1c140038dda))) (q (q (w 0x23f4486829b05e3 0xf4c07082d70d3e 0x106a2acc40f07aa 0x16fe251860d0fd6) (w 0x117418b891d091a 0xccc4a986f90dea 0x1bec20783170ab2 0x18b600186f70a0e)) (q (w 0x178430189830831 0xa6c18387ef106e 0x1bd442980c706fa 0xf4c2eb80f505ae) (w 0x103c435831707aa 0xabc1c0437d8df6 0x18fe0ec82468baf 0x125c14c82ab0701))))))))) (q (q (q (q (q (q (q (q (w 0x141c37d86f30dd6 0x1b944358853070a 0x247437b840f0a16 0xcec1998853018e) (w 0xe5c1cf866306fa 0x21ac31683850736 0x141c28586fb0dca 0xc20786f90dee)) (q (w 0xe1418b855886fb 0x14ba2acc33911f6 0x15641be462d8476 0xa1c4b9437d8006) (w 0x15042ff8619086a 0x13d40cd816f03be 0x21743d084ab0f6a 0x105449885e10bbe))) (q (q (w 0x162c08841df88ba 0x2ac34f80e7086b 0xc5c0ef838506fe 0x12e41ff86f50d02) (w 0x142437b86fb0672 0x103c35d86f10a16 0x21a40a744b987ba 0x13544a0856d04aa)) (q (w 0x66c246816f054a 0x128c27a896f088e 0x117425784cf0956 0x1bc44a986f50f6a) (w 0xc5c28386fb0d76 0x177c3cb885d0f42 0x5be20a85db0bc2 0x1bcc1f7419b862e)))) (q (q (q (w 0xb5c43a878e854b 0xaac42980f507b6 0xe7c33182a50536 0x103c4c8819b070a) (w 0xf740b7419b862e 0x214a0b7c3170dee 0x123424481930faa 0x1bd4217845d0946)) (q (w 0x217437986eb12a6 0xa961ee84190bc2 0x64c22e88870911 0xaa442986f5085e) (w 0x178442e82a50556 0x5bc1cf86630832 0xc5c0cd833b0792 0x141c37d881707f6))) (q (q (w 0x103c37986eb0dee 0xdf425c86e507ba 0x91a0b7c6f90006 0x7ba0cdc2ab0fae) (w 0x6fc0e786e30416 0x198c10587b0854b 0x41c14d837b075a 0x10a407985cd05ae)) (q (w 0xa4437a84e30812 0x1b8c1a1898b051e 0x104437c86f30bba 0x41e18b8339081e) (w 0x107437a844d0dc5 0xa9426384cb0f6a 0x179c2ef858f0f42 0xeb405584150cc6))))) (q (q (q (q (w 0xf741bd8383070a 0x1bc40ef42a5862e 0x77e37a83170d76 0x214c07b82df0b99) (w 0xaac15481df0bc6 0x41c2878817054a 0x1b940b784ad0672 0x103c1be83dd0972)) (q (w 0xc37c86f30dd6 0xf5c04f83408007 0xfc416e8955020f 0x25720b7c40b052a) (w 0xdb20efc3850772 0x181c37342a58652 0xeb6426890886fb 0xfbe373837d094e))) (q (q (w 0x1e5420ec7a90de9 0xc3c19282cb0582 0x16f41f7444d89a6 0x8441e4893c87df) (w 0x16841d644a78de6 0xee427a86630c4e 0x15143ca43ad870a 0x12e6187832506fa)) (q (w 0x10941dc88cd0759 0x129c37a845d0972 0x102c37c88b307ea 0x12e637384d30522) (w 0xa44379897b1279 0xa9640382a4899f 0x13d4079861d07aa 0xee43318217075a)))) (q (q (q (w 0x138a1d6c40b070a 0x13d4214861d054a 0x1bd422e86f30f7a 0x12e437b42a58df2) (w 0xc37786fb0a0e 0x37404880de8973 0xc2a048c92504de 0xe542748837126a)) (q (w 0xb3432080910cc6 0x1be4212830f064a 0xc377840b1166 0x73c325862a8123) (w 0x80c10582730dc6 0xee433186f9054a 0xa8422e8091070a 0x12e445984a70dea))) (q (q (w 0x142437286ed0df2 0x1bdc26982910816 0xc37786fb0a0e 0x1134167841e8123) (w 0x134c20586f9099e 0xc3c1928794854b 0xa8422e83ad083e 0x134c37682a50dea)) (q (w 0x217437385070dee 0x1be404883ef0b3a 0xc377840b10d6 0xa9637d85090dca) (w 0xb36189848f0945 0x16b42e484d10f69 0x25bc09a85ed059a 0x129c37a82a108ba)))))) (q (q (q (q (q (w 0x1e5c3d0885d054a 0x165c2cd859d100e 0x1be437486f107de 0x1bdc26982910dda) (w 0xc37786fb0a0e 0x262437a42a58122 0x100c1b083290542 0x190405880670636)) (q (w 0x4a4095869f0cc6 0x141c37b8091054a 0xc37786f90dda 0x22ac37d40918df6) (w 0xb0447a837a854b 0x109426983a7081a 0xa9420684d3074e 0x1bec00186ef0122))) (q (q (w 0x100e07b88d8875b 0x10a414d82a912dd 0x1bcc19c84e306f6 0x1e5c226c2910df2) (w 0xe9c1d683ef0b2e 0x103437c82a509a6 0xfbe00186ef0122 0x4542b188930899)) (q (w 0x19c19c837f0156 0xeb4095869f0c82 0xfbc15284d3074e 0xc3778091081a) (w 0xa9624b891c8123 0x1bbc19382950122 0x137c46343ad8006 0x1684133824907df)))) (q (q (q (w 0x1b9c3c684a90c1e 0x113604880030dde 0x11341f7c25507dd 0xc94226c50b0dca) (w 0x123437b841f061e 0xc3778091123a 0x187a253c3ad0522 0x22dc34f80b10d3a)) (q (w 0x198c04886e7042e 0xc37783ad0772 0x1bdc37c84a7070a 0x24428586e507de) (w 0xa4437b80030dde 0x11321f7c6ed075a 0xa4437b891d091a 0xe9c20f8325061e))) (q (q (w 0x1bbc1d6809107de 0x1bbc04883f30006 0xc377840b0006 0x134c1f988b2875b) (w 0x24400186ef075a 0x11360e781fa87df 0xc377840b07dd 0x129e304826487df)) (q (w 0x20dc33186031069 0x19c1b0830b0162 0x1ea437a82a10d3e 0xb2c18783ef0df2) (w 0x134c19286410582 0x107c00186ef075a 0xd8600186ef0816 0xeb41b088fb0dd9))))) (q (q (q (q (w 0x13d4095882286c3 0x201c033861d0c82 0x117415081df1086 0xfbc1c2869f0162) (w 0x198c1d386ed0df2 0xeb426983610772 0xb3c20e80030dde 0xeb426983610586)) (q (w 0x2441f980030dde 0xa62001c0030dde 0x1262048c3fd07f2 0xd8624181df85fe) (w 0x25fc1d6c5b51041 0xe3415082e507df 0xfe61a583170a3a 0xdca219c5fb0865))) (q (q (w 0x1842197c32f016e 0xc3419583150622 0x2534197836d060e 0xe8c14c44b98542) (w 0x1540ca43a38756 0xdea268c48b099f 0xa6442982a90676 0x1bcc37582dd05be)) (q (w 0xf7c1c3841489bf 0x1144161895889d3 0x15661da82988a8b 0x2c4486458b877a) (w 0xed41ec866301c2 0x248a1dac38506aa 0x12e4186838700d2 0xc4418a82a1065e)))) (q (q (q (w 0xb5c1e486d68973 0x41e08383d28b5b 0xabc234803108ad 0xb7426f82990bae) (w 0x137e24d86f30dd6 0x16f6282822b0c55 0xe34331849508b6 0x106420d834b0722)) (q (w 0x125628786e90de2 0x1bb42ebc40f12a5 0x178e24b82988bbb 0x10ca2fdc2290a09) (w 0x128c25482bf02e6 0x10ce07783d482e7 0x174c2e284b9060d 0x10ac2be44b98542))) (q (q (w 0x181e16e88ee8bff 0x21ac1eb80f510a5 0x1bb420784df055e 0x1b8c22b829b080a) (w 0x8ac11081770cc6 0xc5c315846b0a0a 0x1eea26fc49b10fa 0x88433186e30722)) (q (w 0x90c0df862b0456 0xf741018953078e 0x13f429285dd0006 0x137c40b84690a0a) (w 0x137e00186f30dd6 0x1fbc30685e10929 0x1ba4378851d0972 0x1b8a24ac3170d76))))))) (q (q (q (q (q (q (w 0x8ac1108663080a 0xa6429886068973 0x141416b846d020e 0x1bcc375887d092a) (w 0xa8418b84b90dee 0x137c37a842f0dda 0x1b9400186ef0c56 0x8f424444958df6)) (q (w 0xb7445f84970a5e 0x91404e81d88bbb 0x184629186098482 0x1fc320461f88ee) (w 0x99203fc06300ce 0x184096807f0fca 0x187c297824904ae 0x198c37180af12fa))) (q (q (w 0x8840bd81810dce 0x141410186dd0456 0x21ac2ee829908da 0x125420789031192) (w 0xc37986eb0c56 0x142c37284df085e 0x1bbc37b85070df6 0x12e625c862a892b)) (q (w 0x25fc173895b0a0a 0x1a403584370b76 0xa84183830b065e 0x137c37a86bb0dd2) (w 0x21742ed8807106e 0xc18b84190bc2 0x184482461f87ba 0x4540c9806300ce)))) (q (q (q (w 0x12ac0558489035e 0xb2c4ad8381091a 0xb4e22d82c505a6 0x4b4371807f0fbd) (w 0x8840bd81810cc6 0x18ac36e80610456 0x141429084890326 0x103c2d682d309fa)) (q (w 0x20dc42e861f0dda 0x179c2ed85e10a92 0xfec1ff83170832 0x10bc24a83dd102e) (w 0x1bbc37986eb09be 0x1bec28586e50d3e 0x1fe00186f70a0e 0x13fc48685230f99))) (q (q (w 0x115c33181770162 0xed414c82c3077a 0x1bac24b847908f6 0x11ac24d83850de6) (w 0x18c04141818c56 0xbcc18482d100c2 0x18616b82dd05be 0x26c05f81fd0dc5)) (q (w 0xf64194834106de 0x184243823d0472 0x201c13381af0f1a 0x179c2ed85a1106e) (w 0x95412b86e70836 0x14bc45a84f90492 0x151418b81810a52 0x1bcc375849b08d6))))) (q (q (q (q (w 0x1bb4001862b070a 0x181c29885dc80c3 0x198c1de85590137 0x10bc150831712da) (w 0x1bac37680610dea 0x1861c280030de6 0x14cc0c0c49b085d 0x103c1d1823d8136)) (q (w 0xc37986eb00c2 0x1b8c0ad862a80c3 0x126c22b814903e6 0xdbc15084b70dea) (w 0x2c44b6858f100e 0x198c37685e70bb6 0xef416783ab082a 0xf7440b83170586))) (q (q (w 0x1b9403f838500c2 0x1a7c283850b0df6 0xc37986eb0dde 0xb5c08340618dee) (w 0xa8419383070522 0x1fe20586ed02de 0x1ac168c4370b75 0xcbc185897f00d2)) (q (w 0x1942ff42d38542 0xc24012812f0392 0x7c40f7807f060e 0x2cc2cb87f5106e) (w 0x1e34371866304d2 0x1b74110822b0dce 0xc3c35d86e90406 0x1904376862b02d2)))) (q (q (q (w 0xb5c001841f064a 0x5bc1938291020e 0x1bdc28386fb07e6 0xb2c28280610816) (w 0xfcc20f816f064e 0xc37b85070df6 0x2142032c0610816 0x1a7c373878d00ce)) (q (w 0x190405582030dba 0xb2c19287db0a0a 0x107c032823d064e 0x142c37d86e507e6) (w 0x102c00186f70a0e 0xea40b7406580c2 0x1bac0308065113a 0x24ea030c0030de6))) (q (q (w 0x23b4373406588d6 0x5a6019863480ff 0xb0c2a283750685 0x1bac3d4842d0936) (w 0xd0c162837a8393 0x84211ec339081e 0x1322162c469130a 0xf44af4327867e)) (q (w 0x1062197c6f30dd6 0x2bc08843759176 0xbfc17b83d28703 0x12560628620876b) (w 0xc19c83ab0685 0xc5c4bf44df80c2 0x111409a85ed0aee 0xdb42e887ef0f82)))))) (q (q (q (q (q (w 0xb744b586f50542 0xf42d5832905c2 0x116c16784ad0686 0x1bb403083850dde) (w 0x25b434f403d89be 0xe141a183bd0cc6 0x25fc22f83ac8ab3 0x105427482e50a2e)) (q (w 0x1fbc42e85df0a3a 0xca41b685d11002 0x1ba437883170ab2 0x1bd415083850dde) (w 0x184001803d0392 0x23201ec4df0dda 0xf437d44df89d2 0xc1d5832e807b))) (q (q (w 0x25fa274c061007a 0x12e228ec5bb050e 0x13fc0e486f50542 0x1bb419782cf062e) (w 0xc26b86ef09d2 0x107201ec061007a 0x15ca0e4c29b0542 0x25fc2e485b7071a)) (q (w 0x12b437486f10392 0xcbc20985c8865f 0x263a197c4ad0392 0x17244bf836d065a) (w 0x176c2478837100e 0x1ba420a89671262 0xb32209c3170d76 0x4d21bac3ef06ea)))) (q (q (q (w 0x180c22282cd0b4a 0xdd42e088371126 0xa84209838d070e 0x1bc418b82c50dea) (w 0x116c37d84ad0dd2 0x137a166c23d0dda 0x20dc40387eb07f2 0xa8425186030c1a)) (q (w 0xc5c16686f50a2e 0x116c11e86ed058a 0x12b435d86e90de2 0x12040cd423d8df6) (w 0x23643eb85cd0992 0x261c497834306f6 0x1bac47d8339081e 0xcb416882da8337))) (q (q (w 0xdb4023801f050e 0x201c3c7830b011a 0x10544b385db106e 0x16f4331401f862e) (w 0x12b40e4801f0722 0x66c37686e90d76 0x8f437d85090dca 0xc030803d0dde)) (q (w 0x117c10886f4803f 0x21743c783ef05ae 0xc5c37486f10fde 0x81422686e28337) (w 0x9940a485410406 0x1b9c230844b0362 0x128c2548173026a 0x224c30185ed0bf6))))) (q (q (q (q (w 0x20dc2d7857b0cc6 0xcbc1c683910b82 0x66c2ce85d10b92 0x1aec37486f1062e) (w 0x142437284ad09ca 0xf8c1ef85170a36 0xf7447d86ed0392 0xf411e86fb003e)) (q (w 0x7e03080030dde 0xf426b88c90c55 0x7e001801f00c2 0x184269846d0c55) (w 0x218201ec01f0006 0x10c07180210716 0x234408a83710892 0x2c42af88070f2e))) (q (q (w 0x16b420185cc82e7 0x1b9c1288597106e 0x23ec1fa86810dba 0x80c26983b70672) (w 0x70c0f2419b8816 0x14ec0a784370146 0x111422584610042 0x16ec2b78571026a)) (q (w 0x12444bf83ef0b6e 0x166c318851f091e 0x1b9c42682510b32 0x107c1fa86810dba) (w 0x12b435d86e90de2 0x80c27e84cb056e 0x1e5c20589530dea 0x20dc183830b008e)))) (q (q (q (w 0x1b940cd86ed0392 0x134c1db85050a12 0xf437d8003003e 0x24d432040a380c2) (w 0x20dc18580a3064a 0x1b940cd86ed0392 0x134c1db85050a12 0xf437d8003003e)) (q (w 0x1b744a140a380c2 0x80c20f83f50d02 0x1b741be419b8816 0x1fe091807e8387) (w 0xc940e183f50842 0x80c05185970336 0x134c1db803d0a0a 0x1bec205800300c2))) (q (q (w 0x38c31440a3803e 0x44401081350086 0x2ac2248445022a 0xce43c5837f0536) (w 0x7240b94021895a 0x147c25080210dda 0x16642af87970c62 0x1b9c42682510b2e)) (q (w 0x4ac340869f0cc6 0x107c32083f5024e 0xc3c189831b084a 0x102c4a986f50146) (w 0x13f428284cb0406 0x1aec37486f1007a 0x18426983b7056e 0x8637d8003003e)))))))) (q (q (q (q (q (q (q (w 0x107c210832500fd 0x16743c6860a807b 0x108401e83250246 0x20dc1f7403d883e) (w 0x1a042cb83e907d6 0x72428b803d0386 0x1bec15b86e90de2 0xc9418788fb0dda)) (q (w 0x107c16585050406 0xedc01083dd0816 0xc030801f09a6 0x4d42ae84d48043) (w 0x1fe1f9841e807b 0xedc26b84fd0596 0x7c001806109a6 0x102c00f40038042))) (q (q (w 0x5fc23740038006 0xa4426e88a2803f 0x205c46082988043 0x28e45d84a880c3) (w 0xdb2095c2a50531 0x1ebc20b4173900e 0x6c40d985408337 0x118c0a584468387)) (q (w 0x72625a81ee8297 0x9ba0f2c0bf0229 0xbd444c4205823e 0x8f622d84568423) (w 0x130a152c0f7120d 0x3d41ed42b789b2 0x74c12342c5867e 0xb461c7841a859b)))) (q (q (q (w 0x106a17ac33f0865 0x8ac282432f90f2 0x22ec255434388d6 0x4aa1bac3211172) (w 0x2bc46b412b8802 0xc8405188b886fb 0xe2e09a84448147 0x17a1dbc42d0989)) (q (w 0x1fac47942f985f2 0xf8e21687c487bf 0x1c421f4c81d09dd 0x63c12343eb842e) (w 0x100e216848a87f3 0x1fb2209c5090df9 0x10da20ec39f042e 0x992212c0e901d6))) (q (q (w 0x1b02106c24b041a 0x10ce3858013001e 0x10ca22fc0f30489 0x38447344338012) (w 0xd54261446187b2 0x1bc0d5435586ba 0x11be0c7824488c7 0x2252247c42d06a9)) (q (w 0x27c1e9449186b6 0x2c441f44a187ae 0x12e60ab8452896b 0x10ca269c8390611) (w 0x89413944338e16 0x1e843da44df837a 0x105449885df0a22 0x12644a744e988ba))))) (q (q (q (q (w 0x151416782988a23 0x147e216849b091e 0x1c0c36087d7064d 0x15060ab81a48a77) (w 0x1566122809d0481 0x62a2b7c5db082d 0x160c30b81330a12 0xb9c251457183ba)) (q (w 0x17dc2e28313060e 0x14da173c7970c06 0x114422c845b0292 0xa641ad83d48a6f) (w 0x169604c813a8b07 0xaca2d5c1d50991 0xe0c1bf82b38586 0x13222dec33b0b5b))) (q (q (w 0xce42d545c98672 0x17ee0c6863e8bbb 0x7fa2c1c8cf0b05 0x4dc0d645ff82be) (w 0x5e40b2460d8272 0x122a0b2c45108b2 0xffc3464617832a 0x188615482988c3f)) (q (w 0xaca314c8590ef1 0xace1c1837f005e 0x18c6016802f08b1 0xe0c1bf82a90b05) (w 0x8e424442a9905e 0xf26294852b0792 0xf5a2c1c52710fd 0x14ca320c48b0a62)))) (q (q (q (w 0x190223ac475079a 0x160e2c1852d0476 0x8e429983c30a59 0xf2423a858308ee) (w 0x131426180a103aa 0xbdc24543c989ae 0xc6c4b442f7890a 0x11de32286a308eb)) (q (w 0x12aa2c1c2a10615 0x63c00146418636 0x16fe18b85be8c97 0x106a331c31b0c9d) (w 0xa269c31709a6 0x1a762998681893a 0x1aee38e85090edd 0x1acc35682a1126d))) (q (q (w 0xce426146d78d56 0x1b9618b83088dbb 0x1bae17b84990909 0x169a377c42b0b01) (w 0x1bc63bb800f0012 0x16e2379c1b70011 0x2436246f5836e 0x69237cc721001e)) (q (w 0x3c0048139026e 0x13c44846fb828e 0x1be23c6c1a9034a 0x15643c646f98026) (w 0x1bee00986fa8f2b 0x1aca3cac7950489 0x3c2ca47ad8542 0x1ac400986b10012)))))) (q (q (q (q (q (w 0x3c00986c88f5f 0x8023dcc7350012 0x13c23ddc15d018a 0x1194158419b8336) (w 0x1f0621684588f7b 0x1f1639b82a10e5d 0x6923e3c42d08a5 0x106a3e6c17b02ee)) (q (w 0xa840b947d59072 0x1f9618b841a8fb7 0x14aa3f6c49b08ad 0xa840b6482389ae) (w 0x15a624e856882db 0x1f3241ac18f0915 0x89c1394839831e 0x28e1cf80a2907f))) (q (q (w 0x68a231c15508c5 0x210e0dc815500de 0xc8e19183250531 0x213601580310355) (w 0x7fc0fd85a50a62 0x1404167896290bf 0xa444b2486989fe 0x21ae43484e106ba)) (q (w 0x3c616f80f107ad 0xc1a43ac45d0949 0x117a408c36d1022 0x142c35a425784ae) (w 0x21e6202865c88bf 0x1ea243ec0f307a9 0x185a43fc2cf0586 0x56c0ab81d5001a)))) (q (q (q (w 0x1aa426489210f5e 0x114a443c42d0936 0x126c288489188d6 0xac420782a88a23) (w 0x1ebc0ca815708ca 0x164216849b0d62 0x1c050809d0132 0x22560c181fe8553)) (q (w 0x130c26d884903a9 0xab416e8299066e 0x1ac435482a90b2a 0x21e2154c059085a) (w 0xd8c35680db062e 0xcdc46184c30816 0x1aa416e82990a3e 0x1aac14d842d0d62))) (q (q (w 0xcc3d789590306 0x1a8415782ad0052 0xaa40e787d7047e 0x164216849b0d52) (w 0xabc19e85948553 0xab419f8594867b 0xaa426483591016 0x10b435886a900b2)) (q (w 0x1ebc0ab869e8553 0xd66216849b08ca 0xcdc26184db0931 0xd6414c848506c7) (w 0x1ac424d82a905ee 0x1442154c42d0d52 0xcd62168295066a 0x138a1acc89508a5))))) (q (q (q (q (w 0x1aa419e83350bc6 0xaa44b5842d0d62 0x147e0d58194866b 0x15ca1b1c29506c5) (w 0xdb42db83890726 0x180c41b880712fe 0x20c31d831b0946 0x11c4271817f0652)) (q (w 0xb8418182fd092e 0x18c401483630532 0x1aac4ac82b108b6 0x1abc35386b10d52) (w 0x25ac24686b70536 0xd8e216849b0552 0xd8c2e680550669 0x10b424d82a90916))) (q (q (w 0xd8e18d830a866b 0x1a7a1c4c5090d71 0x126c154848b0322 0x14841ec4393885a) (w 0x130c26484e3013a 0xe542f24521867e 0xe4c29085948bc7 0x25ac19a8291055a)) (q (w 0xaa621686b10552 0x126c16189190f5d 0x1eba19ac2a9085a 0xcd4290c95908d6) (w 0x10b424d86a9067a 0xd444343358552 0x126c3d7846b08a6 0xbdc16e82a9085a)))) (q (q (q (w 0x126c35886a90532 0xd621682a909b2 0xab43eb85090d45 0x1aa419a84c9006a) (w 0x148201ac6b9085a 0xcf40508595055a 0x1aa401a84c3098a 0xd6154842d0936)) (q (w 0x126c1e4894b0f5d 0xe4c01a42ad885a 0x1eba01ac2a9055a 0x10b424d845902f2) (w 0x14ba01ac0350f52 0xe2435142a987ba 0xe3c28286b6855b 0xe542d44335870a))) (q (q (w 0xe54338433d8cc2 0xe443b64389871e 0x19ba1c9c3890cf2 0x9ca290c759073e) (w 0x76a2cac1b70432 0x1d8a25fc4bf0142 0x211a1c9c3930a42 0xe443b545e5893e)) (q (w 0x1440d2469f8cee 0x7ec04c81da80a3 0x127429941db83fe 0x1ac61c7873a8d5f) (w 0x17a028c0510355 0xd435a405f8606 0x5fc0bc81aa806b 0x10ec1df84fc908f))))))) (q (q (q (q (q (w 0x21e6149843f052e 0x90c122818d0b49 0x22560de8432910f 0xbe2248c3a70921) (w 0x103c3c5404d809a 0x1e2e24e883085f3 0x148226fc12509bd 0xa0410843898712)) (q (w 0x148626d89508423 0x15c22dcc0130b71 0x127c2a045718966 0x138e42a84e28a83) (w 0x25b2010c2970041 0x216443442978722 0x21a620589549063 0x26a2dcc1470b71))) (q (q (w 0x342fd409b87f6 0xf8e24d83e28bf7 0x243a37cc7210df1 0x1c07c48a38056) (w 0x18bc15848ab800a 0x53a317c7a9085a 0xc6432c4025804a 0x22ce2848764829f)) (q (w 0x1e0a315c2190c55 0xac0ff48b58542 0x114c23284709183 0x231e14d88449187) (w 0x233615083170615 0x23663c1845d0f11 0x236e3bf845d0f09 0x3c306c0130c19)))) (q (q (q (w 0x23b60db81470de6 0x2400780130b51 0x1ef422c48ef8ef2 0x23d620583d68f7b) (w 0x1df23d2c7a509dd 0x13363bc8777099a 0x2400780130279 0x4c09b48f98872)) (q (w 0x240e0a3800f11f7 0x9b2482c31b0ca9 0x243e1138907836e 0x24760c7849d0f29) (w 0x10da48fc339125d 0xdca071c0e501c6 0x16e412340e58ba6 0x248e03781ac9243))) (q (q (w 0x60624381810911 0xc40ac85b903f9 0x20bc1618898924b 0x1eca417c37f0706) (w 0x1fac3f248998642 0x230601688c09263 0x692499c15d0359 0x127424548a5914a)) (q (w 0x15a424e8870926b 0x24e60bf88c2926f 0x16e249ec15f03f5 0x25060fe81ff02b6) (w 0x15024a1c15b0f79 0x3d43c6494b836e 0x236150808c929b 0x7ba4a5c18f1295))))) (q (w 0x1f3447c494f838e 0x255611088f892a3 0x16602a80590b99 0x19cc00780130cc1) (w 0x339c6730012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,174),(4,15302197383),(7,15302197387),(9,15302197395),(11,657604719695413264),(15,128108541313201),(16,1139547610359202005),(17,100957333674372041076719688),(18,1324097326733918247),(26,15503081502),(30,34458075653716626754568226),(37,126033247002113479417102347),(38,13624279181),(40,1071953480082833547),(44,133605092581515),(46,4464630036426218209367),(47,130301792723082),(48,76473745632148872733720770),(50,1121523315305275561),(63,1139534415682797776),(70,56831271426894235268499945912483201058),(72,1026942224498704541),(77,139103389196475),(81,4464598507927002882065),(102,8523395679382683443335),(113,123615100178952994481725446),(114,1932092074401251350),(120,122060555919499),(131,8929224051753341321418),(149,626472622208469602207538938050),(151,1324114368224616454),(152,163830185680906),(153,11289920815357093109778),(154,23757471843),(155,873790146729820294),(156,873792345753075846),(157,873796743799586950),(158,124804368777350),(160,14905419600110310195234),(161,873791246241448070),(163,1597608),(165,13208413748962376736809),(167,1134986279256858705),(168,100616656593031),(178,71939609680754869359984774),(179,1035927981128999046),(180,119311374540951),(182,1860043276859138070),(183,133056008208589),(185,1860035030454779974),(192,133056746307754),(195,12618099930801560543254),(197,13724936101522781667380),(202,102266259726474),(205,4464634536726975152184),(225,15089887047994768236578),(228,93696068076206599713513494),(229,1522279351851835410),(234,102266796662930),(235,133053390700723),(236,133053122240658),(237,1089973376754573478),(239,16913375453),(242,1288077325875011598),(258,869298094524833937),(262,1441187618846318617),(264,1026942225639629000),(286,1071983718196101225),(296,1441220604597829661),(299,139100771664029),(324,14794739153262386675778),(331,3579060207452397232153),(338,133603213631627),(339,12027736550504451858438),(340,139104060145757),(342,16912957470),(344,117661167575174),(345,8486502191235264069775),(346,126458200121478),(347,1121529913046376658),(354,1094496768799236243),(355,8781690634857973473415),(358,1094477525197996179),(360,1585333595798167632),(361,56831271429370115310145688718484455455),(365,181424519471114),(371,197369317138502),(376,999917328870719511),(377,1026940026280878283),(378,1094496770006950035),(379,130857051988138),(380,133605160050886),(386,238054401105946),(401,8412728724089973784721),(403,133605830836371),(407,4464634540575601393744),(408,869297544836096124),(410,8560117965864955469854),(414,74959009283906837427200087),(416,1089988771796639890),(417,1121523315305160857),(426,133605831155925),(428,71939609680746622150295702),(432,1135037963149484234),(433,183623139598350),(442,468427693466451985),(444,7626953570371634206016490371997718),(446,2066283061724846432270),(448,1288059732078313497),(452,1008923974476701785),(453,13209463093723271061574),(457,1117015867252736089),(465,9187505488733838868674),(466,8412692696941886718105),(470,12212194982943049449538),(472,122060555247643),(474,130307027779789),(475,134156727935154),(480,1139547611231781084),(484,1139547611231699126),(495,28790497372),(497,9150679562278284099782),(499,1585335794821431325),(500,7626800096939443895885715120914528),(501,9150404751430072582169),(502,307039356319737415769300418588),(503,826974172487537723501651214402),(508,102816284008602),(512,9335079445721964413122),(513,1094505566838538410),(514,3579060207452397428761),(521,102266796220470),(526,4464548965583463874585),(530,123615100291544634567647238),(533,14942159955973048975366),(535,16242229475),(536,136355885326525),(537,12215189558),(538,3579082725447916797974),(539,15089733908562725388294),(550,1094477526137757862),(559,16240828446),(560,66498668621096019569139729),(561,8781442908838773792903),(562,1071983720075436198),(563,14647012050793696149510),(567,103366643802266),(568,136355079848104),(569,15906660574),(570,38484987559953),(571,837748700226207770),(583,133606166700245),(584,8412728729038313152706),(586,1040432681274515591),(588,16913375436),(592,122060556288147),(595,11807055738833969094712),(602,3247018808625449869326),(604,8781695141208057569449),(607,134704335896755),(614,1135043461781430389),(615,102266259726491),(616,8781668103664690380955),(617,53332220133390),(618,14315123789751604543522),(623,106114214731921),(624,138554908754132),(625,9298276039463033012434),(628,37783396438947093528903760),(629,15200662105623265550384),(630,1139516821147566234),(646,222109671243834),(648,1135040712263958730),(654,1837652272113909830),(655,71937949248593409650835594),(656,139104530301141),(666,14351864145614343323654),(667,4827785482278861670450123736801302),(668,14499591230488700059682),(669,73450582312183234219262006),(670,14794739135668052885538),(671,14499591248083033849922),(672,1040428282691272873),(673,3449143),(674,71939646596776410427867330),(675,3514655),(676,3547423),(677,3416349),(678,3481873),(680,3449113),(681,3514649),(682,3547417),(684,103366643761299),(685,3350811),(686,3187043),(687,3383583),(691,136903694680231),(692,102816082608270),(693,3187015),(694,3186983),(695,226505905635416),(696,1819518576525467666),(697,14647165200672710262850),(698,8228094636420488282251),(699,3318091),(701,14942313105852063088706),(703,3350823),(705,1504258906229702670),(706,3350835),(707,80273610948675),(708,2892087),(709,9187505488733100589209),(711,3547447),(712,3383611),(713,3416379),(714,869295345141883040),(720,3547457),(721,1035908187906162790),(722,873796744135131270),(723,1089951383434608754),(724,1116972981198831736),(725,8966135548799832473746),(726,8486502191235264069766),(727,15052993570294320398402),(728,1504313882884972631),(730,3187019),(732,15302287528),(734,8486502191231237513350),(735,59380608016472),(737,40684010815505),(738,3514703),(740,133605831139506),(742,133605092835482),(743,1103514963975757970),(745,3514711),(747,1892567),(748,486432744583692336),(750,8966135551548611543186),(753,4464634531228745654297),(754,1040432130981970062),(756,1950089428668399638),(757,188571210792974),(760,133605831188693),(761,120960373448843),(762,102816283967515),(765,8929066404873044705419),(766,307042076661049923723839471650),(767,1040432681274695830),(768,333304857412976654),(771,139104194674893),(772,1089974476467519658),(773,233653469315120),(774,589328374629683967617544568966),(776,76473598085222827482857642),(779,8781668103664690380938),(781,233653469052945),(783,1139532216121606172),(784,69823878766432928203858114),(788,15369437304),(789,106115288719534),(790,9335115471767922434203),(791,8966189604093008986312),(792,1071983720074961031),(793,134156726853683),(794,119311374540934),(799,8929066404872709161106),(800,202317119225873),(805,1532075),(816,684627416971264024),(817,123154966773841),(825,11275534360),(832,239),(841,1035930179346415643),(846,222),(847,8929233021562488823895),(855,1818799),(856,9150449805020680085568),(861,138553499009120),(862,4464634531777360658457),(864,819735405792378934),(866,837749804301860922),(868,864771402066083904),(869,3247018815222519644185),(870,12027736550504451858443),(872,14362673238),(873,1008886590141939808),(875,69521499733015900289843230),(877,238048629981240),(878,134156727894231),(880,16912810108),(882,183624952004622),(885,138554438860970),(887,11031450212346624032774),(888,133052182446194),(889,1026926829792256135),(890,68915929924027608517173394),(892,12483625018),(893,1071982067452338344),(931,157784281153592),(965,129755929600175),(966,71938244396500788295458962),(967,183624952004678),(968,3023183),(969,1116971880478679089),(970,71938244450550581296488618),(971,3383655),(972,2629919),(973,1117019166458323040),(974,157784281120816),(975,102816283074587),(976,3449209),(977,4464634531777360658488),(978,4464634542775094345784),(979,1292599621294161976),(980,133606233923782),(981,8781690611216795689130),(982,126449676247070),(983,1376286),(984,4464575989931013767193),(985,4464634536726706651192),(986,1693419988130259032),(987,194065882890262),(988,12886278208),(989,824256600088977543),(990,8781690634858845749382),(991,1949921),(992,1094505566838505638),(993,1116976274834137143),(994,1035945574924869696),(995,1094505566905884838),(996,226505905602640),(997,828762948495417479),(998,1071958427885191337),(999,11476090910),(1000,828762948696744083),(1001,15973843139),(1002,184174707933264),(1003,8965991420966902775942),(1004,11437526296992653131814),(1005,1860043276859138130),(1006,8596669183739833221190),(1007,1288059732078305294),(1008,995401079087431744),(1009,8781695141208057634991),(1010,23623114840),(1011,2398346971950243561486),(1012,963850593868234838),(1013,3514721),(1014,127558852591782),(1015,3481935),(1016,1134987379708313724),(1017,14899970243),(1018,3383607),(1019,36574286156372784414244886),(1020,1445686270402904086),(1021,1544765462205054998),(1022,1292563883072208918),(1023,16980418780),(1024,3449175),(1025,2810143),(1026,1292581477405999126),(1027,3383639),(1028,130857051963501),(1029,1026937276897755330),(1030,1292563883072307222),(1031,1292563332980850710),(1032,3247018815225808371782),(1033,9150548936445525671993),(1034,1040432131183337622),(1035,1139536064882999490),(1036,9150593984536427307062),(1037,2892119),(1038,9150593972441799458873),(1039,34758794281953104282992662),(1040,14315123807345938333762),(1041,1139547611231781052),(1042,16980418748),(1043,1139547611231617208),(1044,133606032556210),(1045,1139516821147631770),(1046,1071959527463968934),(1047,68916963067816319242567830),(1048,1121530463070388391),(1049,1139547611231699122),(1050,1071980969685639343),(1051,3383631),(1052,1071959528067948713),(1053,436897547735842830),(1054,2744607),(1055,1121502421899878560),(1056,2941271),(1057,788223404620783751),(1058,1044962120432017583),(1059,1071984816164249742),(1060,138550747488286),(1061,8929061886975671803965),(1062,1071953480082710663),(1063,130857387450534),(1064,2398328957551734079502),(1065,95667310641286),(1066,16309330130),(1067,8781492448984833310859),(1068,16711983288),(1069,842274297670213779),(1070,3481969),(1071,552179897212756986745675104394),(1072,2028448957264014187361744988487686),(1073,2028404384168011861222355525255174),(1074,1693481561117065272),(1075,13872496542762679066649),(1076,15101214925),(1077,76171514204267914326376615),(1078,13872496542762075086873),(1079,130857051578507),(1080,130857051480203),(1081,1693419987257720888),(1082,1657391190574424112),(1083,864757652734271518),(1084,1121522216330772632),(1085,2398346976349900914710),(1086,999920077649698973),(1087,133606166700233),(1088,139102986403957),(1089,999920077649698963),(1090,1071952929991499918),(1091,58639839069350577686372486),(1092,62870599741574576577020040),(1093,1139544860908855483),(1094,71939609680746622754275463),(1095,9150449786876590481433),(1096,9187550532427431878822),(1097,3449191),(1098,869294795520090166),(1099,999917328870465671),(1100,4464634536726706454545),(1101,8412728726839155589314),(1102,9187505493132019597506),(1103,1026944424931295426),(1104,13872496542762007986201),(1105,999917328870269063),(1106,616566078620208645728298672294),(1107,122059885076619),(1108,1896046233139953686),(1109,102265051635847),(1110,931027632943218496799532130360),(1111,1094477526070509718),(1112,1094477526070542490),(1113,138552827101243),(1114,1135033558256771143),(1115,103674724075314193145274424),(1116,193520556769297),(1117,3023201),(1118,1094496769738989718),(1119,139103120760986),(1120,101167351849095),(1121,9150657044280012767398),(1122,1585320401323089945),(1123,1044962119425318983),(1124,136905573990569),(1125,3247018815222519644182),(1126,1504258906900848654),(1127,122059885224090),(1128,1288077324264357913),(1129,1094498968359362743),(1130,134156727935186),(1131,2066283061724846407694),(1132,1135043460975263849),(1133,1117025763930816617),(1134,188572754444368),(1135,3579064714900986707990),(1136,8412728726838417309849),(1137,157786428866640),(1138,3579064711049407315982),(1139,436897544447148049),(1140,1288061931101593622),(1141,157232243359761),(1142,8781677105915538825358),(1143,16644374648),(1144,1099011914909311159),(1145,23623114844),(1146,123709823729818),(1147,130857051701387),(1148,1859752),(1149,8412589088309450457222),(1150,436897547735875654),(1151,184170278207502),(1152,102815746965565),(1153,125355601223814),(1154,133050571571281),(1155,869298094524981417),(1156,1441218405574606873),(1157,468418346074177584),(1158,3579064711049407315990),(1159,1121502422705234089),(1160,202317388120161),(1161,3247018808625449877526),(1162,3247018808627060531226),(1163,183631797157902),(1164,9187550532427432263849),(1165,193520556769353),(1166,873801694353686703),(1167,1094496769738989703),(1168,1026923530787553434),(1169,8781438402490166026375),(1170,1026921882392518791),(1171,8302034751047790174353),(1172,9335169527061367455961),(1173,69521425955105635693035714),(1174,15906619595),(1175,999917878962176135),(1176,28790497368),(1177,8781474434036232470663),(1178,124258371362986),(1179,1017916331868340363),(1180,74962182515751816516739238),(1181,1121523865061089449),(1182,1040432681274720431),(1183,1540287703315832914),(1184,1040456870597681302),(1185,71939609680763665520074886),(1186,1612355193965133894),(1187,824256049930616982),(1188,1288077325875011610),(1189,1040437629345456297),(1190,71938244446040934288015515),(1191,11437499272096421175318),(1192,1071981518300504234),(1193,1892574),(1194,136904432885943),(1195,119989577382464785461379138),(1196,71939646596776410226426050),(1200,436899746356125713),(1204,360326455177199633),(1205,133606502359242),(1208,11437373169657520209951),(1211,1012735900393173226457181380626),(1212,103375628089503363965288518),(1214,1949911),(1215,1504383700329660486),(1216,61147003124509605997392493151005507650),(1222,1094492920508293259),(1226,826968127563246703680042491922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108206,get4 s2108206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256e10f815303fd 0x257600980090271 0x13fa4afc50b0df1 0x954120496389ae) (w 0x259e12a852a92cb 0x25b6391850b0efd 0x25be05f80af0cdd 0x3c00980090da5)) (q (w 0x1a8c058871a92e7 0x2c438249758cce 0x5a4b7c96f0cca 0x1d9c4b94017801e) (w 0x4c00485a292e7 0x1bc24bdc773001e 0x20bc1ea46f18026 0x260e2078339119e))) (q (q (w 0xb0616082c905f1 0xe02164c7a70701 0x132c31947a781ce 0x224c27787d9088e) (w 0x992319c7a10a86 0x2fc3ac4985840e 0x18624c3c40f0d5a 0x10ec27e45858b0a)) (q (w 0xa342714989887e 0x133a4c5c2850506 0x120c244809b093a 0x12260e784c68137) (w 0x133e382896f103d 0xf240fc18f04ad 0x106201ec50b049a 0x16bc4c7c31d1302)))) (q (q (q (w 0x15ea4c8c3970736 0x12bc09a85ed131e 0x13d427783970736 0x167c3d0885d0fd6) (w 0x1174132859b0b3a 0x1862257c20f0496 0x78c0c585ed8386 0x99427a84ef072e)) (q (w 0x264e0dc86d0931f 0x76a48dc39b1235 0x57c49c4997895a 0x211c46149398fc6) (w 0x94223499988a6 0x6a2012c45d128a 0x15fc4c8499b8322 0x21743f5802509ea))) (q (q (w 0x16742cf87970f42 0x15fe22e85970b36 0x13543cb856d0049 0x9944c7824b0c3a) (w 0x11740d981b10afe 0x180c4c8841a8aff 0x942fb87970fd6 0x83c0e184d50ada)) (q (w 0x6c60d981b10afe 0x119422c86310561 0x135603688568367 0x127421681571121) (w 0x19022bfc6d10adb 0x142438d4857836a 0x263e0a481f29123 0x46c13982250da1))))) (q (q (q (q (w 0x267603181aa9323 0x26444cfc1b70da1 0x1d641c988989323 0x81c3fc89849133) (w 0x1c1433787f992de 0x1cbc0da8266930b 0xe6c17683ec9343 0x106445c84a90696)) (q (w 0x21743f583210ec6 0x5ec2ce859f12c6 0x924368826702fe 0x3ec3b2875b0e7e) (w 0x123415449a3835e 0x21743f584a90832 0x162a154c59d0b3e 0x1404411852d05fe))) (q (q (w 0x9a4101881309ae 0x21924d2c3210552 0xd2c1f648658996 0x12ac20c82ed057e) (w 0x6d419088b90952 0x16742cf885d0fd6 0x1d6c39f82491342 0xafe39780fb1122)) (q (w 0x193415f81b51349 0x1d7408e81190eb2 0x22443b2872f0e82 0x115c01980d0857f) (w 0x37406f849f014e 0x1e8c22e83850ebe 0x101c3ac42ed89de 0x123427385290836)))) (q (q (q (w 0x132c18d84a90956 0x1e8442e87eb05da 0x26842cd859d0b3e 0x258c32687631026) (w 0x5ec0dc817502fa 0x1cbc12486d102fe 0x186c326417d835e 0x1b4413481b90b3a)) (q (w 0x14bc26b848d1026 0xbb639781af0a5a 0x1f1a1a5c8e10841 0x11743af849f02ae) (w 0x166c3d084ef08b6 0x132c3b1881304ca 0x22443b285290782 0xedc3af44078e5e))) (q (q (w 0xc5c251845d076f 0x204c132859d10ba 0x162a273c72f0ec6 0xd2a30dc8c9092e) (w 0x1d641a5c4970816 0x1234291861b09ce 0x9243a0875d080e 0xafc44887650da2)) (q (w 0x101e448876507fe 0x1d7c0ab842d08c9 0x188c42e891088cb 0xa64232845d09de) (w 0x12343a0875d092e 0x1b4426d84e78eb2 0x14bc26584d70ec6 0x188e44887650a5a)))))) (q (q (q (q (q (w 0x109c22e830f0f49 0x125c14c88e108ca 0x188c24687410eba 0x135c3b186d109b6) (w 0x1d94296852f0996 0x135c409849d1122 0xffc44887650a5a 0x22443b282bf080e)) (q (w 0x1b42203c25b057f 0x1d8c409849d09ce 0x14bc26584d709b6 0xf0c26344278a5a) (w 0x167a232c4270a66 0x135c409826507be 0x109c1ee875908ca 0x1274397868d049e))) (q (q (w 0x157c2cb89a088cb 0x1194093864d11d6 0x93c4488765080e 0xafc34680e70e5e) (w 0xd2a273c71b0d56 0xfcc29787410eba 0xafc273840708ca 0xafe44887650e36)) (q (w 0x1b440dc89a30c99 0x8c42f4434b8eb2 0x135c3b188670c4e 0x1d6433787050996) (w 0x157c11a8110880f 0x9942cb898508cb 0x19bc10386ab12de 0x8c445444e78e0a)))) (q (q (q (w 0x139c11981110ac6 0x1aac4b78705040e 0x1c6c39782bf0cde 0x139e17e88e0857f) (w 0x1c6c311c50b0ec1 0x1c6c15f86228f4b 0x1d941a584269153 0x5f4176434b8e5e)) (q (w 0x1d94311834b023a 0x4041a880a482fb 0x4c409f81970206 0x14d4215854f0b02) (w 0x44c05a80bb008a 0x1a34073823711d2 0x157c2c8854b02fa 0x1cfc13385970b32))) (q (q (w 0x1aac39787050d9e 0x1160df81af01a6 0x6ac3ac80630dc9 0xbd41ec840b05ae) (w 0x5240ea80a1013a 0x1fd441b87d9093a 0x1d8c40982650b2e 0x2960df872f0e0a)) (q (w 0x135c1e0861b0da1 0x1d043ae87a5014a 0x224445480450eca 0x12740d340a58e36) (w 0x8dc03181490312 0x1fd42c881130fb2 0x204c13285970abe 0x39c39787050ec6))))) (q (q (q (q (w 0x135c12d852c81a7 0x294346862301a6 0x1140df86ab0eca 0x11638d88911152) (w 0x424085811900bd 0x16ac006809d012a 0x14b429784bd097e 0x924127868d03ae)) (q (w 0x1d9438d88a9008a 0x1d82022c72f1122 0x1c6c0df81c7057e 0x1fe435540a58e0a) (w 0x17a069c66f0e0a 0x42408584070242 0x16ac006809d012a 0x14b429784bd097e))) (q (q (w 0x1aac4b78765057e 0x924382866f040e 0x1cbc069824f0d1a 0x1c6c44880a5008a) (w 0x17e20583d4808b 0x11638d80450c45 0x4c405a80bb0ddd 0x40c0cb804111d2)) (q (w 0x157c2c8854b046e 0x10607385970b32 0x135c28083fb0b15 0x204c31187410eba) (w 0x10439782650406 0x1b3c39f83ff0d1a 0x1061ee86ab0e0a 0x1cbc020824f0c3d)))) (q (q (q (w 0x1a34127887a8083 0x19bc4b7820707fe 0x1c6c05280450082 0x1cbc44887650e0a) (w 0xecc19140418d56 0x14b2022c4210846 0x220444c40a589ae 0x9b408f82030c9a)) (q (w 0x1d9412c899104e2 0x2d602087631122 0x187a05dc3170f61 0x105c2f385490f4e) (w 0xf74382866f0726 0x1b3416d40d38eb2 0x16dc2e189691302 0xf9429f85730b66))) (q (q (w 0x157c42e85db0832 0x23ac1cd83970aca 0x494326831911ce 0x1d6c39f822504e6) (w 0x406368871b01ce 0x7bc22e81bf076d 0x132c3d0854309ea 0x133c16485630ec2)) (q (w 0xe4c4b7820b0f4e 0x1a3407381010cde 0x1044cf8705016a 0x1d8c3ac871b1122) (w 0x2d6357840b0d56 0x10642f3854911d5 0x49432681018642 0xf74368822504e6))))))) (q (q (q (q (q (q (w 0x1c6c4c8868d01ce 0x10405a899f01a6 0x1d6438d88910eca 0x2d6357840b0d56) (w 0x15b423d88310349 0x1d841e483c109ae 0x89c35785310a16 0x1d9405a899f0da2)) (q (w 0x34e020871b1122 0x209c4b182cf102d 0x1b44113850b0ec2 0x2d406987410eba) (w 0x1c6c44887650082 0x2d623485048083 0x1bb2069c8b30e35 0x10b41e440418082))) (q (q (w 0x28605081d48207 0x24a2090c96f0d55 0xfcc211842109ce 0x4fe21687bc8263) (w 0x1b420bec5070ec1 0x21342d241978442 0x57c2ff81fb00a2 0x146028885e838f)) (q (w 0x1b420ebc1970081 0xc5c3d8866f043e 0x1d643af82030082 0x10b431142bf8ec6) (w 0x1b440c187e30593 0xafe020871b057e 0x1bb2176c0c10fd1 0x15e401242bf857e)))) (q (q (q (w 0x83c1268539007a 0x16841348267042a 0x13ac25587970c1e 0x1c6c367875b062e) (w 0x9622e804103ce 0x4d42f784af0385 0x9428583170362 0x1b3c3ad873f0ebe)) (q (w 0x1d8c02081e70e36 0x71c1648938804b 0x1d6438d8741004a 0xafc28780410dda) (w 0x7a012c0d30e5e 0x7e4138963059e 0x1b4201ec71b0c46 0x83e0d581b182a6))) (q (q (w 0x1d0443881b110bd 0x1420d8c20f0a66 0x6c421784d71062 0x1042998741007a) (w 0x15fc0ed403d83ae 0x1040eb803d02be 0x9606986ed004a 0x62a01ec1490891)) (q (w 0x34e27784f5069a 0x88c23483bd0a09 0x75e24e86ec8363 0x7441934025804a) (w 0x963df8024841f 0x9215fc15303b5 0x49c022402583ae 0x49e1048264808b))))) (q (q (q (q (w 0x1f220ebc5130f45 0x79437f42c98632 0x2c0ae805085eb 0xd2e03187e6864f) (w 0x2400781370401 0xe6e2dc81470026 0x1b021d9c0f31241 0x5242b443b780da)) (q (w 0x119c2ab80ec880f 0x109e19484888843 0xe6a233c5070f09 0x1e640894489843e) (w 0x3b42ad85ca895f 0xdca047c08f0396 0xa076c27704f6 0x6bc03181490356))) (q (q (w 0x9243258244897f 0x139e22d8856899f 0xa275c1530b71 0x21642dc4539834a) (w 0xf7e1ef85f68a7f 0x14122a5c18f1245 0xc5446f454f88da 0x263a14ec29d071a)) (q (w 0x79218ac5630a86 0x23b40d5455780c6 0x15ce0c785f48ab7 0x7ba2bcc46b08ad) (w 0x119c3c4457f8b12 0x81c059887a88cf 0xd6c16783be8b03 0x19922c4c50109fe)))) (q (q (q (w 0x19a21f5c7c307d6 0x19722c8c7c3111e 0x16661b3896f0166 0x5022d9c5070cf5) (w 0x251c0d541418426 0x3c4ae421382a6 0x12240fe45f5828e 0x183e42a87768913)) (q (w 0x190a30dc7770de1 0x159230fc6570412 0x176c3f2460b8c16 0x121a367c55f0d9b) (w 0x4dc0fd46ef85be 0x1e8e004800f0de3 0x1f0e47988bb1221 0x1f262dc85f5048d))) (q (q (w 0x1f661f283e10b5d 0x1962244c5b90911 0x17d412047e38a12 0x11423fcc8250b72) (w 0x75a228c28504fe 0xa0424541d78a36 0x2400980168a37 0x5f60be8764802f)) (q (w 0x1e8a3e8c09d0fa1 0x142432247a38b72 0x1f8e3f18644909b 0x5436285090fe1) (w 0x1bc23f8c00b0022 0x141c39246f18276 0x217e2f387e490ab 0x2206298842d1285)))))) (q (q (q (q (q (w 0x14c40c1817708a5 0x224629881b2911f 0x23641b88070119 0x2266104838f09e9) (w 0x167a454c2a10e45 0x28426248b39262 0x3942c640a18986 0x22ee19483d881cb)) (q (w 0x2442470c3d1048d 0x142438a48099012 0x2486285871491cf 0x1b82491c0e70225) (w 0x1e8a494c6f90a12 0x17d23d1c1470026 0x14243c34931887a 0x215439449398a16))) (q (q (w 0xb7c0a148559272 0x34406d49398502 0x11ac4b181da81a3 0x117c35141db82b6) (w 0x250e18b87b288bf 0x5a1bac45d06e9 0x142c33b40178ca2 0xe443b246518cce)) (q (w 0x141c30d495d8cf6 0x6f408f883e930b 0x20fe2848726837b 0x20ca102c2590409) (w 0xefa419c8f90b72 0x258c413835508da 0x268601588ae9323 0x1b823fcc2550ff1)))) (q (q (q (w 0xc6432a49a3930a 0x64e0c9848a934b 0x3c0a3800911f5 0x269e26b883091f7) (w 0x1e124d4c95f0c35 0x142433d49ab8a16 0xddc31a49ad8cce 0x26ac39340338066)) (q (w 0x18d60bf845286ef 0x26ae33383910e35 0x261a48fc40f123d 0x126c20149878816) (w 0x16660f385988807 0xc9a109c5310425 0x126c31743278a62 0x254624e89508c5f))) (q (q (w 0x1420e3c49f038d 0x8840ed40518a62 0x21ae42c886a83b7 0x152a098c40b0261) (w 0x125c04d454b893a 0x26be18c85828137 0x1c72451c3391145 0x142c35149b18a16)) (q (w 0x26d628586449367 0x142c33349b78caa 0x26ee3f785829373 0x1daa4dec2830985) (w 0xc6c2c149bf9362 0x3b6076873e9383 0x3c00981370f79 0x108a4e1c1470012))))) (q (q (q (q (w 0xfcc3ff442387e6 0x54c24e882c938b 0x27260e6813a938f 0x272e0af849f1185) (w 0x1c6e38d838f0e39 0x5b63da816d0c39 0x57c24f884f038d 0x273e10c89a2939b)) (q (w 0x1d924e8c49d0909 0x194a4e9c76f071e 0x19c32c49d58636 0x226c49546598d72) (w 0xf4a4ebc33910d2 0x86415f49d98672 0x23bc1c7897293b7 0x142c39149dd8da2))) (q (q (w 0x1ab41ba863a93bf 0x142c39343758d6e 0xe3c311871a93c3 0x1c9a1bbc9bf06ee) (w 0x6dc13946238e36 0x7ec0ce824093c7 0x1b44cd419d8b72 0x279609c86ea9337)) (q (w 0x279e36482170cc1 0x1ce2064c0c905d9 0x1f6c2ed42ed8a16 0x11fe23f85328fb7) (w 0x24de21781f9126d 0x23da2f6c5ed01a5 0x27a624e88f78322 0x27ae0c781cd048d)))) (q (q (q (w 0x266a2dec0cb0b79 0xa0409d499b893a 0x27ac0c782470916 0x27b60a981a493d7) (w 0x27be45a85091151 0x27e04e809f0991 0x1c52495c35b1255 0x32c4c142ed85da)) (q (w 0x27c60bd85f48197 0x91a4f9c1ab035a 0x9fc1bd418d831a 0xcec441437b8506) (w 0x220e0d781a48677 0x21a2090c5990241 0x1ffc095889b0672 0x4f44f2412b8742))) (q (q (w 0x166642e88568743 0xdee17c837b0c41 0xa1414180150b55 0x16462c886fe8c43) (w 0x278a4f2c20b0a6d 0xc9449349e3844a 0x1ff63fe8110864b 0x93e127874711d1)) (q (w 0x176c2f4c4650bd1 0xc6c48547478bce 0x127c0ab85789217 0x6bc12487948af3) (w 0x824319492784ca 0xd5e1ab892a8c67 0x214603381b510a1 0x24ae2cd845d0c65)))))))) (q (q (q (q (q (q (q (w 0x16e2493c92704d1 0x63c4b28795036e 0x7a3cac255104a 0x9243f3401f82f6) (w 0x18c0a481a692cb 0x9a408a81f1035e 0x69e2d085490b1e 0xe6c0a987cd03fd)) (q (w 0xac0d649f58a62 0x27de0e681f90276 0xa499c02b1265 0x6a400149f393e6) (w 0x26f614289bc93f3 0x4864b781210d41 0x59a4b7c80306e5 0x23fc2c149fb805a))) (q (q (w 0x1d843bf890500ce 0x45247fc6b50caa 0x6d43f3490580ce 0xe742d749fd80ce) (w 0x71c00143998732 0x99c1328203035e 0x27fe2578264873b 0x9a2500c83d0dc9)) (q (w 0x103c2de42a98552 0x280e0bd82be8b7b 0x2816002800d019d 0xd461a8808910c1) (w 0x2b406a80890221 0x2b6112861a8113 0x63c442422584e6 0x18c0018861893a)))) (q (q (q (w 0x165c25388a0910b 0x85c2b1855f0f42 0x1e842cb88ac894f 0xe8a456c5630abe) (w 0x1abc37b4a0785ba 0xccc04d82989413 0x205c20783d307ae 0x20ea04dc7770e9e)) (q (w 0x16140994333862e 0x63c39241338316 0x161620787608317 0x18c15085e50efd) (w 0x1524403811506e2 0x1f9441dc5e70bb6 0x1dac33b869f0162 0xd7c2f94a0b831e))) (q (q (w 0x216c2e785a709c2 0x1e1411185010f96 0x103c3b08385071e 0x169c21788f686bf) (w 0x14c43e5885b0bfe 0x86c128873889c3 0xecc34a84e10406 0x20ec2d080ab12b6)) (q (w 0x282c1af87e50bce 0x103c0c787610d6a 0x10443bb850f10aa 0x14c43e6861a84a3) (w 0x6bc1a5435f831e 0x71c2f282490e72 0x3dc217824509da 0x13842d380ab11ee))))) (q (q (q (q (w 0x1d3c1af87cb10b6 0x71e35a818f0a62 0x23141f283e10af5 0x1a7c058883b053a) (w 0x1ad434a81c70cee 0x103c12b850d0ec2 0x1e1c208874d0eea 0x1dac0c7822f04a2)) (q (w 0x276c30d41c78816 0x2c4253811484a3 0x88403186770f0a 0x54c15f81ab043e) (w 0xffc12887390c36 0x1ad420787610a62 0x27fa12bc1c710aa 0xafc0d5820300c6))) (q (q (w 0x212c30d853102a6 0x1a5407382510e72 0x71c35a872504ae 0x944501861a84a3) (w 0x25c12341c7838e 0x9460e681fd039a 0xc2212bc49f08b1 0x206c1b8434b8f22)) (q (w 0xf8626584268767 0x1162213c22103f9 0x58c44644e182be 0x25bc08b44ed8a62) (w 0x14c403189f2822f 0x3c004860c8a1b 0x183611585f48b9f 0x164205ac0b5085d)))) (q (q (q (w 0x11444ac459187d6 0x206e07086008f23 0x20ee110815300a1 0x212e1ca80b106dd) (w 0x230c448884708a5 0x14c42ad44538a62 0x9943cf88d08ab7 0x9c23cfc5a10a92)) (q (w 0x86448341238246 0x22340ce826c911b 0x224614d87ec833b 0x264c47bc49d0349) (w 0x241e003800d00e2 0x14124acc48d0f15 0x44a0b4c1ff02d2 0x245c22b479d8f3a))) (q (q (w 0x15040d6817f00c6 0x150248bc157093e 0x63c36881570c6a 0x104216849b0dda) (w 0x52444188748c6b 0x166c2ce863310ba 0x1cbc409845d124e 0x12341e487950ec6)) (q (w 0x1d040c784850dd6 0x18d43af80410e0a 0x117448544858a62 0x6d439787631026) (w 0x27ec0d246338e5e 0x3cc12f48758352 0x13fc25e83f90482 0x6dc0bf863312c6)))))) (q (q (q (q (q (w 0x264c32686d10f9a 0x12140c785310ebe 0xfe212fc0410c6a 0x1d040c78531129a) (w 0x23cc28b89108c67 0x1fac301840b0eb2 0x145e22385f70f2e 0x1d8c41884bd0c65)) (q (w 0x10a43af851708ba 0x14c40c781a50292 0x1d8c49589268a2f 0x1e544d3872f1026) (w 0x1c143a085170eca 0x6940bb81490ebe 0x12140c7825f10ea 0x97e31a85310082))) (q (q (w 0xc92242c58b104d 0x11602284010772 0x1d84192c25f0d5d 0x127449344018dda) (w 0x18ce2cb8517831e 0x18d624b82dd0f15 0x1864e880b500c1 0x162c03086110a01)) (q (w 0x1d743a0818f0c6a 0x204c10184ad0dda 0x1cbc38282070cde 0x1004256817d0082) (w 0x1843a0863280c3 0x2d602086ed0e5e 0x5d408980630ad1 0xfe4070894d0d56)))) (q (q (q (w 0x63c24e81bf0da2 0x2d42af87f503da 0x10437687050e82 0xc94376406180c2) (w 0x1bac4a5842e816b 0x12740c782550da2 0xc9608986aa83db 0x18220bec0b502f9)) (q (w 0x1840c780b503da 0x692030c0410dda 0x1bb40c7849d133e 0x2d603081490082) (w 0x15ca022c40b0089 0x1aac483811303b2 0x92413385970abe 0x5ec0bf89630c12))) (q (q (w 0x18c05a872f0da2 0x63c0d281af0ad2 0x127403081490082 0x7620bec17d0dda) (w 0x1040c78569120e 0x7b637680610292 0xc92200c18f0c11 0x7b41fc432581c2)) (q (w 0x5242b48063064a 0x145c2cb855f00c2 0x2d4397817d1026 0x10602087410dda) (w 0x1274020825f0a65 0xf2c26340418dda 0xe342d740619116 0x21cc38640b5870e))))) (q (q (q (q (w 0x12c44bc417d8e22 0x7b62e5836d0692 0x97e13889f104dd 0x1bf2192c3910835) (w 0xcb44ca438d8a16 0x201c046836d050e 0xa8420d85db106e 0x6640f08862865b)) (q (w 0x22406a81710036 0x5c608a80d704d2 0x992095c3a70255 0x13c4fb417182e2) (w 0x15e20ccc1f9035a 0x1bea032c0650066 0x39c34a41e18a62 0xf2e2578266874f))) (q (q (w 0x12a2257c46d1351 0x5ec30d434b8696 0x36a137c27104de 0xb5c4ac42718072) (w 0x32606280c88a67 0x3622b9c8db0955 0x228203cc0db00f2 0x132c0cd40d9830e)) (q (w 0x12cc25b85e28b5f 0x2fc4b781e48bc7 0x1940e789368c13 0x20d2032c1f70a7e) (w 0x4f4039853f893a 0x18460e6813b0502 0x214a319c53f0005 0x18440e681f90ad2)))) (q (q (q (w 0x23040fc85688c23 0x7de00181f70c22 0x7da0fcc5690005 0x198a032c00300ca) (w 0x8844d141f7862e 0x184603281cf03fe 0x2164376c94110d5 0x1940e7861103ea)) (q (w 0x88437681fe83eb 0x184603281cf0b72 0x1bb642c822310f1 0x20942dc888d0005) (w 0x103c4ee470584aa 0xc843b9845d065e 0x13343b380171396 0x6ec0db84390ef2))) (q (q (w 0x1c140e78003033a 0x6dc4f6419d84da 0xc0e785311346 0x676382819d0472) (w 0x67211cc18f13a1 0x67638281cf139e 0x139410e86290c21 0x1e8a0cec705033a)) (q (w 0x6740fd800302a6 0x10e44788984899b 0x10f44b3877d028a 0x268a266c4cd087e) (w 0x10fc21e88f112ce 0x184626682190872 0x7842fa826b0481 0x674308862b0432))))))) (q (q (q (q (q (q (w 0x14c44be419d899a 0x1e8c10185ae83c3 0x1e8c10d81e10726 0x2234295852f07ba) (w 0xf0c26141e1904a 0x54c10c8050899b 0x133447c85af836e 0x142292c525137a)) (q (w 0x6dc0a982190fa6 0x9ac3d146118a62 0x26a2135c5310df6 0x184413587ff0a4a) (w 0x1420f0c19d03c2 0x54c10c82bf137a 0x10f4291826b036e 0x5c051867284d7))) (q (q (w 0x1e8c0d781bb0436 0x1d3a00bc5310df6 0x146a051c7190a16 0x10f400b421b850a) (w 0x784135888d091a 0x9ac3084017833a 0x223447741e191de 0x5e0ce801703c2)) (q (w 0x86415f898b00a1 0x25ca0f0c1b702a6 0x18444b94219911a 0x14243b7821904d6) (w 0x1e0a10cc19d0e3a 0x1e8a28dc7230a12 0x24a2292c21d0dda 0x16540ce8525002e)))) (q (q (q (w 0x24a22cac40f0432 0x8640ce801703c2 0x5408d80ce802f 0x9ac12e832703fe) (w 0x6dc0a986110b5e 0x5c10e8525111a 0xc0ce8595081e 0x6760338642802f)) (q (w 0x9ca0f0c1770be9 0x2cc1b842198376 0x7f212ec391043b 0x240a135c1ff09d6) (w 0x1940fd815302ba 0x7fa135c85904d6 0xb44d0406580ca 0x78447c8828864f))) (q (q (w 0x13ae0bb81cf1162 0x4e409e828311a5 0x7f427582008a4b 0x1b2c3974201839e) (w 0x9c2275c6a50cd2 0x1ed2138c2230b16 0x1940fd4595871e 0x61e403818680cb)) (q (w 0x1922d7c1af0fcd 0x23aa0acc1590442 0x195a305c1b50c16 0x1c5c210461180ce) (w 0x10c00d80fd0d86 0x22406b80d50466 0x15242aa8265022a 0x232c1b785d50b42))))) (q (q (q (q (w 0xee420f40fd8162 0x24f400142cb8596 0x44c1d8830c8773 0x17542e885490fde) (w 0x103c4ec436d86da 0x18ae26b84c28763 0xcea365c49b0f8d 0x1c2de433b881e)) (q (w 0x108e20584228b7b 0x151225cc49f0971 0x12744f5454588a2 0xd5e14883568ddb) (w 0x6622e7c1470b9d 0xa2c1384199847e 0x182e18d860a84e3 0x24ea206c40d13ad))) (q (q (w 0x8840ff84550066 0x6a2019c46b02b6 0xd5a22ac18f093a 0x103c1bd428d851a) (w 0x4ae1d4812a86af 0x247a138c0c504e1 0xe143f2437b875e 0x108402181e48e0b)) (q (w 0x1dce21884c68ebb 0x7741a9808b0265 0x82c43680d503de 0x163c2aa83950166) (w 0x4ce403861d0baa 0xdba0eec57b0ae1 0x22c0ee4353916e 0x95403082428117)))) (q (q (q (w 0x7761c7819a80c3 0x63207ec39501f9 0x414054418d81ee 0x1e2e50081148487) (w 0x26723cac8770d41 0x41406d47c7835e 0x5e00b869c81b7 0x5c082c40b0d39)) (q (w 0x1e5c4f78444802f 0x209e1c888fc9027 0x20a633382170e4d 0x12e625c817f0a81) (w 0x1c2418c175128d 0xfa2006c007001a 0x1ada1f4c76d0f36 0x85c3d847958f2a))) (q (q (w 0xc2437286628f63 0x20d60da863a8cc7 0x118e0dc853108c5 0x1132154c1b50551) (w 0x11360a989c702f6 0x2ea429c8850229 0x82443d48598416 0x120c498848a90c7)) (q (w 0x39607281f290d7 0x117a439c1451351 0x26fc3288317052e 0x1d3c439889d0b16) (w 0x117c05f88de90eb 0x21d40b789bf062e 0x26a20b7c367070a 0x1dfc43ac0030af2)))))) (q (q (q (q (q (w 0x5be0b7829b0542 0xeac21782dd0135 0x1d3c20789530746 0x21de0e380028137) (w 0xa5416e83fb020e 0xa8419688de820f 0xc5c43b895312da 0x1c3c083889d137e)) (q (w 0x1b6404d87a502de 0x21cc42a874f0e9a 0x6540c0409b870a 0x173a083c2dd092e) (w 0x15e42a4811500c6 0x1f9439185e70006 0xc5c14b829b0542 0x21cc2c5865112ea))) (q (q (w 0x1a8c2988719070a 0x103c3d2809b0a16 0x5be34e840b137e 0x118c1a08461136d) (w 0x26a443a82b1000e 0xfec3038003085e 0x5bc147829505ba 0x103c20586a3137e)) (q (w 0x26c285869d0a62 0x41a04dc38510aa 0x60445f80550d5e 0x41e16e8855092e) (w 0xac4002802f0a3d 0x14140bb817b0fda 0x103c303842f08d6 0x6044d481070a62)))) (q (q (q (w 0x215414782dd092e 0x15e44b641078136 0x18c25a829b0542 0x5ec32881ab0722) (w 0x11b4282860d02ee 0x26a446484dd0532 0x41c04d887310aa 0x1e9422f85310146)) (q (w 0x5be20589bf081e 0x7cc2be816b025d 0xa8c2c7842b12e2 0x3ac11a80e90542) (w 0x106c48688df0bce 0x142c36c874d017e 0x13742578298825f 0x21cc42a85050a02))) (q (q (w 0x26e05181070136 0x14c404d87cd1351 0x26e001816f0006 0x1a72083c4b706dd) (w 0xc84154409b8136 0x5be209871282d7 0x9601280170081 0x60640b84390db9)) (q (w 0x2094314822904b5 0xffc40b818110f2 0x135c4de84e507e6 0x8a647c862a8303) (w 0xa56149822b1065 0x20cc11383ff04b5 0x2c415642a38136 0x1dec284871e8553))))) (q (q (q (q (w 0xc8623689288563 0x10a421684450a35 0x941d582f88683 0x26c14d87a913de) (w 0x117e16f898c8827 0x12fc13385190951 0xb5c1b084290896 0x20dc3cb885d0f1e)) (q (w 0x179c2ed85e10b42 0x1ca438a831711e6 0xbe4012446187ba 0x1082236c29b13de) (w 0x152408a80b7017a 0xc6402484190bce 0x406080896100ce 0x2dc05e80490841))) (q (q (w 0x20dc08981150612 0x10642f385db0a92 0x6f60de8928817b 0x11b40de84610179) (w 0x14c428883170a36 0x3ec0808645078a 0x1aec14782910812 0x1b0c38b82ad0816)) (q (w 0x26c34e840f004a 0xecc46240bd87ba 0x26b44ba89ef0203 0x2f41c283bd10fe) (w 0x26c207802507ba 0x2f634e840b0d76 0x2ac05f81ff02dd 0x183422583710292)))) (q (q (q (w 0x25ac214851b13de 0x201c3cb84870906 0x105c14c85db05fe 0xf741c2835b077e) (w 0x26c20780250a62 0x1c8438c80bd078a 0x1a74156840b0d76 0x6f625e886a817b)) (q (w 0x88c0fe895b0a02 0x2fc4ba816f0006 0x103c01285310156 0xd02148c2ad0136) (w 0x141422d836107be 0xf1429883dd0136 0x2f434e840b0d76 0xece115892885ff))) (q (q (w 0x944d689ab0201 0x103c1ee82ff0766 0x2f4148840b0d76 0xd8205ec69d078a) (w 0xf1405e89ef085a 0x1a7420780250a62 0x10b426640bd8136 0x26c34e80bd09ae)) (q (w 0x1a7420780251152 0x199c14a84848203 0x1c743518317052e 0x4041f983fb0302) (w 0x1c6434e840f004a 0x2f604d80bd0e42 0x40626b88c90451 0x208c23d87cd0005))))))))) (q (q (q (q (q (q (q (q (w 0x162c2c482290546 0x26f420785310202 0xfcc26b84cd0872 0x26c34e83c307f6) (w 0x60618b82968203 0x8a635d82ad135a 0xf0c46a89ef0816 0x40404d840f004a)) (q (w 0x204c2b742918d3a 0xecc27f845b052b 0x941ee83850522 0x10a420586bb081e) (w 0x26c46a851b099a 0xa46080869d0786 0xecc22d895d0529 0x146c148850109fa))) (q (q (w 0xf7426688d50852 0x142404d840f004a 0x102c35d83c3017a 0x1ea2148c1010d3a) (w 0xa6c4f7809108d2 0x201c47483710d32 0x105c2f385db0a92 0xf744d6895d0162)) (q (w 0x1fc404d840f004a 0xab405e85090efa 0x40434e840b0d76 0x10b448c886a8123) (w 0x10544ab85b6852b 0xb9c2ed85c512fe 0x10a41a088130bee 0x141422d8361062e)))) (q (q (q (w 0xa5428d89ef0766 0x103c012853107ba 0x2f428487550562 0x1a7420586bb078a) (w 0xa8e048809b0202 0x39c18b832d0869 0xff431786990a36 0x162c1de838509ee)) (q (w 0x1aec14880910546 0x1b7c3be840b055a 0x142408087f10eaa 0x1a742078025017a) (w 0x24604d84ad07ba 0x5bc0fe895b0379 0x9429880ab017e 0x26c00182ad081e))) (q (q (w 0x13e42c582dd11be 0x26b41c287f1087e 0x103c0128317052e 0x2f620582ad0d76) (w 0x26b405e83b309fd 0xab435d8317052e 0x103c205802513de 0x4060a28928817b)) (q (w 0x106c482884d029d 0x175440385490bb6 0x118c0b780bf06e2 0x53e15686bb0f96) (w 0x3843e8891502dd 0x8ac048833f07b2 0x26c2b689ef055a 0xc5c3ee41bd9252))))) (q (q (q (q (w 0x10a4243848d017a 0x6f40a189e90322 0x15b428d89ef029e 0xe1404d85310006) (w 0xeec35d83af004a 0x4043f8858b05ba 0x24fa0a7c9290456 0xca428d86bb11ba)) (q (w 0x15b404882dd07a6 0x1aec01283170136 0xe140a780031252 0x1fc42c583bb075e) (w 0x604156414f8202 0x123c4f78228837b 0x53c1b38105077e 0x2f4357414f8136))) (q (q (w 0x53c04d82cf10fe 0x281c1d840bd8006 0x24404d80bd004a 0x132205ec1010fe2) (w 0xf542d28097027a 0xce449782df06fe 0x3720a7c40f0762 0x26b201cc0390486)) (q (w 0xc5c35d4229904e 0x244183830f083e 0x8a2121c2d7017a 0xe2114c6bb05ae) (w 0xe613880c50446 0x9435d83170451 0x2443f880bd029e 0x234415640c58136)))) (q (q (q (w 0x9412185c70a92 0x2443f880bd029e 0x8a64d680e10136 0x944f784690825) (w 0x2443f880bd029e 0xe411482718136 0x13242d582990276 0x2f4080847f056e)) (q (w 0xb7c16e809b0fe2 0x27a01cc09107aa 0x2441ea803908fe 0xaa41b940398136) (w 0x9412185c11002 0xca404880bd029e 0xe419b829904e2 0x40416e87f10136))) (q (q (w 0x116c01e413b935a 0x6c428281ff0a36 0xab201ec0bd0446 0x2ac01e816f017e) (w 0x1704400889306e6 0xa64138813b0486 0x40401c8329066e 0x1fc405e814f004a)) (q (w 0xe616e809b0122 0xe4138840b0189 0xc8405e85050766 0x2c41c88370807b) (w 0x88c2fb89ad0ba6 0x11b422d81d5088a 0x140427e80950a36 0xd94214842d098e)))))) (q (q (q (q (q (w 0xf414c82b709b2 0x102c1e682ad0d76 0x9408082dd0072 0x2443f880bd029e) (w 0x6f401240398136 0x2443f880bd029e 0xf64d686bb0136 0xc8c3f184750559)) (q (w 0x23d41e980e1066e 0x40401e840b083e 0x26c04887f1017a 0x58409c403d8072) (w 0x100c43784d108b2 0x1284236849b085a 0xa6c01c809587ae 0x2443f880bd007a))) (q (q (w 0xa544f740c58136 0xf4062813b8a62 0x1fc405e814f004a 0xf601c809b0122) (w 0x2f40a7813b0049 0xe404d80910fe2 0x1fc405e829b012a 0x25601c809b0122)) (q (w 0x1f8a062c49d0329 0x4ee03180671112 0x45c05580db01b9 0xdc15680f90276) (w 0x183417e83031252 0x31424186170932 0x2f40a780250202 0x25401e809b0fe2)))) (q (q (q (w 0xca41eb80e10942 0xde048803907a6 0xf4c25d80bd0a01 0x183404d80910072) (w 0xde01e8101006e 0x26c25d88c91251 0x24401c83d3017a 0x36e49a8002818b)) (q (w 0xde01c8037018a 0x1fc401b81431251 0xde04880390942 0x3e01b8101001d) (w 0x5e40c281fb01a1 0x8ac25d84c10a06 0x15400780a901b6 0xcdc01b800501e2))) (q (q (w 0x53c1eb83d30942 0x26c04887f1017a 0x2022007c03d0072 0x20dc44986030682) (w 0xc5c031830b0b82 0x8ac282845b108e 0x25401c80bd0136 0x1aec01e80030a62)) (q (w 0x3e494800f0816 0x264401bc47b0a71 0x14c427d817f02f2 0x125c44e858b081e) (w 0x1ffc41988c90782 0x3c26b89bd0122 0xdc1e440398136 0x258c0bd81770442))))) (q (q (q (q (w 0x20cc29883c10072 0x26c00780910ffe 0x13ac36d85d4806f 0x484070832906de) (w 0xf2423c83d707a6 0x92410182270442 0x162c1c28037014a 0x125c46483a3004a)) (q (w 0x26c26b89bd0782 0xe600780910ffe 0x227401c84731321 0x1ffc464858b0746) (w 0x125c01b84d7137a 0x24404d800f0782 0x24400787ff1066 0x1f6c3f2400f8136))) (q (q (w 0xe60948130806f 0x1f1201ec40b0d5d 0x135c46440558f52 0x14c403189f88123) (w 0x26e0ab8452812b 0x192052c8931289 0x84c47740a982b6 0x18c07381110156)) (q (w 0x2f634b87271246 0x1c444a4840f0049 0x1a5c39380e7017a 0x256c24440bd8006) (w 0x145c0c7821a818b 0x97c12240d1893a 0x1fd40e4836e81b7 0x262441940dd900e)))) (q (q (q (w 0x10b404f40918122 0x3e61ac88c281e3 0x4a634a87a70d69 0xc6403389bb0ac9) (w 0x4ac20f4131920a 0x103c396873d0fc2 0x101c38a412b8e62 0x1f7c0f8894f00c6)) (q (w 0x217c05785490b1e 0x164437f873b073e 0xaf41a8413b8cd2 0x4ee09d8002830b) (w 0x31e06180c70d91 0x1cba0d8c49b0f81 0x23942c1838505f2 0x6f608985650fde))) (q (q (w 0xa0e4c40f1145 0x6f418c864700de 0x6c439b86a500c6 0x24fa109c02d005e) (w 0x16ec05a82db0bd6 0x24fc00786b0816b 0xc442c185c11002 0x1c5421280eb016a)) (q (w 0x1ccc30486ff115e 0x191a05ac6c70e56 0x4c400780030a96 0x86e1c783690e76) (w 0x191c18c87d50b05 0x2d410d800300de 0xac00c80630426 0x1f1439b872f0d4a))))))) (q (q (q (q (q (q (w 0xb401781b10392 0x152419382f4816b 0xc3428485c70e2a 0xf6c1ea82d70fc2) (w 0x102c0e4872f00c6 0x14243f042138e62 0x22bc38a836d0437 0x1cc420586090dfe)) (q (w 0x22bc1fa88aa844f 0x245416b86ff07a6 0xca410980e10c02 0xb40158063044e) (w 0x102c0e4872f0d4a 0x15741c542278e62 0x227c16a882108b6 0xf4c18782e30576))) (q (q (w 0x224c3f782d70b06 0x3842b185650c02 0xda41a28213022a 0x1cd425680630652) (w 0x9c39587330e5a 0x102c39b872f0d4a 0x2d411383850e62 0xbc0d881c90f8a)) (q (w 0x108c39e4027805a 0x1424455811d061e 0x1fbc1eb86690b06 0x45c2b282d70162) (w 0x102c35281130c02 0x29439d41178e2a 0x4d4186800f0b82 0x10941eb85ef05ae)))) (q (q (q (w 0x1b1c395811701c2 0x1cbc35287370032 0x1c5410d87150816 0x9c30486ff115e) (w 0x18c3e280b50e62 0x1cbc352802b095a 0xb401781b10392 0x13c07786c88033)) (q (w 0xbe3eb83f8804f 0x384052c3170379 0x102c39886a500c6 0x2d62208019056a) (w 0x102c39880e70149 0x15943f788cc814b 0xc036802e822f 0x1fbc2c183190c8e))) (q (q (w 0x6439680630aca 0x2ac100411d8e62 0x6c60f281150dfe 0x2d40528715023a) (w 0x102c35280630d0e 0x110400c869d056a 0x45c0d840a586ce 0x2d639880630e2a)) (q (w 0x3c39d838f0665 0x1a9403180b5045e 0x1a743e2840b0e62 0x29401383670882) (w 0x55c3dc40278032 0x10b443887bd00e6 0xd9c01387370936 0x3c44c140278032))))) (q (q (q (q (w 0x21c42e486c90132 0x6439a849b085a 0xaca052c0270e5e 0x6402786c9012e) (w 0x9c3978339081e 0xe7c0cd40b5814a 0x142439d85910256 0x131c38a800f0996)) (q (w 0xb0401780cb0cd2 0x1cc36480c70b4a 0x14c1ee828d0532 0x260c2e683d5119e) (w 0x103c19c80a5016a 0x1cb439a80270e5e 0x21fc14c40198032 0x1ffc2dc4027891e))) (q (q (w 0x1e04168876880e7 0xe2435e40a58ebe 0x31e14d825c816b 0x32e31881611331) (w 0x912078c16301f1 0xf542d586dd0862 0x1dca07cc339081e 0x127c270411783aa)) (q (w 0x67c448830a823b 0x23b422a412b80c6 0x2b4136419f893a 0x48e12c8122815b) (w 0x6c60c7849d0dd5 0x20320dec38f07cd 0x72605783810416 0x22a109c0bf0ec1)))) (q (q (q (w 0x3541a7831f063a 0xe7c43384170836 0x47c137408b8416 0xe3c1b8421b84b2) (w 0x11bc39242278542 0x1b6413085ec8453 0xbac2fe42438eea 0x9a425284ab042a)) (q (w 0x1b64126824b0486 0x16941fc42158eea 0xc401585688487 0x92e10581f08063) (w 0x282210ec3950439 0x82412fc70f038e 0x3c3c286f702d6 0xddc45c416b845e))) (q (q (w 0x1a742cf840f0fd6 0x1dac0b5824904ce 0x6e432a8739035e 0x414117800f0dee) (w 0x5ae30d85090f0e 0x1bdc0b581b70c35 0x98611181fc82d7 0x3a094c1290ced)) (q (w 0x1efc3b5426f845e 0x9bc3c2849d10b2 0x1d82138c6f70efe 0x1bdc24e894912fa) (w 0x2b439c428d8d6a 0x165c11b82150492 0x157c2c987a110ba 0xa342b085630aca)))))) (q (q (q (q (q (w 0x236c0b582710cee 0x97c284826f0f0a 0x97c37b40ad8dee 0x8de1bb87e4842b) (w 0x251418982b90511 0x15740e181350ae6 0xd3430986150c32 0x217427a84ef01a6)) (q (w 0x166c2ce87970f42 0x1b6410482650b2e 0x236c3bf87750e9a 0x12c302425f8f0a) (w 0xc4c24982d90946 0x14d42bd806300b6 0x53414f853d0356 0x111c4a2814b0292))) (q (q (w 0x184c30a855d026a 0x13bc069834d0ae2 0x1d3436c87a11126 0x12e37b849d0eea) (w 0x1d8402dc40f0d39 0xaec4bf414b8542 0x52c4a282e70512 0x18542bb855d026a)) (q (w 0x34c1a685710c26 0x17043ba874d09de 0x7ac08886b481a7 0x2b42b1814b0892) (w 0x1e5c3bf826f11b6 0x142402580d30c3a 0x236c3c2877f02d6 0x2b40e281c104de)))) (q (q (q (w 0xe409181288097 0x15243f587e50ed6 0x12c27a86270c4a 0x5ac3c3874f0eee) (w 0x97c39c878511b6 0x9bc05682310382 0x16c47f40398a12 0x7a41398677024a)) (q (w 0x1ce401c82030416 0x5ac28481c104be 0x2b4118826f0f0a 0x84c3874039842a) (w 0x12e37b81c7081e 0x1c3c0d5815f0071 0x1bdc089894900c6 0x3c11b403982d6))) (q (q (w 0xd9c01c855f0bb6 0x1c94205876b0a62 0x1bdc0c4818f0b0a 0xc5c48b861a8073) (w 0x16c4245405b8dee 0x1fbc02d877f085e 0x14c402581110aca 0x161401c840b0ed6)) (q (w 0x8d41fc87248073 0x1c3c2a181f3037e 0x12c08a81c70ac6 0x6a40d280630292) (w 0xe407085310dee 0x8cc093878480b7 0x63c2cb8725001e 0x454028855f0e1e))))) (q (q (q (q (w 0x1bdc3a780630342 0x218c3c240518072 0x1c940078233046a 0x1bdc0e384550e1e) (w 0x89439c805b00a2 0x14602580390232 0x62a02dc21f0c35 0x6ac03188d7046a)) (q (w 0x1c3c30d81770f9a 0x144101804b00b6 0x195401c85310dee 0x1c941af86f680a3) (w 0x45202dc03901ce 0x18c0d281bf062a 0x2b622a818f07f2 0x169c42d870f017e))) (q (q (w 0x1bdc26a80e108c6 0x1c9420787610a62 0x16c30d803901ce 0x14632a80510d2a) (w 0x16e16d83870759 0x106420d804905ca 0x157c3f785db0612 0xa7403389050aca)) (q (w 0x103c0258761134a 0x1dd43a6805100ea 0x126205876b0072 0x106c01f82ef00b5) (w 0x176c03b83090832 0x15942af854d0fde 0xfe18c8067120a 0xfc32a81b90c35)))) (q (q (q (w 0x103c0258761053a 0xe437b87750e9a 0xfe0d7840b0ed6 0x8cc11440498092) (w 0x14612480e10dee 0x1c9202dc043011d 0x86c39c4075874e 0x4bc34a8581134a)) (q (w 0x11bc39280e7046a 0x103c38787610d3e 0xe407086f7038e 0x1de33b840b0ed6) (w 0x5dc3ef80630ab5 0x1ddc00b826d0e1e 0x12403b408f8dee 0xfe2028c03900a2))) (q (q (w 0x81c43d800f037e 0x1d3c41d870f015e 0x19dc01c80e10dee 0x1de30d803f0092) (w 0x1fac387808b03dd 0x12c3fa87a10aa2 0x165c2cd859f038e 0x1dc3c28909042e)) (q (w 0x1dac37b87750e9a 0x92402486770816 0x96403a404b80a2 0x144025873904aa) (w 0x14642a804b8072 0xf9c2f3854910a5 0x1a5420787610d3e 0x102c3b5805104a6)))))))) (q (q (q (q (q (q (w 0x2bc02587870c36 0x12433b80170e1e 0x13c4289841680a3 0x157c1cf87a10bb6) (w 0x23c10187850ac6 0x1bdc028826d121e 0x12433b840b0ed6 0x12c3c3861b007e)) (q (w 0x1bdc2378854807f 0xe6025803901c2 0x107410b839f03ad 0xe412480770f0a) (w 0x12c3c3803f0e72 0x102c3b580490cee 0xe637b86af0d6a 0xa9c011800105b5))) (q (q (w 0x20841f7856b0b6a 0x246c1cb83e51302 0x21743f5841b0832 0x165c2ce859f106e) (w 0x6c442a4001862e 0x254449e40238846 0x1cd40bd85b8807f 0x63c0af849f034a)) (q (w 0x20f448b4049802e 0x16e4323831b120a 0x230405586f100da 0x73435280490bfe) (w 0x57c2b487350e5a 0x1b22024c017031e 0xfc04b893310de 0x63c024881507f2)))) (q (q (q (w 0x4aa01fc49f002e 0x1ee2024c64108b6 0x12e00b89cd0306 0x1b2c025817f0f71) (w 0xfc176815f002e 0x4fa01fc0170dce 0x1d74088404b8936 0x1d61e4803880a3)) (q (w 0x247203bc5c90071 0x20940f0408b84aa 0x1e84279408f84aa 0x24543fe85630886) (w 0x1d2c26586a9021e 0x6ac12b806100c6 0x9fc101808f047e 0x2c008833d0ea6))) (q (q (w 0x5414282830c56 0x143c198866d0166 0x1c0c020825504da 0x18607080170116) (w 0x34e12087cd0b71 0x18c0df837d0d51 0x23c03081ab1056 0x143c198866d01a6)) (q (w 0x9541368203104a 0x18604580170e06 0x26f43a584cb02d9 0x19b419e849f0166) (w 0x18ac3a9833100c2 0xa0c00880150e06 0x9b404582850016 0x95428780170082))))) (q (q (q (q (w 0x440db87f88023 0xa14140853e8023 0x4400b840080c3 0x22e001801184aa) (w 0x23e150831911bd 0x17a069c43f0b71 0x132401c405f87e6 0x102c1f987f2821f)) (q (w 0x4a6228874a8247 0x122095c83111dd 0x4542b2885d0fde 0x18c18d812b0156) (w 0x1adc0368657035e 0x2fc2e687628093 0x195c39d89fd0257 0x69403680530dea))) (q (q (w 0x91c1668753035a 0x1de435b82450492 0x2412097c8b10e22 0x91c0df812b101e) (w 0x14c0a487110d6e 0x5d426a86570352 0x4bc458800502ce 0x55447b4053893a)) (q (w 0x1e4a095c6f311de 0x4be0d781a300de 0x1d8a016c02d08a9 0x1f9c05f81359306) (w 0x68c09780630056 0x22c43888779005a 0x4d2015c2450492 0x184408a81e50156)))) (q (q (q (w 0x23bc2cb88430abe 0x1de401581af04ce 0x91438886b70492 0x1de4095873b1162) (w 0x1d4c12380530fae 0xb60ae85688057 0xc6c2ec848d13a1 0x4bc016806f0cae)) (q (w 0x76400b815d0e76 0x1c015842f0492 0x15642d4402d848a 0x6e40564053805a) (w 0x1adc0388763017e 0x149c477833b10c2 0x10bc23389d1093a 0x16a40e687110056))) (q (q (w 0x10bc4f48053005a 0x23ba015c2470056 0x17fc0ec402d90c2 0x91c038800d0062) (w 0x1b2c24e87cd005a 0x15040dc815702fe 0x14e0c788ef0056 0x1b2c02980490bf5)) (q (w 0x23bc2a0815702fe 0xae0c7802b005a 0x1cec2e185330c15 0x27407087790dea) (w 0x1d4c015823b123a 0x16a403786570d6e 0xb6015804f013a 0x6bc37983cb0e75)))))) (q (q (q (q (q (w 0x1adc038800d0f1a 0x12743a9877900c6 0x924015804f01c2 0xb60c7802d0482) (w 0xb403780f50b51 0xe2016c02b009e 0xa743ec4049859a 0x13e035810d01c6)) (q (w 0x1b1c25683170659 0x14e207872f0e56 0x14c056c31711bd 0x103c398872f0f8a) (w 0x1412029c03f0e6e 0x643dc822b108e 0x1cec33480030a62 0x38e1c2838f0722))) (q (q (w 0x39c489829b00a9 0x14c442388610e2a 0xc3dc840f0e5e 0x14c37f80bf0032) (w 0x1a94207872f0d0e 0x103c397873101c6 0x15242ab40538816 0x1f9400185e70356)) (q (w 0x6e42e740558a62 0x14c43d540e38a62 0x212c1f088a0821b 0x73c3cf85d50c4e) (w 0xce401c412b8072 0x4d62628038825f 0xe209fc4c30071 0x10b401c414b898e)))) (q (q (q (w 0x59e3eb8038829b 0xe20b5c4c10071 0xcfc01c416d89b6 0x60e0e7803882f7) (w 0xe20c4c1d30071 0x173401c418b83a2 0x68e256842e8343 0xe20e0c8d30071)) (q (w 0x1ea401c41c589c6 0x73e2f88038838f 0xe20e8c5210071 0xb1401c41d385f2) (w 0x7861f1803883b3 0xe20f4c3550071 0x144401c41eb8bba 0x856256863e8427))) (q (q (w 0xe210dc53b0071 0x247c01c42258c5e 0x8ae36e80388453 0xe2118c98b0071) (w 0x16401c42378b56 0x8fe4c1803880b3 0xe2081c1030071 0x28401c42458806)) (q (w 0x91e44080388143 0x215212ac8d50071 0x103401c4257895a 0x97e25682be84b3) (w 0xdda107c20f0071 0x27c01c426d895a 0x9c61d88038813f 0xe2139c3570071))))) (q (q (q (q (w 0x7c01c42838c42 0xa164588038803f 0xe2144c4ad1405 0x149401c428d8d96) (w 0x80610080388523 0xe214ac37b0071 0x53c01c429f9066 0xa8e22f8038829f)) (q (w 0x28a153c4ad10e5 0x113401c40a3895a 0x9e01380388553 0xe200cc0190071) (w 0x24401c4117822e 0xbe01780388123 0xe2152c2a50071 0x3e401c42b3917a))) (q (q (w 0x8e256802281f3 0xe2025c04b0071 0x187c323403980a6 0x496092821880a7) (w 0xa10cc31711f9 0x5340d842b58a2e 0x47c12980da856f 0x47e07088ba81b7)) (q (w 0x1ed421484cb0455 0x9cc14d870d128a 0x45a129c70b03a6 0x52c4b3852b0132) (w 0x1ed42df84cb091a 0x1c340be859108ba 0x20bc1298027074a 0x1c2c1fb83fb025e)))) (q (q (q (w 0x1e842ed87970e06 0x1c441ee84170bbe 0x2341a4893e822f 0x8fa0bec807062e) (w 0x7ac03b809f0132 0xed431688ce8133 0xea444d81c507e2 0x7a403b812f081e)) (q (w 0x9c4496852e83d3 0x2641ea80770476 0x7ae097840f0e16 0x7ac38987b707cd) (w 0xf5434180e10d42 0x103c1c180ab10fa 0x7a43838385025e 0x1c0c385809903a6))) (q (q (w 0x8a445386c083d7 0x103c38188cf0746 0x26403b8189025e 0x2254096423b8e16) (w 0xa40ce80810106 0x44c05580630706 0x176c2af86a10222 0x8a414a8385082e)) (q (w 0x102410d82fb0602 0x8ec07080f301ee 0x264097840f038a 0x73c1ee84110e16) (w 0x53 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,794794986386184669122188034077),(1,174),(4,15302197383),(6,9866182799),(7,2039994),(8,1139528366422450351),(9,15302197395),(11,1581239),(12,105562713768000),(15,9335174024059965218930),(16,1139547610359202005),(17,8338941745593830342771),(18,14362820694),(19,8523422702079556730994),(20,623990092263069139660245311542),(21,1116995523670392952),(22,1116995523670302840),(23,58639802121807688792850546),(24,102816082485383),(25,1121523315976364201),(26,15503081502),(27,463924093839401042),(28,1004408280489803840),(30,1843375),(31,15503646784),(32,14362787926),(34,9335079445720152088721),(36,842266599142613106),(37,1040449172807925874),(38,13624279181),(39,16617317571326146502109417614034034703),(40,389297484450790414671770269821276755476486),(41,9150449851753615007760),(42,552174456382098576308473094175),(44,118208976740466),(45,34457485285851971472023567),(46,4464630036426218209367),(47,139103322128538),(48,13087760559),(50,1121499123901980838),(57,139102986330280),(58,1139547610090487922),(59,124259243802738),(60,65288783350142316842197135),(63,1139534415682797776),(68,86448526675474818955157523),(69,139102583791803),(70,8376917447770183825685918350065698),(71,3800466176732372844561),(72,139104932790386),(74,122607359049743),(76,8412733229337324994674),(77,74961924229805188339589289),(79,124255217016946),(80,1099002566376079474),(81,13087752307),(82,106394622747099001271402576),(84,9187518983037966016681),(86,436897548205604886),(90,554661820739554943554306932761),(93,544992186270679065),(94,86447346691911527884062751),(98,1026921332099719318),(99,12618469216075332902937),(100,824242854582894678),(101,9150657044280012824711),(102,8523395679382683443335),(104,1441254696840339512),(105,16443138216),(108,7627032798534148470356282938957846),(109,8412584595154512593041),(110,1022573837773095336522956595222),(113,8412719697646983454862),(114,26297162157928486757777430),(118,188030850195478),(120,74962182506741865597026439),(124,614086571727276543194449461362),(126,460550267830307604527801688089),(128,16913309882),(129,1139547610426032242),(130,225),(131,12618090908758831423510),(134,8523400165387843002538),(135,124258908258418),(139,42041865953991848622010257022760190006),(142,1040455772025577647),(143,120959835725851),(144,117659959230487),(145,16980385987),(146,869295894897565841),(147,1441218405574606903),(148,130857454559334),(149,3793263718511453111298992850067481),(151,14430134386),(152,3800466176178858934289),(153,849264348114804446113095409689),(154,134155586650226),(155,873790146729820294),(156,873792345753075846),(157,614076294640189571752417296415),(158,124804368777350),(159,134155586912370),(160,1000285777286411091199117246489),(161,873791246241448070),(163,1597608),(165,134154512908402),(166,15504007282),(167,990910679707304050),(168,100616656593031),(172,1121499123834757255),(178,71939609680754869359984774),(179,7158178972145177116786),(180,75264192524140601371189414),(181,124808731189362),(182,139104664330354),(183,138550948839478),(184,29233222134314316329596799643072931737703702249482),(185,1860035030454779974),(189,14161174642),(190,8376924878735518989268205028524066),(192,436896997308620825),(193,102816619585650),(194,136128400686889749762659555718424179056646),(195,15237537589268316872726),(196,102816350888050),(197,100617327632498),(198,102816284008587),(201,1071980969685639307),(202,102266259726474),(203,1121513967376064598),(204,589318098501998861084173492375),(205,4464634536726975152184),(206,819734300642762767),(207,1026926830463344782),(208,118211057238130),(209,15436898419),(211,8782872670736649928469865226821654),(216,138553633235119),(217,8781690634858845749391),(222,12987070844371909402653),(224,1017928977057505394),(225,15089887047994768236578),(226,9298276030116244635762),(227,127558852591730),(228,4464359791307088150553),(229,1522279351851835410),(231,124259646742642),(232,139104060350578),(233,118761685827698),(234,102266796662930),(235,4612231005115496538168),(236,999910180501217394),(237,9335174024610325127337),(238,4464634536726975143992),(239,16913375453),(240,9150625517431609147506),(242,1288077325875011598),(244,564568970524953864401329807474),(245,68312426344001764324163638),(246,15054083459546891345990),(250,1135044007845879987),(251,15033565265),(252,12550717582),(256,842273745968218226),(258,1139516820946133137),(262,1441187618846318617),(263,124257096065138),(264,1026942225639629000),(265,1135034113382236274),(266,6899902032168378056819),(268,53332220133446),(269,68311208710241123220471862),(270,12618117929805699014681),(274,1044962121505898610),(275,12618117938603604238358),(276,118761685311602),(277,134155586953330),(280,138555109695602),(283,8338874179505261527154),(284,129757540212911),(285,75263971167705968621273142),(286,1071983718196101225),(289,58639802121807689665298566),(290,127007150391410),(291,69823694294472646213025906),(293,11437526291493953937430),(295,2398342472748662759446),(296,842274297670353043),(298,134155922456690),(299,16912957555),(300,69521647356566916182851698),(302,12618009843414642122777),(303,6863017558368448749683),(304,1121496924475826326),(309,1121499123901980847),(310,9150593984536695955545),(311,2039867),(312,120960709116018),(321,107214867447922),(322,842273747041992818),(324,6863013051470286495859),(326,127558852329586),(328,56524034345510701504708722),(331,3579060207452397232153),(334,53332153016342),(335,1139547610224590962),(337,118208037216370),(338,102816619257970),(339,15369453683),(340,842273747377660018),(342,16912957470),(344,16912957541),(345,999917878961684594),(346,1441258545936343096),(347,1135034112241164402),(355,8781690634857973473415),(356,226505905602577),(357,8597196170325365694617),(360,1585333595798167632),(361,56831271429370115310145688718484455455),(365,181424519471114),(371,197369317138502),(376,999917328870719511),(377,1026940026280878283),(379,130857051988138),(386,238054401105946),(402,1585320400987488281),(406,2312449739784081361135498709712919),(407,4464634540575601393744),(409,53332220100622),(410,8560117965864955469854),(417,1121523315305160857),(421,486432745187573774),(425,5131994359914411246737367526473750),(433,183623139598350),(442,74961665606027007807062046),(444,7626953570371634206016490371997718),(454,102266796138550),(457,1117015867252736089),(460,123314123386405014953541657),(461,125356607864982),(462,11806956645352944967740),(464,9298230976523355111558),(475,55012581810496695578968118),(476,127005942538418),(500,931005871429933259521228963936),(501,1116992773347090489),(502,307039356319737415769300418588),(508,102816284008602),(514,3579060207452397428761),(526,4464548965583463874585),(528,163425615864559321056148537350),(531,1121496924475957398),(533,14942159955973048975366),(537,12215189558),(538,3579082725447916797974),(539,15089733908562725388294),(553,74961924229805188339589286),(554,102816149790862),(561,1004398935513636999),(562,1860019085119840278),(568,136355079848104),(570,38484987559953),(571,837748700226207770),(584,8412728729038313152706),(586,1040432681274515591),(595,86749762600709384632279065),(602,3247018808625449869326),(604,1040455770481967273),(607,130845172359183),(615,12550619197),(617,53332220133390),(623,106114214731921),(627,202325776408593),(628,37783396438947093528903760),(630,8523413698177427456135),(646,1026943323003469839),(653,138553901662310),(654,1837652272113909830),(667,4827785482278861670450123736801302),(671,124258371461295),(673,3449143),(674,8781695141208057913558),(675,3514655),(676,3547423),(677,842269348726972551),(679,1121515067961442473),(681,3514649),(682,3547417),(687,3383583),(691,136903694680231),(692,102816082608270),(698,8228094636420488282251),(700,1121523314097250473),(703,1589801458478759958),(705,1504258906229702670),(707,80273610948675),(709,9187505488733100589209),(711,3547447),(712,1116998272919207993),(714,13872496542763082063959),(716,233653200756753),(720,3547457),(721,1035908187906162790),(722,873796744135131270),(724,1116972981198831736),(726,8486502191235264069766),(727,6530440169056389742606),(729,138548666589208),(732,15302287528),(734,126458267099283),(735,59380608016472),(738,3514703),(743,1071982067385172110),(745,3514711),(747,1892567),(753,4464630027627306311705),(754,1040432130981970062),(756,130881457249631660283256854),(761,120960373448843),(762,15302221992),(767,1040432681274695830),(771,139104194674893),(772,3210102802481504575502),(775,15369650290),(776,1116971880478400527),(785,9150593984536695742522),(793,15168258235),(794,139101979762863),(805,1532075),(812,138548129792015),(816,684627416971264024),(817,1504325430508339214),(825,11275534360),(832,239),(841,1035930179346415643),(855,1818799),(861,138553499009120),(864,819735405792378934),(866,837749804301860922),(870,27649646680),(871,19261038680),(872,14362673238),(873,1008886590141939808),(875,69521499733015900289843230),(880,16912810108),(882,183624952004622),(885,138554438860970),(886,68311208714765065155330182),(887,130857722790027),(892,12483625018),(893,1071982067452338344),(898,23624097889),(909,8265105217604838694970),(931,13023667059206975119382),(965,436889847865720846),(967,183624952004678),(968,8781695141208057888968),(970,1116998272918429726),(971,3383655),(972,2629919),(973,1117019166458323040),(974,2398328957551734112270),(976,3449209),(977,125356675096744),(982,126449676247070),(983,1376286),(984,4464575989931013840921),(985,4464634536726706651192),(989,824256600088977543),(990,8781690634858845749382),(993,59380608016476),(994,1035945574924869696),(995,1071952929722081295),(996,125356876300442),(997,828762948495417479),(998,1071958427885191337),(999,11476090910),(1001,15973843139),(1010,23623114840),(1012,963850593868234838),(1013,3514721),(1015,3481935),(1016,16913031354),(1019,36574286156372784414244886),(1021,1544765462205054998),(1024,3449175),(1025,2810143),(1026,1292581477405999126),(1027,3383639),(1029,1026937276897755330),(1032,3247018815225808371782),(1035,1139536064882999490),(1036,9150593984536427307062),(1037,698098628870529038),(1038,9150593972441799458873),(1039,139100771704989),(1044,9150422813657874776121),(1046,1071959527463968934),(1047,68916963067816319242567830),(1050,79169199677470),(1051,3383631),(1052,1071959528067948713),(1053,75263860392666485421891753),(1055,136351925117048),(1056,2941271),(1058,1044962120432017583),(1060,138550747488286),(1061,12618117929806504124441),(1063,130857387450534),(1064,292764764185214993),(1065,1288132309106810902),(1067,202317119365137),(1069,842274297670213779),(1070,3481969),(1072,102816082632846),(1074,1693488165703065656),(1076,15101214925),(1077,130857051963560),(1078,13872496542762075086873),(1091,58639839069350577686372486),(1095,1040455773703315625),(1097,3449191),(1099,999917328870465671),(1100,113643491624268673533354039),(1101,8412728726839155589314),(1106,616566078620208645728298672294),(1107,122059885076619),(1110,86749762600709384699387960),(1113,21542740056),(1114,1135033558256771143),(1115,103674724075314193145274424),(1121,9150657044280012767398),(1122,1585320401323089945),(1123,1044962119425318983),(1124,136905573990569),(1128,1288077324264357913),(1131,2066283061724846407694),(1132,1135043460975263849),(1134,188572754444368),(1135,3579064714900986707990),(1136,1004414329884655786),(1137,157786428866640),(1138,3579064711049407315982),(1139,105565599539264),(1140,1288061931101593622),(1141,157232243359761),(1145,23623114844),(1148,1859752),(1149,15302197415),(1152,102815746965565),(1154,157232243326993),(1158,3579064711049407315990),(1161,3247018808625449877526),(1162,3247018808627060531226),(1163,12323465468970580385872),(1164,9187550532427432263849),(1168,105565599457344),(1170,1026921882392518791),(1177,8781474434036232544391),(1180,111611772813446),(1181,1121523865061089449),(1182,1040432681274720431),(1184,1040456870597681302),(1185,544999333096521784),(1186,1612355193965133894),(1188,1288077325875011610),(1190,71938244446040934288015515),(1192,124806986326186),(1193,1892574),(1194,136904432885943),(1197,824254950418882710),(1198,9298122867041077305433),(1199,12483625075),(1202,6973162020228349214734),(1204,360326455177199633),(1208,11437373169657520209951),(1209,15033761888),(1210,963872585039691799),(1211,1012735900393173226457181380626),(1213,15436415078),(1214,1949911),(1219,122601989398551),(1223,1396207697397170198),(1227,837770698042949747),(1229,96768768483467),(1238,138550948593688),(1239,12322888965331752198158),(1240,123157785501792),(1241,12483190814),(1242,102264246001680),(1244,102264782872600),(1248,1504258906229186574),(1249,8781690635959163076776),(1250,16980418785),(1252,7158178974346951868550),(1257,9298167937122211668057),(1258,126453501706321),(1262,1117015867252867161),(1263,126456320385126),(1264,136351925076083),(1265,869290946692645017),(1266,4827785482278861670450123669446678),(1267,58034047809302028981575737),(1268,15168037003),(1271,1135033562417520711),(1274,8412719700945518542998),(1278,292766963208470545),(1282,117657945956491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfec2f38305105d 0x7a43838029082e 0x86c3508229070a 0x4bc207870301ee) (w 0xa61ee870b0132 0x103c1148385022d 0x8ec0e283f30e0e 0x3e2040c12f039e)) (q (w 0x8ec04086c100b2 0x1c2c04c80770312 0x20407080288103 0x20610c87068053) (w 0x86c114838503d2 0x7ac16b80f70536 0x264014827107aa 0x4bc207870b0e06))) (q (q (w 0xabc12c80808053 0x1c0c1c1829b0556 0xb5c097840f0e16 0x206114838504e2) (w 0x41438387050451 0x1a84088855f0bb6 0xf5407080810156 0x202a040c40f025e)) (q (w 0xacc0a582c306ba 0x1b0404b809d0706 0x9c41ea80570102 0x4bc207870b0e06) (w 0x6742a586e280af 0xbc4350829b0666 0x4f43508897086a 0x3840b781d901ee)))) (q (q (q (w 0x103c40b82110342 0xc5c1ee8029025e 0x1c2c02b84910e0e 0x1022040c3850e06) (w 0x1c1c1ad80fb022e 0xeac1c287030922 0x103c02b8081051e 0x13a438640838e16)) (q (w 0x1a0c1ff8713004e 0x1c1c18b83dd0106 0xa3c1c287030922 0xeac388870b00ae) (w 0x23cc38340818102 0x176c284871307e6 0x1a8434188e90abe 0x1b0445382a30dfa))) (q (q (w 0x8a402b83dd012e 0x103c04082b30156 0x10dc1cc4083825e 0x105c188806b00d2) (w 0x1fbc2ed8307061a 0x5ba04ec5650abe 0x1bf4474868307fe 0x1c2404e86e3005e)) (q (w 0x15c1ee87010d7e 0xb5c0e980ab0536 0x1a840618665010e 0x68416f8029027a) (w 0x103c15987030106 0x5ba014c0810452 0x1c1c1f986e3005e 0x20c0d082df0052))))) (q (q (q (q (w 0x20411480570e06 0xbe00788188053 0x10438086bf065a 0x15e18b84110052) (w 0x1d42ed881902e5 0xb9410981cb11e6 0x172c16d82e1050e 0x25dc16b80470b76)) (q (w 0x1c0435f878f0616 0xc5c20880290082 0xbc3f24047829a 0x1c3402388370bb6) (w 0x2dc208802900ae 0x1c1a017c0290082 0xb2a017c02f020a 0x752023c40b07e6))) (q (q (w 0x132c12a813502f6 0x11c3838317065e 0x5bc081871103c2 0x5341b581210e16) (w 0xa8438681c708b6 0xbc14d80290082 0xa4c21d87908053 0x14c410f86fa805f)) (q (w 0xa2c2388128808f 0x10e401740578a62 0x8844aa89c2805f 0x8e4001402f805e) (w 0x10e44e2810100eb 0x10e403a4081887a 0xdc4bd4075887a 0x1b444ee8329044a)))) (q (q (q (w 0x3c153822b0c1e 0x10fc149843900ea 0x2043b381450876 0x1d64e98788806f) (w 0x4d2040c8dd06dd 0xa6c22780e5037e 0xdc14c40838292 0x2de01b82f2813b)) (q (w 0x4a061c0371135 0xdc0044013806e 0x39601b858a8013 0x1bea07cc0370b71) (w 0xdc49240fb806e 0x41601b89408203 0x1f2208bc0370735 0xdc2fa4129806e))) (q (q (w 0x51601b87a2825b 0x27d20a5c0370a19 0xdc2e74173806e 0x11601b80448313) (w 0x3120d0c03711f5 0xdc14f40c5806e 0x9e01b8026838b 0x38a0cfc037033d)) (q (w 0xdc06d40e3806e 0x26601b809881b7 0x92a01bc037008d 0x19c33140478166) (w 0x2fc12741c78c9e 0x3540c280d68397 0x103c35740d585d2 0x1cfc05f80ec830b)))))) (q (q (q (q (q (w 0x74e20780ec839f 0x19aa0eac00f0ea1 0x7663248743008a 0x21040f0c1cf0d4d) (w 0x9dc0078751128a 0x30c0a741e984fa 0x1e3c3a1886907e6 0x7a42fb812f0b8a)) (q (w 0x14243a88755128a 0x9dc38b850b001e 0x1d2413e827504f2 0x53e35786e88187) (w 0x174c0f041e9881e 0x20040f041eb83d2 0x15a4031830d0b82 0x7a406186e904f2))) (q (q (w 0x7ac2fb844b0292 0x30e3a4827704fa 0x81c033878f03b1 0x17440d386090fde) (w 0x1a9c0e780bf0baa 0x9dc39f80110e56 0x127c13d827504f2 0x30c2eb86e90186)) (q (w 0x1c5c0c785070eaa 0x230a008c6e90a16 0x63c08184b90342 0x40e0a6849f056e) (w 0x1d0c187840b00fd 0x9e413b878f060e 0x78401385d10fde 0x14243aa80990c0e)))) (q (q (q (w 0x9d40a681030e2e 0x44374849f03ce 0xf437440118186 0x1d440558260804f) (w 0xe441c780ed0cd6 0xc5c2e088111002 0x9ec13c82770f1e 0x60c39f80110e02)) (q (w 0x9c3a180110e02 0x20441c781d480ff 0x9ec13c8277062e 0x1cfc03f80270e86) (w 0x161c16f886a80ff 0x126c0a6820f0066 0x1c04097840f019a 0x23a434440338022))) (q (q (w 0xa9415186a70e2e 0x103c2d685870156 0x4438085bd025e 0x8a41c282188133) (w 0x9c3a1827904ee 0x26403f40c380fe 0x1d0c3c785c70a92 0x30c13b8279004e)) (q (w 0x912019c07f0066 0x83c2c3805905be 0x25143a480cd029a 0x170444980330ea2) (w 0x9f413c82770f1e 0x9c3a180110e02 0xce03f812f081e 0x1e3c2e0880103a5))))) (q (q (q (q (w 0x1663a1827904ee 0x142c38b818f02e5 0x2ac01980110e02 0x460a786e900b2) (w 0x152413487c70229 0x9c00840338b42 0x1bb407a81368023 0x9e0ae89e900c2)) (q (w 0xc5c33380451361 0x3844d982d311a2 0x28c12b850b0d86 0x17142fc854905ce) (w 0x215c4da85f70ba6 0xa8422487970c06 0x3c4f0845d0292 0x212c4d940598022))) (q (q (w 0x11402f86670652 0x278405182570a16 0x25dc0f64045801e 0x9b418b8595044e) (w 0x26d402c80451362 0x174c301861d10ae 0x11242fb87970b8a 0x2784012845d0542)) (q (w 0x3c38a80870b7a 0x57401386c30d8a 0x27a400b850b0292 0x11600884410346) (w 0x27844d8826d00b9 0x61401e8025001e 0x1bb440d86ac80b3 0x7dc3ac806f0542)))) (q (q (q (w 0x6bc01e834b062e 0x69424682d700c6 0x8e429f897d0ad2 0x27a40228059031e) (w 0xf622081a3093a 0x1163b7808b0e61 0x2b202cc49b02c9 0x38c04a405f8f8a)) (q (w 0x564004407f80c6 0xf44ea84a8810f 0x6bc089856510ba 0x15a40d2848d00c6) (w 0x68c24e818f0472 0x99c0cc8900812b 0x80c2cb81fb03fe 0x6bc089879d0abe))) (q (q (w 0x63c2b481a500c6 0x12740af884f007e 0x159422d85988133 0x26d414d88eb08ae) (w 0xfc0af809908ee 0x277a061c49d0a16 0x3b606180cd807a 0x68c07680270129)) (q (w 0x1b9436940958186 0x1ec376802301ea 0x1fbc04a854b00fa 0x18c16b81130aca) (w 0x63c2b4853f034a 0x3344f4849d004e 0x38c0d540238346 0x188c18b88e500c6))))))) (q (q (q (q (q (q (w 0x6144a9840b1362 0x254285815f093a 0xc0118099001e 0x105c259857e8047) (w 0x1ee10580af0336 0x1f6031813703f1 0x62203dc39f00f5 0x20e204ac49d10c2)) (q (w 0x14c441640c38a62 0x5342a2891881db 0x2ac0ff81208227 0x56c0b48456825f) (w 0x53e23585310442 0x30c0c785671149 0x219409a41598a62 0x6fc0a4814d051a))) (q (q (w 0x150c3d081ef03e2 0x63c47c86ea826b 0x246048853102b2 0x5761c28003001e) (w 0xa6c0a6815708b1 0x7dc23a89c1014a 0x15943f780670a62 0x193c475855f0bb6)) (q (w 0xb5c0a6886a82cb 0x7dc0e389c1014a 0x1fbc2ed89b102ca 0x19c47585650abe) (w 0x1a3c327800f01ce 0x9429886ad0e3a 0x2962058003081e 0x5ec09f80d3021d)))) (q (q (q (w 0x15c4f488c3026e 0x14c4220814d0196 0x1a4c1c788e480af 0xb4405e40d38f02) (w 0x171c41b85490bb6 0x34e2c180d2827f 0xa84073832d1225 0x191431e8639071e)) (q (w 0x34c03386110ca6 0x103c012813f0022 0x23a0b2c40b03ee 0x1a6c31d838f065a) (w 0x940b286b30d6e 0x4420581f7081e 0x53404d8056811f 0x294001840f011e))) (q (q (w 0x97c144803680af 0x19c4da40378006 0xfa047c9b301a6 0xa6c1c6884509ce) (w 0x26d4033836303ca 0x179c2f0854910ba 0x23c4d9826d0836 0x26cc09f802503ee)) (q (w 0x294001840f004a 0x3c02b840b03ee 0x1ac215814080af 0x3ac1068171049a) (w 0xfc1ce811501d2 0x1a2c34180b1121a 0x19f434886850cfe 0x15242d0840f004a))))) (q (q (q (q (w 0x4420d85e70aaa 0x24ec0bc806480cf 0x83c3f4408f8442 0x1de0b3821b00ee) (w 0x79404dc0630129 0x34e1248126814b 0x3a6093879903c9 0x25da093c01107d9)) (q (w 0x44210413f8022 0x236008808c8283 0xcb20b2c01102e1 0x4400041698022) (w 0x14600880508003 0x5f2027c011009d 0x4406a41718022 0x35620782468023))) (q (q (w 0x214a065c49f0195 0x3c3c441798162 0x15242aa8165042e 0x24342f380eb0b42) (w 0x257405883170836 0x9436f877b0cf6 0x5f600b873d045e 0x216c09b81f50319)) (q (w 0xc11187cb00ca 0x6141378728830b 0x152405241858eae 0x69e3f285e70333) (w 0x217414d823d0955 0x1542f08297035e 0x15629887e5062e 0x6fe45a809b0969)))) (q (q (q (w 0x1ae43b2895d034d 0xdc40cc85d4838f 0x68c0d84199817e 0x1c4c45a819902ba) (w 0x71c1a186e0839f 0x71e3b787130006 0x1ae420781a70ec9 0x71c1c2840b0ede)) (q (w 0x1c4c0078003039e 0x102c35c840f0eca 0x57c0178064838f 0xc3b28531037e) (w 0x19ec4ae817d0e52 0x1ae420781c7030a 0xca032c40b0ede 0xc9445a85e702be))) (q (q (w 0x2c400b873d052e 0x14c433d8217062e 0x5c39e87890eca 0x236446381ec82fb) (w 0x13d40f181c308b6 0x1dec3d9826504d2 0x5c39e87890dbe 0x15d41198728830b)) (q (w 0x92405585a5121a 0x57c1ce85ff0772 0x61410187cb0eae 0x176c40385df0f42) (w 0xc5c3f285e70b42 0x1cf4001817d0eca 0x1dbc0328075002e 0x5f620786b90816)))))) (q (q (q (q (q (w 0x1e0c2ca805d02e1 0x176c2ef87a102fa 0x1e243b286df0fca 0x1dbc207806500ea) (w 0x37409a417d8816 0x106c3d985db0bbe 0x3763b28713017e 0x19ec0f281250cb1)) (q (w 0x82410585490e7a 0x1f9406e85e70406 0x1ae43b28003062e 0x19403a87890ede) (w 0x102c0be8713081e 0x37445a80ac81bb 0x1d40be8713017e 0x1d9435c876f00ca))) (q (q (w 0x4c2032c40f0816 0x8241bc40dd817e 0xc601885fe824b 0x2241b8801d00a1) (w 0x154c2a385d301ae 0x7605789710b1a 0x35c044801b0281 0x23e4435401b8086)) (q (w 0x1460c780588087 0x4e202cc2830271 0x4740ca40898146 0x9fc09e808900b2) (w 0x56c0a340598272 0x4f413f849b08b2 0x9fc02840898272 0x1640448139027a)))) (q (q (q (w 0x4e4030800280a3 0xa841c884b480b3 0x2be1c788e28113 0x1fa206bc1230fe1) (w 0x16fc1ee838f04e2 0x1b4c246845d0f86 0x3c06b87d30ea6 0x4e414080590146)) (q (w 0x14602885a30d02 0x2a202cc1910ddd 0x36a051c1db0442 0x278c4af40a981e6) (w 0x5d40bf845681af 0x3ce289886c81b7 0x132c2d080d30a59 0x34e20d87b30bce))) (q (q (w 0x18d4061854f0139 0x19cc0078003023b 0x19b41c9838509ba 0x48e338840f12ba) (w 0xe4c09188c90ce5 0xe4a091c385081e 0x16ca09cc40f001e 0xa091c1230a1e)) (q (w 0xe4c1c281390122 0x1b42091c123081e 0xe440208025011e 0xe1420783930246) (w 0x141c032408f92e6 0x23c0ac80028247 0x103c1c983850272 0x4e62bc8002811f))))) (q (q (q (q (w 0x1072047c40b011d 0x5061ee83c7099e 0xc326818f00fd 0x5044568905022a) (w 0x85c20786ab004a 0x56e061800282b3 0x2ac0128105022e 0x5c397876502b2)) (q (w 0x1d7a08bc40f0ec6 0x141c08b81598176 0x1d8c3ac872f042e 0xaa08bc017081e) (w 0x5d6468800301c2 0x1db435b87270d9e 0x49a0bec50b011e 0x66c3d982e901fe))) (q (q (w 0x3f419584b1016a 0x26cc38f829d0046 0x85c28585071362 0x7740c385da8047) (w 0x12c44a14127918a 0x23c09383dd06a6 0x5fe10b850700ca 0x3663d0880101b1)) (q (w 0x166c0bf87450569 0x366047821701b2 0x23c01f817d0046 0xa844024023881e) (w 0x1adc393878102ea 0x49c1ee88b682fb 0x24844ef8829044e 0x49e285808f1362)))) (q (q (q (w 0x23c28580d902f9 0x1a943e2818082ff 0x5f4093817f0e62 0x5c207808f0046) (w 0x8e28380650a16 0x5c082815b0459 0x49c02e86b2824f 0x2c44ba86ad0d6e)) (q (w 0x45c28580230156 0x7ba011c08f081e 0x41e2a18801020e 0x5d404585630b22) (w 0x10435b87270e22 0x235a08bc50b0242 0x82c00e81c9009e 0x1b0c38f85e300f6))) (q (q (w 0x142c4d8838d1366 0x1cc409d86a4803b 0x45c00e808b01b2 0x104090850700ca) (w 0x76207808f0046 0x16842a4855502c9 0xc9448685e701d6 0x4600884168047)) (q (w 0x103c02580d50341 0xa6c06d4005800a 0x13e10b812a8097 0x16a403dc0cb0005) (w 0x32e0a68005041e 0x1e0406ac2a10301 0x1d8c35b80cb01b3 0x1da065c01d081e)))))))) (q (q (q (q (q (q (q (w 0x1d040f3814d09da 0x103c01282a50306 0x1cbc10b801d02b2 0x1de065840f002e) (w 0x45411980ff00b5 0x189c1a3854911a2 0x132c27880b50336 0x85c07e832904aa)) (q (w 0x103c01f80350162 0x1b54011405b811e 0x2ec18b87230ee2 0x1dc02d80b1042e) (w 0x2d6047801d0196 0x2d418b87b10d65 0x74065807700b6 0x1a94058805e816b))) (q (q (w 0x5c047840f016a 0x74065807700b6 0x107428a81dc80b7 0x1aca02fc21703ae) (w 0x85c02780350176 0x6404a8002816b 0x5c00e805b016a 0x27202dc0770196)) (q (w 0x181c0b686d3058e 0x5340028255041e 0x1a3a03bc7450a62 0x244c45b80e707fe) (w 0x1ab4207875906e2 0xa8403b8768813b 0x1aec07e8329013a 0x1ab4058804f0e3a)))) (q (q (q (w 0x103c3ac801d011e 0x16c398876d042e 0x8d43fd404f802e 0x158c14d894904ba) (w 0x14c40a6813513ca 0x187202dc20b0166 0x14da03bc6270bd2 0x8a04ec531029a)) (q (w 0x10404783eb062e 0x1c2435f840f0242 0x8e02786a10dfa 0x45403382050339) (w 0x179c486854901ce 0x1a8437e87e5062e 0x19c447843280cf 0x1bfc06a870d029a))) (q (q (w 0x5bc350801d0046 0x13c20780410242 0x1eb40564023811e 0x11940f94067806a) (w 0x179c2ed81490b1e 0x36435b87e500aa 0x31a02ac7270d6e 0x82c02d809d0266)) (q (w 0x4cc113872280b7 0x2cc3a387e48167 0x19c287820b00b6 0x17542aa801a80b7) (w 0x97448a84b5037a 0x4d414d85630bbe 0x6e284820b013a 0x1ac2aa85db0021))))) (q (q (q (q (w 0xa5c2ea880700d2 0x27bc12e8915096a 0xac428486c30036 0x82c02d8065055a) (w 0x484020808f00aa 0x8c027801d081e 0x5e407081288023 0x194253801b91a2)) (q (w 0x104047814100be 0x8e3508711081e 0x103c04582b70005 0x15406a870c80ab) (w 0x4400e80230dfe 0x103c02780410d42 0x15607184548047 0xa02dc0a50005))) (q (q (w 0x23c2078041034e 0x17e0118011009e 0x176c30e80f3082d 0x1eb412e88070266) (w 0x23c02f86b7006a 0x13c2078041003a 0x460118011045e 0x95414683290105)) (q (w 0x132c22d879b013a 0x1c7403b886d09ea 0x8e3b6820b0d5a 0x11c10e84430ed1) (w 0x150c400813509ea 0x8a01ac20b0f42 0xd42b186ad00b6 0x48400887070eda)))) (q (q (q (w 0x13c020801d011e 0x1692008c40b081e 0x2814001893d0062 0x26e4336840f020a) (w 0x8e02e8674803b 0x103c3378679011e 0x254422940318022 0xd6207815f031e)) (q (w 0xc400e80478006 0x4420586711372 0x2004092836e803b 0x158c018c7a10a86) (w 0x1992027c9b900b6 0x19bc047804f003a 0x4432e8679081e 0x13e15080ac803b))) (q (q (w 0x14107807b0cc1 0x23c0278675029a 0x102c338840f0cde 0x1f9202fc01d0022) (w 0x19d409a80678bbe 0x17c3328591009e 0x19bc33c808f003a 0x19a42058671081e)) (q (w 0x24e40c9401d8022 0x3e40e681a31392 0x4bc0fe81050202 0x103c09080ab0a62) (w 0x103c023812080bf 0x19b400e89b900be 0x19bc04780230022 0x4420586710cf2)))))) (q (q (q (q (q (w 0x58c4f34023881e 0xc5c0b44047800a 0x7f40c580470cea 0x197c0478203025e) (w 0x102c33886790cde 0x7409080ab0022 0x1982023c023081e 0x534002820f01e2)) (q (w 0x1eca002c0110a62 0x1f9418b85db02e2 0x8c02380050cea 0x19bc33c865f011e) (w 0x2ac008840b0ce2 0x16207801d0242 0x163c232898f08a5 0x1f942f385db0006))) (q (q (w 0x13c33a89b9029a 0x19bc047865d0242 0x102c33880170cca 0x103c002808b0cce) (w 0x2a431b401d8022 0x6f420d865b0632 0x26b402d855f0bb6 0x19ec00b86650cf2)) (q (w 0x23c20586710cba 0x74002840f0cde 0x53c36840058022 0x46002840f0082) (w 0x443af803d0005 0x12008c40f0082 0xbc0a24017801e 0x28c00ec40f0a62)))) (q (q (q (w 0x25ec0a580888047 0x5e2017c1450342 0x23c011802f0d9e 0xbe00b8011000a) (w 0xa8425a809b0005 0x5c01780230ed2 0x44002808f0816 0x1b3c00d402f8246)) (q (w 0x41c2b1401b811e 0x1143838179040e 0x103c287801b12e6 0x2c4017840b002e) (w 0x46091808f0022 0x7f4067864b04a1 0x60c0028197010e 0x442078041004a))) (q (q (w 0xbe0e28004802f 0x76002801d12f5 0x4c03e808912e5 0x3c1528087028e) (w 0x4e2058005003a 0x4c00782a90005 0x4e0088017000a 0x3e409688e110d5)) (q (w 0x44a00ec53111f2 0xf6207853108d6 0x5c002801b001d 0xc15081988037) (w 0xf400d87070ed2 0x102c0078011003a 0x23c00280170026 0xcc0a481f08023))))) (q (q (q (q (w 0x101414d81388027 0x1ebc0a786a1062e 0x1aac002840b0d5a 0x17a00bc011081e) (w 0xc5c46f81210442 0x1aa43d6800f0f5e 0x23c20586ad0d56 0x103c00b8011000a)) (q (w 0x7c41d80028037 0x763548005005e 0x1ebc21380ab0159 0x14047801d1092) (w 0x1aac3d6840b0d5a 0x5c00d8011081e 0x1eb418b84048037 0x10420586a10d5a))) (q (q (w 0x5c008840f0036 0x141c04580648023 0x152402d8664802f 0x3c2d985e70046) (w 0x19c4002808f0fca 0x4432e840f0cde 0x86416b86328037 0x19d40d182a1001e)) (q (w 0x19bc002808f0036 0x6e0088671081e 0x44002803d0ce5 0x9ac001401b8036) (w 0x143398221001e 0x152402d401d8022 0x4841b8800f0baa 0x19d4150801d0cca)))) (q (q (q (w 0x14047865d0036 0x102c008840f0cde 0x4124839c800b 0x5cc0708495110e) (w 0x1d643468099006a 0x1d8c3ad86ab0e5e 0x207c0c780610082 0x103c136850700ea)) (q (w 0x2592000c0050006 0x18c0558887035e 0x5cc08680e1092a 0xfc04c80350bca) (w 0x14001818f00c2 0x3dc0b081368023 0xb4015856901ea 0x2074068401b80c2))) (q (q (w 0x76052855f0b2e 0x9b400180111032 0xe3c3568731081e 0x103c13680010036) (w 0x4435540018006 0x6e2078041004a 0x1400880370df1 0xc403340118a16)) (q (w 0x7e1c689e11242 0x45402d807f0339 0x7c3678023831e 0xc5c48b8432803f) (w 0xe340c786cd106e 0x166a00fc01f017e 0x1c7406880bf0062 0x1db4398881d0e0e))))))) (q (q (q (q (q (q (w 0x40018011003e 0x237a008c01b0a16 0xc5c05580f90096 0xd4062810d03f6) (w 0x1f3c002853102be 0x34200fc9b30a16 0x26cc00f87951166 0x6c00886a50d5a)) (q (w 0x6ca000c0030002 0xd0c0c488f90342 0x184032863501ca 0x14c4000800f0a0e) (w 0x60028003081e 0x104011879901a1 0x47c0404011881e 0x324062401b921a))) (q (q (w 0x87c37c401f800a 0x102017c005132e 0xba00fc40f003e 0x15a2017c6f902a6) (w 0x9c062893300e2 0x14298802f031e 0x374322402f93d2 0x852018c7230dfa)) (q (w 0x14fc1e88095001a 0x68c018800d831e 0x68c4f4801f005e 0xa04028848a803f) (w 0x7c0014015802a 0x3200fc0010a16 0x142c001871d005e 0x36000801f0346)))) (q (q (q (w 0x3141e8854b0485 0x14030853f004e 0x68c00180cd13d2 0x1c9c38d805c803f) (w 0x18c26940278e46 0xf440158095071e 0xc013853f05ae 0x3400f80410346)) (q (w 0x1c1a013c40f0002 0x9c398871d003a 0xc207801f0082 0x36285800d0002) (w 0x76321819d135d 0x2e298800b0029 0x3e200ac00f0019 0x3941fc8021023a))) (q (q (w 0x14fc0d882f707a2 0x340058015031e 0x14001853113d2 0x26cc005c0010346) (w 0x8640618334801b 0x1aac3d6807308b6 0x12341fc86d70d5a 0x6c416b83d1078a)) (q (w 0x2c006853f0472 0x40d18003081e 0x137c07d40018816 0x14c402b800b8376) (w 0x560008005001b 0x14c400481a10f79 0x46c06b4009881e 0x140018001002a))))) (q (q (q (q (w 0x62078001002e 0x1c1c40e81cb0d1d 0x14c42c78012802b 0x40a680088027) (w 0x5e1ff85288013 0x4207814d08a5 0x3c004800302ae 0x10c1e6810e8013)) (q (w 0x429888f901f2 0x266c02881a4803f 0x8600185310372 0x9e3c081310cad) (w 0xdd200dc01b071e 0x1adc3598835071e 0x1cda00dc1f70036 0x1a94015c6470262))) (q (q (w 0x8cc4b4401b8036 0x1da432782a113fa 0x6c398871d0d5a 0x8402b81f707fe) (w 0x54c05580c11272 0xc00f895b02a2 0x242078025000a 0x1aec0ef801a805f)) (q (w 0xe8449c802100b2 0x5440a980ab0182 0xbc118801f12b6 0x1400180010a62) (w 0x86004840f004a 0x14a014c0bf0051 0xbe1338265036a 0x1fac08a82d10c21)))) (q (q (q (w 0xc62cb859f0abe 0x924018802f0055 0x24e402680a70216 0x14014801b07a2) (w 0x2420780250002 0xae0fb80570042 0x1a843ca838f01a5 0x62017c6a50d6e)) (q (w 0x69412480630b5e 0x11e4240852f035a 0x1c0aa83cd046e 0xbc014802b0036) (w 0x103c01280030a62 0xffc00f80210012 0x1e0fb800100ae 0x2074327802910a1))) (q (q (w 0x400387310d5a 0x1e010840f004a 0x44405e82270d25 0x103c01280010052) (w 0x176c40385e70a92 0x1acc22e88988037 0x1e8400d86b70d42 0x6e20780250bbe)) (q (w 0x11f423d809f07b1 0x1e2015c00102f6 0xf6404980970e0a 0xf74000817b000a) (w 0xb5c3c5403191e6 0x103c01280290062 0x18c00080390036 0xc418b802e8063)))))) (q (q (q (q (q (w 0x14bc01587cd0352 0x14c400d88f307ba 0x266c0a1840f004a 0x1c23182830372) (w 0x96c00080390006 0x6e0048021003e 0x6c38e80150d59 0x103c01280010072)) (q (w 0x2dc06f40158042 0x18c0d5808502ee 0x429881d10f16 0x46401d80030372) (w 0x28200dc2d7000a 0xae000852308f2 0xc5c01780290035 0xf64015840f004a))) (q (q (w 0x29c08c810902f6 0x6e44cd814301de 0x1c23180010506 0x7c1ff80050006) (w 0xc3200dc0150042 0x168441b8263097e 0x187401482a10fee 0x1c1c40e879b0c4e)) (q (w 0x1cc435687690eda 0x5c265801b07d2 0xf6412482d70056 0x46407780a70212) (w 0x50c0bd801507fe 0x7c0dc84631336 0x140018531000e 0xa0c004840f004a)))) (q (q (q (w 0x146a003c0010042 0x82400985d5044e 0x103c0128003107e 0xa40b788e700ca) (w 0x2420780250002 0xab400380650042 0x3c00386bb000e 0x7041e78284800f)) (q (w 0x26000813d0522 0x2406080f50401 0x40c1818d0f76 0x2412004c0050006) (w 0xeda007c319015e 0x152009c05500de 0x1b40b34015805a 0x5e000805500de))) (q (q (w 0x2400180010205 0x200c011401b800e 0x240208003044e 0x176c1684021881e) (w 0x7432188370632 0x4c07a80488047 0x4e0018001031e 0x104388870d0046)) (q (w 0x6c0038009081e 0x3c01086528047 0x103c0048041004e 0x6412480e8801f) (w 0x15400a824100c6 0x1840c7800f002e 0x2fc00d80030002 0x1c00480410046))))) (q (q (q (q (w 0xc5c168400f881e 0xc068859f0fd6 0x1e5420780090082 0x2400786a50d6e) (w 0x261c008400f800e 0x1cc43568707103a 0x1c0048003001e 0x190c41b82c8801f)) (q (w 0x240094011803a 0x4386815d0022 0x24207801b0082 0x1f92008c00f000e) (w 0x2942af85db02ba 0x4400780030002 0x103c00380090082 0x23409f851c8023))) (q (q (w 0x237c2ed80b9106e 0x1a6c00083170836 0x1043d686b30d42 0x440ae840f0012) (w 0x3c003801b0002 0x6641c280908023 0x1ab43b487070542 0x400d800f0022)) (q (w 0x1c00480410006 0x340014007881e 0x2a004c007000a 0x1c00280030a62) (w 0x46c4f1801e8017 0x2400380050006 0x5ac0ef85f2800b 0xfe403889e900b2)))) (q (w 0x6dc076894d02aa 0x14c40c7801f033e 0x1c207808b0002 0x184002800b0006) (w 0x1abc20580050006 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h23 h39 h55 h56 h59 h61 h79 h86 h90 h95 h109 h117 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2108206 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1393 u95 95) u123 123),Z2367,Z3823⟩,⟨Z401,(R u98 (R u65 Z1692 65) 98),(R u117 Z2745 117),(R Z3943 u23 23)⟩,⟨(R Z692 u16 16),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4036⟩,⟨(R u82 Z1010 82),(R Z2221 u123 123),Z3524,Z4156⟩⟩,⟨⟨(R u1 Z100 1),Z1429,(R Z2484 u128 128),Z3861⟩,⟨(R u65 Z452 65),(R u39 Z1763 39),(R u56 Z2871 56),(R Z3964 u79 79)⟩,⟨Z818,(R u56 Z2031 56),Z3220,Z4058⟩,⟨Z1167,Z2250,Z3619,Z1167⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1495 u95 95) u125 125),Z2594,(R Z3900 u23 23)⟩,⟨Z541,(R u98 Z1826 98),Z2958,Z3984⟩,⟨(R u18 (R Z900 u2 2) 18),Z2114,Z3328,Z4082⟩,⟨Z1236,Z2273,Z3683,Z1236⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1617,(R u56 Z2654 56),Z3921⟩,⟨Z618,Z1905,(R Z3016 u90 90),Z4016⟩,⟨Z962,(R u98 Z2161 98),Z3462,Z4121⟩,⟨(R u18 Z1305 18),Z2342,Z3761,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1401,Z2381,Z3829⟩,⟨(R u1 Z411 1),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2751 117) u125 125),Z3947⟩,⟨Z720,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4042⟩,⟨Z1023,Z2226,Z3572,Z4167⟩⟩,⟨⟨(R u65 Z118 65),Z1439,Z2488,Z3866⟩,⟨(R (R Z510 u66 66) u90 90),Z1780,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3968 u79 79)⟩,⟨Z822,Z2064,(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨(R Z1179 u95 95),Z2255,Z3635,(R Z1179 u95 95)⟩⟩,⟨⟨(R u1 Z212 1),Z1500,(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨Z548,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z3988⟩,⟨Z917,(R u34 Z2125 34),Z3339,Z4091⟩,⟨Z1251,(R u109 Z2307 109),Z3703,Z1251⟩⟩,⟨⟨(R u39 Z315 39),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2681,Z3925⟩,⟨Z630,(R u34 Z1916 34),Z3086,(R Z4020 u23 23)⟩,⟨Z970,Z2174,Z3467,Z4135⟩,⟨Z1344,Z2348,Z3765,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1410,Z2435,Z3833⟩,⟨(R u65 Z434 65),(R u98 Z1736 98),(R u56 Z2768 56),Z3953⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z2013 39),(R u61 Z3182 61),Z4048⟩,⟨(R u117 Z1065 117),Z2230,Z3589,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u61 Z1454 61),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z519,(R Z1794 u103 103),(R u61 Z2918 61),(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2089 u45 45),(R u127 Z3260 127),Z4070⟩,⟨(R u56 Z1197 56),Z2261,Z3642,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z232 65),Z1516,(R Z2641 u123 123),Z3911⟩,⟨(R Z564 u79 79),(R u98 Z1840 98),Z2977,Z3996⟩,⟨(R Z940 u23 23),(R u34 Z2135 34),Z3434,Z4099⟩,⟨Z1277,(R u109 Z2317 109),Z3721,Z1277⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1656 u95 95) u128 128),(R Z2699 u120 120),Z3931⟩,⟨(R u109 Z653 109),Z1929,(R (R Z3094 u59 59) u64 64),(R Z4026 u23 23)⟩,⟨(R u18 Z982 18),(R (R Z2195 u47 47) u59 59),Z3493,Z4141⟩,⟨(R (R Z1366 u31 31) u59 59),(R u109 Z2357 109),Z3784,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1425,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3849⟩,⟨(R u65 Z446 65),(R u98 (R Z1745 u66 66) 98),(R (R Z2805 u86 86) u120 120),Z3960⟩,⟨Z814,(R u39 Z2020 39),(R u61 Z3186 61),Z4052⟩,⟨(R u18 Z1087 18),Z2236,Z3615,(R u18 Z1087 18)⟩⟩,⟨⟨Z176,Z1478,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨Z528,(R u34 Z1800 34),(R Z2936 u59 59),(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z2102 109),Z3321,Z4076⟩,⟨Z1214,Z2267,Z3668,Z1214⟩⟩,⟨⟨(R u65 Z239 65),Z1542,(R Z2646 u123 123),Z3917⟩,⟨Z614,(R u39 Z1856 39),Z2994,Z4011⟩,⟨Z951,(R u98 Z2151 98),Z3446,Z4115⟩,⟨(R Z1285 u90 90),(R (R u109 Z2327 109) u125 125),Z3756,(R Z1285 u90 90)⟩⟩,⟨⟨Z384,(R u34 (R u1 Z1666 1) 34),(R u117 Z2732 117),Z3938⟩,⟨(R Z665 u79 79),(R u98 Z1938 98),Z3113,(R Z4032 u23 23)⟩,⟨(R u82 Z1000 82),Z2207,Z3500,Z4150⟩,⟨Z1381,(R u109 Z2362 109),Z3792,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1394,Z2368,Z3826⟩,⟨Z402,(R u98 (R u65 Z1694 65) 98),(R (R u117 Z2747 117) u125 125),Z3944⟩,⟨(R Z695 u16 16),(R u98 Z1950 98),(R Z3121 u123 123),Z4037⟩,⟨(R u82 Z1011 82),(R Z2222 u123 123),Z3560,Z4157⟩⟩,⟨⟨(R u1 Z101 1),Z1430,(R Z2485 u128 128),Z3862⟩,⟨Z478,(R u39 Z1764 39),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3965 u79 79)⟩,⟨Z819,Z2052,Z3221,Z4059⟩,⟨(R Z1176 u95 95),Z2252,Z3620,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1496 u95 95) u125 125),Z2604,Z3901⟩,⟨Z542,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨(R u82 Z901 82),Z2117,Z3333,Z4085⟩,⟨Z1238,(R u109 Z2303 109),Z3684,Z1238⟩⟩,⟨⟨Z300,(R (R Z1628 u31 31) u64 64),Z2656,(R Z3922 u23 23)⟩,⟨Z619,(R u34 Z1906 34),(R Z3017 u90 90),(R Z4017 u23 23)⟩,⟨Z963,(R u98 Z2163 98),Z3463,Z4122⟩,⟨(R u18 Z1306 18),Z2343,Z3762,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1404,(R u127 (R u109 Z2411 109) 127),Z3830⟩,⟨(R u1 Z414 1),(R u98 Z1730 98),(R (R u117 Z2752 117) u125 125),Z3948⟩,⟨Z722,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4043⟩,⟨(R (R Z1046 u23 23) u53 53),Z2227,Z3575,(R (R Z1046 u23 23) u53 53)⟩⟩,⟨⟨(R u65 Z125 65),Z1440,(R Z2513 u53 53),Z3868⟩,⟨Z512,Z1781,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3970 u79 79)⟩,⟨Z823,Z2067,(R (R Z3225 u125 125) u128 128),Z4065⟩,⟨(R Z1180 u95 95),Z2257,Z3637,(R Z1180 u95 95)⟩⟩,⟨⟨Z218,Z1501,(R (R Z2620 u55 55) u59 59),Z3905⟩,⟨Z554,(R u98 Z1837 98),Z2965,Z3991⟩,⟨Z926,(R u34 Z2128 34),Z3363,Z4092⟩,⟨Z1260,(R u109 Z2309 109),Z3706,Z1260⟩⟩,⟨⟨(R u39 Z318 39),Z1643,Z2682,Z3926⟩,⟨Z632,(R u34 Z1917 34),Z3091,(R Z4021 u23 23)⟩,⟨(R u18 Z972 18),Z2179,Z3488,Z4138⟩,⟨Z1355,Z2349,Z3769,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1411,Z2446,Z3842⟩,⟨(R u65 Z437 65),(R u98 Z1737 98),(R u56 Z2769 56),Z3955⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u56 (R u39 Z2014 39) 56),(R u61 Z3183 61),Z4049⟩,⟨(R u117 Z1069 117),Z2231,Z3591,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u61 Z1457 61),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z522,(R Z1795 u103 103),(R u61 Z2919 61),(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2091 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4071⟩,⟨(R u56 Z1200 56),Z2262,Z3644,(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z233 65),Z1529,(R Z2642 u123 123),Z3912⟩,⟨Z565,(R u98 Z1841 98),Z2978,Z4000⟩,⟨Z948,(R u34 Z2137 34),Z3437,Z4100⟩,⟨Z1280,(R (R u109 Z2323 109) u125 125),Z3722,Z1280⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1657 u95 95) u128 128),(R u117 Z2727 117),Z3933⟩,⟨(R u109 Z654 109),(R u98 Z1932 98),(R Z3095 u59 59),(R Z4027 u23 23)⟩,⟨(R u18 Z983 18),(R (R Z2196 u47 47) u59 59),Z3495,Z4142⟩,⟨(R (R Z1367 u31 31) u59 59),(R u109 Z2358 109),Z3787,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1426,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3854⟩,⟨(R u65 Z447 65),Z1746,(R u127 (R u117 Z2843 117) 127),(R Z3961 u79 79)⟩,⟨Z815,(R u56 (R u39 Z2021 39) 56),(R u61 Z3187 61),Z4054⟩,⟨(R u18 Z1089 18),Z2240,Z3616,(R u18 Z1089 18)⟩⟩,⟨⟨Z184,Z1479,(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79)⟩,⟨Z529,(R u34 Z1810 34),Z2946,(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2103 109),Z3323,Z4077⟩,⟨Z1216,Z2268,Z3670,Z1216⟩⟩,⟨⟨Z257,(R (R Z1547 u86 86) u90 90),Z2647,Z3918⟩,⟨Z615,(R (R Z1877 u45 45) u53 53),Z2997,Z4012⟩,⟨Z952,(R u98 Z2154 98),Z3449,Z4116⟩,⟨(R Z1286 u90 90),(R (R u109 Z2328 109) u125 125),Z3758,(R Z1286 u90 90)⟩⟩,⟨⟨Z387,(R u34 (R u1 Z1668 1) 34),(R u117 Z2733 117),Z3939⟩,⟨Z671,(R u98 Z1942 98),Z3117,(R Z4033 u23 23)⟩,⟨(R u82 Z1007 82),(R Z2217 u123 123),Z3501,Z4151⟩,⟨(R (R Z1389 u95 95) u123 123),(R u109 Z2363 109),Z3799,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1395,Z2369,Z3827⟩,⟨Z404,(R u98 (R u65 Z1695 65) 98),(R (R u117 Z2748 117) u125 125),Z3945⟩,⟨Z698,(R u39 Z1971 39),(R (R Z3122 u123 123) u128 128),Z4039⟩,⟨(R u82 Z1012 82),Z2223,Z3561,Z4165⟩⟩,⟨⟨(R u1 Z104 1),Z1437,(R Z2486 u128 128),Z3863⟩,⟨(R Z483 u2 2),(R u39 Z1765 39),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3966 u79 79)⟩,⟨Z820,Z2055,Z3222,Z4062⟩,⟨(R Z1177 u95 95),Z2253,Z3632,(R Z1177 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z546,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z3986⟩,⟨(R u82 Z909 82),(R u34 Z2119 34),Z3335,Z4086⟩,⟨Z1247,(R u109 Z2304 109),Z3686,Z1247⟩⟩,⟨⟨(R u39 Z304 39),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u56 Z2665 56),Z3923⟩,⟨Z620,(R u34 Z1910 34),Z3071,(R Z4018 u23 23)⟩,⟨Z964,Z2166,Z3464,Z4123⟩,⟨Z1311,Z2344,Z3763,Z1311⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1406,(R u127 Z2414 127),Z3831⟩,⟨(R u1 Z421 1),(R u98 Z1732 98),Z2753,Z3950⟩,⟨Z735,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4044⟩,⟨Z1063,Z2228,Z3578,Z1063⟩⟩,⟨⟨(R u65 Z126 65),(R Z1446 u90 90),(R u117 Z2525 117),Z3871⟩,⟨Z513,Z1782,Z2912,(R Z3972 u79 79)⟩,⟨(R Z826 u79 79),Z2068,(R (R Z3226 u125 125) u128 128),Z4066⟩,⟨(R Z1181 u95 95),Z2258,Z3639,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),Z1502,Z2633,Z3907⟩,⟨Z558,(R u98 Z1838 98),Z2966,Z3992⟩,⟨Z937,(R u34 Z2131 34),Z3395,Z4097⟩,⟨Z1273,(R u109 Z2313 109),Z3716,Z1273⟩⟩,⟨⟨Z329,(R (R Z1654 u95 95) u128 128),Z2693,Z3927⟩,⟨(R Z643 u45 45),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),(R Z4023 u23 23)⟩,⟨(R u18 Z974 18),(R (R Z2191 u47 47) u59 59),Z3489,Z4139⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2354 u45 45),Z3773,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1412,(R (R Z2456 u47 47) u64 64),Z3847⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),(R Z2778 u53 53),Z3958⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u39 Z2016 39),(R u61 Z3184 61),Z4050⟩,⟨(R Z1070 u86 86),Z2233,Z3613,(R Z1070 u86 86)⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1466 61),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z524,(R Z1798 u103 103),Z2922,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,Z3317,Z4072⟩,⟨(R u56 Z1202 56),Z2265,Z3661,(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z237 65),Z1530,(R Z2644 u123 123),Z3915⟩,⟨(R Z588 u16 16),Z1850,Z2990,Z4005⟩,⟨Z949,(R u98 Z2145 98),Z3439,Z4101⟩,⟨(R Z1282 u90 90),(R (R u109 Z2325 109) u125 125),Z3724,(R Z1282 u90 90)⟩⟩,⟨⟨Z353,Z1659,(R u117 Z2729 117),Z3934⟩,⟨(R u109 Z663 109),(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64),(R Z4028 u23 23)⟩,⟨(R u82 Z997 82),Z2198,Z3496,Z4147⟩,⟨Z1369,(R u109 Z2359 109),Z3789,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1427,(R (R Z2461 u16 16) u64 64),Z3858⟩,⟨(R u65 Z449 65),(R u39 Z1751 39),(R u127 (R u117 Z2847 117) 127),(R Z3962 u79 79)⟩,⟨Z816,(R u56 Z2025 56),Z3194,Z4056⟩,⟨Z1156,Z2241,Z3617,Z1156⟩⟩,⟨⟨Z194,Z1481,(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨Z530,(R u34 Z1812 34),Z2947,(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2106,Z3325,Z4078⟩,⟨Z1225,Z2269,Z3672,Z1225⟩⟩,⟨⟨Z267,(R (R Z1551 u86 86) u90 90),(R u56 Z2652 56),(R Z3919 u79 79)⟩,⟨Z616,(R u117 (R u109 Z1886 109) 117),Z3003,Z4014⟩,⟨Z960,(R u98 Z2157 98),Z3452,Z4117⟩,⟨(R u18 Z1297 18),Z2329,Z3759,(R u18 Z1297 18)⟩⟩,⟨⟨Z389,(R u34 (R u1 Z1669 1) 34),(R u117 Z2736 117),(R Z3940 u79 79)⟩,⟨Z677,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),Z4034⟩,⟨(R u82 Z1008 82),Z2218,Z3505,Z4152⟩,⟨(R (R Z1390 u95 95) u123 123),(R u109 Z2364 109),Z3813,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1400,Z2371,Z3828⟩,⟨Z406,(R u34 Z1723 34),(R (R u117 Z2750 117) u125 125),Z3946⟩,⟨Z716,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4041⟩,⟨Z1021,Z2224,Z3566,Z4166⟩⟩,⟨⟨(R u65 Z115 65),Z1438,(R Z2487 u128 128),Z3864⟩,⟨Z486,Z1770,(R u56 (R Z2882 u55 55) 56),(R Z3967 u79 79)⟩,⟨Z821,(R (R Z2060 u103 103) u120 120),Z3223,Z4063⟩,⟨Z1178,Z2254,Z3633,Z1178⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨Z547,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z3987⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u34 Z2122 34),Z3337,Z4090⟩,⟨Z1248,(R u109 Z2306 109),Z3688,Z1248⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2671,Z3924⟩,⟨Z621,(R u34 Z1911 34),Z3085,(R Z4019 u23 23)⟩,⟨Z967,Z2170,Z3465,Z4134⟩,⟨Z1341,Z2345,Z3764,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1407,(R u127 (R u109 Z2420 109) 127),Z3832⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R u56 Z2767 56),Z3952⟩,⟨(R (R Z746 u16 16) u47 47),Z2011,Z3177,Z4047⟩,⟨(R u117 Z1064 117),Z2229,Z3579,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1447,Z2538,Z3873⟩,⟨Z518,Z1792,(R u61 Z2917 61),(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2080,(R (R Z3227 u125 125) u128 128),Z4068⟩,⟨Z1182,Z2259,Z3641,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1503,Z2636,Z3909⟩,⟨(R Z560 u79 79),(R u98 Z1839 98),Z2969,Z3995⟩,⟨(R Z938 u23 23),(R u34 Z2134 34),Z3412,Z4098⟩,⟨Z1274,(R u109 Z2315 109),Z3719,Z1274⟩⟩,⟨⟨Z332,(R (R Z1655 u95 95) u128 128),(R Z2696 u120 120),Z3929⟩,⟨(R u109 Z651 109),(R u34 Z1923 34),(R (R Z3093 u59 59) u64 64),(R Z4025 u23 23)⟩,⟨(R u18 Z981 18),(R (R Z2193 u47 47) u59 59),Z3491,Z4140⟩,⟨(R (R Z1364 u31 31) u59 59),(R u109 Z2356 109),Z3774,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1413,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3848⟩,⟨(R u65 Z443 65),(R u98 Z1742 98),(R u117 Z2787 117),Z3959⟩,⟨(R (R Z750 u31 31) u47 47),(R u56 (R u39 Z2019 39) 56),(R u61 Z3185 61),Z4051⟩,⟨(R u18 Z1082 18),Z2235,Z3614,(R u18 Z1082 18)⟩⟩,⟨⟨Z175,(R Z1468 u31 31),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z525,Z1799,(R u61 Z2931 61),(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2096 109),Z3318,Z4073⟩,⟨Z1213,Z2266,Z3665,Z1213⟩⟩,⟨⟨(R u65 Z238 65),Z1536,(R Z2645 u123 123),Z3916⟩,⟨(R Z590 u16 16),Z1852,Z2992,Z4006⟩,⟨Z950,(R u98 Z2148 98),Z3445,Z4102⟩,⟨(R Z1283 u90 90),(R (R u109 Z2326 109) u125 125),Z3745,(R Z1283 u90 90)⟩⟩,⟨⟨(R Z377 u16 16),(R u34 (R u1 Z1663 1) 34),(R u117 Z2730 117),Z3937⟩,⟨(R u109 Z664 109),(R u98 Z1937 98),Z3111,(R Z4031 u23 23)⟩,⟨(R u82 Z998 82),Z2205,Z3498,Z4148⟩,⟨Z1370,(R u109 Z2361 109),Z3791,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1428,(R Z2482 u128 128),Z3860⟩,⟨(R u65 Z450 65),(R u39 Z1752 39),(R u127 Z2850 127),(R (R Z3963 u23 23) u79 79)⟩,⟨Z817,(R u56 Z2028 56),(R Z3203 u64 64),Z4057⟩,⟨Z1161,Z2242,Z3618,Z1161⟩⟩,⟨⟨(R u1 Z199 1),Z1490,(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨Z531,(R u34 Z1813 34),Z2948,Z3983⟩,⟨(R u18 Z894 18),(R u109 Z2109 109),Z3327,Z4081⟩,⟨Z1235,Z2271,Z3680,Z1235⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1552 u86 86) u90 90),(R u56 Z2653 56),Z3920⟩,⟨Z617,(R u117 (R u109 Z1898 109) 117),(R Z3015 u90 90),Z4015⟩,⟨Z961,(R u98 Z2160 98),Z3460,Z4118⟩,⟨(R u18 Z1303 18),Z2341,Z3760,(R u18 Z1303 18)⟩⟩,⟨⟨Z400,(R u98 (R u65 Z1689 65) 98),(R u117 Z2738 117),Z3941⟩,⟨Z681,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4035⟩,⟨(R u82 Z1009 82),(R Z2219 u123 123),Z3506,Z4155⟩,⟨(R (R Z1392 u95 95) u123 123),(R u109 Z2365 109),Z3817,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
