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
private def s2575561 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214640694) (lf 90119) (lf 90119)) (lf 3288686631) (lf 7852433429) (lf 139104597278908)) (node (node (lf 9664848010) (lf 136354877866086) (lf 9664848010) (lf 9664848010)) (lf 66524279136297) (lf 14967087307) (lf 3408183)) (node (lf 119307280490633) (lf 106115557171361) (lf 1876195) (lf 3211625)) (node (lf 1008911880453062800) (lf 1663115) (lf 7718330451) (lf 126454038577176))) (node (node (node (lf 4764803079) (lf 138550948364346) (lf 4764803079) (lf 4764803079)) (lf 35737416572945) (lf 1540279456911376406) (lf 3547567)) (node (lf 5570256915) (lf 136902151184553) (lf 53332555767837) (lf 3506497)) (node (lf 102814874558611) (lf 1859779) (lf 1071984270166769830) (lf 3342709)) (node (lf 1368103) (lf 15906611405) (lf 66528306159669) (lf 126454307012636))) (node (node (node (lf 92918464454791) (lf 1597541) (lf 92918464454791) (lf 92918464454791)) (lf 837769598262853778) (lf 48934106603545) (lf 3522845)) (node (lf 116558434312338) (lf 102816351084699) (lf 139103322218701) (lf 3490127)) (node (lf 103914654638235) (lf 6912794631) (lf 16040960171) (lf 3383707)) (node (lf 3825541159) (lf 794705) (lf 1693419988130267192) (lf 16241279006))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 1396146124410372118) (lf 136904298930391) (lf 3195179)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 123710025179297) (lf 3408225)) (node (lf 19193389082) (lf 7047028745) (lf 13429788191944442740780) (lf 133050571571216)) (node (lf 1400875) (lf 63227757748243) (lf 2072701) (lf 1335397)))) (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (lf 20267221030) (lf 16443416787) (lf 1949918)) (node (node (lf 1225023082331250700) (lf 138555109113976) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 35737953443865) (lf 14832722075) (lf 3522871)) (node (lf 7969714099905612644488) (lf 106115490054320) (lf 1892455) (lf 3244397)) (node (lf 417827) (lf 7315497035) (lf 134706483716307) (lf 10469228572))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 12886352040) (lf 119311441748119) (lf 3260681)) (node (lf 12013707411) (lf 1116994424628641944) (lf 12839492372788570325020) (lf 3195205)) (node (lf 12550643867) (lf 1745091) (lf 7047274569) (lf 3449251)) (node (lf 6912663591) (lf 5436432455) (lf 112434676543674628493180980) (lf 286750))) (node (node (node (lf 92919001391241) (lf 16241279043) (lf 92919001391241) (lf 92919001391241)) (lf 4094074931) (lf 66526426882073) (lf 3473695)) (node (lf 47830836387863) (lf 846779546229620890) (lf 139103053652125) (lf 3293523)) (node (lf 103914386186381) (lf 127007083520135) (lf 16040878283) (lf 9663963152)) (node (lf 7046766601) (lf 53331750395921) (lf 136905641238713) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 133055940280416) (lf 13624369291) (lf 13624369291)) (lf 101167352135846) (lf 136903762043033) (lf 3375405)) (node (lf 963853893275631750) (lf 139101174472861) (lf 1013431976714764448) (lf 3514795)) (node (lf 106113677893785) (lf 13490512009) (lf 7315726385) (lf 10200793112)) (node (lf 12550758539) (lf 14430150867) (lf 8389501021) (lf 16241279011)))) (node (node (node (node (lf 1204363) (lf 13087752250) (lf 1204363) (lf 1204363)) (lf 401453) (lf 16443482325) (lf 3227907)) (node (lf 7674566190327676371080) (lf 94300641405253634983526424) (lf 14161633435) (lf 3391803)) (node (lf 7969822190145161560200) (lf 1597507) (lf 1612345848116068390) (lf 3375473)) (node (lf 1466531) (lf 6241755149) (lf 134156727894226) (lf 102265050841116))) (node (node (node (lf 13355835527) (lf 133053792796736) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 999917878962176198) (lf 3522833)) (node (lf 14161207443) (lf 4094124059) (lf 15101304989) (lf 3342661)) (node (lf 1286173) (lf 1745101) (lf 136904835915977) (lf 3187075)) (node (lf 100616656707719) (lf 22414966854) (lf 139104933028053) (lf 12885426206))) (node (node (node (lf 900812294115631238) (lf 16912449603) (lf 900812294115631238) (lf 900812294115631238)) (lf 7852171285) (lf 53332287234073) (lf 3195173)) (node (lf 30238650327047) (lf 35738222026781) (lf 1827031) (lf 3424599)) (node (lf 6936696433977169445004) (lf 1035945575395639430) (lf 130857723248842) (lf 105562780467216)) (node (lf 15637749927) (lf 123709085556881) (lf 136905574121656) (lf 12886237248))) (node (node (node (lf 15944059559947) (lf 15436914790) (lf 15944059559947) (lf 15944059559947)) (lf 1515577) (lf 136904298930377) (lf 3457327)) (node (lf 48929945346057) (lf 138551351550108) (lf 13060808269526108487714) (lf 3260771)) (node (lf 123708011454621) (lf 15638143177) (lf 202317388120112) (lf 102264782405656)) (node (lf 3020251149) (lf 14430134419) (lf 68727329235005) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 15369453626) (lf 1597587) (lf 1597587)) (lf 532529) (lf 1761367) (lf 3350935)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 120960373571738) (lf 3375425)) (node (lf 32437673631771) (lf 811075) (lf 1071984270166999238) (lf 3506545)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 133605831098546) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816619585683) (lf 999917878962077846) (lf 3522841)) (node (lf 29139004497941) (lf 11584825526706189451290) (lf 14832738461) (lf 3342667)) (node (lf 51131384569869) (lf 1630279) (lf 1049465172316979368) (lf 3309947)) (node (lf 819747502366670982) (lf 5436448785) (lf 1135043461982748884) (lf 15033171998))) (node (node (node (lf 5033385995) (lf 15369683030) (lf 5033385995) (lf 5033385995)) (lf 30239992635415) (lf 123709622509781) (lf 3326245)) (node (lf 100615582834835) (lf 68723839311925) (lf 1585320401323098192) (lf 3211609)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 130857051963562) (lf 123154966773776)) (node (lf 12416524425) (lf 123159329734800) (lf 1024115) (lf 14362001443))) (node (node (node (lf 112710479093899) (lf 16644874360) (lf 112710479093899) (lf 112710479093899)) (lf 35737953558569) (lf 8265118743802991411352) (lf 3277107)) (node (lf 88520954929289) (lf 175926223011896) (lf 827491) (lf 3424615)) (node (lf 123708011454609) (lf 5167996939) (lf 1990771) (lf 117657945423896)) (node (lf 4094009357) (lf 1744981) (lf 139104664395965) (lf 12214362166))))) (node (node (node (node (node (lf 155659) (lf 15369420854) (lf 155659) (lf 155659)) (lf 166029477363750) (lf 102762974726248130400632852) (lf 139104060407996)) (node (node (lf 9664848006) (lf 138553901154406) (lf 9664848006) (lf 9664848006)) (lf 66524279136281) (lf 14967087259) (lf 3424567)) (node (lf 119307817394313) (lf 106115557105825) (lf 1908965) (lf 3228009)) (node (lf 1335331) (lf 1679437) (lf 7718330419) (lf 133051108442136))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 4362477609) (lf 1540278906820018198) (lf 3383707)) (node (lf 5570453523) (lf 136902151184537) (lf 68725987057741) (lf 3522881)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 1071983720075411622) (lf 3252619)) (node (lf 3691323431) (lf 14832738445) (lf 68727597867093) (lf 133051376877596))) (node (node (node (lf 110510650499207) (lf 1876163) (lf 110510650499207) (lf 110510650499207)) (lf 1089971177395601554) (lf 53332287348809) (lf 3359007)) (node (lf 116558702747794) (lf 103366643826858) (lf 123709890863261) (lf 3539279)) (node (lf 121506840682651) (lf 98531217821732469624815622) (lf 15906660555) (lf 83572547584016)) (node (lf 3825606697) (lf 6510223377) (lf 1693419988130136120) (lf 16643981342))) (node (node (node (lf 11476787339) (lf 15033213024) (lf 11476787339) (lf 11476787339)) (lf 101717107957911) (lf 123709622509721) (lf 3244331)) (node (lf 118209782145171) (lf 106115557187741) (lf 123709890961569) (lf 3440993)) (node (lf 19193389078) (lf 14027399367) (lf 16980484301) (lf 136349106503696)) (node (lf 3959791659) (lf 12470512451469814947906) (lf 8389566573) (lf 1876131)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 14832836821) (lf 3162371)) (node (lf 1225023082331250696) (lf 66524816023593) (lf 14967005387) (lf 3178809)) (node (lf 7969822190145161576596) (lf 106115490054304) (lf 57731273252903) (lf 3309933)) (node (lf 811043) (lf 6241787981) (lf 134706483716275) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 12885729344) (lf 13355786375) (lf 13355786375)) (lf 11879645328) (lf 122610110881943) (lf 3326217)) (node (lf 14161191059) (lf 1531963) (lf 15101305045) (lf 3227973)) (node (lf 12550627475) (lf 1679561) (lf 7047274537) (lf 3473785)) (node (lf 6912532487) (lf 183623811153990) (lf 139104933028083) (lf 1335326))) (node (node (node (lf 110511187435657) (lf 16241942642) (lf 110511187435657) (lf 110511187435657)) (lf 7852171315) (lf 66526963769429) (lf 3490079)) (node (lf 47832447000599) (lf 102816283967642) (lf 9298167940976408625308) (lf 3342675)) (node (lf 121508719763613) (lf 127008023044231) (lf 16040878251) (lf 10939924496)) (node (lf 11879653543) (lf 6510223433) (lf 136905641107641) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 136354475212896) (lf 13624500363) (lf 13624500363)) (lf 101167352135830) (lf 136904298930389) (lf 3359023)) (node (lf 963870385950048390) (lf 105565801365660) (lf 1013431976714698912) (lf 3539297)) (node (lf 123705863938201) (lf 14564335817) (lf 7315529777) (lf 10200834072)) (node (lf 102266058326154) (lf 133605092925651) (lf 8389500989) (lf 16241680498)))) (node (node (node (node (lf 1335435) (lf 117660227125306) (lf 1335435) (lf 1335435)) (lf 4362477609) (lf 14832803989) (lf 3285391)) (node (lf 7674638247921714299016) (lf 106115288719529) (lf 122060556353738) (lf 3522875)) (node (lf 1269787) (lf 581699) (lf 1612345298024710182) (lf 3441009)) (node (lf 1859747) (lf 7315496973) (lf 134156727894194) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 8191327264458147414166) (lf 3391763)) (node (lf 12013756563) (lf 3959840811) (lf 16980353237) (lf 3162439)) (node (lf 33537051025421) (lf 1876173) (lf 136904835915945) (lf 3219847)) (node (lf 127005875314855) (lf 1712209) (lf 1135043461982863588) (lf 548894))) (node (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (lf 1499191) (lf 66526963769369) (lf 3227941)) (node (lf 47830836371463) (lf 68723839311931) (lf 1843297) (lf 3473751)) (node (lf 8117288054694580748428) (lf 1646665) (lf 130857723248810) (lf 9664225296)) (node (lf 12416589993) (lf 123709085524113) (lf 136905573990584) (lf 1597475))) (node (node (node (lf 24740957921293) (lf 16241279077) (lf 24740957921293) (lf 24740957921293)) (lf 35737953558581) (lf 123709622395033) (lf 3506479)) (node (lf 10330573028832560988180) (lf 1581121) (lf 16309346531) (lf 3309923)) (node (lf 106113677861009) (lf 14564270217) (lf 1657384043480219696) (lf 105563317338136)) (node (lf 7315234859) (lf 133605092909203) (lf 14020088509751603462204) (lf 16912769148)))) (node (node (node (node (lf 873787397950750854) (lf 126456320278586) (lf 873787397950750854) (lf 873787397950750854)) (lf 401425) (lf 48934106488855) (lf 3449251)) (node (lf 1204243) (lf 136901614297257) (lf 122059885199514) (lf 3408193)) (node (lf 32437673615379) (lf 1630403) (lf 1071984270166999206) (lf 3539313)) (node (lf 1384611) (lf 14832771277) (lf 2007157) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 133603213631667) (lf 999917328870719638) (lf 3162395)) (node (lf 46731190542357) (lf 103916399648939) (lf 16980353181) (lf 3359055)) (node (lf 10478164998020038606868) (lf 5839069255) (lf 1117020815994978472) (lf 3342715)) (node (lf 1035920284480454790) (lf 6510223433) (lf 2039929) (lf 827422))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 1396146674501828646) (lf 136903762043093) (lf 3162407)) (node (lf 118207768879251) (lf 35738221912093) (lf 193520556802136) (lf 3244381)) (node (lf 157232243359766) (lf 7047094345) (lf 1941613) (lf 9664503824)) (node (lf 15637881001) (lf 123159329702032) (lf 1024059) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 35737953558553) (lf 9150562459341049888920) (lf 3309875)) (node (lf 101715631349911) (lf 175926223011888) (lf 860261) (lf 3457383)) (node (lf 864779649611399312) (lf 1486229663507824650) (lf 7852679267) (lf 123155503644696)) (node (lf 7315365933) (lf 5973385299) (lf 139104127525053) (lf 13087719478))))) (node (node (node (node (node (lf 286739) (lf 126456051843126) (lf 286739) (lf 286739)) (lf 20267270186) (lf 14564368595) (lf 1139544861982818492)) (node (node (lf 9597698182) (lf 136355683172466) (lf 9597698182) (lf 9597698182)) (lf 35737953542169) (lf 14832787659) (lf 3473719)) (node (lf 119309428072601) (lf 106115288670369) (lf 1941733) (lf 3309929)) (node (lf 319523) (lf 5436448843) (lf 7718199347) (lf 136349643374616))) (node (node (node (lf 4764917767) (lf 13087801408) (lf 4764917767) (lf 4764917767)) (lf 4362477585) (lf 122610110882003) (lf 3178761)) (node (lf 82814444134824463330082835) (lf 136901614182553) (lf 53332555702301) (lf 3547567)) (node (lf 102814874558603) (lf 1646787) (lf 1908841) (lf 3375481)) (node (lf 6912548903) (lf 15906480269) (lf 68727597867061) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 15435874371) (lf 92919001325703) (lf 92919001325703)) (lf 1089973376418857106) (lf 66526963769431) (lf 3408159)) (node (lf 1237015) (lf 103366643826842) (lf 139103322218653) (lf 3162451)) (node (lf 86322065875085) (lf 127008023060679) (lf 15906660523) (lf 85771570872336)) (node (lf 3825541129) (lf 663569) (lf 1693419987324829752) (lf 16912449566))) (node (node (node (lf 13624270987) (lf 15369764960) (lf 13624270987) (lf 13624270987)) (lf 100617327796375) (lf 136903762043081) (lf 3309867)) (node (lf 118209782145159) (lf 139101174472891) (lf 123709890896033) (lf 3473761)) (node (lf 157232243359766) (lf 14564270279) (lf 138554371768524) (lf 138548129792016)) (node (lf 3959775243) (lf 12470512450370236071954) (lf 8389566557) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (lf 4362477613) (lf 16443449557) (lf 3187075)) (node (lf 97317584773261) (lf 66524816023577) (lf 14967005339) (lf 3211577)) (node (lf 7969822186296669536392) (lf 106115489988768) (lf 1612345848116297798) (lf 3342701)) (node (lf 1368227) (lf 7315529805) (lf 134706483585203) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 15369502784) (lf 10134610055) (lf 10134610055)) (lf 12886352016) (lf 119311441649815) (lf 3457297)) (node (lf 10403111059) (lf 4094124083) (lf 15101305037) (lf 3260741)) (node (lf 12550627467) (lf 1745097) (lf 8121032777) (lf 3506553)) (node (lf 56628540137479) (lf 22415016010) (lf 136905641320661) (lf 12214255646))) (node (node (node (lf 110512261177481) (lf 16643981379) (lf 110512261177481) (lf 110512261177481)) (lf 4094107701) (lf 53332287332377) (lf 3522847)) (node (lf 30238650327059) (lf 1548349) (lf 1843423) (lf 3391829)) (node (lf 103914386137229) (lf 963880284776317062) (lf 16040681643) (lf 100065222246416)) (node (lf 12416524455) (lf 5436416017) (lf 136904835801273) (lf 12483584058))) (node (node (node (lf 7453250302387237781643) (lf 138553498501216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101167352037526) (lf 123709622493337) (lf 3408175)) (node (lf 1253401) (lf 138551351550138) (lf 1013431976446263456) (lf 3162467)) (node (lf 106113677893777) (lf 15638077641) (lf 7047094321) (lf 10939990040)) (node (lf 3288703019) (lf 16309199059) (lf 8389369917) (lf 16643981347)))) (node (node (node (node (lf 1597579) (lf 123157785346106) (lf 1597579) (lf 1597579)) (lf 401449) (lf 16443416725) (lf 3293443)) (node (lf 7674638256168252850316) (lf 106115288719513) (lf 122060556353690) (lf 3277117)) (node (lf 17044376608787) (lf 614467) (lf 128108608413863) (lf 3457393)) (node (lf 368681) (lf 14027432139) (lf 134156727763122) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 999917878962176150) (lf 3293463)) (node (lf 14161240211) (lf 3959840795) (lf 14832803997) (lf 3162443)) (node (lf 51129237069837) (lf 1876181) (lf 136904835670185) (lf 3244411)) (node (lf 127004935774343) (lf 6510223437) (lf 1117027414004498644) (lf 1597470))) (node (node (node (lf 1812045835) (lf 123159664394326) (lf 1812045835) (lf 1812045835)) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3260709)) (node (lf 47832447049751) (lf 68723570860061) (lf 53332555800657) (lf 3490135)) (node (lf 8117414157133615939732) (lf 5436416071) (lf 130857723052202) (lf 13087408144)) (node (lf 11879653513) (lf 123159329734856) (lf 136904768684216) (lf 1335363))) (node (node (node (lf 42333143965709) (lf 16242221170) (lf 42333143965709) (lf 42333143965709)) (lf 31339772813337) (lf 136904298930329) (lf 3522863)) (node (lf 101715094462613) (lf 35738222010417) (lf 8929260084949279064226) (lf 3342691)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 202317387923504) (lf 10201096216)) (node (lf 4094042157) (lf 16309182611) (lf 139104664527069) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 1540279456911474758) (lf 3482023)) (node (lf 3422724115) (lf 136901614297241) (lf 1810525) (lf 3440961)) (node (lf 32437673615371) (lf 1663171) (lf 8781695141208057757862) (lf 3277173)) (node (lf 1876137) (lf 15906513101) (lf 68727597867123) (lf 10469810204))) (node (node (node (lf 9740205152083657170950) (lf 15033983072) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 133602945163411) (lf 1777753) (lf 3244315)) (node (lf 86321931657363) (lf 103916399648923) (lf 139103322218709) (lf 3440975)) (node (lf 10478164998020038606860) (lf 6912811079) (lf 16040960227) (lf 3391869)) (node (lf 1035927981061849222) (lf 663625) (lf 66527500640313) (lf 1875998))) (node (node (node (lf 10403029131) (lf 133055269191766) (lf 10403029131) (lf 10403029131)) (lf 1396146674501828630) (lf 119311441764505) (lf 3309863)) (node (lf 100615582834823) (lf 68723839311917) (lf 193520556802128) (lf 3318163)) (node (lf 157232243359766) (lf 7047159881) (lf 8389501005) (lf 15369109520)) (node (lf 15637749897) (lf 1728595) (lf 942139) (lf 15033720928))) (node (node (node (lf 112159850864778) (lf 16913309820) (lf 112159850864778) (lf 112159850864778)) (lf 66524816023607) (lf 9150593986187708924056) (lf 3326259)) (node (lf 119307817394327) (lf 175926222979120) (lf 893029) (lf 3506535)) (node (lf 1008894837687255184) (lf 1679563) (lf 7852679251) (lf 10201374744)) (node (lf 7315234829) (lf 6241853525) (lf 139104597410012) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053121708086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 20267270182) (lf 14832804051) (lf 1958111)) (node (node (lf 1225005488064790536) (lf 138554706460786) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 66524816023605) (lf 14832787611) (lf 3506487)) (node (lf 6789122479188201341064) (lf 869298094524989600) (lf 2007269) (lf 3342697)) (node (lf 352291) (lf 6241755211) (lf 63228563054643) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 106114751733905) (lf 119311441748167) (lf 3211529)) (node (lf 10134659219) (lf 864792845495894168) (lf 68725987057693) (lf 3178821)) (node (lf 10537361547) (lf 1679555) (lf 8121032807) (lf 3424633)) (node (lf 3691307015) (lf 8707854109071898132620) (lf 112434528969722038816768052) (lf 138548935098396))) (node (node (node (lf 110511187370119) (lf 15436636262) (lf 110511187370119) (lf 110511187370119)) (lf 3825639475) (lf 53332287348761) (lf 3440927)) (node (lf 30238650343447) (lf 103366643761306) (lf 139103053717661) (lf 3277139)) (node (lf 103914386186389) (lf 118210990497927) (lf 15906463915) (lf 9663922192)) (node (lf 7046897705) (lf 6510223437) (lf 136905641238745) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 126458870415456) (lf 11476885643) (lf 11476885643)) (lf 828762948696850582) (lf 119311441666201) (lf 3326251)) (node (lf 819738705199775878) (lf 139100906021021) (lf 1013431976714764496) (lf 3490145)) (node (lf 88521223381137) (lf 15638012103) (lf 1958119) (lf 85772107743256)) (node (lf 10994520700901422022666) (lf 12470512451469747699730) (lf 8389566525) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 12482797626) (lf 1597575) (lf 1597575)) (lf 3288702993) (lf 14564368533) (lf 3195139)) (node (lf 6493974569610265067656) (lf 66524279021593) (lf 14966939803) (lf 3277113)) (node (lf 7969822190145161576584) (lf 106115221553312) (lf 1612345848116297766) (lf 3285391)) (node (lf 1400995) (lf 7315628109) (lf 133605898215603) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 122609976533143) (lf 3490065)) (node (lf 12013723795) (lf 4094124075) (lf 16980386013) (lf 3293509)) (node (lf 837755303000948874) (lf 1876169) (lf 108807751456828358694338600) (lf 3539321)) (node (lf 88859811120682653817520134) (lf 22415016006) (lf 139104664576213) (lf 12482723870))) (node (node (node (lf 110512261243017) (lf 16644595832) (lf 110512261243017) (lf 110512261243017)) (lf 7852236853) (lf 66526963769417) (lf 3178789)) (node (lf 47830836371475) (lf 35738222026805) (lf 15101321431) (lf 3359063)) (node (lf 121508719730837) (lf 1035937878814244998) (lf 15235375275) (lf 102264245534736)) (node (lf 11342766217) (lf 6510223377) (lf 136905574121688) (lf 12885426211))) (node (node (node (lf 1155085) (lf 15435874405) (lf 1155085) (lf 1155085)) (lf 100617260679318) (lf 136903762026649) (lf 3440943)) (node (lf 31337759301641) (lf 138551150198940) (lf 1859683) (lf 3228003)) (node (lf 123705863938193) (lf 14027399305) (lf 202317388120144) (lf 100065759117336)) (node (lf 4094009387) (lf 16309215443) (lf 68727329366077) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 12483076154) (lf 1335443) (lf 1335443)) (lf 4362477585) (lf 9003002018649834406036) (lf 3326211)) (node (lf 7674638256168252850312) (lf 136902151184567) (lf 122060556288154) (lf 3350935)) (node (lf 17044376608779) (lf 680003) (lf 131407143526567) (lf 3482023)) (node (lf 827437) (lf 14832738507) (lf 1099011914909499570) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 92487031319405306755432466) (lf 972895731106496662) (lf 3424537)) (node (lf 14161436819) (lf 3959775259) (lf 16980353229) (lf 3244363)) (node (lf 51131384569883) (lf 1026937276964864194) (lf 1117020816129425608) (lf 3277179)) (node (lf 127005875298439) (lf 663629) (lf 1135041812513980628) (lf 14362001438))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 31339772698647) (lf 103972048137830297449857048) (lf 3309861)) (node (lf 84023517438318590189256710) (lf 35738221977629) (lf 1585320401323098192) (lf 3539287)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 129757540335786) (lf 117657408552976)) (node (lf 15637815465) (lf 114912656949392) (lf 1121530463204868280) (lf 1597603))) (node (node (node (lf 86321394720907) (lf 16643981413) (lf 86321394720907) (lf 86321394720907)) (lf 66524279136309) (lf 136903761928345) (lf 3162419)) (node (lf 119307280507029) (lf 1441187618913452080) (lf 1876069) (lf 3359079)) (node (lf 123708011454617) (lf 1663051) (lf 202317119488048) (lf 13087473688)) (node (lf 7315267629) (lf 8929188018558074372242) (lf 139104664527037) (lf 105565330604086)))) (node (node (node (node (lf 1543577607) (lf 136351925076026) (lf 1543577607) (lf 1543577607)) (lf 4362477613) (lf 1540279456911474710) (lf 3514795)) (node (lf 1812127763) (lf 106115288604825) (lf 68725987057749) (lf 3473729)) (node (lf 10404224881745549475850) (lf 1728707) (lf 1044962122311188646) (lf 3309941)) (node (lf 15302197410) (lf 14027432077) (lf 66528306159701) (lf 15369207836))) (node (node (node (lf 84122371432583) (lf 1876035) (lf 84122371432583) (lf 84122371432583)) (lf 133603213598867) (lf 53332287348821) (lf 3391773)) (node (lf 117108525703317) (lf 103916399583387) (lf 123709890928797) (lf 3457359)) (node (lf 88521223397525) (lf 6912925767) (lf 16040960203) (lf 3416479)) (node (lf 1384489) (lf 5436416017) (lf 1693419988130267224) (lf 15435874334))) (node (node (node (lf 11476770955) (lf 136353804124246) (lf 11476770955) (lf 11476770955)) (lf 1396146674501730326) (lf 123709622509769) (lf 3162411)) (node (lf 118207768879239) (lf 68723839311901) (lf 193520556769360) (lf 3375457)) (node (lf 157232243359766) (lf 5973286921) (lf 8389500973) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 63227757764691) (lf 207816020082746) (lf 1876003))) (node (node (node (lf 112160656171146) (lf 133056342933606) (lf 112160656171146) (lf 112160656171146)) (lf 31339772715033) (lf 14967087315) (lf 3359031)) (node (lf 101715631349909) (lf 106115557171377) (lf 958565) (lf 3539303)) (node (lf 1008911880453062808) (lf 13758980235) (lf 7852679219) (lf 15369175064)) (node (lf 90673421238059478307651596) (lf 7852499029) (lf 139104597409980) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d62445c3ef0861 0x13f42b0488d8436 0x86c10c8750911f 0x224e1e083aa9123) (w 0x15da44ac36b066d 0x1d0437b48979122 0x226e28986991133 0x1a6444ec7410c85)) (q (w 0x19ba450c15f113f 0x149c43548a38e52 0x114c3c048a590ce 0x22a63a08698914f) (w 0x219a351c6210d45 0x1a82453c881114e 0x22ae32582fd0c3e 0x1c9a456c1130589))) (q (q (w 0x22c634e88af8e52 0x1ca438948b38b82 0xdac23e48b58e4e 0x22e62798518916f) (w 0x19aa45dc467066d 0x1ca437148bd8e82 0x22fe26f87278e4e 0x149c2df48c18b86)) (q (w 0x231644e86de9187 0x1d0439248c782c6 0x232e44c87249193 0x19aa466c61d0df5) (w 0x232433f48a99152 0x233e0e8853a9193 0x1c42468c3951129 0x1c9c2e148d38e82)))) (q (q (q (w 0x235e36f84de91ab 0x58446cc6210c99 0x2376391870891b7 0x1aaa46fc5610ca6) (w 0x1586191856111ba 0x80a317c6e90c5d 0x78416348dd8352 0x584102811311c3)) (q (w 0x19ae31186430cd6 0x1c42471c23b04d5 0x86417e48e5917a 0x19c438b864891cf) (w 0x23ae190855091d3 0x225a476c0df0871 0x16f42bb48978a4e 0x1b7c38882fd09be))) (q (q (w 0x8fc00d48ef8d32 0x1cc433b48f18322 0x23ce13e825a8cef 0x23d61b1836b0871) (w 0x58237bc8d30ded 0x23e610488f791d2 0x22b247dc2af0562 0x31c0b148ad859a)) (q (w 0x5a40b5882891fb 0x13ac20288d091ff 0x133424b849509d2 0x240e23485d49203) (w 0x58a482c5ab0b29 0x242617d8907913e 0x242e41a82e31041 0x242c17482e71019))))) (q (q (q (q (w 0x20e43ed801a9217 0x243e37486e6921b 0x244e26e89118d42 0x175a48ac7170d7d) (w 0x141c43c82a308ea 0x1ba436045d78a06 0x1a0a48bc6730d83 0x231426e49198c36)) (q (w 0x49c00d415d82ba 0x1cfc348491b8246 0x2054173886c8d23 0x20443e6891a923b) (w 0x244c17d491b8252 0x1fcc429801a923f 0x20943e8801a9243 0x1f7441e801a8fa3))) (q (q (w 0x20443e6801a8fbb 0x248e177830a8f9b 0x196419186190d61 0x130425e8336924b) (w 0x249e14f819e8983 0x19c222ec45d1175 0x1a7c10386718c3a 0x5400c812e9177)) (q (w 0x1f8e3f1801a9253 0x24ae18e831f0925 0x170a496c7410cfd 0x24b434c492f9162) (w 0x1aa2499c25f1263 0x24d619186d90e66 0x97c49bc61f0d0d 0x141c2fe49398c96)))) (q (q (q (w 0x124c468893b8a0a 0x24f626684af09d6 0x191c368c7290da1 0x1b3a4a0c421127f) (w 0x250e39286cf8e82 0x191a321c8d30c85 0x188438d49459232 0x24dc13049478aee)) (q (w 0x2b407549498c96 0x253631086d69297 0x1f263fd87c90035 0x1af24a7c6210ce9) (w 0x254e21089518da2 0x9f442f4955875e 0xcda4abc8270ffa 0x11144044959896e))) (q (q (w 0x1b7a4adc7ff0ffa 0x1cfc39e495d8d9e 0x187e30f864a8e7b 0x21aa325c1d1033d) (w 0x257e3ff882904fa 0x66434687330ca1 0x21f43f989268ca3 0x184c33c468d85ca)) (q (w 0x67a309c655046e 0xc8a33cc8590fb6 0x64416147db8d4e 0x141c2ff4961831e) (w 0x258449389638a0a 0x21f43f9819e924f 0x258614f89270fe7 0x18660cc86190cb1)))))) (q (q (q (q (q (w 0x182232cc5ab0ba5 0x4b41634965899e 0x1754283864a92cf 0x164a325c18d0ba6) (w 0x25ae28089698a0e 0xb0a4b6c2e50589 0x1b7a4b7c2c500ce 0x25ce1038971917a)) (q (w 0x10d24bac91105f5 0x644137497787e2 0xc7c21d4979831a 0x237c0cc497b8636) (w 0x25f62d5859291bf 0xbea4bfc4f30aa5 0x1d0435d49819176 0xebc4c1c6df0e83))) (q (q (w 0x261e21e8420930b 0x14420adc94502b5 0x245432449898df2 0x26224c6c3af1317) (w 0x2534210461b8c36 0x2334369494d8d12 0x1a0e45186829313 0x228e2ea81d7033d)) (q (w 0x228c0c6819104d1 0xc3c2dd84750bae 0x30a2ebc29502ee 0x58a0a7c413029e) (w 0x25040b14413931a 0x53e053814e9147 0x1eda4c6c7290d79 0x8ec3d7498f92aa)))) (q (q (q (w 0x1f142ec85db0f82 0xb4c16887a69323 0x206c16887a09327 0x1e8c168881c932b) (w 0x26662938510932f 0x263a4cdc8ab02c5 0x194414844138826 0x25ec4bc801a8ca3)) (q (w 0x25564aa882692f3 0x16424c7c4b902a5 0x58a4cec5010a0e 0x6ea4cfc20711d2) (w 0x4643d041bb831a 0x17424d0c81b0f7e 0x9aa4d1c5030a0e 0x1c524d2c0d90472))) (q (q (w 0x26a62bb89a78c3a 0x26ae282839d0ac9 0x126a4d6c21705f9 0x23942b849af87ba) (w 0x17c031808e9363 0x78411782c29367 0x26de34c82f8936b 0x182a4dcc6830411)) (q (w 0x1c32789bb8e62 0x14942e049bd8332 0x167e2cf85c2937f 0x30a4e0c4530b85) (w 0x1a6417d49c3881e 0x81445482fa938b 0x18343058006938f 0x188c33f825c8c17))))) (q (q (q (q (w 0x97c46485c48c1b 0x19fe20384ca8c47 0xb1434c82cd05f1 0x9ec13e87849193) (w 0x272e16688e09393 0x170a310c6210d25 0xa0c4e046938506 0x27360d485129383)) (q (w 0x13d60c9850109e9 0x15624e7c61d0d09 0x81a4e8c06300ca 0x9f417e48e591ca) (w 0x275629385c493a7 0x1a7a35dc8d30d75 0x166c2fe461d8c3a 0x187630e871491a7))) (q (q (w 0x180238ac57505fa 0x1ec24ebc59b059a 0x12cc4ac49d984fa 0x8124edc49312b3) (w 0xfc424d49dd9362 0x10342da49df8256 0xbe4498825c93c3 0x31c0ad825c9263)) (q (w 0x156c469415b8506 0x278e24382c691a7 0x279624e859b0c01 0x1bea4f3c12b0929) (w 0x10241fb46fb939e 0x27a62ad8602939f 0x6a412d49eb859a 0x27be208860293db)))) (q (q (q (w 0x27c618e831f0935 0x1ad2362c7310d89 0xb9430046b58e62 0x27d6367871093e7) (w 0x126a4fbc2831065 0x1ca437c49f987de 0x27f6256833693f7 0xcda16ac2d50f25)) (q (w 0x117c19b49ff8816 0x280e21a8a0188b2 0x9c4141826d0fed 0x1a0e3418202940b) (w 0x143a503c471066d 0x16dc2e748cb9196 0x282e25589fc9413 0x77a506c4490b85))) (q (q (w 0x24b43884a0f8a4a 0x144437d825e9423 0x284e29285d48df7 0x76c29c4a1584e2) (w 0x175250bc5cf0ba6 0xe0424d4a1983ae 0x287633882049437 0x6ea33ac9470ce9)) (q (w 0x287e1358947839a 0x1db400d4a2184de 0x246412e476d8eee 0x1c4dd86a69447) (w 0x8cc4de49bb8646 0x17e42dc4a258462 0x66e0cd801a944f 0xc3418581d30551))))))) (q (q (q (q (q (q (w 0x173c2838a088553 0x28a61b683369413 0x13a2515c23b04dd 0x11ec516c4ed0736) (w 0x13a2517c32b0662 0xb2a518c4eb11a2 0xa4c1854a338476 0x24964928198946b)) (q (w 0x28de275836b09d1 0x17f251cc2cd0c05 0x14d42e74a3b881a 0x28fe1b2834c947b) (w 0x137a4bac97509b5 0x1ba438c4a41879e 0x29161f784349487 0x291e25b837d092d))) (q (q (w 0x1642476c45d11d9 0x29261f684950822 0x1802525c44709b5 0x11942e74a4d895e) (w 0x76c2e94a4f8a6a 0xd9421a4a518b9e 0x184c0cc4a538876 0x2956125857f0c27)) (q (w 0x295e1cd83a30125 0x107a4bfc56712fd 0x125252cc15f127e 0x4ba52dc49b072e) (w 0x57a52ec0b3057a 0x8ec2cc4a5f8192 0x5e41e884ea94c3 0x2996279859094c7)))) (q (q (q (w 0x299e12e894502c5 0x16d2534c2df05f1 0x24bc17c4a6b8b1a 0x13a40b783d6925f) (w 0x29b6198832d09ce 0x29be210895d09bd 0x28c2538c1690615 0x11b419b4a318c0e)) (q (w 0x11ac5034a7388e6 0x231646284de940f 0x29de1e18a7582c2 0x171253cc11902bd) (w 0x22fe2938453117e 0x1b9a53dc5630aa1 0x8ec2c946e79486 0x29f61e085749487))) (q (q (w 0x156253fc3c109b9 0x260c1d54a818702 0x24dc36a4a8389be 0x8bc533493784ba) (w 0x2a1e4c58162950b 0x58a544c94504b9 0x57a545c41f127e 0xf042b74a8d918a)) (q (w 0x25064a0815e951f 0x7a45194a9181aa 0x2a561dd84de9527 0x9b254bc227061d) (w 0x2a6e0d88a998532 0xc8a54ec2e314e1 0x2a7e1da86b18d62 0x29c2550c1d9061d))))) (q (q (q (q (w 0xdc28d4aa385d2 0x2a9e2778558954b 0x29ba554c53d0c11 0x1ba436a4aab8196) (w 0x1ba60f488f08dab 0x10c2556c17509d9 0x14fc3044aaf869e 0x1bac3518a689563)) (q (w 0x1a2635286889567 0x2ad621880350869 0x135a55bc29d0ba5 0x2aba55cc56f0dce) (w 0xd41364aaf956a 0xa6c2ea4abb806e 0x2afe23084e6957b 0x9a413580330375))) (q (q (w 0x15bc4fa841c9583 0x10724fac3c1067e 0x3540af4ac3867e 0xe841ce84e6958b) (w 0x1bb439886a6958f 0xfb419b46a78646 0x1abc36e871e8ddb 0x1432564c3230b52)) (q (w 0x74c1364acb8a4e 0x1b8c368841e959b 0x2b461498268959f 0x9ba569c0b104d5) (w 0x175256ac523006a 0x2b5e299851b039a 0x2b6629981b30a35 0xc8a56dc5670c11)))) (q (q (q (w 0xdc1a646ab8d56 0x148a56ec5190a36 0x17f2467c519119e 0xddc2aa4adf8b56) (w 0x152c2cc4ae183c2 0xdf4256849295c7 0x2b9e4ac8ade95cb 0x1754574c1d10a71)) (q (w 0x10ec070847c95d7 0x1abc1914aed8862 0x2bbe1be84928d5f 0xbe2578c5b90b21) (w 0x187417d4af3851a 0x15860fb856095eb 0x58a57bc7270b7d 0x193635280c50c9a))) (q (q (w 0x2be61d6898309b9 0x58257dc3770786 0x1afe35f87170c92 0x261426f4afd875e) (w 0x2c06205849295ff 0x29ba581c12d0935 0x35412e4b058192 0x2c262a48492960f)) (q (w 0xbe2559cab309b5 0x1be2585c5c51162 0x12f42fe46f9931a 0x102c27644bd8b5e) (w 0xb8c162498d89d6 0x2c3e24e84d6961b 0x224a588c4c10bf9 0x13343044b13867e)))))) (q (q (q (q (q (w 0x2c5e1be8336962b 0x107258cc5671629 0x9ec17e4b1b9286 0x9ac0198268963b) (w 0x2c8614b85d2963f 0x30a27ac32109e9 0x6441224b238152 0x6e60c681b8848b)) (q (w 0x16d20dec18d0379 0x141c2db45b58a0e 0xd4618d83508b6f 0x90a1a6c31b0699) (w 0x63c0f542438322 0xfde18f83f683d7 0x16ca1a7c31b069d 0x64412045b38a0e))) (q (q (w 0x16e628385b88483 0x14da468c31d11a1 0x140c29c45378a06 0x14ee281853a8a73) (w 0x27e22b2c5050ac9 0xbcc44849f989a2 0x273e18f89ce964b 0x28fa4f0c50713c1)) (q (w 0x141c5354a3f8636 0x289e2088a2694d7 0x16a255fc4cf157d 0xc4c1a145a989fe) (w 0xdee18a837a8687 0x14ba0f3c18703cd 0x13fc2d3452f89f6 0x8de0c482368b4f)))) (q (q (q (w 0xf921f3c31707cd 0xc5c1f143e5862e 0x6be0c281ae87c7 0x2a6a278c18b09e1) (w 0x1a344b04a9b81ba 0x258618e8a308d1b 0x29b2502c28d1409 0x13fc52a4a31897e)) (q (w 0x29b62238aaa94ab 0x1a30ac615000d 0x183c00346178c2e 0x1e30880068c1f) (w 0x662052c6330149 0x194c0cc46118c9e 0x193e32a81988c67 0x7fa0ccc6570331))) (q (q (w 0x1aa419141ff8cd2 0xc8e35683228ca7 0x177a201c6cd0805 0x1cdc2ef46558e6a) (w 0x19a639c85de8caf 0x18fa2efc73b0bbd 0x1cfc052463f8e7e 0x100e39f8402814b)) (q (w 0x18b231bc7290c6d 0x1a94318462d8e2e 0x18e635286388c63 0x1aca320c6a50c81) (w 0x1cc431d46a58e62 0x196e398865a8c77 0x198232fc7310cbd 0x1ccc30746618e66))))) (q (q (q (q (w 0x194e39986528c1f 0x1c0a354c7230ddd 0x1c8c00346ad8e46 0x18ce3918632800f) (w 0x1bc2355c7230d55 0x1c3c31446b38e1e 0x193e387864e8c53 0x18d2191c70f0645)) (q (w 0x1b7436446358dba 0x185636e86148d93 0x18aa357c6dd0d5d 0x1a5c333462b8d2e) (w 0x19f634b867c8ccf 0x6a30bc6970c2d 0x64c00d418d831a 0x60e0c1801a8327))) (q (q (w 0x6a0c7c18f0035 0x1f5400d41918322 0x1b363f0801a8d2f 0x6a36ec7ab0035) (w 0x1fac00d46ef8fce 0x1c0e3c6801a8de3 0x6a387c7ef0035 0x340cf401b8e96)) (q (w 0x4e009819e801b 0x67a00bc017033d 0xc64278419f8fae 0x210c3f144f189f2) (w 0x1c5e2048a6a89f3 0x64a391c507144d 0x1f4c0c141938642 0xc4618886968307)))) (q (q (q (w 0x67a34bc8410d99 0x1ed436e419f9086 0x1b7642386ee8d9b 0x1c0a377c84b0de1) (w 0x213c38746f18f2e 0x6e3aa801a8e07 0x2952387c2e5124d 0x2c6c46147298312)) (q (w 0x1cce17a85c08e63 0x1cd6009800d0321 0x288239bc2d105f1 0x15d239cc00b0162) (w 0x107a39dc2fb0c3a 0x97239fc5c31286 0x10242cc474b8d12 0x354533478d8b26))) (q (q (w 0x1eae35f83b08f2f 0x58c06980cf0c2d 0x1f5616e86188fa7 0x15d23ebc2d315e9) (w 0x6dc13647e1934e 0x1f9e30b86f48fc7 0x130c1e8816f09d5 0x1fbe45885c48fd7)) (q (w 0x23640b1484185fa 0x249e1e285749087 0xf1435fc6bf0759 0x29561728602944f) (w 0x9a2535c3dd083d 0x32452c4aab8396 0x2c6e1a5843a95eb 0x1cfa593c6a305f1)))))))) (q (q (q (q (q (q (q (w 0x227c17c473f8196 0x2ca62048600913f 0x107a595c0c50871 0x156c2b74b2d8196) (w 0x1cfe141873e965f 0x2a2a382c6af0e09 0x170a598c4490192 0x1a8c39282f913ae)) (q (w 0x139a599c6d70d9e 0x15744924b3587ae 0x8ac1874b378abe 0x2cee26684e89673) (w 0x125259ec27114d1 0x125a59fca5f0226 0x16c42fe4b418226 0xf741bb84929687))) (q (q (w 0xbf430e8576968b 0x1ce605b87388c3b 0x29c25a3c22f0589 0x82c1864b49852a) (w 0x2d36018843a9697 0xcda5a7c5b50bf9 0x2a625a8c4c70992 0x102c51d4a998366)) (q (w 0x159c45c4a3b969e 0x2d4e27985509173 0xfac2c84b558ace 0x150c24c43eb8b5e) (w 0x1aac36d84a896af 0x1b6e26886088953 0x158258dc0e51635 0x149c2b78577071e)))) (q (q (q (w 0x1c1e30c87068ac3 0xbe45acc91109b5 0x2d76029860a96b7 0x29125afc12713f1) (w 0x4b450d4b6181c2 0x4b41c084969437 0x2d962be88c296c7 0x1b8c36788af083a)) (q (w 0xe0424c4b678dbe 0x2c8c0864b69825a 0xf045b384de96d7 0xddc1d64b67867e) (w 0x2dbe2be841e96db 0x2dc60db83490a45 0x2dce29183670a35 0x136a5bac2e5058d))) (q (q (w 0x31421d4acf959e 0x2de648784de96ef 0x2df62b78b7b8e32 0xb2a5bfc34b0871) (w 0xd1c21c4b818486 0x2e161c089f89707 0x4960f48125058d 0x2e1e24b80b507ed)) (q (w 0xcc4256837d15ca 0xf7420e4b89899a 0x2e362b285509717 0xc2c087814f0221) (w 0xedc2ae856e829f 0x2e461bb8496971f 0x9a25c9c563169d 0x29c0614b958476))))) (q (q (q (q (w 0xbe2053c10f0222 0x129c26e49d793ae 0x12e425a8336972f 0x15441d08564896b) (w 0x1c16382852e9733 0xc225cdc6bb0ae9 0xdc0dc4b9d852e 0x9ba5cfc51b0a32)) (q (w 0x17ec1634ba1848a 0x2e961ee84929747 0xf861f080cf0845 0x2e9e232845b066d) (w 0x15645d4c06703d5 0x2eb60728b7e9757 0x2ebe24f843f09ad 0x2ec628c836515b9))) (q (q (w 0x2ece23b846f066d 0x22525dac2a3061d 0x174a44ac40b0736 0x2e1c2494bb78b6e) (w 0x2ee62688ada970f 0x180c5ddc563066d 0x2efe15185d4977b 0x3c604580f102c5)) (q (w 0x29ea5e0c2e90c05 0xafc2ab4a7b86fa 0xdf452385630c06 0xb1c05982429787) (w 0x15042fb8bc58586 0x29ec3038bc2978f 0x2f262b384f49787 0x2e225e5cbc30c12)))) (q (q (q (w 0x8e41374bcd88c2 0x102428a8436979f 0x3842ea85d304da 0x1240874437853a) (w 0x1f5e3eb85768a2b 0x16625e8c035147d 0x244426f4bd387ea 0x2f5e063815e97ab)) (q (w 0x2f661d083990925 0x2a325edc4b715bd 0x3743f14bdd8782 0x13445ec8ba68fc7) (w 0x8ec1624bd987de 0x2e9c5ec8bda97bf 0x1a9e35384f097b3 0x135a5edc741075d))) (q (q (w 0x2b025f0c3c1130a 0x12bc2734be38476 0x2f9e0eb853897cb 0x2fa619685b1142d) (w 0x2cb25f5c5b1066d 0x2d0c19b4b2d888e 0x45c3e94b4392b2 0x1b9c2ba47d382c2)) (q (w 0x2fbe25a849697db 0x58a5c9cb93066d 0x1c9c26d4bf1818a 0x87c11186188e4f) (w 0x2fce06a8162843f 0xc2a5fac16d0615 0x1c7c2d34bf7852e 0xe5c4ff4bf98d5e)))))) (q (q (q (q (q (w 0xb94346830a97f7 0x2ffe0968a9297fb 0x30061f980e30869 0x1642601c5ad0b21) (w 0x8fc1654c0587da 0x165c15e8494980f 0x30262d783ed0c02 0x137a605c44509bd)) (q (w 0xa942ea4af795ee 0x93c2e04c0d8a66 0x30463738576981f 0x15da609c3cf1482) (w 0x12b45c34c158a4e 0x2e4a60bca0708c2 0x166c5264b938982 0x306e19f8afc9833))) (q (q (w 0xfda60ec0c714cd 0xa842ea4c1f816e 0x308e10583089843 0x1744612c40d0b6d) (w 0xf3c5f68a40984f 0x30a660884de97db 0x164a615c9a714f9 0xf042bb4c2d89e6)) (q (w 0x29fa618c9a7185f 0x13cc4674c33921e 0xcc058818c986b 0x30e60f482c6986f) (w 0x10e261dc1e10409 0x129c5594c3d88c6 0xb7c25389749567 0x31061468808987f)))) (q (q (q (w 0x63a621c6eb09b9 0x13cc2ac4c4580ce 0x31261e184dc988f 0x2d6a625c5db0fe9) (w 0x812626c453051a 0x84c3084c4f9152 0x12fc19b4c51841a 0x84c0cc4c538986)) (q (w 0x4c3e44c55841a 0x1d3262bc803002e 0x4a41634c598786 0x315e0068c5698b7) (w 0x317620684050b21 0x102c4fe4c5f89e6 0x125c05a849293fb 0x318e06488a298c3))) (q (q (w 0x315a632c9830759 0xa7c1874c579006 0x8fc1624c67844e 0xb9c090815498d3) (w 0x86429388408243 0x178c45788c29083 0x149c26b8ab90dc6 0x2d4e2b28b529573)) (q (w 0x317c5d88371066d 0x2f4a635c4f30ace 0x31b63fd87c911e2 0x16a2637c6df09b5) (w 0x19ec38f82370bb6 0x8ec434467b8496 0x1c7e2ed85d9102a 0x9ec4af84690ef5))))) (q (q (q (q (w 0x31ce4ac849498e3 0x285a63ac1a1040d 0x253c63a4c778b6e 0x31ee2ad857498f3) (w 0x148c29281a10c45 0x253c1024c7d8a32 0x81a640c1e118ff 0x102c24a46758cea)) (q (w 0x24cc17e4c83866e 0x321605781909267 0xd3a643c2410b31 0x322621d843506ca) (w 0xfbc2cc4c8b87e2 0x323e0f789bc991b 0x320a648c3ef190d 0x9ec4994c8394b6))) (q (q (w 0x148c0e881b89267 0x31c43ff4c938a32 0x32560d4820698e3 0x148264bc1eb0ab1) (w 0xd1419b4c9986e2 0x734122826a9937 0x1d3a64ecba10376 0x268c43c4c9f8436)) (q (w 0x2c7610c8b1c9943 0x10e2454c8a90405 0x96a651c37106ce 0x2c02652c699125a) (w 0xc041534b018a92 0x16da653c5d314a2 0xe842ab4ca98bf2 0x148a655c37d092e)))) (q (q (q (w 0x320a656c02f0062 0x25ec21d8435068a 0x32be10c89c6868b 0x15d2640cc810dd5) (w 0x32ce2ad8cb18766 0x2c0c1fb8407092d 0x78c0f289bc996b 0x32e620383f6996f)) (q (w 0x31ca65dc1a910cd 0x31ca65ec33707da 0x27c419684b31652 0x32fe0d082029653) (w 0x26f2660c2dd1249 0x155a039c07100e6 0x17f42ff84850576 0x26f62fd89e2890b))) (q (q (w 0x278e2ac8607092d 0x330e29f848b0c11 0x26f430082bd13c5 0x182423f8600937b) (w 0x330c4de85410576 0x164405b8241090a 0x1562242c5ab0b26 0x2bf24dec5530732)) (q (w 0x8644ee49e3878a 0x20a44fa882e93bb 0x13344fac9dd104e 0x18242a884250ab6) (w 0x1644292843d07ba 0x331616f8cae9987 0x331e436879b1052 0x20bc664c33f075d))))))) (q (q (q (q (q (q (w 0x81410c856b104e 0x1bac36f894f0e82 0x12e44fa8cc709b6 0x27e424b849d095a) (w 0xcdc292843d07ba 0x164418f8c5d06e2 0xf142bb49f58a06 0x330c30389f4998f)) (q (w 0xb0415d830906fa 0xcdc2e6848503c2 0x75c281831f18ba 0x2dc1b885390482) (w 0x2df24fac5930b22 0xc3c1784b7d8782 0x32ec3ff4cc382a6 0x33361e287589997))) (q (q (w 0x31961e08c6509bd 0xcdc4de86071955 0x164418f8c5d06e2 0x3544844ccf8a06) (w 0x334e16f8cd18432 0x21b43cd882910aa 0x267a66ac7b90ffe 0x2df466a4cd781aa)) (q (w 0x336619f8c6299ab 0x1de266dc0d5083d 0x1a6466d8827163a 0x584323889d0da2) (w 0x8640d4893299bb 0x1ec43df87690196 0x1dba66eccdd0f6e 0x1ff43d6880519b2)))) (q (q (q (w 0x335423a8cdd99ba 0xfbc09485570ab6 0x10f41ee848506fa 0x164c2c880b70482) (w 0x90415e83090226 0x333c2e68593016e 0xcdc29c81d713ea 0x140c2c8831f18ba)) (q (w 0x125a4fac52506e2 0x333e266837d095a 0xcfc065894d04c1 0x21c43bf88590352) (w 0xa8466e494d9006 0x2d8c0898191001a 0x253450389fd199e 0x8bc23884cd08ea))) (q (q (w 0x90421e83dd063e 0x164c05b89f50ba2 0x1cd24a6c59107de 0xcac1998479054a) (w 0xf0406a841299ab 0x216443287bd067e 0x10f419b880310e2 0x335618f80b719aa)) (q (w 0x1e0406589371659 0x2cb642d8867100a 0x1ffc66ec3c1075d 0x1b4c344891513da) (w 0x10f419f841d0dae 0xf045bc868699bf 0x337c3fe885513da 0x253466a8477165a))))) (q (q (q (q (w 0x10f41ee822f07de 0x27d42e8827118ba 0x21b24a6c5930b22 0x1cd24fac8150bb6) (w 0x2d545d885050a66 0x2b6c2b384250916 0x164c2c880b7063e 0x294439a4425929a)) (q (w 0x2dc21285cf0a06 0x10962c98591063e 0xeb24a6c3ef0b21 0x15942a94b2d8782) (w 0x186c35e4cd5937a 0x224a30dc33f1626 0x154c1bb855b1736 0x1432449c3c10ab2))) (q (q (w 0x1b3c44c841d0b02 0x18543324581867e 0x4c00686ee9737 0x127452a4cdf90ea) (w 0x343e64ce18ab6 0x338e00b88190026 0x1efa672c19f031d 0x4c3664ce7867e)) (q (w 0x1ef400b87bd001a 0x33ae1e2874699d3 0x3400980170fa1 0x1e342dc4ced905a) (w 0x1c9c2e14cef8b26 0x33c605b849a8e4f 0x148a679cb730699 0xcfc4134cf589e6)))) (q (q (q (w 0x13cc28d4cf7905e 0x33ee19c852299f3 0x137a67ec8990a1d 0x90c16149839306) (w 0x16cc4f785b499ff 0x27be1e084de8b67 0x32680c3f31911 0x159c2904d038542)) (q (w 0x1d942ce87609a0b 0x34262d585fe9a0f 0x342e1d9833f14dd 0x23c04b839f00fd) (w 0x5541d1807c873f 0xa84187415182a2 0x1edc26787b89a1b 0x34462298bec9a1f))) (q (q (w 0x344e21a8ab501cd 0xbda68ac2f1058d 0xf4c19b4ca5994a 0xdb41ea43d187a2) (w 0xdc45744d17873a 0x2baa68cc5d10ba6 0x34642db840d065a 0xe04093849695d7)) (q (w 0xf6419583da9a37 0x1ef43da8a0a87b3 0x3476293857087b7 0x25441d54d1f8432) (w 0xb9c62d4951883a 0x348e17283089a43 0x349617d89eb0ae9 0x1bac37286a3134e)))))) (q (q (q (q (q (w 0x8401e4d2789be 0x22c26f83af06be 0x133c61e40218786 0x34a62ee87c0987b) (w 0x348a695c069025d 0x29b43b44d2d8542 0x34c64ac86009a5f 0x22e2699c1290929)) (q (w 0x325a69ac37106ca 0x33a40d982410022 0x159c3da85990dd2 0x159c5a94d3789e6) (w 0xd16268834496a7 0x9b269cc06b03d5 0xf046974d3b83b6 0x133420a87b9021a))) (q (q (w 0x31ac1f68a490b22 0x1ef43da837d066e 0x76c3db833909e6 0xac01a8ce915ba) (w 0xb043d6834b0692 0x1ed469c823b11e2 0x105603584f30ace 0x29261a583f30d99)) (q (w 0x2c5c1a483f50d99 0x1ac20a85990f1a 0x105627987bd0f6a 0x31ae1fa83810d99) (w 0x902697c917040d 0x34f60088069058e 0x1ee43d882191125 0x2cc24a84cd0612)))) (q (q (q (w 0x72c0d98d3d0d9a 0x17dc2fa8ce9039a 0x31ac2c8859915e2 0x1ef4196834916e6) (w 0x159c20a85530672 0x16bc2b2489389e6 0x154c69ec3ed0b22 0x10544de8893066e)) (q (w 0x13cc3da87bd0ace 0xcc41f58b52882b 0x34ec28d43eb89e6 0xfac5dd8af09127) (w 0x13cc3de87b51492 0x34f21f5c41516aa 0x2f6c3884b538662 0x24c3a383c50ade))) (q (q (w 0xe941ce853b03ae 0x32b40158b53066e 0x1ed456e834d0a4a 0x2d542ad83390f7a) (w 0x15be2798567082a 0x15bc4fc806707d5 0x13cc2b384150ab2 0x15be1e283ae87d7)) (q (w 0x1f125a9c0930e8e 0x72c6744bbb8bb6 0x82433986c116a6 0x78419c89d100be) (w 0xda41b184150ab2 0x159c1f58b730342 0x17d424c4bdb89e6 0x16442cc8af10166))))) (q (q (q (q (w 0x112439f4cad87ea 0x2f6c65686cc8e7f 0x2d541f5832d0692 0xfae27987bd082a) (w 0x10561b28ad719d1 0x2f6e1f584f30ace 0x32b656e853319d1 0x159c3da8a4917b6)) (q (w 0x34da5edc3eb09e6 0x33a4299851b006e 0xdf41f584f30ace 0x1ef43da8337137a) (w 0x13cc1f585ad0ace 0x23c42ed87ae9a6f 0x2f6c2cc8d370692 0x2f6e3e284f30f6a))) (q (q (w 0x2dc36683491959 0x2f6c2c885931492 0xfac27985670f6a 0x292656c8ce88693) (w 0x2b662798567090a 0x13cc2b38a4907d5 0x26f420a83369493 0x1ed42d682410dd2)) (q (w 0x2427985670f7a 0xfac56c83490022 0x13cc52484251492 0x245c104441587d6) (w 0x26ac0e581cf16a6 0x6840f0805f19d2 0x159c6358558937b 0xfac56c83490012)))) (q (q (q (w 0x105627984150b32 0x2d544e883391379 0x33a4299851b00d6 0xfac56c8349082a) (w 0x33a2035c56709e6 0x13cc2b3852303a2 0x180a035c06b1172 0x2eec3d74349893a)) (q (w 0x11142ea87c287d7 0xa5c1344415887a 0x207c2248770937b 0x2024224876e93a3) (w 0x2b6614b85d49493 0x2d4e22284490ef5 0x2d4c3c2844710d5 0x2154229877896a7))) (q (q (w 0x31ae229876897b7 0x912656c293061d 0x144269bc58d016e 0x269c6634d3b867e) (w 0xcb419883d69a7b 0x2f6c42f4d3f89ce 0x25e44864b5396a6 0x10c41b38aae97b7)) (q (w 0x1e0c22388689a83 0x9a405782449a87 0x2b841d64d4584da 0x2b863a383c3040a) (w 0x17526a3c06b0f81 0x2d4a6a4c43106ce 0x173a6a5c43d0baa 0x141c19a850308f2))))))))) (q (q (q (q (q (q (q (q (w 0x17a42ba4d4d865e 0x1d0436f871109ae 0x35462f484d69a9f 0xdec0f386670d71) (w 0x253c10285db00b6 0x15742af8d510dd6 0x65c0f3455f8aea 0x1adc35c86ab0cce)) (q (w 0x135c02d84a306f6 0x243c10285db175e 0x157c38d8719129e 0xeb41d783150676) (w 0x1c120cbc3c11a9e 0x135e27d83130676 0x157e15182e30615 0x2a459182e30481))) (q (q (w 0x1c1608c878e8ccf 0x24025d7c22718ad 0x28042764d4f8962 0x354e1e8822a9aa3) (w 0x247a6aac3c114e9 0x117c4fe491f85a2 0xcac19884789aaf 0x30de18f8c369ab3)) (q (w 0x2ba2654c4111951 0x13444454ae98a06 0x356e0b98c669117 0x157a5fdc31d17f5) (w 0x5c39a455f82d2 0x19ee2bf867a8e6b 0x3522638c2f318e1 0x3c4764d4988ca)))) (q (q (q (w 0x2bc64ce8af091db 0x2fe25f4c33517d1 0x111c58244ff89fe 0x2ca619a8b28960b) (w 0x135a5fcc9a31a31 0x116c21b44d7867e 0x116e27e8b36886f 0x305a59bc4b31811)) (q (w 0x27c46414c0988d6 0x2040048082982f 0x20e2668ae48103 0x2f0a39ac19f0e69) (w 0x159c61a4ae5896e 0x2f2e25b8bca9787 0xeba604c4cd1811 0x16e261ac33f0786))) (q (q (w 0x20646714c8385ca 0x2d360168b4c99c7 0x4be004800b025d 0x22e42798aa50699) (w 0x346648784da954b 0x1d126aec3c30ec9 0x281c5904d5f8786 0x358e2ed88609ac3)) (q (w 0x3596122800b0375 0x9b26b3c33f1105 0x2dcc29d4d69805a 0xcfc66e453b8a36) (w 0x1ee40bc87469ad7 0x35be1e083c51adb 0x35c644185271111 0xcb419884071669))))) (q (q (q (q (w 0x154c69c8550966b 0x1c1e383852e9a73 0x1f0a6b9c1cb1a89 0x35d629285270ba2) (w 0x35de43f85271109 0x3400980170e05 0x33cc2914d7990f2 0x35ee2cd88c099e7)) (q (w 0x39a6bec4090869 0x133424b4d7f815a 0x360e1d2807e9b03 0x9aa6c2c0ad0589) (w 0x8ec6774d8781c2 0xf361e6845a9b13 0x362e5f181cb1729 0x21e443a859d10f9))) (q (q (w 0x24842ce8cde9b1b 0x3400980170e06 0x5c0c94d8d9b1a 0x363e280800d0026) (w 0x6326c8c1e10585 0x10242db4d93802e 0x365e1e287609b2b 0x1ff234ac64f0d29)) (q (w 0x104463b4d999492 0x366e29385c098ef 0x33c60958cf10589 0xc8418e83271719) (w 0x367e1f78ab49b3b 0x368608b81150c2d 0x4f26d1c129092d 0x33a2038c05900e2)))) (q (q (q (w 0x3696187813d844e 0x155a6d3c7350595 0x1cd25e4c5551792 0x8ec1614da9844e) (w 0x2e54019826a9b57 0x1cd41354dad8476 0x17fa6d7c0330362 0x343c30445b38b66)) (q (w 0x343e3b4844908a6 0x36c638b84870c01 0x10ec4bd836513fd 0x149466349ff886a) (w 0x36d61e788c09b67 0x36de2d8840b0ba5 0x35a26dcc90f13dd 0xdac2ea4d69805e))) (q (q (w 0x11d40744dbb86da 0x16da6dfc4611b7b 0x86c3a34dc18476 0x33ae67585769b87) (w 0x230a6e2c0e304d5 0x6cc39a48cb9196 0x33ca6e3c26b04da 0x153c24c4dc98366)) (q (w 0x2c419585990996 0x10ac27080e908f2 0x30dc5714dcb81fa 0x372c30481e915c7) (w 0x2b642e8840d184a 0x7440d882e505c6 0x72c18782bf04d6 0x1f026e5cce90526)))))) (q (q (q (q (q (w 0x7a45718dcd8bb2 0x1ee2571c26b0f8a 0x232a6e7c4a7099a 0x165468785270b36) (w 0x2a4c0cd8c3701b2 0x1f04677832109de 0x372c3e18ae30bb2 0x6c40d082e50f8a)) (q (w 0xa4c13581b30f7e 0x1b32465c2bf19d2 0x232c16580ad025a 0x33a40d8829304d6) (w 0xa4c5ca8dcc9197 0x232c17287c519d2 0x232c17289909197 0x2b8e6138ad89197))) (q (q (w 0x144a613c0e504d9 0x222c3db4c37867e 0x14942888339067e 0x14a42874d0f8baa) (w 0x323405c84ef08b6 0x305c08982bd0276 0xfbc23484650ed2 0x1ecc3de8cc90f6e)) (q (w 0x2e63e082cd0f52 0x100c09d80a107cd 0x1da437980bb0d92 0x14440b984f1067e) (w 0x15a468687470a1e 0x2e4103820b0436 0xf0430381bf0bc6 0x1bac320894f0dc2)))) (q (q (q (w 0xa84687843d0e82 0x29fc36f889919d2 0x129c2ec87c10352 0xb343dc82e30f12) (w 0x232c3d682e50f8a 0x17cc2cd8d748143 0x343c21e80a116fa 0x17643e08ce90542)) (q (w 0x1cf436f88990352 0x232c3d68a7f0dc2 0xb943e284a7059a 0x2863dc82e30f12) (w 0x143c227844b0d4d 0x1f0c2938ab9171e 0x1b9444c89a70142 0x6a41e08a7f0dbe))) (q (q (w 0x129c3dd87b30bb2 0x1e2417287c50f72 0x28646587ad05c6 0x1d0436d8cc90f6d) (w 0x129c1e08a7f0dbe 0x1e2417287c50f72 0x2863df80a105c6 0x28405cc5d91a8d)) (q (w 0x1752050c2e50f8a 0x14cc05dc5d1184a 0x7540a7413b8542 0xf9e0bb830f09d2) (w 0xa0c22480cb0c45 0x116e14d8d8e8807 0x1dfc00980170ed9 0x2492294c77f001a))))) (q (q (q (q (w 0x13741c881f9038a 0x22404582fb05fa 0x10fc31686990dbe 0x29dc324889d0886) (w 0x24922b4c3c302c2 0x7e40e2835f087e 0xbf426f84dd0722 0x1b7c044808b05f6)) (q (w 0x192444e862d0d32 0x5c006818e86bf 0xa4c6c78cee8bc7 0xc7464b4623852e) (w 0x3740be4641802a 0x177467146a784da 0x232e2d585d08dc3 0x2e3e37785dd0f99))) (q (q (w 0x17fa64bc2e50585 0x177443f4dcb85ca 0x201a6e9c81b1ba3 0x1de26eac7f50bba) (w 0x5f26ebc0d5018e 0x6a437d4dd98976 0x5c00687dc8df7 0x3244094ddb8026)) (q (w 0x1ff26eec7710f5e 0x377e6eb876f0192 0x37860d480c70f01 0x8126edc8651bb5) (w 0x3436e4de392e2 0x37964388013002e 0x267a6f3c01719bd 0x6a44404de98352)))) (q (q (q (w 0x27fc24a4deb9012 0x37b626883ef14b6 0x37be1b1836b1115 0x24a26f8c8c714fd) (w 0xec26f9c00f1236 0x35412f4df5867e 0x37e608c8bd69bef 0x17042bdc57b0a1d)) (q (w 0x144c1bb8aa69bf7 0x5826fec33f1bea 0x380634c8dff913a 0xbe2701c21905f5) (w 0x36bc1364e0584f6 0x27c11982609c0f 0x38261d285648467 0x21a2610c5331841))) (q (q (w 0x38364368e0b8bb2 0x30ea707c6891bed 0x85c4cd4c3b8ce2 0x1ee406a88549c23) (w 0x19f43904e1389a2 0x385625d86008cfb 0x173a70bc8610f32 0x8a270cc5070a06)) (q (w 0x25604a809103aa 0xc8418f832915e1 0x155c5728ba88453 0x386e11d85949753) (w 0x1aba70ec40d08f5 0xb643ea4e1f893e 0x30c6618869e8fab 0x3886251849f0d61))))))) (q (q (q (q (q (q (w 0x387a54ac44f1529 0xd8c56e4e1f8946 0x2fc1fb4e238a32 0x389e096890c9c4b) (w 0x1862714c1f3111d 0x1a7a715c28104ee 0x17bc2b84c2b9856 0x2dcc19b45ef8b82)) (q (w 0x15d42f484dc9c5b 0x1a84487869f134e 0x1c2c71482049c5f 0x14b4225838f0d5e) (w 0x15dc2ba84df09ba 0x1a7c35089a7121e 0x259e0f489668e17 0x1e62714c3f513cd))) (q (q (w 0xfd42ca4e31894e 0x38d608e860a9c67 0x1e6271bc4750ba5 0x12fc1e84e398232) (w 0x29cc25fc4ed09d2 0x8946634e3b8fd6 0x38fe14f86789c7b 0x1e6425881711201)) (q (w 0x20e442c81130232 0x390e068860a9c83 0x15d426e855b0691 0x1a844d3890f0693) (w 0x166c4df4e458d3e 0x391e53984e8937f 0x30b62938c2d10b5 0x391a724c5631765)))) (q (q (q (w 0x1ac2723c563099a 0x158c5884e4b8896 0x393e1e0891e9c9b 0x1a82728c47f0b29) (w 0x21647234e539866 0x234c2b84e479072 0x57a469c5270b82 0x288a72ac89d056a)) (q (w 0x288e0af8647055a 0xe745394e578562 0x396e2ee885c9cb3 0x133424a4e5d9026) (w 0x13ac23683d09cbf 0x16ac3004e6189d2 0x399615286789cc7 0x582733c377144d))) (q (q (w 0xf0445f4e698232 0x17f41d98b2e9cd7 0x2cbe21e859b09ce 0x1964465837112b1) (w 0x39be12b81629cdb 0x39c614081a304b5 0x592739c1a90411 0x38d212cc20904b2)) (q (w 0x15945e4411b8236 0x390e0668e429c6b 0x143a73ac6710411 0x68c5124e7789e2) (w 0x28960f181e5034e 0x281a73cc4ad14e5 0x130e27584ed0986 0x39ca6b1cd631025))))) (q (q (q (q (w 0x22f449688f30566 0x255c0d482f90d32 0x39ee3fe882710be 0xad415988f90f6d) (w 0x204c3fe81a911f3 0x2ecc2b18ae69cfb 0x19643bc8e7f88ee 0x864652827104f6)) (q (w 0x39ec2ee885d1cfa 0x204c41c88590352 0x32964138d630ffa 0x1ff447988f91025) (w 0x217c17c8699125a 0x301247cc82712ae 0x6845b983370b5e 0x13cc53d88f9180b))) (q (q (w 0x21642ee885d0ace 0x216c6b188131072 0x13cc24248f9994a 0x23e42ee885d1cf7) (w 0x358c4098ca510b6 0x347c50888f291f3 0x1a0c4794a118352 0x159c2798b730342)) (q (w 0xcdc10c8a1110b6 0x180c2d7855b0ac6 0xabc42e84bb0c02 0x216442f85dd055a) (w 0xb346b187fd1072 0x204c47c82d10f32 0x16ac42e4683904e 0xb4434185dd1c2e)))) (q (q (q (w 0x204c41388f9059a 0x1f9a341cd630bc2 0x143c28884f1004a 0x1acc38e85a88fcf) (w 0x17042e284f10896 0x22bc4fd871d8a1e 0x23cc3378e7291e7 0x8c40d4885f0bc2)) (q (w 0x187c0b287b68463 0xad40d482090ce6 0x149c159823104aa 0x204c6b188550bba) (w 0x164a118c7fd10be 0x20dc3f3809b0482 0x143c277885d0fb2 0x1852479c7fd0352))) (q (q (w 0xadc4798341014a 0x1b241f1820903ca 0x166c22582510de6 0x17042e2871d09e2) (w 0x2334392850f0a22 0x1a14340892d0ce2 0x17843ec883704b6 0x149c3fe81a910aa)) (q (w 0x358c42f88130bba 0x18d406b40a58462 0x13c43f386f3023a 0x143c2888233004a) (w 0x24644fd82b904c2 0x39cc336866f0d22 0xa0c0d487d9106e 0x35e1058206804b)))))) (q (q (q (q (q (w 0x1a241308e430f6d 0x1bd4278850f0dfe 0x7940f18e2b0c22 0x29413b8281004a) (w 0x20dc0d485270462 0x217c3fe87d910ae 0x30a012c8130bba 0xa7c087810d02d2)) (q (w 0x31445c8b9f06d2 0x270412f85250ef2 0x19bc45789190b82 0xcdc69a87fd0412) (w 0x2164279856714f6 0x592052c85b1072 0x82408ec6730c3e 0x166c1fa80a504aa))) (q (q (w 0xacc2c985990f1a 0x358c3fe822f056a 0x216c3db84f310aa 0x1a0c40985dd10ba) (w 0x390c13b8610814b 0x2364344816504b6 0xddc10a8b2d0d86 0x7840f282b7188e)) (q (w 0x20dc10382090422 0x159c42a87d910ae 0x7fa0f2c5dd10ba 0x180c0ab855b00de) (w 0xba425d81690422 0x46408d87990c22 0x215c41b82b90226 0x377c0668cb70fb2)))) (q (q (q (w 0x96c130827701a2 0x22f434889191ce2 0x2940f2866d0cde 0x1ff43ec8857106e) (w 0x1a0c3db885f1ac6 0x3014409802510b6 0x216c2b384f314f6 0x21642ee885d004a)) (q (w 0x966b188131072 0x2a3a037c2a10cf1 0x2b9c44c855b0e22 0x232c29283710a1e) (w 0x216c0d4806f0cb2 0x21742428e7b09de 0x20e442c80250bba 0x21546b187fd1026))) (q (q (w 0x78c10140258d06 0x149c73b40a583ea 0x2dc120411b8af2 0x7962d7860083c7) (w 0x2920ffc959066e 0x2960fa81fb1362 0x23343928c0f0e39 0x8c612d8685125a)) (q (w 0x46c37f894f0411 0x2941188e2b0dea 0x1f6442b81a90a4e 0x29642e85e10ffa) (w 0x23ec0d08b7303fd 0x159c2798a7b0f6e 0x20e442c80a510b6 0xab416688551ac6))))) (q (q (q (q (w 0x177442e8025055e 0x39b473140a59026 0x2174052885f00de 0x1a0c01282cd0bba) (w 0x358c409883910b2 0x13cc2d78e2c804b 0x377c3db40a58ace 0x13a472c8a3a8237)) (q (w 0x38da0ffc4af09d6 0x2b6c42d42318546 0x95647482048467 0x1de43cc821b1bf2) (w 0x5e40bb81710eae 0x17142cd8c2c8503 0x9621a0c85d0b86 0xd04397894f11b2))) (q (q (w 0xacc14084e9087a 0x133425787fd045e 0x1a0c720885f0bba 0x9664098d63004a) (w 0xa060bb815b0ef1 0x17741a080b30481 0x159c53d43419026 0x377c42d8a7309e6)) (q (w 0x1cbc344825d13da 0x2404274843d0682 0x20e442c82590502 0x12bc2ee885d0ffa) (w 0x1a0c720885f099a 0x9664098d63004a 0x234449e85891751 0x13ac25e8b1114e6)))) (q (q (q (w 0x391c48084e9146e 0x217441c885902ee 0xa0626684af0bba 0x217c14182590f6d) (w 0x1a0c14087790ffa 0x9664098d63004a 0x2b7c32c8563140d 0x12bc341825900de)) (q (w 0x358c01285dd10ba 0x1be409883910b2 0x315212cc4f319e5 0x176442e42819c3e) (w 0xda614d86788683 0xf8e32986d908a9 0x31445e8c7504d9 0x115617d89090d32))) (q (q (w 0x243225ec2990cf1 0xdc45f345c181b2 0x2d4231ac6591196 0x19644658e6306e2) (w 0x19b621e8a128ca7 0x21541668c3105f5 0x1a0629388270432 0x127425d8e4f0f31)) (q (w 0x812341c8550c06 0x1b6617d8691855e 0x347c38d86a3129e 0x86434086830ab6) (w 0x358c42f885b1026 0x6842884681904e 0x22f41e0870a8d07 0x1bd642b88370d32)))))))) (q (q (q (q (q (q (q (w 0x180c30085630149 0xb34168879916a2 0x6cc5b986f505f6 0x204c41c88590cf2) (w 0x1bc27982190bc2 0x204c3408e5b10be 0x2966b1882710aa 0x15c424e855b15bd)) (q (w 0x232c21e852512ea 0x127453f46818cb2 0x21741b486808deb 0x1a7c4d3806f0bba) (w 0x215440982cd05f6 0x358c41380a50432 0x269c340885c8e17 0x1a0617d869f0bba))) (q (q (w 0x1e6438ec6531cb5 0x21641b4868105a2 0x1bc42a88131072 0x358c052870b0432) (w 0x11dc2ea40a5904e 0x1b62385c29d0a62 0x15dc45e871b0d46 0x216c42f852711de)) (q (w 0x1b661e082190ace 0x1bc40983690d01 0xbf4138871c8d03 0xb341688e450f32) (w 0x8641e086d90d02 0x2154409883910b2 0x2960528d63104e 0x28dc71d856307ad)))) (q (q (q (w 0x13140b5860309d6 0xb4414687990ef2 0x216417d82fd059a 0x8f45e946819072) (w 0x1a0610c86808db3 0x158c1b48a070cb1 0x149c3998d1c8e3b 0x1f9e58a80a48e67)) (q (w 0x9b2479ca0709d1 0x58c47cc1a1018a 0x13ac0ba877891f7 0x234c3ab83b3051a) (w 0x22bc4d38cc70aee 0x216c34e869f0a4e 0x217c30385670d02 0x29425787e71026))) (q (q (w 0x3982340c8271ac6 0x86434047e782ea 0x14fc5c34681904e 0x1c7456f48d38b62) (w 0x20e442c85dd10ba 0x1a04257806f1026 0x19e2052c0a51ac6 0x1c761878681844e)) (q (w 0x24f641a82170409 0x202c4d8c27d05f1 0x179449749ed906a 0x235e1e188d69423) (w 0x232258ac0290219 0x2fcc3cb889d045e 0x2fcc44e88d69193 0x2d4640487c311af))))) (q (q (q (q (w 0x9cc13c821d0331 0xd7a10ec2f905f6 0xb7416c86190442 0x13747108e1f043a) (w 0x2fcc44e86df0d32 0x274e10b89d2843b 0x272e17d89cb0409 0x137c37586a3129e)) (q (w 0x2dce3fb82170786 0x2f4e350890f1481 0x274c46bc8d70f61 0x4a45b94be797a6) (w 0x33025a8cb5117ce 0x24241e4827304f2 0x85c06a821d1336 0x1fb441988890f86))) (q (q (w 0x10fc4ad884d10ee 0x10645a884450886 0x2f4c17e43c98302 0x2f4e46384de96e7) (w 0xb1c13681e1197d 0x58c1668113018a 0x253c46c82fb02c2 0x1bac5204c058d46)) (q (w 0x1efa607c217180a 0x1b7c3a08cc90172 0x30b660783c309be 0x58c41780c51b8d) (w 0x1b7c46c8741186a 0x1ec41e184df0dd6 0x137a616cc2d105a 0x85c60286eb1aba)))) (q (q (q (w 0x30b661688350f8a 0x2422618c5d91061 0x13741d7841b0bda 0x301436186eb0786) (w 0x222422287c3042e 0xf2461684451066 0xbe42f884da98eb 0x22bc34c86df0b86)) (q (w 0x1d1a2f8c647113a 0x1d3413e85f117e6 0x329622287510eca 0x176406288e30ec1) (w 0x238e37588d902c6 0x27ba65bc5d90ec1 0x3294471c74711c6 0x31d43b28763088a))) (q (q (w 0x33064a28df698eb 0xf24652cca50ec5 0x36d66c68db48793 0x2dce138821716e5) (w 0x34009818d04dd 0x37e639a819f002e 0x369a5b9c44516e5 0x2dcc6bc4da78252)) (q (w 0x36246da4e1799da 0x9c46bc8d8f088a 0xf2414c8e169b6b 0x1d746fc4e1798ea) (w 0x3ec1e482991c2e 0x4dc17c43c998ea 0x243c34c8ac509b6 0x31d6343892d0c3e)))))) (q (q (q (q (q (w 0xbf270bc2f10589 0x22bc34c85c50ada 0x57c5468647113a 0x390644e8bf29c5b) (w 0xb344f68e478d32 0x8bc7168113058a 0x9f406a8c7504ba 0x393e40587a70f8a)) (q (w 0x1bac72cc8d917e5 0x39b625384db1cc3 0x20cc3c987f7088a 0x1852738c7b1106a) (w 0x58406980cf022e 0x66473bc8d902c6 0x84c10682870dd6 0x30fc73ecab309b6))) (q (q (w 0x1f1c3fc878f094e 0x47a740c4451002 0x58a31ec0070c7a 0x3a0e13e80d50be2) (w 0x2aca740c4451d02 0x3a043d6878904fa 0x8bc70b4e81888a 0x38b4742c25d0226)) (q (w 0x393a63ac0d518ea 0x169a716c4451d02 0x1c841c685f30bb2 0x9cc62a86190d5e) (w 0x1374534820d04f2 0x1cf434c86df05f6 0x10fc5f98645113a 0x129c16f8e6d0886)))) (q (q (q (w 0x22243d288090f86 0x38b442688770fda 0x169e1e481671ce2 0x8ec390c5d90f45) (w 0x822736ce171c9f 0x3a1e0b188e991d2 0x3a2e0628e8983c2 0x9a413582cb0342)) (q (w 0x1c82727ce4f1d1b 0x393c09686f11b5a 0x1bba727c9a50f12 0x1cd454d82f11872) (w 0x269411d88751d1f 0x3a4e0f486cc9d23 0x1b32748ce911c2d 0x5843e0812d1b5a))) (q (q (w 0x23642ec8e910226 0x393c25384db0dd6 0x386a727c445134a 0x8ec70b4e9187ba) (w 0x3a5e0f48d149d2b 0x248474cca9b0e69 0x269474dce171d2e 0xeec4c24e9d90fa)) (q (w 0x3a724c2c33b152a 0x13d42ac4e9d9c9e 0x9ac13682c1036e 0x123c4908dad01ba) (w 0x26947278e9d025a 0x3a7611d8e8c9c9f 0x3a7474fc5d91109 0x59c72788890f86))))) (q (q (q (q (w 0x36b4096818c9d3b 0x3a7474f884f172a 0x26940b38e4f1112 0x30c611d8c309d3b) (w 0xf242d3ce9d0b4d 0x39b65598e6c9d3b 0x39b4750c11302c1 0x2acc2f887891d02)) (q (w 0x386a736c44504e2 0x166c2ce8831091a 0x385c37188af0b86 0x39c42538c3109b6) (w 0x11141388e6d0f26 0x11141388c748b3b 0x37e263ac7a7106a 0x31d44058e1b8532))) (q (q (w 0x16762ce887d0f8a 0x385a63acbf31011 0x31d474f823b1d42 0x1f0c5348699113a) (w 0x167441988890f4a 0x59c74e827101f6 0x1e5c3dc43c98792 0xb3472382f898eb)) (q (w 0x31d411787b9058a 0x20a43ff895f0252 0x68410b899e98eb 0xa641358269018a) (w 0x1ee43ac871f1bb6 0xf244368c751052 0x176411b4c758302 0x24b47428ac49cdb)))) (q (q (q (w 0x3545348699113a 0x1e6c3dc87ff12be 0x385a738c86d1052 0x1f72740c86d0e3e) (w 0x269413580dd025a 0x3a76436871f1d0b 0x3a74750c2991bb5 0x31d40b38e711d02)) (q (w 0x8943a643c98792 0xc4c18b842298eb 0x6240c282609ce3 0x31d471782fa9d03) (w 0x85c4e34c7598b2 0x3a8e0f0874d1d3b 0x85c3ad4ea597e6 0xf940028c548eb7))) (q (q (w 0xd5470f87db0d8a 0x108426f84a3093e 0x35473884db19b6 0xbec3ad82f904e6) (w 0x17cc2b584dc800b 0x83474086188ad7 0x174c2cd856b1c42 0x1d6c002843d0886)) (q (w 0xbec17c81c304e6 0x1b4434c86df1ce2 0x191c44e873d1232 0x3a8c06a8ea50c8a) (w 0xb2c16282cd0bb2 0x17ce59282fa800b 0x1d6e5f9889d0d32 0x31d2740c58b19a9))))))) (q (q (q (q (q (q (w 0x14942b8475b8eb6 0x136c17a843d0baa 0x24644d386df04ba 0x2fcc3238649113a) (w 0x1a8c4d64c7581aa 0x1a3c37582911d47 0x1d3462c864f09ba 0x6fc63a88010f8e)) (q (w 0x9545f94c758b76 0x1cd2753c2171d4b 0xb642f685eb18ea 0x268c076875b05ba) (w 0x59c002c005045e 0x88417e4ea98792 0x4a4754422184f2 0x1d043888e3c9d53))) (q (q (w 0x163424c83770756 0x10f420a85d30a4a 0x2e2c24c4eab8786 0x2a0c36f83770d9e) (w 0xb3474e4b8b89be 0x3aac16582c503c2 0x4a41e1833f1716 0x176405c87c10f7e)) (q (w 0x59c1e48ea90e8e 0x3545448ac49717 0x1a6406a860c9513 0x183616682f918ae) (w 0x17c39a833300f9 0x8bc30682c702b2 0xbe47238c568c1b 0x4a430682c5059a)))) (q (q (q (w 0x9c415280ff19d2 0x3fe0b383c91716 0x174a170c69505c1 0x149471e460d9d02) (w 0x1b7c26f843d0baa 0x2fcc324889d134e 0x59c3b283c91aba 0x1a5607f880b0f8a)) (q (w 0x3fc34a82a50fe5 0x74439a40ff8792 0x174c2e880fd04da 0x2e2e14e86959346) (w 0x562723ca9b0019 0x2422740c2c700be 0x74413680c5164a 0x64474082cd0e6a))) (q (q (w 0xca405f85d51c8e 0x8ec5c58dc1184a 0xa744d289a302ce 0x7440098ce49d03) (w 0x9a407e80dd0baa 0x4a474082cb04d6 0xf2414e89a51346 0x7442ea4ce581fe)) (q (w 0x9ac13480fd19d2 0x3fc14e8ce51322 0x16b459140ff8792 0x1562672c5d3021a) (w 0x268c39a4ea98b16 0xbec1398c549d57 0x1e2c3c786af1262 0x129c24f85ed0f3a))))) (q (q (q (q (w 0x1b7c21084db06aa 0x227418b86d10d32 0x57c5468a590c8e 0xd5610c8c3e862f) (w 0xe0c18b80d50f1e 0x44c306843d1766 0x90c160822f1346 0x156218bc00f0166)) (q (w 0xb0418b860d8326 0x4b418bc48f0166 0xb0a3c5c3c901fe 0x10f40864ead85e2) (w 0x3ac62f58a8e9d5f 0x1494758856b05f5 0x1b7c26d843d0baa 0x227439e89a70d32))) (q (q (w 0x3ac656286450c92 0x7847588cc50f1d 0x3ac619f89cc998b 0x13cc32387a113f6) (w 0x3314253878f158a 0x16642ca859b09de 0x3ace1e0815c998b 0x1e8c40384a701aa)) (q (w 0x3ab42468cc50bb2 0xf243c58cc58226 0x124086478b81fe 0x19a635786689d6b) (w 0x21ec42882ab0886 0x29fc25084a517ba 0x1b7c06a87a70af2 0x3ade0898ac5113a)))) (q (q (q (w 0x78475cc2190409 0x2b1432486711d5a 0x3adc12181131016 0x1e2c756c80b0256) (w 0x363c2cc478b81fe 0x29a275bca89045e 0x3adc75dc78f1c02 0x1c8275bc113091a)) (q (w 0x2b1444e869914d2 0x1fcc0898eb71d76 0x1e2c13882a50e43 0x2f823c5c0ff0792) (w 0x3ade2e98be1887a 0x3aee16085590b16 0x144c619cc330df9 0x3aec2cc84ef0352))) (q (q (w 0x373c05c87bf067e 0x12346e687c50f12 0x33a26e6c7c5091e 0x1eb46e68dcf854a) (w 0x1e2e07f83c90f16 0x287632482f51439 0xb1c0f0816314ce 0x13fc2b54ebb859a)) (q (w 0x136c1dd83b5087e 0x1a6436f82fb09ba 0x13fe322889d0e7a 0x3aec498827317e6) (w 0x385c11780d50f2a 0x174c2cd856a8f2b 0x1b7c17d84db087a 0x191444e873d0d32)))))) (q (q (q (q (q (w 0x191616f8bf30ad7 0x1cf62dd85790f2a 0x1cf42ec86450f45 0x227434c8e028c8b) (w 0x19142f68cd08e7b 0x19161e480ff0f16 0x10923cac56b02c5 0x126475ec58d0b1e)) (q (w 0x3146728bb306fa 0x1f24007803f0f2a 0x268c70b8e97047e 0x201c3c782df094e) (w 0x1e2c1e486450bb2 0x1cd2322c0ff0302 0x24b434c8a690f3e 0x315c11780d504ba))) (q (q (w 0x191413882a51c2e 0x19163c580ff0792 0xcdc75fc5350ba9 0x12641be8bb31d83) (w 0x3adc4d185ad0b1a 0x1f043da8e1719d2 0x2e43df833f0bb2 0x19143c580ff0792)) (q (w 0x96c0d487be9d6f 0x29a434c892d0172 0x9c470b822f0f12 0x19143c580ff1d6e) (w 0x3ade253878884b7 0x191475b825b0f59 0x28745f9425b81fe 0x3aea322c0d514ce)))) (q (q (q (w 0x37c250ec22f01aa 0x2d1c75d4ec381aa 0xeec5374b47859a 0x242275dc33b0886) (w 0x2874498827318aa 0x1fc443d8e17045e 0x129475d86af01aa 0x21ec4288ec30942)) (q (w 0x96c40580d50f4e 0x96c3e280ff0f16 0x1e8c6d686f084b7 0x8ec72386ee8f17) (w 0x24c614e89a51346 0x1b340af84a70ad5 0x24c413580c501ba 0x44c096878b05be))) (q (q (w 0x1e2e2ec829d134a 0x1e2c74a8e8f1c2d 0xa744d289a30bb2 0x37409689208f17) (w 0x1e2c14e89a504d6 0x24843f184f49263 0xb04096848f0ab2 0xa744d289310476)) (q (w 0x26943c58e9b0f16 0x3fc12d829d1346 0x398426e40ff8792 0x3034676425b8786) (w 0x332426f882f087a 0x192444e89150dbe 0x1ec43a883c317e6 0x6043c5c7f702ce))))) (q (q (q (q (w 0x28762538df09263 0x354747c8350f26 0xf243fb878b0f62 0x744676478b81fe) (w 0x9ac13480fd0baa 0x20d41e48c31053a 0x242207fc0ff0f16 0x4a45a3878b842e)) (q (w 0x1d6470987b90302 0x2d1e07f87ff1052 0x1ee2618c2191211 0x2d1c0b3879b19a6) (w 0x3fc43688290ffe 0x4b46d687dc968f 0x176438f8e8d10d2 0x269407f886d0f72))) (q (q (w 0x3fe5a383c9053a 0x136a1e4c43d1841 0x11143b14b47888a 0x302a74dcc4909b6) (w 0x302a762c7a51abe 0x3b1425388891aba 0x13cc67d4ec79d36 0x22e42998c5699f7)) (q (w 0x30d41d788050672 0x201c26e86df0e82 0x1764761874d18b2 0x202c12d87649d93) (w 0x148a764cec91d97 0xce421e84f30c96 0x33241d784df0f42 0x192444e89150dbe)))) (q (q (q (w 0x1e3c6af87a317e6 0x1fca6afc5d9094e 0x137c441843d1842 0x227448a86df1992) (w 0x202c6ae8bf30c92 0x5cc0b48ec91abe 0x1d0461a4d5f8546 0x1efc1e184dd0dbe)) (q (w 0x1f1475b87470172 0x357e0b981691abe 0x13cc45c81d10a45 0xebc40283390e6a) (w 0x200c62c88071992 0x202a764c5d917e6 0x13cc6774ecd97e6 0x31644038cc9100a))) (q (q (w 0x3b342ec8ec917e6 0x1bac36f88d90e82 0xf0c55c4ec99d8e 0x1d1c05c84450f7e) (w 0x3b243e287c31d6e 0x357e0b981691abe 0x21fa75bc41b075d 0x58c66480c51b8e)) (q (w 0x1bac36f88d90e82 0xf0c25384dd1d93 0x268c2ec87a30ec2 0x371c4414ecf8476) (w 0x1d040b18cc9018a 0x3b4637586df11b2 0x6dc5754ed39346 0x273c5b489210d4e)))))))))) (q (q (q (q (w 0x3b4c26f843d1642 0x106411d8ecf1aba 0x268c4d2817302d2 0x1a9e07f8d5f052a) (w 0x2484767c5d90ddd 0x9a407e864a9da7 0x357c14a86a704d6 0xf0c76446a781fe)) (q (w 0x17643b088751d8e 0x35747684ec98476 0x3b26764887d1d8e 0x9ac06288c71d8d) (w 0x5a43538ec91da3 0x3fc6af829502e6 0xb0c06e8c448d4f 0x1ed44c8826b058a))) (q (q (w 0xa544d286a70142 0x36ca353c0ff1abe 0x219c279851b111a 0x382c0d087590352) (w 0x192448c89a704c2 0x3544368bf30c8e 0x36ce11787b90ffe 0x376a76acccd1991)) (q (w 0x14cc6ed4ed7853e 0x2a9a76cc4f30a36 0x824289837703c2 0x2a9e0d4833f1bea) (w 0x109432585c71761 0x3b6641e84f31db2 0x108c1fd893508ad 0xcfc1df83b90842)))) (q (q (q (w 0x3b6443443b99992 0x24541dc85d910ce 0x2fcc32386490da2 0x218c07684190b76) (w 0x1ffc06a886d1076 0x123464182c48773 0x13cc2cc85930f1a 0x192448a8ed510ce)) (q (w 0x21b41dc8e0b17e6 0x1ee41dfc7ff0eb2 0x3fc0b986a71b66 0x115e07f86a71dae) (w 0x3a3249ac71f10d9 0x115c49a82951d0a 0x3fe07f86a70f72 0x31d222bc5330a41))) (q (q (w 0x1d6c16e82d90bd6 0x268c11780ed0e6a 0x12744988ecb093a 0x127412d46a781fe) (w 0x256c5a8493181fe 0x1a9c0c084191262 0x3b0a353c6a7194a 0x7846574931893a)) (w 0x1fdc3c782df1a2a 0x1a9c0b384831262 0x6a781fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2776697339003455126024576035678481505086611487),(3,14647012050793696149510),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(16,7140235206648326674794322409488401),(18,1008923976758902870),(53,16309346334),(55,117660227911766),(56,85837127731351193309552651),(57,16616688715103144019930474951534026758),(64,1179791),(65,15101214925),(74,7674710313762290778252),(80,1008912432088178718),(82,117660630597718),(83,65289816507427531120648328),(92,15503171614),(93,1135044011537268920),(107,20268326950),(120,708183912710852071507028549649),(127,5111756547286994925016400715259991),(141,963870386016665623),(142,166578092195862),(144,76472675500278829288685715),(146,103366643654795),(151,102265051635847),(157,9298280542513239957673),(158,106114751537182),(167,66801121396443998319747208),(168,56825417187140972093505674),(173,4464359791307088150553),(174,3579082725447916797974),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(203,563003285641551920),(204,14905419600110310195234),(205,873791246241448070),(207,1597608),(215,10847144912192706764806),(220,100066833784966),(221,126455112851590),(222,126456052375686),(241,116010960470195),(242,1139544311153205436),(243,1342104577746755594),(245,12483649674),(255,5132063721131782981289656135712921),(270,1393932703973586538351159781845928571465621521),(271,15089887047994768236578),(272,1441187618577784849),(276,138555110088899),(280,1121530462734917785),(281,122060152815702),(283,11289920815357093109778),(288,102266796662930),(289,133053122240658),(290,133053390676114),(298,19260637226),(300,8966189603542111928454),(301,3579082729297818148881),(320,20771215915288153484462613427950854178),(340,9150454358654328242328),(362,7084252354570109820987),(368,2515266397298923014271456770277404),(392,80273610948675),(395,103679292556995511322467008340879738375150283351149766794092748831),(401,14794739153262386675778),(416,133055269281878),(417,12027736550504451858438),(418,8523422700980447428758),(420,111234163051887841925267504),(422,117661167575174),(423,126457260597382),(424,126458200121478),(426,563003285641371677),(431,390660774542793824806364689483518691262481),(436,1121513967376064598),(445,181424519471114),(463,53198639723788536736989320),(476,343046002905442915101626152767871894413329),(479,188590529589824741477362445153607577440500458785005599),(484,1121523313761656921),(486,2535571096775453897606653429432337),(488,8412728724089973784721),(492,15034097808),(493,123709890822174),(496,12618090908207934595091),(497,2434136767347830231678982132613144),(498,1522279351851835410),(499,68010268680575252851663001),(501,16912957470),(507,1089988771796639890),(513,4464580488031405129753),(521,963818704138190870),(522,8560117965864955469854),(530,1121530463943147702),(539,9187518998433074962585),(554,6789226013595078623263),(555,9187550532425552830630),(557,136904432885943),(558,8412692696941886718105),(578,1139547611231699126),(596,307039356319737415769300418588),(602,1026942224498704541),(606,963872037365030998),(607,564568668182813981154997411985),(608,9335079445721964413122),(609,616563056637872157411526312093),(619,36271648796553706417479720),(632,23757471843),(634,16242229475),(636,125903880405126),(639,390664928846842927453471407307109813420084),(650,65288783422205408773849233),(660,11275534360),(663,13282196222757367775272),(667,136355080093896),(668,128108541313192),(669,9150657044280012767398),(687,1121502422637977753),(688,61147003124509605997392493151005507650),(690,16913375436),(692,136129065422557340740153045025876504428561),(693,710652844971044110869247565884),(695,22414934033),(701,13208395741161340067878),(704,15237528576022754820183),(718,2810231492178969154983180515841969164844277847),(719,13872496542212319518776),(723,23021416404352374975045748519400483361638576824407),(724,13724936101522781667380),(729,1139547061408858300),(730,136355885498580),(731,138554908754132),(732,138555110105300),(736,64684283546847403920375894),(747,1121520015226888345),(751,224308694499386),(753,1026927379145359498),(759,931042135330241523769212862512),(760,86745039788356957804961848),(761,175931524653116),(773,14351864145614343323654),(774,8781559999678762795142),(775,14499438098204019736582),(776,14315123789751604543522),(777,2312442300355490579888528234397714),(778,14942159955973048975366),(779,15089733908562725388294),(780,15089887040847405711394),(781,3837386691425358921766),(782,468418346074177584),(783,3514655),(784,3547451),(785,9298253493974353764530),(788,3285257),(789,3350793),(790,3481873),(791,3514641),(792,3547409),(793,14647165183078376472610),(794,9335174031210347692209),(795,3449113),(796,3547417),(797,3186971),(798,163425615864559321056148537350),(799,3416349),(800,130857051906234),(801,3023135),(802,26296534928097583986720799),(805,136903694680231),(806,29059375135),(807,14794739135668052885538),(808,2434136757675242939008448914014232),(809,626472924476817976968210743453),(810,217711624732730),(811,219910647988282),(812,1139547611231617208),(813,3186983),(815,3186987),(816,3219755),(819,7822288785896996495509),(820,307043587818360484003345612858),(821,1860090012746776607),(822,136901546549337),(824,3481903),(826,57179973746726),(827,3186995),(828,14362673238),(829,1819518576525467666),(830,3055923),(831,9298167940976341516444),(832,963876435008823382),(833,1612380482799722566),(836,3547447),(838,869297544836096124),(840,166030349918256),(841,13872496542762075086873),(842,75264635110881585150566553),(843,80273610948709),(849,3547457),(850,3187015),(851,1544933618399844280821423683014599723065724685816576008223),(852,3252579),(853,14647165200672710262850),(854,3252585),(855,14942313105852063088706),(856,15052993570294320398402),(857,3285347),(858,3187019),(861,3023183),(863,43985431420954),(864,3514703),(866,3187027),(868,3318099),(870,80273610948638),(871,3383639),(872,3449175),(874,3514711),(876,133605830877331),(877,1949911),(878,1035908187906162790),(880,12483625075),(883,3023201),(884,8965991420966903046278),(886,8966144556550051135682),(887,1089951383434608754),(888,702641815480746012),(890,23624130657),(891,3023207),(892,2941263),(893,3837386676579871416342),(897,1116972981198831736),(898,6715317436811363737627),(899,2434149150677748454006948261855266),(901,1121523314298642585),(903,1139516821147689113),(906,486432744583659568),(907,136355885244595),(910,7896075759441578958934),(911,1008906933858443360),(912,41875205295227419259358953897227386911),(913,136355885326525),(915,4464634536726975152184),(916,4316799350066922192914),(920,36574286151886779120762950),(921,931042135182645055383241498685),(922,15302287528),(923,1441187618846343197),(924,126457998663827),(925,486432744583692336),(926,19260776508),(927,4464634531228745654297),(928,3383631),(933,1950089428668399638),(941,450653700241507462137931857951),(950,684627416971264024),(965,292766963208470545),(966,133605831123122),(970,5050775591026233901178393683288086),(971,391843957598208031),(981,40686628102170),(996,819735405792378934),(998,837749804301860922),(1000,864771402066083904),(1001,123623216985055448724135965),(1002,123617277192009961460531234),(1003,4612154436773462106160),(1005,14315123807345938333762),(1006,1008886590141939808),(1008,233653469315120),(1009,1040432681274515591),(1011,68917073752787108832157841),(1013,1013431975707648145),(1015,1445722007819452472),(1017,16912810108),(1056,544992185666773048),(1057,29058392086),(1093,133605160050886),(1094,123154966773809),(1095,1639378441399271468),(1096,12886081585),(1097,71939609680746622150295702),(1098,1026942225639678146),(1099,13577668408551643340880),(1100,3383655),(1101,1445712111812001830),(1102,3383583),(1103,157784281153592),(1104,176473696845846),(1105,396364600662286358),(1106,1117019166458323040),(1107,9150621011629736509529),(1108,176474837827622),(1109,157784281120816),(1110,102816283074587),(1111,3449209),(1112,3088705),(1113,1445722008624889912),(1114,3088753),(1115,9150593986187708997784),(1116,133606233923782),(1117,21542338598),(1118,3383599),(1119,4464575989931013767193),(1120,4464634536726706651192),(1121,1693419988130259032),(1122,157786428866640),(1123,23689682966),(1124,56522964056007521927094303),(1125,1139547611231748280),(1126,3481959),(1127,74962182506742967994745030),(1128,1026940026280878283),(1129,5132066197919072488653884682371286),(1130,1589837196700614712),(1131,58032018406217100298739729),(1132,3547423),(1133,29058392090),(1134,1360143716006101034),(1135,307042076661049923723839471650),(1136,103366643630123),(1137,463045192032591413804333203472),(1138,24763564070),(1139,21475369016),(1140,19260588070),(1141,130857723052227),(1142,68916963040788673358667911),(1143,15200662105623265550384),(1144,8965991420966902775942),(1145,616563056637872164009267445920),(1146,999917328803635350),(1147,20334239770),(1148,101167350997015),(1149,1288130660778958879),(1150,157233854013465),(1151,725165861937872960),(1152,8412728728487013384346),(1153,1121523864993988761),(1154,1139547611231568050),(1155,21542199318),(1156,292766964349394966),(1157,851266649557827642),(1158,963850593868234838),(1159,3514721),(1160,2892097),(1161,176478126571600),(1162,3481935),(1163,2744623),(1164,3449143),(1165,86322065752122),(1166,8264992611671437213754),(1167,29319845686888028321480733),(1168,1134987379708313724),(1169,9298028310144627245212),(1170,2028448957264014187371642338213922),(1171,202317387661329),(1172,107214867234971),(1173,14899970243),(1174,3383607),(1175,4464634531777360658488),(1177,2398324453952576495638),(1178,1135030263682064480),(1179,1544765462205054998),(1180,1292563883072208918),(1181,16980418780),(1182,11142968433188104650769),(1183,2810143),(1184,3247018808625449877526),(1185,3088727),(1186,2547999),(1187,126456253702278),(1188,1292563332980850710),(1189,963870386218524806),(1190,134156727894231),(1191,3547439),(1192,3247018815225808371782),(1193,1508754259519782934),(1194,64684615295467717686460438),(1195,9150548936445525671993),(1196,1139536064882999490),(1197,9150593984536427307062),(1198,2892119),(1199,9150593972441799458873),(1200,72241730450702581410390176),(1201,16980418748),(1202,15973753047),(1203,12617998475),(1204,133606032556210),(1205,16309330098),(1206,1139516821147631770),(1207,103366643826827),(1208,2892079),(1209,23689822246),(1210,3579082729848245289008),(1211,999917878961684627),(1212,67103315912804819283296390),(1213,122060220686486),(1214,1139547611231699122),(1215,133606502359210),(1216,35738154827814),(1217,184174707933264),(1218,66526963753033),(1219,1540350375411367958),(1220,2941271),(1221,2744607),(1222,1013431976244936864),(1223,7563885732483294199948),(1224,138550747488286),(1225,1134992872366907451),(1226,8486340029205837258813),(1227,8929061886975671803965),(1228,1612355193964904486),(1229,292764765326139414),(1230,16309330130),(1231,26390829457430),(1232,1035930179346415643),(1233,16711983288),(1234,842274297670213779),(1235,3481969),(1236,233653200879664),(1237,16913375441),(1238,175926222979089),(1239,122059347935315),(1240,1441218405574606903),(1241,6494024117452704669832),(1242,103366642786347),(1243,226503757889592),(1244,20871200806),(1245,2028448957264014187361744988487686),(1246,1121502422369714342),(1247,1693488165703065656),(1248,13872496542762679066649),(1249,119307481817234),(1250,226503757889584),(1251,35738154827818),(1252,1116976274834137143),(1253,11807276397076251418672),(1254,1612345298024710199),(1255,1103514963975757970),(1256,9150422813659485626426),(1257,1441218405574565905),(1258,1693419987257720888),(1259,11807055738833969094712),(1260,864757652734271518),(1261,76472970805837486410498242),(1262,59380607754282),(1263,999917328333758611),(1264,136355885498585),(1265,38484987559953),(1266,139100838338653),(1267,999920077649698963),(1268,139102986403949),(1269,139102985756733),(1270,96723363592974675926261820),(1271,23623114840),(1272,14899765402),(1273,1139544860908855483),(1274,138553499009120),(1275,9150449786876590481433),(1276,133605092835482),(1277,3449191),(1278,8412728729038313029826),(1279,68916963067816319242567830),(1280,8412728726839155589314),(1281,564568668182809486354416156822),(1282,7084297404314104045593),(1283,9187505493132019597506),(1284,9298280542513307254996),(1285,1026944424931295426),(1286,13872496542762007986201),(1287,6789194545579405934697),(1288,37783396393906147640705080),(1289,136903694680169),(1290,136903694032953),(1291,9187577553475574890696),(1292,1121515066820534441),(1293,122059885076619),(1294,563003281815871510),(1295,8486326530505945825414),(1296,1035928531555762310),(1297,18438295717155610424459286),(1298,247607957310063223078872473634),(1299,40684010815505),(1300,8597209675625951494338),(1301,1094477526070509718),(1302,1013431976446238880),(1303,74961702850856956909060248),(1304,1013431976446304413),(1305,1094477526070542490),(1306,869298094457823392),(1307,1013431976714641568),(1308,139104060407869),(1309,9335169527061367455961),(1310,1121530462131003561),(1311,119311374540934),(1312,193520556769297),(1313,1099011914909311159),(1314,1094496769738989718),(1315,139103120760986),(1316,9150404799260976144438),(1317,1585320401323089945),(1318,139104597319868),(1319,1121530462063894697),(1320,136905573990569),(1321,999917328870744214),(1322,1139540462862344379),(1323,8154384215269987958920),(1324,3247018815222519644182),(1325,122059885224090),(1326,851278746333962378),(1327,1288077324264357913),(1328,1094498968359362743),(1329,8302034753246612430993),(1330,134156727935186),(1331,252231819058208790),(1332,1441220604597829661),(1333,1540347076943732758),(1334,3579060207452397428761),(1335,3579064714900986707990),(1336,869298094524833945),(1337,8412728726838417309849),(1338,436897547735523354),(1339,436897544447148049),(1340,1288061931101593622),(1341,139104194674893),(1342,202317388062768),(1343,23623114844),(1344,130857051701387),(1345,436897547735875654),(1346,806175123316138006),(1347,22481723414),(1348,3209985700644520189978),(1349,396364601467592726),(1350,3579064711049407315990),(1351,202317388120161),(1352,3247018808627060531226),(1353,1094477526070411403),(1354,193522167455817),(1355,869295894494970001),(1356,1040432130579177622),(1357,100616656593031),(1358,869297544769020057),(1359,123314123386402266510065730),(1360,869291496448458889),(1361,1139516820946133145),(1362,8966189604093008986312),(1363,108211184640768485379203127),(1364,15906660574),(1365,828762948696940713),(1366,8302034751047790174353),(1367,69521425955105635693035714),(1368,15906619595),(1369,4612122915974116999197),(1370,999917878962176135),(1371,1121530462130856089),(1372,37783396438947093528903760),(1373,109413756493959),(1374,1121523865061089449),(1375,1121520017039089872),(1376,1035929081647349928),(1377,1540287703315832914),(1378,1288077325875011610),(1379,1067476821644869837),(1380,2515308503280075497729613917339700),(1381,1612355193965133894),(1382,824256049930616982),(1383,3579082729849721864214),(1384,869295345343209638),(1385,950360688727310483),(1386,71939609680746622754275463),(1387,9187550532427432263849),(1388,1121523865061171383),(1389,1892574),(1390,71939646596776410226426050),(1391,1139547611231781084),(1392,827035228923728035904458457118),(1393,76171514204269011489194167),(1394,139103389196475),(1395,76473745663678469782438082),(1396,128108541313191),(1397,76171514204267914326376615),(1398,5030592245946530158944270576828599),(1399,122060556353741),(1400,9298276039463033012434),(1401,1441218405574606873),(1402,3247018815222519644185),(1403,4464634540575601393744),(1404,53332488618058),(1405,111606940532753),(1406,43985162985498),(1407,53332220182598),(1408,8818566106408933826770),(1409,999914579554689163),(1410,3579060207452397232153),(1411,11437373169657520209951),(1412,1076485120411271378),(1413,4464580488581832212536),(1414,869297544366366874),(1415,1585388571379564624),(1416,76473561164708137047490754),(1417,1504258906900848714),(1418,65288783413194361027068039),(1419,1026937276897755330),(1420,1892577),(1421,8523395679382683443335),(1422,175926222970905),(1423,101167352135815),(1424,1121530462130938039),(1425,116560246309013),(1426,9664208945),(1427,238048629981240),(1428,1139532765811146906),(1429,999917878962077719),(1430,22415155274),(1431,911200341774165260861761716313),(1432,544983389170819097),(1433,103674724075314193145274424),(1434,8302034751048126193808),(1435,9335147000266197999803),(1436,869295894427861136),(1437,123709823844512),(1438,1441253593973268509),(1439,86446387447722085613559833),(1440,122060556288027),(1441,76473745632148872733720770),(1442,122060555313227),(1443,1585333595798208599),(1444,869298094457725081),(1445,106115489857585),(1446,999917328870269063),(1447,9335169527061367455956),(1448,5030513007204697240109697494343697),(1449,1117015867252736089),(1450,133606502359242),(1451,1067477921022230682),(1452,176478126571608),(1453,3579082729848245289016),(1454,14352192925980401221638),(1455,1094492920508293259),(1456,8966117537701804040345),(1457,122060556165259),(1458,13872496542213326176339),(1459,4464630036426218209367),(1460,120960373448843),(1461,534854176828931903333271257224),(1462,22416023632),(1463,12618099930801560543254),(1464,8781690634857973473415),(1465,6825840296159598878737),(1466,1139516821147566234),(1467,999917328870719511),(1468,235851754438736),(1469,202866405605456),(1470,59380608016472),(1471,8523395679932774531207),(1472,8929066404872709161106),(1473,8191327264457543041159),(1474,133605092442251),(1475,8929224051753341321418),(1476,133056008208589),(1477,9187577527633762853017),(1478,1135037963149344970),(1479,1089973374204067974),(1480,122060555894859),(1481,626472622208469602207538938050),(1482,1094477526137757862),(1483,1585335794821365789),(1484,1135037963149484234),(1485,11031450212346624032774),(1486,1121502422705299632),(1487,8781695141208057626792),(1488,8929061901822569136274),(1489,9335119975917305544858),(1490,122060556288083),(1491,9187505488733838868674),(1492,9335115475067665465499),(1493,1071980969685631131),(1494,8523395679932774801543),(1495,869294795520090166),(1496,71939646596776410427867330),(1497,9187505488733100589209),(1498,1121502421899804825),(1499,9298280542512233480376),(1500,1892567),(1501,16911917086),(1502,76472970796831386533118140),(1503,1121523865061171353),(1504,1139540462862344349),(1505,9150679562278284099782),(1506,1089974476467519658),(1507,76473598085223930349969590),(1508,133056746307754),(1509,1139543761531543739),(1510,1121529363223486669),(1511,842273746773524627),(1512,119311374540951),(1513,436897547735523350),(1514,176478126538832),(1515,1288059732078313497),(1516,76473745663674070997852354),(1517,67102135172563114608607318),(1518,436897544447148054),(1519,1094478076094898330),(1520,119303521927238),(1521,8966153550553824026792),(1522,1139534415682797776),(1523,58032903890465586302869521),(1524,1139547610359202005),(1525,76473745672681269380055234),(1526,486442091975933969),(1527,68916962982239678911193242),(1528,19194372127),(1529,157236001693727),(1530,869298094524833937),(1531,1121502422705299616),(1532,1121530463070388391),(1533,1026942225639629000),(1534,9334921798840191492220),(1535,133603213631627),(1536,8966117537701804040339),(1537,1121529913046376658),(1538,130873119884330116646830111),(1539,1094477525197996179),(1540,75264561522086766211317954),(1541,1585333595798167632),(1542,1121523315305160857),(1543,463045192032379724278733725713),(1544,194070782279728),(1545,468427693466451985),(1546,1657391190238691376),(1547,8412715216039937900698),(1548,139103321948277),(1549,463918595743932442),(1550,252231819058208793),(1551,1089988771796639923),(1552,1121523315305357481),(1553,106115490054193),(1554,138554908754137),(1555,968375087236694151),(1556,468427693466714160),(1557,176478864810032),(1558,41874576552913943149782718681644195857),(1559,202317119627312),(1560,35738154688534),(1561,24092876892),(1562,1504258906900848657),(1563,1612345298024849446),(1564,103366643630219),(1565,28522668080),(1566,1013428126947156118),(1567,4612122915974116933661),(1568,9150404751430072582169),(1569,237501021913168),(1570,873792346357121158),(1571,1094505566838538410),(1572,193520556802065),(1573,102266796220470),(1574,4464548965583463874585),(1575,21542338602),(1576,14315123796898967068706),(1577,8412728729037172129949),(1578,14905419607257672720418),(1579,12215189558),(1580,819734303528853558),(1581,103366643761309),(1582,133605831155925),(1583,133606166700245),(1584,122060556288147),(1585,396364600662286361),(1586,6510280778),(1587,869287647553724561),(1588,1094478076094660755),(1589,684613670324084766),(1590,73450582312183234219262006),(1591,226505905635416),(1592,67707852753721205614714937),(1593,76472970805837486276231322),(1595,5111783788315420777692592915284168),(1596,29059506224),(1597,202326044966960),(1598,4827785482278861670450123736801302),(1599,29058531370),(1600,23690829872),(1602,873796744135131270),(1603,8966135548799832473746),(1604,8486502191235264069766),(1605,8486502191231237513350),(1606,133605831139506),(1607,16616688737389691836617105506075492358),(1608,8966135551548611543186),(1609,8781690634857772138630),(1610,166033168457776),(1611,1139516821147631786),(1612,8781690629910171271334),(1613,69823878766432928203858114),(1614,73148498426729117535846534),(1615,102264245534769),(1616,15369437304),(1617,1049460773398061206),(1619,75264635255000071962632344),(1620,134706416558269),(1621,1017935575335125146),(1622,869295345208991904),(1623,4362567722),(1624,202324166148144),(1625,202326046023728),(1626,599230082293228958457462407307),(1627,133050571661328),(1628,1089992620221554834),(1629,1035951066040426535),(1630,626471110534659216713761439898),(1631,166037463367722),(1632,10588822942266880737311),(1633,5111711970866040685487522242003084),(1634,1544941849485376207776754509629235183611292854134485032991),(1635,202317119225873),(1636,183625354764368),(1637,1035951071812124711),(1638,123154966773841),(1639,15101173914),(1640,391848905736118303),(1641,4612077867332788281373),(1642,138554438860970),(1643,391843407372533791),(1644,463919145969508377),(1645,12617969311018801094687),(1646,22415155270),(1647,133052182446194),(1648,1139516821147066461),(1649,12483625018),(1650,5050921695457142097615672568889480),(1651,126449676247070),(1652,1376286),(1653,1657403834689257502),(1654,12886278208),(1655,1135043461848514738),(1656,999910180568653971),(1657,8781690634858845749382),(1658,1094505566838505638),(1659,1035945574924869696),(1660,1094505566905884838),(1661,1094505566838243399),(1662,1860043827621675046),(1663,8929070911221921038482),(1664,73450730043779953600913542),(1665,1121521664494346375),(1666,127558852591782),(1667,9298248963432396005392),(1668,1139547611231781052),(1669,7711202946904431976470),(1670,1121502421899878560),(1671,886440332726693785998234796062),(1672,4464598507927002882065),(1673,67103352950441142543122578),(1674,9298023807093816131738),(1675,130307766091985),(1676,235851754471512),(1677,122060555919499),(1678,1657391190574424112),(1679,1657391190574424129),(1680,139100771664029),(1681,1139516821147680944),(1682,111232982460284715559034928),(1683,76472675094915275238678576),(1684,16240828446),(1685,914332989407846546),(1686,9335174003719671251113),(1687,22481862694),(1688,9335151504963860447420),(1689,999920077649698973),(1690,133606166700233),(1691,134704335896755),(1692,130857723248826),(1693,1612345848116207654),(1694,233653200617489),(1695,8302034753247350792336),(1696,70428415494743934782554306),(1697,8929233021562488823895),(1698,1089973376754573478),(1699,15503081502),(1700,9187478466036227449016),(1701,8560298174177856389209),(1702,1121522216330772632),(1703,8412728714191080497306),(1704,564568668182809485254904529056),(1705,68917073707745065244696744),(1706,53332219781146),(1707,8412728729038313152706),(1708,1008925627905581208),(1709,106114214731921),(1710,1134986279256858705),(1711,623993718007361685090076467287),(1712,616567892451844588970341572791),(1713,138552827920470),(1714,8929260061856313442471),(1715,1135033558256771143),(1716,101167351849095),(1717,183625354846295),(1718,869283245211238416),(1719,106113677271070),(1720,1135043460975263849),(1721,8929061902373466022057),(1722,1098979471195430942),(1723,1117025763930816617),(1724,16644374648),(1725,9039449585004812304440),(1726,9039904513996642492566),(1727,819740354534367366),(1728,123709823729818),(1729,130302598029450),(1730,846779546229465235),(1731,968375087236792473),(1732,9298276039463032807607),(1733,8966153550553824026801),(1734,1135043461780930677),(1735,1859752),(1736,103366643826731),(1737,8412589088309450457222),(1738,138554908754131),(1739,133050571571281),(1740,9150548930945954291766),(1741,1693419988130259000),(1742,16913383619),(1743,1094496769738989703),(1744,123615100178952994481725446),(1745,999920077112828061),(1746,869295893890867230),(1747,1026923530787553437),(1748,1026926829926490257),(1749,1094478076094898346),(1750,1094477526137757831),(1751,1026921882392518791),(1752,9335169510015715664027),(1753,623993719151059827555069329495),(1754,5111781294903814681993341037109265),(1755,1139547609755197624),(1756,28790497368),(1757,136903225057464),(1758,75263934283242612441890950),(1759,9187491977930661314694),(1760,9298262511619103187123),(1761,9664077854),(1762,968375087236792467),(1763,1040456870597681302),(1764,71939609680763665520074886),(1765,1139544861982597307),(1766,2810232855801368085531162601372253897353519134),(1767,136901614051358),(1768,133056342835259),(1769,133056343523430),(1770,133053390700598),(1771,963853886832238615),(1772,9335061429120404750480),(1773,15033761888),(1774,963872585039691799),(1775,963870386016215063),(1776,8486186851288941322263),(1777,23689822250),(1778,15436415078),(1779,133056209158258),(1780,463901001410404374),(1781,1117019163639873575),(1782,1094500068206264470),(1783,133605092892873),(1784,53332488216598),(1785,107214867226682),(1786,183625354764362),(1787,11437373169657520111647),(1788,125356607864982),(1789,931039112868091513011654033446),(1790,108211184352500725832146982),(1791,27716214810),(1792,21542199322),(1793,21475369020),(1794,1441187618913443865),(1795,1026921882392379527),(1796,16913375373),(1797,133055940370528),(1798,138554707279968),(1799,15975272211790069809183),(1800,292764764185214993),(1801,1008928918520389655),(1802,139104597016733),(1803,9298023807094353002650),(1804,16711983320),(1805,1026922432148218006),(1806,9150688561780017922200),(1807,122408351372412926619615298),(1808,123315045737123898500644930),(1809,71939646596776410226499778),(1810,73147908243494456064647314),(1811,7896048721899956518998),(1812,1094496770007195795),(1813,123617129618052973334986786),(1814,5111642645619303917315081615630401),(1815,1445724206372880432),(1816,7895909093815544946774),(1817,134156727500947),(1818,1135040160696189098),(1819,1121530462734844057),(1820,7895909072372517560347),(1821,564568668182714883271296229521),(1822,202317119365137),(1823,963876435545759830),(1824,227054990057503),(1825,117570471175457090184601610),(1826,11843949209387860099120),(1827,125356607742087),(1828,76473745636652473233457305),(1829,1010195645752699359689353789506),(1830,76473561128677689418907842),(1831,2810217880884292317444340745540460665287483479),(1832,1099011914708263090),(1833,21542740060),(1834,1860019085119840278),(1835,2250768520160596975638),(1836,238050106335263),(1837,133055268962363),(1838,133055269781590),(1839,123709823795354),(1840,194069641224223),(1841,1139547611231649980),(1842,1121513967375818838),(1843,111602510807057),(1844,157234122448925),(1845,544992186270679065),(1846,11289970354952994185234),(1847,1288060833200660511),(1848,188022327369750),(1849,166033168457770),(1850,28521611302),(1851,130881162227832766645657629),(1852,8412728729038312980633),(1853,1139547611231740086),(1854,11419330872861255675190215436300003478605939335197),(1855,76473745663674070997680281),(1856,2810232852809874918364339140122344701875986463),(1857,309521583406453126157295869983),(1859,23092294574102),(1860,94010794565654),(1861,94018377924639),(1862,6899911046516069056543),(1863,76169410888060814953275414),(1864,1099011912292032595),(1865,842267148361449502),(1866,76171292618135405923106970),(1867,9298023807092876591243),(1868,1026921332368154759),(1869,12987624799770459734103),(1870,35738154778641),(1871,136355683213432),(1872,1008908033638735968),(1873,238048629948433),(1874,391843407372566559),(1875,3210026233040629653521),(1876,9039999101682572484778),(1877,136901547155624),(1878,343036531121466062363019557491942078554143),(1879,6789090952341407989849),(1880,1612345298024849463),(1881,436899743470403606),(1882,65288783422201560281809041),(1883,1504251209648308247),(1884,20267409450),(1885,53332153016342),(1886,1121529912039489715),(1887,1121515067961442473),(1888,616563056305785725889457619113),(1889,436899747228737567),(1890,106394622413788640529014812),(1891,106394770402078996147478615),(1892,343045835717441516695421895917775895584799),(1894,10552672617331841228831),(1895,1089951383434608765),(1896,41875712360423804991745902718587953183),(1897,1135040156803350662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575561,get4 s2575561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12743538ec31015 0x2ecc75f46a781fe 0x1ba425c84b5001a 0x50c16385d90f82) (w 0x1ed43e281810296 0x261c68746e98f7a 0x1a1434388cd0daa 0x3392343c33f04c2)) (q (w 0x6a434380c517c2 0x8fc74b86cd007e 0x2e43e087bf067e 0x1ba40b38dcd0bb2) (w 0x1f1411780ff093a 0x1d1a343c6a70f5a 0x2acc3c4816717ce 0x1a1c3e1844504fa))) (q (q (w 0x1a9c3e287b10f5a 0x52c0a182c48d0f 0x1ba62ec87c48d4f 0x120c70b49318f82) (w 0x3fc34386a78d4e 0x315c11787968d0f 0x1a9c34382a504e2 0x3a8c375498781fe)) (q (w 0x1fdc3a6895b09b6 0x127420c81670f2e 0x261c117827101fe 0x1e5c4044be18d0e) (w 0x9c41178be10b3a 0x261e4c3868701f6 0xa943e1844517cd 0x2f860b3874719d2)))) (q (q (q (w 0x2acc2228dcf0f85 0x1ec43d68be10f12 0x9c435389870f8a 0x3702343c0ff0d0e) (w 0x1a1c5c589878822 0x11146164b8b81fe 0x30143758e9a97c3 0x2f9e2228763042e)) (q (w 0x59c3438c2d11c5 0x11145f38832985b 0x1a1c0b3849d185a 0x2f844444be781fe) (w 0x1a1c5f38be18eca 0x8ec74f4be782ce 0x136c68388d4985b 0x1274616844516e6))) (q (q (w 0x2f9c13880ff02ce 0x33b43438b8b0476 0x1a1c5c58be70532 0x1d945b9888891ab) (w 0x2e2c5f388d5106a 0x169c0c048d582ce 0x22222d3cb8b11aa 0x2f9e2ce8b739d3e)) (q (w 0x1a1c11d85a701f6 0x3fc3538b8b11aa 0x169c4c886868b4f 0x1a522d3c0ff0d4e) (w 0x3b244c84687852a 0x5a40b989870d0e 0x169c6af829501fe 0x2843258ed08d0f))))) (q (q (q (q (w 0x9ac13482c501fa 0x357c14a84830d0e 0x3fc2d3816902e6 0x1d640f08ea68b4f) (w 0x52c0b38143058e 0x3fc2d387b91052 0x21b4669879a8287 0x50c2d387b91052)) (q (w 0x50c38f87fe8287 0x382a0a1c5a710da 0x50c35346878b2a 0x24d46d9414381fe) (w 0xee439186868d2b 0xb143dc847f10da 0xb141808e8d0906 0x5cc3ac84830d2a))) (q (q (w 0x3fc2d387b90286 0x102c1b8847881ff 0xcda0a1c5d30ba2 0x31043b743b980f6) (w 0x27dc3b945a79392 0x32c3b446879392 0x1e1a353c4191bbe 0x17643c148d58bb2)) (q (w 0x27de06481629393 0x1fca5c5c9c90f0d 0x4c2f14c2d8bb2 0x14142ff45e3833e) (w 0x5642b1807c9883 0x180c1218011017a 0x2bc086407d9cc6 0x19642d882431646)))) (q (q (q (w 0x31d602482a514a2 0x432641ce190e6a 0x1b7a652c049054a 0x7bc1024ce599fa) (w 0x170c4f284da99fb 0x1a7435088af121e 0xa1c16d819893cb 0x86447382fb0516)) (q (w 0x301413889ac9a0f 0x9aa687c2170d46 0x267443a4db39c36 0x1f603e82c49b9b) (w 0x60425d82e70252 0x35419f84129b9f 0x324c3e483c10dba 0x3c18d80150032))) (q (q (w 0x320c21e8bb30642 0x10640b385050ac6 0x2eca209c60701fe 0x2674705c5910642) (w 0x2b7c23f84b71906 0xf046934e1b8b56 0x3a8e1be84989d0b 0x4144d18bb312b2)) (q (w 0x4ac05b8c8308ee 0x104c70d82430032 0x181c07f8dcf02ce 0x86461582fa820b) (w 0x345c0eb80928827 0x32942ea894b005a 0x2a42615c2a50092 0x14643e486dd067e)))))) (q (q (q (q (q (w 0x2ecc2e3800f0636 0x16c40618c2b087a 0x4ac6c186010bc6 0x25bc2a281130906) (w 0x106430382c3058a 0x104a615c5630a0a 0x59c2ad8c2b059a 0x41430380ff1b9e)) (q (w 0x180c24182c4994b 0x16ac7288ade9d4f 0x379e43a8de69ca3 0x58c1d7841b09bd) (w 0x22743a0890f0782 0x86417d86990d42 0x32947538ebf859a 0x41630380ff020a))) (q (q (w 0x32962b18bb31905 0x303222bca3f08ad 0xf0441784df087a 0x245436f8ced154e) (w 0x192444e89fb0ce2 0x4143fb8bf30c8e 0x219465241058c0e 0x115c6ed4ca5907a)) (q (w 0x386c121800b1906 0x6840d48867194a 0x1064303822f04c2 0x2fcc32389191c26) (w 0x303443344578ffe 0x158c5538bb31bb6 0x191c4fd883d10ca 0x2fcc32489150ce2)))) (q (q (q (w 0x329630380ff0ffe 0x3a9c70dc2cd1c05 0x227434c8457194a 0x41441487ff17e6) (w 0x181c07f8dcf02ce 0x115e10c8e84820b 0x320c21e847712b2 0x320e3da87bd02ce)) (q (w 0x110c21f84a51249 0x29fc139827905b6 0x243c47382fb09be 0x15d438d87190d46) (w 0x1ea42ad82190782 0x1052492c7bb0f66 0x32962bb84df0a4a 0x1a7c35089a7121e))) (q (q (w 0xa9410c83c105f6 0x249475382cd19d2 0x1ec43d687891906 0x373c0b381050f72) (w 0x1372082c60701fe 0xb1c24e81e11bc6 0x2f544e94c838c06 0x1d32742c4450786)) (q (w 0x1262761c76304fa 0x180c38b8ec98a8e 0xb9c0948601058a 0x3b2e69087178976) (w 0x3b464048bf30f85 0xf043f0c7e10c91 0x115a768ced10432 0x3b5e2418ed5888a))))) (q (q (q (q (w 0xf0476cce4511cd 0x22f41024edb8432 0x78410c83c111de 0x17ec22b4edd858e) (w 0x111476b8edd1dbf 0x28e2768c55b1da2 0x8646f88909093a 0x28e640487c301aa)) (q (w 0x2d6617c849d16b1 0x3b56222827d1daa 0xf044ba849d1a4d 0x3b5c76e82cd0432) (w 0x28e67688a39088a 0x3b4644e86df13dd 0x20cc3fb8bf3088a 0x266a76bca390f62))) (q (q (w 0x257c06a8edd8432 0x3b5c3dc88290ffe 0x41630380ff020a 0x398c30189cf1d91) (w 0x12ec17381290c02 0x86453e4ed79a42 0x29f4602871a94fb 0x156c14e8ee18432)) (q (w 0x33a429a8bea9dc7 0x158c5d985d50ba6 0xa744d18ee30f6a 0x175429a87349dc7) (w 0xa744d18bb3066e 0x120425b841111d6 0x181c30185ff1d4e 0x3b961c0855491d7)))) (q (q (q (w 0x243c2bb866d09bd 0xbec34f86a1134e 0x3b92336c2190782 0x6341344ee58c0e) (w 0x3ba600680131dcf 0x23ac775c2cd0cd9 0x3bb614e8ee39dc6 0x268c703c0dd1c0d)) (q (w 0x259c3e84eef853a 0x3bc614e89a51dde 0x174421e852516f9 0x156c77885f70ba6) (w 0xaec7724ef1853a 0x3bbc3e8812d1d1a 0x3bb43d88ef111d6 0x1f72475c29d134a))) (q (q (w 0x26947778eed92ce 0x86422a4eef853a 0x3bbc779c2cd1de3 0xa7447587b91052) (w 0x23ae30380ff020a 0x258c777c7350589 0x16d4194819a9deb 0x9b411d87351b5e)) (q (w 0x3b843664ef784d6 0x156c77b80dd1df3 0x120c09686010c06 0x3be277bc963134a) (w 0x2a6c2d9855b03d2 0xb1c162823b1dea 0x183277bc9a51dee 0x123c15f82bd163e))))))) (q (q (q (q (q (q (w 0x1efa306c607025a 0x72c0d980931a16 0x33a4222805f00c6 0x3e474687c30d9a) (w 0x36b413582cb018a 0x17e4d2823b172a 0x37e46c785050aa5 0xe040c84d0b8c0e)) (q (w 0x6cc27a8559063a 0x181c1368d0b1536 0x3b92685c2bb134a 0x1f0c36684451dbe) (w 0x342c06280dd1862 0x181c07f82cd0576 0x3a347494edf934a 0x17c76f8b1f0596))) (q (q (w 0x181c07f8ef70c1a 0x381c3e84e93934a 0x381e41689a512ce 0xcb4292834d0a41) (w 0x13d41fb8b7d0366 0x156c2fd85590932 0xaec3e88ee50702 0x33b4746805f1536)) (q (w 0x20cc2228e070c1a 0x60420c8e930f62 0x181c07f88eb1d96 0x3bb202fc105134a) (w 0x381e4d28ddb1536 0x181c6e384f51501 0x3146184e9390ca 0x8ec15d8e931dbf)))) (q (q (q (w 0x2a6c74687dd1d27 0x381c1668ddb0c1a 0x269402f87b91052 0x258c6fc405f820a) (w 0x24ec2228b589c0f 0x376c6fc8d7919da 0x3ec14c8e07059a 0x414475805f04e2)) (q (w 0x29fa02fc60701fe 0x29fa07dca7d0dce 0x864082c3c11822 0x23ae32686ea8dcf) (w 0x239a5acc4d110a9 0xb2a608ca7f1222 0x81a6fcc7350bc6 0x253c46c89ad1cde))) (q (q (w 0xf8a737c2170d46 0xe1c24f83e386ae 0xeb41d784dd09be 0xf0c73786c30dd6) (w 0x21843db8757093f 0x20dc42b88270ffa 0x16ec02f80ed09a2 0x385a77cc05f16b2)) (q (w 0x14943734efb8e6a 0x3bfe2538efd8baa 0xd5677f843d06a9 0x209c3cc8e6510c2) (w 0x59c5ac8e6589a2 0x185a77cc05f1df2 0x17b47108e9d00b6 0x3441d68a9509ba))))) (q (q (q (q (w 0x384436186eb019a 0x217c4ab8e6f0786 0x1ff443087b70eae 0x215c3ec8855104e) (w 0x26ea77fc4d1106e 0x45408b80d1076a 0x243c0b0816309ba 0x1a84225844f113a)) (q (w 0x29a42538ab30d32 0x1edc42f89570f32 0x1f6441387fd10c2 0x13444ddc83710ae) (w 0x3be477f816716b2 0x373e6e78ef980be 0x310e1e18e6f1885 0x9340f781c105c1))) (q (q (w 0x3c060f782e09dff 0x3c0203ec2e700f9 0xbec102828b050e 0x3c06351894f135a) (w 0x373c781cecb0301 0x19ac34c4dcf9df2 0x3c164a782068cd7 0x13746f886eb04ae)) (q (w 0x156c3f04f078782 0x127409b860302c2 0x3b6c72282fb1e0e 0x216a722c2190782) (w 0x6a419c85250a42 0x81c1d785770342 0x1a7c45e8741134e 0x391416682fb0d32)))) (q (q (q (w 0x1edc3cc83c10432 0x3c1e30388270ffa 0x3c265ac816709a2 0x392a335c66b05f9) (w 0x136c6d08e4b876a 0x243c0b08a9509ba 0x3c2e34c86a1113a 0x1ac2786ce450ff9)) (q (w 0x136a787c4a50942 0x3c3c725c4dd1c96 0x58454a80d11b42 0x1a8444e890f02c6) (w 0x3c3416682f90d32 0x217c4ab87b70f32 0x1f6442a88270ffa 0x373a786c83710ae))) (q (q (w 0x373e02f8ef91e12 0x10dc05f8b150375 0x38413681d108d2 0x137221bc29d1206) (w 0x3a043758b15893a 0x1edc0948d0f1d1a 0x60442a83c3053a 0x3702740c8270eae)) (q (w 0x11a40c085d3086e 0xa7402f8e811b0e 0x3b5c0c044379b9e 0x10dc268829d134a) (w 0x36b471344379b9e 0x269443083411d2a 0x320a713c167053a 0xb342ad86030906)))))) (q (q (q (q (q (w 0xf043368ee10432 0x215441387b71c4e 0x10dc6e7829d00be 0x1f5474e443789a2) (w 0x19ac163828b03c2 0x18b40104e27842e 0xbec33c869f037e 0x38843158e27059a)) (q (w 0x1b0c3758a9509ba 0x3b43db81291a1e 0xf0c3ec8857106e 0x209c0c0821710aa) (w 0x31e41364e278eae 0x3c0c4304c798dd6 0x10dc42f8dcf1c4e 0x2a547254e2780be))) (q (q (w 0xa2c60286190dd6 0xb5c16d866b04e2 0x8c1034e4b859a 0x242434c8f0b117a) (w 0x864725ce4b05f6 0x1e643ec8857106e 0x3c3a740c7b702ce 0x227430c86df152a)) (q (w 0x4dc33581610516 0x3a5616682d705b6 0x45c01186171e1d 0x5841038a95013e) (w 0x1a8444e88bd121e 0x3a5417d89090d32 0x1edc74082191d2b 0x217c71381670f32)))) (q (q (q (w 0x215c3ec8855104e 0x10dc02f8dcf106e 0x10de10b8f0080bf 0x17a6e7c5d910d9) (w 0x3543c5405f89a2 0x1d6440a82d31c4f 0xd7a740c86d0ffe 0x3aec10e4ef984e6)) (q (w 0x208410ec0d50786 0x1f2c40788170e9e 0xabc3c54f018fea 0x176c3388765127a) (w 0x24f606a8bf30c92 0x24f4781c5db1015 0x24f60528e811e02 0x3be47084e8187d6))) (q (q (w 0x3545f983c3042e 0x1f2c40788170e9e 0x1e2a77cc7f5102a 0x1d7a780c2170d22) (w 0x3c043b08aa71cf6 0x17744fd8671122a 0x3545f986470c92 0x156c2094f098c0e)) (q (w 0x3c2e7318adf059a 0x12ec78485dd100e 0x3c4478487fe9e23 0x2940c08f099df2) (w 0x3c2c3e04f119d02 0x1ebc0c084bb0bba 0x1ee402f8e811e22 0x3322740c05f1e22))))) (q (q (q (q (w 0x2cf2697c1a91a5e 0x58c44e856b0d32 0x1e4406a84a705be 0x2cf63fa87af1042) (w 0x3c0c4c98cd11775 0xb347224b3d967a 0x137421f8a9e9c8b 0x9cc30c8f0f09b6)) (q (w 0x242417c820d0426 0x227434c86df1c8a 0x1e4406a8bf31d76 0x1ebc3e5880f102e) (w 0xab43224a9f8fea 0x391661882ad855e 0x13bc7584f0b81aa 0x226473d84850f7e))) (q (q (w 0xbec2ee86990f82 0x3c2c3c482d10432 0x3c4e1d98cc89e23 0x46478ac73d02c1) (w 0x3c443d6878f05a2 0x3c5e0b38b3d153e 0x20543cd82d119a1 0x59c78b87ff0f72)) (q (w 0x3a0602f80a51d02 0x3c043b182ad1361 0x192444e86710d32 0x3a72780c0d517e6) (w 0x256c53b82b70562 0x3be478087ff0e9a 0x3a143dc4e9d814a 0x3a743d687c30e8e)))) (q (q (q (w 0x3a16740805f014a 0x3a76222827d16b5 0x170c66d80a30e51 0x83410988af0da2) (w 0x2fcc4cd87970c8e 0x35440f844504fa 0x336e06a8e450e53 0x1e5c72b8e55136d)) (q (w 0x35466d895f102a 0x83430c8f0e936f 0xbec26d828b050e 0x227434c86df05f2) (w 0xb4408c898502c2 0x1fd4404895b0f1e 0x20043e387f90ffe 0x1f124dbc0a5136e))) (q (q (w 0x111413e8ab31daa 0x1ee43d687af05a2 0x59c4db87890f86 0x17c0528e811d0a) (w 0x39ec553882e99b7 0x27ec33889151c8b 0x191c32488351062 0x181c5f985db0bba)) (q (w 0x235a72bc7b10fee 0x1fdc72b8833088a 0x20a40528751101a 0x20c246bc05f19b6) (w 0x176c2ee88351c8a 0x19c432389fb0c0e 0x4645628649122a 0x2f72722c7b10fee)))))))) (q (q (q (q (q (q (q (w 0x3547228833088a 0x1ec43fb87930232 0x20a440688d702ce 0x235e02f80a519b6) (w 0x149433685ed0dcd 0x31e426f4bdd8baa 0x338a63cc43d01fa 0x16ac66dcd4503a2)) (q (w 0x17542e98bdd1042 0xf0c10b829d18f2 0x31e602f874f11ae 0x58402b8b9b03cd) (w 0x6844a788d90412 0x34c067820d0dd6 0x1e5461f84db04da 0xb7c5ee843d01fa))) (q (q (w 0x203c3e5829d094e 0x175432c8cda8f2b 0x3c3a5cdc29d087a 0x1f4c26f84db0776) (w 0x19423e9c61f121e 0x81c16b82db0382 0x19cc35082fb05fa 0x1f4c66dc21917bb)) (q (w 0x20845cdcb9b1c8b 0x16ec12980ed0f2a 0x1e4440b880f0f96 0x29463c87af02ce) (w 0x2b023cac8d700be 0xac42b44c798e6a 0x21ec3f887650ad3 0x115416982cf10a2)))) (q (q (q (w 0x176c3b24e57853a 0x395e72b82171d03 0x59c10c899308a9 0x15a272bc29d1cae) (w 0x1d843f4884910e6 0x177416682cf1cc6 0x60425d8b2508aa 0x235c3ca8e57053a)) (q (w 0x382a167c05f014a 0x19642d5847f096e 0x177416689971cc6 0x86414e89a308aa) (w 0x395c16781670ad3 0x1e5446b805f014a 0x10f42928c12859f 0x8643e086591196))) (q (q (w 0xa745dd85dd0e8e 0x382e46b8795059e 0x59c3c482d10cd9 0xa743ca82cf1c16) (w 0x194c43442cf91ae 0x85c22a85dd059a 0x20f44d187590302 0x1e6c1688ef08ca7)) (q (w 0x176c436865302ce 0xb3c40a88d7053a 0xb3e16787b900be 0x37fa329c1b31a89) (w 0xbec4e38699056e 0x58c13888f88f2b 0x253c46c89ad040e 0xf0c26f86eb0d46))))) (q (q (q (q (w 0x30fc3c881670e9e 0x1e442538e7c91f3 0x23e410b874f02ce 0x111440b880f0f96) (w 0x137c21b86ea91f3 0x1d3c0c083c30262 0x136a21bc8170f96 0x3c3c0628dff918e)) (q (w 0xa2c0d0861904da 0x81c16b82db04e2 0x1baa705c2fb05fa 0x382a72bc4db1cee) (w 0x1f4c35086730432 0x23e421b81670f22 0x203c40b8445130a 0x10de052881f0f96))) (q (q (w 0x1a4632486710d21 0x1a4447cc2b102c1 0x10dc348c2190f2a 0x10de16788d700be) (w 0x20523cac8f70409 0x10de02f84370d22 0x11141e184bb1a4d 0x6043e187471776)) (q (w 0x29416784370f5e 0x127422b48f780be 0x11142ed89750f8a 0x59c3c487c305a2) (w 0xb3c21b87af11ee 0x1ee410c805f014a 0x39fc32c42cf886e 0x177441a8831086f)))) (q (q (q (w 0x20b446b829d0bb6 0x17c167880d104a 0x68467d882e91af 0x1d041048c35075e) (w 0x1bac36f8831129e 0x29dc26f82b70bba 0x23de22286070786 0x1e4c61ac1191aa9)) (q (w 0x111447b875102ce 0x20a405288d71066 0x1ec402f82cf101a 0x9c4136405f859e) (w 0xb3e10382fd0342 0x192444e86710d32 0x17e268805e91af 0x115247bc8010ca1))) (q (q (w 0x7143084cfb842e 0x178c16141c58c16 0x39de4b187351a4f 0x39f6190831b0a31) (w 0x284267eccfd05c1 0x103c5914a118bda 0x248273fc10f020e 0x60c34b890d043a)) (q (w 0x87600d87c90622 0x24243ad80d51015 0x14405475b9122 0xb1c11781e10c8a) (w 0x4a43ad82cd058a 0xebc1f184de800b 0x1ff424f886087c7 0x127e41b88570eae)))))) (q (q (q (q (q (w 0x1607685bb000a 0x1d6e4048e270ec5 0x1d92713c27d0f2d 0x11145a8874d1d06) (w 0x1d6c2f68c4296a3 0x2d4440487631112 0xf0c71789d28eb7 0x1ff442f8861042e)) (q (w 0x143adc75b0eae 0x3b2c25d807c800b 0x38443ae407d8252 0x315c00689d381aa) (w 0x3543c5875c96a3 0x54462b8017059a 0x1f4094821d017a 0x315c4e9801282a3))) (q (q (w 0xa9424f8b5102a2 0x9c403e80ed0b76 0x17c03e80050eb6 0x268c0948df8800b) (w 0x1a6410c89ca80fb 0x2fcc324889d0ce2 0x93416e88f682a3 0xb1c0f0866b138e)) (q (w 0x15c31e421d8f8e 0x1a6444e8161093f 0x8724e9c0cf0eb7 0x87640585bb0432) (w 0x242417d80d313a5 0xb3410c89d3938e 0x5443e387f9043a 0xaac076807d037e)))) (q (q (q (w 0x2cb203ec1290262 0x27c5a8c63d00b2 0x187c360816102c6 0x78415582050ce6) (w 0x1d6a742c01d058e 0x271c48482fb019a 0xaac00e8e85059a 0x14c05e890c9d0b)) (q (w 0x58c0628e43020e 0xb7433986110c3e 0x78413989c7040a 0x215c41b82c70cd6) (w 0x3443ad4ef18fb2 0x271c48482fb019a 0x8647428ef1059a 0x218433c81bf0092))) (q (q (w 0x1f441b87d90ffa 0x1f609481310556 0x19e43adc8c918ad 0x4a403e8271054a) (w 0x3b5c05e812080fb 0x3a0a03ec07d0976 0x35e462b87f3088a 0x274c14084fe8243)) (q (w 0x21dc3f6888904e6 0x1e5c3228ebb109a 0xa0606a8bf31c4e 0x8142f68d190ce5) (w 0x179c393484d93a6 0x37d2464c2f50bda 0x6bc04f863d00b2 0x1d04104816102c6))))) (q (q (q (q (w 0x1bac36f894f11b2 0x314470f865b09b6 0x16944974d1998aa 0x232468c8e27850e) (w 0x256c4048985109a 0x20043e387f91016 0x90c0f085790502 0xaac16282c7045e)) (q (w 0x2c76581290262 0x387c27f4281803a 0x1fb44448c550bb2 0xbe413e827310ee) (w 0x227436886991ce2 0x2fcc75d89090c8e 0x15c46d44ff81aa 0x197c26d81e70dd6))) (q (q (w 0x31546288d191c3e 0x2614713884d841a 0x202c4ad880913a6 0x13fc40087c70ff2) (w 0xaac00e8281059a 0x1e5a140cecb0262 0xb144e5822f05ea 0x227416686710d32)) (q (w 0x236e5f984ff0c92 0x3146162812511e1 0x213470f80d31bfd 0x274c713884d98aa) (w 0x201c1148c51059a 0x256c40489850bb2 0x20043e387f91016 0x4840df828111b6)))) (q (q (q (w 0x3b2c09481310556 0x864335412180fa 0x10f450884da8503 0x243c0b180c5021e) (w 0xbe434c86a1113a 0x19e40248281059a 0x48442f895710c2 0x17c002807d1d96)) (q (w 0x27c0688b5080fb 0x22743a0816102c6 0xa0416682f90d32 0x48441b87d90ffa) (w 0x17c002807d04e2 0x1cd2002c1310556 0xa74755407d9942 0x1d245ae801a8243))) (q (q (w 0x8404f80d30ea6 0x187c314816102c6 0x19cc345868f0c5e 0x1b0c375824d0522) (w 0x301433589c7040a 0x49400d428184a6 0x6fc54d8281042e 0x3b416381e10242)) (q (w 0xa7474689a50b76 0xa0614e8eeb0252 0x137c0cc83571c3d 0xb640df83af09ba) (w 0xb7439a86c30dd6 0x21841e18d0f19f6 0x20dc42b87d90eae 0x3a342dd8ca10502))))))) (q (q (q (q (q (q (w 0xa744d28ed70252 0x1646fa86dc8503 0x31408f8dc700a6 0x5840b1863b013e) (w 0x934148861f0d16 0x81433586c30ce6 0x94c1558c05138e 0xb1c0f082191942)) (q (w 0xa744d285bb01da 0xc742ac411f837e 0xa46303819b0326 0x12d46618e250931) (w 0x23c04c80651b76 0x82c148801500ee 0x3b5c16682bb08aa 0x391c746823b134a))) (q (q (w 0xa742dd8ca10252 0x36ec25a42918092 0x1dc03181570122 0xb1c08f8839121a) (w 0x391c09080490522 0x32844d28e8d0502 0x4a409885bb053a 0x1114607875c80c7)) (q (w 0x1d9208fcd790e6a 0x47c7464121996e 0x362465b411f8252 0x363c3f9811f1b6a) (w 0x1114471411f9d96 0x3a6a140c2170ec6 0x301422a86eb0bda 0x47c14c8be10502)))) (q (q (q (w 0x1f54710411f9d96 0xa6454a84dd19f6 0x343c33c86eb037e 0x1d5c42f88610786) (w 0x47c41b88570fb2 0x17c00280631d96 0x17b45a38884823f 0x301422a86eb0bb2)) (q (w 0x3a3411d82190503 0x176466f42918fe6 0xb1411d82390fe6 0x24ba314c1291d96) (w 0x363c2228d891b1a 0x9c431482cd1af2 0xa4676581290522 0xa0410589b31d9d))) (q (q (w 0xa0409289208503 0x3bcc746823b058e 0x12414c8a9b134a 0xa0676581290522) (w 0x12f4746823b0681 0x3b2c08f828110c2 0x17c094800500c6 0x23dc6218744800b)) (q (w 0x7bc16f85ed0382 0xbec103824d030e 0x15aa031c66b040a 0x47e3a284a705be) (w 0x85c17d82cd00c5 0x192433885bb023e 0xbea031c89d0d32 0x85c4d6835f049a))))) (q (q (q (q (w 0x357442887f110f6 0x47e44e86990eca 0x85c26e890f17b9 0x1e3c3a68c59094e) (w 0x18c5f988010f8e 0x4e426e40638b76 0x1e3c3a68c590112 0x19cc322862f121e)) (q (w 0x315a09cc205138e 0xa06166890901aa 0x784148c8910409 0xd7e73182430586) (w 0x1a641af82cd0be5 0x192444e811f0ce2 0x44c241812b02c2 0x8bc0f0813886bf))) (q (q (w 0x1f4a09cc2c5058e 0x1fe43c78c591d6e 0x61c06a87411002 0x271c48486990d42) (w 0x2c9409c82cd05f6 0x18e076806306be 0x1d1473b82df023d 0x1a6417c89ad059a)) (q (w 0x4e60898161113a 0x1d321afc4a71225 0x19ac11782170f2e 0x39043a644bd858a) (w 0xa0417c82170d32 0xa9409c84bd059a 0xf8a031c06304e2 0x1b0c37584a50942)))) (q (q (q (w 0x1e641e18e6f1886 0x20dc42b87570ffa 0x16ec00280ed00c6 0x178418b8cc480c7) (w 0x90c61541398c0e 0x120c7568e630c06 0x386c09681390256 0x44c0b0889d0d32)) (q (w 0x3bea09cc063000a 0x872140c5e11346 0x178414081bf02a2 0x8762f082f101da) (w 0x3912140c9a31ddd 0x1e3c4058c75087a 0x54440087c70ff2 0xa0416285bb01da))) (q (q (w 0x1409c821d1d7e 0x39dc390406380c6 0x227434c82f9059a 0xa943ad811302c2) (w 0x18e002806304e2 0x140318f071cc9 0x1e9416f888880c7 0x4e651c8e2d09fe)) (q (w 0x4e44048a391c59 0x26ea09cc063000a 0x1403181391e1a 0x9b40148e7e80c7) (w 0x336a014c0dd163e 0x60c34b81398c3e 0x44c09681610de2 0x5464d2825301da)))))) (q (q (q (q (q (w 0xc7419384cb0931 0x64210ec31f0652 0x269410e82819d2e 0x16ec01481511d1a) (w 0x39242e94317853a 0x3b8c18b43e38bee 0x18c002805f053a 0x393c0148150862f)) (q (w 0x29a444441518c0e 0x37449044bd8f4a 0x12f4222859d0be2 0x4ac096815104e2) (w 0x44c0b0889d0d32 0x4ac3068ef682a3 0x381c1318d26897b 0x9c414c82f9059a))) (q (q (w 0x1a640a8893b097a 0x44c2418161113a 0xa04746415180be 0x87402f89a50052) (w 0x14031831702a2 0x8ec1318be6843b 0xc5c0a8821d1c2e 0x342a10ec00500c6)) (q (w 0x8ec77b82cd1dbe 0x1f4c35042819d1a 0x20fc3cf8445097b 0x35e417c84f70fbe) (w 0xa6477a82cd1bf2 0x54410e828104e2 0x5460318005062e 0x320a10ec34110c1)))) (q (q (q (w 0x864336855b059a 0x8ec10e83c11dc2 0xa4486812d1d1a 0x392a140c29d134a) (w 0xa0442f82191d2a 0x20dc42b87d90f32 0x17c002806302a2 0x43c00680ea800b)) (q (w 0x16c419b804b0a6a 0x18e5d985d50ba6 0x33420a8c5b10ba5 0x24843e4828185a6) (w 0x208218bc00f1be6 0xbec26d82af0bda 0x43c105843d040a 0x21401f802d0132))) (q (q (w 0x9c4a54095812a 0x5145d9810b0222 0x26ac2aa414580f6 0x24f402f8607012a) (w 0x1a643248671091e 0x44c0b0889d0dbe 0x514093800503d6 0x24f40938123062e)) (q (w 0x25602f8005014a 0xbe43f982d319c5 0x1a6404a8271054a 0x140898161113a) (w 0x2064140887c812b 0xc8432041459006 0x55a18bc60705a7 0x1f5c671415785da))))) (q (q (q (q (w 0x14d41e082190fe6 0x55429280bf066e 0x1ec5d982ed0baa 0x2ecc77e44f782ae) (w 0x13de27b849d0972 0x1fcc671828118ad 0x51404a84f7054a 0x29418b805f127a)) (q (w 0x181c2aa4095800a 0x338c2ee8cde828b 0x5142b18063054a 0x123c120890503d6) (w 0xc5c0938123091a 0x2620a2c4bb1276 0x345c0808d8f03ae 0x232c32c897d1ca2))) (q (q (w 0x4041fb8ea28203 0x18c198807b131e 0x18e25d893b0482 0x12403d8bb30221) (w 0x18c05e801702a6 0x1bba031c4bb1276 0x354533897d046a 0x5c39a8013001a)) (q (w 0xa946718c571b1e 0x3c240a2806304e2 0xc5c04a84bb1276 0x18e00280a500be) (w 0x268c385853518f1 0x10440aa4095853a 0x174c04a8337017e 0x268c5d982ed0baa)))) (q (q (q (w 0x2545f54101853a 0x268c5d985d50ba6 0x7446a24095853a 0x6320a2c5d50cb2) (w 0x5146a28013001a 0x3ba2140c9a30cb2 0x74446542ed8e6a 0x3dc135826d048a)) (q (w 0x2a6c0cd807902a6 0xa744d1828105da 0x73c08340f78992 0x2f406c801704da) (w 0x3a043a740f781ee 0x1f342ed892082a7 0xa0600780150032 0x17b4410811f11f1))) (q (q (w 0x224429284550dce 0xa044d18bb30baa 0x644773411f853a 0x13de09381230993) (w 0x55405e819b05d9 0x1e44488455059a 0x13dc08f84b902ae 0xa7414089a31c8e)) (q (w 0x1ec25c815680f3 0x391c27b80790202 0x1e614e89a30502 0x3da080c1cf04d9) (w 0x391c27b829d1346 0xb4c14e89a3012a 0x17c303806300f2 0x292031c005014a))))))))) (q (q (q (q (q (q (q (q (w 0x4e40b04079967a 0x20043e3878f0232 0x3b403c8a9f1e22 0x18c2dd8005014a) (w 0x2562ec881c80f3 0xa7441083550f21 0x3dc4c9866c81ef 0x2e6c3c840f7853a)) (q (w 0x3b43e5880f102e 0x3dc2b482530b76 0x14052806300f2 0x1e639487f480c7) (w 0x1a6444482ad13d9 0x3c0c5f9889d0bb6 0x115a07bc0a500f2 0x1e425d8f0b12b6))) (q (q (w 0x1e64db80f7014a 0xb3a07bc9e505f9 0x1a8c4a788d917e2 0x274c2f684db0dd6) (w 0x1114464411f987e 0x31542538e568273 0x4e47138213109a 0x26142228253023e)) (q (w 0x253c7058cfc823f 0x1bac4f741398d46 0xa1c145813902af 0x203c3e582cd01ee) (w 0xbea09cc821102e 0x111409c89d3097a 0x203c40b811f130a 0x1a4440f82190f96)))) (q (q (q (w 0x14052806300f2 0x18e14c8514800b 0x1e618983150f55 0x235c4e382b702c1) (w 0x162688004823f 0xb0c4b78b1f031d 0x3543228c308273 0x3b2a0e7c1e1045e)) (q (w 0x1c7c11c886d1dae 0xb1416381cf0ffe 0x1ffa0e7c12910aa 0xa6474642d399a2) (w 0x24746ed82d30e3e 0x215409481cf059a 0x33fa0e7c0050556 0x120c09581e11cc6))) (q (q (w 0xd5610c89cb040a 0x19c41aa895f11cd 0x2fcc44e86990c92 0x21b21aac0050ffe) (w 0x1e6c3ff835519a6 0xa47764355800a 0x17c1aa8ea1134a 0xb341694355800a)) (q (w 0x18347498e8c88ab 0xa6454d89a50fba 0xd5416684551bb6 0x73e0028855039e) (w 0x37f21aac9b904c1 0xab416944558c0e 0x19c475c42ad8ffe 0xac415781610c92))))) (q (q (q (q (w 0x47c062890885a7 0x372208fc21905a6 0x1262169c60709e6 0x32141c085590b1e) (w 0x115e303826d04d2 0x73c40a811f0559 0x174a002c00510aa 0x73428d411f9b82)) (q (w 0x120e7c60703b6 0x124083400589a2 0x1efc1e08d2e855b 0x1edc3d687c50172) (w 0x249430144bd800a 0x13de09484830f12 0x1f0c222827d01ed 0x13fe1d1809081ef))) (q (q (w 0x156c20a8b0f0c05 0x1c442bb8a7d0a4a 0x19cc45e83c1121e 0x7842f18205054a) (w 0x1edc07b84f7058e 0x1ebc00287ad12c6 0x4e207bc005097a 0xa744d287b51322)) (q (w 0x8e474c818e8273 0x49409482c5058e 0x1f0c2228c3f0f12 0x1edc3da87bd0f8a) (w 0x259c36641398272 0xa744d28ed70052 0x37406c86cc8053 0x8ec0f48db309ef)))) (q (q (q (w 0x2dec53e45159b56 0x14542d9855b0782 0x1edc01487c3088a 0x17c002813912c6) (w 0x134400280f70f5e 0x17e3a08cc88053 0x34ea014c2190051 0xf0c69740f78352)) (q (w 0x86425e41398e8e 0x145672982fa897b 0x15a662b827d1af1 0x269c48782a51949) (w 0x3b5434f86a10f86 0x1eb467483c105f6 0x15ae00282cd0f6e 0x4c00680170de1))) (q (q (w 0x15ae10c856a8b3b 0x206a2f8c2711821 0x15ac01445f3867e 0x19b225ec4d1097a) (w 0x1a822b5cce90532 0x18a617d860d9b72 0x15ac3e184450432 0xa400282cd0f6e)) (q (w 0x2eec014c4d1097a 0x17c38844bd800a 0x149c2b5c57700bf 0x1efc320c3c10c77) (w 0x177410c87c100d6 0x3c1437f46458f86 0x1efc27781a91d62 0x17743e0806b090a)))))) (q (q (q (q (q (w 0xa415580a50f5a 0x19ae00284bd0432 0xa742ee84370f81 0x12f43de87b50cd6) (w 0x1432280050052 0xa601482ab014a 0x34e21f1c9a307c5 0x78c2c944bd8c0e)) (q (w 0x134401446458b22 0xa400287b88053 0xa6080810e800b 0x2cb2080c607154d) (w 0x19ae303855906ee 0xa94336cbe91d81 0x20944168bb319da 0x245446681008d17))) (q (q (w 0x40636b86d3129e 0x1a2e3038a7b0d15 0x196437f82711c1d 0x1a2c27784f51d62) (w 0x108421e84451066 0x6a44148cf70202 0x1ec406a8419105e 0x1344413468b8fee)) (q (w 0x1152345c68b0d1f 0x1a140f08915119a 0x3540d4826106aa 0xed43608cc888ab) (w 0x1b1c75883230dfa 0x28c2cc83e509de 0x10fc1ee8455045e 0x33dc21084230886)))) (q (q (q (w 0x1344413810101aa 0x1a2c41a85d91062 0x1ec441488231056 0x40600287f7105e) (w 0xc8e161822f04c1 0x2fca21fc53319d9 0x33b4606843d118a 0x20a426888270782)) (q (w 0x1408087b10fee 0x13445f988268203 0x11141e088c50f62 0x20cc3fb84d1104e) (w 0xcac5e144439052 0xebc1bb8339171a 0x11561e084f3165a 0x40600281010885))) (q (q (w 0x26943e881e91501 0x203467682991536 0x13d441886070bba 0x1f42221c0050202) (w 0x20346d689a517fe 0x20b421b88350bb6 0x404002829d104a 0x1a2e1e089548d0b)) (q (w 0x78433546c7818a 0x19ae33889150412 0xf742c8859b1185 0x19ac39586d3083a) (w 0x1064363826d0342 0x19ae222882f067e 0x20bc19f84190d15 0x1bf43608d6a8d17))))) (q (q (q (q (w 0x9b40d085130d8f 0x19ac277868b018a 0x19ae222882f067e 0x33b2345c48f0595) (w 0x20a433586e78532 0x40422186851066 0x110e002868f000a 0x19ae14e80e11b8d)) (q (w 0x10fe303843f0a41 0xd3421f81b319d9 0x1f8c385882d0cd6 0x176c406443f853a) (w 0x110c002843e8cd7 0x1b44535443f8202 0x58c2fd864716d2 0x259c0f480c51792))) (q (q (w 0x26943e88dc70702 0x17742ec880d106a 0x110c080882d0fc6 0x20cc41384451062) (w 0x143d88829087e 0x1a162ee880c887f 0x1408086e7087d 0x3724676443f89a2)) (q (w 0x40400286070fc6 0x1b9c221843f09e6 0x1626880050202 0x2dd2080ccc90f7d) (w 0x127424184db1902 0x206c6cd881e887f 0x14ec00681b88887 0x72c28d41b98c0e)))) (q (q (q (w 0xa7c187851b83ae 0x4043db46e78c0e 0x23643a081610e43 0x370a394c6eb0dbe) (w 0x253c46c820702c2 0x338c2ed87f28e57 0x67c00b82ec8e93 0x3845b58d8685db)) (q (w 0x1d6e1bb84988ea7 0x1e623e9cb790ce5 0x3140708861143a 0x1f7e07087b70faf) (w 0x5a43cd8e690f71 0x20fe253825a8fc7 0x21363c78d2f0f41 0x4c32285dd0ddd))) (q (q (w 0x14142fb800d002e 0x21466c78ce3097a 0x2316002830b18ce 0x177437384f30f45) (w 0x82c2688025109a 0x1ac69446e7861e 0x1eb409cc1390f7e 0x34145df8dea909b)) (q (w 0x137c19c843d088a 0x245436f8207075e 0x2326324889d0ce2 0x944648e691099) (w 0xf0410586e709a2 0xc3c0e581d71546 0x21364648bf28dcf 0x1fd43d784d1004a))))))) (q (q (q (q (q (q (w 0x75c1e0820b0dce 0x231459c830f0396 0x32ec10346e7800a 0x192419c86711a0a) (w 0x1ee408c816115fa 0x319c0eb81cb199a 0x1ffc40a8ddb0f36 0xc3c1058aa30dce)) (q (w 0x14142f146e7800a 0x363c25e8cd5118b 0x35450e48cd8c0e 0x202c42687c491af) (w 0x1fd442687ae91b7 0x72c1e088db0bb6 0x82c01288cd03ae 0x13443738005061e))) (q (q (w 0x39d2373c6e713ea 0x1eba426c6490352 0x1d3c3c88821107e 0x370c09c483f8fea) (w 0x337a09cc7ad0f5e 0x14142fb80170c8a 0x29da322cd8f097a 0x12f408c84f50792)) (q (w 0x10dc1f187a30ec2 0x398476243c9833a 0x86c66343e38f1e 0x111426b8763086f) (w 0x137426f838707fa 0x245436f83ad075e 0x584324889d134e 0x6fc1e483e30232)))) (q (q (q (w 0xc5c1e085dd0c8a 0x3c3c3158020862f 0x3aec31689150dbe 0x96c0df8649113a) (w 0x1e445f980d50436 0x203c40b874f19c6 0x4e407683170fea 0x1b9c0b98169004a)) (q (w 0x8626880050612 0x68411581d71191 0xf043248671040e 0x1fd218bc20b02e6) (w 0xc5c5f981610e0a 0xc5e0b981690272 0x1418b84d100dd 0x399a010c6e70042))) (q (q (w 0x135c2bb43178232 0x2bf44d381a3088a 0x1294324899f151a 0x35412d81190942) (w 0x3a0440587a71d9a 0x4e441f83c10bb6 0xc2410584d1004a 0x5cc0b4802105de)) (q (w 0x15ca010c0050dce 0x219c2ad8d050a4a 0x6840d483390aaa 0x81c57e837703c2) (w 0x22346668a27040a 0x46432489a70ce2 0x1e6c3ac87b90fc6 0x5cc01087ff102a))))) (q (q (q (q (w 0x1430386e702d2 0x17742ed88868043 0x4e404a88208273 0x96e2ed8814812b) (w 0x5cc18688511199 0xf260028021053e 0x16742ac83170035 0x178c00680170026)) (q (w 0x33a46c78d390a0a 0x15da18bc60719c6 0x5a418b43e38c86 0x8414f8851061a) (w 0x289a18bc3c9000a 0x1d943d387c50232 0xc5c46643c98bb6 0xc5e0028021053e))) (q (q (w 0x149c268861b0049 0x156436e83770352 0x3400b80130372 0x376c69c85050bc6) (w 0x181c5d78d8f1af2 0xa8c14f83170456 0x1e7a010c0050042 0x13442f1867911ae)) (q (w 0x363c6ed87f319aa 0x181c17280a118ae 0xc240b9822a804b 0x1454e80250616) (w 0xb8c01241b98042 0x19e42228196804b 0x1a346bc8ddb09a2 0x357c5a541978546)))) (q (q (q (w 0x376c2688679032e 0x6e401286070e1e 0xb2a012c021000a 0x8140f08cd50b16) (w 0x1bac394894f0226 0x11dc61284df154a 0x75c5df85d1087a 0xa7c1e086070416)) (q (w 0x40c0d081de832f 0x14944a78bbf040e 0x86c26e81050dd6 0x1e644308757094e) (w 0x181c0cb830f01fe 0x356c14f8a9d0782 0x43c20786668207 0x44c06282cb020e))) (q (q (w 0x29fa0cbc16102c6 0x1e6443081b9894e 0xc5e44e88c90dbe 0x43c102843d0fa5) (w 0x58c0cb80c503c2 0x72c18b830f0416 0xc3c10581d503ae 0xf04172829f153a)) (q (w 0x1d0422a885a832f 0xc5e42e86df0a4e 0x176410d84dd020a 0x218442f8757094e) (w 0x40c0cb80ff0f32 0x2a740ce86070782 0x2841728d5b053e 0x215434a83be832f)))))) (q (q (q (q (q (w 0xb9405084d1032e 0x356c010829f0c0e 0x137a0cbc005004a 0x2f1421e81e11bc6) (w 0xc2410588cb177e 0x2fb421f89e8877f 0x1f0c3a387b7088a 0x3aa4300440f89a2)) (q (w 0x2f141618483091e 0x320a21fc60716ea 0x5842ba81130ab6 0x187c1e083bf081e) (w 0x81445e87110ce6 0xc24105843f03c2 0x4142ec8316877f 0x218442f84a709ba))) (q (q (w 0xefc07f81030f32 0x2a740ce86070782 0x75c268820b0616 0xa7c6ad81970612) (w 0x40e0028021004a 0x2fcc21f8c3b0c91 0x1ffc3dc885501fe 0xc2410584d10206)) (q (w 0x9414f81970616 0x8600286070042 0x363c25e850505d9 0x46408e8206804b) (w 0x8414a80248207 0x4643a2411d800a 0x204a0cbc21b0e9e 0x58476383179c72)))) (q (q (q (w 0x2b021dfc61f121e 0x1b6c56e85530576 0x67c19785030a0a 0x10fe30382ed1b1e) (w 0x3140d0899f0d99 0x9ac1348b1f12de 0x19e44b180fe88ab 0x1b6c22a86070e6a)) (q (w 0x10fc18583090416 0xa54303811d134a 0x115a08ec0050042 0x33540888321028e) (w 0x137c0f0849d087a 0x19c436f820509ba 0x26440b18649113a 0x351406289f50782))) (q (q (w 0x7540e5826d04d2 0x5a4174830f0416 0x10fe54d82950c0e 0x17dc2b186ed0b29) (w 0x15642aa832109ea 0xe040cd44578c0e 0x58c390448f863a 0x824339861f0d82)) (q (w 0xdd4247845703c2 0x6840e881b306a2 0x31406c80fd01f2 0x2a6c0ce826b04d2) (w 0x1114609445789a2 0x370c3a387b70f86 0x1aac27e8a8e8943 0xeb41c3837b0d6e))))) (q (q (q (q (w 0x154e1e0819700f2 0x137426f83fd0aee 0x22744d389150dbe 0x14c25081630c92) (w 0x14dc1928353190a 0xb4c0a281df0a4a 0x351406280fd01f2 0x14e1e08a9b04da)) (q (w 0x1edc10389170201 0x13ec35540f99b86 0xd5c1bd85530d6e 0x1e41d683af070e) (w 0x137c1fe81970782 0x8241d6805b09ba 0x1924361871b0ce2 0x65c0b0872b0e52))) (q (q (w 0x268203cc3c101f2 0x1b040b083171992 0x1e410386730c3e 0x14c0d081b301f2) (w 0xbbc26883c108ae 0xb4c434405387b2 0x2bf419f88670bba 0x21543cd8ccd0232)) (q (w 0xc3c02988150f72 0x13446ad8a9b052a 0x4740028021087e 0x1efc32087c280a7) (w 0x31ec2aa40798f6e 0x269c338820503c2 0xf0403c81630c92 0x46460d40798c0e)))) (q (q (q (w 0x21543cd8867199a 0x1e603c88150f72 0x36416988cb091e 0x72c1368d45018a) (w 0xbbc029820b03ae 0x2a6c14a84d1087e 0x14010811d1ab6 0x123c5df807880a7)) (q (w 0x38406c80fd05a6 0x72c1368d45018a 0x29c4184820b03ae 0x2a6c14a80530616) (w 0x14010811d1ab6 0xc2415d8cd480a7 0x8ec0e584f51a46 0x3846c3826d1532))) (q (q (w 0x1b203cc2950c0e 0x4b40f48ee51c12 0x181c1728d9d0336 0x2a6c14a89a5091e) (w 0x103c3f0816281f3 0x16cc2ad8eed0782 0x3fc3ef885486af 0x31407e8bbf06ae)) (q (w 0x75c0e58b9504da 0x3e418583090416 0x14c4d28a9d00f2 0x47454d8d5b0102) (w 0x143038021052a 0x8607e826c800b 0x3512029c1430c01 0x1e60d985331196)))))))) (q (q (q (q (q (w 0xc2c0be822705d9 0x258c17640f9973a 0x47676889f681ff 0xd5e3b38c350ee1) (w 0x145a9840f823a 0xc5c6aa443f89a6 0x134c0028b53087e 0x361422a443f85ca)) (q (w 0xc241058da904d6 0x5f411380fe88ab 0x1421f830b0612 0x1420740ff89a6) (w 0x1ca426f440f89a6 0x103c18b843f8782 0xbb40a28079087a 0x1407f8d4d05ca))) (q (q (w 0x3fc6a680f909a6 0x14a207cc4d3000a 0x145a98679023a 0x3e414b829309a6) (w 0xa4c67440f989a2 0x103e69487ae81ff 0xc2c184813d02f9 0x40209ec4d3000a)) (q (w 0x17743a087c100d6 0x1ebc1e084df0dbe 0x4f405081018f6e 0x1da43e1845301fe) (w 0x1344269800501f2 0x154e2ad8ae688af 0x232c2928535151e 0x1b942ee89a70f82)))) (q (q (q (w 0x51421e83c109be 0x28417687af08ae 0x1ef43da80ff027a 0x230207cc4d301f2) (w 0x47442f413d8782 0x4f42698b530f0a 0x166c269800516a6 0x115e25d82e90c02)) (q (w 0x115a2b9c453103d 0x3e4138829709a2 0x236447d820688af 0xf041a4459d929e) (w 0x82c2ce86eb0e36 0x3e417484570612 0xbb222bc0ff0693 0x149c609461b8f7a))) (q (q (w 0x14843e187bf08a6 0x181c215842f0baa 0x27a45f6442f84da 0x75c2178d4b0976) (w 0x143b4861b0396 0x1d1c184820b09a6 0x115c174830b02da 0x3c207cc34901f2)) (q (w 0x1a3a078c8d90c62 0x1a3a1a4c8d913ee 0xd2437589ef088e 0x1407c87b10ee6) (w 0x178c64b40f989a6 0x10be4b183498e6a 0x222222bc527105d 0x1dc230dc78708a6))))) (q (q (q (q (w 0x27dc3e245738ae6 0x13445a9462b8f0e 0x38c4430464589a6 0x27dc3b8466789a2) (w 0x236431585db0f5e 0x129c3d246958dd6 0x1bb64d182ec8dcf 0x1e0a382c4d10f6d)) (q (w 0x1d8e3b887218bba 0x1421e8ad90c89 0x156c5f6479f89a6 0x181c2ce874715c2) (w 0x1b7c3a0859d929e 0x75c3cf89ef0dd6 0xa4c184820b044e 0xf0c3ae479f8e92))) (q (q (w 0x1bb4322475d85da 0x134c002875d09be 0x191470c84548ebb 0x143ae89ef087a) (w 0x218222ac79f09a6 0x22223aec787088e 0x19144f746e78dce 0xa5c26980050fa7)) (q (w 0x5843db445588aa 0x13444fb86788fc7 0x134c0028ce90a52 0x115622a86eb11b2) (w 0x253c102812911c1 0x1432284df0dd6 0x2e5457183c109a6 0x89c0e581d702fa)))) (w 0xa4c18583090416 0x1e7c269800508aa 0x8ab 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15034212505),(3,14647012050793696149510),(6,15302197383),(9,15302197387),(11,15302197395),(13,657604719695413264),(16,8006715690937836904601),(18,1004404983834534056),(20,65288783485260751829147798),(41,626472924513693461712236642456),(47,202866808250448),(49,65288746528717261354746001),(53,16309346334),(55,117660227911766),(56,85837127731351193309552651),(57,16616688715103144019930474951534026758),(60,76473745609607783510368425),(62,101167083618424),(64,1179791),(65,15101214925),(74,16913416378),(80,1008912432088178718),(82,117660630597718),(83,65289816507427531120648328),(92,15503171614),(93,1135044011537268920),(107,20268326950),(120,130869503854043089011417105),(123,1612345848116207671),(124,1139533313552949312),(125,59380138213441),(127,106115288719390),(128,963872581348950046),(129,2176931994372642414614),(130,57181114957872),(141,963870386016665623),(142,436897548205285401),(143,623997043402050974995499638963),(144,138554706624528),(146,103366643654795),(151,102265051635847),(156,16913416251),(157,9298280542513239957673),(158,544999333096521784),(161,75264635291046463315312792),(162,76473745542053789099810985),(167,66801121396443998319747208),(168,1139547609419653304),(169,138550948528144),(171,28991823960),(173,4464359791307088150553),(174,3579082725447916797974),(193,80273610948643),(198,873790146729820294),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(203,6862891436129948786715),(204,14905419600110310195234),(205,873791246241448070),(207,1597608),(215,10847144912192706764806),(220,193522435891229),(221,126455112851590),(222,126456052375686),(226,16616688727486171559200521059907477510),(231,1040455773703315625),(241,116010960470195),(242,1139544311153205436),(243,1342104577746755594),(245,12483649674),(255,5132063721131782981289656135712921),(270,138554707198038),(271,15089887047994768236578),(272,1441187618577784849),(276,138555110088899),(280,1121530462734917785),(281,122060152815702),(283,11289920815357093109778),(288,102266796662930),(289,133053122240658),(290,133053390676114),(298,19260637226),(300,8966189603542111928454),(301,123157785583712),(320,16913031354),(328,166039141875754),(340,9150454358654328242328),(342,55616823422429918951276689),(359,11807276394876959727664),(361,73450766941771153106346118),(362,7084252354570109820987),(368,2515266397298923014271456770277404),(374,125356675096744),(392,80273610948675),(395,7896044218846057586715),(401,93698687838172068329078806),(416,133055269281878),(417,12027736550504451858438),(418,8523422700980447428758),(420,1139536063003844776),(422,117661167575174),(423,126457260597382),(424,126458200121478),(426,247725470114955286),(427,56220806680831729584037912),(431,1445724206372880413),(436,1121513967376064598),(445,181424519471114),(463,53198639723788536736989320),(476,68916594038347704447410317),(479,8701777716707663303857778742534175),(484,1134992877668614203),(486,2535571096775453897606653429432337),(488,8412728724089973784721),(492,15034097808),(493,123709890822174),(496,12618090908207934595091),(497,157786898563120),(498,1522279351851835410),(499,68010268680575252851663001),(501,16912957470),(507,1089988771796639890),(513,4464580488031405129753),(519,16241868830),(521,59380137992252),(522,8560117965864955469854),(530,1121530463943147702),(535,1139516821214814376),(539,24696913937),(543,1035945568549666842),(545,113648177664765879021682744),(554,9298163421982007681121),(555,1035933475532513344),(557,136904432885943),(558,8412692696941886718105),(578,1139547611231699126),(583,111611772813446),(591,163425616196627736531044548614),(592,9150548910052012204062),(596,307039356319737415769300418588),(602,1026942224498704541),(606,129757540507834),(607,564568668182813981154997411985),(608,9335079445721964413122),(609,616563056637872157411526312093),(612,7158165463545855164550),(619,36271648796553706417479720),(632,23757471843),(634,16242229475),(635,824242854582894622),(636,125903880405126),(639,66800826302568819349110920),(650,436899745752383536),(653,1071983720075239593),(660,11275534360),(663,13282196222757367775272),(667,136355080093896),(668,128108541313192),(669,9150657044280012767398),(681,76473745663674069856829549),(687,1121502422637977753),(688,61147003124509605997392493151005507650),(690,16913375436),(692,1116992774420832313),(693,468430991934488624),(695,22414934033),(697,9150422813660022513722),(701,13208395741161340067878),(704,15237528576022754820183),(718,8783110369731819597165397182971952),(719,13872496542212319518776),(723,1116992773347090489),(724,13724936101522781667380),(729,1139547061408858300),(730,136355885498580),(731,138554908754132),(732,138555110105300),(736,64684283546847403920375894),(747,1121520015226888345),(751,224308694499386),(753,15302221992),(759,931042135330241523769212862512),(760,101711335882817),(761,1035930174715650106),(773,14351864145614343323654),(774,21542740056),(775,14499438098204019736582),(776,14315123789751604543522),(777,2312442300355490579888528234397714),(778,14942159955973048975366),(779,15089733908562725388294),(780,15089887040847405711394),(781,9298275989428407902297),(782,468418346074177584),(783,3514655),(784,3547451),(785,9298253493974353764530),(788,436897546729127984),(789,1288168042094624855),(790,3481873),(791,3514641),(792,3547409),(793,14647165183078376472610),(794,9335174031210347692209),(795,3449113),(796,3547417),(797,544992185599787056),(798,163425615864559321056148537350),(799,3416349),(800,544992186270933040),(801,3023135),(805,136903694680231),(806,29059375135),(807,14794739135668052885538),(808,2434136757675242939008448914014232),(809,8929264565456276480169),(810,217711624732730),(811,219910647988282),(812,1139547611231617208),(813,3186983),(815,3186987),(816,3219755),(819,9298163401634934923350),(820,307043587818360484003345612858),(821,105565599539264),(822,5132066193385084052664026159055017),(824,3481903),(826,57179973746726),(827,3186995),(828,14362673238),(829,1819518576525467666),(830,3055923),(831,9298167940976341516444),(832,963876435008823382),(833,1612380482799722566),(834,105565599457344),(835,1116998270905163831),(836,3547447),(837,1004414329884655786),(838,869297544836096124),(839,122608432103488),(840,4362559519),(841,13872496542762075086873),(842,1589909219410378839),(843,80273610948709),(849,3547457),(850,3187015),(851,819738700904062999),(852,3252579),(853,14647165200672710262850),(854,3252585),(855,14942313105852063088706),(856,15052993570294320398402),(857,3285347),(858,3187019),(861,3023183),(863,43985431420954),(864,3514703),(866,3187027),(867,197369250193495),(868,3318099),(870,80273610948638),(871,3383639),(872,3449175),(874,3514711),(876,133605830877331),(877,1949911),(878,1035908187906162790),(880,12483625075),(883,9298275991627162722397),(884,16912375838),(886,136901547188392),(887,1089951383434608754),(888,702641815480746012),(890,23624130657),(891,3023207),(892,2941263),(893,3837386676579871416342),(897,1116972981198831736),(898,14965981214),(899,2434149150677748454006948261855266),(901,1121523314298642585),(903,1139516821147689113),(906,486432744583659568),(907,1139547057717338269),(910,7896075759441578958934),(911,1008906933858443360),(912,133051107991576),(913,136355885326525),(915,4464634536726975152184),(916,1589897126660931610),(917,238053931401242),(920,36574286151886779120762950),(921,931042135182645055383241498685),(922,15302287528),(923,1441187618846343197),(924,126457998663827),(925,486432744583692336),(926,19260776508),(927,4464634531228745654297),(928,3383631),(932,16912957608),(933,1950089428668399638),(937,534855084556336815274632355976),(941,120960373178443),(942,9298122867041077305433),(945,133053390454808),(950,684627416971264024),(965,292766963208470545),(966,133605831123122),(970,26391097892890),(971,391843957598208031),(981,40686628102170),(996,819735405792378934),(998,837749804301860922),(1000,864771402066083904),(1001,1585403423242780769),(1002,123617277192009961460531234),(1003,623977093912152312593907367967),(1005,14315123807345938333762),(1006,1008886590141939808),(1007,76169078846698280345935958),(1008,157787166998576),(1009,157244524773402),(1011,68917073752787108832157841),(1013,1013431975707648145),(1015,1445722007819452472),(1017,16912810108),(1056,544992185666773048),(1057,29058392086),(1062,157786831249450),(1093,133605160050886),(1094,123154966773809),(1095,1639378441399271468),(1096,12886081585),(1097,71939609680746622150295702),(1098,1026942225639678146),(1099,13577668408551643340880),(1100,3383655),(1101,1445712111812001830),(1102,3383583),(1103,157784281153592),(1104,176473696845846),(1105,396364600662286358),(1106,1117019166458323040),(1107,9150621011629736509529),(1108,176474837827622),(1109,157784281120816),(1110,102816283074587),(1111,3449209),(1112,3088705),(1113,1445722008624889912),(1114,3088753),(1115,9150593986187708997784),(1116,133606233923782),(1117,21542338598),(1118,3383599),(1119,4464575989931013767193),(1121,1693419988130259032),(1122,15906201768),(1123,23689682966),(1125,1139547611231748280),(1127,74962182506742967994745030),(1128,1026940026280878283),(1129,5132066197919072488653884682371286),(1130,138548666589208),(1132,3547423),(1134,1360143716006101034),(1135,307042076661049923723839471650),(1138,24763564070),(1139,21475369016),(1140,19260588070),(1141,23690666015),(1142,68916963040788673358667911),(1143,15200662105623265550384),(1144,8965991420966902775942),(1145,616563056637872164009267445920),(1146,999917328803635350),(1150,157233854013465),(1151,725165861937872960),(1152,8412728728487013384346),(1153,1121523864993988761),(1154,1139547611231568050),(1155,21542199318),(1156,292766964349394966),(1157,851266649557827642),(1158,963850593868234838),(1159,3514721),(1160,2892097),(1162,3481935),(1164,3449143),(1165,86322065752122),(1167,29319845686888028321480733),(1168,1134987379708313724),(1169,9298028310144627245212),(1171,202317387661329),(1172,107214867234971),(1173,14899970243),(1174,3383607),(1176,16913416222),(1177,2398324453952576495638),(1178,1135030263682064480),(1179,1544765462205054998),(1180,1292563883072208918),(1181,16980418780),(1183,2810143),(1184,3247018808625449877526),(1185,3088727),(1186,2547999),(1187,126456253702278),(1188,1292563332980850710),(1190,134156727894231),(1191,3547439),(1192,3247018815225808371782),(1193,1508754259519782934),(1194,64684615295467717686460438),(1195,9150548936445525671993),(1196,1139536064882999490),(1197,9150593984536427307062),(1198,2892119),(1199,9150593972441799458873),(1200,72241730450702581410390176),(1201,16980418748),(1202,15973753047),(1203,12617998475),(1204,133606032556210),(1205,16309330098),(1206,1139516821147631770),(1207,103366643826827),(1208,2892079),(1209,23689822246),(1210,3579082729848245289008),(1211,999917878961684627),(1212,67103315912804819283296390),(1213,122060220686486),(1214,1139547611231699122),(1215,133606502359210),(1216,35738154827814),(1217,184174707933264),(1219,9298262516566905512115),(1220,2941271),(1221,2744607),(1222,1013431976244936864),(1224,138550747488286),(1225,1134992872366907451),(1226,8486340029205837258813),(1227,8929061886975671803965),(1228,1612355193964904486),(1229,292764765326139414),(1230,16309330130),(1231,26390829457430),(1232,1035930179346415643),(1233,16711983288),(1234,842274297670213779),(1235,3481969),(1236,233653200879664),(1239,122059347935315),(1240,1441218405574606903),(1242,103366642786347),(1246,1121502422369714342),(1247,1693488165703065656),(1248,13872496542762679066649),(1249,119307481817234),(1250,226503757889584),(1251,35738154827818),(1252,133051108532248),(1254,1612345298024710199),(1255,1103514963975757970),(1256,9150422813659485626426),(1258,1693419987257720888),(1259,11807055738833969094712),(1260,864757652734271518),(1261,76472970805837486410498242),(1262,59380607754282),(1263,999917328333758611),(1264,136355885498585),(1265,38484987559953),(1267,999920077649698963),(1268,139102986403949),(1269,139102985756733),(1271,23623114840),(1272,14899765402),(1273,1139544860908855483),(1274,138553499009120),(1275,157236001497113),(1276,133605092835482),(1277,3449191),(1278,8412728729038313029826),(1279,68916963067816319242567830),(1280,8412728726839155589314),(1281,564568668182809486354416156822),(1282,7084297404314104045593),(1283,9187505493132019597506),(1284,9298280542513307254996),(1285,1026944424931295426),(1286,13872496542762007986201),(1287,6789194545579405934697),(1288,4612231005115496538168),(1289,136903694680169),(1290,136903694032953),(1291,9187577553475574890696),(1292,1121515066820534441),(1293,122059885076619),(1295,8486326530505945825414),(1296,1035928531555762310),(1297,18438295717155610424459286),(1298,247607957310063223078872473634),(1299,40684010815505),(1300,8597209675625951494338),(1301,1094477526070509718),(1302,1013431976446238880),(1303,74961702850856956909060248),(1304,1013431976446304413),(1305,1094477526070542490),(1306,869298094457823392),(1307,1013431976714641568),(1309,9335169527061367455961),(1310,1121530462131003561),(1311,119311374540934),(1312,193520556769297),(1313,1099011914909311159),(1314,1094496769738989718),(1315,139103120760986),(1316,9150404799260976144438),(1317,1585320401323089945),(1318,139104597319868),(1319,1121530462063894697),(1320,136905573990569),(1321,999917328870744214),(1322,1139540462862344379),(1323,8154384215269987958920),(1324,3247018815222519644182),(1325,122059885224090),(1326,851278746333962378),(1327,1288077324264357913),(1328,1094498968359362743),(1329,8302034753246612430993),(1330,134156727935186),(1331,252231819058208790),(1332,1441220604597829661),(1334,3579060207452397428761),(1335,3579064714900986707990),(1336,869298094524833945),(1337,8412728726838417309849),(1338,436897547735523354),(1339,436897544447148049),(1340,1288061931101593622),(1341,139104194674893),(1342,202317388062785),(1343,23623114844),(1345,436897547735875654),(1346,806175123316138006),(1347,22481723414),(1348,3209985700644520189978),(1349,396364601467592726),(1350,3579064711049407315990),(1351,202317388120161),(1352,3247018808627060531226),(1353,1094477526070411403),(1354,193522167455817),(1355,869295894494970001),(1357,100616656593031),(1358,869297544769020057),(1360,869291496448458889),(1362,8966189604093008986312),(1364,15906660574),(1365,828762948696940713),(1366,8302034751047790174353),(1367,69521425955105635693035714),(1368,15906619595),(1369,4612122915974116999197),(1370,999917878962176135),(1371,1121530462130856089),(1372,37783396438947093528903760),(1373,109413756493959),(1374,1121523865061089449),(1375,1121520017039089872),(1376,1035929081647349928),(1377,1540287703315832914),(1378,1288077325875011610),(1379,1067476821644869837),(1380,2515308503280075497729613917339700),(1381,1612355193965133894),(1382,824256049930616982),(1383,3579082729849721864214),(1384,869295345343209638),(1385,950360688727310483),(1386,71939609680746622754275463),(1387,9187550532427432263849),(1388,1121523865061171383),(1389,1892574),(1390,71939646596776410226426050),(1391,1139547611231781084),(1393,76171514204269011489194167),(1394,139103389196475),(1395,76473745663678469782438082),(1396,128108541313191),(1397,76171514204267914326376615),(1398,5030592245946530158944270576828599),(1399,122060556353741),(1400,9298276039463033012434),(1401,1441218405574606873),(1402,3247018815222519644185),(1403,4464634540575601393744),(1404,53332488618058),(1405,111606940532753),(1406,43985162985498),(1407,53332220182598),(1408,8818566106408933826770),(1409,999914579554689163),(1410,3579060207452397232153),(1411,11437373169657520209951),(1412,1076485120411271378),(1413,4464580488581832212536),(1414,869297544366366874),(1416,76473561164708137047490754),(1417,1504258906900848714),(1418,193528878342224),(1419,1026937276897755330),(1420,1892577),(1421,8523395679382683443335),(1422,175926222970905),(1423,101167352135815),(1424,1121530462130938039),(1425,116560246309013),(1426,9664208945),(1427,238048629981240),(1428,1139532765811146906),(1429,999917878962077719),(1430,22415155274),(1431,911200341774165260861761716313),(1432,544983389170819097),(1433,103674724075314193145274424),(1434,8302034751048126193808),(1435,9335147000266197999803),(1436,869295894427861136),(1437,123709823844512),(1439,86446387447722085613559833),(1440,122060556288027),(1441,76473745632148872733720770),(1442,122060555313227),(1443,1585333595798208599),(1444,869298094457725081),(1446,999917328870269063),(1447,9335169527061367455956),(1449,1117015867252736089),(1450,133606502359242),(1451,1067477921022230682),(1452,123160268374102),(1453,3579082729848245289016),(1455,1094492920508293259),(1456,8966117537701804040345),(1457,122060556165259),(1458,13872496542213326176339),(1459,4464630036426218209367),(1462,22416023632),(1463,12618099930801560543254),(1464,8781690634857973473415),(1465,138555110080632),(1466,1139516821147566234),(1467,999917328870719511),(1470,59380608016472),(1471,8523395679932774531207),(1472,8929066404872709161106),(1473,8191327264457543041159),(1474,133605092442251),(1475,8929224051753341321418),(1476,133056008208589),(1477,138554706690072),(1479,1089973374204067974),(1480,122060555894859),(1481,626472622208469602207538938050),(1482,1094477526137757862),(1483,1585335794821365789),(1484,1135037963149484234),(1486,1121502422705299632),(1487,8781695141208057626792),(1488,8929061901822569136274),(1489,9335119975917305544858),(1490,122060556288083),(1491,9187505488733838868674),(1492,9335115475067665465499),(1493,1071980969685631131),(1494,8523395679932774801543),(1495,869294795520090166),(1496,71939646596776410427867330),(1497,9187505488733100589209),(1498,1121502421899804825),(1499,9298280542512233480376),(1500,1892567),(1501,16911917086),(1502,76472970796831386533118140),(1504,1139540462862344349),(1505,9150679562278284099782),(1506,1089974476467519658),(1507,76473598085223930349969590),(1508,133056746307754),(1509,1139543761531543739),(1510,1121529363223486669),(1511,842273746773524627),(1512,119311374540951),(1513,436897547735523350),(1514,176478126538832),(1515,1288059732078313497),(1516,76473745663674070997852354),(1517,67102135172563114608607318),(1518,8681168446197887243031481388605464),(1519,1094478076094898330),(1521,8966153550553824026792),(1522,1139534415682797776),(1524,1139547610359202005),(1526,486442091975933969),(1527,68916962982239678911193242),(1528,19194372127),(1529,157236001693727),(1530,869298094524833937),(1531,1121502422705299616),(1532,1121530463070388391),(1533,1026942225639629000),(1534,9334921798840191492220),(1535,133603213631627),(1536,8966117537701804040339),(1537,1121529913046376658),(1539,1094477525197996179),(1540,75264561522086766211317954),(1541,1585333595798167632),(1542,1121523315305160857),(1544,53332488495160),(1545,468427693466451985),(1546,1657391190238691376),(1547,8412715216039937900698),(1548,139103321948277),(1550,252231819058208793),(1551,1089988771796639923),(1552,1121523315305357481),(1553,106115490054193),(1554,138554908754137),(1555,968375087236694151),(1556,468427693466714160),(1558,16912810099),(1559,202317119627312),(1560,35738154688534),(1561,24092876892),(1563,1612345298024849446),(1564,103366643630219),(1566,1013428126947156118),(1568,139104597352636),(1570,873792346357121158),(1571,1094505566838538410),(1572,193520556802065),(1573,102266796220470),(1574,4464548965583463874585),(1575,21542338602),(1577,8412728729037172129949),(1579,12215189558),(1581,103366643761309),(1582,133605831155925),(1583,133606166700245),(1584,122060556288147),(1585,396364600662286361),(1586,6510280778),(1588,1094478076094660755),(1589,684613670324084766),(1590,73450582312183234219262006),(1591,226505905635416),(1592,67707852753721205614714937),(1593,76472970805837486276231322),(1595,5111783788315420777692592915284168),(1596,1035953270970310824),(1598,4827785482278861670450123736801302),(1599,29058531370),(1602,873796744135131270),(1603,8966135548799832473746),(1604,8486502191235264069766),(1605,8486502191231237513350),(1606,133605831139506),(1607,16616688737389691836617105506075492358),(1608,8966135551548611543186),(1609,8781690634857772138630),(1610,166033168457776),(1611,1139516821147631786),(1612,8781690629910171271334),(1613,69823878766432928203858114),(1614,73148498426729117535846534),(1615,102264245534769),(1616,15369437304),(1617,1049460773398061206),(1619,75264635255000071962632344),(1620,134706416558269),(1621,1017935575335125146),(1622,869295345208991904),(1623,4362567722),(1624,202324166148144),(1625,202326046023728),(1626,599230082293228958457462407307),(1628,1089992620221554834),(1630,626471110534659216713761439898),(1631,166037463367722),(1632,10588822942266880737311),(1635,202317119225873),(1636,183625354764368),(1637,1035951071812124711),(1638,123154966773841),(1639,15101173914),(1642,138554438860970),(1643,391843407372533791),(1644,463919145969508377),(1646,22415155270),(1648,1139516821147066461),(1649,12483625018),(1650,1589827849979445286),(1651,126449676247070),(1652,1376286),(1653,1657403834689257502),(1654,12886278208),(1655,1135043461848514738),(1656,999910180568653971),(1657,8781690634858845749382),(1658,1094505566838505638),(1659,1035945574924869696),(1660,1094505566905884838),(1664,73450730043779953600913542),(1665,1121521664494346375),(1666,127558852591782),(1667,122113314242275255613931549),(1668,1139547611231781052),(1670,1121502421899878560),(1672,4464598507927002882065),(1673,67103352950441142543122578),(1674,9298023807093816131738),(1675,130307766091985),(1677,122060555919499),(1678,1657391190574424112),(1679,1657391190574424129),(1680,139100771664029),(1681,1139516821147680944),(1682,111232982460284715559034928),(1684,16240828446),(1685,914332989407846546),(1686,9335174003719671251113),(1687,463918595744129072),(1688,9335151504963860447420),(1689,999920077649698973),(1690,133606166700233),(1691,134704335896755),(1694,233653200617489),(1695,8302034753247350792336),(1696,70428415494743934782554306),(1697,8929233021562488823895),(1698,1089973376754573478),(1699,15503081502),(1700,9187478466036227449016),(1701,8560298174177856389209),(1702,1121522216330772632),(1703,8412728714191080497306),(1704,564568668182809485254904529056),(1705,68917073707745065244696744),(1706,53332219781146),(1707,8412728729038313152706),(1708,1008925627905581208),(1709,106114214731921),(1710,1134986279256858705),(1712,616567892451844588970341572791),(1713,138552827920470),(1714,8929260061856313442471),(1715,1135033558256771143),(1716,101167351849095),(1717,183625354846295),(1718,869283245211238416),(1719,106113677271070),(1720,1135043460975263849),(1721,8929061902373466022057),(1722,1098979471195430942),(1723,1117025763930816617),(1724,16644374648),(1725,9039449585004812304440),(1726,9039904513996642492566),(1727,819740354534367366),(1728,123709823729818),(1729,130302598029450),(1730,846779546229465235),(1731,968375087236792473),(1732,9298276039463032807607),(1733,8966153550553824026801),(1735,1859752),(1736,103366643826731),(1737,8412589088309450457222),(1738,138554908754131),(1739,133050571571281),(1740,9150548930945954291766),(1741,1693419988130259000),(1743,1094496769738989703),(1744,123615100178952994481725446),(1745,999920077112828061),(1746,869295893890867230),(1747,1026923530787553437),(1748,1026926829926490257),(1749,1094478076094898346),(1750,1094477526137757831),(1751,1026921882392518791),(1752,9335169510015715664027),(1755,1139547609755197624),(1756,28790497368),(1757,136903225057464),(1758,75263934283242612441890950),(1759,9187491977930661314694),(1761,9664077854),(1762,968375087236792467),(1763,1040456870597681302),(1765,1139544861982597307),(1766,15369650290),(1767,138553498427488),(1768,133056342835259),(1769,133056343523430),(1770,133053390700598),(1771,963853886832238615),(1772,9335061429120404750480),(1773,15033761888),(1774,963872585039691799),(1775,963870386016215063),(1776,8486186851288941322263),(1778,15436415078),(1779,16241721458),(1780,463901001410404374),(1781,1117019163639873575),(1782,1094500068206264470),(1783,133605092892873),(1784,53332488216598),(1786,183625354764362),(1787,11437373169657520111647),(1788,125356876300442),(1789,931039112868091513011654033446),(1792,21542199322),(1793,21475369020),(1794,1441187618913443865),(1798,138554707279968),(1800,292764764185214993),(1801,1008928918520389655),(1802,139104597016733),(1803,9298023807094353002650),(1804,16711983320),(1806,9150688561780017922200),(1807,122408351372412926619615298),(1808,123315045737123898500644930),(1809,71939646596776410226499778),(1812,1094496770007195795),(1813,123617129618052973334986786),(1815,1445724206372880432),(1817,134156727500947),(1818,1135040160696189098),(1819,1121530462734844057),(1821,564568668182714883271296229521),(1822,202317119365137),(1823,963876435545759830),(1825,117570471175457090184601610),(1830,76473561128677689418907842),(1834,1860019085119840278),(1836,238050106335263),(1837,133055268962363),(1838,133055269781590),(1839,123709823795354),(1841,1139547611231649980),(1844,157234122448925),(1845,544992186270679065),(1846,11289970354952994185234),(1849,166033168457770),(1851,139100838912168),(1852,8412728729038312980633),(1853,1139547611231740086),(1854,130857454854339),(1859,23092294574102),(1860,94010794565654),(1861,94018377924639),(1862,6899911046516069056543),(1863,76169410888060814953275414),(1864,1099011912292032595),(1870,36573585126071831024336951),(1871,136355683213432),(1874,391843407372566559),(1875,9335115473417257050290),(1879,6789090952341407989849),(1880,1612345298024849463),(1881,436899743470403606),(1882,65288783422201560281809041),(1884,20267409450),(1885,53332153016342),(1886,1121529912039489715),(1889,9150404794861318774800),(1892,1067474072060125338),(1893,139104865443997),(1897,1135040156803350662),(1900,76471494503290158774157360),(1901,1139514066327838776),(1902,35737886253078),(1919,2515266397298923036788905084207132),(1927,123314123386407213708361757),(1929,183632468435031),(1930,35738154688538)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575561 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fa0dcc1b90ecd 0x1d740dc84470cce 0x290c2ec88748373 0xbb43f98d8f0a0e) (w 0x17646f34025804a 0x1fcc6c78d890c8b 0x9414b87490ccf 0x89c0b68d0c804b)) (q (w 0x52c24784988f3f 0x2b8c6868d37047a 0x7440d881cb0ba2 0x44c062826d04d6) (w 0xb8c149816102c6 0x20fc6e1859c907f 0x1bac36f88d90e82 0x1e7c22a829313de))) (q (q (w 0x2db424c459d804a 0x1c123cfc3c1122a 0x19240b18769088e 0x5040628d370f3e) (w 0x343413682690296 0x2c8456c81d703a2 0x134c002859d087a 0x9422a82e30526)) (q (w 0x16760b6830e8297 0x52c3e94705844e 0x8220a5c4d3000a 0x9b40d0879f856e) (w 0x58c0b080c51bba 0x52c375894f11b2 0x115417184d3000a 0xfac26880250526)))) (q (q (q (w 0x2b8a0a5c45505c6 0xa4c0e581d7172a 0x18ae3158860907f 0x31409d8aeb04d9) (w 0x44c74681630476 0x27bc37588d902c2 0xbbc0508293033a 0x115426980250296)) (q (w 0x6e4475826c90a3 0x13444288d4b03a2 0xbbc0508293000a 0x115426980250296) (w 0x6e626980050fa6 0x8ec42e89f70f05 0x18ac14985d91d1a 0x23640b0811309a2))) (q (q (w 0xbbc05081b90dd6 0x1422a80250296 0x111c3c0402589a6 0x6e633588348297) (w 0x1ec422ac4470239 0x1407c80250ee6 0x3e4012868f09a6 0x9ac0db80e8804b)) (q (w 0x2f4a07ccac104d2 0xba45fa466b8782 0x363c39a897c8d1f 0x317429a84788fa7) (w 0x3e2428c8cb0cb2 0xa5c4d1823b002e 0x23062a58a6081f3 0x3a439c80ad180e))))) (q (q (q (q (w 0x182413581b31193 0x233611d8b951b5a 0xdc423c8d8f18b9 0x2b6a46bc8cb0cb2) (w 0x39da46dc2f3004a 0x36a456048e185ca 0x2b046d4822a91c7 0xb944b18297173a)) (q (w 0xb944b18c7891d7 0x23e6056849a91ef 0x9ac0d880e90e72 0x13d247dc29315a2) (w 0xfd407449138ca6 0x2b4413585990362 0x2ca460f49178526 0x4a425d8d33058a))) (q (q (w 0xfbc4ce8734923b 0x10ec01b8c88924b 0x1274759492f84da 0x24f624d84930226) (w 0x124a4a5cc5d15e1 0x16542a485b90822 0x2c2462e441199de 0x4bc1a3847d096a)) (q (w 0x37b421d84351912 0x8a456d841104c6 0x25f61f7899d0c12 0x2b6c56089251ac5) (w 0x2496179802508aa 0x358c14b84d312f9 0x3b41798025124a 0x152447d492588aa)))) (q (q (q (w 0x1ca426e48fb922e 0x126c2498113093a 0x25f622a8d62922f 0x394071848f1279) (w 0xfbc56d892f018a 0x944c7c293130b 0x2496492897d05e6 0x11f24bec7350c45)) (q (w 0x263c46649ab8662 0x8ec3118adb17c6 0xbcc0128925131f 0x176c30d492581da) (w 0x19143f949ad8ae6 0x26ce14b8ae28c8b 0x26de40f85db1111 0x1ce45d080371939))) (q (q (w 0x26ee49280949373 0x31e24e5c2cd02a9 0x35c18449d39346 0x1bac171894f01af) (w 0xf0459c84df02fa 0x249432249e589a6 0xcb41b88bb693db 0x287614b8ae30a72)) (q (w 0x28e6655848f1c69 0x28e2535c0c50cd5 0x8e418482bb057a 0x9b413581b10396) (w 0xa4c179802514d6 0x26ec4f688db09ea 0x17644304a39924a 0x24545b684969503)))))) (q (q (q (q (q (w 0x127437386491236 0xf041558df102c6 0x2a6674f861a8dcf 0x2d4c06280e50dcd) (w 0x10f42698c211b8e 0x1252373c293033a 0x26f465482bd0812 0x174c57583090b6e)) (q (w 0x10f41798025107e 0x15622dbc293033a 0x16dc54c4a9f83d2 0x28e422989ed0dce) (w 0xbcc01289251376 0x3451045b781da 0xfbc49746e78e6a 0x67c0068d92924b))) (q (q (w 0x1a464249bb8026 0x24ac560893d092a 0x394062898507de 0xba418b4985893a) (w 0x72c26f83090e52 0x9449286790782 0x16dc22a826d05e6 0x11f24f6ca6b11b6)) (q (w 0x28e621a843b06ca 0x217a54cc5ab17f1 0x1b9a551c85b1cd6 0x29ac4cec3ef133a) (w 0x9c414b8aa30526 0x27b622a88db13da 0x2d4c4c2c9851be1 0xbcc01284d30cb2)))) (q (q (q (w 0x35e2551c0c5087a 0x2a8e55182970526 0x134c32c892516a5 0x26745a94aa7887a) (w 0x134c55382970526 0x27b422988db1546 0x16dc07682f3004a 0x24bc39c8244933b)) (q (w 0x9453589ed84d6 0x1b846f34aa385e6 0x2a8c587c29315c3 0x2c1224b3d9cba) (w 0x35140e881bb1582 0x1774442424595b2 0x9125a8c5731697 0x10f42298b51052e))) (q (q (w 0x267422a80ed167a 0x35f42da499d91b6 0x36b40c74b3d93c2 0x178c18f87390526) (w 0x19c4b1854b14c2 0xb946d5823b058a 0x6840e589e48a97 0x2796135826d1b52)) (q (w 0x2792471c22711c5 0xb944b18d2314d6 0x2794149834893cb 0x31e21a4c2e512c6) (w 0xa5c5ce8ad903ae 0x2d8a5a8c2e512c6 0x37c43818b5d893a 0x2d4c06280e501c6))))) (q (q (q (q (w 0x72c39a4b6989a6 0x258c691826b04da 0xa4c3734b6b85ca 0x114c5a88b6916d6) (w 0x9446d8349087a 0xb944b180ed05e6 0xfac1a4c5b7133a 0x1ef42a98b7c8b6f)) (q (w 0x35d421e83710f6a 0xa5c2d588cb0cb2 0x1ebc46d8d290f7e 0xae22a9c5b70692) (w 0x15dc089850f0402 0x126c27782cd045e 0x16543108899134e 0x1b9424785910bfe))) (q (q (w 0x3942cd86eb0dbe 0x2bdc26f855b01c6 0xfbc1e08b7d125e 0x114c3d7810119d2) (w 0xbcc01285b70a4e 0x154c3e188db0f7e 0x9c473542018692 0x1efc2a987c30402)) (q (w 0x1ebc694834911b6 0x2b462242018692 0x28416282c304d6 0xae63da823b1b5a) (w 0x80426985539262 0x16de1a480ff0692 0x89c5d3891d02f9 0x1ef447b8ae516a2)))) (q (q (q (w 0xb941858d230f6a 0xae626982b909ea 0xf0426f85810dbd 0x304c47187468b03) (w 0x9415c87c30a4e 0x348c10587bd05e6 0x1efc07682010b6e 0x1f0a15cc34911b6)) (q (w 0xae421e845316a2 0x16dc100834911b6 0x1e1a07fc34901fe 0x3fc100c7710bb6) (w 0x5c0c689bc8573 0x67c39a800d0693 0x10b451f45b78026 0xc5c3f1442d806a))) (q (q (w 0x23de4d185b68c43 0x24c60e58a6b04d9 0x26760b488f7176a 0x6840cbc197040d) (w 0x253c46c826d02c2 0x137c33586eb018a 0x26761e0899d147f 0x5a447b81d71769)) (q (w 0x274e46d89d291ef 0x2d460eb82ef1739 0x10f456c88f713a6 0x16da47bc2b9133a) (w 0x8040b98bb5044e 0x16de07f89a311ee 0x149c1e7821b0aed 0xdc05b8c9c91ef))))))) (q (q (q (q (q (q (w 0x361c21c843504da 0x24c4187499d81c2 0x190444149319672 0x24c2320c5db1112) (w 0x1b2498c2b902d2 0xcdc1bf83a70a82 0x5340a3835106ea 0x4440708c85017e)) (q (w 0x7541368269029e 0x67454d81d70396 0x2ce418783d90102 0x10f40b4860914e2) (w 0xbcc01284d31262 0x16dc11488db0572 0x1b41e08a3e80db 0x216c38c88f6829b))) (q (q (w 0x6ec6cf83bf0eae 0x26dc22287df04da 0x10f446d82f3004a 0x1f5c22289b6829f) (w 0xbbc18481cb04da 0x1b42db82b9029e 0x1d22036c095029a 0xae40b9830f044e)) (q (w 0x35946a2406d80da 0x1b41f5414d9582 0x1b414a820080db 0x82c102406d81fe) (w 0x124a0a7c2e90612 0x72c568853f1a6e 0x12ec11586010c06 0xc2417980250c12)))) (q (q (q (w 0xae603682e90d1e 0xae41a8c2930a51 0x1b407f82e91692 0x196421e83568573) (w 0xae407f876900da 0x2a9c0628984874f 0x134c56d835716a6 0x1da403682f3004a)) (q (w 0x1c841d380ff0572 0x3fc1a880ff0ee2 0x2a640108bb486af 0x8614a86590c6a) (w 0x1f4a1d3c0e11249 0xa5446580210a66 0x217c21e888a8043 0xebc66484df0672))) (q (q (w 0x192444e89150dbe 0x2b6c44083c102c2 0x8440f87a50232 0xd5c14a82b91942) (w 0xefe03682f3004a 0x1e7a2dbc4451305 0x137c3758729129e 0x31413681a10782)) (q (w 0x236c1ab82950cd6 0x19244d385608d1f 0xf04394816114fe 0xc5c41b885710b6) (w 0x1a3c225844f088a 0x236c1df82b90bc2 0xa541d3431780da 0x16de2db8cc8874f))))) (q (q (q (q (w 0xc5c40d88130782 0xd5c1798025074e 0x1f218bc8db077e 0x21fa1dfc30f0396) (w 0x35ac40d468f9ad6 0x582347c68f0bba 0x6841df8173032e 0x58c062826b04da)) (q (w 0x65e14a894f11b2 0x65c361868f1cb9 0xae41ab831711b6 0x267421e8aa2832f) (w 0xbcc0128197077f 0x236c1ab8317052a 0x1c865a5881e832f 0x236c1ab8295077d))) (q (q (w 0xefe1798025062e 0x217408c8445087d 0x1a3a21fc5dd0f46 0x204c1e084451306) (w 0x236c15c83bf087e 0x1eda0cbc317032e 0xae63e18445074e 0x8415c83a70201)) (q (w 0xd5c03682f3004a 0x103c0cb88db0f7a 0x263c4e4406d832e 0x3fc17980250f0e) (w 0x2ffc381410180da 0x74418780fd15b2 0x2f8c6c589a504d6 0x236c11d8b951b5a)))) (q (q (q (w 0x65e0368101052a 0x174c4e789870929 0x9b415e80fd01c2 0x2bac184830f137a) (w 0x268c4d28a1d107e 0x1b414a82f3004a 0x236c080819716e6 0x2d8c65c8a1a832f)) (q (w 0x1f7c222866a8573 0x8ec1358317818a 0x40414a8a9d032e 0xe9e322835780da) (w 0x155c1dfccab0ac9 0xc2415d82bd087f 0xc5c135826d0396 0x65c1798025091e))) (q (q (w 0x236c1ab84f5153a 0x2a6c0368295134a 0x2a5a080c101074e 0x8ac691419782e6) (w 0x2b6421e89e4862f 0x18f21abc06d0202 0x58c0d58057013e 0x2364103814f02c2)) (q (w 0x1e1447b871b129e 0x75c46d878106ae 0x5f43a18131062e 0x3fc269876b0eea) (w 0xc2c691820b0556 0x53e036810105ca 0x6ae03683170201 0x245a18bc4891791)))))) (q (q (q (q (q (w 0x14fc5ba83c11b62 0x3f456c85b30a82 0x18245b5826901c2 0x2e540eb82e50616) (w 0x940a78adb0396 0x1b469181ab05e6 0x44c3ca414f8202 0x325c16281ab83c2)) (q (w 0x348c105814f1b52 0x40403682e512c6 0x53c14a8350829f 0xa542a9414f81fe) (w 0x134c03680ff0ed2 0x5cc6d24351829e 0x3f45b54357852a 0xa54172830b15b2))) (q (q (w 0x12840708b6a874f 0x75c1d387c30a4e 0x348c46d87bf19d2 0x1da414a835706a2) (w 0x1b607f806d029e 0x3fe3b884471025 0x53e3b384470f31 0x367c51c8b0118b9)) (q (w 0x13446cf435187de 0xe9e2668e1286af 0x1a9a250c567188d 0xb9c671455384a6) (w 0x1a9e2b38aa48d1f 0xf9a3cfc0af1b09 0x4415c43e7853e 0x1c1e27d87068573)))) (q (q (q (w 0x28923ebc4051669 0x59c71d47df8312 0x51614d814491b7 0x2fba03cc29b00f1) (w 0xb9c48e491793e2 0x122624482c6923b 0x7fa492c9a315d5 0xae404a41ff899a)) (q (w 0x24c62b18ba88573 0x1c0a4c2c3c30759 0x6e3b6801b1a22 0xdd24c7c4090bf9) (w 0x14f456f499d8672 0x16ac46b814310a2 0x274e1138cac91af 0xd461f783511911))) (q (q (w 0xa4c1808c410dcd 0x2d32373cb3d13da 0xa3c1e649e587de 0x15c42bb85a50b46) (w 0x2052147c5bf0b8a 0x1b470643cd8bba 0x1e1c6b38c628b4b 0x27b62ec8adb0f8a)) (q (w 0x269c56d8d77051d 0x58c3238649115e 0x1fa43c1821b0192 0x1f0442488870ec2) (w 0xa3e5b9821d13da 0xa3c10e84491715 0x5e40bb828f96e6 0x4a458649ed8b4a))))) (q (q (q (q (w 0x28962ed871f102a 0x28fe31188cd1581 0x176c38f881515b6 0x29c603689ed10da) (w 0x68454bc88d133d 0x1c7c1358269018a 0x21b4538829502e6 0x2b02538c06d0f72)) (q (w 0x2e430488fb0c46 0x28fa47dc7c51322 0x28fe30485670476 0x10846b385db0be6) (w 0x159c0b186470da2 0x28fc6ee4aa38c12 0x2a9606487870bb6 0x176c44484490f0d))) (q (q (w 0x2a945518a3f13a2 0x27b4538817711f6 0x176c51f881291f7 0x5dc4f688fb10c2) (w 0x156c68e48fb94e2 0xb943e18dc30b66 0x22bc60c88c293db 0x2b6c3df89ed0e26)) (q (w 0x1ee40bc87c305ca 0x17743d749ed80da 0x112447d89ed147f 0x1b43dc81770ed2) (w 0x27b63e087b70f86 0x35bc02fc05f198d 0x1ac3df8dc30a4e 0x1f0c0bc874713da)))) (q (q (q (w 0x1ae03687b70f72 0x2dd248ec91d02f9 0x8140b081e10226 0x15c438d894f11b2) (w 0x82c2d988a50ab6 0x1b448e82951a46 0x1dea48ec8fb05ca 0x5cc5a989ed99b2)) (q (w 0x1ac56d8867123a 0x21a41e6806d10aa 0x34fc2da491d80da 0x29c62578a4d13c2) (w 0x24740bc88fb05ca 0x1d842ee874e9547 0x206c5b2841e954f 0x27462ee89d1103e))) (q (q (w 0x269c4e88d77086d 0x191c32488af0da2 0x1dc221bc0c902c6 0x10dc3b149d18bba) (w 0x2a8c56d8e5d154e 0x1ac48e817902ee 0x247656d8866886f 0x21545a98c630ef5)) (q (w 0x1e6c08c8afc9547 0x2a8c0b988ff199a 0x24742a5833f102a 0x1b4179885515b6) (w 0x23ec21b860900d6 0x124c11e8d2a91ff 0x1524551c599092a 0x2bae1ee84af0926)))))))) (q (q (q (q (q (q (q (w 0x2cc4211833f1101 0x58c32386d115d6 0xcfc4f14aeb8192 0x1d0c3c087710232) (w 0x34f2575caeb0ece 0x19242938b018436 0x217c3ab862110b6 0x5dc56d854b15d6)) (q (w 0x182447f817102f2 0x1ae47d806b086e 0x10f435583df0839 0x149444785d50e12) (w 0x15d41b081fd0726 0x1c440458089198e 0x1af43a086310da2 0x333419f8cc90d86))) (q (q (w 0xa5c3ac888d123a 0x21a442a88631076 0x1b403585a50bc2 0x348c11388ea83fb) (w 0x177430488150ace 0xa5c43485a503fa 0x23320fec06d00d6 0x2b04135864b01fa)) (q (w 0xa5c11d8b9515b6 0x1ac0fe886d04b6 0x235c304425b80da 0x268c0fe825b0042) (w 0x139a010c06b052e 0x281c6b083d7130e 0x8e4074800f1712 0x74429a89bd04da)))) (q (q (q (w 0xa5c4d18ae3143a 0x8403585d702f2 0x29520fecadb012a 0xb942578a4d11a6) (w 0x1ac01081fd0c12 0x2e244958b4284b7 0x138c0e58b9d0bee 0x9140a68bf908e2)) (q (w 0xa5c4d1825b1a8a 0x2b6c0fe802100d6 0xa5c46680f883fb 0x91648a8cc881f3) (w 0xf242bb83c50e9d 0x1634292849b06ee 0x333c5038d6115b2 0x8f4074800f025e))) (q (q (w 0x267c0d089bd04da 0x3e40b882971346 0x2a940b18649134e 0x840bc806b0bae) (w 0x176c10d876484b7 0x96c6b14393993e 0x3e40bc83eb0726 0x1ac01085d703fa)) (q (w 0x96e18f859081f3 0x17f42b1853d140e 0x182432c85ab09c6 0xa5c4d181fd01f2) (w 0x11ea010c02100d6 0xf5c035c4ed131a 0x191207cca37145e 0x7f6010828f13a6))))) (q (q (q (q (w 0xa3e27588d1170d 0xa3c4fe85d910a5 0x6741f3847308da 0x27f414743938c8a) (w 0x379c1f3847308da 0x7f41c988751096 0x316a0fec0210b4a 0x29cc276439385c6)) (q (w 0x3400983488793 0x16ec41f819f00fa 0x26ca1a4c2971346 0x26ec6a243df83ae) (w 0xc3c1ef89a30692 0x7f60fe82970042 0x3e221bc3cd10d1 0x35cc18740f9895e))) (q (q (w 0x840fe830b05ca 0x12bc51d84e88c43 0xb943108ae08e13 0x188601081fd0616) (w 0x180228cc5191035 0x10dc25784e913c2 0x1b43108293085e 0x2b8241dc02103fa)) (q (w 0x1884149883b05ca 0x72c4dd462183fa 0x2fdc18782e51a8a 0x7f431082971346) (w 0x8451a41fd8042 0x20ee11d86228c43 0x1d2241fc3c51991 0x1884010830b1076)))) (q (q (q (w 0x2b6c6c5462183fa 0x17e1e2805e90c7 0x1d3c40d88cd8a4e 0x220a46bc813103e) (w 0x21843b28d7100be 0x844e988d70bb6 0x188417f886315b6 0x218c3a4820b03fa)) (q (w 0x17e31081fd05fe 0xc3c41d82930e91 0x17e0fe802100be 0x4c00b818d19e5) (w 0x15aa00bc19f001a 0x215448e88a5199a 0xf5c2c7893085ff 0x3604275892b13b6))) (q (q (w 0x2a6c23984af091e 0x8f417f80f907ce 0xc3c10581cb15a2 0x1b40ce829313a6) (w 0x17c0fe8adb0042 0xbfe25784ea81f3 0x293428385af1aa6 0x1b41868ddb033e)) (q (w 0x3e402f81fd0042 0x1886257893a8ad7 0x17dc39189610aad 0x178c39a878d0b26) (w 0x15ac6c78ddb0c42 0x7f4304806d01f2 0x230a010c02100be 0x64202fcd1d116a)))))) (q (q (q (q (q (w 0x111440a40f98472 0x111443041fd9026 0x3bc2e2456b90da 0x3c445781630116) (w 0x1c6c38988d90c62 0x35dc077c3c5198e 0x3c63c187c10ec2 0x35c43e280ef0ec9)) (q (w 0x3be07885d90f0e 0x2dca078c5d91111 0x38340bc80ef81de 0x1e36105871380da) (w 0x1e3432289d301dd 0x86c09040ef8416 0xc3c3898e0d02f2 0x199a077c06d01de))) (q (q (w 0x1d7a077c0ef0526 0x2ffc0c641218436 0x188c6d68b951b8a 0x84077823b0452) (w 0xc6c1948aec81df 0x188e19c8b2a831b 0x6ec01b8c3d0b49 0xa54070826d0396)) (q (w 0x2840808e0c8377 0x6ec187830902ee 0x3bc14a8d870476 0x72c0a640ef8042) (w 0x3bc04a41019a8a 0x1c6c326892e8377 0x1d3c64f8cc707de 0x1b440a87af02f2)))) (q (q (q (w 0x248c2ed881b0a4e 0xa5607780210376 0x16963b28b010c91 0x21b408c817902c2) (w 0x1e9c491806d0f8a 0x3bc14a8d711042 0x191673487c4852b 0x104404182631405)) (q (w 0x8a440c881507de 0x117c6f784ec8823 0x20c5008aae8c9b 0x176c208466787de) (w 0x8414a84118c12 0xa5607781bb00da 0x16960bc85a50c89 0x21b42d2864d0ccd))) (q (q (w 0x21f46b888210f4e 0x6ec114806d052a 0x289214ac0ef0042 0x1c6a2d2c06d02e2) (w 0x19360628cc71086 0x72c113826d0e9e 0x206c67187af0a4e 0x89c66647138416)) (q (w 0x176c389478d9bb6 0x10422d2c5a5061e 0xa542d2802100da 0x1d92208c0ef0376) (w 0x72c113826d0c9a 0xc3c3e2820b0fe6 0x1696036886d02e2 0x35c42d2829312f9))))) (q (q (q (q (w 0xa540dd841110fa 0x3be56d80ef136e 0x124a0ddc2930ca5 0x4644f1429587de) (w 0x49400d87dc8823 0x16cc2ad8a7102fa 0x38407280e311c6 0x258c105830516d6)) (q (w 0x6e077802105ca 0x348c217c293085d 0x6e07782e50036 0xb9400d842f0615) (w 0x152c304401b81de 0x40200dc0ef0036 0x2c3c1844305860a 0xc2a182c01b060a))) (q (q (w 0xc1600d8305161e 0x86c273871b1965 0x1f5c214872b169e 0x123c24b84930226) (w 0x10dc0bc8aa7095e 0x53407280e30342 0x1b418086e71a8a 0x3bc182801b0042)) (q (w 0x2c3c080830e829b 0x2a8a080c01b029a 0x2aac560414d895e 0x5361f7814c860b) (w 0x58c324878d1351 0x22941f7892f018a 0x82c010806d0f72 0x29342c5814c885f)))) (q (q (q (w 0xc24182842f02e2 0x40400d802101de 0x141439a8592860b 0x532217c5ff1b1e) (w 0xa4c6ed81711b1e 0x6c010806d060a 0x24a182c0ef0202 0x18402e8def009a)) (q (w 0x1f7424789f913b6 0x38407280e302fa 0x20f46ed83ef125e 0x2c240a6404d90ca) (w 0x182402ec3ef095e 0xba41818301009a 0x6c010806d060a 0x582026c0ef0202))) (q (q (w 0x229408c85770c86 0x20543dc879b0f1a 0xc2c174805d0416 0x404187860900da) (w 0x6c01080ef009a 0x53602e802080c3 0x13ac115819f07a1 0x16bc6ed814d098a)) (q (w 0x1b4186842f0a0e 0x13403082930c12 0x136077801b0202 0x134174805d1bb5) (w 0x40430480610526 0x6c077806d0042 0x35e42228dda8037 0x177440d40218cf2))))))) (q (q (q (q (q (q (w 0x1762ee881e809b 0x1c842228e5b03f9 0x7f440f4061886e 0x406257849281df) (w 0x371200dcadb0035 0xc7c0c6414d8472 0xe0449e418d864a 0x103451c41fd87de)) (q (w 0x300411e80e30b2a 0x38c4bb430387e6 0x10be1468840860b 0x152e36e87d10eda) (w 0x6c2698b530572 0x17646f887c08b4b 0x136c37588d90c56 0x31405889e7093a))) (q (q (w 0x190e6dc86728c57 0x18ac13381a10412 0x8e409582cb03c2 0x16962698b530b4a) (w 0x22bc47384570b89 0x137c37586e30d46 0x2542d282710782 0x115e2698b530036)) (q (w 0x169611d8a1f1455 0x115e22b86091192 0x6c052869513dd 0x115e2698b5308ae) (w 0xe040f483bf1791 0x28821dfc4f5025a 0x152a315c23901c6 0x272430d464d877e)))) (q (q (q (w 0x6c315864d08a6 0x2ffc2a5464d88ae 0x114c5ff876c8ca7 0x134c32683030ca6) (w 0x3132326c4570036 0x1ebc3b487b11326 0x124c49e8127093a 0xd441c080c513f2)) (q (w 0x1b6c1f783030a96 0x115c04a801b09a6 0xc0e32689ad0c9a 0xd464d28947179d) (w 0xd421dfc3bf1da5 0xc0c1df835181b2 0x115e1668628877f 0x17944ba4629858a))) (q (q (w 0x64c6c4464d8bce 0xc0c1df835117fe 0x3222329c095077f 0x17a44ba469587de) (w 0x193440d805f0bd6 0x1904052405f8bb6 0x208400d80e10c83 0x1a5400d86408dcf)) (q (w 0x86402f88210dce 0xc0c329801b0372 0x2d84052405f877e 0x194c02f843d088a) (w 0x17e00d8303077e 0x6e611c8a1f179d 0x2a4c181c3811969 0x1ec45ae8df0877f))))) (q (q (q (q (w 0x209a320c7d1018a 0x1ec432080e308aa 0x2e8c5e446418ee6 0x16940f48b630702) (w 0x1f4409686410fa2 0x18ac2c088268ca7 0x169441886530d2b 0x114c41785270c82)) (q (w 0x4b41df46418ee6 0xefe07080d90fa2 0x2df41bb855b1791 0x149c3e881e918ca) (w 0x16944188695105e 0xefe4178527077e 0x13741c881350951 0x18c448781610112))) (q (q (w 0x23dc38d871911b2 0x208c4488751079e 0xa6475a43919056 0x18c0b387528ca7) (w 0xfa400982990092 0x38421a87d10722 0x112c227882706a2 0x1ec41df843d088a)) (q (w 0x1904417882d0bc2 0x58a031c05f0036 0x8641e088ef113a 0xa341c8c76906a3) (w 0x1efa1dfc0c51082 0x18121dfc3bf06a2 0x2d744ba46418ab6 0xb3461c46958432)))) (q (q (q (w 0x18a234ac0630d2a 0x6c34a854b0472 0x152a314c0630432 0x6c314812d0256) (w 0x31422983908a97 0x18a616689c48723 0xf041d7874111dd 0x2d4c21c83390432)) (q (w 0x152c1c8843d09a6 0xb344e3454b80c6 0x1b9e16582c503c2 0x2a4c181c0110605) (w 0xb1411c818e8e27 0x27c422b8719858e 0x115e03182190d2a 0xffc3574695825a))) (q (q (w 0x1b7c4618d0709b6 0xf1c1e588af0d32 0x57c5468647113a 0x2f6c2c086ee8797) (w 0x149c1e580c50b4a 0x60c18886cd0de2 0x4ac09486dd0d2e 0x18c22b81130d2a)) (q (w 0x3841a887b68307 0x194c0c04311818a 0x2f22014c2990052 0xa400985050702) (w 0xc0c21a83e91646 0x16940f482cb1a42 0x17c269801b0622 0x111421e854b00c6)))))) (q (q (q (q (q (w 0x3842e040298306 0x99c45e8cbe8303 0x178c17d82990d32 0xb2c42c82cd03c2) (w 0x6411c862b0e32 0x864014818117b6 0x60c222854b00c6 0x6040958bda8053)) (q (w 0x60c2228029025a 0x22a417d40298a96 0x60e229866a80c7 0x99e06287730f62) (w 0x6c1338391077d 0x12745674267818a 0xc0e24d849707ba 0x38405284450702))) (q (q (w 0xa400d80c504ce 0x8641e08c2884cf 0x46439443118a4e 0x12ec26d87930782) (w 0xe046f68497093a 0x1ec441685dd1062 0xe462ee883086a3 0xd4422280a51bda)) (q (w 0x4121a8c82d101a 0x149c1c08497093a 0x26544ba43bf8432 0x31921e5c49d0976) (w 0xf2c24b845786ee 0xfbc6e845058432 0x10f422280a5086a 0xd441df881b0a0a)))) (q (q (q (w 0xa402f801b04ce 0x1dcc070897684cf 0x10f42228453014a 0x126c1fa883086a3) (w 0xd4463283770bba 0xa400d87d1101a 0x37b4570435184ce 0x1db427c819b0302)) (q (w 0x114c052818d060a 0x6c188843d088a 0x3004052418d89a6 0x12541e5843d088a) (w 0x1b742ee887f07ea 0x17c00d818d1036 0xd4410c82670052 0x2945b08772831b))) (q (q (w 0x355421e844508a6 0x44c2ee88310f62 0x10d40524267901a 0x99a1a8c43d088a) (w 0x63400d80290622 0x13e670082fa877f 0x44c1df87bf132a 0xa413381270432)) (q (w 0x1d8a1dfc18d0036 0x314070876903fa 0x10e41f789b88a0b 0x114c0528505086a) (w 0xa41df843d088a 0x115c63043bf8036 0x86418886dd0796 0x2b40c0876c8797))))) (q (q (q (q (w 0x2d41f78b8e8303 0x114c052818106a2 0x99c1df83cb088a 0x6c02f8029031a) (w 0x17e2a486088053 0x60636f87411625 0x12520c6c0e31915 0xcfc44d42678976)) (q (w 0xf0410c891e86a3 0x125c24e84bb0f4a 0x207c2ed83811112 0x1b9a1dfc8330e26) (w 0xefc38182390432 0xf2e014801b1066 0x12741bb818114fd 0x1c841fa84950936))) (q (q (w 0x217c1df87030796 0x60600d80291102 0x1bac1dfc6a31c05 0xb345b1849d14fe) (w 0x2e1439043cb9872 0x37b439043cb8796 0xf2c38180e30c56 0xa441988790302)) (q (w 0x4b438141818036 0xf2e0c080290256 0x86466486c117b9 0x217c1e0833f160a) (w 0x220443b87ed04a6 0x27fc06281fc88af 0xfbc4ed84930656 0x49c3e187a508ae)))) (q (q (q (w 0x20cc427887900d2 0xd4417c41278036 0x9ac13782710342 0x220400d883310be) (w 0x1e9427782d11912 0x2b405a81230b32 0x222409387030166 0xf2c40f87210bb6)) (q (w 0x6c01488330302 0x48e39c8c888053 0x3272093c0b715a5 0x176c2f941818e72) (w 0x129c3c941fd9ace 0x2d42cc4351906a 0x102c55743cb8166 0xe461c8880c88af))) (q (q (w 0x178a282c42f0ed1 0x4a40ac454b83a6 0x16061958e4c82b3 0x1c4439285ef05ed) (w 0xbde37f88990d46 0x1706008812d1969 0x17be18f831b0861 0xe661988399170d)) (q (w 0x22ea1a7c367069d 0x279a1b3c8e70432 0xe04249462b87e2 0x28041ce8a3a8ca7) (w 0x154c08d469588c2 0x154e63b8a168237 0x2e4c50083ef0105 0x1cda34bc4591276))))))))) (q (q (q (q (q (q (q (q (w 0x89449346af8d46 0x222c2f78c9a8de3 0x67415389a28e27 0x1ca671e874c8e33) (w 0x398a3a9c46309d1 0x10c23c6c5ab194e 0x6464347a586c6 0x42200cc321063e)) (q (w 0x1a1c3fb47d78186 0x20bc6f487f68fdb 0xb421c482d8f62 0x176c41a483b8062) (w 0x218e070817a909f 0x31c43bc27b1335 0x1dc43a782251137 0x5c40b5816f101a))) (q (q (w 0x22d61418c7c9153 0x22ee70280c71141 0x37c2464c3d309d9 0x286468648d7818e) (w 0xf4c55648e38542 0x23de1a388ec91d7 0x232247dc0e51705 0x39543a548c982f2)) (q (w 0x13023a5c6eb0dbe 0x169c17e48ff88be 0x247e1138d0c923b 0x331a491c3c50c39) (w 0x101c22b49278e36 0x115e4b88a7e880f 0x58a472c8e5198d 0x18dc34e492f9272)))) (q (q (q (w 0x1d4444888e48c6f 0x24f6063892e9273 0x24f24a3c4ef19c9 0xa0c49749618352) (w 0x74c31a4971818e 0x2f7c0338daa8c6b 0x227e146889e92eb 0x96a4bec2cd1211)) (q (w 0x46c3d6425b8642 0x6a41aa411b9bbe 0x265649f8422931b 0x20124d2c33f0845) (w 0x26a642d87bf0f2e 0x216a494c92913e1 0x26b63db87fd1bd2 0x21fc6cb8a871991))) (q (q (w 0xeba4dcc7c110ba 0x114435846238c46 0x129c46b49c5889a 0x27f61db837a9393) (w 0x9b2501c2e50691 0x1c6c0d088d917e2 0x22a50bccc70cea 0x262c5964a19879e)) (q (w 0x636268818c943b 0x3a212ac25502c5 0x3ca50fc0090022 0x71231bc8e70c6e) (w 0x27c02a81f9003e 0x58c044808b02c2 0x704647401f849a 0x81404f80570046))))) (q (q (q (q (w 0x253c0b18161040e 0x185a02ac24d11b2 0x81404f802300ae 0x22f40b18161040e) (w 0x2c09141c5913a 0x71e0e387068247 0x1a8c17e805505f5 0x1a8c4a782ce80ab)) (q (w 0x185e09d887e83f3 0x379a383c29f1bcd 0x13aa510c1070092 0x34cc04a4a258962) (w 0x28d656c801a945f 0x20c2538c39d1791 0xb341748a5f113e 0x29343c1888510ba))) (q (q (w 0x1034236846b08b2 0x227c6328868913f 0x99c1bb81130f82 0x10f4425887513b6) (w 0x227e2028a2f065a 0x21a41bb843d18c9 0x24546cb83ac945f 0x2a4e06481630c92)) (q (w 0x22bc34c89d71419 0x275e1468647113a 0x5bc0b58a930f05 0x1f0442e8a2f09d6) (w 0x227c43a88d106ee 0x2a4e1be8ba691a3 0x23441be8a01145d 0x252468c84b10ea)))) (q (q (q (w 0x18344734a2f9b46 0x1e0c551c28d0c1b 0x10f4425887508ba 0xbf477f82fa954b) (w 0x22743388699040e 0x8640b087950c92 0x2ab64688da29557 0x6c40380c70cd5)) (q (w 0x28045d3878310d2 0xba4301856308ba 0x1f0421e884b10ea 0x227c4688b87145e) (w 0x21a45528884959f 0x212c43a8a01174e 0x2a942b18bc8954b 0x2e1c567883103d6))) (q (q (w 0x227c4688a2f155a 0xf1c564489f9a36 0x14b432683ff04a2 0x17142e184df09b6) (w 0x1a7435088af121e 0x86414688e70c6e 0xfa4498833684a3 0x25642688493092e)) (q (w 0x21a21e3c8751096 0xffe1d983c109ce 0x1ac430281c50c51 0x15d41ac855b0712) (w 0xffc1d783ad0aee 0x1b0c1fc84050812 0x1fa410c80550e36 0x1e521acc8731092)))))) (q (q (q (q (q (w 0xddc5e481e11682 0xadc2ef43898ab6 0x23640e2820502c2 0x15d438d8711129e) (w 0xeb43f488490712 0xfe61e08afe8713 0xbec53e82cd0c81 0x1bac37286a3134e)) (q (w 0x14b61e0821909be 0x8de2d4867d046d 0x8122d4c2df1c05 0x262c41f46298436) (w 0x8e405682ca8c6f 0x193611c826b0c83 0x108233ec6bb0759 0x166c74848d192ba))) (q (q (w 0x28be14d826a92bb 0x1962552c0251051 0x6dc56a4aad97b2 0x26540b24ac98c0e) (w 0xcfc2908866959f 0x2a22568c6070672 0x24a11ac2350232 0x262c562402b8056)) (q (w 0x12541bb81130756 0xa942f14ad38926 0x1dcc06587f695ab 0x1fb62d387ec95b3) (w 0x2b8e262816f09d1 0x1afa4aaccf712a9 0x31cc575c3770226 0x39f456e4aed8926)))) (q (q (q (w 0x108c5a283b095bb 0x191c32486d1122a 0x2b0257fcbf301aa 0x32420f45c98b92) (w 0x22b452f4b018892 0x22b635188d905f2 0xb6c0e0807511bd 0x81c0448575049a)) (q (w 0x1c442d488e705f6 0x1d04351894f0c62 0x2f442ea40758d86 0xb8c1634b0984da) (w 0x2c4e14f8a9c961f 0x236a455c8ab02c1 0x2c8e42c8839099a 0x1259ac12900dd))) (q (q (w 0x19dc7364b3d9646 0x9240fa82e10c22 0x227404d869905f2 0x58c533899b01d6) (w 0x42413880c5005a 0x1ff43ec88570222 0x209c0df81310556 0x7d63db806f1626)) (q (w 0x9c4608849d1b45 0x3ac0cd810f00ca 0x1bc58988271072 0x1240fa80bd167a) (w 0x1960b38b2310aa 0xee604c83750771 0x58c0b080cd093d 0x23bc45e8205113a))))) (q (q (q (q (w 0x217c1dc83b30432 0x43c15281d303b6 0x19400e802d0062 0x1f6441c81f5017e) (w 0xaac3fe8859106e 0x2c8c42a81670262 0x1bc58988270092 0x1540ab40318f6e)) (q (w 0x215441b87d910ae 0x1bc58988271646 0x209c10c843d00cb 0x1edc018806f1626) (w 0x55e02a86ea8063 0x19610580650f6d 0x209c47385d512ad 0x15dc138852503eb))) (q (q (w 0x1a8c413821911ce 0x137c37289a70dd6 0xee60378b130766 0x255c05f89cb05f1) (w 0x22541b58bb3066e 0x137c37586a30772 0x25c04783b300f6 0x59c42c883900ca)) (q (w 0x209c0248b2310aa 0xc459a806f1626 0x127446384dc80cb 0x241c17c82cd02aa) (w 0x74c06280970766 0x59c088810904e2 0x209c0248b2310aa 0x1edc59a806f1626)))) (q (q (q (w 0x446032843d0062 0x66c19b83630071 0x734047807700f6 0x1240b380f503a6) (w 0x28a207ac0bd017e 0xd8e04781df00f6 0xd8c0eb890703e9 0x43c06280eb0066)) (q (w 0x59c42c883901ea 0x1edc024806f1626 0x2fc032843d0062 0xdd207ac111017a) (w 0x43c0cd8337006a 0x74c0eb807700f6 0x2f407a80970122 0x19421e8111017e))) (q (q (w 0x59c42c88390062 0x1f5a018c6790092 0x11e2032c32d06d6 0x2ec456b4077800a) (w 0x19e430385331072 0x1203dc4f315b6 0x313c473409782ee 0x146c69140bd8432)) (q (w 0x159c2798679039e 0x3d62668004817f 0x8bc60e81118ef2 0x2b6c05f84f319de) (w 0x1de408d8250817f 0x215c42a800516a6 0x209c266885f106e 0x15e43fe87b7017e))))))) (q (q (q (q (q (q (w 0x2fe0378adb00f6 0x1ff405f82830221 0x1ee56d807b10be 0x1962017c02f0379) (w 0x5e438e40bf9766 0x58408b8e428223 0x20dc3ec87b7135a 0xb6c30881678ffa)) (q (w 0x1de430f80310f32 0x9ec13c82730ce6 0x8641b382071302 0x14243ec8857104e) (w 0x2182018c7fd0352 0x26b41058d231392 0x1edc3cc87790236 0x1c7442a816d02e6))) (q (q (w 0x142403780310222 0xd8401e41118ffa 0x286433a81c9037b 0x81c339862f079e) (w 0x39e41f341c98436 0xe9c0bb8b391202 0x74e42c883910aa 0xb6c0cc827306cd)) (q (w 0x215c41389810442 0x81c45e86990fb2 0x18540e481d30436 0x1f640b381170c4a) (w 0x1f8c04f8113106e 0x6a410386730c3e 0x26b406380d10236 0x142408887570436)))) (q (q (q (w 0x7a0b3c7b70ffa 0x209c1b38981078a 0x46c0b38799153a 0x215c03787b7135a) (w 0x18bc28488370fb2 0x86c10386730c3e 0x1ff40d481110eae 0x216c03d8340803f)) (q (w 0x3abc5204111803e 0x243c12188550152 0x46c33982c502ee 0x18a40ea8113018a) (w 0x7842f1879504aa 0x348c172830b178a 0x1d5c10d811110c2 0x1bc03d87b710b2))) (q (q (w 0x348a088c01f10b6 0x1ec088821d0d02 0x44600f885b00de 0x1ff43bc811b10ed) (w 0x72605b824282cf 0x59a00fc01f0465 0x59e26687b7000a 0x4444138219003e)) (q (w 0x15dc0de808a803f 0x68c7218625078a 0xd9c02b80d1018e 0x1edc3f18e110c52) (w 0x8643fe88370fb2 0x269c34c88bd113a 0x9c4473869f0c5a 0xc2088c757003e))))) (q (q (q (q (w 0x2b6a018c11105e6 0x23aa088c21902ce 0x1f9c260816788e6 0xc4088885a837b) (w 0x1ec0f08bc48063 0x209c17289ad04aa 0x1d5c10d806f0062 0x74e10d88e48223)) (q (w 0x1c3c0fac11b125d 0x1ff403d885b0352 0xc4413801f04e2 0x5e442a422180de) (w 0x82c457830d1382 0x58c12a857f0c8e 0x9c43fe885f183a 0x8845e281e110ba))) (q (q (w 0xc441382e5003e 0x46c088877900de 0x44415085e28223 0x7c1108bc510b2) (w 0x1bc018882705ca 0x209c2f0801f0d1a 0xc63db806f0062 0x1be3fe81f50f6d)) (q (w 0x1ee42d807b0439 0x1ea088ce3f003d 0xc601887fd0352 0x7c138811100de) (w 0x209c018836680df 0x7e00f827100de 0xf3c6248ce10ae9 0x1be2ad8dca8063)))) (q (q (q (w 0x1cca03dc4cd0379 0xbe2088c59b0ab6 0x121c2ca41bd8faa 0xdf46d141f593e6) (w 0x8ce39487f68443 0x2012128ca0b09d1 0x90a13cc80913aa 0xc2a179c3f107de)) (q (w 0x1fd2186c30d0a96 0x1abc37543418bba 0xe9e22f869686c7 0xee62498d2b0929) (w 0xf9e6518ded1411 0x2afa24fc0c9159d 0x228417c44c19416 0x207c13e880c8a37))) (q (q (w 0x80e10c82028a97 0xd2614b8349061d 0x108421183fb07c9 0x19de25780948c4b) (w 0x19dc4878a7f10d1 0x1a0624e8e030d42 0x1a363ca82b1138d 0x1cf234bc53515c1)) (q (w 0x8643468161055e 0x19f633e85748d1b 0x2cb2357c49d11ad 0x57422684a9070e) (w 0x17844398849151a 0x1c760af8649122a 0x23dc3c18b2b0782 0xfa419b8353068e)))))) (q (q (q (q (q (w 0x158c098884b10ea 0x227c27488690226 0x1cce25d8da28e53 0x1a4443481711061) (w 0x1e0c06283ff0e3a 0xd4c1a388f70872 0x10244e783370e52 0x207443a892b0262)) (q (w 0x1f042498c61113e 0x158c25d84970226 0xd641fb43ff9792 0xba40a088310e52) (w 0x1f045e483ff0c02 0x124c63086ef092e 0x4321acc1eb0976 0xba441843ff808e))) (q (q (w 0x182429f86910c06 0xd643e0881d0976 0x1c764eb8a5e86b3 0x19f2394ca3107a9) (w 0x24ac4ed83770782 0x156c10588190976 0x12ec4958bbc8eaf 0x18463247d59032)) (q (w 0x246c1bb8437156a 0x103424a89db1462 0x12ec49584090b62 0x12ec3ea86011032) (w 0x206a204c3590bba 0x254419c833f119e 0x397403084370782 0xddc2a1853f14a2)))) (q (q (q (w 0xf7420283e91462 0x206425d8267092e 0x2a9c02080988fab 0x134c3ab8a7707aa) (w 0x1c743b147578662 0x281c5398e5d0e42 0x10f43ab84371402 0x12ec4958491082e)) (q (w 0x246c08983311032 0x42238ec7d5081e 0x29643b180c5008a 0x294472e806115ea) (w 0xf7420283e909d2 0x524207871d0926 0x44c48d81470282 0x242c25d85f70faa))) (q (q (w 0x182084c68f0bc2 0x134c632843d156a 0x24ac40c89db06ee 0x184384843680c3) (w 0x2d0c48d8141131e 0x206425d892b0212 0x263c13340618662 0x102425d810900c2)) (q (w 0x2f22030c3590bba 0x4262b1837d03d6 0x12ec4958061066e 0x1861ac85dd1032) (w 0x1f2c40b85e11555 0x242c0988113081e 0x5061ac85dd0bc2 0xfdc05880ab0219))))) (q (q (q (q (w 0x13c5d982a51206 0x13e29a832d0656 0x2ae70280c7120d 0x10f42388c65086d) (w 0x1d8c05587f5157a 0x20645a78535009e 0x2bca055c32d0bba 0x1c843b1857317aa)) (q (w 0x18449580aa821b 0x1a3c2f0890b059a 0x50424b837704ce 0x103c1ac85dd0976) (w 0x28da055c4bb0c06 0xcb42da414182d6 0x22a43fa414780c2 0x28dc5038abd081e))) (q (q (w 0xcac40c84bb1256 0x86476c42678a6a 0x175413882a1101a 0x10dc1e085350bba) (w 0x17dc0a38ae104ce 0xd642ee80ab00c2 0x14fc19f85188813 0x39745c38b050a86)) (q (w 0xf04204846506ca 0x2b8413384370a6a 0x2ac0a384bb065a 0x1d8c1ac85dd00c2) (w 0xcfc5694409881e 0x206c3fa8e5d081e 0xa946068abd1a92 0xf04204804f1766)))) (q (q (q (w 0x2b8429a8267086e 0xcac40c892b028e 0xd642ee84bb00c2 0x23da133ce15028f) (w 0x104c21b44098656 0x99c166890b0282 0x156c03084bb0bc2 0x99e1ac85dd0156)) (q (w 0x4342cf838b0951 0x203c40b8573189a 0xbe434e88af0bba 0x4363b18721051a) (w 0x2a9c27382251961 0x10dc51b816f08be 0xbe434f89a7021a 0x4c45278721051a))) (q (q (w 0x30c2086c76306a6 0x242c347810d1bba 0x18425d85e1059a 0xd642ee80ab0ab6) (w 0x12ec3008267028e 0x29fa030c40f028e 0xe22055c21902ae 0x21243f480550d86)) (q (w 0x6ac161410d90e6 0xb3478a41478dce 0x86437381470226 0x11b42398b92828f) (w 0x6ae5b78a0c82af 0x99e2bf85850e7d 0x2f435c805b06f5 0xd660e283b1076e)))))))) (q (q (q (q (q (q (w 0xeba1c4c9fd0761 0xbf434c874106b2 0x1cbc6fd43598432 0x26545f9438b8dfe) (w 0xdf45e443b781aa 0x126a236cd8300fe 0x3a2254c4970cfe 0x24d228cc4611c6e)) (q (w 0xdc408f459f80da 0x8ec05d8539065a 0x10ac6de8076823f 0x1426880e88b6b) (w 0x8e4347c4cd0cff 0x12bc6f887dc8dcf 0x17644958853093a 0x31437386cd0dde))) (q (q (w 0x1b9e11c81910476 0xb9c25d812902a9 0x562048c09100fe 0x5fc04682e70976) (w 0x2152046c2270122 0x24643387b913da 0x234048806d0459 0x36ec1958d6903be)) (q (w 0x2ec0068371087a 0x99411d83711a0a 0x268c01a802701ca 0x37419680c104c6) (w 0x32046c2390dce 0x268c04685d50a6a 0x23626686e704c6 0x1e0c42e8d4319b1)))) (q (q (q (w 0x2fa2060c87f0f82 0x29ec0488337087a 0x10f4296415590da 0x256419b8be90b62) (w 0x359c1fc415994f6 0x564377c75d10c2 0x963038155004a 0x920aac6ef10d9)) (q (w 0x23400780c10bb2 0x98c06e89a3099a 0x8ec37380e509ea 0x2364c38142804b) (w 0x148c68285331b1d 0xd41328607004a 0x10142e940258dce 0x30ba060cd9507ee))) (q (q (w 0x11b44d3808f1122 0x5fc4c8815f0c92 0x1b42b3811f03ae 0x18240138d69018a) (w 0x44c69980bb0a4a 0x8e406084950582 0x374072808d0476 0x9e01282630dce)) (q (w 0x125c4e7853f0bf9 0x153424d408d892a 0x50c2fc83f7058e 0xc5a046c08d1b6e) (w 0x1802047c1430bea 0xb04047860311a6 0x9c046c08d057a 0x98c11c823b0c12))))) (q (q (q (q (w 0x1b9c01280e501ba 0x9c11d8e0c804f 0x9c0468608804f 0x37401282630472) (w 0x9e37380e50476 0x236301853f0925 0xaf429a8a0b0929 0xc2403e89b30182)) (q (w 0x268c07285bb1a46 0x9c11c8263001e 0x1f611d86e7004a 0x8ec1ef8adb023d) (w 0x23e012807d04c6 0x293425789cf0119 0x9411c8609011e 0x1b9c072823b004e))) (q (q (w 0x23ca03ec07d1406 0x23662987eb02de 0x2fa419b8dbb17c9 0x2e244d1800f140e) (w 0x5661ca8a70811f 0x8ec37380e51711 0x2bac2494265804e 0xecc11c80c1092a)) (q (w 0x47c29a855309ce 0x39456d808f0176 0x99450380250476 0x3c13180271346) (w 0x8643d843178dce 0x2e2a03ec07d062e 0x23644c8821d167e 0xecc03e85770e36)))) (q (q (q (w 0x994503855309ce 0x30408f85250a6a 0x8ec56d808f0176 0x39406e800f0472) (w 0x98c01389a3004a 0x2ecc07440258dce 0xb7c3c54027974e 0x20bc44187a10ebe)) (q (w 0x23e2148b0280fb 0x146205dc9670049 0x86441a40c1984a 0x16d404785c0823f) (w 0x9c2058371072e 0x2465485d30ba2 0x2d8a013c9a3002a 0x2ec01380090cfe))) (q (q (w 0x98c11d8239004a 0x8761bf8bc8811f 0x3042e98d951cbd 0x94013808f0012) (w 0xaf411d823904c6 0x11ac0a840278176 0x54628c85d28183 0x175429a821d066d)) (q (w 0x3040a885f71b7e 0xaec04780270026 0x8e411d89a30176 0x9400a800904c6) (w 0x58c4c583b0804b 0x23e1e08ccc804f 0xa6c1368dc71249 0x2ee012823b0e6a)))))) (q (q (q (q (w 0x94060cecb02f9 0xc2c1848b6b1b52 0x258c39a8293000a 0x1f720a8c59f05ca) (w 0x9ac4b7879f00da 0x193210ec151163e 0x28433f82639d12 0x9a40d08b1f043a)) (q (w 0x5460a8826b018a 0x876149806d1bb5 0x11fc2c8415182a2 0x20442ee884a84cb) (w 0xc5e19f83f8857b 0xdfe41086450f4d 0xe5e40d85db1105 0x544214c06d13e9))) (q (q (w 0x72c31a8d4488d7 0x2b7a28cc07908db 0x50c52e858f16ae 0x10ac2d58a1f10a2) (w 0x144de826d1a8a 0x146418482e9028a 0x5442dd8ca105da 0x12f2215c46b052e)) (q (w 0x2fe454c85f71226 0x1e428c83090856 0x32840a882ed08d6 0x1ee2215c2970b76) (w 0x6cc67a446b80da 0x215421080910672 0x191c26886d116a6 0x376c303815f086e)))) (q (q (q (w 0x544215806d08d6 0x3245ac44bd800a 0x464002877b097a 0x8746ed87050f36) (w 0x544036881508d6 0x14940d98ad082a3 0x215450b809118c6 0x1d642688ccd16a6)) (q (w 0x8746ed8151111a 0x11ac002806d0ef6 0xd6c0e341518856 0xd6e0e685e2843b) (w 0x11ae14e84750ba9 0x111c25ec0cb0841 0x2fdc17283488a33 0x1ebc6ee899e8693))) (q (q (w 0xc3c0e58b388a7f 0x14fe64f853e8b3f 0x167c184817105dd 0x9b2149c2930396) (w 0xa5c4de859f804a 0xdc01a8a2a8b6b 0xde1ee8a58806b 0x28cc1ad8d8f12d1)) (q (w 0x29821adc1cd0476 0x1e7c0c78193063e 0x2c446045c19b56 0xd6c13745f98c82) (w 0x1adc23b04d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15034212505),(3,14647012050793696149510),(6,15302197383),(9,15302197387),(11,8781690635959163076776),(12,133603750527158),(13,136354341593271),(15,14362787926),(16,1117015867252867161),(18,1121499123834839191),(19,40686628102166),(20,9150621010532305518689),(21,62871485216815312027091079),(23,126456052375695),(24,911230263721087768529092345873),(26,1094484123408851079),(27,7784922363703475781654),(38,126456320385126),(39,616567287988871729611703394457),(41,626472924513693461712236642456),(42,130869909619371662828126239),(46,136351925076083),(47,15235530955),(48,9335142494465130995850),(49,292766964349485094),(50,517519690847385339275496276104),(53,614086269754220192650973413528),(54,12953509985),(55,1139544859096866925),(56,85837127731351193309552651),(57,16616688715103144019930474951534026758),(58,829450052418466962071649230865),(59,8265145767050157392072),(60,9335174024610325127337),(61,9335079445720152088721),(62,623991300118711864744724389910),(64,1179791),(65,15101214925),(70,616563056637872153013479776401),(71,15033565265),(72,8486511197880870240344),(74,16913416378),(75,122608499826841),(80,1008912432088178718),(82,117660630597718),(83,65289816507427531120648328),(85,30226724573083482984824863),(92,15503171614),(93,9298280534813705691315),(94,4362534954),(95,626472924476817982466171535513),(96,76473708684594986911727760),(107,1360193202955943974),(119,9150593984536695742522),(120,138555109081203),(122,1826969),(123,1612345848116207671),(124,7158178974346951868550),(125,59380138213441),(127,7896044216647773003834),(128,1139534415682748618),(129,2176931994372642414614),(130,57181114957872),(132,1139543760390537354),(134,4908892835956642336226516947828767),(136,931042139757982528364947710013),(141,117659959230487),(142,436897548205285401),(143,138551351017521),(144,126453501706289),(145,8486502191233452130451),(146,103366643654795),(147,116010826260627),(151,102265051635847),(156,16913416251),(157,9298280542513239957673),(158,544999333096521784),(160,8302034753246343700633),(161,75264635291046463315312792),(162,9335174016363987919017),(163,102816283107359),(165,8486186877131357364311),(166,968376736571383955),(167,7895909108658951888924),(168,123160269168823),(169,138550948528144),(170,9298194964223574081660),(171,626472622208469602207874433177),(172,133054934393002),(173,4464359791307088150553),(174,3579082725447916797974),(179,1013431975439179921),(192,73148498539320759702175878),(193,544988883306356758),(198,1035946124077326470),(199,873792345753075846),(200,873796743799586950),(201,124804368777350),(203,869295894494912657),(204,14905419600110310195234),(205,873791246241448070),(207,1597608),(213,7627032798534148470356282938957846),(215,10847144912192706764806),(220,8486344547652093501574),(221,8929264569304701395113),(222,1012731670813146649329471389730),(226,15238852613418789388319),(227,297137347494716231541116469282),(228,133055068422323),(231,1040455773703315625),(233,6979633169),(241,116010960470195),(242,1139544311153205436),(243,1342104577746755594),(245,12483649674),(250,76473561196214090435281051),(252,1950159254032228400),(254,1135033562417520711),(255,626472622208469602206330650777),(256,138550948593688),(257,166030618214438),(270,297137347494756763937762803746),(271,15089887047994768236578),(272,999920077314154653),(276,138555110088899),(280,1121530462734917785),(281,13577668429443907780662),(282,34759827313132582266462237),(283,307044495029234019142147137554),(288,102266796662930),(289,133053122240658),(290,233653133828176),(296,68917073752784910211891360),(298,26391097892886),(300,8966189603542111928454),(301,16376553667),(305,56524071293042587496341526),(306,1099011914909606109),(307,4464630027627306311705),(316,113648177664763678119362614),(320,16913031354),(327,4908907692751887074603436326158496),(328,166039141875754),(329,623989788998465964039470375056),(330,1094496770007425226),(340,9150454358654328242328),(342,55616823422429918951276689),(348,1135040161904246923),(350,16241942714),(359,11807276394876959727664),(361,73450766941771153106346118),(362,7084252354570109820987),(368,2515266397298923014271456770277404),(374,125356675096744),(377,118211661447347),(379,108505704541424129696792624),(383,1139534415682732192),(385,67102836166825372690341910),(386,999917878961954963),(390,1026926830530420896),(392,544992186270941249),(395,56631359111255),(401,93698687838172068329078806),(416,102266796138550),(417,12027736550504451858438),(418,8523422700980447428758),(420,1121502422638190752),(422,117661167575174),(423,128108541304966),(424,9298023790046486437952),(426,247725470114955286),(427,133605160050823),(428,2582841443632629956639),(429,1094477526070411414),(431,1445724206372880413),(433,1589806406549569565),(435,4362534950),(436,1121513967376064598),(445,181424519471114),(447,1288168044376588412),(452,1504383700396720138),(453,130568453148416927244681254),(456,133053793386560),(457,106115422830749),(459,138553901662310),(460,8929291606847666176205),(463,53198639723788536736989320),(467,76473708689116732239569090),(475,391858252256043039),(476,8191345276106266869906),(479,29058670652),(483,76473487332688697566494834),(484,564568668182777957857818312857),(485,133605830647955),(486,123157785501792),(488,8412728724089973784721),(492,15034097808),(493,123709890822174),(495,76171514204247570341306537),(496,12618090908207934595091),(497,157786898563120),(498,1522279351851835410),(499,41875732751783920529489332861731553430),(501,16912957470),(507,1089988771796639890),(508,6510280774),(511,65289410679054060817121415),(513,4464580488031405129753),(515,69521425977623634031214786),(516,8412715214939821908103),(519,16241868830),(520,315284411589566481),(521,59380137992252),(522,8560117965864955469854),(530,1121530463943147702),(532,1135030264353210551),(533,1121519467484422327),(534,14564253847),(535,544992185666773017),(539,133055940870240),(543,9298176948724747813018),(545,113648177664765879021682744),(554,53332152672281),(555,20334780508),(557,136904432885943),(558,8412692696941886718105),(565,1121523865665069209),(566,626472923997013474369519100073),(578,1139547611231699126),(580,995407130697097386),(583,111611772813446),(591,3210102802479893921817),(592,133606166577322),(596,76170591776977940905164954),(602,1026942224498704541),(606,12617969311017995788313),(607,564568668182813981154997411985),(608,75264044999736405299626178),(609,616563056637872157411526312093),(612,7158165463545855164550),(619,36271648796553706417479720),(632,23757471843),(634,16242229475),(635,824242854582894622),(636,292766964349394970),(639,66800826302568819349110920),(642,5608355190593370464286),(650,436899745752383536),(652,12618009843414642122777),(653,2398346976348290105366),(660,11275534360),(662,9335151500558900854849),(663,13282196222757367775272),(667,136355080093896),(668,128108541313192),(669,9150657044280012767398),(671,7896044216650926866470),(677,9150449853946866901047),(681,623997044361362754164160659656),(687,1121502422637977753),(688,61147003124509605997392493151005507650),(690,16913375436),(692,1116992774420832313),(693,9298167937122211668057),(695,22414934033),(697,9150422813660022513722),(701,13208395741161340067878),(704,9335151504965538259138),(718,869295894964707473),(719,9187320823005027131558),(722,8966153550553756647558),(723,1116992773347090489),(724,175930249584669),(729,1139547061408858300),(730,1121502422638190758),(731,544992186270933072),(732,138555110105300),(736,73449180359634182921601158),(740,75264672225071953102651560),(747,1121520015226888345),(751,224308694499386),(753,15302221992),(759,122060287959235),(760,101711335882817),(761,1035930174715650106),(764,8966194082950402990227),(773,14351864145614343323654),(774,53332220059704),(775,14499438098204019736582),(776,14315123789751604543522),(777,2312442300355490579888528234397714),(778,14942159955973048975366),(779,76171514204247569401266278),(780,15089887040847405711394),(781,9298275989428407902297),(782,468418346074177584),(783,3514655),(784,16980418785),(785,12323424959116941590551),(786,103375628089502813068115986),(788,20267221009),(789,999920077985243283),(790,3481873),(791,3514641),(792,3547409),(793,14647165183078376472610),(794,9335174031210347634857),(795,157786831511569),(796,3547417),(797,544992185599787056),(798,163425615864559321056148537350),(799,3416349),(801,20334780504),(805,136903694680231),(806,842274297670353043),(807,14794739135668052885538),(808,2434136757675242939008448914014232),(809,122060556353675),(810,217711624732730),(811,219910647988282),(812,1139547611231617208),(813,3186983),(815,3186987),(816,3219755),(819,601708380740051384366454603970),(820,307043587818360484003345612858),(821,53332219781142),(822,5132066193385084052664026159055017),(824,3481903),(826,57179973746726),(827,133056008265914),(828,14362673238),(829,1819518576525467666),(830,59378997215280),(832,8929219529455304187964),(833,1612380482799722566),(834,105565599457344),(835,1116998270905163831),(836,3547447),(837,1004414329884655786),(838,35738087579674),(839,122605681131654),(840,4362559519),(841,13872496542762075086873),(842,5132048861619960485089967471206594),(843,1121529363760226490),(849,3547457),(850,3187015),(851,1094502268303753416),(852,3252579),(853,14647165200672710262850),(854,3252585),(855,995348847654068249),(856,15052993570294320398402),(857,3285347),(858,3187019),(861,3023183),(863,43985431420954),(864,3514703),(866,3187027),(867,197369250193495),(868,3318099),(870,80273610948638),(871,3383639),(872,3449175),(874,3514711),(876,133605830877331),(877,1949911),(878,1035908187906162790),(880,12483625075),(884,16912375838),(886,136901547188392),(888,202317387800593),(890,23624130657),(891,3023207),(892,2941263),(893,3837386676579871416342),(897,1116972981198831736),(899,1089977225112133746),(901,1121523314298642585),(903,1139516821147689113),(905,601708682971492773926331384012),(906,486432744583659568),(907,1139547057717338269),(908,1121522214183026840),(911,1008906933858443360),(913,136355885326525),(915,4464634536726975152184),(916,67103352941433395009355933),(917,238053931401242),(920,36574286151886779120762950),(921,1139532765072941213),(922,15302287528),(923,1441187618846343197),(924,126457998663827),(925,486432744583692336),(926,19260776508),(928,3383631),(932,16912957608),(933,13023667059206975119382),(937,8302034753247283249305),(941,120960373178443),(942,9298122867041077305433),(945,133053390454808),(950,684627416971264024),(965,292766963208470545),(966,626472924476781960265416843416),(970,26391097892890),(971,391843957598208031),(975,103366643605651),(978,8191327264458147504329),(981,40686628102170),(996,819735405792378934),(998,837749804301860922),(1000,864771402066083904),(1001,1139547611231715496),(1003,534854175943384603354314457224),(1005,14315123807345938333762),(1006,1008886590141939808),(1007,30225580726326077035995175),(1008,157787166998576),(1011,68917073752787108832157841),(1013,1013431975707648145),(1014,1116998272919207993),(1015,1445722007819452472),(1017,16912810108),(1046,8486367065094702366742),(1053,999917878961627271),(1055,183625354764305),(1056,544992185666773048),(1057,29058392086),(1062,157786831249450),(1063,138551350526011),(1064,5132066197314019215469570044534936),(1073,64986847178257875573334160),(1093,133605160050886),(1095,1639378441399271468),(1096,12886081585),(1097,71939609680746622150295702),(1098,1026942225639678146),(1099,13577668408551643340880),(1100,3383655),(1101,292764215570325529),(1102,3383583),(1105,396364600662286358),(1106,1117019166458323040),(1107,9150621011629736509529),(1109,292764765326139418),(1110,1072112597870639041122626953241),(1111,3449209),(1112,3088705),(1113,1445722008624889912),(1114,4827785482278861670450123669446678),(1115,9150593986187708997784),(1116,133606233923782),(1117,2398346975798534291481),(1118,3383599),(1119,4464575989931013767193),(1121,1693419988130259032),(1122,15906201768),(1123,23689682966),(1124,8302034751047320739985),(1125,1139547611231748280),(1126,544992185599524881),(1128,1589819052812451862),(1130,138548666589208),(1131,436899745081057305),(1132,3547423),(1133,68917073752772812697968785),(1134,1360143716006101034),(1135,307042076661049923723839471650),(1136,139101174456488),(1137,1121515067424448672),(1139,21475369016),(1140,19260588070),(1142,68916963040788673358667911),(1144,8965991420966902775942),(1146,999917328803635350),(1148,999914579554394259),(1149,8191327264457543311495),(1150,157233854013465),(1151,76472970819354333613318338),(1152,8412728728487013384346),(1153,1121523864993988761),(1154,1139547611231568050),(1156,292766964349394966),(1158,963850593868234838),(1159,3514721),(1160,2892097),(1162,3481935),(1163,8412715207792929251482),(1164,3449143),(1166,11807033199947460124720),(1167,1121502421430042769),(1168,1134987379708313724),(1169,468410099132923921),(1170,9298280542513172775079),(1171,237501491314705),(1172,122058878435484),(1173,14899970243),(1174,3383607),(1175,252231818252902422),(1176,1139534964297646235),(1177,2398324453952576495638),(1179,1544765462205054998),(1180,864770300272181286),(1181,16980418780),(1182,252231818252902425),(1183,2810143),(1184,3247018808625449877526),(1185,3088727),(1186,2547999),(1187,1589895470011703334),(1188,1292563332980850710),(1189,9298276039463033053394),(1190,134156727894231),(1191,3547439),(1193,1508754259519782934),(1194,69521130699044237569687574),(1196,1139536064882999490),(1197,9150593984536427307062),(1198,1094477526070108243),(1199,9150593972441799458873),(1200,463901551635980313),(1201,16980418748),(1202,15973753047),(1205,16309330098),(1206,1139516821147631770),(1208,544965794031984665),(1209,23689822246),(1210,1094478076094898315),(1211,999917878961684627),(1212,67103315912804819283296390),(1213,122060220686486),(1214,851216066922405910),(1215,133606502359210),(1216,35738154827814),(1217,184174707933264),(1218,183624952004625),(1220,2941271),(1222,463901001544712214),(1224,138550747488286),(1225,1134992872366907451),(1227,8929061886975671803965),(1228,1612355193964904486),(1229,292764765326139414),(1230,8560262142083443261511),(1231,26390829457430),(1232,1035930179346415643),(1233,16711983288),(1234,1540287703248683030),(1235,3481969),(1236,8486466144289054720050),(1237,9150593986187239162008),(1239,122059347935315),(1240,1441218405574606903),(1242,103366642786347),(1243,138555109621880),(1244,8929260077247126978582),(1245,15302197415),(1246,1121502422369714342),(1247,1693488165703065656),(1249,119307481817234),(1250,123314123386405014953541657),(1251,35738154827818),(1254,1612345298024710199),(1255,1103514963975757970),(1256,102264782872600),(1257,869295344739156113),(1259,86749762600709384632279065),(1260,864757652734271518),(1261,76472970805837486410498242),(1262,59380607754282),(1263,999917328333758611),(1264,136355885498585),(1265,38484987559953),(1266,1094496769671291015),(1267,999920077649698963),(1268,139102986403949),(1269,139102985756733),(1271,23623114840),(1272,14899765402),(1273,1139544860908855483),(1274,138553499009120),(1275,157236001497113),(1276,133605092835482),(1277,3449191),(1279,68916963067816319242567830),(1280,8412728726839155589314),(1282,7084297404314104045593),(1283,9187505493132019597506),(1284,9298280542513307254996),(1285,1026944424931295426),(1286,13872496542762007986201),(1287,6789194545579405934697),(1288,4612231005115496538168),(1289,136903694680169),(1290,136903694032953),(1291,55617339679022264665497617),(1293,122059885076619),(1294,19261038666),(1296,599218595505473562796562194546),(1297,18438295717155610424459286),(1298,1013431975908999325),(1299,40684010815505),(1301,1094477526070509718),(1302,1013431976446238880),(1303,1121496924475957398),(1305,1094477526070542490),(1306,1044957173837734071),(1307,1013431976714641568),(1308,614085967522769794793001386134),(1309,9335169527061367455961),(1310,1121530462131003561),(1311,12483190814),(1313,1099011914909311159),(1314,1094496769738989718),(1315,139103120760986),(1316,9150404799260976144438),(1317,1585320401323089945),(1318,139104597319868),(1320,136905573990569),(1321,999917328870744214),(1322,1139540462862344379),(1323,8154384215269987958920),(1324,3247018815222519644182),(1325,122059885224090),(1326,851278746333962378),(1327,1288077324264357913),(1328,1094498968359362743),(1329,8302034753246612430993),(1330,134156727935186),(1331,252231819058208790),(1332,1441220604597829661),(1333,83019638177823),(1334,3579060207452397428761),(1335,3579064714900986707990),(1337,8412728726838417309849),(1338,436897547735523354),(1340,1288061931101593622),(1341,139104194674893),(1342,202317388062785),(1343,23623114844),(1344,138552827338838),(1345,436897547735875654),(1346,806175123316138006),(1347,22481723414),(1348,3209985700644520189978),(1349,396364601467592726),(1350,3579064711049407315990),(1351,202317388120161),(1352,3247018808627060531226),(1353,9187505488733838860482),(1354,193522167455817),(1355,8264789916147328999446),(1356,9335174031210347692199),(1357,100616656593031),(1359,1071980969685639307),(1360,869291496448458889),(1361,544988887131889689),(1362,1008928924963889216),(1363,133053390389264),(1364,15906660574),(1366,76473745663674070863462584),(1367,69521425955105635693035714),(1368,15906619595),(1369,4612122915974116999197),(1370,999917878962176135),(1371,1121530462130856089),(1372,37783396438947093528903760),(1373,109413756493959),(1374,1121523865061089449),(1375,1121520017039089872),(1376,1035929081647349928),(1377,1540287703315832914),(1378,1288077325875011610),(1379,1067476821644869837),(1380,8523413698177427456135),(1381,1612355193965133894),(1382,824256049930616982),(1383,3210102802479893921814),(1386,1121521663957360793),(1387,9187550532427432263849),(1388,7084369463005371957271),(1389,1892574),(1390,8781695141208057888968),(1391,1139547611231781084),(1392,16241868968),(1393,9335065933273478963345),(1394,139103389196475),(1395,76473745663678469782438082),(1396,128108541313191),(1398,5132014197485287252534245905268767),(1399,122060556353741),(1400,9298276039463033012434),(1402,3247018815222519644185),(1403,4464634540575601393744),(1404,53332488618058),(1405,111606940532753),(1406,43985162985498),(1407,8191345208478516305951),(1408,12618117929806504124441),(1410,3579060207452397232153),(1411,11437373169657520209951),(1412,75264192524140601371189414),(1413,4464580488581832212536),(1414,869297544366366874),(1415,869297543829495962),(1416,76473561164708137047490754),(1418,193528878342224),(1419,1026937276897755330),(1420,1892577),(1421,8523395679382683443335),(1422,175926222970905),(1424,1121530462130938039),(1426,9664208945),(1427,238048629981240),(1428,1139532765811146906),(1429,999917878962077719),(1430,22415155274),(1431,911200341774165260861761716313),(1432,544983389170819097),(1433,103674724075314193145274424),(1435,9335147000266197999803),(1437,123709823844512),(1442,122060555313227),(1443,1585333595798208599),(1446,999917328870269063),(1448,623997044029154704558881317020),(1449,1117015867252736089),(1450,133606502359242),(1453,3579082729848245289016),(1455,1094492920508293259),(1457,122060556165259),(1459,4464630036426218209367),(1463,12618099930801560543254),(1464,8781690634857973473415),(1466,1139516821147566234),(1467,999917328870719511),(1470,59380608016472),(1471,8523395679932774531207),(1472,8929066404872709161106),(1475,8929224051753341321418),(1476,133056008208589),(1477,138554706690072),(1480,122060555894859),(1481,626472622208469602207538938050),(1482,1094477526137757862),(1483,1585335794821365789),(1484,1135037963149484234),(1487,8781695141208057626792),(1488,8929061901822569136274),(1490,122060556288083),(1491,9187505488733838868674),(1493,1071980969685631131),(1494,8523395679932774801543),(1495,869294795520090166),(1496,71939646596776410427867330),(1497,9187505488733100589209),(1498,1121502421899804825),(1500,1892567),(1501,16911917086),(1504,1139540462862344349),(1505,9150679562278284099782),(1506,1089974476467519658),(1507,76473598085223930349969590),(1508,133056746307754),(1509,1139543761531543739),(1510,1121529363223486669),(1515,1288059732078313497),(1516,76473745663674070997852354),(1519,1094478076094898330),(1521,8966153550553824026792),(1522,1139534415682797776),(1524,1139547610359202005),(1526,486442091975933969),(1529,157236001693727),(1533,1026942225639629000),(1534,9334921798840191492220),(1535,133603213631627),(1537,1121529913046376658),(1540,75264561522086766211317954),(1541,1585333595798167632),(1544,53332488495160),(1546,1657391190238691376),(1547,8412715216039937900698),(1550,252231819058208793),(1553,106115490054193),(1555,968375087236694151),(1556,468427693466714160),(1558,16912810099),(1561,24092876892),(1563,1612345298024849446),(1572,193520556802065),(1573,102266796220470),(1574,4464548965583463874585),(1577,8412728729037172129949),(1579,12215189558),(1583,133606166700245),(1584,122060556288147),(1585,396364600662286361),(1586,6510280778),(1588,1094478076094660755),(1589,684613670324084766),(1590,73450582312183234219262006),(1591,226505905635416),(1592,67707852753721205614714937),(1593,76472970805837486276231322),(1598,4827785482278861670450123736801302),(1599,29058531370),(1602,873796744135131270),(1603,8966135548799832473746),(1604,8486502191235264069766),(1606,133605831139506),(1608,8966135551548611543186),(1609,8781690634857772138630),(1610,166033168457776),(1611,1139516821147631786),(1612,8781690629910171271334),(1614,73148498426729117535846534),(1615,102264245534769),(1616,15369437304),(1617,1049460773398061206),(1620,134706416558269),(1621,1017935575335125146),(1623,4362567722),(1628,1089992620221554834),(1630,626471110534659216713761439898),(1632,10588822942266880737311),(1635,202317119225873),(1636,183625354764368),(1637,1035951071812124711),(1639,15101173914),(1642,138554438860970),(1643,391843407372533791),(1644,463919145969508377),(1646,22415155270),(1651,126449676247070),(1652,1376286),(1653,1657403834689257502),(1654,12886278208),(1655,1135043461848514738),(1656,999910180568653971),(1658,1094505566838505638),(1659,1035945574924869696),(1660,1094505566905884838),(1664,73450730043779953600913542),(1665,1121521664494346375),(1666,127558852591782),(1668,1139547611231781052),(1673,67103352950441142543122578),(1674,9298023807093816131738),(1675,130307766091985),(1677,122060555919499),(1678,1657391190574424112),(1679,1657391190574424129),(1680,139100771664029),(1681,1139516821147680944),(1682,111232982460284715559034928),(1686,9335174003719671251113),(1687,463918595744129072),(1688,9335151504963860447420),(1689,999920077649698973),(1690,133606166700233),(1691,134704335896755),(1696,70428415494743934782554306),(1697,8929233021562488823895),(1698,1089973376754573478),(1699,15503081502),(1700,9187478466036227449016),(1701,8560298174177856389209),(1702,1121522216330772632),(1703,8412728714191080497306),(1704,564568668182809485254904529056),(1706,53332219781146),(1707,8412728729038313152706),(1708,1008925627905581208),(1709,106114214731921),(1710,1134986279256858705),(1712,616567892451844588970341572791),(1715,1135033558256771143),(1717,183625354846295),(1718,869283245211238416),(1719,106113677271070),(1720,1135043460975263849),(1723,1117025763930816617),(1725,9039449585004812304440),(1727,819740354534367366),(1728,123709823729818),(1731,968375087236792473),(1732,9298276039463032807607),(1735,1859752),(1736,103366643826731),(1738,138554908754131),(1739,133050571571281),(1740,9150548930945954291766),(1741,1693419988130259000),(1744,123615100178952994481725446),(1745,999920077112828061),(1746,869295893890867230),(1747,1026923530787553437),(1749,1094478076094898346),(1750,1094477526137757831),(1751,1026921882392518791),(1756,28790497368),(1757,136903225057464),(1759,9187491977930661314694),(1763,1040456870597681302),(1765,1139544861982597307),(1766,15369650290),(1767,138553498427488),(1769,133056343523430),(1770,133053390700598),(1771,963853886832238615),(1772,9335061429120404750480),(1773,15033761888),(1774,963872585039691799),(1775,963870386016215063),(1776,8486186851288941322263),(1778,15436415078),(1779,16241721458),(1780,463901001410404374),(1781,1117019163639873575),(1782,1094500068206264470),(1783,133605092892873),(1784,53332488216598),(1786,183625354764362),(1787,11437373169657520111647),(1788,125356876300442),(1793,21475369020),(1803,9298023807094353002650),(1804,16711983320),(1806,9150688561780017922200),(1807,122408351372412926619615298),(1808,123315045737123898500644930),(1809,71939646596776410226499778),(1812,1094496770007195795),(1813,123617129618052973334986786),(1815,1445724206372880432),(1817,134156727500947),(1819,1121530462734844057),(1822,202317119365137),(1825,117570471175457090184601610),(1836,238050106335263),(1838,133055269781590),(1839,123709823795354),(1841,1139547611231649980),(1844,157234122448925),(1845,544992186270679065),(1849,166033168457770),(1853,1139547611231740086),(1854,130857454854339),(1859,23092294574102),(1860,94010794565654),(1861,94018377924639),(1863,76169410888060814953275414),(1870,36573585126071831024336951),(1874,391843407372566559),(1875,9335115473417257050290),(1880,1612345298024849463),(1884,20267409450),(1885,53332153016342),(1886,1121529912039489715),(1889,9150404794861318774800),(1892,1067474072060125338),(1893,139104865443997),(1901,1139514066327838776),(1902,35737886253078),(1927,123314123386407213708361757),(1929,183632468435031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575561 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c1e585170b49 0x8ec00585f904de 0x1dcc57a882684df 0x2ecc1ff45178f62) (w 0x14d42e443ff853a 0x17e645988e68b93 0x34c2320c17f0131 0x9a2322c32d0b62)) (q (w 0x1b3c5b7459f8b3e 0xcb41f48c728cff 0x1bbe19f8afe8dcf 0x1c1619b8ba711f5) (w 0x1c260d8829b0b3d 0x15ee46185270af5 0xa3a38ec9c3021d 0x13a417f840d0d2a))) (q (q (w 0x8943f08160851f 0x17064ba85c085ff 0x139a34ac26f0c11 0x2602239c36d08e6) (w 0xa7c1834721964a 0x13441824307844e 0xa562688294860b 0x33e239fc5ab0b21)) (q (w 0x134431547578ace 0xc1e0b983068c57 0x19120c6c00b0319 0xccc2c04645866a) (w 0xe661d083988667 0x1b9a0dcc00b0371 0x17bc5574335866a 0x1b9e73e8bb08b03)))) (q (q (q (w 0x24c22f7c5ef1a81 0xcb420347d586fa 0x1f6673e8e22880f 0x1923f0c4cf1aa1) (w 0x674027406586de 0x55e23a8156809f 0x1ca22e4c5310b91 0xc941ff4729865a)) (q (w 0xbfe1e282fe87ff 0x199a2a9ce190aa5 0x11941f34667899e 0x1f8e4ac8aec87cf) (w 0x9b428f842d1579 0x10b629981b30536 0xa228fc3290c89 0xc9c19946458b76))) (q (q (w 0xcce1978408864f 0x101a19ac4d10669 0xc9402744078652 0x10262688712809f) (w 0x48a1d3c461074d 0xcc4394412381c6 0xffe06e83fe8e27 0xd5a1f3c60707cd)) (q (w 0x85c27c472988c6 0x1ff6234835689f3 0x3241bc43d13dd 0xcfc1db4859853e) (w 0x2236391859490ef 0x92c200809d046d 0xa0c34980f304ba 0x1a2431c84490196))))) (q (q (q (q (w 0x27636787250dae 0x100a079cb33083d 0xb1211bc1a90a4e 0x1c9a0fac2e503ea) (w 0x4fc061424b888a 0x4fe50e81628187 0x2d1a200c9d90f59 0x1ec43dc82f91222)) (q (w 0x227e06a89a48c73 0x1c9a450c9ef0f71 0x5c427448a98506 0x23060a8801a9167) (w 0x6e46084cd0035 0x1f0c3df8ce71331 0xa5c23648c18f6e 0x232c0dd446d8036))) (q (q (w 0x6ee00d82970a66 0x1bb600d82970dd9 0x11b637681bb08d9 0xc9c6b048cf861e) (w 0x32846a285ab04b6 0x234e00d82970b76 0x233e00d8297119d 0x2b9a472caad10a1)) (q (w 0x18241b888e50a7a 0x32846a286591196 0x3f400d82970b76 0x1bb42d5865904b6) (w 0x233c14b826d1a8a 0x20fa07ec01b0b6a 0x214c50345b592a6 0x3284467c5db0106)))) (q (q (q (w 0x75c2e88d370b76 0xa5c18781cb137a 0x6c1a486ed11c6 0x204c19f85b491cb) (w 0x10b4472874f1036 0x9b42e880c50b16 0x75c21e8461137a 0x274c47181cb07be)) (q (w 0xa5c1a4830f0dda 0x34dc46743df8036 0xc240eb842d8ba2 0x328414982ef137a) (w 0x5c40bc82970b76 0x2b02149c3df0036 0x32841498539085a 0x6c23882970b76))) (q (q (w 0xdb45a885388527 0xbbe00d82970baa 0x1d9410d83c5142d 0xfac00d82970bb6) (w 0xa5c2ea852502f2 0xa4e14983df0036 0xbbc69b85c90981 0x118451a85ef1642)) (q (w 0xa5c2dd8ca1099e 0xbbe1ef81710036 0x3774409863702c5 0x1d3c40d87af05de) (w 0x6c2eb82931022 0xa4e58c83df02f2 0x9ac27086951b7d 0x2ec49281d1157a)))))) (q (q (q (q (q (w 0x167c58c86ed1b5e 0x16ec65083df0526 0x26e205dc01b052e 0x175c29f80c50bba) (w 0x2a6423081a102f2 0x234c37681d1157a 0xa5c05d8d23061e 0x2cc60b42938036)) (q (w 0xa4c1358c9d0302 0x2af40d8847109c2 0x234c3768a9903a2 0x16ec650830f1a46) (w 0x60600d80bb052e 0x11b42cf81cb0dd9 0x2ec14b81810527 0x5e411541818036))) (q (q (w 0xa5c2cf83490396 0xbbe05d846d0036 0xbbc69181bb0dd9 0x6c14b80bb0302) (w 0x1b454c84368177 0x6ec05d842b01fa 0x6c14b8d230dda 0x3f600d82970526)) (q (w 0x1824135854911f1 0x1f7411e81270db2 0x3f40a881b1124a 0x49e05d801b052e) (w 0xa5c093871f1581 0x3f4036886d0036 0x1c7c4de41278176 0x21b400d812702a3)))) (q (q (q (w 0x49e07e80bb00da 0x1b443681510035 0x1bb2036c0fd0176 0x49c036c06d0366) (w 0x3f45ff8924824f 0x6c14b859f024e 0x1b407e80bb0852 0x1b619f80268037)) (q (w 0x2ee44c81fd0a19 0x207a07ec4471505 0x1662093c771051a 0x2b320a8c3f3047e) (w 0x10043e141818396 0x72e2a587f48377 0x1dca149c28d117d 0x1dca14bc7f7183a))) (q (q (w 0x20a441788331cd6 0xa5e14b87b085df 0x1d1a1a4c5050f85 0xa0c73543df844a) (w 0x1e4416f882087e7 0x8fc71944299326 0x125c65c849a8857 0x15444628558885b)) (q (w 0xebc37c899888db 0x201406a87be8983 0x2b8415082ea89c3 0x14e60ce8ae08a0b) (w 0x1d8c1e08b05081d 0x14e45038bb3086e 0x354537453f9096 0x2e2421b83c1081e))))) (q (q (q (q (w 0x14fe20c843d0a7e 0x152e195833100ed 0x10dc2acc0d50cd5 0x21fc56d84cd081e) (w 0x14fe21e853f067e 0x119427a837d078d 0x212c2688adb174e 0x2074348840e878f)) (q (w 0x14fc403801b1062 0x14e404a83c71cba 0x2b6c6648dd2878f 0x14fe36f87410782) (w 0x180c033806105d5 0x158c25b8a471792 0x27ba2dac09506fa 0x2e9c72e843d0a7e))) (q (q (w 0x1774408801b0b6a 0x281c21b8539078e 0x204429c801b0b6a 0x206a29fc3c70bba) (w 0xf04537833f15b6 0x12ec68d80608b6b 0x158c5d34061812a 0x10140338b871792)) (q (w 0x17261c08493092e 0x39743b180cb0b69 0x10f429c8ba71766 0x177429f8dd51022) (w 0x1724084453f878e 0x14fc21b45b5896e 0x14e404a85b5140e 0x14fe1e385dd1022)))) (q (q (q (w 0x14e45d98ddd0cd5 0x17743d78811087a 0x133421b84d1078e 0x1344266854b0a7e) (w 0x19c08443c78a7e 0x2542b18bc9148e 0x240f5410986fa 0x17540e68d05069a)) (q (w 0x134453d84f50a66 0x2f2457081090c0e 0x254195837d0ac6 0x11543b1434d878e) (w 0x134472e840f000a 0x107a207c4cd086e 0x14142e9453f8b0a 0x25419b85b10a3e))) (q (q (w 0xaf41a683c70a72 0x152e34b840f00c2 0x1a022dacc111019 0x16d22e4c831132e) (w 0x127403085c90bba 0x180c04a84af086e 0x3b6c04a45b5812a 0x2a9c11287148b93)) (q (w 0x10dc27383d30766 0xf1c301855b0b92 0x141428f833704e2 0xaf41a6809500c2) (w 0x2b8415083910a72 0x17d42da434d881e 0x9c42a583c70b9e 0x18457085050542))))))) (q (q (q (q (q (q (w 0x17541a68095081e 0x17521a6c3c70a96 0x312c405439184e2 0x29400d801e878f) (w 0x2564280894c814b 0x328415182ea881f 0x25642078d4d12c6 0x96c2dd84af0976)) (q (w 0x10de1a6840f8b56 0x108a282cd8f0e7d 0x29443e945399312 0x152e197834d0b56) (w 0x1f4c14d8aa90909 0x152c23b84650286 0x10dc197834d0b56 0xfbc4ff454b895e))) (q (q (w 0xd342a58d088b6b 0xcbc15287d28a97 0xa8425d82ea8b93 0x10dc197834d0fa6) (w 0xdc432c454b8a96 0xd3421b854b1196 0x152e06483ea886f 0x175e36f86cf0842)) (q (w 0x205a31bc9af0845 0x1d22340c87b0bb6 0x1a5e21b86958a6a 0x13bc279850d072d) (w 0x294232888a8ddb 0xd3419c88b903fa 0x1c561c08b5e8df3 0x136c10085d70149)))) (q (q (q (w 0x175421e847708ca 0x1a5c37c849d13ea 0x281c2ea45d7886e 0xcbc34b85d70e3f) (w 0xdfa2ebc3250656 0x176c53f86eb11b2 0x176c429887d096a 0x10dc4fa85d7093a)) (q (w 0x44c6f680a486ff 0x37c40b08bf3018a 0x20641a6801b078e 0x27d453f86eb11b2) (w 0x2ac406469787d6 0x203c3e586810d2e 0xdfc340c3eb13ea 0x1fca1bfc437093a))) (q (q (w 0x1a8c39b88350542 0x9c42ed8a7f0dd6 0x282c3d389f506fe 0x21f4140849d096a) (w 0xfaa1bfc4370bb6 0x9c417c82b102c2 0x29fc37588d90d46 0x80446b83ea8563)) (q (w 0x20d400d82a3078e 0x12744fa85db0562 0xac621b837f0bae 0x222c05246979632) (w 0x22ea39bc33903fa 0x59c41a82010852 0x4644f187651192 0x176c25887a707d6))))) (q (q (q (q (w 0xac423886970e6e 0xac61a6843706fe 0x6c41a869107d5 0x176c21b82b1078e) (w 0x29406285b48563 0x37721bfcbf302c6 0x16d66f683c7053a 0x10dc158849d0d01)) (q (w 0x44c06285b48d03 0xd340b0816306fe 0x282c25685d707d6 0xac434088190502) (w 0x149437c437f886e 0x1d3c64f856f198e 0x1a64534880d1192 0x192444e89a7122a))) (q (q (w 0x12b4503882106fe 0x175c13884b10f22 0x10dc14086811416 0x18f2158c2b11032) (w 0xeb406780d300b2 0x23643a0816102c6 0xf0426e86eb0dbe 0xcac19684cb0262)) (q (w 0x203c1f584cd13ea 0xac426880a50f96 0x2344525432d893a 0x35413683c686ff) (w 0x144c21081a1018a 0x13bc1cb81fd15aa 0x22642aa855116aa 0xcdc36f83a10d9e)))) (q (q (q (w 0x10f4205847909b6 0x13440528607093a 0x20441968481069a 0xfac26689f51032) (w 0x146ee432d8562 0x1bb221bc4cd09a2 0x17542928b991866 0x1204303849d069a)) (q (w 0xcb415884cd13ea 0x144e1528748865b 0x29410080ff06fd 0x134424e832d0a26) (w 0xac421b84cd13ea 0x7f42798b98865b 0x2943038481065a 0xcb61a682b109a2))) (q (q (w 0xcb42d584f304c9 0x2942f9834d0562 0x2fa1bfc2b109a2 0xf0458287710b92) (w 0x12dc20788150f5e 0x1344052837f095e 0xcb440c88110562 0x294428240bf869a)) (q (w 0x3044048432d8b56 0x1414150845b052e 0x10f45d9814304e2 0x134424e84f3065a) (w 0x16ac132850104b6 0x241411784b7095e 0x2461a682b108fe 0x80414bc3c11609)))))) (q (q (q (q (q (w 0x1334196c9f507d6 0x29423f8a6503fa 0xac4048834d09a2 0x2ee05d8c6e86ff) (w 0xdfc28985d10a4a 0x1344052849d087a 0x99427784cd13ea 0x11fc1a68a65072e)) (q (w 0x2ea1bfc0910562 0x173c28985250eba 0x13bc1cb837f0ba6 0x29424e826514ca) (w 0x2fc2ed834d09a2 0xac426689f508fe 0x14c445c40bb8122 0x1e9c19c81fd096a))) (q (q (w 0x23643678a790842 0x32426d86eb0dbe 0x29424e82010eba 0x21f4140834d09a2) (w 0x27d41f580bf0bb6 0x2fe04882b1099a 0x9962798ad708d9 0x1bb437e86c1075d)) (q (w 0x17542928b990782 0x181c13281fd0a26 0x27d424084d1014a 0xd3404882b1099a) (w 0xc5c1cb437f817e 0x11dc21e85c70d4e 0x27d405d80bf06fe 0x13440528091099a)))) (q (q (q (w 0x1d22048c34d0562 0x11dc03b40bb833a 0x1de23a846908de 0x2b0c1e082450da5) (w 0x7ac05fc4a1072e 0xac61be80a50012 0xac40cd8067017d 0x31840528281069a)) (q (w 0xdf424983dd092e 0x10f43a480770122 0x2ecc23a89f508d2 0xfaa033c0bb0502) (w 0x19c10081fd093e 0x20c1ee8ccf0226 0x1de14080bb140e 0x2fe2b384f31755))) (q (q (w 0x281c667837d00ee 0x1de05d8281069a 0xcb214bc29707d5 0x1dc23c8c5f03fa) (w 0x1de1a680670832 0x80421e8cd907d5 0x1dc69a839700ce 0x2a4c14a4067869a)) (q (w 0x2441a68067014a 0x1662033c0bb0502 0x125464280ad0326 0xfbc55a8381086a) (w 0x43a03bc4d1052a 0x802023c0470186 0xf044fa40c381fa 0x2441d583b309ce))))) (q (q (q (q (w 0x30a07ec37700ce 0x11a061c9f506ee 0x11e1ff80dd053a 0x2944fa83c10185) (w 0x244140806700ee 0x297c1f540c3869a 0x29407e86c311b2 0x244140806700ee)) (q (w 0xac61008113069a 0x2940fe85310df1 0x244140806700ee 0x11c158832d869a) (w 0x166464383370322 0x19c05d805f1806 0xe041be834d0502 0xf2a023c091092a))) (q (q (w 0x24424a804700be 0x152c2114047869a 0x29407e86bd0da2 0xf74048806700ee) (w 0x11c1f68337065a 0x2ec1be8281069a 0x1494341405f8402 0x1c2c2ea826d072e)) (q (w 0xfaa158c067053a 0x31415883c701aa 0x1af436889fb0846 0xcdc196805f01fa) (w 0x2ec02383dd07da 0xa040338077014a 0x11e1be834d0122 0x11c19684cd0185)))) (q (q (q (w 0x1a5403385d50a26 0x324223842080bf 0xa7437e82010daa 0x1cdc29282410a1a) (w 0x174c2e780a9072e 0x105c27784f30b2a 0x17c19b8c030b5a 0x133424583eb13ea)) (q (w 0x29405d837d008e 0x244140806700ee 0xa5c0524047869a 0x244140806700ee) (w 0x17e10089f5069a 0x30e3c885db0f4d 0xf440a989e307d5 0x3604249811307da))) (q (q (w 0x2ec02f84cd09ce 0xd34048828100ce 0x2fc39b405f808e 0x17c02380fd892e) (w 0xa5e1a6809100ce 0xac6303826503f9 0x1dc052805f052e 0xd34048828100ce)) (q (w 0xac4052405f808e 0x244140806700ee 0x19c07e8047069a 0x3f6023834d0122) (w 0x11c24b80bf0699 0x35456740bf8122 0x29443a4429787d6 0x124c033834d0b12)))))))) (q (q (q (q (q (q (q (w 0x2a3a158c091008e 0x14944fa80f70dee 0x15942ea83c7158e 0x1dc05282a51536) (w 0xd34048828100ce 0x156c05f839700be 0x7ac15885570e92 0x66c3a440bf808e)) (q (w 0x11c6308281017e 0x2ec00940bf8122 0x9a41e340bf817e 0x294432582970b1a) (w 0x44c1ee80bf054a 0x1dc05284970926 0xd34048828100ce 0x11e07e805f008e))) (q (q (w 0x11c266800500bd 0x9040598498808f 0x23c448873a80bf 0x345c0a4802d0126) (w 0x9b417584990d1e 0x17c00d823d154a 0x21442028543120a 0x75c0e881dd08f2)) (q (w 0xb342ad83710b9a 0x281c5d984d11cc6 0x1f4c5288adf0ac6 0x16ac12d80911276) (w 0x2412033c34d008e 0xa6c242854300be 0x1f4c03388cb15be 0xd3402380911276)))) (q (q (q (w 0x20a41e0895480bf 0x107c36b86a305f2 0x1d5c02f83dd0236 0x9c40e682a10536) (w 0x2ecc50380671196 0x398c1668adf0ac6 0x10f426880a504b6 0x24449d87d314a2)) (q (w 0x17e1a680470b56 0x107c28b8b270dad 0x124c08d811307ba 0x2cc4824067892e) (w 0x150c03340b5816a 0x9c4150829b090a 0x10f402f8e63059a 0x29445d380a51766))) (q (q (w 0x16ac12d8adf0ac6 0x11c048893b069a 0x19c554885080cf 0x29445d98ba7140e) (w 0x17c2d5825b1276 0xd340238adf0ac6 0x11c49d87d30122 0x1382023c34d0122)) (q (w 0x17e20f841d067e 0x136c26f83bb1c41 0x1da414687c280cf 0x2fe1388d870123) (w 0x29207ecdad0b49 0x52621e844506ae 0x2320cdc1291a9d 0xf6a046c4c307a6))))) (q (q (q (q (w 0x1ed43de87e702ce 0x1c4c1e841dd899a 0x7ae3f587e11402 0x1bea11ec29d1c6d) (w 0x1d7a12dc33f01aa 0x34ba134c74d1a5e 0x1b0c1d742978436 0x20bc60a8832854b)) (q (w 0x2672158c751078a 0x22c2b785250076 0x269c31689151c7a 0x294201dc225078a) (w 0x6cc2cf42eb8b56 0x1f0c2248768865b 0xdfe71782fc869b 0xeae00584d11a01))) (q (q (w 0x243c62481350111 0x1f4a09ac3cf0c5e 0x14ea1ddc2eb1c32 0x131c0f243db9126) (w 0xf0c122864883cb 0x114c4f7424582c6 0x1bac46c88fc87ff 0x1fdc419877307fe)) (q (w 0x103e2b38cf487ff 0x184c32f800303cd 0x13444f244178c22 0x107e0b38a0a883b) (w 0x34b221bc3b70fed 0x16ac0fa87350c6a 0x1adc356852e83eb 0x269c038837b0aee)))) (q (q (q (w 0xeb40d1855d0c7e 0x1cec34d869f00ea 0x1d7c16f85a91302 0x282c1e8888306a6) (w 0x21bc1d984ab095e 0x20143f28871108e 0x1c62dd8219093a 0x31408983e70db5)) (q (w 0x27dc0b1816110b6 0x1d7c0ba87810f7e 0x1a6434f889d0076 0x220c26684ed0b52) (w 0x21c44238a070f42 0x216c4fb87be80eb 0x1a643c08def113a 0xdb42d4846b1412))) (q (q (w 0x220c255807500e2 0x281c25887a1095e 0x21c44238a0b095a 0x317c69a833680e3) (w 0x212402a87c080eb 0xf9e10b805482eb 0x239a217c42f0ef5 0x11ae14684490fde)) (q (w 0x10a2237c3390a31 0x2ad223cc2cd058e 0x6dc1ed447f9296 0x1206120888c87b7) (w 0x219a245c7a50b01 0x1aec663414b8296 0x1dec201886a8933 0x5bc0f544038ffe)))))) (q (q (q (q (q (w 0x19ec36483e483d7 0x18b404440a38146 0x9d432481a700e6 0x30740b1899f04fe) (w 0x5dc3d18783018e 0x21cc42487e902e2 0x2bea039c01b100e 0xf9624a849b093a)) (q (w 0x31c58781e104a9 0xf94002878302fa 0x86c6cb807310d2 0x1f04117801b100e) (w 0x1d8405b80b30136 0x26e0d4861680e7 0xc2c13082e51bce 0x9c444286471232))) (q (q (w 0x31c60e828302c6 0xc3a05bc01b100e 0x42c1b9805103aa 0x2dc3c18707020e) (w 0x2c3e0822f00e6 0x2882028c0a9015e 0x26a039c1730e0e 0x246411382611a46)) (q (w 0x221447e86471bce 0x31c60e82710506 0x2a402880730f06 0x8bc00d8807015e) (w 0x4d433940518f82 0x1ce10d86290f2a 0x6a404dcadb10fd 0x2f5c323891904c2)))) (q (q (q (w 0x2a600d8807018e 0x14600d80510485 0x379a05bc0970c11 0x19d2083c707032e) (w 0x21fc6bb821b0352 0x6c4038adb1b2e 0x42e08380f50ec2 0x240c0d48cd710b9)) (q (w 0x379c09d81d710fe 0x2ed4185820b05ca 0x1f04151801b100e 0x25cc62441358216) (w 0x129c43f81a90436 0xb946f388870276 0x1ca09dc01b100e 0x5dc434813b1b22))) (q (q (w 0x1e8c3b087c1026a 0x144085855f020e 0x854123841680a3 0x3a1c130825f0422) (w 0x246443987e9133e 0x19aa039c1630c8e 0x133442e88691a86 0x201c0638adb09a2)) (q (w 0x6a443f87830036 0x6c40380c700e6 0x281a039c7830556 0x1f02083c4e914c6) (w 0x28a028c05100e6 0x31c08140738b46 0x5e43b087c10436 0x2212051c01b100e))))) (q (q (q (q (w 0x201c06380470306 0x158404d41038036 0xf044f78a7f0896 0x22744d386df152a) (w 0x22143d18e690c92 0x21242ed804700c2 0x1e0c002881d10e6 0x14426987c10206)) (q (w 0x25402381fe8137 0x40e425887502ee 0x17f42028ab10925 0xa3c51b8b9309d2) (w 0x133404a80470cee 0x26c434884b10ea 0x1f7c054410b80a2 0x21cc42480a30c52))) (q (q (w 0x4643b0801b100e 0x1f0473486490ce2 0x5e40b887a3099a 0x21a408187830216) (w 0x146028881d0136 0x114c0288aa31061 0x18642ef409b8f06 0x3ec2f581fb0147)) (q (w 0x239c7018289050a 0x14441888730fd2 0x2a602382ab0d46 0x1e0c05486eb14fd) (w 0x1f02054c09b110a 0x86424e85ed021a 0x28a081c0511062 0x18c20985e903e6)))) (q (q (q (w 0xa142cf81a10206 0x21cc3f482710512 0x20c410c80470556 0x2af2051c3c100a2) (w 0x243c4f78de7087a 0x239c30e86a10a4a 0xf0402888310432 0x2174064899e8207)) (q (w 0x167c26881a10f82 0x86408182710146 0x28e02380511062 0xe3c22684510cd1) (w 0xf0453e89ef06fe 0x20c410c88731092 0x1a844d3890f00a2 0x201c13d8b1d0d3e))) (q (q (w 0x2a402382ab0146 0x20c43c1809b110a 0x2f3438f409b80a2 0x68433a85250baa) (w 0x212c43a80470b3e 0x2cac6678a008147 0x58442e83390226 0x1fa44fb816306b2)) (q (w 0x133442588751092 0x21a44738699113a 0x14441887830136 0x2afc42e40a98f82) (w 0x24941d980c9095e 0x68410c80a3133e 0x11c2668adb0b3e 0x221404d886904e2))))))) (q (q (q (q (q (q (w 0x2a413d8807051a 0x1f0402888310f06 0x29cc2318b888137 0x7c401e80868147) (w 0x198c31381e7032a 0x27c08b80070c1e 0x242427c87210046 0x1f04011c2190c52)) (q (w 0x1a6434f88bd0c5a 0x1e8c3b085a905be 0x282c258835302ce 0x212c43a88490fd2) (w 0x20c4266809b01da 0xf609c888700a2 0x18b401183610115 0x15dc34c869f117a))) (q (q (w 0x1e8c38d85a905be 0x5ac1d987c102ea 0x1f9c27484e70ec2 0x1fa44438139007a) (w 0x133407688731092 0x21d4425809b0146 0x8e02888310432 0x139c3e083b30219)) (q (w 0x86401185e1095e 0x28c26680511062 0x8e43a884b0136 0x2ac24e84a70219) (w 0x21cc42487e90782 0x26c011800510d2 0xf602888310432 0x1b0c24e8b911659)))) (q (q (q (w 0x18409480550156 0x21243f4803d0f46 0x8c002886910e6 0x14441882190136) (w 0xcfc22284208047 0xddc24e8af8807b 0x124a028c49b092a 0x22741bb86df162a)) (q (w 0x14408981610d7e 0x8e01187c0810f 0x180a045c38d11bd 0xa0c12f409b8a8e) (w 0x40e22484bc8153 0x9aa085c4d11911 0x41bd410d853a 0x1a9435a8343075a))) (q (q (w 0x12942b087db075e 0x137c26e8a950896 0x1a843a089a7121e 0x4d61e086990d3e) (w 0x15ba09cc1770791 0x159c12c413b8932 0x5d6223866a82cf 0x60e3d887731052)) (q (w 0x6c07280e30fa1 0x1ddc22f8666832f 0x2e4c5c541f18efe 0x117c0f887770efe) (w 0x2b6a0f8c46108b2 0x1f8a0f8c1f1099e 0x37bc50541ff87d2 0x8042578076848f))))) (q (q (q (q (w 0x9663b181f10eee 0x2914062873d02bd 0x1da43b981f1099e 0xddc01342899716) (w 0x27e419c80c5051f 0x44c3b4888b148a 0xa245c584cf03e2 0xb7c25887668513)) (q (w 0x12bc3b987870512 0x1ddc3bf81fe8513 0x1ddc3bf83d107a6 0xa2427383b30ed2) (w 0x1c6a0ffc1f1099e 0xc3e112857507ce 0xecc18782e713d1 0x139c274874302f6))) (q (q (w 0x1df43ba876b03fe 0x96414487690ee6 0x2e2a0bdc4cf03e2 0x5ec0ffc77700ee) (w 0x74a0bdc1f10512 0x2b6c3c081a90a4e 0x5ec00d876f099e 0x232412841d38f0a)) (q (w 0x133c3bb877f02f2 0x1d0a128c17b03e2 0x23820e9c25103a6 0x1e345e3425191c6) (w 0x12bc00d8a5513e6 0x7c4267860904a2 0x2e2c128c1d302f6 0x3524180879e8513)))) (q (q (q (w 0x282c1f78a451a26 0x7c426787770efe 0xa240bd81d30036 0xa2447185288513) (w 0x5ee0e9817b03e2 0x7fa0e9c62302c5 0x5ee0f8817b04a2 0x103c01141f184b2)) (q (w 0x946242802283ff 0xc212ccc8d0045 0x27ca018c7110dbe 0x155a144c4870b1a) (w 0x29542ff84890b16 0x6c73d81f48603 0x37620fac2e512c6 0x23846968227095e))) (q (q (w 0x7d400d8bc5061a 0xa5a187c2e512c6 0x1ffc3ac8867011e 0x4a4266817c8687) (w 0x29541628547170e 0x258c18689f30b62 0xb940fa801b178a 0xc3c4708d2d044e)) (q (w 0x7241608ec886a7 0xc3c52a8bc506a6 0x7d6172801b03ea 0x299a187c01b0551) (w 0x1e021a9c255136a 0xd4c6f581a90506 0x8dc3df4353933e 0x1da43d682378f86)))))) (q (q (q (q (q (w 0x24641388df686b3 0x48432383090352 0xd641a981630416 0x166c03743538036) (w 0x22bc4d385bf0ae2 0x149c10d86470c92 0x20243a6880502c6 0x46c1ac83531492)) (q (w 0x6c0fa82e5003e 0x78448c832280df 0x6a40b18e870c8e 0x1bc0bc82a88647) (w 0x1be0fa82e50036 0xd4e0fa82e5061d 0x332c43385270805 0x2d4c335436190d6))) (q (q (w 0xd6408d806f06c2 0x1be00d801f03ea 0x137c3ff84cd0201 0x4061ee83770752) (w 0x1b7c08083c50759 0x2cc4324889d122a 0x46c3d6816318c6 0x7d4404801f1492)) (q (w 0x6c3a6801b0ede 0x46c33587ac8203 0x4041a981790ffe 0x7d400d801f1492) (w 0x1da413387c28203 0x8bc1628113158a 0x1b5c46c868904ba 0x151428e83390842)))) (q (q (q (w 0x1d5c0118bc50b66 0x9c40e681db0ace 0x6c17282270612 0x5e45a9811b11c2) (w 0x1bc00d81f5003e 0x2b6c03741018202 0x7d4060406f899a 0xc3a037c06f0202)) (q (w 0x1be172806f03ea 0xb9438780b70615 0x10f45f640b780de 0x9a42d7833706ea) (w 0x23c1ec83430b22 0x156c2b3853d0ac6 0x82c1808963003e 0x8ac0ea81d7016e))) (q (q (w 0x6c5e282c30512 0xc2c0bb81731a46 0x30603782e50e1e 0xfe2080c08f15f9) (w 0xce408087b9082a 0x5dc00d801f0182 0x5cc11581d70226 0x1c3c69182e50616)) (q (w 0x105426c40c180de 0x31fc24e87950dd6 0x150452a808f0686 0x75c06081e10ace) (w 0x82c00d801f0456 0xc2c0b981771a46 0x44c03782e50e1e 0x12740ae40b7816e))))) (q (q (q (q (w 0x1d5424980d5079e 0xc743fd883d0f6a 0x7c08980b7063e 0x25c0b981770036) (w 0x1bc172870f0616 0x18a445e8030812f 0x2de752874c8063 0x7843a380310f71)) (q (w 0xc405b40c196ea 0xc65ba81e10036 0x3040188ea50ffd 0x2dd40f0820b0036) (w 0xc2c0bb8173012e 0xb94037870f1a46 0x81a018c01b003e 0x24640d18df70386))) (q (q (w 0x1be32486710c8e 0x25e08d80c702f5 0x2de441821b1bd1 0x397a060c0c703e1) (w 0x16640114101895e 0x1334257892a82f7 0x13bc2c3817a839b 0x86c12a41d587ba)) (q (w 0x133c230858083af 0x3da0edc31f064a 0x8a0fac33f0a72 0x1f54523422b920a) (w 0x268c5d3866c84d3 0x3060608dd68513 0x8a14bc3c5052d 0xf0453742c38756)))) (q (q (q (w 0x6240c283548603 0x25745064189830e 0x22b436b872f1602 0x206a192c0230476) (w 0x25fc01143539596 0xd6663587c286ab 0x8a1bac3ef0045 0x1654011437f8b26)) (q (w 0xe3e2cb8022871b 0x8a1d4c4f30045 0x163c01143ab91e2 0xf3e2c480228793) (w 0x8a121c5790485 0x16bc01143d38b56 0xf961f6802287b3 0x8a1f6c57907ed))) (q (q (w 0x8ec01143ef87ea 0xfd62d680228477 0x8a11fc23f0045 0x15e44e743f793f2) (w 0x103e2bc84f48807 0x282220ac57913c1 0x298401144178af2 0x11465788022889b)) (q (w 0x8a229cadf0045 0x22e401144859456 0x126644580228913 0x2e1a24fcbd90045) (w 0x15e45e544a18af2 0x12f65f18022894b 0x2e4a261c5791711 0x15e451d44d98af2))))))))) (q (q (q (q (q (q (q (q (w 0x13ce5e1802289bf 0x8a27ac5791811 0x2cdc011450598be 0x144e64880228a1b) (w 0x8a28bc5791741 0x32f40114425884a 0x14e62bc8b808a3b 0x32a229dcc6d0045)) (q (w 0x31a4011454b8af2 0x155667780228aa3 0x8a2c0cd890045 0xd5c01145878d4e) (w 0x16264a6802286af 0x8a2c5cdad0045 0x36ac011458d9486 0x16465ca80228b1f))) (q (q (w 0x8a2c9cd090045 0x15e42d942298452 0x165e57380228b2b 0x8a2cccdef0045) (w 0x15e45e445a39bda 0x16b673180228b57 0x8a2d7c6590045 0x15e449245b19cf6)) (q (w 0x16d671480228b67 0x8a2dfc5791789 0x299401142d385a6 0x2562bc80948b8f) (w 0xae22e4c6670045 0x169401142b98af2 0x173636c80228b4b 0x8a1ccc5790731)))) (q (q (q (w 0xa5401143cb8796 0x10262048022852b 0x154a00cc0190045 0x3af401145538af2) (w 0x175e31a80228ba7 0x8a2f4ca330045 0x15e46ca45ed8e7e 0x183e2bc86768be7)) (q (w 0x8a30bc7570045 0x15e4027462397be 0xd6e1ad8022809f 0x5622e0c5c10045) (w 0x15e40ab41598af2 0x189e3fe802282af 0x8a137c26f0045 0xd4011462d92d6))) (q (q (w 0x18be6018022806b 0x422216c5790859 0x2d401141098af2 0x18d63e98022816b) (w 0x8a03bc0770045 0xbac011426584ca 0x1862bc806085d7 0x8a0a4c1490045)) (q (w 0x544011463f8e2a 0x10ae215802282a3 0xaf207ec0fd0045 0x79401142bd8af2) (w 0x1d603a802283cb 0x8a240c4810045 0x15e4051464b8e52 0xeee1dd80228147))))) (q (q (q (q (w 0x8a32ccbff0045 0x15e40e44667948a 0x11fe23f80228393 0x8a20ec41d0045) (w 0x91c011416782ce 0x91e44882068047 0x1f9a2bccec30ea1 0xdcc01c441f883e)) (q (w 0xe651c847d084e 0x139a1b9c61b10d9 0x25240b2442788c6 0x186e0bb80c088fb) (w 0x8762ba821d0ae1 0x12dc334c5d91015 0x19b640187fb174e 0x19de3fb87ed1821))) (q (q (w 0x149c1388c230209 0xb9456d880504f2 0x22bc4ac84670cee 0x127426d86e309a2) (w 0x23fc3ff8809087a 0x19b433487fb1006 0x19a420a89f2820b 0x129626884a4882b)) (q (w 0x19a440187fb174e 0x116426c86688cdb 0x19b43fd880308be 0x105418887f68cef) (w 0x2ee440286770ffe 0x10f4082866d1012 0xc4619589aa820b 0x3492082c1050681)))) (q (q (q (w 0xc43fb83c10432 0x1a8c2ee89a70fea 0x41441b86eb0dca 0xc41a04415893a) (w 0x2004055466d820a 0x19b43fb87f90f8e 0x12dc2504415882a 0x1eb2198c33106fa)) (q (w 0x10142504415882a 0x28c08d44a18926 0x10543ff87fb1006 0x57c3d640a3820a) (w 0x3cc1ee8e5f0226 0xc43fb87ed13ae 0x2024257801f0682 0x137c1cc8a730ede))) (q (q (w 0x12bc21e87fb1006 0x41420a87ff099a 0xcc450340a38146 0x10543ff84cd0146) (w 0x19a408287fb1006 0x1dc22c83d48147 0xa542cc8395066e 0xcc60b784be820b)) (q (w 0xf4420288951a65 0x200c3fd84cd0662 0xbe445882788733 0xba428287f70fda) (w 0xe641e381e5059a 0x23446d8d9907a2 0xcc405181eb02de 0x289440187fb099a)))))) (q (q (q (q (q (w 0x1eb20f2c16f099a 0x1d2198c01f18c6 0xcfc1ee88050106 0x200c00f83311662) (w 0x1eb4051843d0ff6 0xe661be82948663 0x1fec40183311402 0x12c4404876f0146)) (q (w 0x156c1bb867c8663 0xd0417386031b46 0x1d343fb83b3044a 0x131457188b309ce) (w 0xf560518669099a 0x101644e874103a5 0xaa4301856314e5 0x13340b882e91166))) (q (q (w 0xf3c13442a9898a 0xecc1ce85fd0fc6 0x13a4275833114e6 0x13343fd8803146e) (w 0x312c40583d5098a 0x58a134c0470f5a 0x5ac3b7811b13ae 0x1eb4404841904d2)) (q (w 0x202c26282a90fee 0x200c3fd80471896 0xcc408284e684d3 0x202c1ea84c5099a) (w 0x200c3fd80471896 0x1d4a082c269003e 0x9a400f810502d6 0x312c40584cd098a)))) (q (q (q (w 0x1fec401819a820b 0x101434c419b820a 0xeb408d8a8684d3 0x368c699837706ea) (w 0x9a448e42e9899a 0x8940b587ad0662 0xf140cd81710fee 0x9a626781e50e9a)) (q (w 0x1c4417e8a150465 0x9a423084050d32 0x1fdc11287ad099e 0x1d341e2819b02e2) (w 0xf54174423383ca 0x1d341e287ad020a 0x4160cd816b03ca 0x314c27184e50075))) (q (q (w 0x46c0b181050c92 0x5c40b587f70466 0x200c0f2874d0336 0x19d201dc7ad0ff6) (w 0x41610a852b034a 0x4a0cdc4d10861 0x37c3ee41e5853e 0x8ce1b28c98842b)) (q (w 0x1622134c5e117f9 0x2b2c46184ef0b36 0x12642048339100a 0x2bc24042e99006) (w 0x156c1c68dcb0bfe 0x149c4618b7d0b36 0x117440282790fda 0xdd44ff82e900ea))))) (q (q (q (q (w 0x1fec40184b3096e 0x1b8c45786df1132 0x9e6404849d09b6 0x9641e580af0b45) (w 0x10f453542e98a26 0xe6450087ff0f5a 0xcc61ab87fb1006 0x10ec1ccc3390f55)) (q (w 0xa541bb87ad0662 0x13441ba84950226 0xd942068b168663 0x2cc21d8667071a) (w 0x1a419887c9015a 0x200c3fd8295092a 0xfe2034c37509a2 0x1eb40ae8b770672))) (q (q (w 0x13445fd83f70226 0x1ffc1e0849d06ea 0x1fec40180691aae 0x9e42654331887a) (w 0x355c3ff840b0262 0xcac232843d0ff6 0x200c26880690662 0x1d455c880484f3)) (q (w 0x9e43c784bb1016 0x355c3ff83c1093a 0x1a4195843d0ff6 0xcc423288091006) (w 0x12bc53f87fe84f3 0x227436f85db1016 0x1fd43d6878f14f2 0x2b43e48a1b0c7e)))) (q (q (q (w 0x3141ab8069093a 0xdd426882790cce 0xddc01387ac80d3 0x126419c806907ee) (w 0x134413c8667018a 0x1e3c208874c80d3 0x200c3fd803b083e 0x27bc023895a84f3)) (q (w 0x1a466e87410dbe 0x133413c433189a6 0x46c3fa83310ffe 0x12bc239427980d2) (w 0xfbc1204331899a 0x2bdc2cd85c706fe 0x13cc19887ff0782 0x200c1e385b11012))) (q (q (w 0x14941d4841b0236 0x7c19f88050912 0x90613c833900d2 0x1404197850315b9) (w 0xa6c22d801684f3 0xb5441a401784f2 0x179c74e42798852 0x7ce0f981e685ab)) (q (w 0x67413889a30ad1 0x1c6423a8e1886cb 0x149c17b80f6873b 0x21e410c85871bca) (w 0x19e44018365073a 0x30b405d85890b1a 0xcbc28086210fe6 0x67467685030a0e))))))) (q (q (q (q (q (q (w 0xe7610c8d2e86cb 0x19e440183c11bca 0x2ec2c4858d0b0e 0x141c1978501185a) (w 0x21940ce8ced0a06 0x159c5cf40bb86ca 0xcbe281819d0a02 0x24ec166849d0a29)) (q (w 0x21940ce8ced12c6 0x253c1c5436586ca 0xd921e3c52711ba 0x2ec0ce8ced0432) (w 0x18b40f18dcc8177 0x2ec00d88e10dc2 0x179455c41e3833a 0x379419f83c10e62))) (q (q (w 0x21e433c8021065e 0x37341ee85d305e6 0x2ec00d8c2d0c5a 0x6740f187f309a6) (w 0x379429381f48043 0x19e4197887901aa 0x37342c483dd0ba6 0x14043108c2d06fe)) (q (w 0x8443288030a0e 0x67467480bb0036 0x840e6807a8043 0x6764a185c48177) (w 0x20320f1c56b1111 0x1d920fac2790852 0x8400941d783ae 0x7ae01081ea8027)))) (q (q (q (w 0x117213cc021066d 0x8448042f38042 0xcde0108958865f 0x28021b2c02111d9) (w 0x8450343cb8042 0xf560108a72879f 0x2c42006c0210019 0x845d344058042)) (q (w 0x102e010849e8813 0x12d2208c0211129 0x8426c44158042 0x10a60108bb28837) (w 0x1cd2218c02109e9 0x8428e44598042 0x11760108c1688b7 0xd12239c02113b5))) (q (q (w 0x841e843458042 0x12060108d0287a3 0x27fa244c0211b5d 0x846e3449f8042) (w 0x12fe0108596896b 0x1f9a26cc0210b45 0x846fc44e38042 0x13ce01085e289cb)) (q (w 0x1722176c02105d9 0x8448b44f58042 0x140e0108a0a8a03 0xc32282c0211b4d) (w 0x8403d430d8042 0x141e01089ba80f7 0x55a289c0211a9d 0x8442c41578042))))) (q (q (q (q (w 0x147601087048a2b 0x232295c0210c69 0x8403a408d8042 0x41e010810680eb) (w 0x8a20fc021083d 0x8409c40238042 0xaa601082a88273 0xba20f2c02103c9)) (q (w 0x846ab42e98042 0x2a606580a88043 0x24f22b4c95f160d 0x20a43dc8ccb04f6) (w 0xe322b5c7ff0ef6 0x15140e7438d8e46 0xc6418989cc839f 0x1bf436083b08633))) (q (q (w 0xc4c2b388450632 0x1040064319862a 0x1ecc08d80268b0f 0x163618a831301ea) (w 0x94c2c683190c11 0x163418c86da8b1b 0x16362668be48633 0x8640fc45978766)) (q (w 0xec401386c3018a 0x208c18a83130f66 0xc4e18c87f90036 0x20a218ac1731769) (w 0x324a18cc86d0062 0x33dc18045998ace 0x13440c188268b47 0x2a943fb8773018e)))) (q (q (q (w 0x7ae26781ea8307 0x103620684c70c09 0x14e2263c7090019 0x2352267c12d03d2) (w 0x125c43687c50d5e 0x24841be8ccf01be 0x13441f483f104f2 0x14e22e4c5d910a6)) (q (w 0x176404a87c51d12 0xce414745d3818a 0xfc40cd849b0f8a 0x10f426880c50ba6) (w 0x202c5dc88830352 0x134421a419b8bb2 0x8222f1c43d051f 0x784436849d08ae))) (q (q (w 0xdf46558ccf092e 0x134421c834704f2 0x178c1f4843d10a6 0x2ee4441840f0352) (w 0xfc449085d91016 0x66e2ec819b0bc6 0xe9421c883b0055 0x86c2ab81590eca)) (q (w 0x82410381e10416 0x13440b086490ce2 0x220c0d4840f087a 0x9e2015c5d91772) (w 0x10d421c83e9068e 0x10f442984d10056 0xe64219402b8bb2 0x134401583770922)))))) (q (q (q (q (q (w 0x17643e28113087a 0x14941c88d708057 0x160c4fd850f125e 0x3140b2847d0c8e) (w 0x4ac49087c50056 0x2540d4819b0226 0x202c5dc8883087a 0x10f421c402b8bb2)) (q (w 0x44267419b89a2 0x10fa008c0950056 0xdca015c1e90702 0x333c00684c70532) (w 0x10e41f48abb04f2 0x248407288fb156a 0x176442984d10056 0xc1404a8bb9081e))) (q (q (w 0x22aa1b9c43d0022 0x10e455d8271023e 0x4b449087c501ca 0xc1441a83730226) (w 0x134421e80110036 0xb3a008c5d9012a 0x1a6400d8835023e 0x584324889d0ce2)) (q (w 0x4b449087c501ca 0x176404a81130256 0xb2c01280f0859f 0x248446a81e9051a) (w 0x6c41a80e501c2 0x9c40a682cf0bb2 0x12240c740e1812a 0x47c4c0430583d2)))) (q (q (q (w 0x68400d883508f2 0x534070826d060a 0xb3c2ec885304e2 0x103c0154373812a) (w 0x14140d881b31242 0x384136830506e6 0x214c2688271029a 0xae16780950bb2)) (q (w 0x12c41668b5b10d9 0x20d45b18125093a 0x38c1a240e18036 0x9e2071c12307e2) (w 0xfa4280812386fa 0x2eb458d81b70466 0x210407841258ace 0x6c41a837d0a3a))) (q (q (w 0x38c49081251106 0x214c008802b01c2 0xb3c04a85d909a2 0x3c41278726829b) (w 0x147417c821305c2 0x1bac35181f9041a 0x12e4258886d09b6 0x1fc442985dd093a)) (q (w 0x4c400d883510f6 0xb3c071892101ca 0x254008802b01c2 0x4c61f485d909a2) (w 0x6de1f484070929 0x53424d8131092d 0x38c4908125036e 0x176442984d101c2))))) (q (q (q (q (w 0xac16780950022 0x38e68a809481c3 0x20d407181e10179 0xac07085d90036) (w 0x127c315402b859e 0xb2c29c80af0392 0xdf4015809509a2 0xf2c632886c81c3)) (q (w 0x4442984d1156a 0x24842ec837d06ee 0x254070812b0922 0x1a4a070c5d90702) (w 0x38e323857f115e 0x49607085650b55 0x1f145eb80e302b5 0x21b2071c5d90226))) (q (q (w 0x4c63e281131aaa 0x3c407184270f0d 0xe8424b8131157e 0xac405801102b2) (w 0x134407085ab0bb2 0x38c2e940e1824a 0xd1c199843911aa 0x134455a83e904f2)) (q (w 0x63c015880b0022 0x2540f485d910a6 0xfcc46a40e381c2 0x38c1e582f310da) (w 0x6a426889df10a6 0x25436d85671106 0x38e2ec802b1016 0x174c3e282bf0645)))) (q (q (q (w 0x9e420b8ca3018a 0x3c42048ab507d2 0x159c44181a901c6 0x63c015880b0db6) (w 0x176442984d113be 0x38e070809503d2 0x19ac41a8a6310d9 0x4406281d7028e)) (q (w 0x38404a84d103c2 0x4962ec87c501c6 0x2dfc0b0884d1105 0x784015880b024a) (w 0x214c26889df031e 0x1f14070809503d2 0x44c16084870bb2 0x214c4ef818f156a))) (q (q (w 0x1344070809503d2 0x49626884970bb2 0x202c2e48b7f0aa5 0x2ad4243832b0056) (w 0x176442989df031e 0x1344070809503d2 0x39ca092c0e3024a 0x1b6c2b388830c86)) (q (w 0x44092843110da 0x214c0f0802b1016 0x15ea092c0e10bb2 0x1c32098c9fb115e) (w 0x15dc0fb888f1c56 0x21b20a6c3c1151e 0x220c2b3896513de 0x3c42ec80110262)))))))) (q (q (q (q (q (q (w 0x19cc487866f024a 0x21b40a685c48263 0xd2c29089650a4a 0x6840d488830ace) (w 0x22f445787110262 0x4443d87f10cde 0x277c0c7802b1016 0x7a42ec885309a2)) (q (w 0x3c4071838301c2 0x237a098c095024a 0x2df461485a103ee 0x21b41e085d915ee) (w 0xd2c29089650a4a 0x68c0d488830ace 0x4443d87f10342 0x277c0c7802b1016))) (q (q (w 0x7a42ec885309a2 0x3c4071838301c2 0x4c41048095024a 0x2592071c0e103c2) (w 0x49607080e30a9a 0x21b44c28d5d1305 0xddc0088765024a 0x220a092c5d901c6)) (q (w 0x4c60d081a90a46 0x38c1bb801118c9 0x9c19c81308023 0x21b420f80971d0e) (w 0x214c26881250022 0xddc0f0802b1016 0x254070854d0a9e 0x17643e285d901c6)))) (q (q (q (w 0x158c1be85aa8023 0xae1e08086804f 0x2b5a070c31f0f6a 0x4961d480e38dce) (w 0x4c6062826d0235 0xa6c0d98b090a41 0x2b5a0a6c5330c0e 0x20c1e541598752)) (q (w 0xdfa0d1c37500ee 0x6841d48617137e 0x22bc12e825f045e 0xdd421d41d79232) (w 0x8ce268834b03ef 0x6140c58c370fc9 0x52e0a5885a8317 0xa6c55e81d10b3d))) (q (q (w 0x9642e6890c83a3 0x25da127c3ab0a76 0x9b606d846909a2 0x8cc019834b03fd) (w 0x2b605682c28067 0x13a2119c4cd083d 0x9bc30442bf8046 0xfd41e883d684df)) (q (w 0x8c42768a2d1b76 0x8c60bb84750546 0x1a167c0db0869 0xc4c30a40078626) (w 0xc8e189856085c3 0x1f6a195c3130d55 0xc4c35843458626 0xd2e189860a868f))))) (q (q (q (q (w 0x387a1b9c3131b41 0xc4c721437f8626 0xe461898f0e8707 0x1521ccc3130c79) (w 0xc4c4e240558626 0x71618981c48743 0x19a055c3130155 0xc4c1f340678626)) (q (w 0x4d61898134874b 0x13b2189c1290bd1 0x13fa15fc463057e 0x6c5d743ab8736) (w 0xfd62668a3687cf 0x199a203c01b1549 0x13444ef441789a2 0xe9e01083a6883f))) (q (q (w 0x3362169c4d105a5 0x13440db4427888e 0x6ec31c87c2836f 0x1f142d487888863) (w 0x31243a644338f62 0x1d7433544358ffe 0x202c06a886d000a 0x133426888610f8a)) (q (w 0x5540a687f2887f 0x1334268843f01ea 0x1408e878681eb 0x3d443681e310c2) (w 0x3d626887c5099a 0xba20aac3750929 0x8ec0a3443f82a2 0x1f14410801b106a)))) (q (q (q (w 0x170413544578556 0x91223cc23b0b16 0x125643087c501aa 0x1f1466483a50d85) (w 0x21841e187f110f6 0x1254405801b106a 0xd2e1a586108787 0x159c29181b3033d)) (q (w 0x67e0c781930636 0x63c0c9831b0b31 0xb044f8419f833e 0x63c18f819302f6) (w 0x3843ee41b38c0e 0x17644958853095e 0x3860d9818f0c0e 0x17b401481cd1079))) (q (q (w 0x64c00c85db10a6 0x38415e87cd063e 0x3860cf818f0c0e 0x24320c7c6db0061) (w 0x143b6842709a2 0x1b7426686cd0fba 0x3860708609033e 0x24a20cfc1cd0501)) (q (w 0x71a0d9c92b0976 0xbf44f7824d06ba 0x71e34c86df05f6 0x207c2b988a90ee1) (w 0xb06062897c8503 0x1e603c829b0659 0x8520a2c1d10289 0x7c43bd421581b6)))))) (q (q (q (q (q (w 0x159c1d48b9e8637 0x134422f88c8865b 0x125600d82a886bb 0x2e600880b909e9) (w 0xba215fc4d1057d 0x7da24fc4d100c2 0x64412c41f78672 0x6442aa42598326)) (q (w 0x294c13c41918326 0xb0a267c4d112f6 0x64c24f40db81b6 0x1c35b837a8587) (w 0xc8e1918a7e800f 0x3a9a24fc5e50d25 0x9c411a80ff150a 0x46c29a814f1a96))) (q (q (w 0x152c19b84bb0ed2 0xf4c3bd87770bea 0x2d4c0a2876f0ef2 0x1d6a07fc43d09a2) (w 0x4fc0e482430166 0x11c0188773028e 0x51407f87690236 0x2d4c21e83d30a52)) (q (w 0x2ce3bd84d10eba 0x2d4c0598a510a51 0x2d4a059c43d09a2 0x235207fc4d1008e) (w 0x14a2059c0b30bc2 0x13445a9843d03a2 0x37c43bd414581fe 0x13443b481450236)))) (q (q (q (w 0x52c1bb8264829f 0x53c26a8cc9075a 0x46c0b18649122a 0x1de421e8607028a) (w 0x13445a987690ef6 0x74433c40b38166 0x2cc223801f014a 0x51621e84d116a6)) (q (w 0x176407a414f9bb6 0x227434c8b1c846b 0x7444fb83190ffe 0x53c3dc80470bb2) (w 0x2d4c21e814510aa 0x562132c0b309a2 0xa8450941598c0e 0x5640a5856b01ee))) (q (q (w 0x1ffc4fb864713f6 0x1ee407f814f03a2 0x9940598b53087a 0x2ce268814510aa) (w 0x3ac4130822f03a9 0x133405940ff8352 0x17fc0e782c68167 0x1c9c166859b09ca)) (q (w 0xa3424e8483189a 0x1e6409a88e6828b 0xa3442b80a51d96 0x217c00d882710c2) (w 0x39ac42d414b89a2 0x21542ec814a829f 0x4743e1414b89a2 0x73e059886b02b3))))) (q (q (q (q (w 0x292c125867f0dbd 0x3cc2be813c83a3 0x3d405981d1093a 0x6aa079c28d0bb2) (w 0x1ee209ec8af0da2 0x4f432380f313ee 0x73c079c0b3051a 0x35ec296413d880e)) (q (w 0x2cc25a81450782 0x6c3d880910f86 0x5145b387be828b 0x3246ee87b90f86) (w 0x177407a813d018a 0x2cc268814b0bb2 0x1b4429f825c827b 0x191c3f681459232))) (q (q (w 0x207c40489f70062 0x177408d801f0f86 0x99c14187968297 0x1ec20d5c341147e) (w 0x3cc0e7c82907fe 0x3d40a581ab0062 0x4f400f811b0bb2 0x141a079c4d10166)) (q (w 0x24268816705a6 0x4f6146832481eb 0x2cc268815910bd 0xea4564824e8297) (w 0x196411d883904a6 0x3cc0a784d1014a 0x134400d8827051a 0x210c397414f8296)))) (w 0xf742e3859b0b86 0x351c064828d1662 0xacc0b3080e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,15034212505),(3,2804242887868810346502),(6,1376391),(8,16913195123),(9,1376395),(11,9187550532426626703543),(12,107214867447922),(13,1581239),(15,14362787926),(16,1013431426757615810),(17,8302030246898474434674),(18,1121499123834839191),(19,139101979623539),(20,9150621010532305518689),(21,122059884339231),(23,126456052375695),(24,139102583791803),(25,127008022519922),(26,896319142465953906),(27,7784922363703475781654),(28,337597330872685196375414577780280005869703),(29,123707273224246),(30,12618117938603604238358),(35,2039994),(38,126456320385126),(39,9187428918740993122419),(40,999914576332726352),(41,626472924513693461712236642456),(42,15975330763532558155807),(46,136351925076083),(47,12618608874393092939858),(48,122058274218099),(49,292766964349485094),(50,63173790386643718173278354),(51,15054128499942016950360),(52,118209714733110),(53,614086269754220192650973413528),(54,463918595341279254),(55,1292580925502464031),(56,9187514500331541938241),(57,4612231018311381049395),(58,1040450824625995890),(59,990910679707304050),(60,1139547610426040489),(61,1139534413803233425),(62,623991300118711864744724389910),(64,1179791),(65,15101214925),(67,999914572507381791),(69,307042076661072441721976324130),(70,75263934305749616066535569),(71,15033565265),(72,1116976274834137118),(74,16912957555),(75,68008977255345157205909527),(77,1139531665628430507),(78,849264348114804446113095409689),(80,1008912432088178718),(81,119309226369078),(82,14362820694),(83,65289816507427531120648328),(84,11437526309087280939033),(85,3689785714487662493727),(86,1035946122198278258),(89,14966521945),(90,1139547605325471858),(91,76170812696472136844492817),(92,76170628638938691372294174),(93,139103321661585),(94,4362534954),(95,74961333740315296645193758),(96,1013393482733314071),(97,138550948626460),(107,1360193202955943974),(109,1035946122064060530),(112,94018043199622),(113,75264413966151874183348393),(119,9150593984536695742522),(120,138555109081203),(121,9150593989482216579097),(122,1040454121751142514),(123,1612345848116207671),(124,7158178974346951868550),(125,59380138213441),(126,8486344548204063932530),(127,108210298300753607003660310),(128,139103322128538),(129,12618117929805699014681),(130,6912868393),(131,616562149832817967101484728465),(132,122059549524083),(133,1035946125889290374),(134,1121496924475826326),(136,931042139757982528364947710013),(141,117659959230487),(142,436897548205285401),(143,138551351017521),(144,126453501706289),(145,116561857282242),(146,75264413966151873377673330),(147,9150422813657874776121),(151,102265051635847),(152,963871486468358167),(154,97020872361594808242454557),(156,68010268644552503817937049),(157,57179302658065),(158,463044887513605116125365133337),(159,53331280257046),(160,8302034753246343700633),(161,75264635291046463315312792),(162,127243685661941273557655574),(163,102816283107359),(164,6862796847897752903769),(165,9150589446847778791449),(166,9187519002831188582569),(167,614085967559519134759411957785),(168,1017931725836279922),(169,138550948528144),(170,999920077984972914),(171,9335065930523223466099),(172,4685791282985502354755195505401881),(173,4464359791307088150553),(174,3579082725447916797974),(186,436896994691325974),(189,124258908258418),(192,100617193595030),(193,8265145753302100082719),(196,3691274262),(197,196828017123363),(198,126458267099283),(199,139104194404539),(200,76171477094560799264915570),(201,124804368777350),(203,968374535333167168),(204,14905419600110310195234),(205,118210788769881),(206,1544801199621603384),(207,15101092026),(209,1013430876867412082),(215,10847144912192706764806),(217,139103120679098),(219,126458267345050),(220,1035930730914562195),(221,1116998272918429726),(222,1012731670813146649329471389730),(226,1860211499453399071),(227,8356649894051983043492197108645922),(228,116010692010099),(229,9150449853955188408377),(230,16980385987),(231,9150593972441799917632),(233,100955858475349576912601119),(235,127247965455200005283831830),(237,1121522766153703619),(238,123705326968862),(241,9298276029016866521177),(242,106115288473739),(243,1342104577746755594),(245,1013428126678753425),(248,123709487775768),(249,1342132616232787978),(250,1135012671697158205),(251,999917324843499591),(252,1950159254032228400),(254,1135033562417520711),(255,127006881923186),(256,138550948593688),(257,166030618214438),(266,8265109703064537874528),(270,7464223872398003729398358012690466),(271,15089887047994768236578),(272,999920077314154653),(276,138555109695602),(277,1139547609016713330),(280,75263934305749618281095282),(281,123708078497937),(282,16913260659),(283,9150620936306679857177),(285,102816619585650),(286,1121530462734835865),(287,102816350888050),(288,6863008513227921547287),(289,100067571810419),(290,3800466176178858934289),(291,166039141875750),(293,4464634536726975143992),(296,1139547610090487922),(298,26391097892886),(300,7932973730296428019826),(301,3837386685925720252447),(305,56524071293042587496341526),(308,1139516821147484313),(310,136903627317395),(311,999901933895573618),(316,116561924391106),(320,614074480144493365903556558903),(324,626472923997144089754567377065),(327,118761685926038),(328,166039141875754),(329,4464575989931013840921),(330,120960709116018),(331,56630687752209),(338,28991684678),(340,76473708689102436977524893),(342,55616823422429918951276689),(344,111230326025539921086251056),(348,1135029166250483827),(350,13087752307),(351,8302003213752549449842),(352,851263347063390239),(353,64986625812823191736893574),(359,8191327264458147045523),(362,309521584144363424252579815479),(368,1823976541990764550),(372,1017931725769457778),(373,1139547609419292786),(374,12349530280),(375,74961887327292795073855544),(377,977399330331181209),(379,108505704541424129696792624),(383,486424495964504081),(384,436897548205604886),(385,67102836166825372690341910),(386,58639802162356030572650642),(387,869298093518168209),(390,106115489947808),(391,1116998823077740696),(392,1117015867454496920),(393,842273747042017394),(394,1121502421899747473),(395,56631359111255),(396,8265105218154795892800),(397,118207701319704),(401,61151627521332319090861697391722627144),(403,139104597319885),(405,1787984033285242952),(406,1044962119358152818),(407,1013430875457847450),(408,1139538813930512537),(409,999917328266371207),(410,1139528917520498842),(411,139103053611202),(417,8486511180288147325015),(418,1747451636638908488),(419,1837523629186318408),(420,9150269664334052859934),(421,247603725516224686323537100806),(422,1116976276444995614),(423,128108541304966),(424,9298023790046486437952),(425,108207347195519275251580986),(426,129757875617906),(427,118761685311602),(428,1116976276981882910),(429,842273745968218226),(430,1013428127148810385),(431,1445724206372880413),(432,74961887327287297515978839),(433,1589806406549569565),(434,8191322754810400415879),(435,4362534950),(436,1121513967376064598),(441,15089589791726120427526),(442,14430134386),(445,181424519471114),(447,14942425704640249831496),(449,14351814606019314769930),(452,1504383700396720138),(453,130568453148416927244681254),(454,9150580471538992431218),(455,1099002567986659442),(456,15052993577442286829597),(457,106115422830749),(459,138553901662310),(460,17530678889124769464139782),(462,463918595744210999),(463,53198639723788536736989320),(464,15052993577442018426905),(466,15975330763531618607121),(467,1139534415347245250),(468,15504007282),(469,8154384206473894936712),(475,391858252256043039),(476,8191345276106266869906),(477,139104932790386),(479,29058670652),(481,9298122851646505230353),(483,299616249924657458117452578854),(484,124808731189362),(485,1013429227600052418),(486,123157785501792),(487,1121520016837673154),(488,1013426478418247825),(489,139104933027954),(490,1013429226861772953),(492,139104664330354),(493,74962182506741865597026439),(495,79169199677470),(496,12618090908207934595091),(497,157786898563120),(498,14295916658),(499,106114751537206),(501,16912957470),(502,963886882650996851),(503,14161174642),(505,544992186270670873),(506,123709823721632),(507,118211057238130),(508,6510280774),(512,864791192133902366),(513,1103499570611110003),(514,9335151509363584729282),(516,1121515618656944322),(517,9335174016915689980018),(518,9335115470120399896733),(519,15436898419),(520,121510599205058),(521,59380137992252),(522,121509458231453),(523,118761685434482),(525,76473708689112333052035187),(526,118207097659506),(527,118211057508499),(530,1121530462801936498),(531,463924093771833369),(532,1121515617918664857),(533,134152969150578),(534,8191318250108308570227),(535,67705454253609827691069505),(536,614085966415816465603772252190),(537,1441290432109838366),(538,12987516734273277886518),(539,58035154348203282918801439),(543,1017931725500735602),(545,113648177664765879021682744),(550,1017928977057505394),(552,9298276030116244635762),(553,1139547610761887858),(554,53332152672281),(555,1135009922716500082),(556,1466536),(557,76472749363838310507823218),(558,999918428382363802),(565,544992735355478041),(566,130857051963560),(567,12618469216075332902937),(569,9335052415876587913410),(572,846779546632380530),(574,2029367048982220718102),(575,623996741539576004203577925746),(576,136902151184519),(578,842273746773524594),(580,101167352045703),(581,8486502191785355919569),(583,111611772813446),(586,9335169517712699826333),(588,118761685827698),(591,113643639274780257918836761),(592,8191345279956436992115),(594,1139528916983570547),(596,76170591776977940905164954),(602,127005942538390),(606,8486344548204064079986),(607,9335174027360043810930),(608,544992185129943078),(609,123709421101171),(611,136901748514951),(612,7158165463545855164550),(615,968390482211733654),(619,36271648796553706417479720),(620,118207835979890),(623,9335169523761758806131),(624,1035927976699158551),(625,8302034753245873905809),(632,23757471843),(633,1401000),(634,8486515702033475453042),(635,824242854582894622),(636,292766963208503313),(641,123709890822338),(646,9335070436872905252978),(649,1013416579524960410),(650,106115288473735),(651,6863013045421294633075),(652,12618009843414642122777),(653,2398346976348290105366),(654,616561242880162815798276448391),(655,139104932765884),(660,11275534360),(661,139104932397170),(662,9335151500558900854849),(663,13282196222757367775272),(667,136355080093896),(668,6899902032168378056819),(669,68311208710241123220471862),(677,134705007009907),(680,846779544618819698),(684,436897548205482015),(687,1121502422637977753),(692,51512615428902368443526764086327394335),(693,8486511185788256059488),(695,22414934033),(700,9150449851753615007760),(704,9298276030114566692978),(707,9731907719),(708,134155586953330),(709,842274297670066290),(710,139103322177744),(711,846779546565165170),(712,842274297670320242),(713,1139547610761625714),(714,1139547061005811827),(715,139103322177617),(718,869295894964707473),(719,1121499123901980838),(721,569517102686610930967117299734),(722,8486344547652093395058),(723,1116992773347090489),(725,129755929460851),(726,1139547609687883890),(727,1139547609419415666),(728,1139547610426032242),(729,9298280535913015861363),(730,999920076105867378),(731,544992186270933072),(732,138555110105300),(735,846779546498056307),(736,6936818045460558168178),(739,134155922456690),(742,124257096065138),(747,9335174024059965218930),(751,224308694499386),(756,842273747041992818),(759,8597218688323234226386),(760,101711335882817),(761,138554908500083),(764,544999333566095416),(774,53332220059704),(775,123709890707571),(776,14315123789751604543522),(777,2312442300355490579888528234397714),(779,127558852329586),(780,15089887040847405711394),(781,8301904116411758010391),(782,468418346074177584),(783,3514655),(785,846779546565034098),(786,103375628089502813068115986),(787,1121514514984001650),(788,20267221009),(791,1121520566325100658),(792,3547409),(793,14647165183078376472610),(795,103371348841231314441519126),(797,544992185599787056),(800,4543774792309250191219802957250696),(802,8486502173637977514081),(805,1013428123927109746),(806,842274297670353043),(807,14794739135668052885538),(808,2434136757675242939008448914014232),(809,122060556353675),(810,217711624732730),(811,219910647988282),(812,102816619257970),(813,3186983),(815,3186987),(816,3219755),(821,53332219781142),(824,3481903),(826,57179973746726),(834,105565599457344),(835,1116998270905163831),(837,1004414329884655786),(838,35738087579674),(840,4362559519),(841,13872496542762075086873),(849,3547457),(852,3252579),(857,3285347),(858,3187019),(863,43985431420954),(864,3514703),(866,3187027),(867,197369250193495),(870,80273610948638),(871,3383639),(872,3449175),(877,1949911),(878,1035908187906162790),(884,16912375838),(887,8191345217275750178847),(888,202317387800593),(890,23624130657),(897,1116972981198831736),(907,1139547057717338269),(910,455610297245877810543606251656),(915,4464634536726975152184),(917,238053931401242),(921,1139532765072941213),(924,126457998663827),(928,3383631),(932,16912957608),(933,13023667059206975119382),(942,9298122867041077305433),(950,684627416971264024),(965,292766963208470545),(970,26391097892890),(981,40686628102170),(996,819735405792378934),(998,837749804301860922),(1000,864771402066083904),(1003,534854175943384603354314457224),(1004,8781695141208057888977),(1006,1008886590141939808),(1014,1116998272919207993),(1046,8486367065094702366742),(1053,999917878961627271),(1055,183625354764305),(1056,544992185666773048),(1057,29058392086),(1063,138551350526011),(1073,64986847178257875573334160),(1083,463918595878346783),(1096,12886081585),(1099,13577668408551643340880),(1100,3383655),(1101,292764215570325529),(1102,3383583),(1103,12618036865013211652127),(1104,193529079595038),(1105,396364600662286358),(1106,1117019166458323040),(1107,9150621011629736509529),(1109,292764765326139418),(1111,3449209),(1114,4827785482278861670450123669446678),(1115,9150593986187708997784),(1118,3383599),(1120,13208985775941825642526),(1123,23689682966),(1124,8302034751047320739985),(1126,544992185599524881),(1130,138548666589208),(1131,436899745081057305),(1132,3547423),(1134,1360143716006101034),(1136,139101174456488),(1139,21475369016),(1140,19260588070),(1146,999917328803635350),(1149,8191327264457543311495),(1150,157233854013465),(1156,292766964349394966),(1159,3514721),(1162,3481935),(1164,3449143),(1167,1121502421430042769),(1169,468410099132923921),(1171,237501491314705),(1174,3383607),(1175,252231818252902422),(1177,2398324453952576495638),(1179,1544765462205054998),(1180,864770300272181286),(1182,252231818252902425),(1183,2810143),(1184,3247018808625449877526),(1186,2547999),(1187,1589895470011703334),(1191,3547439),(1197,9150593984536427307062),(1199,9150593972441799458873),(1200,463901551635980313),(1202,15973753047),(1206,1139516821147631770),(1208,544965794031984665),(1212,67103315912804819283296390),(1213,122060220686486),(1216,35738154827814),(1222,463901001544712214),(1224,138550747488286),(1228,1612355193964904486),(1229,292764765326139414),(1231,26390829457430),(1232,1035930179346415643),(1235,3481969),(1236,8486466144289054720050),(1240,1441218405574606903),(1243,138555109621880),(1251,35738154827818),(1254,1612345298024710199),(1256,102264782872600),(1259,86749762600709384632279065),(1262,59380607754282),(1265,38484987559953),(1267,999920077649698963),(1269,139102985756733),(1271,23623114840),(1274,138553499009120),(1275,157236001497113),(1277,3449191),(1282,7084297404314104045593),(1287,6789194545579405934697),(1288,4612231005115496538168),(1293,122059885076619),(1297,18438295717155610424459286),(1299,40684010815505),(1303,1121496924475957398),(1307,1013431976714641568),(1310,1121530462131003561),(1311,12483190814),(1315,139103120760986),(1318,139104597319868),(1320,136905573990569),(1321,999917328870744214),(1323,8154384215269987958920),(1324,3247018815222519644182),(1325,122059885224090),(1326,851278746333962378),(1331,252231819058208790),(1332,1441220604597829661),(1334,3579060207452397428761),(1335,3579064714900986707990),(1338,436897547735523354),(1341,139104194674893),(1343,23623114844),(1344,138552827338838),(1348,3209985700644520189978),(1349,396364601467592726),(1350,3579064711049407315990),(1352,3247018808627060531226),(1355,8264789916147328999446),(1357,100616656593031),(1359,1071980969685639307),(1360,869291496448458889),(1369,4612122915974116999197),(1370,999917878962176135),(1371,1121530462130856089),(1374,1121523865061089449),(1378,1288077325875011610),(1388,7084369463005371957271),(1389,1892574),(1394,139103389196475),(1396,128108541313191),(1399,122060556353741),(1408,12618117929806504124441),(1413,4464580488581832212536),(1414,869297544366366874),(1422,175926222970905),(1428,1139532765811146906),(1430,22415155274),(1431,911200341774165260861761716313),(1432,544983389170819097),(1433,103674724075314193145274424),(1437,123709823844512),(1442,122060555313227),(1446,999917328870269063),(1449,1117015867252736089),(1457,122060556165259),(1459,4464630036426218209367),(1464,8781690634857973473415),(1466,1139516821147566234),(1483,1585335794821365789),(1484,1135037963149484234),(1490,122060556288083),(1500,1892567),(1501,16911917086),(1504,1139540462862344349),(1524,1139547610359202005),(1529,157236001693727),(1541,1585333595798167632),(1555,968375087236694151),(1556,468427693466714160),(1574,4464548965583463874585),(1579,12215189558),(1585,396364600662286361),(1586,6510280778),(1592,67707852753721205614714937),(1598,4827785482278861670450123736801302),(1602,873796744135131270),(1604,8486502191235264069766),(1609,8781690634857772138630),(1610,166033168457776),(1611,1139516821147631786),(1615,102264245534769),(1623,4362567722),(1632,10588822942266880737311),(1635,202317119225873),(1636,183625354764368),(1637,1035951071812124711),(1639,15101173914),(1642,138554438860970),(1644,463919145969508377),(1646,22415155270),(1651,126449676247070),(1652,1376286),(1653,1657403834689257502),(1654,12886278208),(1656,999910180568653971),(1659,1035945574924869696),(1673,67103352950441142543122578),(1678,1657391190574424112),(1679,1657391190574424129),(1680,139100771664029),(1681,1139516821147680944),(1699,15503081502),(1708,1008925627905581208),(1709,106114214731921),(1715,1135033558256771143),(1717,183625354846295),(1718,869283245211238416),(1719,106113677271070),(1720,1135043460975263849),(1727,819740354534367366),(1735,1859752),(1740,9150548930945954291766),(1741,1693419988130259000),(1745,999920077112828061),(1746,869295893890867230),(1756,28790497368),(1759,9187491977930661314694),(1765,1139544861982597307),(1767,138553498427488),(1773,15033761888),(1774,963872585039691799),(1775,963870386016215063),(1776,8486186851288941322263),(1778,15436415078),(1780,463901001410404374),(1781,1117019163639873575),(1784,53332488216598),(1786,183625354764362),(1787,11437373169657520111647),(1793,21475369020),(1803,9298023807094353002650),(1806,9150688561780017922200),(1822,202317119365137),(1836,238050106335263),(1839,123709823795354),(1845,544992186270679065),(1859,23092294574102),(1861,94018377924639),(1863,76169410888060814953275414),(1880,1612345298024849463),(1884,20267409450),(1885,53332153016342),(1889,9150404794861318774800),(1902,35737886253078),(1929,183632468435031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575561 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efa0b3c455029d 0x5640b383c10526 0x59e079814b029e 0x59c3d880c90b45) (w 0x56400d80b309a2 0x52e079814b029e 0x284462685e70495 0x2dc413c414f851a)) (q (w 0x173453d83d90fba 0x181c1d480f50b8e 0x12ec3cd4159907a 0x2504599811902cf) (w 0x1ee426888550842 0xcfc0ac88668357 0x27d459883dd0356 0x1ee4064813d102a))) (q (q (w 0x134442a80f30166 0x52c414886b051a 0xad449b413d8036 0x191c19c8ac50a32) (w 0x181c1d481d7116a 0x31f2065c2830196 0x7a0a5c6070752 0x566268811b02ea)) (q (w 0xc020d5c13d0f5a 0x7566a381d199ce 0x11ba125c5590f85 0xa0c065814b013a) (w 0x27401e881a8197 0x93c3a589ee849f 0x7542f082830196 0x52c19c8c628197)))) (q (q (q (w 0x7f4631414b8506 0x92c06583eb0296 0x134408d801f0166 0x32e0d5813d01e6) (w 0x4720a5c4271009 0x4f40ac411d8166 0x1c9424f84da83ab 0x1464367809d0dbe)) (q (w 0x7543e18d4719ce 0x134400f80f30166 0x6ac06582ab027a 0x40c2858866813b) (w 0x1b440eb85c50152 0x2a614188af1232 0x2a432381630f71 0x46c04e87ff10d6))) (q (q (w 0x4f400f80f30166 0x19aa04ec4cd09a2 0x1dec3b480a98166 0x2a7a065c09d099a) (w 0x8e420780f9091e 0x9ac25a848908b2 0x46c06286070262 0x2cc30640f389a2)) (q (w 0x9c43b984cd0ef6 0x1ddc06589d101e6 0xc5c3c04131813a 0x17341ed876c827b) (w 0x27430383a901ea 0x1de40598131027a 0x31404e84cd0ef6 0x32e26880cb0236))))) (q (q (q (q (w 0x2cc3b4811b0cd5 0x32c266877b0036 0x1e6204ec09d09a2 0x2a442a40cb9566) (w 0x3ca054c4d1099a 0x7c04e80a906d2 0x2a62688839014a 0xbb207ac0470139)) (q (w 0x5e2688607002e 0x474054407980f2 0x6ae66c88668263 0x2cc266813100f2) (w 0x4c611a80a9013a 0x27dc13d81450c8d 0x178408e83190ffe 0x4c426680f509a2))) (q (q (w 0x8d405980a90192 0xd6c26380e88153 0x274115848d07de 0x134400f80a50476) (w 0x68413180e881eb 0xda4263859f04d6 0x7c052823b013a 0x32c22b413189a2)) (q (w 0x9c442a80f50252 0x3141ad826b099a 0x294413823b0262 0x2a405984d1003e) (w 0x3d6295809c8197 0x5e04e80171bc9 0x376a098c3e50c5d 0x5e2668017084e)))) (q (q (q (w 0x19340f0821900c5 0xb340d0818301d2 0x131c23c859f0b4a 0x5c0a6829b008e) (w 0x32c266809d09a2 0x1a2c23640178152 0x181c6c7845909e6 0x181c2998124828b)) (q (w 0x474065412589a2 0x2a40a281250ad6 0x27400b84cd008e 0x1eb413d860c802f) (w 0x13343dc8ce9029a 0x1ec4268809d0166 0xa6c07940a9802e 0x33a41e08a6f0236))) (q (q (w 0x1edc3da8ce7008e 0x27405984cd0f72 0x32e26880a9002e 0x3d414d81430a59) (w 0x27405984d107a6 0xc02079c4cd0f72 0x26446748a2f018a 0x1ee404e80b301e6)) (q (w 0x13443db8ce7099a 0x2a406580170f62 0x339c1e08a6c8197 0x7c26687ad0f72) (w 0x2a400b84d10196 0x2740188046802f 0x2a600b823509a2 0x2a402381250289)))))) (q (q (q (q (q (w 0x6c0ac40a9813a 0x7c05981d1002e 0x2a400d84d10236 0x6ac3dc40cb802e) (w 0x7c05980a90196 0x133426880170036 0x236408d8162802f 0x27bc46a86eb00f2)) (q (w 0x13443bd809d0166 0x2cc09e80170ed2 0x5c3bd84d10ef2 0x274092852880f3) (w 0x1932054c079002e 0x1db451781a11d16 0x196411d84c70b22 0x274294829b008e))) (q (q (w 0x1e603c80170ed2 0xcfc03c811b1145 0x2cc3b480a90f02 0x133400b84d10ef2) (w 0x6141044005800a 0x13340024017830e 0x1e606a8240800b 0xbec17c82250af1)) (q (w 0x2a6367805e813b 0x11dc2148563097d 0x32e1e08c0a8167 0xd1a079ccc117e5) (w 0x71c2bb40f58896 0x1456d411d8782 0x13ec27e8570824b 0xed425184dc827b)))) (q (q (q (w 0x19e1d08066828b 0x5360a282850c32 0x1a8409a890f1815 0xe0c46341358782) (w 0x4de09b811714fe 0x574546844f0721 0xde422780f482b3 0x5641c186bf14ea)) (q (w 0x88c10f8611026e 0x26c417e82db05ae 0x4de002860881eb 0x9e4273836d0fb1) (w 0x159c2578a7b00ea 0x15203ac0050752 0x3440b141598432 0x57626c80a481a3))) (q (q (w 0x8a20c1c1850405 0x145a0d5c0050366 0x37410c86750342 0x1dc429386450016) (w 0x1440d83c10526 0x1fd40e580f4838f 0x1843c88135038e 0x205c02e85e10782)) (q (w 0x177400281250f96 0xf0c3b240f5879a 0x3d607a8094838f 0x34742bb81fb0115) (w 0x149c143828b05ea 0x177409385f88117 0x18042cd804d0a4e 0x2220eac0950c1e))))) (q (q (q (q (w 0xbfc38d81330c62 0x1d3c1e28225198e 0x180c2ad81d500f6 0x1843c8860f059a) (w 0x149c2ee82bd012a 0x1712044c005009a 0x22bc4d38d9b165e 0x149c17c869d0d3e)) (q (w 0xe944934133800a 0x49c03d82190e9e 0x1f2c29380890266 0x183c04a82bd102e) (w 0x49402e85dd009a 0x1802026c68501ea 0x17616686030222 0x5bc1e883f500d5))) (q (q (w 0x14262807b03d6 0x226257816680d7 0x8646fa80550d85 0x191204ac7cb102e) (w 0x205207ac00501ca 0x4040628377027e 0x44c1ba84d907ee 0x11141fc41119042)) (q (w 0x125c1bb8094824f 0xcfc0938815095e 0x29440d88210226 0x494026881f0222) (w 0x57204ac691000a 0x32a088c0c501aa 0x243c19141278dbe 0x1a84225844f134e)))) (q (q (q (w 0x149c4d88b0b0d3e 0x1ec3af415d8782 0x146a0b3c8670f02 0x12bc0d141d59446) (w 0x150c20684ce8347 0x11cc16683b906fa 0x294c05689b1066e 0x1a417484d9082e)) (q (w 0x2b600281b306ea 0xee2015c0050055 0xac40a84af03d6 0x19244d38e3d0e9e) (w 0x634293800502c2 0x206c40f81ab06ea 0x13c4359865683d7 0x58432389fb06a6))) (q (q (w 0x206c0f580a5067e 0x254092868d103e 0x1a4441041eb809a 0xac43541eb83d6) (w 0x754015881483f7 0x7ec13e80ad018a 0xdd40b0889d0d32 0x127403b40ad80d2)) (q (w 0x80e4f78a7f087a 0x140d981a30159 0x2ec66e886a815b 0x75441f86871d86) (w 0x220440f8809067e 0x192448a81eb024a 0x752111c09502be 0x89640a87ff12be))))))) (q (q (q (q (q (q (w 0x1dbc02e84e30139 0x87a02ec005100a 0xbf440b85df0492 0x9f44d881d51512) (w 0x89425789d700ba 0x1b7c0c582230196 0x22bc4fd89a70d32 0x57c3238649113a)) (q (w 0x49405680a500f2 0x1340d981eb012a 0xd8c061405d800a 0xa5424e84b909b6) (w 0x118c179886d06fa 0x2943c38417087a 0x75406280d5018e 0x2224429880b04fa))) (q (q (w 0x2540f5805d1042 0xe043e6405d809a 0x13641fb818d01ca 0x80454d8748812b) (w 0x27d40778645029e 0x44c04a80a5103e 0x18da04ec0050bc2 0x1b432383770da2)) (q (w 0x2940fe881b02c6 0x142f08113012a 0xe1402c800680db 0x54a003ccc90762) (w 0x1c36183a50466 0x1b404f8ddd01a6 0x25405281fd013a 0x205c0d585e10226)))) (q (q (q (w 0x189202cc81b0f96 0x1ad4362837b0006 0x1eac6648385068a 0x192448a86470da2) (w 0x17ac68f406d82be 0x22744d386991c06 0x1640b0881b0c92 0x13402e8125103e)) (q (w 0x256069800680b3 0x16602e85db00b1 0x27606f80db0585 0x80414085e71899) (w 0x178440a84cb013a 0x27624e87f5103e 0xce434c889906a5 0x840fa84991362))) (q (q (w 0xe040db809d0962 0xfdc0aa8a5b09de 0x4941ba82e909b2 0x2044026805d0bc2) (w 0x44c02c87f5103e 0xb543934021800a 0x207c40a80ef1422 0x504100409d814a)) (q (w 0xf741f28b3104f2 0x1466784b11cbe 0x18941b986ca815b 0x24b46fb81fd035a) (w 0x45472c86990dae 0x2b40fa87911362 0x8405280d5013a 0x13402e85e10226))))) (q (q (q (q (w 0x206c40f87cb1022 0x1640e587f5024a 0x179c45784428043 0x57c04ec51b0c8e) (w 0x16401081cb00ba 0x12e43c840ad824a 0x20541be8ab3052a 0x1dc421e846305e6)) (q (w 0x2b406280c7082e 0x1fd4408805d009a 0x2b12056c0590396 0x2b405280d5013a) (w 0x1743fa81cb0042 0x1742ed812500b2 0x1341ba802a8043 0x20cc1e085b7014a))) (q (q (w 0x844148125105e 0x1762248c6280b3 0xcbc3c9816b0ee6 0x27641281130232) (w 0x1dcc06484491281 0x2744f187510176 0x12bc0d180a519ee 0x13d204ec80d104a)) (q (w 0x2b6002837514a6 0x2034026809d109d 0x8402c81251066 0x253c00b80548043) (w 0x1bac46c81d2809b 0x16600286df0e82 0x1adc1d7833d0655 0x4fc324837b122a)))) (q (q (q (w 0x10f41dd409d82c6 0x506023802081df 0x27720a7cb99092d 0x62e10c89c713d6) (w 0xf4c20585ef0b9d 0x140a0d5c00506ea 0x144a0d6c4e91192 0x5e40d641b382e2)) (q (w 0x1457741ad800a 0x41c2388502836f 0xf5a083c005035a 0x72e00284eb146e) (w 0x23a20a7c005029d 0x59623e81650566 0x80a0e9c4bb1781 0x1b7c10141d5908e))) (q (q (w 0x7d6089811083d7 0x263444e86df03a9 0x49c44041d582c6 0x2945f9898d113a) (w 0x7d415a804703aa 0x219a093c5dd056e 0xadc0fa8127131a 0x1e1a093c5dd056a)) (q (w 0x6dc2a182f303a6 0x74e1ba8415052a 0x294c0e9812f1911 0x4441748375082e) (w 0x25ec06381250036 0x1406a80a5018a 0x80a088c5db0bba 0x57c44e86df0bba)))))) (q (q (q (q (q (w 0x37aa00cc5dd0032 0x227436f81650196 0x11c00c80a502be 0x6466581648033) (w 0x49400d81270222 0x256c03c866a8033 0x643ff8069014a 0x6600d85dd008e)) (q (w 0x9e40b9804b0fad 0xbcc1f883e9193e 0xf04084802b0cea 0x149c40a881100c2) (w 0x206c0d48047103e 0x35405280c5024a 0x6c3fa80c70ee2 0x1302025c0050032))) (q (q (w 0x29402583c103ee 0x207c40a80c501aa 0x6c3fa81a9008e 0x1409280191036) (w 0xe1c02d809c8097 0x19ac743813f07fa 0x205c02583c11be2 0x6c3fa81a9102a)) (q (w 0x6609280191036 0x13b4274860f0045 0x30430d80a508c6 0x1fd4408801901aa) (w 0x40a011c0050036 0x8cc3b8404b833a 0x6a44cf8971193e 0x1fd4023881f0046)))) (q (q (q (w 0x49400d88111036 0x2b405240238032 0x6c062819f00f2 0x54a030c019024a) (w 0x13d40d1835d016e 0x177403085db024a 0x1e600c819f0046 0x10f454882a903f9)) (q (w 0x12c40d984e90226 0x11c092801b02e2 0x2760028019033e 0x268406180890ddd) (w 0x6426981250232 0x20a044c005013a 0x13a40e5843d006e 0x3c4c1cb4037800a))) (q (q (w 0xdc25684af0272 0x67c09281770466 0x57c32489150032 0x18403c80a50112) (w 0xde00280230bba 0x124c52e8543071d 0x293420283e50ca6 0x13a451b8e1d08f6)) (q (w 0x2de00284af065e 0x1d7c5808b45144d 0x1bbc00288810f02 0x1b4425780b702f2) (w 0x306002815f0c8e 0x26dc0fe81030401 0x191c36880370182 0x29404e808902be))))) (q (q (q (q (w 0x184023812500f2 0x640cf80230bba 0x1e60d6874c806f 0xcfc4a089e3087a) (w 0x1a43c780a50232 0x67c01b88050076 0x18400c81250036 0x17a00cc0230bba)) (q (w 0x72c21e8395174a 0x1400d84e909d6 0xde00c8a3e8047 0x18600283f1059d) (w 0x226101894705d1 0x149c04485b70149 0xf046a387bf0036 0x643d640898032))) (q (q (w 0x1e8410d8c94813b 0x9d430c40c18e8a 0x1efc0d480888187 0xdc00c87b50f86) (w 0x1ee2044c125008e 0x351a044c0890032 0x1421c40cb947e 0x446002843a8213)) (q (w 0x23d208cc00509cd 0x1424b4127800a 0x54e002849a825f 0xd920b2c00512f1) (w 0x1452d4171800a 0x6ce0028a46833f 0x2d8a0e5c0051569 0x1428641d3800a)))) (q (q (q (w 0x7d600289e683ab 0x11720fbc00508b5 0x1423941fd800a 0x87e0028b288403) (w 0x286a111c0051a25 0x145a64225800a 0x8d60028cf08453 0xae2120c0050b69)) (q (w 0x143224249800a 0xa600280288497 0x20ea127c0050605 0x1447d4263800a) (w 0x99e002833284cb 0x12a2140c0051b45 0x143774285800a 0xa36002851c8517))) (q (q (w 0x232149c0050859 0x14245408d800a 0x1460028050852b 0x21a154c00508fd) (w 0x1409c4087800a 0xace00284a08273 0x88201cc0050071 0x143994221800a)) (q (w 0x9be002826e856b 0x552118c0050461 0xa5c0524005800a 0x1ed403d8747057e) (w 0x2da0aac0190f7e 0xdc24a81550346 0x68a01bc0190f6a 0x12a05bc0190f6a)))))))) (q (q (q (q (q (q (q (w 0x2dc052844919ce 0x5dc3b48283147e 0x1f0c3df8527006e 0x157426b40378032) (w 0x6c044809c8097 0xfac00c80cb006e 0x643d680470032 0x36e439640198036)) (q (w 0x1e2201bc5270b8a 0x57403b82d10976 0xdc21e84450f6e 0x1ed43dd87af147e) (w 0x1ec43df87c30f72 0x94c00c80210376 0x6401083eb0bc2 0xce406281108113))) (q (q (w 0x24b444c825f139a 0xf7c491409d8352 0x1e241ec806b0e8e 0x4cc16682d1149a) (w 0x1ae25787b50a4e 0x1ebc04483eb147e 0x840dd87b10f7e 0x672044c2530032)) (q (w 0xe2a052c1030892 0x2de29388e70d46 0x1f0a052c33f0149 0x22600c80210112) (w 0x222065c28919d9 0x5043d74089808e 0x5bc04641038032 0x2260928088811b)))) (q (q (q (w 0x4ce0d085250c2d 0x15c2071c53301c5 0x156c10e41558432 0x5be19c810882bb) (w 0x156c48786f508a5 0x67670184130d42 0x164c24e855b01f5 0x1ee40ce82cd0b5a)) (q (w 0xecc44b40fb8f62 0x219c5a9842e833b 0x640a087ac843b 0x177408140898112) (w 0x640a087b08207 0x149c0a48c28856f 0x1efc1e087c30052 0xae648782028293))) (q (q (w 0x8640a480fb1775 0x5043d787b91a8e 0x640818089056e 0x5060fc82a48113) (w 0x62c38d82af077d 0x1ac048807b19d6 0x2eec2938219095e 0x1f0c3df87af0f62)) (q (w 0x40c04480190042 0x1a443da4021808e 0x6401088251022 0x4ec3a34019824a) (w 0x11e0a280668043 0x220a033c24b0fb9 0xaac00c406b838e 0x40e0c780188113))))) (q (q (q (q (w 0x620a2c7170031 0x7a400c41498726 0x4b609680188317 0x62095c12b0031) (w 0xb8c00c41298252 0x71e1638018831f 0x620f4c2c90031 0xb9c00c42a5858a)) (q (w 0xabe16580188557 0x620f3c08903cd 0xb9400c423b8476 0x8fe11f8018856f) (w 0x6211cc2390031 0x113400c42bb8576 0xb0e2428018857b 0x19520e9c1d30031))) (q (q (w 0x22432b42c58112 0xb2604485de858f 0x62165c4bd0031 0x75400c42cf95ca) (w 0x7d60fa801883ab 0x62168cb750031 0x348c00c42d38a76 0xb5e2a8801885ab)) (q (w 0x62171cd210031 0x89400c42e58b02 0xb9e2af8018844b 0x62174c58f0031) (w 0x8d400c42ed8b22 0xbd66e58018846b 0x62050c0a10031 0x90400c42ff992e)))) (q (q (q (w 0xc0604483988483 0x62181c5a50031 0x385c00c41b98372 0xa0614080188633) (w 0x62191c5e90031 0x2c3400c43258b7e 0xcbe31180188657 0x62199c59f0031)) (q (w 0xd6c00c4025804a 0xd062e08018867b 0x184a1a2c5390031 0x51c00c43478112) (w 0xd4e4708018828f 0x6201ac0350031 0x10ac00c415182a2 0x3f607e801886b7))) (q (q (w 0x621aec96d0031 0xc400c43638cb2 0x25e04b80188063 0x7ca1b2c58b0031) (w 0x129400c40898112 0x9a6134801883e7 0x62110c2210031 0x131c00c40f981f2)) (q (w 0xc4e189801886d3 0x62182c3050031 0xad400c436d883e 0x9be1378018856b) (w 0x621b9c4570031 0x12ec04d401988f2 0x1b7a04dc2ab056a 0x2a660584450152)))))) (q (q (q (q (q (w 0x23c05488771101 0x10fc15481908153 0x111401b42a986ea 0xde3df87c30376) (w 0x220215ac5b30665 0x256c22287c3113e 0x21b202fc01f00be 0x19c381406b80d6)) (q (w 0x202c16f82fa80cf 0xbee3fb803b0f1e 0xbda1bcc07b0e8d 0x5ac59d437b8a4e) (w 0x46c230841682d7 0x20fc3a84383818a 0x2fc3db4385905e 0x4ac09686dc817f))) (q (q (w 0xe4616681c6871f 0x1ffa068c0d10695 0x1164157434b8ad2 0xfbc1c682408727) (w 0x2bc005810a8483 0xd7401882430392 0x5b60b6830c86bb 0x202c44182970ec9)) (q (w 0xe360088a810bb2 0x5b61c6818f02d9 0xe560bc8aa1073d 0x4bc188826314ad) (w 0xa4a131c293050a 0x98c0d68ccf0796 0x90c070832b0082 0x356c113854d0316)))) (q (q (q (w 0x4dc279835d071a 0x46c127836084c7 0xe541b6801f16a6 0x98c005816d010a) (w 0x13cc1c682271ab6 0x4dc1ae818b0a9a 0x17643ae8c64810b 0x1b6c0a78dcf06ee)) (q (w 0x247c0bc8d5b081e 0x17cc0088142829f 0x53c2a68153025e 0xe346ad891f02f2) (w 0x2141ae84f30542 0x35c414180a4810b 0x176446a880b1106 0x42c00f8d5b01e2))) (q (q (w 0xd1400582af015e 0x86c09d40a585a2 0x17643b28d711ace 0x2bc085801f014a) (w 0xabc22c800b0392 0x2e04282d1068a 0x29614f81730559 0x1744528853503f9)) (q (w 0xa84057c1f50a96 0xd1415784590392 0x2e042800b064a 0x216149826701c1) (w 0x2464368805f0695 0x2fcc3fb405f803e 0x17c34e86471c06 0x73a02fc01f0862))))) (q (q (q (q (w 0xdb404287ed017a 0xf7424e833700be 0x4dc2a68153025e 0x17e0f082cd0316) (w 0xeda070ccaf039d 0x10c40a387f719ee 0x2140704143803e 0x127419b814306da)) (q (w 0x17c2a68585025e 0xb3415d818b026e 0x1534097405f83c2 0x17e02f84af026e) (w 0x90c11a85470b29 0x17e005805f054a 0x7c67b84370f61 0x35c413e825a810b))) (q (q (w 0x202c3e28883106a 0x440788a810bb2 0x17e02f800b01c3 0x27ec179816f1331) (w 0x3543378773003e 0x3a1c10480c5018e 0x20bc41987f70352 0x4040fd412f8f62)) (q (w 0xb3413e81e90392 0x22f434c8e0311ce 0x1c6c04541019d72 0x202402a80bd138e) (w 0x4043e38801100a 0xf1a045c2190bc2 0x1eb43e184010352 0x4bc10c808b0f7e)))) (q (q (q (w 0x22e02f800b004e 0x20a419c83c10981 0x31405d82f30212 0x96c4978773003e) (w 0x149c3fb81a9127a 0x16c02b86be8203 0xac0e482ae80b7 0x4043f680bb1052)) (q (w 0x1fdc0d485271272 0x9c3d8882f1066 0x1bc2013c05f0016 0x4d433281670112) (w 0xc044d3886f05c2 0x6a40d380cd00ae 0xd9c4cd88ab0d3e 0x61c2f0827d11ce))) (q (q (w 0xc9205dc2191136 0x2ec6f58981059a 0x9c045805f0432 0xf042c687fe80bf) (w 0x149c38d85770766 0x2014051880900aa 0x22c0c3805f1002 0x2da02fc0270432)) (q (w 0x1eb43e184010352 0x2c013805f0f7e 0x33b2013c00b01c2 0xcd41478279009e) (w 0x3543b9801f0852 0x1fdc0d980c5018e 0x1614065808480bf 0x191c138891904c2))))))) (q (q (q (q (q (q (w 0x6a402f8163125e 0x2c3d8882f0fee 0x7a02fc1b3004e 0x239c138828917e6) (w 0x19cc45e861f0d32 0x22e10c81b311ba 0xb6c08a811701a1 0x187c4e3879504e6)) (q (w 0x26c33980bd0f42 0x22c3f2886f1d72 0x9c0f084f3037e 0x2602045c05f0432) (w 0x95205bc2190722 0x2ee10c80bd04ae 0x32e00f826d0689 0x175413c83311995))) (q (q (w 0x7bc138821f023a 0x2274484899b059a 0x2ec0658bf301aa 0x1343c0871b0852) (w 0x6140d4886f1136 0x9c2dd808b016e 0x22e02f82190366 0x66400f80d305c1)) (q (w 0x45c04f82db0512 0x9543c78271049a 0x26c05e89c70f2a 0x9c0f08c57037e) (w 0x1f1c02f82190366 0x271a04dc08b1002 0xeba05dc2190722 0x42435c83390712)))) (q (q (q (w 0x1a640628057038a 0x864473899b1156 0x7c14482710197 0x165c3ff40cd8f8e) (w 0xe4c0668d6b1992 0x26c02a86c30176 0x1f1c40088050146 0x8640d980270116)) (q (w 0xddc6fa408b80be 0xa24027801f02a6 0x2c7413c82710ed2 0x1b0434c821f11ce) (w 0x33a433988bd059a 0x9c0f088dd00c6 0x6a402f82190366 0x2dc04587ad0f7e))) (q (q (w 0x22c3df87ad0352 0x3546f4402780be 0x202c08f87c51106 0x9c0088a810bb2) (w 0x161423e400b8016 0x359c0d480d5076e 0x3fc21140279016 0x220c01387c4809f)) (q (w 0x44c2ec80111502 0x5cc13440278016 0x10f40d688a680bf 0x1e040ad857f0d26) (w 0x90c17f408b80be 0x2de10481e10137 0x72c2a084870c05 0xadc0188409064a))))) (q (q (q (q (w 0x1e540f083248177 0x2ec6f5808b0242 0x2dc0d4838f026e 0x191c32488af0ce2) (w 0x103c15b82cf02c2 0x1a1a045c12b0226 0x90c0a340cd82e2 0x22c095882f01a3)) (q (w 0x3ac2069c00b004e 0x34c0d4847d0b06 0x2b1432389fb01aa 0x155a070c00b0226) (w 0x342488a3d0bee 0x2fa40e58279064a 0x3fe20782cf0812 0x266408083390199))) (q (q (w 0x8643e880ff1066 0x81c104889103c2 0x27ec33880d30352 0x7c0b086470c92) (w 0x4b404582cf01c2 0x2c089840f0256 0x35bc2bb408b804e 0x9c416a830b0416)) (q (w 0x33615b85270716 0x3343e180bb0db5 0x2dc45e894f0e22 0x4ac09682cf0d9a) (w 0x9c005840f0062 0x2de04587bf0352 0x35ac14b83790f71 0x2ec133801e8177)))) (q (q (q (w 0x147c3b482cf04f2 0x6ec13d82cd0d82 0x81c1b389810ce6 0x1b343d882190352) (w 0x1efc05b812b025a 0x9c005840f0116 0x26e095809a8117 0x1dbc3ff8e6b1011)) (q (w 0x17c0d682710902 0x18a4105874d05aa 0x19c404d81e1040a 0x28c08981610c92) (w 0x17e096812b0f92 0x4ac02f80d10fed 0x9c04588050f5a 0x60c3e7400b8016))) (q (q (w 0x4940054027830e 0x10f41e588a08017 0xe040c585aa80bf 0x4fc1c383a08117) (w 0x79a04dc8d70cd6 0x196c32f81af0002 0x70414381ef0c22 0x267c4cd890904aa)) (q (w 0x6bc0ca81e68003 0x15c170865d0cca 0x86405e83671156 0x1274140878e80af) (w 0x2cb453f84a706ee 0x74a051c6eb0d86 0x51417140b7893a 0x29fc05b87d08177)))))) (q (q (q (q (q (w 0x10241f48059051a 0x20a41e081f3010e 0x2c092818d0036 0x59455e801280b3) (w 0x2fa4084828d069e 0x7cc0a38409004a 0x49402c8025831a 0x281202cc0110016)) (q (w 0xbbc3b982710912 0xac1f4827904ce 0x20cc414824b01ea 0x26404040878036) (w 0x32c19a88b70072 0xd9c05e8113030a 0x1b0c13881d91156 0x7e40c08c2702fe))) (q (q (w 0x1fc07281b11536 0x2ec0c6801b00ce 0x17ec0e340398432 0x62c0e9812d0116) (w 0x51c01c84588103 0x16404081f3010e 0xe600881250016 0x6c01280810fa1)) (q (w 0x14d45744025831a 0x16614d8abd0666 0x9600883690049 0x106c1e88863024d) (w 0x46459d829507d2 0x6c05d83a7095e 0x2c01c8025010f 0x2ada008c011024a)))) (q (q (q (w 0x1ce42018773087a 0x33dc015842707f2 0x6c4178829104e 0xda407c8146804b) (w 0x4404080250016 0x35aa012c1250016 0x21b443080550d86 0x1fc443d8835023e)) (q (w 0x6c2ec80251106 0x9600881250016 0x209c01cc44516cd 0x22e41788331052) (w 0x14b204cc21d10d5 0xac20183ed0966 0x116454d8b530132 0x2040a3823901f2))) (q (q (w 0x494005801b0116 0x21b2045c0250022 0x2a0444181e316ce 0x9404585d901e2) (w 0x33b2012c1250022 0xf3c07c8059028e 0xda400d84c30102 0x9409280110016)) (q (w 0xf8400388aa8117 0x1b0c36b801d04e2 0x51c02a80f9056a 0x21ec41a811f1ace) (w 0x2a0412488830fe2 0x2c045801b0bb2 0x462003c1250022 0x33241bb83b30566))))) (q (q (q (q (w 0x67408c40559bea 0x27dc3b9815700f6 0x1b0c3a088d90e22 0x20bc419882700aa) (w 0x22e257800b0036 0x156c1d984df0231 0x13438d81550aee 0x217c42d88570a4e)) (q (w 0x8b450740998432 0x9c403d80451c7a 0x32402b878102ce 0x134000871b019e) (w 0x134c3f2886f1102 0x4f2000c01d0432 0x1b0c3a0804d0e22 0x6c404c800100aa))) (q (q (w 0x94c0a380f908b2 0x22c10c84af0036 0x2040038011024a 0x2352000c0250016) (w 0x4ec23587650466 0x20d408f8d711ace 0x42ec80f11502 0x6c0088025000e)) (q (w 0x27ba000c1250016 0x50437583390336 0x63436680e503f2 0x1e00d87b10432) (w 0x6e405880af0549 0x1b3407c829b0256 0x46040836919d2 0x1edc00880390f85)))) (q (q (q (w 0x1efc0058081000e 0x1ba400083c1024a 0x77401040078002 0x1edc2358ce70ed2) (w 0x443e180870a4e 0x1ec410c81250f7e 0x1c3dc800b0036 0x600086e90002)) (q (w 0x834109814d0379 0x1a6436f8007808e 0x58c49f803c8017 0x27c19f80948023) (w 0x6c0148828803b 0x5240c7830c8043 0xa614e8332804b 0x29ba01cc54f03d1))) (q (q (w 0x2b6401ec3c1088e 0x10644148cf70ee6 0x13619f804e808b 0xaba02ac385104d) (w 0x64c0c582250792 0x41e9825106b6 0x9c4166805280af 0xf4c448899b1212)) (q (w 0x64a040c00101f6 0x94402b80b5025a 0xf240f440578002 0x17fc2a1854502a6) (w 0xdac320408787a6 0x363c1dd807f0bae 0x7dc02180870556 0x10e00480010366))))))))) (q (q (q (q (q (q (q (w 0x26a43ff84270edd 0xf4c029827114ce 0x8bc00f811b01f6 0x1902029c0010456) (w 0x14f403f84530822 0x175c02081371ab2 0x14c1558d8f0776 0x7c022808104a2)) (q (w 0x42d881ab0236 0x2962020c0570012 0xf74021811301de 0x11404080570082) (w 0x9440d5801f0236 0x10600080fb0b62 0x6ac1b480e90605 0x10e000812504de))) (q (q (w 0x1162d782eb054d 0xf3a020c0430081 0x10c0228041064e 0xe2020c00107a6) (w 0x39c64281510482 0xdd41fb84d9044a 0x17a01cc0410002 0x67c1ab82c9038a)) (q (w 0x9c10c800106ea 0x1a6435088bd121e 0xe401982ef11ce 0x402087ed0bc2) (w 0x35fc1ba810a8073 0xe601c80011772 0x13c404e81c50f7d 0x1a416282c90d52)))) (q (q (q (w 0x22f4013800106ea 0xbbc10c88e70d32 0x178400080390066 0x228a013c0410fda) (w 0x351c64980338672 0x7c00085670752 0xbbc30683608073 0xcc0ff40438fda)) (q (w 0x351c01c800d036a 0x7c08d8b530086 0x9e0208001004e 0xea40ea81a300e9) (w 0x258441740338002 0x68a01cc7b10fee 0x1dca021c0270002 0x3b741a640398072))) (q (q (w 0x1efc42087c2808b 0x1fb401c80451dba 0xcc021801f0236 0xd92013c041004e) (w 0x8601082ef04e2 0x10e3dc83590c19 0x22ac0f081130645 0x8640008043017a)) (q (w 0x3f416080188087 0x86402182710122 0x8600080210002 0x58406281130679) (w 0x82021c00102c6 0x9c00081250346 0x17441340218082 0x1ec43b98cf71066))))) (q (q (q (q (w 0x411d8146808b 0x1edc1a6834880a7 0x8402280530f7e 0x860208027024a) (w 0x9344d3815d06a9 0x19240c281e103de 0x58c4cf82551212 0x9e10c85090002)) (q (w 0x20cc0b181d70c8d 0x1060008d470fee 0xcb423685310245 0xea42b3813101c6) (w 0x3b7402040538002 0x1fb4020c0011a8e 0x14e5dc811b00a6 0x378466580a31015))) (q (q (w 0x3b7447386a306ce 0x15c10187b880af 0xe447386a1121e 0x15e00080530042) (w 0x12741a881290009 0x20a43fb877311ae 0x332a002c0010f62 0x58c4cf889d03d6)) (q (w 0xac638405d8002 0x1740628375082e 0x1eb202fc2190002 0x17c03ac76904f6) (w 0x14c0108057000a 0x7b430c8046800b 0x22744168e870dbe 0x9fc13a80c70352)))) (q (q (q (w 0x20d4417803911fa 0x20ac41487f70ee6 0x220a023c7b10f9e 0x6a43c0886f000e) (w 0x1a644cd892f1996 0x15e0b1889d0dbe 0x1ffc3b780071015 0x1b7c00b80571002)) (q (w 0x192444e86710d32 0x2a003c99b02c6 0x6a4499825f125a 0x1ee43d687bf0f8a) (w 0x1c3d487bb0ed2 0x9ec0268780800f 0x15e4fd86d11232 0x17e3ff814b0edd))) (q (q (w 0x1d40b1864700ae 0x1400f811b000e 0x160298021008e 0x198c1a3800303cd) (w 0x7b448c863304c2 0x6a441686471d0e 0x9fc04b827511fa 0x1fdc3b9882f0072)) (q (w 0x43d887cf1056 0x25c0348dde8007 0x1400180011dba 0x864499400780a6) (w 0x314056811a8073 0x1eb43df81a90072 0xc00080070ed2 0x1de2003c053000a)))))) (q (q (q (q (q (w 0xe613d805703e2 0x1a6401c821905f5 0xe0c0b18647113a 0x1c01085a70002) (w 0x1d400280530006 0x140298003000e 0x1f4401a81108007 0x6341b18375032e)) (q (w 0x20bc0008427104e 0x4943d888290ee6 0x1e7400540058006 0xcbc094879b0ece) (w 0x29a417c82fd059a 0x19c400b889d0d32 0x1e00080430c92 0xbc410481e10625))) (q (q (w 0x417680190342 0x2c13880068017 0xdcc02186490ce2 0xae435040078002) (w 0x5e3dc800111ce 0x1eda01ac4470c19 0x1ee43b48035002e 0xc4c0f08062802f)) (q (w 0x68416682f10432 0x5c13882ed0032 0xc0008005000e 0x65c05640058042) (w 0x1b2003c00106c6 0xef41fd83190226 0x33242118cd9011a 0x11467b80550192)))) (q (q (q (w 0x20ac11d8007104e 0x4002882f0ee6 0x192448a86470da2 0xc09287b10086) (w 0x9c447340078042 0x227433886990016 0x99200bc0430c92 0x63405c86cd08be)) (q (w 0x1b3200cc00106e6 0x41b1826f06d2 0x1f0c1a68840806b 0xd8c00c87b7006a) (w 0x6600081250f7e 0xd9402c826f1b7d 0x9c404882cb01fa 0x49400380170032))) (q (q (w 0x400180050042 0x1615b830e8007 0x1e3df802b10cd 0x162200bc93d0f85) (w 0xc408182f50a7a 0x366c00b87848033 0x5e0d4809d0e4a 0x9c4184822706a5)) (q (w 0x1c00c859b002e 0x1acc278800502fa 0x178405d8375058e 0x159c01881ab056e) (w 0x1a400180010206 0x400180310036 0xc0d18030800b 0x542002c0050002))))) (q (q (q (q (w 0x88c6bf83f70a92 0xc00d841706ae 0x24a00bc00106ea 0x81c114820b0b0e) (w 0x136c3388a970fba 0x210c0af86eb0c92 0x109200cc1a9018e 0x9c42e5809d09de)) (q (w 0x1bac36f894f01ae 0x6c05087b90406 0x5c09280070352 0x41ba8003026e) (w 0xd6015831a8043 0x4ac24e80210032 0x6dc1d1839b0226 0x10f4232840903fa))) (q (q (w 0xdd41128007002e 0x660008137024a 0x62408282110185 0xf0402e893d0136) (w 0x640344021818e 0x6600080030036 0x143c27d80211149 0x6a406388430dfe)) (q (w 0x1c15484ef006a 0x1400d8375044a 0x640008003024a 0x1f0c1f987b88043) (w 0x49401087690f7e 0x6c00080690032 0x13443340198006 0x246436889fb02ea)))) (q (q (q (w 0x6c00f89f70c8e 0x127414540218006 0x843c0877b1be2 0x86001801b003e) (w 0x1da4673803d0f71 0xd4010805e806b 0x6c00c811b003e 0x5a00cc1250006)) (q (w 0x44b284f508be 0x15d200bc019024a 0xf142b785770096 0x11040d6875f0242) (w 0x19843804021887a 0x15d402d852f0112 0x4841e286290aee 0x20c1e781ad0ebe))) (q (q (w 0x2a2c63183dd0676 0x269c2dd88830042 0x27dc32489150ce2 0x246436889fb009a) (w 0x864fb864700de 0x246436889fb0099 0x58c01086470f02 0x46c00f8019000a)) (q (w 0xc092801b002e 0x1d1c6b681068043 0x49401087bf052e 0x5c00f801909a6) (w 0x1e2010c0030036 0x336448a843d107e 0x1dbc40281630c92 0x7c00c80210f5a))))))) (q (q (q (q (q (q (w 0xc00d80170236 0x1cc12e4019824a 0x112414186931602 0x246445788831102) (w 0x15b44cf40218da2 0x840d480f71992 0x191c32489fb122a 0x7c002800102c6)) (q (w 0x6c00b811b0032 0x3da002c1250006 0x1b5c37f84210b7a 0x6a419f884301e6) (w 0x7c00287850f02 0xc00d80170236 0x1da2002c019024a 0x7c0928005046e))) (q (q (w 0x64001801b002e 0x20146cc8cd8800b 0x6400287ad0ede 0x6c0928017003e) (w 0x41dd40038006 0x1600180010166 0x85424e8df10d99 0x1dc1128017818a)) (q (w 0x11a41ba841704da 0x6600080030c4e 0x20a46658219133d 0xf041f140218f72) (w 0x175429281630432 0xd610c899b04e2 0xf041af40399d1e 0xe43e287890866)))) (q (q (q (w 0xf041ce40398042 0x35427087b10f72 0x10f433581d0807b 0x7c01e80210072) (w 0xe609280050032 0x1ffc40584a70155 0x1f1c40087f70f1e 0xe600280390f5a)) (q (w 0x11604283dd0055 0x17c201ac125006a 0x149437985d506fe 0x1b1c75880f709e2) (w 0x1ec43e287bf1d76 0x401080350f76 0x4940028019003e 0x6400f8125007a))) (q (q (w 0xd625c82208033 0xe401a84290031 0x56405140198006 0x20043fb87ff1016) (w 0x1400c87ad0f8e 0x9bc06e84c88033 0x8ec086829d06c6 0x96201cc0010006)) (q (w 0x189c1ba826d044a 0x13a01ec0010006 0x191c36b86ff1232 0x20bc67b8bf31086) (w 0xe400c404781aa 0xd5c00b80768033 0xdd41128003082e 0x58421940178002))))) (q (q (q (q (w 0x273437f86a311b2 0x13bc06f81110672 0x80408982a90322 0x119c1be8035033e) (w 0x894003801705e6 0xc000837501b6 0x267a01ac1250032 0x8644cd827d1bd6)) (q (w 0x35401080450073 0xdc3dc4021803e 0x49401a801f0042 0x18ec00f40218032) (w 0x202440282190782 0x843fb87ff00d2 0x8600c81250002 0x23643a0801d02c1))) (q (q (w 0x3201ac6eb0dbe 0xd8c13780671536 0x409280190042 0x12dc0db40198006) (w 0xdd406d801705e6 0x1942010c0030002 0x266c0d282d905ba 0xc076899f1212)) (q (w 0xc1418982f0806f 0xa406c80dd0682 0x8ec001810d053a 0x11c3fb40458002) (w 0x11e092803d003e 0x11d4038816b00f9 0x267a025c0030466 0x6400182331122)))) (q (q (q (w 0x49406a804b0352 0x7427c404b8032 0xb7c01b801d8d86 0x1d343c78217074a) (w 0x2004405803b100a 0x16ec023804b0f8e 0x140018233024a 0x1601e801f0032)) (q (w 0x1b5c0b189450099 0xde06a88430dfe 0x83c16382770c9d 0x6a44cf80f30386) (w 0x20cc417875101aa 0x43e7882b0fee 0xe606a8038808f 0x202440288cd0e99))) (q (q (w 0xcc02382190072 0x178403d81a3003e 0x1400c80030002 0x91c0998cc6808f) (w 0x8cc00087511122 0x19244d386710006 0x7c3fb80d502c6 0x9a025c0191772)) (q (w 0x1406a804104fa 0x271c0f08cd4804f 0xec3c7821905be 0x7c02580271016) (w 0x41d485671772 0x24e2013c0470032 0x6a400185270466 0x20cc00c87f7105e)))))) (q (q (q (q (q (w 0x642020c027000a 0x118c1ba8061044a 0x12e00180010c96 0x1d341d2801d0f15) (w 0x20143c782df0466 0x1f1c400880b0076 0x12c00f80030072 0x6402380270082)) (q (w 0xa5c00f4005800a 0x1ec0d1801d8e8e 0x351c3df87ad0006 0x8cc00e40278002) (w 0x1efc3d68003007a 0xdea00ec0011a8e 0x1f0c02588c10432 0x9c3e2801d0376))) (q (q (w 0x1efc0d487b10032 0x143d680011a8e 0x31448482b0800b 0xba41618029059a) (w 0xa4410381e10342 0x10c32489a70ce2 0x7644880010006 0xc00083d30479)) (q (w 0x18ec05f861c804f 0xf1401387c30a4e 0x743d887bf0e8e 0xc03d80331122) (w 0x400280190476 0xa646c782e4803b 0x10c32486710016 0x2e02280010006)))) (q (q (q (w 0x68413882f71331 0x1edc161826b19ce 0xc1b1804b09ee 0x149c10c83730476) (w 0x4943df80010f86 0x74022800b0f62 0xc2002c019000a 0x2e09280050042)) (q (w 0x124052818f0e39 0x64400981e5060e 0x5cc00d800101d6 0x3792009c003000a) (w 0x369400f83e7006e 0xa8c01e8315123e 0x140b981250036 0xeac0db40198006))) (q (q (w 0x5c20e803f05e6 0xdd406d82250322 0x5cc092800b0002 0x7600c8003000a) (w 0x411f824105ad 0x43c1b885368043 0xc017802d03be 0xe7a013c0050036)) (q (w 0x3411380270b3a 0x5cc004803f0a2a 0x4a004c003000a 0x42006c0090042) (w 0x1f243ee870301aa 0x6c00f8009071e 0x34096812b000a 0x2c0928019003a))))) (q (q (q (q (w 0x149c36385108013 0x1efc3e18ce70352 0x6c09287ad0f72 0x64004800d800a) (w 0x1400d801d003e 0x1b7c5cb80c08013 0x46324889d0ce2 0x4e3a382970f7d)) (q (w 0x10d2008c01117e6 0x1e3c12284a7006a 0x1eb43e3874d100a 0x23c00f83430022) (w 0xc173803d00d6 0x49400580050036 0x1bfc4e640198012 0x44408983390e56))) (q (q (w 0xbcc27780df033e 0x5c15481910352 0xdd406d8225000e 0x2c001800100d2) (w 0x6c09280190012 0xf740284007800a 0x23c00880a90252 0x1400d80090686)) (q (w 0x256c18b4011824a 0x1ac0068011100a 0x7c1a180190016 0x1400d8009000e) (w 0x5a40124007824a 0x3aa004c0050006 0xd6c05380650a2a 0x4e41ea85b906de)))) (q (q (q (w 0x8c25684ab0a06 0x245f986470da2 0xc400d801f0462 0x8cc0008177057e) (w 0x2600280070006 0x20141e2821b0c75 0x7c118874d1012 0x1c0bb8233057e)) (q (w 0x1400d80030002 0x2c00480128017 0x8cc15f801f024a 0xc000800702ee) (w 0xc84000c0050036 0x1600780008007 0x2003c31f0001 0x5400040098652))) (q (q (w 0x3618e80008017 0x4003802b1079 0x20e406a847c801f 0x11440bd81db045e) (w 0x73408988530bb2 0x1c000812502a6 0x6a400680090006 0x214c2ec82bd05a6)) (w 0x3c0928847039a 0x2c00280030f6a 0x1000e 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h16 h23 h39 h55 h56 h59 h61 h79 h86 h90 h95 h109 h117 h123 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u87 := (R u23 Z1129 23)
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
  have good : Claims4 f s2575561 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4042,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u23 Z1130 23),(R u34 Z2137 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4156,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,Z1403,(R u109 Z2304 109),Z3574⟩,⟨Z606,Z1644,(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨(R Z827 u79 79),(R u117 (R u109 Z1898 109) 117),(R u61 Z2929 61),Z3934⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1199,(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨(R u1 Z424 1),Z1438,Z2342,Z3618⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),(R Z2645 u123 123),Z3849⟩,⟨Z917,(R u98 Z1948 98),Z2969,Z3955⟩⟩,⟨⟨⟨Z173,Z4089,Z173,Z173⟩,(R Z1282 u90 90),Z2227,Z3458⟩,⟨(R (R Z509 u66 66) u90 90),Z1490,Z2369,Z3686⟩,⟨Z700,(R u39 Z1765 39),(R u117 Z2730 117),Z3881⟩,⟨(R u18 Z972 18),(R u56 (R u39 Z2019 39) 56),(R (R Z3093 u59 59) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1367 u31 31) u59 59),Z2255,Z3519⟩,⟨Z548,Z1525,Z2468,Z3759⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u34 Z1815 34),(R Z2778 u53 53),Z3915⟩,⟨Z1023,Z2080,Z3177,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z4167,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,Z1411,(R u109 Z2311 109),Z3579⟩,⟨Z613,(R (R Z1654 u95 95) u128 128),Z2594,Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z2946,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1230 u86 86) u87 87) u120 120),Z2200,Z3355⟩,⟨(R u65 Z440 65),(R Z1444 u90 90),(R Z2354 u45 45),Z3633⟩,⟨(R u109 Z654 109),(R u98 Z1732 98),(R u56 Z2653 56),Z3861⟩,⟨(R u23 Z935 23),(R u39 Z1959 39),Z2990,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z184,Z4097,Z184,Z184⟩,(R u18 Z1293 18),Z2233,Z3464⟩,⟨Z519,(R Z1498 u125 125),Z2375,Z3704⟩,⟨Z705,Z1782,(R u117 Z2738 117),Z3898⟩,⟨(R u18 Z986 18),Z2026,Z3112,Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1389 u95 95) u123 123),Z2259,Z3527⟩,⟨(R Z560 u79 79),Z1542,(R Z2484 u128 128),Z3763⟩,⟨Z815,(R u98 Z1829 98),(R u56 Z2872 56),(R Z3919 u79 79)⟩,⟨(R u117 Z1069 117),(R u109 Z2091 109),(R u61 Z3185 61),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4052,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u56 (R u23 Z1186 23) 56),(R u98 Z2160 98),Z3321⟩,⟨Z401,Z1418,(R u109 Z2320 109),Z3591⟩,⟨Z617,Z1659,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1923 34),(R (R Z2959 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4076,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,(R Z2217 u123 123),Z3399⟩,⟨(R u65 Z447 65),(R u61 Z1457 61),(R u109 Z2359 109),Z3641⟩,⟨Z671,(R u98 Z1739 98),Z2681,Z3866⟩,⟨Z951,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3003,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4101,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1308 18),Z2241,Z3489⟩,⟨Z529,Z1503,(R u127 (R u109 Z2420 109) 127),Z3719⟩,⟨Z718,(R Z1798 u103 103),(R (R u117 Z2747 117) u125 125),Z3903⟩,⟨(R u82 Z1000 82),Z2052,(R (R Z3119 u123 123) u128 128),Z3988⟩⟩,⟨⟨⟨Z249,Z4142,Z249,Z249⟩,Z1394,Z2266,Z3540⟩,⟨Z574,(R (R Z1552 u86 86) u90 90),(R Z2513 u53 53),Z3771⟩,⟨Z819,(R u98 Z1839 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3924⟩,⟨(R u18 Z1082 18),(R u109 Z2103 109),Z3196,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 (R u23 Z1191 23) 56),Z2170,Z3328⟩,⟨Z405,Z1428,(R (R u109 Z2327 109) u125 125),Z3614⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R Z2641 u123 123),Z3831⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,Z1273,(R Z2221 u123 123),Z3439⟩,⟨Z471,(R Z1468 u31 31),(R u109 Z2364 109),Z3670⟩,⟨Z691,Z1746,(R Z2696 u120 120),Z3871⟩,⟨(R Z964 u87 87),(R u39 Z2015 39),(R Z3017 u90 90),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4117,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1355,Z2250,Z3496⟩,⟨Z541,Z1513,(R (R Z2457 u16 16) u47 47),Z3726⟩,⟨Z722,(R u34 Z1802 34),(R (R u117 Z2752 117) u125 125),Z3909⟩,⟨(R u82 Z1010 82),(R (R Z2061 u103 103) u120 120),(R u63 (R u61 Z3125 61) 63),Z3995⟩⟩,⟨⟨⟨Z282,Z4150,Z282,Z282⟩,Z1399,Z2271,Z3559⟩,⟨Z596,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨Z823,(R u39 Z1856 39),Z2912,Z3929⟩,⟨(R u18 Z1093 18),Z2117,Z3222,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4043,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2140,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4157,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,Z1404,(R u109 Z2306 109),Z3575⟩,⟨Z609,Z1646,(R u98 (R u82 Z2583 82) 98),Z3795⟩,⟨Z830,Z1905,(R u61 Z2930 61),Z3937⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1200 56),(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨(R u1 Z426 1),Z1439,Z2343,Z3619⟩,⟨(R u109 Z651 109),(R u34 (R Z1729 u2 2) 34),(R Z2646 u123 123),Z3854⟩,⟨(R u23 Z922 23),(R u98 Z1949 98),Z2977,Z3958⟩⟩,⟨⟨⟨Z174,Z4090,Z174,Z174⟩,(R Z1285 u90 90),Z2228,Z3460⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1495 u95 95) u125 125),Z2370,Z3688⟩,⟨Z701,Z1770,(R u117 Z2732 117),Z3895⟩,⟨(R u18 Z981 18),(R u39 Z2020 39),(R (R Z3094 u59 59) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4133,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1370,Z2256,Z3521⟩,⟨Z554,Z1529,Z2474,Z3760⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1826 98),(R u117 Z2787 117),Z3916⟩,⟨(R u23 Z1025 23),(R Z2085 u45 45),(R u61 Z3182 61),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u98 Z2154 98),Z3317⟩,⟨(R (R Z378 u7 7) u16 16),Z1412,(R u109 Z2313 109),Z3581⟩,⟨Z614,(R (R Z1655 u95 95) u128 128),Z2604,Z3816⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z2947,Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1231 u86 86) u87 87) u120 120),Z2203,Z3359⟩,⟨(R u65 Z441 65),Z1447,(R u109 Z2356 109),Z3635⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),(R u56 Z2654 56),Z3862⟩,⟨(R u23 Z936 23),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2992,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z185,Z4098,Z185,Z185⟩,(R u18 Z1297 18),Z2235,Z3465⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),Z2381,Z3706⟩,⟨Z713,Z1792,(R u117 Z2739 117),Z3899⟩,⟨(R u82 Z997 82),(R u56 Z2028 56),Z3113,Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4139,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1390 u95 95) u123 123),Z2261,Z3536⟩,⟨(R Z564 u79 79),(R (R Z1547 u86 86) u90 90),(R Z2485 u128 128),Z3764⟩,⟨Z816,(R u98 Z1836 98),(R u56 Z2875 56),Z3920⟩,⟨(R (R Z1070 u86 86) u87 87),Z2093,(R u61 Z3186 61),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1187 23),(R u98 Z2161 98),Z3324⟩,⟨Z402,Z1425,(R (R u109 Z2323 109) u125 125),Z3596⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3828⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125),Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4077,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,Z2218,Z3403⟩,⟨(R u65 Z449 65),(R u61 Z1465 61),(R u109 Z2361 109),Z3642⟩,⟨Z679,(R u98 Z1740 98),Z2682,Z3868⟩,⟨Z952,Z2011,(R Z3013 u90 90),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z194,Z4102,Z194,Z194⟩,Z1341,Z2242,Z3491⟩,⟨Z530,Z1504,Z2435,Z3721⟩,⟨Z719,Z1799,(R (R u117 Z2748 117) u125 125),Z3904⟩,⟨(R u82 Z1007 82),Z2055,(R (R Z3120 u123 123) u128 128),Z3990⟩⟩,⟨⟨⟨Z261,Z4147,Z261,Z261⟩,Z1395,Z2267,Z3542⟩,⟨(R Z588 u16 16),Z1606,(R u117 Z2525 117),Z3773⟩,⟨Z820,(R u98 Z1840 98),(R u56 (R Z2882 u55 55) 56),Z3925⟩,⟨(R u18 Z1083 18),Z2106,(R Z3203 u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4059,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u56 (R u23 Z1192 23) 56),Z2179,Z3333⟩,⟨Z406,Z1429,(R (R u109 Z2328 109) u125 125),Z3615⟩,⟨Z630,(R u98 (R u65 Z1689 65) 98),(R Z2642 u123 123),Z3832⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),Z2965,Z3952⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z1274,(R Z2222 u123 123),Z3441⟩,⟨Z472,Z1478,(R u109 Z2365 109),Z3680⟩,⟨(R Z694 u16 16),(R u39 Z1751 39),(R Z2699 u120 120),Z3872⟩,⟨(R Z966 u87 87),(R u39 Z2016 39),Z3071,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1363 u31 31) u59 59),Z2252,Z3498⟩,⟨Z542,Z1514,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3745⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u34 Z1811 34),Z2753,Z3910⟩,⟨(R u82 Z1011 82),(R (R Z2062 u103 103) u120 120),(R u63 (R u61 Z3128 61) 63),Z3996⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1400,Z2273,Z3560⟩,⟨Z597,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R Z824 u79 79),(R (R Z1877 u45 45) u53 53),(R u61 Z2917 61),Z3931⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3223,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),(R u98 Z2145 98),(R Z3228 u125 125)⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4165,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1406,(R u109 Z2307 109),Z3577⟩,⟨Z610,Z1649,(R u98 (R u82 Z2586 82) 98),Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),(R u61 Z2931 61),Z3938⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1202 56),Z2197,Z3351⟩,⟨Z429,Z1440,Z2344,Z3620⟩,⟨Z652,(R u98 Z1730 98),Z2647,Z3858⟩,⟨(R u23 Z924 23),(R u98 Z1950 98),Z2978,Z3959⟩⟩,⟨⟨⟨Z175,Z4091,Z175,Z175⟩,(R Z1286 u90 90),Z2229,Z3462⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),Z2371,Z3697⟩,⟨Z702,Z1780,(R u117 Z2733 117),Z3896⟩,⟨(R u18 Z984 18),(R u56 (R u39 Z2021 39) 56),(R (R Z3096 u59 59) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1381,Z2257,Z3524⟩,⟨Z558,Z1530,Z2476,Z3761⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u98 Z1827 98),(R (R Z2805 u86 86) u120 120),Z3917⟩,⟨(R u23 Z1037 23),(R Z2089 u45 45),(R u61 Z3183 61),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1184 23),(R u98 Z2157 98),Z3318⟩,⟨Z393,Z1413,(R u109 Z2315 109),Z3582⟩,⟨Z615,(R (R Z1656 u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),Z2948,Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1232 u86 86) u87 87) u120 120),Z2205,Z3395⟩,⟨(R u65 Z443 65),(R u61 Z1454 61),(R u109 Z2357 109),Z3637⟩,⟨(R u109 Z664 109),(R u98 Z1736 98),(R u56 Z2664 56),Z3863⟩,⟨Z937,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z2994,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z186,Z4099,Z186,Z186⟩,(R u18 Z1299 18),Z2236,Z3467⟩,⟨Z524,Z1500,(R u127 (R u109 Z2411 109) 127),Z3708⟩,⟨Z714,(R Z1794 u103 103),(R u117 Z2742 117),Z3901⟩,⟨(R u82 Z998 82),(R u56 Z2030 56),Z3117,Z3986⟩⟩,⟨⟨⟨Z244,Z4140,Z244,Z244⟩,(R (R Z1392 u95 95) u123 123),Z2262,Z3538⟩,⟨Z565,(R (R Z1548 u86 86) u90 90),(R Z2486 u128 128),Z3765⟩,⟨Z817,(R u98 Z1837 98),(R u56 Z2878 56),Z3921⟩,⟨(R u18 Z1077 18),(R u109 Z2096 109),(R u61 Z3187 61),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u56 (R u23 Z1189 23) 56),(R u98 Z2163 98),Z3325⟩,⟨Z403,Z1426,(R (R u109 Z2325 109) u125 125),Z3602⟩,⟨Z619,(R u34 (R u1 Z1666 1) 34),Z2630,Z3829⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,(R Z2219 u123 123),Z3428⟩,⟨(R u65 Z450 65),(R u61 Z1466 61),(R u109 Z2362 109),Z3661⟩,⟨Z680,(R u98 Z1742 98),Z2693,Z3869⟩,⟨Z953,(R u39 Z2013 39),(R Z3015 u90 90),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4115,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1344,Z2247,Z3493⟩,⟨Z531,Z1510,Z2446,Z3722⟩,⟨Z720,(R u34 Z1800 34),(R (R u117 Z2750 117) u125 125),Z3905⟩,⟨(R u82 Z1008 82),(R (R Z2058 u103 103) u120 120),(R (R Z3122 u123 123) u128 128),Z3991⟩⟩,⟨⟨⟨Z262,Z4148,Z262,Z262⟩,Z1397,Z2268,Z3543⟩,⟨Z594,Z1617,Z2538,Z3774⟩,⟨Z821,Z1850,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3926⟩,⟨(R u18 Z1087 18),(R u109 Z2109 109),Z3220,Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z1196,(R (R Z2191 u47 47) u59 59),Z3335⟩,⟨(R u1 Z414 1),Z1430,Z2329,Z3616⟩,⟨Z632,(R u98 (R u65 Z1692 65) 98),Z2643,Z3847⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z2966,Z3953⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4086,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1277,Z2223,Z3445⟩,⟨Z486,Z1479,Z2367,Z3683⟩,⟨(R Z695 u16 16),(R u39 Z1752 39),(R u117 Z2727 117),Z3874⟩,⟨(R Z969 u87 87),(R u56 (R u39 Z2017 39) 56),Z3091,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4121,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1364 u31 31) u59 59),Z2253,Z3505⟩,⟨Z546,Z1515,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3756⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u34 Z1813 34),(R u56 Z2767 56),Z3911⟩,⟨(R u82 Z1012 82),Z2064,(R u63 (R u61 Z3137 61) 63),Z4000⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4152,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1401,Z2275,Z3561⟩,⟨Z598,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨(R Z825 u79 79),(R u117 (R u109 Z1886 109) 117),(R u61 Z2918 61),Z3932⟩,⟨(R u18 Z1095 18),(R u34 Z2128 34),(R (R Z3224 u125 125) u128 128),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4047,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R u98 Z2148 98),(R u127 Z3260 127)⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z4166,(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,Z1407,(R u109 Z2309 109),Z3578⟩,⟨Z612,(R Z1653 u95 95),(R u98 (R u82 Z2587 82) 98),Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z2932,Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1225,Z2198,Z3352⟩,⟨(R u65 Z434 65),(R Z1441 u90 90),Z2345,Z3632⟩,⟨(R u109 Z653 109),(R u98 Z1731 98),(R u56 Z2652 56),Z3860⟩,⟨(R u23 Z934 23),Z1955,Z2989,Z3960⟩⟩,⟨⟨⟨Z176,Z4092,Z176,Z176⟩,(R u18 Z1290 18),Z2230,Z3463⟩,⟨Z518,(R (R Z1497 u95 95) u125 125),Z2374,Z3703⟩,⟨Z703,Z1781,(R u117 Z2736 117),(R Z3897 u79 79)⟩,⟨(R u18 Z985 18),(R u56 Z2025 56),Z3111,Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4135,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1388 u95 95),Z2258,Z3525⟩,⟨(R Z559 u79 79),Z1536,(R Z2482 u128 128),Z3762⟩,⟨Z814,(R u98 Z1828 98),(R u127 (R u117 Z2843 117) 127),Z3918⟩,⟨(R Z1048 u53 53),(R Z2090 u45 45),(R u61 Z3184 61),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u23 Z1185 23),(R u98 Z2158 98),Z3319⟩,⟨Z400,Z1414,(R u109 Z2317 109),Z3585⟩,⟨Z616,(R (R Z1657 u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z2958,Z3944⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2214,Z3397⟩,⟨(R u65 Z446 65),(R u61 Z1456 61),(R u109 Z2358 109),Z3639⟩,⟨(R Z665 u79 79),(R u98 Z1737 98),Z2671,Z3864⟩,⟨Z941,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z2997,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z187,Z4100,Z187,Z187⟩,(R u18 Z1306 18),Z2240,Z3488⟩,⟨Z525,Z1501,(R u127 Z2414 127),Z3716⟩,⟨Z716,(R Z1795 u103 103),(R u117 Z2745 117),Z3902⟩,⟨(R u82 Z999 82),(R u56 Z2031 56),(R (R Z3118 u123 123) u128 128),Z3987⟩⟩,⟨⟨⟨Z247,Z4141,Z247,Z247⟩,(R (R Z1393 u95 95) u123 123),Z2265,Z3539⟩,⟨Z573,(R (R Z1551 u86 86) u90 90),Z2488,Z3769⟩,⟨Z818,(R u98 Z1838 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3923⟩,⟨(R u18 Z1081 18),(R u109 Z2102 109),Z3195,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1190 23),Z2166,Z3327⟩,⟨Z404,Z1427,(R (R u109 Z2326 109) u125 125),Z3613⟩,⟨Z620,(R u34 (R u1 Z1668 1) 34),Z2633,Z3830⟩,⟨(R u18 Z896 18),(R u98 Z1936 98),(R Z2963 u125 125),Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1260,(R Z2220 u123 123),Z3434⟩,⟨(R u65 Z452 65),(R u61 Z1467 61),(R u109 Z2363 109),Z3665⟩,⟨Z681,(R u98 (R Z1745 u66 66) 98),(R Z2694 u120 120),Z3870⟩,⟨Z963,(R u56 (R u39 Z2014 39) 56),(R Z3016 u90 90),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1349,Z2249,Z3495⟩,⟨Z534,Z1512,(R (R Z2456 u47 47) u64 64),Z3724⟩,⟨Z721,(R u34 Z1801 34),(R (R u117 Z2751 117) u125 125),Z3907⟩,⟨(R u82 Z1009 82),(R (R Z2060 u103 103) u120 120),(R Z3123 u128 128),Z3992⟩⟩,⟨⟨⟨Z275,Z4149,Z275,Z275⟩,Z1398,Z2269,Z3553⟩,⟨Z595,(R (R Z1628 u31 31) u64 64),Z2541,Z3784⟩,⟨Z822,Z1852,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3927⟩,⟨(R u18 Z1089 18),Z2114,Z3221,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4063,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1197 56),(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨(R u1 Z417 1),Z1437,Z2341,Z3617⟩,⟨(R Z643 u45 45),(R u98 (R u65 Z1694 65) 98),(R Z2644 u123 123),Z3848⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u98 Z1944 98),Z2968,Z3954⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,Z1280,Z2224,Z3452⟩,⟨Z498,Z1481,Z2368,Z3684⟩,⟨Z698,(R u39 Z1763 39),(R u117 Z2729 117),Z3875⟩,⟨Z970,(R u39 Z2018 39),(R (R Z3092 u59 59) u64 64),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1366 u31 31) u59 59),Z2254,Z3517⟩,⟨Z547,Z1516,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3758⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1814 34),(R u56 Z2768 56),Z3912⟩,⟨Z1021,Z2067,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4002⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4155,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1402,(R u109 Z2303 109),Z3572⟩,⟨Z603,Z1643,(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨(R Z826 u79 79),(R u117 Z1888 117),(R u61 Z2919 61),Z3933⟩,⟨Z1100,(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
