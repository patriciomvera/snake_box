import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (lf 90119) (lf 132503030849681) (lf 119311441764505) (lf 3260741)) (node (lf 114909770817679) (lf 3959840795) (lf 13060808269526108487714) (lf 3309947)) (node (lf 1946378251) (lf 1035945575395639430) (lf 1657386792527921200) (lf 13087653934)) (node (lf 88859811120682653817520134) (lf 1080987069898653896) (lf 3285391) (lf 126458870415456))) (node (node (lf 13355786375) (lf 7852171315) (lf 9150593986187843141784) (lf 3424599)) (node (lf 12013707411) (lf 68723839311925) (lf 1071984270166769830) (lf 131951059927056)) (node (lf 51131384569877) (lf 15638012041) (lf 63228563054643) (lf 126456051843126)) (node (lf 1400875) (lf 1744981) (lf 3244315) (lf 16107143280))) (node (node (lf 109960827576454) (lf 101167352135830) (lf 122059885199514) (lf 3342691)) (node (lf 5838659603) (lf 106115490054320) (lf 16040960227) (lf 136349643374616)) (node (lf 2342938) (lf 15906480331) (lf 136905641320661) (lf 12885450816)) (node (lf 1548465) (lf 48934106587159) (lf 3326247) (lf 1548465))) (node (node (lf 9731940491) (lf 66524816023593) (lf 15101321431) (lf 3457393)) (node (lf 48929945346057) (lf 1745091) (lf 1639371844329701452) (lf 10469998620)) (node (lf 1008911880453062800) (lf 7583965261) (lf 1024059) (lf 16107044931)) (node (lf 1071952929991475342) (lf 66526426882133) (lf 3473719) (lf 1071952929991475342)))) (node (node (node (lf 1204359) (lf 132504104607889) (lf 136903762043081) (lf 3244363)) (node (lf 7674638247921714299016) (lf 103916399583387) (lf 860261) (lf 3416479)) (node (lf 10404224881745549475850) (lf 7047094345) (lf 132506789224625) (lf 126455514972206)) (node (lf 127005875298439) (lf 1080987069898621072) (lf 3449251) (lf 15033401440))) (node (node (lf 11208417415) (lf 1499191) (lf 14967087259) (lf 3211609)) (node (lf 14161207443) (lf 106115557187741) (lf 62129454243881) (lf 85772107743256)) (node (lf 88521223397525) (lf 1679563) (lf 133605898215603) (lf 12214829110)) (node (lf 1433771) (lf 5973385237) (lf 3440927) (lf 1433771))) (node (node (lf 2885902347) (lf 35737953558581) (lf 68725987057741) (lf 3506535)) (node (lf 100615582834835) (lf 1597507) (lf 15906463915) (lf 100066027552796)) (node (lf 106113677893785) (lf 14027432077) (lf 66527500640313) (lf 12885729344)) (node (lf 1941693) (lf 1540279456911376406) (lf 3309867) (lf 1941693))) (node (node (lf 13758603405) (lf 106115288719513) (lf 1585320401323098192) (lf 3277173)) (node (lf 101715631349911) (lf 116561924391106) (lf 1941709) (lf 12885426211)) (node (lf 811043) (lf 6510223377) (lf 8389566525) (lf 16643981379)) (node (lf 35737416622097) (lf 53332287348761) (lf 3277117) (lf 35737416622097)))) (node (node (node (lf 1597587) (lf 102816619585683) (lf 123709622493337) (lf 3457359)) (node (lf 1204243) (lf 103366643761306) (lf 57731273252903) (lf 95667175669776)) (node (lf 10537361547) (lf 14027399367) (lf 1085498367650955440) (lf 11677958190)) (node (lf 126456052375686) (lf 14430150867) (lf 3383707) (lf 16643981413))) (node (node (lf 1122313) (lf 1396146674501730326) (lf 14967005387) (lf 3440993)) (node (lf 86321931657363) (lf 35738222010417) (lf 136905372803303) (lf 105563317338136)) (node (lf 8117288054694580748428) (lf 6241755211) (lf 133605831098546) (lf 117660227125306)) (node (lf 102816082649227) (lf 16443416787) (lf 3178789) (lf 102816082649227))) (node (node (lf 11476787339) (lf 35737953558553) (lf 15101305037) (lf 3309929)) (node (lf 118209782161559) (lf 811075) (lf 15235375275) (lf 13087506460)) (node (lf 123708011454621) (lf 8707854109071898132620) (lf 1693419987324829752) (lf 136352327729216)) (node (lf 1360113478899417126) (lf 122610110881943) (lf 3506479) (lf 1360113478899417126))) (node (node (lf 95667176464522) (lf 105565532897432) (lf 123710025179297) (lf 3375481)) (node (lf 101715631349897) (lf 6912925767) (lf 16175194287) (lf 16107044899)) (node (lf 56628003282983) (lf 62128917192721) (lf 68727329366109) (lf 123159664394326)) (node (lf 62126769446953) (lf 53332287332377) (lf 3440961) (lf 62126769446953)))) (node (node (node (lf 4764803079) (lf 102266796662930) (lf 136904298930329) (lf 3277139)) (node (lf 5570224147) (lf 35738222026781) (lf 1612345298024710182) (lf 13087408144)) (node (lf 837755303000948874) (lf 15638077641) (lf 7852679219) (lf 13087719478)) (node (lf 7046832169) (lf 14430134419) (lf 3457297) (lf 136354877866086))) (node (node (lf 110510650499207) (lf 101717107859607) (lf 122060556353738) (lf 3539297)) (node (lf 3691192343) (lf 106115557171377) (lf 136355549880550) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 68727597867093) (lf 131953878499386)) (node (lf 1450155) (lf 16443482325) (lf 3309861) (lf 1450155))) (node (node (lf 13624500363) (lf 66524279136281) (lf 123709890928797) (lf 3342701)) (node (lf 963853893275631750) (lf 1859779) (lf 129757540335786) (lf 126454307012636)) (node (lf 123708011454609) (lf 22415016006) (lf 136905574121656) (lf 15033172035)) (node (lf 792729753094504590) (lf 999917878962077846) (lf 3277107) (lf 792729753094504590))) (node (node (lf 1225023082331250700) (lf 4094124083) (lf 1013431976714764448) (lf 3506553)) (node (lf 7969822190145161576584) (lf 127007083520135) (lf 1974385) (lf 100067235512366)) (node (lf 56628003266567) (lf 132506252353737) (lf 1949918) (lf 133055269191766)) (node (lf 11879702673) (lf 103972048106303450790821912) (lf 3547567) (lf 11879702673))))) (node (node (node (node (lf 155659) (lf 12953460881) (lf 123709622509769) (lf 3293509)) (node (lf 114909770817673) (lf 3959775259) (lf 16309346531) (lf 3342715)) (node (lf 3959660571) (lf 1646665) (lf 1657386792527724592) (lf 117659421818926)) (node (lf 100617059360903) (lf 1008921229187940496) (lf 3293443) (lf 131956428636256))) (node (node (lf 10134610055) (lf 4094107701) (lf 9150593986187708924056) (lf 3473751)) (node (lf 14161191059) (lf 68723839311901) (lf 1071983720075411622) (lf 133050571571216)) (node (lf 51131384569869) (lf 8560262142083443769480) (lf 134706483716307) (lf 131953610063926)) (node (lf 1342104577679573002) (lf 5973385299) (lf 3391773) (lf 136355683172466))) (node (node (lf 109961364447366) (lf 101167352037526) (lf 1810525) (lf 3359079)) (node (lf 3691175943) (lf 106115490054304) (lf 16040960203) (lf 10201563160)) (node (lf 2342934) (lf 13758980237) (lf 16443654356) (lf 13087801408)) (node (lf 1450125) (lf 48934106488855) (lf 3162411) (lf 1450125))) (node (node (lf 10537246859) (lf 66524816023577) (lf 1827031) (lf 3482023)) (node (lf 10330428896601853558792) (lf 1679561) (lf 1639378441399468108) (lf 11677319203)) (node (lf 319523) (lf 6510223433) (lf 942139) (lf 16107724912)) (node (lf 1450033) (lf 48934106603545) (lf 3506487) (lf 1450033)))) (node (node (node (lf 1597575) (lf 1466419) (lf 119311441666201) (lf 3342667)) (node (lf 7674638256168252850316) (lf 102816351084699) (lf 893029) (lf 3383707)) (node (lf 102814874558611) (lf 7047159881) (lf 1085498367919587536) (lf 131953073193006)) (node (lf 100067236438150) (lf 1728595) (lf 3482023) (lf 15435874405))) (node (node (lf 13355901063) (lf 31339772698647) (lf 14832787659) (lf 3293529)) (node (lf 12013756563) (lf 12685107357) (lf 108807456308923179341512744) (lf 95667712540696)) (node (lf 121506840682651) (lf 1663115) (lf 134156727894226) (lf 105565599039546)) (node (lf 12550758539) (lf 7852499029) (lf 3473695) (lf 12550758539))) (node (node (lf 5033385995) (lf 31339772813337) (lf 53332555702301) (lf 3539303)) (node (lf 118207768879251) (lf 581699) (lf 16040878283) (lf 102265050841116)) (node (lf 123705863938201) (lf 15906611405) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 1941645) (lf 1540278906820018198) (lf 3359023) (lf 1941645))) (node (node (lf 96216999387275) (lf 136902151184567) (lf 193520556802136) (lf 3309941)) (node (lf 119307817394327) (lf 1630279) (lf 16175177933) (lf 14362001443)) (node (lf 1315106070263562274) (lf 7583965201) (lf 8389501021) (lf 16644595832)) (node (lf 62126769446959) (lf 66526426882121) (lf 3350935) (lf 62126769446959)))) (node (node (node (lf 106662426919046) (lf 133603213631667) (lf 136903762026649) (lf 3490127)) (node (lf 5570207763) (lf 102816283967642) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 12550643867) (lf 14564270279) (lf 1990771) (lf 102266795671606)) (node (lf 3825541159) (lf 133605092925651) (lf 3178761) (lf 1015909))) (node (node (lf 9740205152083120300038) (lf 1396146124410372118) (lf 14967005339) (lf 3473761)) (node (lf 117108525703317) (lf 175926223011896) (lf 132506789404873) (lf 10201096216)) (node (lf 8117414157133615939732) (lf 7315497035) (lf 2007157) (lf 123157785346106)) (node (lf 12550791339) (lf 14832836821) (lf 3195173) (lf 12550791339))) (node (node (lf 13624270987) (lf 66524816023607) (lf 15101304989) (lf 3342697)) (node (lf 118209782145171) (lf 1630403) (lf 130857723248842) (lf 117658213859356)) (node (lf 106113677861009) (lf 5436432455) (lf 136905641238745) (lf 12885917760)) (node (lf 166029477404714) (lf 999917878962176198) (lf 3522863) (lf 166029477404714))) (node (node (lf 95667176464518) (lf 136352328261814) (lf 123709890961569) (lf 3424633)) (node (lf 6789122479188201341064) (lf 5839052807) (lf 1958119) (lf 16241279011)) (node (lf 56628540153895) (lf 132506252353741) (lf 68727329235005) (lf 14362124374)) (node (lf 62126769446929) (lf 66526963769417) (lf 3473729) (lf 62126769446929)))) (node (node (node (lf 2617434119) (lf 133053122240658) (lf 136903761928345) (lf 3293523)) (node (lf 5570256915) (lf 68723839311931) (lf 128108608643239) (lf 117657408552976)) (node (lf 1286173) (lf 14027399305) (lf 64329148424243) (lf 117659958689846)) (node (lf 3825541129) (lf 133605092909203) (lf 3490065) (lf 15436054630))) (node (node (lf 110511187370119) (lf 100617327796375) (lf 122060556353690) (lf 3162467)) (node (lf 5838675991) (lf 106115557171361) (lf 131957033582792) (lf 126454038577176)) (node (lf 19193348118) (lf 6241755149) (lf 68727597867061) (lf 133053390143546)) (node (lf 1548459) (lf 16443416725) (lf 3326245) (lf 1548459))) (node (node (lf 7453250302387237781643) (lf 35737953542169) (lf 123709890863261) (lf 3285391)) (node (lf 963870385950048390) (lf 11953940565911115726914) (lf 130857051963562) (lf 131951865233436)) (node (lf 864779649611399312) (lf 22414966854) (lf 136905573990584) (lf 15033983072)) (node (lf 1071953480082866342) (lf 999917328870719638) (lf 3309875) (lf 1071953480082866342))) (node (node (lf 1225023082331250696) (lf 4094124075) (lf 1013431976714698912) (lf 3539321)) (node (lf 7969822190145161560200) (lf 127008023044231) (lf 62129722499121) (lf 102266258800686)) (node (lf 56628540137479) (lf 123709085524113) (lf 3162371) (lf 136353804124246)) (node (lf 16174686383) (lf 103972048137830297449857048) (lf 3178821) (lf 16174686383))))) (node (node (node (node (lf 9518817198302440800262) (lf 16174817457) (lf 136904298930391) (lf 3342661)) (node (lf 6493974569610265067656) (lf 103916399648939) (lf 133056343859394) (lf 3375485)) (node (lf 3959644179) (lf 5973286983) (lf 1657386792259289136) (lf 123156980039726)) (node (lf 127005875364007) (lf 1080978823225868432) (lf 3326211) (lf 133055940280416))) (node (node (lf 11208351879) (lf 3825639445) (lf 14967087315) (lf 3490135)) (node (lf 10403111059) (lf 11658900734477227950108) (lf 1908841) (lf 136349106503696)) (node (lf 10478164998020038606868) (lf 1663051) (lf 134706483716275) (lf 133053121708086)) (node (lf 12550791339) (lf 7852433491) (lf 3359007) (lf 16241361010))) (node (node (lf 1138699) (lf 100617260679318) (lf 68725987057749) (lf 3424615)) (node (lf 5838659591) (lf 106115489988768) (lf 15906660555) (lf 10469269532)) (node (lf 19193348118) (lf 14832771277) (lf 16645005524) (lf 117660629778496)) (node (lf 1941681) (lf 1540279456911474758) (lf 3195179) (lf 1941681))) (node (node (lf 13758472331) (lf 66524279021593) (lf 1843297) (lf 3506545)) (node (lf 10330573028832560988180) (lf 1745097) (lf 16175177933) (lf 12214255651)) (node (lf 352291) (lf 7583965257) (lf 207816020082746) (lf 16241279043)) (node (lf 35737416622121) (lf 53332287348809) (lf 3522871) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 136903762043033) (lf 3359055)) (node (lf 7674638256168252850312) (lf 103366643826858) (lf 958565) (lf 83572547584016)) (node (lf 10537361555) (lf 5973286921) (lf 1085498367919587504) (lf 133052584837166)) (node (lf 126456052433063) (lf 63227757748243) (lf 3514795) (lf 16107044965))) (node (node (lf 13356032135) (lf 1396146674501828646) (lf 14832787611) (lf 3318163)) (node (lf 14161240211) (lf 12953559197) (lf 108807751456828358694338600) (lf 100065759117336)) (node (lf 121508719763613) (lf 1679437) (lf 134156727894194) (lf 12482797626)) (node (lf 1532075) (lf 14564368595) (lf 3490079) (lf 1532075))) (node (node (lf 5033517067) (lf 66524279136309) (lf 68725987057693) (lf 3211625)) (node (lf 100615582834823) (lf 614467) (lf 16040878251) (lf 105563585773596)) (node (lf 106113677893777) (lf 14832738445) (lf 1693419988130267192) (lf 131954281152576)) (node (lf 1062952877965000844) (lf 119311441748167) (lf 3440943) (lf 1062952877965000844))) (node (node (lf 96216999387271) (lf 136901614297241) (lf 193520556802128) (lf 3342709)) (node (lf 101715631349909) (lf 5839069255) (lf 1974511) (lf 15033172003)) (node (lf 1368103) (lf 53331750395921) (lf 8389500989) (lf 1015875)) (node (lf 62125695688721) (lf 66526426882073) (lf 3375425) (lf 62125695688721)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 136904298930377) (lf 3539279)) (node (lf 1812127763) (lf 1548349) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 12550627475) (lf 15638012103) (lf 7852679267) (lf 105565330604086)) (node (lf 7046766631) (lf 16309199059) (lf 3293449) (lf 131956831289446))) (node (node (lf 9740205152083657170950) (lf 101717107957927) (lf 14966939803) (lf 3490145)) (node (lf 116558702747794) (lf 175926223011888) (lf 136904835915977) (lf 13087473688)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 68727597867123) (lf 12483076154)) (node (lf 11745452171) (lf 16443449557) (lf 3227941) (lf 11745452171))) (node (node (lf 11476885643) (lf 31339772715033) (lf 14832803997) (lf 3244397)) (node (lf 118209782145159) (lf 1663171) (lf 130857723248810) (lf 123155772080156)) (node (lf 123705863905425) (lf 183623811153990) (lf 136905641238713) (lf 14362001475)) (node (lf 166029477404710) (lf 8191327264458147414166) (lf 3211569) (lf 166029477404710))) (node (node (lf 95667109314694) (lf 136351858475160) (lf 123709890896033) (lf 3449251)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 1958063) (lf 16643981347)) (node (lf 30239724199943) (lf 123709085556881) (lf 14020088509751603462204) (lf 126458199326806)) (node (lf 11216124826914795094032) (lf 53332287234073) (lf 3506497) (lf 11216124826914795094032)))) (node (node (node (lf 9597689991) (lf 133053390676114) (lf 8265118743802991411352) (lf 3342675)) (node (lf 5570453523) (lf 68723570860061) (lf 1071984270166999238) (lf 123154966773776)) (node (lf 51129237069837) (lf 15638143177) (lf 7718330419) (lf 123157516910646)) (node (lf 7046897705) (lf 16309182611) (lf 3522833) (lf 133057014022256))) (node (node (lf 110511187435657) (lf 828762948696850582) (lf 122060556288154) (lf 3260771)) (node (lf 47832447000599) (lf 106115557105825) (lf 136355080093896) (lf 131951596797976)) (node (lf 19193348118) (lf 14027432139) (lf 112434528969722038816768052) (lf 136351925076026)) (node (lf 1400973) (lf 9003002018649834406036) (lf 3162407) (lf 1400973))) (node (node (lf 15944059559947) (lf 66524816023605) (lf 1008927826794610844) (lf 3375473)) (node (lf 1253401) (lf 1646787) (lf 1941613) (lf 133051376877596)) (node (lf 1008894837687255184) (lf 1712209) (lf 136904768684216) (lf 15435874371)) (node (lf 1071953480082866318) (lf 1777753) (lf 3359031) (lf 1071953480082866318))) (node (node (lf 88520417992841) (lf 4094124059) (lf 1013431976446263456) (lf 3187075)) (node (lf 1269787) (lf 963880284776317062) (lf 62129454063665) (lf 105564793733166)) (node (lf 88858040197222780681601030) (lf 132505178546321) (lf 3187075) (lf 14362312790)) (node (lf 106114751783057) (lf 123709622509781) (lf 3195205) (lf 106114751783057))))) (node (node (node (node (lf 1138823) (lf 16174686353) (lf 123709622509721) (lf 3162443)) (node (lf 7674566190327676371080) (lf 103916399648923) (lf 827491) (lf 3391869)) (node (lf 3959644171) (lf 5973352521) (lf 132507057856689) (lf 11677769774)) (node (lf 127005338427527) (lf 1080987069898653840) (lf 3350935) (lf 136354475212896))) (node (node (lf 13355835527) (lf 7852236853) (lf 14967087307) (lf 3539287)) (node (lf 12013723795) (lf 12953559227) (lf 66528037642343) (lf 9664692240)) (node (lf 10478164998020038606860) (lf 1486229663507824650) (lf 134706483585203) (lf 136351656640566)) (node (lf 11745452171) (lf 6241853525) (lf 3408159) (lf 16644014200))) (node (node (lf 1812045835) (lf 1515577) (lf 53332555767837) (lf 3457383)) (node (lf 5838921751) (lf 106115221553312) (lf 15906660523) (lf 95667980976156)) (node (lf 88521223381137) (lf 15906513101) (lf 2039929) (lf 123158187999296)) (node (lf 1548429) (lf 1540279456911474710) (lf 3244331) (lf 1548429))) (node (node (lf 10537279629) (lf 94300641405253634983526424) (lf 53332555800657) (lf 3539313)) (node (lf 84122774184073) (lf 1745101) (lf 1974509) (lf 12482723875)) (node (lf 417827) (lf 7584096337) (lf 8389566557) (lf 16241942642)) (node (lf 62125695688745) (lf 66526963769431) (lf 3211577) (lf 62125695688745)))) (node (node (node (lf 1597579) (lf 92487031319405306755432466) (lf 136904298930389) (lf 3440975)) (node (lf 7674638256168252833928) (lf 103366643826842) (lf 1892455) (lf 85771570872336)) (node (lf 102814874558603) (lf 7047028745) (lf 1085498367919390896) (lf 136351119769646)) (node (lf 126455515504774) (lf 12470512450370236071954) (lf 3547567) (lf 16241279077))) (node (node (lf 7305658333200028598407) (lf 1396146674501828630) (lf 14832722075) (lf 3375457)) (node (lf 14161436819) (lf 1581121) (lf 108807751488355205353373736) (lf 102264782405656)) (node (lf 6936696433977169445004) (lf 5436448843) (lf 134156727763122) (lf 13087752250)) (node (lf 1400971) (lf 14832804051) (lf 3522847) (lf 1400971))) (node (node (lf 10403045515) (lf 35737953558569) (lf 15101305045) (lf 3228009)) (node (lf 118207768879239) (lf 680003) (lf 16040681643) (lf 10469531676)) (node (lf 123705863938193) (lf 15906480269) (lf 1693419988130136120) (lf 133053792796736)) (node (lf 1433647) (lf 119311441748119) (lf 3457327) (lf 1433647))) (node (node (lf 79174434898054) (lf 136902151184537) (lf 193520556769360) (lf 3252619)) (node (lf 101715094446217) (lf 6912811079) (lf 16175194343) (lf 15435874339)) (node (lf 30239724216359) (lf 62127843385361) (lf 8389369917) (lf 1597564)) (node (lf 35737416572945) (lf 66526963769429) (lf 3408193) (lf 35737416572945)))) (node (node (node (lf 1543577607) (lf 133603213598867) (lf 123709622395033) (lf 3162451)) (node (lf 3422740499) (lf 35738222026805) (lf 1612345848116068390) (lf 105562780467216)) (node (lf 12550627467) (lf 14564335817) (lf 7852679251) (lf 12214362166)) (node (lf 3825606697) (lf 16309215443) (lf 3326217) (lf 133056342933606))) (node (node (lf 84122371432583) (lf 101717107957911) (lf 14161633435) (lf 3514795)) (node (lf 1237015) (lf 175926222979120) (lf 136905372803273) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 66528306159669) (lf 126456320278586)) (node (lf 12550758539) (lf 14564368533) (lf 3260709) (lf 12550758539))) (node (node (lf 13624369291) (lf 66524279136297) (lf 14832738461) (lf 3309933)) (node (lf 819738705199775878) (lf 1728707) (lf 130857723052202) (lf 10469810204)) (node (lf 123708011454617) (lf 22415016010) (lf 136905574121688) (lf 14362894422)) (node (lf 166029410254886) (lf 999917878962176150) (lf 3162419) (lf 166029410254886))) (node (node (lf 1187857) (lf 1531963) (lf 1013431976714764496) (lf 3473785)) (node (lf 7969822186296669536392) (lf 118210990497927) (lf 16040911023) (lf 1015843)) (node (lf 56628540203047) (lf 132505178579089) (lf 1958111) (lf 131955757547606)) (node (lf 12953460911) (lf 66526963769369) (lf 3522881) (lf 12953460911)))) (node (node (node (lf 11208302727) (lf 3825639475) (lf 9150593986187843240088) (lf 3359063)) (node (lf 10134659219) (lf 35738221977629) (lf 1071984270166999206) (lf 126453501706256)) (node (lf 51131384569883) (lf 14564270217) (lf 7718199347) (lf 12214640694)) (node (lf 7046766601) (lf 8929188018558074372242) (lf 3424537) (lf 136355548954736))) (node (node (lf 83572548509830) (lf 101167352135846) (lf 120960373571738) (lf 3309923)) (node (lf 3691175955) (lf 106115288670369) (lf 136355549880520) (lf 133051108442136)) (node (lf 19193348118) (lf 14832738507) (lf 112434676543674628493180980) (lf 12483264570)) (node (lf 1941675) (lf 1761367) (lf 3309863) (lf 1941675))) (node (node (lf 42333143965709) (lf 35737953443865) (lf 1843423) (lf 3441009)) (node (lf 31337759301641) (lf 1679555) (lf 68727060930637) (lf 136349911810076)) (node (lf 1008911880453062808) (lf 6510223437) (lf 1024115) (lf 15436636262)) (node (lf 1071953480082833550) (lf 53332287348821) (lf 3424567) (lf 1071953480082833550))) (node (node (lf 114908697059465) (lf 3959840811) (lf 1859683) (lf 3219847)) (node (lf 1946378259) (lf 1035937878814244998) (lf 1657386792527921232) (lf 11677491246)) (node (lf 88859811084653856798556166) (lf 132506252353681) (lf 3227907) (lf 15033213024)) (node (lf 132504104607919) (lf 136903762043093) (lf 3227973) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c123d4c39707a5 0x138a3d5c69d03da 0x7cc37e47ad8916 0x7ac34b47af83da) (w 0xd523d7c7af0d22 0xb4424947b186ce 0x5a424a47b38596 0xc5c17447b582c6)) (q (w 0x1ee60f986a48f6f 0x190a3ddc7af0a09 0x1a2c2d247bd8d16 0x4fc3e0c5ed0f7f) (w 0x1f1633a85cc8f87 0x1a2c2f647c78c8a 0x1e0c1fb86bc8f93 0x163c2fb47cb8f3e))) (q (q (w 0x191433a85a88bef 0xadc2c685f48f9b 0x3f414747cf8b5a 0x1f4e33a86728fa3) (w 0x1f5e2a687d58be2 0x1f6633986750cbd 0x120c24e47db8a0a 0x1f7e20582e88fbb)) (q (w 0x18c23f0c68b0b95 0x1f9633987e38cea 0x1fa62a787e788de 0x18ba3f5c4a70a95) (w 0x1fbe0a187ed8f7e 0x18ba3f8c68b0ce1 0x1ef433847f38d16 0x129c3f584930feb)))) (q (q (q (w 0x1fe62c586468fef 0x17723e4c7c90b95 0xcf43db47fb8fe2 0x1ffe345865c8ffb) (w 0x11ba400c35105d1 0x163c2d748038c5e 0x1952403c141100b 0x138e27185b50cde)) (q (w 0x7822cdc6370b35 0x68414846558366 0x5040e980fd1013 0x16462c885a50b96) (w 0x90a2e5c2130481 0x1972405c0cd0306 0x3f4148480d8fc2 0x20460f582b6901f))) (q (q (w 0x204e2e786630b55 0xf6240ac0c90481 0x129c3dd4817819e 0x206610b80128f77) (w 0x8b22ebc67d0bad 0x1ffc321481b84a6 0x207e02984d6903b 0x204c0a0482183ba)) (q (w 0x1f4614a87d09047 0x1ff2412c0b90285 0x10ec23c847b075a 0x50a3fec45f087a) (w 0x20a615a88278f82 0x18d2415c7570025 0x20be2fa882d8c6e 0x198c308483188da))))) (q (q (q (q (w 0x20d61bc847c9067 0x1744309c6370c25 0x20e62c485de906f 0x4a41dc7ed08d9) (w 0x44c397810d0222 0x20fe3b78012907b 0x4a420c7430025 0x1cbc00948438eb6)) (q (w 0xb0c0e082c6908b 0xb6c2c38604908f 0x10043ef48498b76 0x173e2c585ce8803) (w 0x4623efc5f303aa 0x1772425c00f0022 0x1f542a7484d8d16 0x214642685ec909f))) (q (q (w 0x8c4429c58d0bc5 0x19d431048558b5a 0xf2442cc5a910af 0x2176345861e90b7) (w 0x169242fc3c90ce2 0x20e42d445a58ffe 0x14142c7866690c3 0x16b4429823290c7)) (q (w 0x219e38c801290cb 0x183a2c7c58f0ba5 0x94c3bd486990ae 0x912435c7450e36) (w 0xf9c393486d830a 0x18ba437c71d0e36 0x1a24343487190ba 0x16362c685ac8d0f)))) (q (q (q (w 0x1c743a382530f0d 0x179c33f85b28b5b 0x216c09e45e782d6 0x83c2c085d8827b) (w 0x17ec16d45818b6e 0x5ac2c385ba90e7 0x16ee02781e08b0f 0xa3405582350026)) (q (w 0xf2243ac1a50522 0x11842bc48778c3e 0x21ee08b829090f3 0xb0443ec1b90519) (w 0x1f84317487f854e 0x220e41782b49103 0x221638281b11085 0x76a443c39907ad))) (q (q (w 0xb5c1ed48898366 0x6cc26b488b85a6 0x223e0ff82c0911b 0x1af2271c4e302d5) (w 0x120c26a48918a0a 0x22563ef82b49127 0x18bc44bc68b0c19 0x4ea44dc3591133)) (q (w 0x12c43d0413b90c2 0x191424b489d8f36 0x228641985aa913f 0x162444f48a386b2) (w 0x1ddc2588774913f 0x1f163e285de914b 0x9a4453c157108d 0x228e45181429153)))))) (q (q (q (q (q (w 0x183a455c85b0285 0x13dc25048ad8cea 0x6140f048af830a 0xa6c14c86e09163) (w 0x1b1c15187109167 0xb4c16c84a2916b 0x22e62538496916f 0x99a45dc7cf0285)) (q (w 0x16ec14842678bce 0x4a2ddc5770362 0x115c09845e78e02 0x7544098142917b) (w 0x143418c84bc917f 0x40c36c48c18a1e 0x84412048c38e6e 0xc7428848c58192))) (q (q (w 0x162c33048c7862e 0x1c0c1f3870e9193 0x6ec0e484d69197 0x233e3ec8550919b) (w 0x1102468c1e9056d 0x235619288d38716 0xaca46bc39105d1 0x1f140eb48d98bda)) (q (w 0x236e33e857a8f8b 0x23760b580050b62 0xad246fc4a50a99 0x12470c1d30f92) (w 0x15422bdc57d0af6 0x1b022bec2310ff6 0x1bf23fdc25104a6 0x2022471c6f904a6)))) (q (q (q (w 0x9642a748e5852a 0x23a60bb849891cf 0x136a475c58b0bc1 0x136a476c05500ae) (w 0x752477c05100a6 0x94c15b480d901a 0x1ffe3ff860c91e3 0x162c2f948f38a0a)) (q (w 0xe64220458b8cc2 0x21441174661822a 0x4ec11748518566 0x23d612c80b90277) (w 0x77247bc1150875 0x191a47cc1bb0382 0xec41cf48eb91d6 0x16242ef822c91f7))) (q (q (w 0x5dc11645898416 0x23f60f185108bbf 0x23fe16a82d70881 0x124a30bc67d0c2d) (w 0x19f43034901894a 0x240e18f808e8c0f 0x1a82482c1e30a05 0x7ac483c70b03d2)) (q (w 0x1ebc4834909839e 0x242e12c8750920f 0x1912486c3970881 0x1144174490f8cea) (w 0xa7614e86cc9223 0x244e014802d07b5 0x183248ac3b305d1 0x12f428547f18fe2))))) (q (q (q (q (w 0xff420182e8922f 0xba248cc3d707fb 0x150c2ab491b882a 0x247e2278910923b) (w 0x8c2490c3ed0a9d 0x1572475c49711d6 0x24961238923894a 0x1102493c4bb0aad)) (q (w 0x173c0e949298656 0x174e43185d29257 0x4a431c18f0489 0x20e4117492d8d6a) (w 0x1446d85fa925f 0xde417448db85b6 0x24ce10982449263 0x24d623e834508f1))) (q (q (w 0xa4249bc2130525 0x21240b54939854e 0x11ec18b84789093 0x1be412886aa9277) (w 0x220e441846a927b 0xf5a49fc6370cc9 0x100440b4941872e 0x250e1f4846a902f)) (q (w 0x25161ed831307ad 0x14642c0c58102d5 0x13cc44949478442 0x4fc42c83c69127) (w 0x252e3f6846a9293 0x10e407e8443027e 0x25361cb8463121a 0x253e220833f0875)))) (q (q (q (w 0x14c24a8c0bb027d 0xdd423d49538426 0x120c295495582b2 0x8bc430814292af) (w 0x256e15182b292b3 0x152a427c84f0565 0x127429584a50a66 0x257e258851092bb)) (q (w 0x21c423749618aee 0xb0a4b2c3c912c7 0x104417449678292 0x12942884969882e) (w 0xadc2a881e312d7 0x103c48d496d84c6 0xdce1b989309237 0x504498c7ed08dd))) (q (q (w 0x4fa4b8c36912df 0x1f9c2a849738206 0x216a3f3c4a707ee 0x25d64a880bb07d2) (w 0x10a46bc2d511ad 0x25de047808b003a 0x18d24bcc7af056d 0xd9c281493f927e)) (q (w 0x25f61b3846c92f7 0x25fe2a084e7097d 0x15dc4c0c32b09b5 0x6dc10c49838906) (w 0x3424189830a62 0x11bc44c8354930b 0x8bc4298624930f 0x262614a829090a7))))))) (q (q (q (q (q (q (w 0x8ba4c5c20b045d 0x139c493498d90c2 0x1564123822e931f 0x178c3248493094a) (w 0x26461e486250c6e 0x1aaa4c9c20b0df2 0xbc44c98413017a 0x263c1ee83ff0e06)) (q (w 0x1504295852f08fe 0x11aa4c9c7090df2 0x31c1e486210fc6 0x110c17888cb0fc7) (w 0x117c21f87030e0a 0x2614384899308c6 0x21640a149938df2 0x4fa4cbc3c7132b))) (q (q (w 0xffc4c749999262 0xd9c27f499b8a82 0x1aac05e8990933b 0x82c4c783dd0826) (w 0x1be438485410a5e 0x267e063813c9323 0x268638188cb01fa 0x26844d1c45f0e09)) (q (w 0x118c38182f11322 0x15426d847f0df2 0x261438485771326 0x15044ab899a930b) (w 0x264e0db89369323 0x11ba4cdc1af1305 0x158438849a186c6 0x264c4d3c6fb134b)))) (q (q (q (w 0x25d435549a9930a 0x263c48d84130e0a 0x3f417387010a82 0x26ae4cd870905e2) (w 0x1264249819502f9 0xf1431286370c92 0x17ac2df861d071e 0x142c185850c5a)) (q (w 0x1b8c37f80c50182 0xbc407e8045027a 0x144c4d188cb0e06 0x136c23f82290742) (w 0x266c384857700aa 0x118c38189a91356 0xa4a0bec32b130a 0x269c40c8531098e))) (q (q (w 0x158437d41958e02 0x4c0ca8711022a 0x21da0bec70102fa 0x3f44ba41958d16) (w 0x1c0c1788705087e 0x246c20983b30d56 0x1c042a08991131e 0x259a1d0c70905ce)) (q (w 0x233414645bf8552 0x254c10984c710ef 0x181630282da930b 0x15dc37c8985134d) (w 0x263e07e813e930b 0x10fa4c8c44308d5 0x18bc2d48991131e 0x187c310868b0cea))))) (q (q (q (q (w 0x232c4c280c70792 0x118c4d1870305e2 0x269a1d0c7090742 0xaa4363498592a6) (w 0x153c2ba88e3089a 0x187c34586710d0a 0x31c14883c9052a 0x232c4c286f90432)) (q (w 0x10d4381870505e2 0x1c3c388846308be 0x14ac29885330a82 0x1c241d084c50992) (w 0xe860be800909ba 0x1274264c02d093d 0xe84241852b12fe 0x136a0bec57702fa))) (q (q (w 0x1fd42a843a188fe 0x1c2438584a70926 0x11ac3f985dc8d0b 0x13042bc45dd845e) (w 0x207424944c18a56 0x1fd6253836709fe 0xe1240ec6370c49 0x13b423b847902aa)) (q (w 0x26160aa847c92ff 0x15e24c8c2ff07a5 0x17dc4ad499b8986 0x17e42f249a38c72) (w 0xf4c01583d68bcb 0x10e41dc84c09353 0x5f60be899b02fa 0x130627f893f08d1)))) (q (q (q (w 0xd9c3d887ff09fd 0x26ae2f282329337 0x90a4c8c9a91321 0x11aa4d6c02d0056) (w 0x101449349af87ba 0x26ce20284769363 0x8fc1208029031d 0x26de27482e8936b)) (q (w 0x249a0bec70102fa 0xbc41e249b98762 0x1c041ca89b69377 0x31c09f417d82fa) (w 0x10f407e8950937b 0xba448d89b8937f 0x27060aa86aa9373 0xb6c31d867d0bf5))) (q (q (w 0x270e1ca82e88bf7 0x124a4e2c4ed0af1 0x215c1e349c7894e 0xd9c23449c98c62) (w 0x273627985789397 0xbf22ffc5ff05b5 0x273e24e849f005a 0x14b24e8c4bf0939)) (q (w 0x12c42ab49d38a8a 0x275e135824293ab 0xbfc1ed80b71299 0x2766380899107ba) (w 0x1be24edc95b0df9 0x253405b80b91266 0x27642b089130df6 0x1aac380899107ba)))))) (q (q (q (q (q (w 0x1c443808991081a 0x253638082e90652 0x253438284051321 0x263a4a6c4630e02) (w 0x110c1b380c71076 0xba44a783290872 0x1be4381870b0e02 0xca4228843893b3)) (q (w 0x27644efc70513bb 0x27664a6870105d2 0x9024f0c4bb0ab9 0x25d4355826d019a) (w 0x45c08a82130026 0x3f438185610df6 0xbc438082e9129e 0x2764384894d0e06))) (q (q (w 0x1c4438082e913be 0x276623f8492929b 0x1bea4efc0bb0d55 0xca426b8561035a) (w 0x15dc0be870105d2 0xb6a4a6c711129a 0x18b417786038c06 0x5ac23f85b90926)) (q (w 0x14e429d81970a56 0x1fac2a885050a66 0x18dc33c86490cca 0xd9c25384690c6a) (w 0x278e19484388c6b 0x26441ee86350886 0x1c1c37186ff0e0a 0x1c04174832d0e12)))) (q (q (q (w 0x27964a6870f0e16 0x14aa4f3c2630d55 0x244c12149e98a8a 0xba44ee89e493d7) (w 0x232c31a49e58e02 0x10e422184510e0a 0x1b8c37f89e50652 0xba419687090e0e)) (q (w 0x2534387870b0e02 0x27b613182b293cb 0x152a4f2c9e50e21 0x15c423449ef8fca) (w 0x190c345862f0e22 0xd9c24987f50fee 0x134c465847f05e2 0x1c0c22f83290e0a))) (q (q (w 0x129c4f2857708c6 0x5f4385894d0e1e 0x253638082e90e12 0x17e405b85af0285) (w 0x279644c846c8b5f 0x27ce1b489f186ae 0x5024fac1b90a1d 0x184630886630b56)) (q (w 0x27e607e89f786b2 0x27d41ae8345087e 0x15e4231870305e2 0x27d6276832909ae) (w 0x25324fdc89b08dd 0x5f438082e913ea 0x104c2ad494d8e12 0x27f61d9843893eb))))) (q (q (q (q (w 0x27fe27684cb124e 0x15e2500c1170881 0x25342a0852b13fe 0x280e05d896493ff) (w 0xf742098a058d56 0xbc4385892706ce 0x19244804a078e12 0x18941ae86370a16)) (q (w 0x1aac05d83c912ca 0x8ba312c3dd0826 0x1bec10986f9018e 0x198c2f0820b0ac2) (w 0x129412384930c8e 0x281c31285570ab6 0x1c44381870505e2 0x27fc2bb846308be))) (q (q (w 0x1504295852f08fe 0x18964a6870902fa 0x18de3d887f10fd5 0x13b448b835d130d) (w 0x232c17886370e16 0x10e419289910e06 0x1894387817d0e02 0xee41da85330e12)) (q (w 0x1c044c847f1929a 0x2ec42f854a9203 0x1aac17884a707da 0x15e4276897f0e16) (w 0x1fc438289010e06 0x1c24312870f05ce 0x25341dc83b50a66 0x130626f84c08fe3)))) (q (q (q (w 0x14ac42fc4cb0871 0x1fc44a685790766 0x1c1446589ca9203 0x18bc21c8443089e) (w 0xbc424986430d16 0x26443858703094e 0x1c2438084ed0996 0x11fc312870f129a)) (q (w 0x15e448087f10a56 0x24064d1846a8fe3 0x25fe38489c70e15 0x129c31a83670981) (w 0x1fd42b887f68983 0x1912260c2f10982 0x25fc3d88635915a 0x130438846458e16))) (q (q (w 0x1c1c37186ff0e16 0x1fde384852b08fe 0x11bc3f9c7f30c85 0x1c2428684a50926) (w 0xd741c188ad840e 0x1c1446587f7122e 0x1c2417382f108be 0x11fc38185770e1e)) (q (w 0x253431287f10a56 0xc9426947f782fa 0xbc4260863708fe 0x134c19289868983) (w 0x11fc45646378aee 0x245c1ae83830c6e 0x1bfc17884c10e16 0x15dc38487070dc6)))))))) (q (q (q (q (q (q (q (w 0x1c4422f87051196 0x1fc438187f70a66 0x5f44a682e70e1e 0x13063f884630c4a) (w 0x1ec2312c2a9051d 0x117c2bc463785e2 0x1fde19482e88fe3 0x1304456c4f30fe1)) (q (w 0x232c252854a922f 0x25363878701139e 0x26a44d1c0a70025 0x19c44a6846307ae) (w 0x1c043d8860d0d16 0x2744175870b064a 0xd74237460d80b2 0x19d40dc86310a1e))) (q (q (w 0x118c465894d0ce6 0xed42a0860d0af2 0x14c429585330e0a 0x5f424184d31126) (w 0x1fdc48b84c109e6 0x5f424184d30e02 0x142a260c4c109e6 0xe54260460d8962)) (q (w 0x245e38089110ce7 0xd741ba81570f75 0xfb423b84790d56 0x197431183c507ba) (w 0x190c323868b0cc6 0xe5c38182f112fe 0xe2c33982e9122e 0x130423f85770e12)))) (q (q (q (w 0x190e276870b0e02 0x19d42d48451137d 0x1aac17883c50c42 0x26e41ee84190e06) (w 0x190c38789271362 0xe2c38085230996 0x13b42bb87090982 0x191e131884e8c87)) (q (w 0x269a339c251056d 0xa411f49178516 0xd744fb494d8482 0x114438482f108ee) (w 0x254435549b181fa 0x16a43f5870f0832 0x188434586750ce2 0x26c41ee83c50c3e))) (q (q (w 0x3f448b852d0a66 0xca422884d9087a 0xe5438182e905e2 0xe2c0be8701072e) (w 0x1c2c2bb87090982 0x156a30fc64309da 0xb64242462184d6 0x190e05080b4890b)) (q (w 0xbf2180c2d30601 0xb5c1cf42fd85a6 0xbfe16982fe873f 0x241a345c4631219) (w 0xb5c47d4907855e 0x24361dc854491f7 0x12aa48bc4611365 0x123429f44ab8912))))) (q (q (q (q (w 0xc9e16683268a7f 0x12b20d1c1650345 0x122425744ad8912 0x14f6246853c895f) (w 0x1382107c167041d 0xb3c1c744e18916 0x6060b18180871f 0x12020bfc16302fd)) (q (w 0x12344a3416982d2 0x160e2c180048903 0x122c2c5850009 0x16c40b540058afe) (w 0x16c62d9816a8aff 0x5aa2d9c5b502d5 0x16e40b545b58b6e 0x16de2fe82da82d7))) (q (q (w 0x159216dc60105b5 0x1a0c2b245b98d02 0x168e34485a28acb 0x16622cfc6750b3d) (w 0x17e42ce45998cc6 0x17e633e863a8b3b 0x170a2dec67d0b79 0x19fc2e245c38cfa)) (q (w 0x16c633f85b08b8b 0x193a2dbc67f0b6d 0x19bc00245fd8cde 0x16ce33785b2800b) (w 0x18f22ffc66f0bfd 0x196c2da46018cb6 0xb6e32d82da8b6b 0x186a2cac62d0b29)))) (q (q (q (w 0x18b4315461b8c5a 0x160e31685828c57 0x165a301c62d0c05 0x17ac2e045978bd6) (w 0x16162f585848b83 0x5a624382d102d1 0x4a2f5c2d90025 0x1d7c009462d8592)) (q (w 0x18f63b380128c77 0x4a327c7630025 0x1dac009465b8da2 0x19be34c80128cc7) (w 0x1302240c1670901 0x180a33ac7011386 0x1fc233ec3eb07c2 0xca4269461f8c3e))) (q (q (w 0x117c4e6861e8cff 0x1a0614c82b28c3f 0xada341c34b0a1d 0x2a4431468984c6) (w 0x162c28146998012 0x1f4c2a846d1856a 0x21a41ad49478b52 0x14b41d885309363)) (q (w 0x26e606389589367 0x15e24dfc61106b5 0x3042c249cb89de 0xad24e8c143018a) (w 0x27524ffc7af116a 0xab41624a078a82 0x282e46485029413 0x90a506c5450a5d)))))) (q (q (q (q (q (w 0x53c23d4a0f8312 0x284e22d83751423 0xadc3eac7d50aa1 0x285e4028142942b) (w 0xdac308c61106ad 0x286e17d83da9433 0xd5250ec40f140d 0x13744824a1f85d6)) (q (w 0x287e50f83d2920b 0xf62510c1bf09b5 0x2f41e34a23816e 0x289e26e84fe944b) (w 0x1942514c0250025 0x2ec4cb46518c06 0x180c32b4a2b87da 0x193425544e189c2))) (q (q (w 0x2942f346578b62 0x15c516c3d71352 0x1fc2517c4390876 0x28ac35547f189da) (w 0x157c3884a3182ae 0x28d630f8a338e1a 0x1efc3e985ed12d9 0x137c4244a378b52)) (q (w 0x28ee15382c49473 0x117c23c4a3d840a 0x2906123895a947f 0x10e2521c0fd0879) (w 0x1432522c38b064a 0x2bc34c4a4789ce 0x1ebc34486aa8d33 0x53c0a8814b0dfa)))) (q (q (q (w 0x2926105828e8d13 0x142a525c02707b5 0xacc37e4a4d894a 0x294610482c4949f) (w 0x294e28783190a19 0x14423eec4f30fb9 0x120c4f44a558412 0x296624184d294af)) (q (w 0x2641c74a5b89e6 0x1f7204cc3c50792 0x224a52ec17d0966 0xc0c16d4a5f8376) (w 0x2641c586190982 0x1c3437f8707078a 0x298e17c85e694c3 0x152a532c7dd073a))) (q (q (w 0x19fa2b8c4ff0ae2 0x118c2bc467f89ca 0x29a610482c694cf 0x286a1a1c343010d) (w 0x6ec26a4a1b81aa 0x118c1cb8a2e94d7 0x194e2c38652945f 0x2964536c3290ce9)) (q (w 0x29763ee8a5d0966 0x29be345811108b9 0x29c6159882f08d5 0x29ce52b82e50981) (w 0xbd43ee831d07a5 0xb945374a758982 0xe5c260832b05c6 0x29de088868a94df))))) (q (q (q (q (w 0x18e253cc0d11281 0x45c4944a7b900e 0x45c195843c9253 0x29fe0d684d694fb) (w 0x2a0608b832b087d 0x2ec541c7ef08dd 0x6dc5314a8586ce 0x120c52c84db02fa)) (q (w 0x298c33a4a8789e6 0x1bec54383290656 0x1c445398561073a 0x296252ec4f314ba) (w 0x13cc531c4831442 0x2a2617c84a2950f 0x2a22545c4a50fb9 0x120c10a85e70312))) (q (q (w 0xbac4ae45e789e6 0x18c444b87d30f62 0x10fc192846f0c5e 0x14c41b384f30156) (w 0x15421f4a898906 0x8642f389830656 0x120c26085311512 0x13fc1758a8a8bcf)) (q (w 0x18cc42e88c9078a 0x296426e846f0c5e 0x179c4c1c38b0862 0x179e1b384f3139a) (w 0x128c33d816d1355 0x1be417c80c712ba 0x254c540820b1032 0x120c38084c10a62)))) (q (q (q (w 0x179c4e6898309e6 0x2974385836709e6 0x28cc46587030e1e 0x29cc2158a8685f3) (w 0x128c18a849e8bcf 0x28cc2f382f892bb 0x179e4e4846a85f3 0x15124c1c0fd0281)) (q (w 0x84c29784c105ca 0x26ac4cf86f89357 0x1c24178843b01fa 0x232c51982f9134e) (w 0x26ac4d349c98e06 0x293424949a79466 0xb944f4847f098a 0xd54385835d0982))) (q (q (w 0x263c21f83250c6e 0x188c40288330ff2 0x1be406383c90c4e 0x232c4e48577134e) (w 0xbe438482f11466 0x225c1ac49a78e06 0xd9c44d84689357 0x14ba526c2f11393)) (q (w 0x158437d8213121a 0x27143854a598e22 0x1f8c37c4a5d949a 0x110c465870314b2) (w 0x1c241788a33134e 0x274a3f1c70305f2 0x84c21e829309a2 0x274e226846a934f))))))) (q (q (q (q (q (q (w 0xaca544c1130d8e 0x238c2a78a8b8ad2 0x19c431385f70dfa 0x139c5294a8d90ba) (w 0x13b43488a8d0412 0xd5433a870b06d2 0x269c19283290c6e 0x28cc1ca870f087a)) (q (w 0x1bec54486231066 0x215c31887110ac2 0xbc43f1838b078a 0x232c38182f90e12) (w 0x11bc1ae850a934f 0x131c4bf8493094a 0x1514149852d08fe 0x15dc384870f0426))) (q (q (w 0x238c2528a54951b 0xda42a7854b0d22 0x11ac237856706ba 0x217433888570c62) (w 0x2932471c5770e1e 0x1c2c1b384a70ae2 0x2a244d38a8d11c6 0x1c3c38885610df6)) (q (w 0x23243fc8a33072a 0x19c442b86310c46 0x1f8c1c583c510ba 0xbe438482f11196) (w 0xd9c1ac45718e06 0x29724d3c70b11c7 0x1f8c2b88443084a 0x232c38182f90e12)))) (q (q (q (w 0x15c6416846e85f3 0xf623f1c4ff0cca 0x86c14948cb85f6 0x297617b83d8949b) (w 0x1c443df862f1511 0xc4c1ed80b7027e 0x3f451783dd0982 0x1bec23183970876)) (q (w 0x2a2617c8a33134a 0x2712546c83b027d 0x17944c54a8f88c6 0xbdc40c82929317) (w 0xc5c18e850a9523 0x13442628a9107a6 0x27a422e81130d16 0x13b453782e305ca))) (q (q (w 0x118c23287010982 0x9643f344c5872e 0xbac1e9840b0d56 0x44c34583250c8a) (w 0x1c244f4845d08fe 0x130453a82e305ca 0x11943878a590df2 0x1c2c1b3839708c6)) (q (w 0x1916195868a8817 0x1bec51984c50815 0xbe617c8a89134a 0x102e0db810f0521) (w 0x131621e80ad073d 0xb9c228832913ba 0xdcc23d42e788be 0x29661c583c4934b))))) (q (q (q (q (w 0x27b24ffc9ff0df9 0x27fc4e088b5916a 0x1f7438449c18dfa 0xc6418887bb13db) (w 0x29d630f835d06f6 0x1c12344c6891381 0x295a4e0c2f90fe2 0x22d2544ca870856)) (q (w 0x1544355867b0bee 0x1eea45ac3dd082e 0xd741bd89ff0b16 0x105c4f388b48b17) (w 0x1c24253858b08fa 0x1c3c49d84531512 0x1c2c30f82e508be 0x299452b458b8dfa))) (q (q (w 0x217452c49e785ca 0x44c338843b14b3 0x1aac13188b50aa2 0x22d622f83dd082e) (w 0x11fc3388a5913d1 0x1c2425386850aa2 0x136a342c70f0e16 0x162c3864a59835a)) (q (w 0xbe438287110abe 0x6b4148458b9382 0x27e4549c2a714cb 0x117c23e835d13f3) (w 0x211a54ac2f90e0a 0x2a541ee8685048e 0x24ec544870905e2 0x158437d87030b16)))) (q (q (q (w 0x1c3430f82e508be 0xbe438287110abe 0xc7423b458b9382 0x117c38789e714ea) (w 0xdec3dd46858c3e 0x129c45a847706ba 0x1c0c342870905e2 0x1bf42af870d0c3e)) (q (w 0x162c34485f31192 0x29f438789c10e16 0x1bec17c870508be 0x13fa342c7110ac2) (w 0x1faa3ddc36109be 0x1eec33e8a610a72 0x129c4bf81690c7e 0x1a14544870905e2))) (q (q (w 0x21743de87d31192 0x1a242f685f10be6 0x1c0c38786ff0e0e 0x157c386861f05ca) (w 0x1c2c17c87050e22 0x1c2233ec58b1382 0x228c1c582f114e6 0x1a4405d836b1462)) (q (w 0x19f40ab81590d56 0x1c344e0870b0b16 0x1c1438787030abe 0x28b22c5c71105f2) (w 0xbd44bf467d822e 0x27a41e9847f05d6 0x1a16172870f072e 0x1a12344c3250879)))))) (q (q (q (q (q (w 0x50c2d4890f138a 0x100c1cb83d7016e 0x162c2308a330c3e 0x8fa17cc2f90e0a) (w 0x27c05a458b8426 0x11b204fc0f901f6 0x11541744685889a 0x288426948a388ae)) (q (w 0x25fe3038872916b 0xd9c4e0c2f106b1 0x288632884ac93cf 0x62a518c26b0581) (w 0x29ce24f849d005a 0x10e253ac3dd0ab5 0x3041e54a898716 0x12dc174438d871a))) (q (q (w 0x10241ff82e8952b 0x2a5e27484d287ff 0x273e24e8313139d 0x2a6620d841305d1) (w 0x1eda54dc26f058d 0x287a3dbc3b3068a 0x156a50fc3250856 0x131421c4a9d8a86)) (q (w 0x2a7e23189cc898b 0x50a550c26f0ab9 0x2882070c07b01c2 0x13fc281830b0332) (w 0xa44055821a9547 0x6b426c4aa5851a 0x2aa62798484954f 0x2aae17283191239)))) (q (q (q (w 0x28d2556c2110489 0x25e437e4a3585ca 0x273c1e684c092f3 0x1f7424184f30626) (w 0xd7428743cd8e02 0x130418a83d2955f 0x2a1a558c39708c6 0x14c2536c4b514da)) (q (w 0x2e409f4ab3873a 0x283e0668a0e956b 0x130255bc213051d 0x28cc17c83970812) (w 0x134c27689a69573 0x20cc3fc849308fe 0x1c2417883c50c46 0x19d41c5832914b6))) (q (q (w 0x129418e84c102fa 0x1c0c51983dd0e0a 0x106c50249a79572 0xd62502c3dd0982) (w 0xf143118abb9066 0x1c141b38a050716 0xf3438482f107ba 0x1c0c51982f9134e)) (q (w 0x106c4ef4a059572 0xf141e4838b0982 0xf7423749df87ba 0x2afe273850a957b) (w 0x215c3188abd06ba 0x281438584ed13be 0xbe41e6870905e2 0x2ae43818a330e0a))))) (q (q (q (q (w 0xbc44f643cd934e 0x277e1ac89a785d6 0x269c4ef846714c1 0x17ec0b449df8a26) (w 0x243c32e84930f76 0xf7c1ac860f112e 0x1c2417889c907ca 0x1bfc383836714da)) (q (w 0x1c0c25287110a26 0xca453f45fb9562 0x12dc276867502fa 0x13fc4d5865c82fb) (w 0x17ec384856b05e2 0x5f43858a6d06ce 0x1bec2528ab10e06 0x2a420bec7110ac2))) (q (q (w 0x2064345853109a2 0x26a426083d3145a 0x28bc1cb846314de 0x269c47144c18e02) (w 0x158437d84c10e06 0xf34382817d0e22 0xd9c4f282f91466 0x13b455f44c18e0a)) (q (w 0x19d60e0828c8bf7 0x6b426a850d0a4a 0x1c2c276855709ce 0x1c442b086fb0982) (w 0x28cc38283cd02fa 0xd9c55d44c185f2 0x9242c586f88f77 0xacc0b68587048e)))) (q (q (q (w 0x5a437e84a90932 0x18fc55084ff1546 0x180c355890f0cba 0xfa430788970c0a) (w 0x188c53089df07ca 0x1c1c1b387bb0be6 0x144c2a386e30dfe 0x15ac2b785610df6)) (q (w 0x1c0c4d38449088a 0x1c442608443145e 0xbe438283cd02fa 0x258c53044a99466) (w 0x2a842fb8a4e8dc7 0xfa41ac86ab0c2a 0x91c2fd835d0dc6 0x269c254870b0aba))) (q (q (w 0x11142248a2f0e06 0x5f426084430ade 0xbe451985130e22 0x2a9a0bec3cd0e0a) (w 0xd54249832508fe 0x289a1e6c8970f7a 0x17b42f983cd1192 0x91c4fc86fd12b6)) (q (w 0x28cc30f84150ab6 0xb021e6c2f902fa 0x84c4da44a9854e 0x256c0aa893c8983) (w 0x78c25486fd13fe 0x1c442f6865d0a0a 0x155426089ab0d8e 0x11f42528711079a))))))))) (q (q (q (q (q (q (q (q (w 0x1c24558870305e2 0x11dc22986c7096a 0x187c20a831908be 0xf360be82f91466) (w 0x1b8e05d87bf0285 0x256c12384c11279 0x1bf435586e30bda 0xdac348815902aa)) (q (w 0x1c0c22986c7079a 0x117c558847d08ee 0x12d418c85610df6 0x5f4519861f082a) (w 0x1a2a1e6c71105f2 0x17b444b8a1f0cfa 0x1b1c4fc86fd12b6 0x28bc3d4845305d6))) (q (q (w 0x91c30f8415072e 0x269c4d5467d88be 0x158437d867d0e06 0x5f430f84150aba) (w 0x28cc1e6871105f2 0x1b1c4fc89da8e0f 0x117c123847708a6 0x1eee4fc89fe8e13)) (q (w 0x114c23c815112f1 0x17b4384837b0f76 0x19f438189a70e0e 0x10541e6855d048e) (w 0x1bec17c8a330c3e 0x5f4388845f0ac2 0x1bee05b81428cfb 0x1c0a383c39707ae)))) (q (q (q (w 0x17b43df87070dc6 0x1b1c35586fd12b6 0x1a44229815502b2 0xd741b5847d08ee) (w 0x1574123845f0cfa 0x28cc30f8415079a 0xf3638882f902fa 0x1c2c1b984b70bf5)) (q (w 0x187c51a8701079a 0x5f617c817d1466 0x143a17cc4b1031d 0x17ee27383cd840e) (w 0x29ca30fc3e91449 0x274233ec55d04da 0x11aa348c1410202 0x7c42c346c78fca))) (q (q (w 0x146e28d822e83e3 0xb0a371c0c70285 0x19ac29e470184d6 0xcfc48a47078c06) (w 0x1c2e10182c48e13 0xf5a388c1171325 0x14aa3ddc39b01a6 0x85c14947e58a82)) (q (w 0x258e1f3846e927b 0x14124bcc9ef08dd 0x14d442749a7927e 0x101422884c49393) (w 0x2e44ac44c59236 0x276e1da854293a3 0x23244bd49df8ab2 0x27b60b4849293cb))))) (q (q (q (q (w 0x4a4f7c4a50a09 0xa424fcc0290152 0x6c414849ff836e 0x287e20383d8940b) (w 0x220a480c44d1201 0x1c9a512c2a3089a 0x18e42364a2784c6 0x28be0d98292945b)) (q (w 0x11b2519c48309b5 0x15843894a3586d2 0xfdc1318a70949f 0x1f263e481d294c3) (w 0x41608281070b09 0x29b612e82a10565 0xba2537c1e50afd 0x5aa538c45b08b2))) (q (q (w 0xda43494a7f83ca 0x2a8e08982909523 0x2ac61da83ad0a55 0x2ac255cc1b30521) (w 0x7ec0ee4abb8906 0x24461d98910957b 0x2afe21e80ad0871 0xd5a560c0bb1155)) (q (w 0xb942104ac39132 0x80c504441f883e 0x7ac2538a148843 0x219c40c8ab2942b) (w 0x2ac1464ac58e32 0x18bc2354ac78522 0x83c2b0853e9593 0x88611085db0cd6)))) (q (q (q (w 0xd841aa833309fd 0x1ef432e86490c26 0x1ccc10987848667 0x1ae227fc5610abe) (w 0x176e12885ad081a 0x249a335c16d03a9 0x163c3354acb8a86 0x12940b6857c959b)) (q (w 0x23022bec49d0946 0x174c0ea4acf83f6 0xe0e19e83828ba7 0x2b4617483b30875) (w 0x14c2569c23b0525 0xc4c17f4ad58432 0xe6417fc3db07ae 0x2b661cb853095af))) (q (q (w 0x2b4256dc39715a9 0x6141214ad1929e 0xa6c147873095bb 0x62c2514adf852a) (w 0x176e2ed871c8317 0x1a52570c17703a9 0x7ac3394ae383da 0xc7418a83d88ce7)) (q (w 0x27f626589fc95cb 0xca421e834b09b1 0x9401384a295cf 0xf5c17a8ad095d3) (w 0x10f217ac88b07b6 0x2b46500839f075e 0x1e021cfc3af073d 0xd744b543af82ee)))))) (q (q (q (q (q (w 0x2bae25b850a92d7 0x130e26184310af1 0xd0626a834109b5 0x1412576c36b13ed) (w 0xd9c3f14aef86d6 0xebe1d7871c8fc7 0x11ba578c36b0d39 0x20a2561c3671586)) (q (w 0x1dc415181eb018e 0x1c743c486d50e8e 0xbc45604af38f06 0x2bde06383c695eb) (w 0x1b5257cc31d0975 0x114421e4afb8546 0x136257ec45f0652 0xca457e828b09d2))) (q (q (w 0x2bc10c82d71236 0x2a9a57fc52b0a5a 0x864174832909d2 0xf12553c2d7015e) (w 0xf74580c2f11362 0x178441983569607 0x1dc40bb8367045a 0x2c0c38d87030eee)) (q (w 0x214c30f4b03848e 0x1e0439086bb017a 0x13d4581861f8eea 0x82c19284310af2) (w 0x5f2429c2470716 0x238c38e45df8bbe 0x179441985df0e46 0xbc41e286270c46)))) (q (q (q (w 0x15c42f148e387ba 0x1ddc3b885df06ce 0x13d430f88e30e36 0x2a9c20d885314b2) (w 0xe2c105839715fe 0x8641238ab107ba 0x14ac0578af90ab2 0x40c36d45718a5a)) (q (w 0x15843c445df8e72 0x10c4531461f8e66 0x15c429589cd09e6 0x10c452c82188ae3) (w 0x2bc2b889c509da 0x13522b8c52d0a56 0x14aa429c4ed09ce 0x6b426d84d50986))) (q (q (w 0x14b429580af0432 0x238e1cb852a8987 0x50c38a80c70e89 0x17dc40282b3154f) (w 0x2c0e1b3835695ff 0xd6a582caff0c2a 0x2c263ca8b0785e2 0x2bfc30a8b050eee)) (q (w 0x2c0c5844af395e6 0xaac579817c95ff 0x2a4c1488477052a 0x91c19284370856) (w 0x2bce0578219035a 0x199a582c9b90e45 0x1dc2585c99d100e 0x1dda586c71d1372))))) (q (q (q (q (w 0x91c5868b0b160a 0xa4407e842d08ee 0x2bcc26c84dd0392 0x13cc493831911c6) (w 0x214c261857709ea 0x155c10c84a5035a 0x2bc10585710ab6 0xa42261c52d0a56)) (q (w 0x238e26a85718392 0xbc431b889f0c1d 0x2bce2c185c8913f 0x7740ed804f1451) (w 0x2c161488ac71453 0x3341224b0b834a 0x13c45674b0d8306 0x14b44d98544959f))) (q (q (w 0x2c3e27881da9367 0xa3a363c6c70a9d 0xbf2588c2930376 0x120c2514b1392ba) (w 0x1d2c1788744962b 0x2c66241849e962f 0x125258dc2eb0945 0x22642374b1d8f7a)) (q (w 0x2c7e0d481e09133 0x2c860d288f90521 0xbfa591c36708dd 0xda42374b258736) (w 0x2ca627984a0964f 0x652595c0510521 0x13d432a419585e2 0x2cb60d984da8cab)))) (q (q (q (w 0x2cbe1eb89a901ad 0x2cc6574818703bd 0xdd61ba837b05d1 0x2cce011802903bd) (w 0x90c11f89a30aee 0x2af627a8abc966b 0x156a59bc1a910a5 0x278257cc55915f2)) (q (w 0x2be42a183b505ca 0xcac088843c93c3 0xe1c171838895f3 0x6fc0e281da870f) (w 0x129c28043898aee 0x121259dc1eb1673 0x21a41aa4b3d8a4a 0x6401a4355878a))) (q (q (w 0x1ec2378359061a 0x118450f401986d2 0x12c4277850c90d3 0x2cfe1b98476943f) (w 0x10ea5a0c37d05d1 0xc4c3ee4b438226 0x118c17a4b45863a 0x20de41b81d485eb)) (q (w 0x2d1e27284b305d1 0x12a25a4c4b505d1 0x9ac11f4b4b84d6 0x1cf41f686ae969b) (w 0x1c9c1f686ac969f 0x2d4e18c84be96a3 0x1ae25aac26b0ab9 0x1e1a5abc3e707da))))))) (q (q (q (q (q (q (w 0x2d665ab86c107d2 0x2d6e3b883f70d6d 0x2d7629380af0439 0x2bba5afc2f1092d) (w 0x2d6c3bd4b619192 0xc840444b5996b2 0x22c627b88b096c7 0x2d961e983151321)) (q (w 0x2d9e35f83e90f09 0x8725b4c05103b5 0x876121823f014e 0x1d425b5c4f50af1) (w 0x6d44104b6d87ce 0x2da65b481de9043 0x20d617189691069 0x2dbe1e983150ab9))) (q (q (w 0x2dc61ee855d16b1 0xa3c14881b11345 0x2dd627b857896e7 0x28825bbc4430875) (w 0x288624482cb05da 0x2de613782a90585 0x1ff25bdc3670e45 0x100c4884b7d88a6)) (q (w 0x27e616b89f89223 0x1ea25bfc3b90a85 0x13b433f47a988c6 0x223627a888c8cff) (w 0x2d6a306c4ef0c19 0xb543844b5796ae 0x2d6e0a48b788e13 0x2af2110c5190441)))) (q (q (q (w 0xabc2ed4abd8352 0x208627a88208bb7 0x205a5b7c40916dd 0x123438348178016) (w 0x1c1e1f48a02891b 0x28e2501c2f11441 0x103c2624a218916 0x1c40038072898b)) (q (w 0x1ce22f89dc80e3 0xd62262c45f0989 0x292a4eec2f106d2 0x2408c4a398046) (w 0x132417e4a4b800e 0x1a9a17ec7dd0906 0xda434744c986d2 0x2e0648d862096f3))) (q (q (w 0x2e0e00780111081 0x1e6a5c2c5610ef9 0x8c1214b8785e2 0x8540d380129713) (w 0x15451441a79706 0x127c4ae84be9707 0x2e2e17588ae897f 0x2e363cd84a70f4d)) (q (w 0x12b25c7c1b91125 0x129c3d146538ca6 0x2c4c2514b918f2e 0x2e4e17887969627) (w 0x2c3a5cac0a501ad 0x117c21e4b978352 0x2e6e1028b4a9733 0x9025cec0a5051d))))) (q (q (q (q (w 0x84c4d94b9f81a2 0xdbe1b78a209743 0x28860ed818300dd 0x12a25d1c1a10519) (w 0xec42a14ba583ee 0x2e9e1b586a28763 0x1c6a2f4c5b50bd1 0xee45654b5196a2)) (q (w 0x2ea6253854c9597 0x2eae0d984f51609 0x296616c82d514b1 0x16125d6c3971351) (w 0x10f25d7c10101fe 0x1740934bb18226 0xa9c161405d8096 0x2ed615582909767))) (q (q (w 0x13625dbc06d03c1 0xa32554c4d71552 0xa41204bb98426 0x2452014c2130b16) (w 0xf5c1ed888b0626 0x2eee2528aee922b 0x2ef610582950519 0x2c8a5dfc0cd01ed)) (q (w 0x945c44bc1905a 0xc6418b855c9713 0x2f1620c80d89787 0x136a5e3c2130a85) (w 0x71426a4bc989ea 0x2f3606982409797 0x10fa5e7c185047d 0xd741ac4bd189a2)))) (q (q (q (w 0x277e4ef8b5497a7 0x15725eac1151451 0x1a2a5ebc55913b6 0x212202cc05500b2) (w 0xadc236833b0336 0x17b4317807900f6 0x1efc1f283df0b32 0xda40a089710b56)) (q (w 0xc341ef884897b3 0x11bc236833b0336 0x18bc03c807b056e 0x16ac3df85990bda) (w 0x2f6e0d28ac6861b 0x7525eec2d51169 0x3340ae47c78f8e 0x8141604bdf8486))) (q (q (w 0x12be32884ae97c3 0x1ada328c4ef14e5 0x23aa5f1c0c70172 0x2ec39848eb82ee) (w 0x2ec38d4be58d5e 0x1aea5f3cbe30d5a 0x74a5f4c1770172 0x5dc45f4beb9102)) (q (w 0x1c9c0bb879897db 0x253c48a843a97df 0x1ea25f8c463072e 0x1ea218ac315063a) (w 0x25f25f9c311062e 0x20f44254bf58fde 0x7a415a483d8016 0x8c25fbc7470d3a)))))) (q (q (q (q (q (w 0x3344d14bf9818e 0x145628a849497f7 0xe825fec1ad1771 0xbc45838499064a) (w 0x30063df814097ff 0x7ac15a4c038bda 0x301e12882b2980b 0x302606580cf0025)) (q (w 0x1e24605c55f0f09 0x303e0f488ba981b 0x304623180c70ee1 0x242648487af0e99) (w 0x304e146823503b5 0xb6416b82e113d1 0x305e109852e982b 0x180a1c4c1850711))) (q (q (w 0xa842c34c19888a 0x112422286049837 0x26861f989a0983b 0x20aa60cc4491831) (w 0xcac5fd4c1f822e 0x95c126858697f7 0x27964f285f29843 0x2324281856b08d9)) (q (w 0x308e2fa882d0be6 0x3d243dc1b710f5 0x11343694c25819a 0x161c29d8574984f) (w 0xd7c1f7860509c2 0x17bc343846d08d6 0x30a62fa882d1342 0x156a615c4b10ab1)))) (q (q (q (w 0x40c3694c2d8832 0x139419484d6985f 0x11e422c83749863 0x284c4b4845988fa) (w 0x30d60f98aee9867 0x282261bc16d0465 0x5443fe4a098292 0x13c42bc47fd88a6)) (q (w 0x28260fb8a089873 0xba261dc0c30af5 0xddc1be8a99140e 0x14cc46f496192c2) (w 0x281e1f7860491bf 0xa6415a81031805 0x30fe60182b4987b 0x4fa620c0250321))) (q (q (w 0x24ba621c7bf0502 0x24be09f85a904f2 0x17b46034c4584fa 0x158c3bc4c478f7e) (w 0x312e08181409893 0x10ea0e5c1cb026d 0x10441ba4c4d88be 0x2862627c47908f6)) (q (w 0xd9c3f34c51864a 0x314e53d846c8fcf 0xba262ac1690931 0x231e28788c70696) (w 0x120c5c785070ca1 0x8ae11581428a0f 0x30ea5c7c17703ad 0x173c0eb4c3b817e))))) (q (q (q (q (w 0x11f422d891a98af 0x2e14398445b88f6 0x14fe1d5853e98b3 0x86262dc1e303a9) (w 0x13b42874c5d815e 0x28461bf8a1098bf 0x30b2630c3b3118d 0x204c0e94c6384de)) (q (w 0x319e2af877898cb 0xfe2634c1a909ad 0x135a1fcc5b70c52 0x2a522dbc1b9038a) (w 0x13ae287851109d6 0x13ac314c3771681 0x1f843358242952b 0xad441485ed016e))) (q (q (w 0x2da459989a29683 0x2cce0c28add047e 0x76a59acb691669 0xf744914c6b8352) (w 0x31b613d81d29247 0x1442637c16d092d 0x1572638c4b306fa 0x31ce13684b50836)) (q (w 0x11e2559c2151565 0x2dc1214c759236 0x31e60a18c7782da 0x16da627c155189d) (w 0x206c3924c7b80a6 0x7a40e94c7d8e9e 0x94c1594c7f8ea6 0x320e3a987291903)))) (q (q (q (w 0x200a642c567109d 0x1b8c38a480386d2 0x32260d98bb4990f 0x1b8c401c7bf1005) (w 0x32360898c889917 0x323e124824f02d5 0x7bc1864c918566 0x306464882a10b0e)) (q (w 0x18bc2f6846d183a 0x582648c6e30f7e 0x7a44784c8d991a 0xad447281d291e3) (w 0x11bc31c85f70b1e 0x44c38a81e906d2 0x93c42448e59916 0x324445d836d0492))) (q (q (w 0x1d443d381e9018e 0x21bc3b487910dea 0x23941f383e507be 0x5841df8c8d02fa) (w 0x50407e8c8886db 0x6840b681d091cb 0x3f405b82910486 0xad40a08143052a)) (q (w 0x7462fb858f100a 0x2c9a401c80311c9 0x5f40f481d10c72 0x6b451948039006) (w 0x1d2c2af83250e9e 0x18bc44b89dd06ae 0x200e401836908de 0x239600581831669)))))))) (q (q (q (q (q (q (q (w 0x322e0d8810f1769 0x11ba646c8e5107e 0x7a40e886390992 0x200c3a98c8d02fa) (w 0x6e45da4803918a 0x200e4018c8d8226 0x198a649c55f0e9d 0x20a2645c8e51916)) (q (w 0x11b41ac83c30ade 0x74430a863906d2 0xf9c645817d03d2 0xf9c3a887a7191a) (w 0x5841b688c51006 0xacc2b9846a86db 0x17b431785738a9e 0x200e2d487bf0fa6))) (q (q (w 0x20b42f686710ae5 0x1b8a2b9c5e3109a 0x32561298c8b9006 0xf9c34b86a70d26) (w 0x2dc2e586a2992f 0x18e440281430abe 0x32662af86a28b97 0x1a8428781bf1769)) (q (w 0x172c237835d06ce 0x325c0b08c8d0226 0xdb435386a507ce 0x172e4308bf886db) (w 0x2ed2430c2ab051d 0x6f409b4c8d8226 0x58408982ab176a 0x219a076c36d01da)))) (q (q (q (w 0x47c159413780d6 0x20b42f689bd08d6 0xdb62f1884d0b1a 0x45449e855f0e49) (w 0x20622f1c25310ce 0x82c4e48c7d182a 0x260c1488293052a 0x5b42f188030ae6)) (q (w 0x7740ed806d00d6 0x15ce1f381f9034a 0x13f40f185110f41 0x17b42a882b7094a) (w 0x16a43df835d0fa6 0x1b8a2f1c13f1332 0x2ed62f689c98f7e 0x3f414782951906))) (q (q (w 0xdb4117820b0bc6 0x1ca43708253018e 0x15ce1f3857306db 0x18e42f1c8050dc5) (w 0x1c9c64bc46b18fb 0x3da64dc7a7089a 0x1f433189a30142 0x2c44590806d00d6)) (q (w 0x1b7c64d83dd0ed6 0x327607681470ae6 0x3f409383371091 0x168c317846d193a) (w 0x92437185a70f7e 0x1bd43c88769049e 0x1e9c151844d0e4e 0x1b7c64d83df07ca))))) (q (q (q (q (w 0x212607681470ae6 0x212464dcbb512b5 0x15cc3d386df0e4e 0x325a424c0ed028e) (w 0x1c541f38c97889a 0x32763a987510d9a 0x31406081010b05 0x327e40281430282)) (q (w 0x79412e863902d6 0x2894650c90108d6 0x1b9438b86c9089a 0x422651c3e70e3e) (w 0x50a084c0050b42 0x325465145a19006 0x82c5884c9587ce 0xdb2651c22f01fa))) (q (q (w 0x14f21b6c3e7192a 0x19b419a85750abe 0x92453f85870c06 0x11b44ad853d849e) (w 0x1a1c2f6862f056a 0xf7c37185a70f7e 0x11341518c9707ca 0x1bd43d386df0e4e)) (q (w 0x5f41b687690f22 0x3b40a38c9d1092 0x21260fc81dc8cdb 0x196c64bc1b100d6) (w 0x18f40358b20994b 0x157c4c18b110426 0x11342358639100a 0x329640588c5194a)))) (q (q (q (w 0xf9c6528c97107d 0x263a652c80b118a 0x325c331498f816e 0x325e462880b194a) (w 0x84c652c55f0db9 0x75a654cb11194f 0x32ae0a188139026 0x5b405b8cad8342)) (q (w 0x32be11f82410526 0x3292653c17d194e 0x329c08b865b0052 0x90a653cc97118a) (w 0x143416c849b17f6 0x6b44298aa91182 0x2c44109879d09ce 0x18e4402855f1306))) (q (q (w 0x289423581e303d6 0x325c0be8ca7089a 0xe2c60b4bfb87ce 0x32c61098b10994f) (w 0x32ce0e481bf0521 0x6dc148832b1199 0x6b424288e2996b 0x20fc06682430312)) (q (w 0x32de4628cb1196a 0xbb44d083631135 0x32de5fd8cb69137 0xa2c0c4848509b5) (w 0xa406682410486 0x32dc08b8435107e 0x32ba5fdc8c517f6 0x1e8a65bc17d0426)))))) (q (q (q (q (q (w 0x325c65b8cb98abe 0x325e0a38bfb0f4e 0xa465bc1170025 0x1e9c64b8cb90ed6) (w 0x2fee462814717f6 0x2c42649c2131925 0x20146498241131e 0x11341f3846b0c72)) (q (w 0x2fec3a887530d9a 0x3b40a3866d131f 0x260c4808ca88cdb 0xf9c123880304e6) (w 0x1d3c2198c169007 0x1f4c2a785330a6a 0x324c2358b110c62 0x200c3668c9d089a))) (q (q (w 0x299229ac3e7048e 0x17dc401c2b3052a 0x32cc2874bfb8c72 0x1e8464bc2071927) (w 0x2fec237835d06ce 0x251c0a04bfb8ea6 0x1e841038511094a 0x29ec237835d06ce)) (q (w 0xf9c29a8bfb01fa 0x260c5884535848e 0x1efc1398cb90426 0x1e9c36f895b0bda) (w 0x19b412385350ea2 0xaca076c0ed028e 0xa3c14a866d976a 0x16b408989b90416)))) (q (q (q (w 0x21824a3c7470e3a 0x1e244a3811309fe 0x26f2430c16101da 0x17b43df884d1946) (w 0x1c742d680c712b6 0x29ee3c487470daa 0x334442ccaf1109 0x2ed646282930482)) (q (w 0x2fee3c484ff1621 0x90406681171085 0x10d443b4ca3918a 0x13fc65dc1ad1953) (w 0x21840a38a7b17f6 0xf2a076c0ed0f12 0x1382430c2cb059e 0x15d423684fb066a))) (q (q (w 0x13861558a64866b 0x13ee0f48c650dc5 0x7be12781ef056d 0x26f265ec11309c1) (w 0xa924c6c0c7131a 0x150432142a58bd2 0xd022f4c55b01ee 0x13a426b43418906)) (q (w 0x136a660ca99197f 0x2c660855b0a4a 0x2ac10d84350516 0x330e1248a7e9983) (w 0xa2c66085eb09b5 0x45c660c4350156 0x122c19a4cc581da 0xbc4474448b8aea))))) (q (q (q (q (w 0x33166628cba998f 0x25f41ee889d0ab9 0x7ac0be4cc988d6 0x180c2dc4ccb834a) (w 0xa3466586da8b73 0x15040f18295152a 0x256c15b82b305b2 0x82c2f685310a5e)) (q (w 0x332e4de898d0f7e 0x1b24601cc0312b5 0x3f42198ccb199b 0x17b44ad8ca49997) (w 0x332c66689bd0f7e 0x287c3cd4ccb81fa 0x5f40f581770f42 0xa5414681a5037e))) (q (q (w 0x2fe415b82b303c6 0x1efc10588390bda 0x1ca44de898d0b52 0x3b466282471996) (w 0x331665e816101fa 0x24ae2d582b11255 0x6cc0be814312b2 0x333614a82910342)) (q (w 0xf7c19ac48d0669 0x11b4235836306be 0x1a1c2f6862f056a 0x1b8c246c5a70f7e) (w 0x33344288ccf8492 0x82c06386cf0dae 0x14cc2454cd19622 0xf741f283df0ab6)))) (q (q (q (w 0x18bc43082b508d6 0x1efc34388570bda 0x1b8c245c5a70b52 0x33466688cd38546) (w 0x335606385470a26 0x33542af8cd30db9 0x6cc5db4cd3818e 0x1b644b086da976f)) (q (w 0x2edc0be817703d6 0x8cc15a816d03c6 0x16a43df88390bda 0x85c32d86e30016) (w 0x31c5888cb50416 0x11342af856f0dba 0x32f40b08cc519a6 0x122c0a14cd381da))) (q (q (w 0x149c29484c299ab 0x17a454c8329087e 0x2c01b8cd5016e 0x2c4465a821710ce) (w 0x1c9436482a3089a 0x3b466985298abe 0x334e65e8161198a 0x8bc42685ed1005)) (q (w 0x1c8a401c20b018e 0x11b41ae83670bf6 0x335e4ad85f5105a 0x2c4440186c9089a) (w 0x58466982471007 0x156a669ccc5197a 0x135419485251532 0x2c4414881c9119a))))))) (q (q (q (q (q (q (w 0x7240e08a1e99b3 0x256449586e299b7 0x31c666492b818e 0x5dc0fa49598416) (w 0x18bc1198cc912fa 0x17542d487bf1072 0x1e4c2d886e31052 0x93c12480c70dee)) (q (w 0x2c44105895910a2 0x33320fac077018e 0x25922eac2951492 0x259617683e506c6) (w 0x82c4ac8c8f10a1 0x31c37b87931622 0x29261948a9892b3 0x112c4b2860312b1))) (q (q (w 0x1e4c3b681f5088e 0x26e24acc0c70dc2 0x91c5888c8f8416 0x334c394816112b2) (w 0x33160768cbd198a 0xeec0098037177d 0x23142ad8bc705c2 0x1240eb4bbf84da)) (q (w 0xa432d4cc982da 0x2c4db465b8dba 0x18f4554841b0826 0x2314109828b177e) (w 0x113424549b784da 0x26dc12080b7027e 0x45c21a865b0546 0x9b446280fd02c2)))) (q (q (q (w 0x2924466465b8abe 0x18f45df82910016 0x2c440b08cb5035a 0x23142af865b1962) (w 0x81c54a465b84da 0x33408b883e936f 0x196c13688c50482 0x20fc50784849493)) (q (w 0xa2c08b843509b6 0x9b44628a490426 0x6b465f4a0f8cb6 0x2a64666c3291493) (w 0x58441f8bbf0016 0x196c5078b11196a 0x32f4662826d118a 0x31f4236465b81da))) (q (q (w 0x29d41e44a0f86d2 0x91c58b852510ae 0x263451984db0b52 0x3f41458435027e) (w 0x29d610580c7077e 0x26e25dfc1ad19b1 0x2c5df8cc5848e 0x85c53a8cb51082)) (q (w 0x23a40be4a758416 0x243c0d9874b162e 0x16a443b847f0906 0x10d4219813f0a62) (w 0x1d3c53a8b1101fa 0xefc38a80c70abe 0x29d632d875301da 0xa465881171081))))) (q (q (q (q (w 0x9b4462855f0e9e 0x3b432d875314ea 0x29d60f488288cb7 0xa4c0ed820b186d) (w 0x78c0be88390366 0x1b8c4148a750b52 0x30440b081130baa 0x196c38e87470d3a)) (q (w 0xbc42fc8c548bab 0x9243c08a6f02ee 0x17b43c1895b12c2 0x1efc0f181eb121e) (w 0x1dfc37188290b52 0x31c151875b0dda 0x7e45ea49618f0a 0x82c428824719b2))) (q (q (w 0x1d1c36a82a30eb6 0x1e240d9855f0f0a 0x30dc6548292986f 0x157c4b0817d0366) (w 0x17540a386d5018e 0x1e243a380ed0e3a 0xa442145d58cb6 0x13fc5da8785022e)) (q (w 0x231432d87890abe 0x3b62ea80ed04da 0x127a0efc1f703bd 0x11aa2eacc2b0a4a) (w 0xf9c352465b87ce 0x258a51aca3508d6 0x258a5dac6df16f2 0x2ed422687a70992)))) (q (q (q (w 0xd9c3504a35946a 0xda434f4bb586d2 0xf745508bb50962 0x2c6a550c46d08d6) (w 0x1b7436c83590906 0x5dc550844d16f2 0x20cc317823302da 0x16a42d587bf1072)) (q (w 0x2a4a550c0c70dc6 0x20140a08b1b81fa 0x11342368c2b8c72 0x82c55086c91522) (w 0x2a845d2817c9543 0x2272550c26f0abe 0x64250817f03da 0x64c3cd82eb05e6))) (q (q (w 0x8cc4e0835902da 0x20e42cc88330c5e 0x16ac3df85970b82 0x111c22586050b52) (w 0x283c4b286e31372 0x1ca435384c9018e 0x2a843b687930dc2 0x52443f80dd0416)) (q (w 0x25c200cc26f02a6 0x1b8c43786931636 0x1b8c394417f877e 0x18e4402817e8b2f) (w 0x54c0a48019146a 0x12a40dc89388033 0x18e4402898302ff 0xda4226846d0b83)))))) (q (q (q (q (q (w 0x84c2af86dd0d46 0x2f7c0c489e09543 0x2e6c47d8a81107e 0x170423783dd0c42) (w 0xefc1098aa10992 0x9a446281530292 0x18f22e0c0ed0032 0x21fa550c83f0abe)) (q (w 0x3b400c82690b82 0x25c407e817e8b83 0x1e8c3518b1b87ce 0x1e9a62ac2130abe) (w 0x21fc62a86a71636 0x6413481530b82 0x12c42ea45c181da 0x22260fb88888bab))) (q (q (w 0x1e0c24f87ab1775 0x5dc3c085d50906 0x22240b6869d0e0a 0x2c3a2eacc0b02da) (w 0xa160ff888f050a 0x20e446485d50465 0x1e2437185a90b56 0x1756105871d018e)) (q (w 0x3dc52b83bb0a55 0xf241e583dd0716 0x128c175802b0042 0x1eae1df84831626) (w 0x5f457882850f05 0xa160b681771382 0xa143c087ab1815 0x215c419823302da)))) (q (q (q (w 0x1b8c2d485ab1072 0x1c7406387890baa 0x1c741058cc50416 0xc940d083a0850b) (w 0xbc458381d70932 0xa1443f43a182ee 0x175607681530b82 0xaec3d5c1ad0519)) (q (w 0x17040a982850baa 0x13fc3c445d581da 0x328c44282929113 0x9a44628241019a) (w 0x3b42e085d51112 0x4b40958a6481db 0x175607681610b83 0x31c1f382530bb9))) (q (q (w 0x17763a987290f4e 0x22160d985711119 0x151c214844319a1 0x2efa447c0c70abe) (w 0x85c65a88410016 0x157c214888f0e9e 0x7ac4638722911f 0x23841d987b703c6)) (q (w 0x6cc05b817d0bd2 0xdc66c8cd50342 0x85c65a88670016 0x1c5436487250546) (w 0x10a4221855f111e 0x17a607685d5028e 0x17a43a981f50e51 0x3b42ea84290886))))) (q (q (q (w 0x32542b9817c83eb 0x157c6674573993a 0x1c9c15180c710a2 0x15cc3b487910dbe) (w 0x51c0fa8c9d0bba 0x82c07684430baa 0x15ce2148b1083eb 0x1b220fac0ed03ea)) (q (w 0x1776647871519ae 0x51c2ee89b90e51 0x3b4221820b0baa 0x3b42b981f5048e) (w 0x17561dc8bc683eb 0x11722e0c5c101d9 0x9b42ad83b31492 0x170421381f50baa))) (q (q (w 0x263c0fa45d581da 0x17762ea85c102c2 0x14d42f4ccb90f4d 0x7d410985dd111f) (w 0x15cc2ea85c102c2 0x10a40bf41f581da 0x3b40fa801904d2 0x6cc27d87048033)) (w 0x4ac148869d0342 0x643a3812d028e 0x12d81da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(12,589327166773829548611499466839),(20,1094477526137757831),(44,133605092581515),(46,85837127731351193309552651),(56,11678122127),(57,15101214925),(76,103375628089503363965288518),(79,65289816507427531120648328),(112,86448231532086434510086161),(118,589327166773978181693391183959),(130,15089733922307694616582),(132,163425615864559321056148537350),(150,39549076686531758053491778462333722679),(155,55012581810496695578968118),(157,252231819058167830),(158,396364600662245398),(180,23757471843),(181,1819509228529057826),(190,1425454),(191,106115422945434),(192,10847144912192706764806),(197,71939609680754869359984774),(202,1860043276859138070),(209,163831125205002),(211,601696894284350887331099623488),(229,8744747586220979339412),(232,130873119884330116646830127),(239,1071962825931669646),(247,1441187618577784849),(248,123616834470152191827386402),(263,11289920815357093109778),(270,1089973376754573478),(272,1819518576525467666),(277,157233988427815),(307,297135834677153679077911314456),(322,39549076612253844354708065538487877719),(334,7084252354570109820987),(338,307039355139028688265290203164),(365,14794739153262386675778),(371,133056008208589),(378,1040449725516693654),(380,9187564044322335940742),(382,8966189604093008986312),(383,8486502191235264069766),(384,126458200121478),(390,390660774542793824806364689483518691262481),(394,133606300901577),(403,181424519471114),(409,1616854395612930118),(410,2329656631206557130897185341535330016580838901740256788529),(416,1094505566838562986),(417,62871706699349633019265160),(426,3247018815225808371782),(438,39548427560289734913063486239753642031),(439,20771479616320842147974504603294384145),(441,1085491219483205826),(442,1013426478418247825),(449,1008921229120831632),(451,131956429430928),(452,1067480120246591663),(454,1540294300318351379),(455,1522279351851835410),(463,1089992620221554834),(464,886466024577175432226432016431),(471,8486511180284925698087),(472,16443654355),(486,1085498367919390865),(508,2434136767347830231678982132613144),(510,1013429227600052418),(511,1121515618656944322),(512,977399330331181209),(517,103366643654795),(527,1117015867454570648),(528,106113610784913),(556,68010268680575800996765841),(557,75263934305757314929655965),(576,526953045662433298),(578,16242229475),(581,47691105124374883174325268776204337174),(582,3200327097113337269127989346208660406762176564),(596,106115422945456),(597,13282160193960348811304),(598,13282196222757367775272),(599,2434166482744992868098160277864488),(607,9150666055327894225062),(608,8966153550553824026798),(609,1121530463943147702),(610,9187568543526802768066),(612,79173159493713),(624,12550643866),(625,37480722248663320767037474),(629,75264524673627467636293808),(639,1008906933858443360),(643,8966203114338846646446),(650,13208395741161340067878),(653,93696068076206599713513494),(660,1526543671543676780884957160977129355450766486150895378486),(666,337599657041898324116402654330606741889111),(670,19083155613149738475282599925326104287671187353715767102529570),(671,13724936101522781741108),(690,224308694499386),(696,130304678641818),(697,122610379088050),(701,14351864145614343323654),(702,4827785482278861670450123736801302),(703,1747451634491129890),(704,282280554242613596177530372114),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665910306),(708,1896113853172211750),(709,1094477526137757862),(710,3514655),(711,3547439),(712,1860090012746776623),(714,3318025),(715,157242377601111),(716,3481873),(717,3514641),(718,3547409),(719,3449113),(720,37783396411920546150154262),(721,3416349),(722,3023135),(726,9150593972441799458873),(727,3547287),(728,1769969632627982370),(729,1787984031137464354),(730,1805998429646946338),(731,15973564593),(732,307043587818360484003345612858),(733,8228094636420488282251),(734,3186983),(735,869297544769020057),(737,3186987),(738,3219755),(741,1292580925569687590),(743,3481903),(745,4169432579003291918374),(747,3186995),(749,67707852753721205614714937),(751,1080966175620202523),(753,29058850871),(754,3547447),(755,3579082729849721864214),(756,16644980856),(757,124804368777350),(763,3547457),(764,3187043),(765,132507124760721),(766,3252585),(767,14647165200672710262850),(768,3285347),(769,14942313105852063088706),(770,15052993570294320398402),(771,3187019),(774,1121528814205984976),(776,5369315354),(777,3514703),(779,3187027),(781,3318099),(783,15033909344),(784,1121530462130938039),(786,869297544366366874),(788,1085484072456175761),(789,3318105),(790,80273610948675),(794,2941263),(795,12322934004627232448586),(797,1035908187906162790),(798,1089951383434608754),(801,116560246309013),(802,133605092442251),(803,4464634531777360658457),(807,1080944184179867760),(808,8892375605650314936494),(809,297137347494842340577020018722),(810,102816082608270),(811,277330306866276256178634031138),(813,1585333595798208599),(816,999917328333758611),(817,1116972981198831736),(821,166037463367727),(822,391848905736126519),(823,657604719695413264),(825,11806425149669825175577),(826,102816284025002),(830,616566079210716153310124294297),(831,16175087821),(832,1441187618846343197),(833,8892402621749313249456),(834,1585335794821365789),(835,3416445),(836,122060555894859),(837,133605092835482),(840,15090724729621026455581),(844,1035943925054292115),(867,4464634536726975152184),(872,4169450593402942357552),(881,19193847863),(893,2343063),(896,1121502422705299616),(899,436896997980028953),(900,121510599155912),(901,106115489857681),(904,133603213631627),(980,133605160050886),(981,12617998514),(982,200119438647372),(983,864786795631353905),(984,1504264404458881094),(985,196819561537603),(986,196819561537571),(987,121510599205058),(988,9150233644884560453681),(989,8966117537701804040339),(990,3383655),(991,3383583),(992,2629919),(993,21542158358),(994,170977212579878),(995,197365558796326),(996,176474837868586),(997,9150666047626010296409),(998,2941215),(999,157784281120816),(1000,102816283074587),(1001,3449209),(1002,1445722007819452472),(1003,1445722008624889912),(1004,3088753),(1005,1697919188905623600),(1006,133606233923782),(1007,176474837868582),(1008,3383599),(1009,508966138500882520),(1010,1121529913046376658),(1011,4464621029226963206169),(1012,4464634536726706651192),(1013,13872496542763753201752),(1014,2892063),(1015,2891798),(1016,1974497),(1017,2941281),(1018,36574175493948582075834438),(1019,116561857282242),(1020,3481959),(1021,1116976274834137143),(1022,1013416581739552922),(1023,3023183),(1024,584374197285134641396436189324),(1025,323979887704919721331516982517130221592632),(1026,3547423),(1027,3547162),(1028,103366643630123),(1029,828762948495417479),(1030,202863116935206),(1031,103366643761179),(1032,1441214007528063023),(1033,157783073046566),(1034,828762948696744083),(1035,8191322754810400415879),(1036,8965991420966902775942),(1037,11437526296992653131814),(1038,3514711),(1039,1071986465095934091),(1040,129754184671371),(1041,2482202),(1042,19193585689),(1043,2629654),(1044,35738154827798),(1045,963850593868234838),(1046,3514721),(1047,2892097),(1048,176478126571600),(1049,3481935),(1050,72846082666524208289546393),(1051,184171419263014),(1052,3449143),(1053,157786428899408),(1054,107214867226682),(1055,80273610948732),(1056,864771402066083904),(1057,1008886590141939808),(1058,837749804301860922),(1059,12953518240),(1060,1071952929991303310),(1061,107214867234971),(1062,3383607),(1063,4464634531777360658488),(1064,2398346976349900914710),(1065,16175087786),(1066,1292563883072208918),(1067,3449175),(1068,2810143),(1069,1292581477405999126),(1070,3383639),(1071,1076485120411271378),(1072,188022327369750),(1073,8486326530506415587462),(1074,1292563332980850710),(1075,819735405792378934),(1076,1013428126947156118),(1077,9150548936445525671993),(1078,1040432131183337622),(1079,9150593984536427307062),(1080,2892119),(1081,14315123807345938333762),(1082,589318098538910366929173995654),(1083,1071967774539399338),(1084,15973753047),(1085,12617998475),(1086,103366643826865),(1087,106115422945458),(1088,2892079),(1089,3579082729848245289008),(1090,111063225196698),(1091,999917878961684627),(1092,123157584699488),(1093,122060220686486),(1094,129755929600175),(1095,337600321960209114422781048275408821952599),(1096,111230030526305587991805976),(1097,133606502359210),(1098,292766964349526054),(1099,3383631),(1100,184174707933264),(1101,66526963753033),(1102,1121524408642306150),(1103,34155991790804699544371238),(1104,2744607),(1105,121509458231453),(1106,9187528005075795230806),(1107,123708011643033),(1108,123708011634841),(1109,48384350666774),(1110,1892577),(1111,1044962120432017583),(1112,1040432130981970062),(1113,85766269542459),(1114,15973761226),(1115,130857387450534),(1116,13208413754460270542886),(1117,35737886392342),(1118,7563885732483294199948),(1119,26391433494550),(1120,9150670558927857172656),(1121,1035930179346415643),(1122,842274297670213779),(1124,3481969),(1125,8523395679932774531207),(1126,15973564605),(1127,1661894789933236280),(1128,1441187618644942865),(1129,122059347935315),(1130,122056126128203),(1131,968389932053258440),(1132,226503757889592),(1133,2028448957264014187361744988487686),(1134,247607957051741242705001398278),(1135,1693488165703065656),(1136,292766964349526058),(1137,1071980968678867098),(1138,71939314343690258917744775),(1139,13872496542762075086873),(1140,13208332681418425950255),(1141,31435871654542306642878486),(1142,130857051578507),(1143,130857051480203),(1144,11806461178466844139537),(1145,1508768004556062768),(1146,544965794837250073),(1147,999920077649698963),(1148,130854568714382),(1149,1103514963975757970),(1150,1085498367650955313),(1151,14899765402),(1152,4612122915974116999197),(1153,65591900464948588764602508),(1154,1657454966879428688),(1155,1080959577744744497),(1156,8855301942176215605295),(1157,9150449786876590481433),(1158,16645005533),(1159,3449191),(1160,1013431426757615810),(1161,999917328870465671),(1162,8191349782456284315798),(1163,1121520017039089872),(1164,68010268676081000415510678),(1165,1121520016837673154),(1166,1121529363693240532),(1167,123709890822338),(1168,13872496542762007986201),(1169,136901546549337),(1170,136903694032953),(1171,9187577558973267247304),(1172,122059885076619),(1173,26296534928097583986761770),(1174,684627416971264024),(1175,2250768520160596934678),(1176,157786428866640),(1177,1094477526070509718),(1178,1013431976446238880),(1179,1094477526070542490),(1180,106115422830746),(1181,1013431976714641568),(1182,1094477525197996179),(1183,3023201),(1184,1094496769738989718),(1185,1585320401323089945),(1186,999917328870744214),(1187,614085966415839033084630270039),(1188,396364601467551766),(1189,157786428899416),(1190,101167352135815),(1191,122059885224090),(1192,157236001456153),(1193,1094498968359362743),(1194,8302034753246612430993),(1195,134156727935186),(1196,338952311890005832931208801588422898098231),(1197,1441220604597829661),(1198,1071983720075436198),(1199,9187564047074940551344),(1200,22747117217981707814492105132234708518114557288477),(1201,1585333595798167632),(1202,53332153016342),(1203,869298094524833945),(1204,1013429226861772953),(1205,1085498363892015185),(1206,7626978365444732941555844298317849),(1207,53332220182554),(1208,53332219740177),(1209,157234122432534),(1210,436896997308579865),(1211,62871522110311706454532236),(1212,4464634540575601393744),(1213,1657386792527863856),(1214,193521630584924),(1215,12212194982943049449538),(1216,130857051701387),(1217,2343067),(1218,8302034751047790174353),(1219,436897547735875654),(1220,102815746965565),(1221,1950157048700657686),(1222,391843957598208026),(1224,69521425955105635693035714),(1225,1094477526070411403),(1226,2809878),(1227,48384350765078),(1228,436897547735482390),(1229,4169450606599229489222),(1230,1657386792527921249),(1231,396364600662482970),(1232,193522167455817),(1233,873796744135131270),(1234,72846082666534654858248352),(1235,1589832797848731696),(1236,999917878962176135),(1237,27716616262),(1238,109413756493959),(1239,193528609906780),(1240,23018946630),(1241,136355751149746),(1242,1035929081647349934),(1243,9187564047073665368209),(1244,47832514355250),(1245,1540287703315832914),(1246,157236001693722),(1247,4966629402),(1248,183625354764368),(1249,1094490721619607746),(1250,1974494),(1251,13208413754460270772294),(1252,27716673591),(1253,16175128798),(1254,1892574),(1255,71939646596776410427867330),(1256,30790016974873),(1257,1585335794821431325),(1258,1121530463808970968),(1259,1121502422369616022),(1260,1612413468148555846),(1261,16443654361),(1262,1504258906900848657),(1263,9187568547373482705079),(1264,1121529364230226104),(1265,122060556353741),(1266,1445717610041450544),(1267,1504264404861722711),(1268,1117026313418997970),(1269,67103316034420703403098247),(1270,13209463093723271061574),(1271,1657452763560935472),(1272,53332488618058),(1273,53332488568849),(1274,1121530461929537689),(1275,5369282586),(1276,116009685147786),(1277,53332220182598),(1278,8818566106408933826770),(1279,103366643630219),(1280,999914579554689163),(1281,36271648796553706417479720),(1282,846779546028163211),(1283,1010195645752699359689353789506),(1284,106114617417881),(1285,1914091971287842864),(1286,1117026312479457458),(1287,436899747228737553),(1288,8892344075504718160017),(1289,1013431975707648145),(1290,36574175471422335386845231),(1291,3547158),(1292,62127373238289),(1293,8523395679382683443335),(1294,9187573055923462873301),(1295,1121528814205984944),(1296,589314773550130517485431152778),(1297,999917878962077719),(1298,4612122915974116933661),(1299,9150404751430072582169),(1300,71938244396500788295458962),(1301,66526292623385),(1302,237501021913168),(1303,102816284008602),(1304,1121502422705299632),(1305,1094505566838538410),(1306,12987624806370683658327),(1307,710650429112027053534472577049),(1308,999917328870269063),(1309,106115422879904),(1310,132504104689824),(1311,123709823844512),(1312,1441253593973268509),(1313,122060556288027),(1314,122060555313227),(1315,132507124957360),(1317,102265051635847),(1318,8929066404872709161106),(1319,102266796220470),(1320,1085473625686147217),(1321,1085498367919333552),(1322,8892402627796627103889),(1324,15973507259),(1325,133606502359242),(1326,8191327264457543041159),(1327,133606502359229),(1328,4464548965583463874585),(1329,133606636576970),(1330,12617998490),(1331,1949911),(1332,1085473625417711761),(1333,130857723248829),(1334,1441220608355999797),(1335,117269494144196338226946082),(1336,1013431425616593053),(1337,8781695141208057626798),(1338,292766964282212369),(1339,1094492920508293259),(1340,8966117537701804040345),(1341,614085966415839033084563161175),(1342,122060556165259),(1343,122105197422654854925770786),(1344,120960373448843),(1345,53332220182550),(1346,508960090113105945),(1347,16309346506),(1348,122060556288083),(1349,1441220608087564344),(1350,436899746758737942),(1351,1974487),(1352,819734303528853558),(1353,12953542810),(1354,75264524673627466696622225),(1355,130857051988170),(1356,1121515617918664857),(1357,1121502421899804825),(1358,1121529362619465912),(1359,1892567),(1360,133050705985670),(1361,103366643761309),(1362,1089974476467519658),(1363,1288147154058526784),(1364,133056746307754),(1365,1121529362619441353),(1366,842273746773524627),(1367,1085498367919128657),(1368,133605831155925),(1369,133605830877331),(1370,157233853972505),(1371,1094478076094898330),(1372,103366643802266),(1373,133606166700245),(1374,16174669966),(1375,122060556288147),(1376,48384350666777),(1377,62128917250122),(1378,73450582312183234219262006),(1379,103366643761299),(1380,226505905635416),(1381,616568195199875894981376540872),(1382,238055474987055),(1383,1117025214578606255),(1384,599230082293228958457462407307),(1385,6899906535768877908119),(1386,8966135548799832473746),(1387,8486502191231237513350),(1388,133605831139506),(1389,8966135551548611543186),(1390,1040432681274695830),(1391,64684099083895969310842941),(1392,1360143716006101039),(1393,6862837375892594237487),(1394,1049460773398061206),(1395,1017935575335125146),(1396,1071983720074961031),(1397,9187564047075276095689),(1398,62127104802833),(1399,1657386792259026961),(1400,1008885488952279121),(1401,11031450212346624032774),(1402,56630755123225),(1403,1540279456911474743),(1404,122060555919499),(1405,8264843975289668640829),(1406,15101173914),(1407,12323506031598896865354),(1408,463919145969926218),(1409,183626025934922),(1410,71938244450550581296488618),(1411,183625354764362),(1412,12323506031599903498314),(1413,8781523980780100255919),(1414,824256600088977543),(1415,1085464278964977830),(1416,12550815898),(1417,8781690634858845749382),(1418,1094505566838505638),(1419,1035945574924869696),(1420,1094505566905884838),(1422,1860043827621675046),(1423,130853629116558),(1424,1071959527396688014),(1425,193521630584920),(1426,73450730043779953600913542),(1427,193520556769297),(1428,127558852591782),(1429,846779544618786955),(1430,1071980969685639343),(1431,67103352950441142543122578),(1432,8781690634856295686279),(1433,71939609536631984769859759),(1434,589326863472449989976341733542),(1435,16175087791),(1436,13577348635934797389872),(1437,111225640025577860217970735),(1438,134705611301043),(1439,72846082666534655126831298),(1440,6789226013595078623279),(1441,999920077649698973),(1442,133606166700233),(1443,8892398124748299206850),(1444,9187528014428355788994),(1445,1121502422638190768),(1446,1121502422369714342),(1447,9150422813659485626426),(1448,9150548930945954291766),(1449,136355549880529),(1450,1121523865061171383),(1451,1008923974476701785),(1452,1117015867252736089),(1453,1121502422637977753),(1454,134704335896755),(1455,1612345848116207654),(1456,1914091971019145233),(1457,70427603743407104456769676),(1458,70428415494743934782554306),(1459,8929233021562488823895),(1460,1071953480082833547),(1461,1818799),(1462,9150449805020680085568),(1463,9187478466036227449016),(1464,8560298174177856389209),(1465,58639839069350577686372486),(1466,15503966383),(1467,122059884806237),(1468,702640713217220636),(1469,1080963972637270070),(1470,1013416579524960410),(1471,16443654365),(1472,75264635295540715751743671),(1473,71938244396500787288752267),(1474,14362001467),(1475,126452159406151),(1476,101167351849095),(1477,1044962119425318983),(1478,1117019159747502185),(1479,1360143716006092842),(1480,9150675058121249792105),(1481,1089997561311977543),(1482,819740354534367366),(1483,132502963740838),(1484,123709823729818),(1485,1121528811319943351),(1486,846779546229465235),(1487,968375087236792473),(1488,1117026313418793143),(1489,103366643826731),(1490,106115422945455),(1491,1089950282312196177),(1492,13872496542763753201720),(1493,873801694353686703),(1494,1094496769738989703),(1495,15089733908563463725062),(1496,999920077112828061),(1497,106115422945440),(1498,131951059804241),(1499,8781492448434473541767),(1500,1094478076094898346),(1502,102815746203699),(1504,235852828254296),(1505,136903225057464),(1506,75263934283242612441890950),(1507,1103498469489172659),(1508,124258371362986),(1509,130857051758762),(1510,968375087236792467),(1511,1040432681274720431),(1512,1022438075786420378),(1513,22416072774),(1514,71938244446040934288015515),(1515,136905439903928),(1516,16617317556464519133319463504135274513),(1517,103366643802259),(1518,15973761219),(1519,554652754939808653133839728775),(1520,132504104698040),(1521,117657945169943),(1522,963872585039691799),(1523,117659959230487),(1524,8486186851289478258711),(1525,194067023913002),(1526,463901001410535446),(1527,9150620988537844391975),(1528,133605092442262),(1529,133605092892873),(1530,62128917282838),(1531,96722330575285655590895663),(1532,1396163716999208998),(1533,1008909133150371936),(1534,133603280773303),(1535,108211184352500725832146982),(1536,3383322),(1537,562985691307548698),(1538,1441214007528095791),(1539,1441187618913443865),(1540,968380582781444234),(1542,16242180192),(1543,292764765258956817),(1544,1008928918520389655),(1545,589316285113278448538756702378),(1546,16644989123),(1547,1099011913835569335),(1548,122408351372412926619615298),(1549,123617277192009961460531234),(1550,123315045737123898500644930),(1551,7896048721899956518998),(1552,15089981642828732096546),(1553,11843372707403870634032),(1554,65288783485255803557019783),(1555,7895909093815544946774),(1556,436943330768368017234863737490384722657314),(1557,23691010235),(1558,1121530462734844057),(1559,963856087936098331),(1560,132507124736170),(1561,68010268581477917295583377),(1562,1657386792259166225),(1563,22747273324565707835012220516942156114763381661718),(1564,16175055023),(1565,14351864157160289263626),(1566,35738087718941),(1567,35738154827802),(1568,126456052375695),(1569,227053110976534),(1570,274752016621166614),(1571,1292568831210217497),(1572,133055268962363),(1573,19193618461),(1574,123709823795354),(1575,8302034753245873905809),(1576,111608013733905),(1577,53332488618010),(1579,233649375363110),(1580,14362820694),(1581,166038134448166),(1582,116010960470195),(1583,132506990543024),(1584,72846562277375322143342768),(1585,1121530462734917785),(1586,157783140196394),(1587,133055269281878),(1588,130857723052207),(1589,130853696299174),(1590,1360120626530353199),(1591,1612380482799722566),(1592,8892402627246401388689),(1593,1121523314298642585),(1594,75263934305763912670789792),(1595,101167350997015),(1596,157242512302119),(1597,130853763145867),(1598,23690141751),(1599,11142698179821899694097),(1600,1441218405574606903),(1601,11806780998366448787516),(1602,37783396393906147640705080),(1603,1288135058758754368),(1604,102816082534554),(1605,309521583406453126157295878199),(1606,12550750365),(1607,98412129615927),(1608,170157800778025700482319309307364327571473),(1609,8892402614601078145178),(1611,8892402614601077964945),(1612,133050571661328),(1613,4612077867332855586845),(1615,15976704373514742022173),(1616,11419330872861255675190215436300003478606811775005),(1618,133051376967708),(1619,1099011912292032595),(1621,25841342136342),(1622,94011398602774),(1623,6899911046516069056559),(1624,133603213631642),(1625,15906332826),(1626,130854434324619),(1627,873801142450143366),(1628,136355683213432),(1629,1071979319411490971),(1630,1532061),(1631,130855642677418),(1632,41377049134468957234260053389948952714),(1633,1000285777286411092848720338978),(1635,13208332681419566800943),(1636,1360178899841146891),(1637,2776766763086394958296155003121040114477178936),(1638,15973589179),(1642,5050775591026233901190488646975510),(1645,136905372786877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157c61b89610e09 0x1d1c3c481610daa 0x4b60968019018e 0x1e2409684ff0e39) (w 0x251c53d412d8032 0x1e2409684ff0032 0x4b607685730032 0xa3a0fac8890509)) (q (w 0x54c21481f5054e 0x660768019025a 0x3b634982510d19 0x1ab2096cbc316c5) (w 0x1ac20fac7fb144e 0x57a142c7fb1216 0x214a27dccbd0032 0x157c3614573835a))) (q (q (w 0x17562af86be8b83 0x20a4159825b14fd 0x1c162b78c190bbb 0x50a3fdc0bb0fdd) (w 0x175436148c78176 0x251e0f587229217 0x17dc0e8824711a1 0x279415a41d183d2)) (q (w 0xf0c237498f83d6 0x11b21e1c14306b2 0x7a447049e597d6 0x282e50585aa944f) (w 0x19b2524c2531371 0x7ac4bd466d84a6 0x295e19584d692f7 0x20b4282892308dd)))) (q (q (q (w 0xad42f985f51192 0x295a491c1eb06ce 0xd9c3a64a578aee 0x2d8e43d88429637) (w 0x5825ddc5770031 0x24fc4be4bbf8226 0x269c4be493f92f6 0xa8c41449a786ce)) (q (w 0xcdc1b1833497d7 0x11b423583a9044a 0x49409382b50566 0x1a1c2f6862f0abe) (w 0x5042d387bf0b46 0x1df436982a3089a 0x1d543b987710e8a 0x3f45df814708c6))) (q (q (w 0x1384093c5471776 0x7ac4d3422582c2 0xcde1dd8642866b 0x11b407b85af0c71) (w 0x1dda041c35d0106 0xcdc19a8083079a 0x15dc2ae855b094a 0x2a543bb4083828e)) (q (w 0x104c51281e303d6 0x1b4c226808307ba 0x1d5c3b887450efa 0x51c5888cb308c6) (w 0x2eec2bb8127044a 0x24244f2408382fa 0x1dc2093c17d176a 0x325c3bb43cd88c6))))) (q (q (q (q (w 0x11b44be80fd06ba 0x17d43df882d0282 0x1b4c226895b0bda 0x13862bb87450efa) (w 0x269e36d82a30f41 0x20be4be882f1021 0x51c1e6846309c1 0x2eec0418247044a)) (q (w 0x234411581d48107 0x7a42fb858f100a 0x8ae18283f8844b 0x1612182c60314fd) (w 0x15bc60e8a27009a 0x30c1ab89a108da 0x303c30a8639017e 0x1dec435822506d2))) (q (q (w 0x1d1438d877d0d36 0x1d543b986eb0ee2 0xd7c46d40bf88c6 0x11b407f81010186) (w 0x1efc41681410286 0x17b42fa83ef07e6 0x1b4c4ad844d1202 0x1c6c3be877b10d6)) (q (w 0x1d543b986eb0e8a 0x1b5c362830487df 0xf3423183ee860b 0x2eec04180bf028e) (w 0x89451640bf82fa 0x97415243f386d2 0x17dc46882b504c2 0xadc2c885ec854b)))) (q (q (q (w 0x2ebc1af8a0687f3 0x5044d0846d08d6 0x17b42fa87bf105a 0x112c22386048b23) (w 0x236e221846c8d8b 0x289a4f2c029183d 0xa4413081a11836 0x307415581e907f2)) (q (w 0x74431c89a108da 0x1bac3b987550226 0x1d140b0877106d2 0x2b341214a078d36) (w 0x281c3be4a2d8c72 0x5f4041877b017e 0x120c0c74a079776 0x164449989b3002a))) (q (q (w 0xa8c5f582b5016e 0x32ba2c8c213089a 0x256c12388c513ca 0x16440f581e51852) (w 0x11342af87790426 0x1dcc3aa877d0546 0x16460be877b0dd6 0x180c3df862f1341)) (q (w 0xa7c08f8a7f0282 0x1b4a08fc4470896 0x1d1450381470b22 0x20c5dd80bf0ee2) (w 0x2fe0f482a48107 0x29d2041c4630105 0x1a74399829b018e 0x3242152c7890e3a)))))) (q (q (q (q (q (w 0x1cfc063836912ca 0x1b9c39687350d2a 0x9ec53a49e58e26 0x15842e786a718fe) (w 0x281e06386e30b56 0x281c566c5610e51 0xa9662c82a513ca 0x125a4f2c08302fa)) (q (w 0x20dc4e04a078f8e 0x17b45204bbb82ee 0xa8c0a187bf0916 0x1cfc36580c7089a) (w 0x31c417e4a418e26 0x1e841d0889d0f36 0x1e9448785cf1066 0x16a42d581e303d6))) (q (q (w 0x1b8c41485610ac6 0x22cc5dfc577018e 0x24aa520ca41159a 0xe8213cc27b04f2) (w 0xd744e043a18aee 0x51c520817c97d7 0x1b5414c8bbe9817 0x5f4605871d0e66)) (q (w 0x20c62c89e5028e 0x120604e84809817 0x1f4c42b854f15ee 0x22ec4dc85a903ca) (w 0x1cf41f382530dc6 0x17b46414af7818e 0x1b8c2b087bf0f4e 0x236260fcaf71166)))) (q (q (q (w 0x1ccc4dc8c451886 0x23660638c1f0b5a 0x97460fc5870d89 0x18bc159846b04c2) (w 0x226c0a087bf0bda 0x21bc36482990206 0x1c5c38e87130e4e 0x316446c871f0dca)) (q (w 0x5f460589e5028e 0x15843a942998106 0xa644f2c72b11b3 0x15bc19a42998106) (w 0xb541744c0b9246 0x139c292867f09a6 0x1ce425884b7136a 0x156c25285411816))) (q (q (w 0x1cec0be85770aba 0x28b423744d38abe 0x1cfa516c3dd01d6 0x7a41368a2d09a6) (w 0x5f434a829906d2 0x2bcc0d14a2d8106 0x75c0a0804915e7 0x18e40b6858f100a)) (q (w 0x11ac12180c50182 0x134c1ee80eb19aa 0x1b9c136844d0546 0x1b12075c17d0e5a) (w 0x1a44237846b06c6 0x99a269c58d105a 0xadc0ea829f0326 0x1a462e885f5056a))))) (q (q (q (q (w 0x51c36580eb0e7d 0xa640418c59145a 0x1a9c13e8bd881d7 0xa5c3b687930dee) (w 0x28b61368b410536 0x7a45ecc5610d4d 0x2d02516ca2d1817 0x139c2874c299166)) (q (w 0x30de2bb89c106ba 0x1e6c44e8c7305f9 0x5042d58833186e 0x1b843d087a50206) (w 0x78c0f585610ac6 0x15dc51681471852 0x20c62c817d04da 0x20c30f80eb0532))) (q (q (w 0x17b41418c0081d7 0x31da516c2b511c2 0x23440ea8143048e 0x18e42fb858f100a) (w 0x51c34a836908de 0x3282600ca250d96 0x1a540a386cb089a 0x1cb43738c0103d2)) (q (w 0x18e2600c3e70e6a 0xda408d846f017e 0x1cd4373869502c2 0x30de3f7846a817f) (w 0x161c12186c5016e 0xa7c123826102da 0x310e15a82b703aa 0x1444178889717a5)))) (q (q (q (w 0x193425284ab0c5e 0x47c2d8855108d6 0x226c2bb829f0562 0x78c1f384d30cf2) (w 0x18e208fc1e503d6 0x1b1414fc46b193e 0xacc12e8a7f0b0e 0x7ac0f28739023e)) (q (w 0x134c2fa85d11886 0x300405f81470d96 0x1cb439a83e71136 0x2fe62c873d0dce) (w 0x47e2d585cf18d9 0x47c255c27d0281 0x2fc605811f945a 0x20c0be829901d6))) (q (q (w 0x19e62b087a68b63 0x18bc12e8c1f08d5 0x5042fa87bf0566 0x1b8444d810309a6) (w 0xf9c3b687930dee 0x79445986790ac2 0x2fc2d88147023e 0xa640418c5902fa)) (q (w 0x208c0e940bf81d6 0x20c05f861e81d7 0x90a041c08313ca 0xadc05fc16d048e) (w 0x173c2f6829983aa 0x20a269c5ab0f7e 0x1c7c133408388c6 0x1b160f48b408b63))))))) (q (q (q (q (q (q (w 0x66e2bd819b0afd 0x127616c82d30939 0xf7423389ef0ab9 0x15ee2b78c8488cf) (w 0x208e1598811134d 0x15dc65981ad09a9 0x3cc1db864293df 0x8ac23740f381f2)) (q (w 0x124084422b86b2 0x3042f687bf0282 0x238441482b5018a 0x15bc2b486c6876f) (w 0x12c58346438562 0x50c0c080950212 0x201444b81d70282 0x11ac31c862f0b1e))) (q (q (w 0x29fc5378c190b7a 0x97429d884e945b 0x157c60c848c909f 0x1e4437a87a714fe) (w 0x218415982530492 0x16a43df88570bda 0x31c37189651052 0x18e40248806891b)) (q (w 0x30642e1846b0346 0x28b653f8a6f145a 0x102e147840b1031 0x28b460c80c5186d) (w 0xb5426d4a2d94fe 0x300664c86a697a7 0x1a3a605c55f0f39 0x15bc0c985b107e6)))) (q (q (q (w 0x75411181650546 0x16c61fc81d3056a 0x31c22682a30915 0x16c260fc6930d1e) (w 0x307c0f482b5052a 0x17b42d585cf0a8e 0x88c15a45b18f7e 0x1e4c0f488d1061a)) (q (w 0x1a9c264876d0dee 0x16c4186c7bf0bda 0x1a4260fc0fd0282 0x11340f4846d105a) (w 0x1b9436486931522 0x151c2d886e30e3e 0x1e4091846c8b63 0x20b436486931522))) (q (q (w 0x23842e8892b0b36 0x7a4353412383a6 0x82c0d081230d23 0x48e0be828f0522) (w 0xa5441480c70e51 0x307c09186911887 0x48e06e817d0b62 0x234434782a30619)) (q (w 0x5043df85ed0566 0x113441845b181fa 0x323c3648a9112b6 0x26e434948319622) (w 0xa3c1fc820b03d2 0x17b44e4869287f3 0xa5462182b303d2 0x91c2d8883107f2))))) (q (q (q (q (w 0x8aa091c17d0246 0x185431c844b088e 0x1b4c1b4822507e6 0x1d543b9869b0e36) (w 0x32f40be80dd0246 0x330465d41238a8e 0xc12112c1170aee 0x113422484450492)) (q (w 0x17b424588610566 0x20a42d487bf10ae 0x8ae06386e312ca 0x15dc29484271199) (w 0x8ae53282950456 0x89411589590e51 0x8960918cbd02fa 0xa343cd81bf143d))) (q (q (w 0x26e45fc820b02ee 0x78c66589a70e52 0xacc15b8811052a 0x16a43df88390bda) (w 0x6fe2bb80fd0282 0x165a115c5771005 0xa5415985ed0f7e 0x91c0df822b14ca)) (q (w 0x48c65e817d044a 0xea41b1853c837f 0x49415a846b08da 0x168c34385ed0c5e) (w 0xa8c0a085a70f7e 0x5d44324225889a 0x30ec2c1820b0286 0x3f407f81011622)))) (q (q (q (w 0x9240b5857f044a 0x1b4c3be84e1049e 0x1d543b986eb0e36 0x5f42a38123037e) (w 0xa8c3d34123997a 0x15dc1b6848d0dbe 0xdb4393417582fa 0x32f40be857702ea)) (q (w 0x32f409183ef0246 0x90c00f80f28247 0x1b12079c0cd129a 0xe0c28741758546) (w 0x254c55041bf94a6 0x231421981170bd6 0xb7c22e843e844b 0x8ae16b82e105aa))) (q (q (w 0x8ac16fccb50025 0x3cc11288c50aee 0x48c65e808304da 0x8960798224860b) (w 0x14d436f895b0f4d 0x15dc51a8225048e 0x5043df862f0bda 0xb7a112c08301fa)) (q (w 0x20c2bb88c501e6 0x48c18282250456 0x74460042df997a 0x84c4478a350c72) (w 0x5f42bb82df1622 0x32f40918305044a 0x896633877c83a3 0x20ac08b8caf0426)))))) (q (q (q (q (q (w 0xb7e13688c501e6 0x1642182c3dd01f1 0x48c0e886d305be 0x48e0be8083197a) (w 0x1ce20e8c2950399 0x36a16fc7a10ac2 0xdb607c80870046 0x71407c83511531)) (q (w 0xdc043808f0046 0x15bc28487a08753 0x2140f182b508ce 0xf742ae80f90046) (w 0xea41ae846d08de 0x15bc3d043a9806e 0xd74059846d152a 0x78c14a808f0272))) (q (q (w 0x91c40882b70566 0x15dc00980370752 0xa6c5df413980ce 0x2c41e883f10ce) (w 0xba425b855c8753 0x4e21f9ca9907df 0x232421a84290106 0x1efc31785ed0b56)) (q (w 0x4341d480fd0282 0x48c62c82a50222 0x1b8c4a3413982fa 0xea62fb8805056a) (w 0xd74011830508dd 0xc1601b808f010a 0x22c01e80531001 0x1fc07c43f9811e)))) (q (q (q (w 0x11bc19e83dd00b6 0xfe41ae8bc30702 0x18e418280db0026 0x7040dd80b30752) (w 0x4d409882950392 0x2f0c1b6405b80ce 0x115c4518a99007a 0x7040598a9480ff)) (q (w 0x1fc09a813100b6 0x157202dc0670aee 0x2a640e088a3025a 0x1d445e812f0262) (w 0x16c004800d0162 0x20b41e1405b80ce 0x17d41ae87bf112e 0x3bc159808f0bda))) (q (q (w 0x4d409882950382 0xb7a03fc24700ce 0x110c22a882f136e 0x15dc02d824700fe) (w 0xb645ee405b82fa 0x4e402d407f8aee 0x1fc0be8083054a 0x3ea02dc12318b2)) (q (w 0xfcc17280b30082 0x2ac40a40419532 0x1040598c2480ff 0x1061368a9907e6) (w 0x36e22a80b30261 0x50400980cd09a5 0x3be07e8111021a 0x4c19080cd01f1))))) (q (q (q (q (w 0x4d4059806305d2 0x9ec39c40638266 0x3ee0be8127066a 0x110c09980b100c5) (w 0x2d0414a80ef01f6 0x1042ae8909094a 0x1060be826d1532 0xc34031c5610d29)) (q (w 0x3f4077814103d2 0x49e5ec869481f7 0x4b60be82950d8a 0x3ec22b80690269) (w 0x9b4096817d0082 0x20fc14d86c48083 0x3c008866f108a 0x5f413680410016))) (q (q (w 0xdc5c480848083 0x434077801303c6 0x1d2077c0670222 0x7140dc8b89103e) (w 0xf45e1808f010e 0x19c136857705d2 0x248c54a82de81f7 0x115c09a82950382)) (q (w 0x15dc07780db01f6 0x36e033817d04da 0x444228561107d 0x102077c00b001e) (w 0x20c02d80ef01b6 0xa92020c12318b2 0x48c62c817d1482 0x5d4365405b8082)))) (q (q (q (w 0x2f6206dc73f0d2a 0x5f406d88b30d8a 0xbe42a0821c81b7 0x2a54209855d0ab6) (w 0x1cea07dc26d0aee 0x78c07d41118abe 0xa8c4918b410e72 0x3bc0be873f0d96)) (q (w 0x3ec3d0412d84da 0x30a449181e30ac2 0x36c077812d1166 0x9b4079826d02fa) (w 0x48c041804100b6 0x16e57b87128083 0x17b43d382791905 0x2b3437187bf0ac2))) (q (q (w 0x16e62c817d00b6 0x163c40286fb0531 0x15bc23586390bee 0x190a06dca25076e) (w 0x113414f40fb87ce 0x213c0f28a2d14fe 0xf9c11480db01f6 0x1cb439a873f1136)) (q (w 0x33242c140db8dce 0x2dc06280c10486 0x163c40281410286 0x12941d5854a81f7) (w 0xd741af85110c06 0x18e433d846b08de 0x91c12e8a7f01f6 0x78c44d83e70aee)))))))) (q (q (q (q (q (q (q (w 0x15444b5846e81f7 0x17c42fa87d3105a 0x1cf207dc0fb0566 0x47c0be40db81b6) (w 0x5f433c80da825b 0x153c29f846a8263 0x16a43df87d30c5e 0x19a42b1827d0282)) (q (w 0xf9c37b87930b6a 0x79414b829b0562 0x1db407d87a08267 0xf9c2bb86f70f26) (w 0x4cc2b081eb03c6 0x16c06d8131025a 0x5f40918c590082 0x16e66182b28083))) (q (q (w 0x17ea020c4630081 0x131c50f40db8aee 0x5dc3c084b1093e 0x7ac119878302da) (w 0x1e1c414883903c6 0x1b8c524892b0b52 0x6841058577018e 0x3ec444871c81f7)) (q (w 0x1dc40be828f0522 0x3ee02082ab0226 0x157c151896117ed 0x1efc2f68a7b0f12) (w 0x1b540be871d0dc6 0x3cc5b141238082 0xa8c3c440f3918a 0x3f45fd412d8daa)))) (q (q (q (w 0xacc2f687bf0282 0x48c09680f3048e 0x2582079c0410106 0xacc2d687890abe) (w 0x29d43df869d0bda 0xa5438e80c70dc6 0xa1c14488768247 0x48c2bb8bfb086a)) (q (w 0x5f407d86d501e6 0x8ca079c0410ee2 0x15dc5ff40fb8f8a 0x104079861e8247) (w 0x3ce5e3855a8083 0x21a020c4630081 0x225c4e0412d869a 0x4ce2b3854e8263))) (q (q (w 0x154209cc17716bd 0x29ba0bac25307ce 0x91c417421d8bf2 0x9ee178873684f3) (w 0x129c28281310cb9 0x29aa14dc367052f 0x3174296429f8aee 0x72426a42a58a56)) (q (w 0x20cc3fc83a08563 0xbe631386230b1e 0x68441987f90245 0x5dc11980fb0bc2) (w 0x184c4e04123818e 0x331c16d864906be 0x14c41c7847f0c32 0xe2c091820b013a))))) (q (q (q (q (w 0xf241e583e507be 0x1d1417c80c7162e 0x1d4c2af874f08c6 0x1bf43a387410e92) (w 0x48e02087150e96 0x7c0b68c5b0119 0x15dc0c584a315d2 0xbac1ae83690d2e)) (q (w 0x7e37e835b06ae 0x11a41928443087d 0x82c119408d86ae 0x273c33e418b851a) (w 0x157c3a942db8aee 0xba4666872a85f3 0x130c3a985410ac2 0xb6c25a82f90e9e))) (q (q (w 0x48c3a1857708c6 0xbe43a742db8082 0x10409182db0906 0x136c145808c85b7) (w 0xe2c19283530a62 0x18bc1e383c9003e 0x1efc42b85cf1066 0x120c2bb85a90b56)) (q (w 0x2a9a00fc4630e8a 0x31c1f3801f08c6 0x1d3c39584630e8a 0x1d443a9855f0ac2) (w 0x1c543a3808305b6 0xbe200fc1230082 0x20e020874f0082 0x6b446684350525)))) (q (q (q (w 0x2364395821317fa 0x10400f80830aee 0x1060f188be803f 0x1cf2041c5610e55) (w 0x23639b87391752 0x1ce2091c15314d1 0x11345fa42db95c6 0x3443bb877d0da6)) (q (w 0x312c36a42f9816e 0x141c3cd43058292 0x158c39487a51776 0x5f45ec83690ac2) (w 0x1134507430d83c6 0xd362318c58866b 0x1e821b6c847003d 0x5dc62b43a18ac2))) (q (q (w 0x6fc46643a98b56 0xaf40dfc57709ce 0xcd439f42bd82a6 0xcd638986950d96) (w 0x5240a98c59061a 0xaf41608463003e 0x314215ec01f06da 0x1e8437088cd0206)) (q (w 0xcd42bb8bd90ac2 0x1412186c46318b2 0x23240b783e71406 0x16ac45f899913ee) (w 0x283c08184470896 0x1e843708597018e 0x2ed42b08bd90e52 0x78c2318c59066a)))))) (q (q (q (q (q (w 0x52415e830d0582 0x7c0be836d02a6 0x15843d242bd8c3e 0x1cfa1b6c563061b) (w 0x120c088c36d0222 0x139c0dd88531182 0x15dc0a98209058a 0x6fc162420984de)) (q (w 0x296c1b683348757 0x143c52988c10706 0x52423184e718b2 0x9bc10485770756) (w 0x7c102801f057a 0xeae2b087328413 0xe02104c2090c3d 0x22c042833d007a))) (q (q (w 0x10c41728a0c807b 0xcf45948381090a 0x9c10c808f16a6 0x1d40048025003a) (w 0x233414f803d00a6 0x54c16281c9038e 0xaf413782090aee 0x1694282403d803e)) (q (w 0x1b840818a188117 0xa7e2b087a10d4e 0x187c2318c59066a 0xab44668325066b) (w 0x1b8c52743818aee 0x28d431c88050b2e 0x52430f846318b2 0x82401e8381058a)))) (q (q (q (w 0xf600f82bd04de 0xafc21384350269 0xaf42db81c30572 0xcd42bb803d003e) (w 0xf410185b7064a 0xf600f85770412 0x10d45528a331181 0x15dc54981ad09ce)) (q (w 0x814254826f054e 0x16da0e1c03d003e 0xa9c1608a93086a 0xf400f85770413) (w 0x1dd417587f48573 0xbc3bb877b0ee2 0x3a4078801900e2 0x11fc2f584dd02a6))) (q (q (w 0x136c26b82c5031a 0x10d408b85b71466 0x6b45528ac708c6 0xae413782a71526) (w 0x70c01e801f0aee 0xbe226897c8033 0x9a409181c1037d 0x1b2a01ec01f0032)) (q (w 0x32400940718ac2 0x268a074c241129a 0x1a3a078c24317be 0x177c0f686950206) (w 0x48c41b83568247 0x3a4078816d0c22 0x233452b832505aa 0x15dc5da81c90376))))) (q (q (q (q (w 0xb1c0a98149007a 0x64134817d0382 0x1cc201ec61f003e 0x50451a818d985e) (w 0x2f820dfc58d105a 0x7c00c8269007a 0x54c5da83568387 0xc1439942b98c26)) (q (w 0x7542e8858d0572 0xb5407480f102da 0x7142db8a57064a 0x54c0f181c30372) (w 0xf416189670582 0x64134857702fa 0x9a42bb8209003e 0x1c2a00cc01f0032))) (q (q (w 0x534385401f854e 0x3a6101815c807b 0x1abc1b3810312dd 0x502078c6a90d7a) (w 0x80c160418d831a 0x82617887948387 0x1cf215cca851582 0x31e40ea42bd87ee)) (q (w 0x382182c58f100a 0x11ba070c8050b3a 0x129c3a54335976a 0xede01e868c8703) (w 0xf0e36183f70f4d 0x1b0a15ec2bd0d5d 0x1fec35743f3918e 0x18e440283f30ac2)))) (q (q (q (w 0x10a601e86a487f3 0x1f4c01e81330991 0x10a41db88c70b52 0x11ac237824706d2) (w 0x64135834d07f2 0x2d62099c465039e 0x6321a6c46508c6 0x309c3be418d88c6)) (q (w 0x20140c643b788c6 0x10a61db846b0c72 0x73c00c834d07f2 0x231c354443388ca) (w 0x641f9844d088b 0x1b7a1f9c465039e 0x36c3d04447889a 0x36c226807081b7))) (q (q (w 0x28d4038c35d06ce 0x10a4219846f08d6 0x641a681330897 0x4ce1358465039e) (w 0x11560f183050c71 0x11a61b484630d35 0x534031c36900c5 0xd3423784c90586)) (q (w 0x53423281cf0032 0x118c3bb448b8586 0x11bc2368467040a 0x78c18284690cce) (w 0x18e03184c888cf 0x2ed4448448d88de 0xfa45b88205094a 0x641828667091a))))))) (q (q (q (q (q (q (w 0xefc0f18465039e 0x53422a848b08ce 0xc1609982c10586 0x2a143d0844d0db5) (w 0x3a2078c46b01e2 0x4cc16182c1060a 0x3a623281cf0032 0x640ae811302fd)) (q (w 0x3a40e18465039e 0xfa43be41338586 0x15dc649417f8d86 0x11a451a8113040a) (w 0x11bc1ae826b066a 0xc1622387a68387 0x12942b38a550f41 0x1f4c18285510a9e))) (q (q (w 0xedc1b383f30b52 0x11ac1ae81c3007a 0x642bb834d08de 0x91c0748465039e) (w 0x3a4615813304d6 0x11bc55780f0807b 0x73c00c85770852 0xbc35e40e988ca)) (q (w 0xedc4be402f8d52 0x5fc01783e90eee 0x3c6425822a805f 0xba422685411949) (w 0xd741bb80f108da 0x5fc017850f14a6 0x73c00c857708c6 0x3a41ee862108ca)))) (q (q (q (w 0x73c00c82c702ba 0x40c357402f88ca 0x6340a088c70d52 0x640178639100a) (w 0x7041568465039e 0x11aa017c03d0392 0x10cc1a6846f00e2 0x57423281cf0032)) (q (w 0xbc15681c1058e 0xf423281cf0032 0x112a017c03d054e 0x11940e78019069a) (w 0xbc13582a7055a 0xd9c3e5402f807a 0xf6232846b08da 0x2792038c3e90d75))) (q (q (w 0x252c46340e9805e 0x1ac4231874507d2 0x3c623281cf0032 0xa4427d81bd0269) (w 0x118c15581130e8a 0x1194221844d0d9a 0xbc07887530aee 0x2ed4541402f81d2)) (q (w 0x9ac109887e81d3 0x24f4266895281e3 0x4ce06c8699014a 0x636157802f1399) (w 0xfa40c689c50571 0x2ff20e1c2af005e 0x8c499422b854e 0x10c5b7803c8573))))) (q (q (q (q (w 0xd743df80890c5e 0xbfc05b8a8d027e 0x292c1018061009e 0x110c095815d0232) (w 0x1194220843901fa 0x4c06a89ea8087 0x211c02182d50656 0xb417f4043872e)) (q (w 0xf2030c24307b6 0x3f4221813f0fda 0x27a201ec4410872 0xee421c412b9562) (w 0x26cc29784cb0a8a 0x228c42f8ab082bb 0xbfc52582f70846 0x8dc5f883db07ae))) (q (q (w 0x15e460a89cd02ba 0x10c62c4335872e 0x27144e689b5042a 0xabc01780dd0386) (w 0x119419a4043839e 0xbc0218c5904d6 0x10e0e180dd055e 0x13640e481c50581)) (q (w 0x53421041af835e 0x10e11580428387 0xcd615e85610785 0xdde157802f1389) (w 0x1e821f9c6790e79 0x10c08844219816 0x10ce1b38a828853 0x11ba223c2030951)))) (q (q (q (w 0x10c21083671856 0x2a72214c3770852 0x277c25d82e5063a 0xd9c210444b84d6) (w 0x119e2af877c88ab 0x6342258cb90785 0xfdc02180dd06ee 0xc4c21140438852)) (q (w 0x1e8a211c3d707b6 0x158436144298ac6 0x122e02184698d5e 0x752246c2ad12cd) (w 0x90c0a0816d0246 0x18e405b858f100a 0x1234074c46f01d2 0x2ddc2364123976a))) (q (q (w 0x6bc3df80570c5e 0x2dc06689a30286 0xcdc16e832101ee 0x26d425d8b5d167a) (w 0x2d54246855b176a 0xbc4e2812307ba 0x63424581cf055e 0x54c1018a9a8247)) (q (w 0x48e021812308d2 0x129c1b881ed0a09 0x1e9c14d879a835f 0x122a14dc5610f42) (w 0x2ed4074448d891a 0x6ba074c48d06ee 0x6fc34d87750cca 0xbe4121818f175a)))))) (q (q (q (q (q (w 0x73c16f83f307ce 0xf740c682af005e 0x12341bb81230916 0x211a074c11101d2) (w 0x3a6074848b02a6 0x10c074826908d1 0x48e214873c81d3 0x10c361822b0ba9)) (q (w 0x73c260404381d2 0x3a40218269031a 0x6be5cd844a831b 0x6fe53e839f1251) (w 0x16ac5ef85cf0cd5 0xb5402b81410026 0x78c0e28aa901fa 0x12a40d68a93088e))) (q (q (w 0x23142df8465108e 0x3a40218269031a 0x13242268b788087 0x1af41f4877681d3) (w 0x1abc1f48730831b 0x1b4a1bbc56105f3 0x2ac21cfc6a907d2 0xe5c5d6842313fa)) (q (w 0x111e2318bac8853 0x3042225c1cf1211 0x13cc519448b88be 0x127e2bb88e4891b) (w 0x2e7217ec4f305f9 0xb7441a44c7814e 0x134e27b8b32899b 0x6fa26bc5771669)))) (q (q (q (w 0x122432941bf801a 0x13ee0a38c3289c3 0x442283c4f5176d 0xc5c55541bf837e) (w 0x14a60df8aa0862f 0xc8a29ac36906ad 0x10a417f453d85d6 0xe5c51c4429872e)) (q (w 0x14e4132836e8a7f 0x154428085050a76 0x158c39942658a96 0x152e0218c0c86df) (w 0x1b0c2c8cb871581 0x16962af89cd0b2f 0x23244e68b9104c9 0x50c2d485ab0fa6))) (q (q (w 0x1afc3ce81ed0176 0x1d943d286a30de6 0x9962f482250b4a 0x8942d2c3ed1215) (w 0x165a132c5e904ca 0x16c6132855f1396 0x1afc56089cb1725 0x8942d282650b62)) (q (w 0x152c0ac81570bd2 0x16c608986248b4b 0x16d62b084ff0e66 0x1e242b0822b0e65) (w 0x9ea2fdc0430b4a 0xf245c385610456 0x13cc0a185a910ae 0x8ac5f246198af2))))) (q (q (q (q (w 0x189605d86c30ac2 0x15843d383ed0d85 0x189430c822b169e 0x17ee2d285fb02ae) (w 0x1df42b0822b0e61 0x1a522d2c5a50bf6 0x7b45b045fb8ac6 0x84c4e689b48c33)) (q (w 0x2ec4b9464384d6 0x1e2432183aa8ca7 0x10c2d2854b039e 0x4440d785a48c87) (w 0x20cc4e041af939a 0x14141b586948ccb 0x11041928b09053e 0x2e045aa8527094a))) (q (q (w 0x2c5258afd1236 0x2d34121821501b2 0x54413588bf02da 0x20cc46480f1138a) (w 0x22a431281430b56 0xa7e32181590b4a 0x158435381ed0f41 0xa7c62c452785b6)) (q (w 0x3c40ac89c50a4e 0x27342d28643035e 0x15441ae87da81e3 0xa7e5a78730835f) (w 0x996078801f04c9 0x3c413282691765 0x149e1548aa284cb 0x11f2132c2650221)))) (q (q (q (w 0x28f413245a592d2 0x2692132c11101e2 0x1c02208c4790822 0x3c4312c2c70382) (w 0x1e12132c26504d6 0x6e45dc464386de 0x19ae4678aee8cd3 0x2d3c34a8737094e)) (q (w 0x19be398873d0e72 0x19aa33ec36b1381 0x1b0c3538b8d07da 0x19ae2b0877d0f4e) (w 0x80c4e6866f0742 0x91c134866903c6 0x99407882c50586 0x21843aa42c3938a))) (q (q (w 0x19a60e082c28743 0xd744f48ab108f9 0x271c282838b08fe 0x21743de88c9078a) (w 0xbc42a886710cee 0x1cf45a78737094e 0x25da337c7310e66 0x6ba33bc47d1206)) (q (w 0x1b0c5c6867707da 0x19e42b087890efa 0x10c0e3866f0cd6 0xb1c1538269048e) (w 0x273416180f10cd2 0x26ac33841af84ca 0xbc433b855106ba 0xb6c0e384a704cb))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc39e8b4f0e6e 0xfb4132466b8e62 0x1b0c5c6879b038e 0x15843c4877d0d4e) (w 0x19e41638269048e 0x10c0d781ed0cd6 0xb1c1538269048e 0x273416180f10cd2)) (q (w 0x271416182a705be 0x2ce43ec87ea81e3 0x9961088012835f 0xb0e39883e70e65) (w 0x13d40d98a591609 0x19ae5b5817c8cd3 0x194c36d40f181e2 0x13d426a466f8d7a))) (q (q (w 0x1ddc33787388cef 0x1e241f3877c8cdf 0x1b1650b867a8cf3 0x50c03d80df0aa1) (w 0x20142ce80e10fa6 0xdac57786670cbe 0x1afc3518b9101bf 0x2e3406f86a68e03)) (q (w 0x37e380855f0d86 0x1e9a380c55f0f41 0x37c2f4470b8abe 0x30340ac842101bf) (w 0x211c0f187c58086 0x1f660f68c008f97 0x1f1460681590842 0x1f1602187cb058e)))) (q (q (q (w 0x10bc19483fd08f1 0x71454984d905aa 0x121415f8c0d0372 0xafe3e2804301e2) (w 0x56421087d901bd 0xafc51d8043181a 0x7b434f40df82fa 0x8ac06f42bf8f2a)) (q (w 0x8ae1758a2281bf 0x5f206fcb6b01bd 0xb4434854b8a96 0x9a40688243031e) (w 0x9a45cf821316d6 0x44406fc0f101be 0x199c2d780608f8b 0x1a5416d8aef072e))) (q (q (w 0x10c399873902b2 0x1ce439b84a702fa 0x1f145b588470ac2 0x16aa030c0df01e2) (w 0x5640a086a70c32 0x10c3c485af8206 0x1b845b5884702fa 0x1843d08b8d0e7e)) (q (w 0x8dc48c406181be 0x1ccc1cb815d00e6 0x2fcc23e415d982a 0xff44c846198806) (w 0x5723e5c39700e6 0x1840aec5790ac2 0x2dac0be804301e2 0x1f2a030c0df0f8a))))) (q (q (q (q (w 0x1b843c485af0c32 0x1843d08b8d0e7e 0x2dac0be8c150086 0x18606f80f10f8a) (w 0x16be15681f70581 0x211c02181510b69 0x10c0ae45b582fa 0x16d40788b6b02fa)) (q (w 0x37c3e28b6b00c2 0x1e240a8884681e3 0x3842a8415d8086 0x2bbc333865f0fa6) (w 0xb1435381e306d6 0x9a436182ad0386 0x1e240a8815d048e 0x10c07887a1171a))) (q (q (w 0xfcc0308b6b02fa 0x10e2030c9cd01be 0x271403040df872e 0xf9c62482c280c3) (w 0x1cf2070c6430246 0x8445e640f18586 0x14bc1da842282bb 0xe6c3dd821501a6)) (q (w 0xb0e0698886855b 0x193c49682631429 0x6fc211c63b1082 0x1842328b5902fa) (w 0x18662218bf48b6b 0x108405b80a911ee 0x18ee5e085d08153 0x2a411e816d03ae)))) (q (q (q (w 0x108408a82930342 0x2d642da817d0422 0xe042a840a988ca 0x18c42fb87d31022) (w 0x108422a846f0c72 0x444054824702fa 0x2a62328b5900c2 0x14a41088115145d)) (q (w 0x24ca054c1110152 0x15e427a8133031e 0xfe459140a98152 0x2d640548c5905be) (w 0x15c455440a988ca 0x4ce08b832b036e 0x8f610880d310c5 0xe060be81330845))) (q (q (w 0xe041fb85d50785 0x2dac0548061047a 0xf0e38884228703 0xf0c1fb87111259) (w 0x15e427a82ad02fa 0x2a403084650702 0xcac05b803c8703 0xe5c15684230852)) (q (w 0x444030846514ce 0x2dac1c0817d0152 0x2ab201ec381066a 0x4cc55040a9831e) (w 0x2a606480a88267 0x3265b5803d0266 0x4ce2b485671105 0x2a438885eb1741)))))) (q (q (q (q (q (w 0xf4064857909ea 0xbfa064c1110153 0x15ac44142ad872e 0x4cc39b81af0ada) (w 0xa6c62c41338ac2 0xa6e39f80d1035f 0x1cfc14d82ad035d 0x5f44f281eb0266)) (q (w 0x2a401e80c900c2 0x4ce05482df16d6 0xf741f38a7918b1 0xf405480c90266) (w 0x2a61958ad0807b 0xa3c0d0829511c1 0x3405440c98526 0x99414740a99326))) (q (q (w 0x45c08a864e8267 0xe2c22185e6835f 0x1d3a147c441087a 0xd9c4b7429b8ac6) (w 0xcd62658578855b 0x13d40dac1b51301 0x6cc10882928703 0x18bc44b86368787)) (q (w 0x108e0698ad687f3 0x322054c0a907e5 0x8441e1870f03d6 0x1843a880a90cc6) (w 0x25f2214c03d0f3e 0x1104221832507f2 0x10a4091839d0876 0x1e7c3bd80a90cc6)))) (q (q (q (w 0x1c3a054c03d0f32 0x17dc15a81eb16d6 0x29f4221897d0c72 0x48a1fcc9ff052a) (w 0x8f21fcc3f90c8a 0x2fc4091423d8786 0xfe433180d3047a 0xf43a8879f0152)) (q (w 0x45c33140a980c2 0xfcc054803d022a 0xb54009403d807a 0x2a61e181b309b6) (w 0x2b3a091c69905fd 0x2814099423d89ce 0x2e1c2b0827a8267 0x18bc42e83c504f7))) (q (q (w 0x1d4c22686cc87f3 0x2ac05685308853 0xe2c2218438815b 0xf64e2803c88ab) (w 0x26fa14dc29b0e55 0x129461a4529864a 0x6b42748aa88ae3 0x17560d882928b6b)) (q (w 0x179e006811715a1 0xb4e16b82d307a5 0x1f7a18bc3170709 0x23da31bc81103d6) (w 0x2b2c49346438732 0x197e2fb86808c8b 0x1a663498c350e45 0x2b52188c31107a5))))) (q (q (q (q (w 0x1c3e16c82d70022 0xf62142c2850e29 0x1f0a3ddc0270046 0x15e23e2cc070172) (w 0xda462947d98032 0x1a0e1a286828fb7 0x11f23efc33f0b6e 0x2e45fa47ed86f6)) (q (w 0x1fee1bd89848feb 0x4fa400c2f7102d 0x35452e480390aa 0x1fb60ac87ec902b) (w 0x1a4a40fc1f5056d 0x4a417c69f02ee 0x2c12085c10f0216 0x43e15981e3052a))) (q (q (w 0x20c63ca81770e45 0x25f23efc4ed0fbd 0x203457748359102 0x20de42a8142901b) (w 0x1d3434b844b1019 0x211e05c8836907b 0x211a087c10f056d 0x96441b484782ee)) (q (w 0x1f04602484b8172 0x4c01181e0909f 0x3ea42ac2110476 0x16dc287485f82ee) (w 0x21641e5486189ce 0x21a617883ca90c7 0x21de3ba89b90e41 0x21fe38d8bed0ee9)))) (q (q (q (w 0xd62440c16d117d 0xec44ea422b8456 0x223e0f988289107 0x1812448c97d0f39) (w 0x1fd244dc3f107ea 0x134c0be48bd889a 0x3014159824703c6 0xd8419348cf856a)) (q (w 0x4179835906b6 0x15fc30585bd0302 0x64c11188330b0e 0x22fc41488bb0b56) (w 0x60f580bb118e 0x60627b81f918d5 0x5b440286fb0485 0xbce57785d30cce))) (q (q (w 0x1ea2decc6108f9 0x2b4c0ec48e586e2 0x2c0a47bc1b1022e 0x118c21149039142) (w 0x242663281428847 0x25402380170335 0x50c03c807b0282 0x64c46e40178446)) (q (w 0x74c04a80490036 0x163c0a1814103aa 0x257a0cdc223100a 0x1242c248dd89de) (w 0x7540e980950036 0x1efc3f081430282 0x18340e288dc9233 0x48e00481228c1b))))))) (q (q (q (q (q (q (w 0xad2270c19d09c1 0x66e2fb82b70336 0xa6205fc0bf03a9 0x21a14cc5f70b1e) (w 0x39e07380b30c52 0x182491c45308f5 0xd1c554492b96aa 0x251e0068b82868f)) (q (w 0x1e724a5c32907fd 0x290c075494d938a 0x13741928aa90342 0x504141856492b3) (w 0x163c402891903a6 0x256428186670cba 0x199e1ab86f30eca 0x30124acc36713f5))) (q (q (w 0x7b40e9495f8546 0x18bc382894292c3 0x2ec4b287bf0bda 0x6401786bf118e) (w 0x1bcc3b2878f0e1a 0x323436e47058f0a 0x2ec3f7896793a6 0x6cc3c286bf16ce)) (q (w 0x4440d9896692d7 0x150c1dc8a8092cf 0x202c46288fb0c7a 0xf9c3d1826d0ab6) (w 0x150e231877907ba 0x2b7431e84850369 0x23ee2bb880b118a 0x91c134895b0e9d)))) (q (q (q (w 0x2dc64686dd11f6 0x259c31c87ef0bee 0x6cc3bc896b0a86 0x1e94232811108c6) (w 0x19f22a1c45f0f0a 0x29414947ef9142 0x84412088fb8422 0x76c63d81e092cf)) (q (w 0x25ae27a81b10476 0x329a4bbc8710791 0xbc3a349818a66 0x42e085840a930b) (w 0x222205c8630289 0x7540be40898042 0x12c4277849c934b 0xa160fa8284893b))) (q (q (w 0xd6a4d5ca170c29 0x215c41983cb148a 0x1b8c06385a90b56 0x1ccc34086d49393) (w 0x7ec58549cf8e8e 0x15544da49d589e2 0xfb405d83c68aab 0x21260d4884893bf)) (q (w 0xd020efc57703bd 0x1f444a843418aee 0x1f462fb88050566 0xac62bb81a90561) (w 0x138a4f5c4dd1119 0x140c111819300be 0x204415a81d500f2 0x163c2ce865d12be))))) (q (q (q (q (w 0x17e30a88970bee 0x64e284849b03b5 0x14262668a710821 0x23a4fbc11318b1) (w 0x5024fdc777040e 0x117c27d47cf8f9e 0x322462c44fb8eae 0x27fc41549fd93ee)) (q (w 0xaac033812f0162 0x27fe0a389f718b2 0xaac097c067025d 0x28160a389f718b2) (w 0x39c2218bf50eed 0x2dc5028067026a 0x316415587710eae 0x39e0a384fb13ee))) (q (q (w 0x3e43bb82790e89 0x110c3db86290406 0x19c09a8087010a 0x4bc0a387570166) (w 0x1dc44ff803701ce 0x27dc3818c590556 0x2160a384fb13fa 0x31641558147025d)) (q (w 0xd741b389fa810f 0x23c314877681cf 0x18e40cd81e303d6 0x1b438180e708da) (w 0x1bac3b98757006e 0x2cac41540378eaa 0x110c0e18745006e 0x2cc0588067026a)))) (q (q (q (w 0xaac04289f7010e 0x31640a384fb0ee2 0x17b402d8828806f 0x1ada02dc1430f7e) (w 0x91c128855d0832 0xa9c0fb8b04810b 0x6420e4087834a 0x2ce66d89d48163)) (q (w 0x2d22073c1c914bd 0x130c53983410a82 0x120c4e684f3035a 0x224a097c75718b2) (w 0x6945148135838a 0x4bc27b8ab917b6 0x39e62c875701ce 0x2042097c1570031))) (q (q (w 0x22ea101c1eb0f92 0x117c00c427983d6 0x274427dc6b70683 0x273424189b30416) (w 0x13ea314c0e70e36 0x1dec38d862904b2 0x19a2073c9cd01ce 0x224c27dc1c9038a)) (q (w 0x316407386298366 0x77462081da81cf 0x16dc21a8ab88cd3 0x19a462c85770382) (w 0x39c2bb8c590366 0x20ae0ac8bb28f93 0x21fc0a081011875 0x27de38d87550dd6)))))) (q (q (q (q (q (w 0x163401b86d30afe 0x93c12485d10d6e 0x7ac31b81d504a2 0x123c37587730e8a) (w 0x93e381871b02ee 0x1b4c35b88bd0ef9 0x2ecc3b8814d02a6 0x1c6c62c824f1056)) (q (w 0x67c1878034849f 0x166c1b888e50ba6 0x67e0f681d50ba2 0x18da187c8a70ee1) (w 0x1d140f7816b0492 0x1f842f686eb0ee6 0x67c18781ed03aa 0x27dc08085930b06))) (q (q (w 0x50404a87550dd6 0x5dc0ea85d10b1a 0x21fc05c80c317ce 0x1c0c127869b03da) (w 0x5a061c71b091e 0x1d1431b889506d6 0x2f9c06186d30b7e 0x1bac3b98c5910fe)) (q (w 0x16342cd848f0eaa 0x1a6c0f681d50ba2 0x1c0c38d8177049e 0x1dd40738c66802f) (w 0x86a00bc77d002e 0xdc423640af815e 0x5ae20b87fa8187 0x20320cfc153003d)))) (q (q (q (w 0x20da0f7c4a703da 0x174a127c71b17ce 0x1dc434d81ed06e2 0xa32187c15702a6) (w 0x78c0ea85cd0b12 0x1c0c253830f058a 0x1dd40738224861f 0x91c38d830f01cf)) (q (w 0x5c137877b18b2 0x39a187cc59035a 0x1c6c18780e782ee 0x39c38d430f8e06) (w 0x2f9c11840e78e06 0xc3c073824e882f 0x105a127c017048e 0xa9c62c430f8bca))) (q (q (w 0x39c31b424f849e 0x5c123824f0e8a 0x1f245b540178e06 0x6cc27a810e81cf) (w 0x8940738016821f 0x39e0cc8656802f 0x1d1443587d712b5 0x52c28441998a8e)) (q (w 0x105e60d82b2849f 0x83c0b486010bb1 0x8b41188495012e 0x19fc4e1450982ee) (w 0x1626259848312ae 0x125423f81bb10a5 0x1d5c2c4877502ee 0x256c2f687bd094a))))) (q (q (q (q (w 0xaac36987450efa 0x1adc20c87d88b13 0x91c43582510ab6 0x89438d87450b12) (w 0x73c62c80170eee 0x153429d85088b13 0x14ee3e98839121e 0x162662c82a70b11)) (q (w 0xf7420c89d30ee1 0x21ac128855b0d6e 0x16363a2877d0e36 0x5c3bb81fb0cd1) (w 0x31642c4817d0366 0x2dd424182b08b27 0x16240be82250b26 0x162600b877709da))) (q (q (w 0xa9c15581990da5 0x5c62c88a50ef6 0x162429984a50efa 0x151417284bc8b27) (w 0x12f62c9848f0b12 0x704466833d09d5 0x12f425b854105d2 0x89400b87770eae)) (q (w 0x5c3bb84ed0b12 0x162613b853a897b 0x16a40eb89831011 0x1dd40bb85890b9a) (w 0x2754381812f1396 0x894289871b0eae 0x129400b87770efa 0x9d41238c59097a)))) (q (q (q (w 0x1dec25e82c50582 0xdc478869a8b13 0x66433d86d30bee 0x12943be871b0a9a) (w 0x120c42940378e8a 0x144c2f8853b0eea 0x15a4362854c8333 0x1df45f388270566)) (q (w 0x21ac3a2877b094a 0xacc0d681988a77 0x1c6c29d80370ad2 0x1ddc3be822504ee) (w 0x1dec2528c59002e 0x2c2a01bc86b0e8a 0xdc0ccc17d09e2 0x5c3bb87570b12))) (q (q (w 0xada278c4bd18b2 0x192c2eb85f714de 0x8b404b8509041e 0x2c7204bc1770462) (w 0x6b442985ed08fe 0x5a2284c2a10566 0x17b424a82b7043a 0x25c2f0884d0ff2)) (q (w 0x9dc37587730a12 0xca45d8409782ee 0x6436986830a13 0x156c616858d1532) (w 0x1ddc2768c590eae 0x1254324882d002e 0x5dc0e784c308fe 0x91c12886b7055e)))))))) (q (q (q (q (q (q (w 0x129427888a5012e 0x1ddc11285130efa 0x25e62c871b002e 0x139c27583490399) (w 0x1d5c2a082e9035a 0x9bc18741cd89da 0x1254160864b048e 0x130c04b847f0e8a)) (q (w 0x129462c8225039a 0x5dc3bb84b7097a 0x5c27888a50e36 0x5c3bb87570332) (w 0x125204bc4bd18b2 0x214c0bb847f0f8e 0x22940fd87030372 0x25c0f184a50e36))) (q (q (w 0xda0ccc0170eee 0x25c00b8777040a 0x7ec0be40378332 0x5c3bb8097006e) (w 0x5c0fd8776806f 0x1dd42418650812f 0x5c10287768333 0x5c0cc8776839b)) (q (w 0x66604b8037044a 0x78c43e82951129 0x73462c81770e8a 0x25c381871b0332) (w 0x15744d78770840b 0x8b43bd8247010a 0x174441c882d1036 0x22540ea856f0b9a)))) (q (q (q (w 0x6640bb82050416 0x25c38181cd0e8a 0xdc3be871b03c6 0x1ddc2768a46810b) (w 0x5e0428037002e 0x11e201bc6990e29 0x271c3a54085923e 0xf7c1f28604812f)) (q (w 0x17b4338896c8333 0xe9428b8098839b 0xb1204cc61d078a 0x65431742058372) (w 0xfa4237419588d6 0xc3e2b18712855f 0x18ba1a4c65f0c71 0x247a1d2c46f0262))) (q (q (w 0x2fc448e437986f2 0x2ec20543e595ca 0x130e48f8916897b 0x300a275c1170c9d) (w 0x3f41438241048e 0x1b6c153874d0f42 0x24dc21044f18556 0x4ca278c1bb09e2)) (q (w 0x6bc27881830ec6 0x145e12184f18306 0x13d429dc1c103b5 0x1842bb80868a9b) (w 0x162627889d70ec6 0x17b43df880f0281 0x76c29d81e3056e 0x1d3428b84f1048e))))) (q (q (q (q (w 0x13c627a81b30b12 0xa3228bc7c30565 0x8e411b81a50a9a 0x13aa11cc23f09e2) (w 0x23ec14982390306 0x20a43a6423989e2 0x13d40ed81e303ee 0x2dc14a82390476)) (q (w 0x13c42a423989e2 0x13d4275c23b03c2 0x1d8c11c828d0522 0x1caa11cc1b309e2) (w 0x1892278c73d04a6 0xa9c609454d84d6 0x15dc5d281f7034a 0xf2c1d1838e834b))) (q (q (w 0x7ac08f45898792 0xd0e19e83428b1b 0x3da2c9c4430fe9 0x52c49d45bf8076) (w 0x178617188008bb3 0x7ac4be819b0c71 0x180619289ea8be3 0x1bcc0cd86150ccd)) (q (w 0x2742302c78f0eca 0x1f407a462584a2 0x684075407d81ee 0x3d6064828d01fa) (w 0x3f414a884f0281 0x3260f580c901ea 0x80c305804d064d 0xd6448c835b06c2)))) (q (q (q (w 0x7ac15b85ed112e 0x31c43186e281eb 0x7a404786a686c3 0x30b406c465183c6) (w 0x10c4444657880a 0x7045b9465f82fa 0x13c007802309a6 0xb9418e80f289a7)) (q (w 0x3ce1098bd70976 0x7ec5874667846e 0x8ec11b84d30cce 0x13d459641b18362) (w 0xf445e280b089a7 0x6423180d887a3 0x18f42af876e8ccf 0x18f610880130426))) (q (q (w 0x18f45c4823b0ca9 0x112c0e94671846e 0x1de45b38af483a7 0x1df2341c7970d7e) (w 0x165e3c4817f0b2e 0x33422f86830abe 0x1a0e109863d01aa 0x1e4c37b80010d85)) (q (w 0x42af87048003 0xbc1148421044a 0x2ca4258817d181a 0x19c422f8683091e) (w 0x354066823b0426 0x3ca000c63d0056 0x411b857909e6 0x1a32000c001138a)))))) (q (q (q (q (q (w 0x53c63a402f87d2 0xd1a112ca711426 0x2a6406c423b867a 0xa8c53a434787fe) (w 0x1d2c3cd86d90d3e 0x6360c687828843 0x23da0d8c1b10001 0x45c09981b10382)) (q (w 0x5f4000800f000e 0x6c61e78a008267 0x195a1e7c87b0001 0x269c15a463d93b6) (w 0x7ac3a946578e9a 0x6c42f346718f42 0xecc18e833f07a2 0x2dfc2ad8559068e))) (q (q (w 0x29f20d8c00f000e 0x73c0d880070cce 0x84c10880010266 0xec4626433f846e) (w 0xcfc003863d0ab6 0x409981cf0362 0xa1c1098211046e 0x22841ad4001879e)) (q (w 0x2bec3a341338286 0x2ed457887828363 0xcfe07e8988846f 0x6ac08b8cb314ad) (w 0x694109854a8357 0xd1e0d98676834b 0x6960d282a70f55 0x2f4a1d8c4250a55)))) (q (q (q (w 0x6941f943cf85b2 0x1e6c5c6889e87a3 0x23343be83250f42 0xbc44ac452b8ac2) (w 0x1cc407887390a97 0x724460852b0e6e 0x7dc0d285770582 0x2f940ca452b88c6)) (q (w 0x26ca0cac7370e62 0x158c24c854308fe 0x11ac31787bd05e2 0x179c46386ba8bcf) (w 0x179e2358639100a 0x179a31ec57718d5 0x5b4295823504d2 0xf440fb83e70c7a))) (q (q (w 0x14aa11ac463170a 0x65413484d702da 0x7dc11a872f01e2 0x19ba0cac1a508c6) (w 0x9c4ac806f0386 0x1294250850d05d6 0x18c440287d30aa2 0x9a41a6846b0c72)) (q (w 0x77c5b484d7048e 0x6541c48185116e 0x7dc1e8857708c6 0x7dc31e4195834a) (w 0x270c21f41df830a 0x2084029832309d2 0x1bc1c3803f128e 0x2284584403f8aee))))) (q (q (q (w 0x1af211acac30cde 0x1fa41b383531582 0xc9446682c1048e 0xe742978533046a) (w 0x1ac1db8013042a 0xd3420f803f0386 0x12e424282d90886 0x76c0c18301047a)) (q (w 0x118c0fb85770352 0x6941e8819503be 0x77e410806e807f 0xb1c16081530392) (w 0x60c01f82690603 0x7dc2bb81a903b6 0x9a44058300807f 0x6d4510426983ee))) (q (q (w 0xfc0fb85770352 0x136c1928234836b 0x118c01f83e704d2 0x6941e88195076e) (w 0x76c0c2823d0386 0xfe0fb85770352 0xf320cac8070c95 0x40c0ca88b905e2)) (q (w 0x1e1c36a87810f06 0x61411e803f0e66 0x15dc0d481db02da 0x6d40e181f7034a) (w 0x7dc2bb81a903ba 0x7f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121499123834839191),(2,14647012050793696149510),(11,14362787926),(12,123160269013145),(15,106115422748817),(20,1094477526137757831),(23,5608458770086332391440),(27,111230030706492458335535158),(30,9150621010532305518689),(31,74961665961860862768963681),(32,97309933486102),(33,106115153797167),(44,133605092581515),(45,1000285777286424603647468126230),(46,85837127731351193309552651),(47,55663714483390753588366102457114402833),(48,136354341593271),(49,102264245854289),(56,8486186877131357364311),(57,15101214925),(62,65288783350142316842197135),(63,828762947153240211),(65,105565599539264),(66,8302034751047253639328),(67,1071963376895615151),(68,62871485216815312027091079),(69,1292595222442278960),(70,931005871798895159290219675704),(75,886434588447054839993682411584),(76,15054083459546891345990),(79,65289816507427531120648328),(84,589327769908555775917138460806),(86,133605830647955),(87,133055068422323),(88,67708074123674889355853998),(89,9187564043224166654127),(95,11142657661719575658543),(97,1585329197751697425),(100,842270994436988975),(109,1004417075844710512),(111,1094496770007425226),(112,9150675054829426393177),(115,277330306866276256178634104866),(116,702640713217318993),(117,26391433527322),(118,6715299469142836846608),(119,1597626),(120,9150593984536695742522),(121,75264487744096777692176563),(122,34154737245556906815512610),(125,2029367053930761338902),(130,15089733922307694616582),(132,163425615864559321056148537350),(133,8965991421517195616390),(135,11806790008317904691256),(136,1982650),(143,35738087718959),(145,69521425950584441463292051),(147,12483428368),(149,1117026313419038930),(150,66800826302568819349110920),(151,1004408831453962393),(152,227056064061520),(153,4966629398),(154,133606166372522),(155,55012581810496695578968118),(156,13208337187767973240879),(157,252231819058167830),(158,396364600662245398),(174,968376736571383955),(180,23757471843),(181,1013431975439179921),(186,113643491624268673533354039),(190,1425454),(191,963853891463290969),(192,127005338419345),(197,93698687838172068329078806),(198,8855446079355061403737),(201,596759038619043557608443469994),(202,2940954),(204,123314123386405015691821122),(205,130869909619371662828232738),(207,106115422691473),(209,163831125205002),(210,1008928925031030967),(211,601696894284350887331099623488),(213,14966808715),(215,1080966725309087856),(216,8265006121920630620221),(223,133055806881931),(229,8744747586220979339412),(230,1020135438933372122259253633049),(232,1062946280492335165),(233,11142914389993918423082),(239,8707655932542257848454),(247,4464621029223607615505),(248,123616834470152191827386402),(250,1116992773347090489),(257,508942495779250218),(258,106115489947808),(260,1080990361923018823),(263,11289920815357093109778),(270,107295856132375647535620130),(272,1819518576525467666),(274,75263934305752916883120273),(277,12323424959116941590551),(283,131956428898385),(284,1080966727188471920),(285,133054934393002),(286,136355616964783),(295,8892344075502973329561),(306,7158178974346951868550),(307,297135834677153679077911314456),(316,508942495779250198),(317,126456320155719),(322,1116998272919207993),(327,67102836166825372690341910),(331,4464621029226292314160),(332,15975704609032015052847),(333,133053793386560),(334,7084252354570109820987),(335,9150548933144977547322),(338,1099011914909302966),(342,62128917250074),(343,1585320400987488281),(344,124259780763823),(348,8965959893569615552647),(350,9150422813660022513722),(351,8855473062466562695215),(353,999917878961954963),(361,122060287959235),(365,8855274904080005603375),(367,16107651184),(371,133056008208589),(377,455617246982699889450912440337),(378,1040449725516693654),(380,7896044216647773003834),(382,1094502268303753416),(383,8486502191235264069766),(386,1116978477548707933),(390,16241279035),(391,102266796138550),(392,8191327264458147504329),(394,133606300901577),(395,9187568551772603121808),(403,181424519471114),(409,1616854395612930118),(410,15235530955),(411,134702188167317),(415,102815746203675),(416,14966702233),(417,7564079388915934544008),(419,129757540212911),(420,1589806406549569565),(426,3247018815225808371782),(432,47834259308599),(438,1982523),(439,123157785501792),(441,1085491219483205826),(442,1013426478418247825),(443,7896044216649652117593),(444,1085491220087185602),(448,15168037003),(449,1008921229120831632),(454,1540294300318351379),(455,1522279351851835410),(463,7895909108658951888924),(464,188030850195478),(466,463924093839401040),(468,1292589721595535402),(469,123157785583712),(471,8486511180284925698087),(472,1099011914909606109),(475,1004388485320908886),(481,842273747377537171),(487,15973507242),(498,616561242917069819143093698710),(503,75264524574548275565707448),(505,16644522104),(508,13024437246213726330962),(510,1013429227600052418),(511,1121515618656944322),(512,977399330331181209),(517,391858252255805462),(520,72846082666534653650010265),(523,1012731670813146649329471389730),(528,69520318880206195565912086),(529,1035946124077326470),(532,864776896872423488),(537,62128917250070),(546,1288115265536188444),(547,133605160050823),(549,1080969473349263407),(554,122059347435603),(556,68010268680575800996765841),(557,75263934305757314929655965),(563,14362239062),(564,12483493912),(576,526966790027632680),(578,16242229475),(581,122601989398551),(582,133606166577322),(590,136905372786883),(591,8228076619823022727303),(596,106115422945456),(597,19193634875),(598,13282196222757367775272),(599,2434166482744992868098160277864488),(606,391858252255805465),(607,9150666055327894225062),(608,8966153550553824026798),(609,9187491976834975334594),(610,9187568543526802768066),(611,103366643605651),(612,79173159493713),(614,8892344075503443116185),(617,124258371461295),(624,36271648864101102483046434),(625,37480722248663320767037474),(629,4827693862928374670001550256201879),(632,9150449853946866901047),(637,15906332847),(639,1008906933858443360),(643,842269348726972551),(644,999920077314154653),(650,13208395741161340067878),(651,292766964886224918),(653,93696068076206599713513494),(659,106115422830749),(660,13623672858),(666,183624952004625),(669,1071960626908446886),(670,8560262142083443261511),(671,1094496769671291015),(673,1089993717652512882),(677,508963389251977303),(678,136902151168160),(682,75264672225071953102651566),(690,224308694499386),(696,1657452763560812561),(697,16175087803),(701,4612231005115496538168),(702,4827785482278861670450123736801302),(703,1747451634491129890),(704,282280554242613596177530372114),(705,14942159955973048975366),(706,15089733908562725388294),(707,1842027226665910306),(708,103375628089502813068115986),(709,1094477526137757862),(710,62126769528879),(711,3547439),(712,1035896089922428953),(713,995357646565859353),(714,3318025),(715,1035951073960067196),(716,3481873),(717,3514641),(718,3547409),(719,3449113),(720,37783396411920546150154262),(721,3416349),(722,68010268644552503817666713),(726,9150593972441799458873),(727,106115221545117),(728,106115422896285),(729,1787984031137464354),(730,133054665932987),(731,15973564593),(732,307043587818360484003345612858),(733,8228094636420488282251),(734,4888650041949021116283637539930272),(735,65289410679054060817121415),(736,10201489432),(737,3186987),(738,3219755),(741,1292580925569687590),(743,3481903),(745,4169432579003291918374),(746,842270998598467723),(747,3186995),(748,8302034753246343700633),(749,67707852753721205614714937),(750,8194885791725961331987755015806998),(751,1080966175620202523),(752,999917328266371207),(753,29058850871),(754,3547447),(756,16644980856),(757,124804368777350),(760,279804675603069025610187005986),(763,3547457),(764,3187043),(765,102264246001680),(766,3252585),(767,14647165200672710262850),(768,102816082141259),(769,14942313105852063088706),(770,40213650112156814018516253871794683951),(771,3187019),(774,136905372786896),(776,5369315354),(777,3514703),(779,3187027),(780,121503618965526),(781,3318099),(783,15033909344),(784,1121530462130938039),(786,35737819299865),(788,133606166454447),(789,3318105),(790,80273610948675),(794,2941263),(795,508942495779250214),(797,166583595704408),(801,999920077985243283),(802,75264561576132710787383496),(803,4464634531777360658457),(807,1080944184179867760),(808,515031418541203677887104163887),(809,1288077326143430681),(810,102816082608270),(811,11806997176648268120112),(813,1585333595798208599),(815,1008912431685460142),(816,999917328333758611),(817,1116972981198831736),(818,233653133828176),(820,8781686107067412504746),(821,1818670),(822,544983388030206007),(824,1080969472007086127),(825,11806425149669825175577),(826,102816284025002),(827,129757540114602),(828,1008923972597653593),(830,1504264404861640721),(831,16175087821),(832,1441187618846343197),(834,1585335794821365789),(835,3416445),(836,122060555894859),(837,133605092835482),(840,648586520424751151),(866,3088406),(867,4464634536726975152184),(872,4169450593402942357552),(881,19193847863),(893,2343063),(896,16107069552),(899,436896997980028953),(900,121510599155912),(901,16643981427),(903,133603750527158),(904,133603213631627),(980,133605160050886),(982,200119438647372),(983,864786795631353905),(984,1504264404458881094),(985,196819561537603),(986,196819561537571),(987,121510599205058),(988,9150233644884560453681),(989,999917878961627271),(990,3383655),(991,3383583),(992,2629919),(994,292766964819116057),(997,73450730057294605136232642),(998,2941215),(999,35737886392346),(1000,130873119857255742324539417),(1001,3449209),(1002,1445722007819452472),(1005,53332488175633),(1006,133606233923782),(1007,16175046861),(1008,3383599),(1009,508966138500882520),(1010,1121529913046376658),(1011,4464621029226963206169),(1012,4464634536726706651192),(1013,13872496542763753201752),(1014,8302034751047320739985),(1015,1292595222375227409),(1016,1974497),(1017,2941281),(1018,508960090381279257),(1019,116561857282242),(1020,3481959),(1022,1013416581739552922),(1023,3023183),(1025,252231818252861462),(1026,3547423),(1029,828762948495417479),(1032,1441214007528063023),(1033,157783073046566),(1034,8191327264457543311495),(1035,8191322754810400415879),(1036,8965991420966902775942),(1038,3514711),(1039,11807033199947460124720),(1040,129754184671371),(1041,11806997156850951454767),(1042,19193585689),(1043,2629654),(1044,35738154827798),(1046,3514721),(1047,8486322008206566809616),(1048,8855473083357954695207),(1049,3481935),(1050,166583595704412),(1051,30790016876566),(1052,3449143),(1053,157786428899408),(1054,72542633375177580191539238),(1055,80273610948732),(1056,864771402066083904),(1057,1008886590141939808),(1058,837749804301860922),(1059,463901551636111385),(1060,130853628944526),(1061,66524144779289),(1062,3383607),(1064,2398346976349900914710),(1067,3449175),(1068,2810143),(1069,1292581477405999126),(1070,3383639),(1071,3800277004654618165270),(1072,132507124760778),(1074,1292563332980850710),(1075,819735405792378934),(1076,1540287703248683030),(1078,1040432131183337622),(1079,9150593984536427307062),(1080,2892119),(1081,14315123807345938333762),(1082,589318098538910366929173995654),(1083,8486466144289054720050),(1084,15973753047),(1088,91812442529814),(1089,9187568552323835429075),(1090,111063225196698),(1091,999917878961684627),(1093,122060220686486),(1094,129755929600175),(1095,508942496047480849),(1096,12987597830950394536028),(1097,133606502359210),(1098,292766964349526054),(1099,3383631),(1100,184174707933264),(1101,123314123386405014953541657),(1102,1121524408642306150),(1105,121509458231453),(1108,123708011634841),(1109,48384350666774),(1110,1892577),(1111,1044962120432017583),(1112,1040432130981970062),(1113,85766269542459),(1114,15973761226),(1115,130857387450534),(1116,13208413754460270542886),(1117,35737886392342),(1119,26391433494550),(1121,1035930179346415643),(1122,842274297670213779),(1123,19193847833),(1124,3481969),(1125,8523395679932774531207),(1126,15973564605),(1127,96722588838731328396992572),(1128,1441187618644942865),(1129,122059347935315),(1130,122056126128203),(1131,968389932053258440),(1132,12885426235),(1133,193528878342224),(1134,1121528813870252208),(1135,1693488165703065656),(1136,292766964349526058),(1137,1071980968678867098),(1139,13872496542762075086873),(1140,13208332681418425950255),(1141,31435871654542306642878486),(1142,130857051578507),(1143,130857051480203),(1145,1508768004556062768),(1146,544965794837250073),(1148,130854568714382),(1150,1085498367650955313),(1151,14899765402),(1152,4612122915974116999197),(1153,157787502682186),(1154,1657454966879428688),(1155,1080959577744744497),(1156,26391433527318),(1157,16241590296),(1158,16645005533),(1159,3449191),(1160,1013431426757615810),(1161,999917328870465671),(1162,8191349782456284315798),(1163,1121520017039089872),(1165,1121520016837673154),(1166,1121529363693240532),(1167,123709890822338),(1168,13872496542762007986201),(1169,1013431975908999325),(1170,136903694032953),(1171,9187577558973267247304),(1172,122059885076619),(1173,1044957173837734071),(1174,684627416971264024),(1175,2250768520160596934678),(1176,157786428866640),(1177,1094477526070509718),(1178,1013431976446238880),(1179,1094477526070542490),(1180,106115422830746),(1181,1013431976714641568),(1182,1094477525197996179),(1183,4169450602750603173935),(1184,1094496769738989718),(1185,1585320401323089945),(1186,999917328870744214),(1188,396364601467551766),(1189,1121515618656936130),(1190,133055806062704),(1191,122059885224090),(1192,157236001456153),(1193,1094498968359362743),(1194,8302034753246612430993),(1195,134156727935186),(1196,62128917250118),(1197,1441220604597829661),(1198,1071983720075436198),(1199,11806479219254303776797),(1200,1360149213027319825),(1201,1585333595798167632),(1202,53332153016342),(1203,842274297670353043),(1204,1013429226861772953),(1205,6899906540717217079435),(1207,53332220182554),(1208,53332219740177),(1209,157234122432534),(1210,436896997308579865),(1211,1589819052812451862),(1212,4464634540575601393744),(1213,13577312604388260847663),(1214,193521630584924),(1215,12212194982943049449538),(1216,1094477526070108243),(1217,2343067),(1218,8265145753304180457519),(1219,436897547735875654),(1220,102815746965565),(1221,1950157048700657686),(1222,391843957598208026),(1223,4169450602748791193647),(1224,69521425955105635693035714),(1225,1094477526070411403),(1226,2809878),(1227,48384350765078),(1228,436897547735482390),(1229,4169450606599229489222),(1230,1657386792527921249),(1231,396364600662482970),(1232,193522167455817),(1233,873796744135131270),(1234,166037933129766),(1236,999917878962176135),(1237,2744342),(1238,109413756493959),(1240,23018946630),(1241,136355751149746),(1242,1035929081647349934),(1243,9187564047073665368209),(1244,47832514355250),(1245,1540287703315832914),(1246,157236001693722),(1247,4966629402),(1248,183625354764368),(1250,1974494),(1251,13208413754460270772294),(1252,999920069394350135),(1253,16175128798),(1254,1892574),(1255,96722330575308749361905720),(1257,1585335794821431325),(1258,1085474175442182319),(1260,1612413468148555846),(1262,1504258906900848657),(1263,1540297598853333017),(1264,1121529364230226104),(1265,122060556353741),(1266,12886425664),(1267,1504264404861722711),(1268,1117026313418997970),(1270,13209463093723271061574),(1271,124259780747418),(1272,53332488618058),(1273,53332488568849),(1274,1121530461929537689),(1276,116009685147786),(1281,36271648796553706417479720),(1283,3837386676579334479910),(1284,106114617417881),(1285,1292595222710714416),(1288,8892344075504718160017),(1291,3547158),(1292,62127373238289),(1293,8523395679382683443335),(1294,9187573055923462873301),(1297,999917878962077719),(1299,292766964282376209),(1300,71938244396500788295458962),(1301,66526292623385),(1303,102816284008602),(1304,1121502422705299632),(1306,12987624806370683658327),(1307,710650429112027053534472577049),(1311,123709823844512),(1317,102265051635847),(1318,8929066404872709161106),(1319,102266796220470),(1320,1085473625686147217),(1321,1085498367919333552),(1325,133606502359242),(1328,4464548965583463874585),(1329,133606636576970),(1331,1949911),(1334,1441220608355999797),(1336,1013431425616593053),(1337,8781695141208057626798),(1338,292766964282212369),(1339,1094492920508293259),(1343,122105197422654854925770786),(1345,53332220182550),(1347,16309346506),(1348,122060556288083),(1349,1441220608087564344),(1351,1974487),(1353,12953542810),(1354,75264524673627466696622225),(1355,130857051988170),(1356,1121515617918664857),(1357,1121502421899804825),(1359,1892567),(1362,1089974476467519658),(1364,133056746307754),(1369,133605830877331),(1370,157233853972505),(1371,1094478076094898330),(1372,103366643802266),(1373,133606166700245),(1374,16174669966),(1375,122060556288147),(1376,48384350666777),(1377,62128917250122),(1378,73450582312183234219262006),(1380,226505905635416),(1383,1117025214578606255),(1386,8966135548799832473746),(1388,133605831139506),(1389,8966135551548611543186),(1390,1040432681274695830),(1391,64684099083895969310842941),(1392,1360143716006101039),(1394,1049460773398061206),(1395,1017935575335125146),(1396,1071983720074961031),(1397,9187564047075276095689),(1398,62127104802833),(1399,1657386792259026961),(1400,1008885488952279121),(1401,19949416039627408573284358),(1402,56630755123225),(1404,122060555919499),(1406,15101173914),(1407,12323506031598896865354),(1408,463919145969926218),(1409,183626025934922),(1411,183625354764362),(1414,824256600088977543),(1415,1085464278964977830),(1416,12550815898),(1417,8781690634858845749382),(1418,1094505566838505638),(1419,1035945574924869696),(1420,1094505566905884838),(1421,1080969470195408960),(1423,130853629116558),(1424,1071959527396688014),(1425,193521630584920),(1426,73450730043779953600913542),(1427,193520556769297),(1428,127558852591782),(1431,67103352950441142543122578),(1432,8781690634856295686279),(1435,16175087791),(1437,111225640025577860217970735),(1439,72846082666534655126831298),(1441,999920077649698973),(1442,133606166700233),(1443,8892398124748299206850),(1445,1121502422638190768),(1446,1121502422369714342),(1447,9150422813659485626426),(1448,9150548930945954291766),(1451,1008923974476701785),(1452,1117015867252736089),(1453,1121502422637977753),(1454,134704335896755),(1458,70428415494743934782554306),(1459,8929233021562488823895),(1461,1818799),(1462,9150449805020680085568),(1463,9187478466036227449016),(1466,15503966383),(1469,1080963972637270070),(1470,1013416579524960410),(1475,126452159406151),(1476,101167351849095),(1477,1044962119425318983),(1478,1117019159747502185),(1479,1360143716006092842),(1480,9150675058121249792105),(1482,819740354534367366),(1483,132502963740838),(1484,123709823729818),(1488,1117026313418793143),(1489,103366643826731),(1490,106115422945455),(1491,1089950282312196177),(1493,873801694353686703),(1495,15089733908563463725062),(1496,999920077112828061),(1497,106115422945440),(1500,1094478076094898346),(1501,3800421136335905357871),(1502,102815746203699),(1505,136903225057464),(1508,124258371362986),(1509,130857051758762),(1511,1040432681274720431),(1512,1022438075786420378),(1514,71938244446040934288015515),(1521,117657945169943),(1522,963872585039691799),(1523,117659959230487),(1524,8486186851289478258711),(1525,183632468435031),(1526,463901001410535446),(1527,9150620988537844391975),(1528,133605092442262),(1529,133605092892873),(1530,62128917282838),(1532,1396163716999208998),(1534,133603280773303),(1538,1441214007528095791),(1540,968380582781444234),(1543,292764765258956817),(1546,16644989123),(1547,1099011913835569335),(1548,122408351372412926619615298),(1550,123315045737123898500644930),(1552,15089981642828732096546),(1553,11843372707403870634032),(1560,132507124736170),(1562,1657386792259166225),(1563,53332488683542),(1564,16175055023),(1566,35738087718941),(1567,35738154827802),(1571,1292568831210217497),(1573,19193618461),(1574,123709823795354),(1575,8302034753245873905809),(1580,14362820694),(1583,132506990543024),(1585,1121530462734917785),(1588,130857723052207),(1591,1612380482799722566),(1593,1121523314298642585),(1598,23690141751),(1600,1441218405574606903),(1603,1288135058758754368),(1605,309521583406453126157295878199),(1606,12550750365),(1607,98412129615927),(1613,4612077867332855586845),(1621,25841342136342),(1622,94011398602774),(1624,133603213631642),(1627,873801142450143366),(1630,1532061),(1631,130855642677418),(1635,13208332681419566800943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c04083831199 0x2060e4857714a6 0x6320dacaff076d 0x6d4235846d06ce) (w 0x2334037832502a6 0x20cc040882108c6 0x16bc3df862f0b56 0x9ac0e4849f058e)) (q (w 0x6ec0ed818511f2 0xfc0fb85771462 0x1cfc62586e08103 0x2f940a981de836b) (w 0xb1c2b0814308c6 0x23e40da81c903ee 0x28c424f85af0aee 0x2040fb81a504d6))) (q (q (w 0xfe0d2861f007e 0x1e6a040c1a50c3d 0x2020d2c7370ac2 0x20601f817d0086) (w 0x13820e1c36b06b1 0x10642ae41df8612 0x2ba458f423584da 0x9a60c284f71626)) (q (w 0xfa4180c0bd0791 0x9ac07989b48613 0xd361358ba481e7 0x24ca1a9c0010485) (w 0xae2016c02d0056 0xe2c4a442b9804a 0x17ac16b89528707 0x2a642df43878026)))) (q (q (q (w 0xa245ea438984da 0xd4e1a9823e876f 0x14521e6c2f11391 0x5021e8c7eb094e) (w 0x36220fc1f31416 0x225206cc39d072e 0x6224fc17d120e 0xb0a25cc45f179e)) (q (w 0x118c06f42c388c6 0x135e2798b1881bf 0x108a26dc4630c85 0x13b461844238012) (w 0x1456276886089c3 0x2ca27dc4fb068d 0xb4c4c840b3893a 0xb4e1698b64893b))) (q (q (w 0x39a054c4f50151 0xa2c27540e78912 0x64e277819289d7 0xe22277c4b50aa9) (w 0xdac20f438985ba 0x14ae27a88e2883f 0xf922aac4610f95 0x13d40ee43e58812)) (q (w 0x151c01e45af8366 0x48e06981228b7f 0x14aa1c4c0cd0711 0x15dc1f2452b8366) (w 0x179e203844687cb 0x111a31ec1e9187d 0x12042a74643881a 0xbc41b04481878e))))) (q (q (q (q (w 0x19be1f386c68ccf 0x2d22eac1170ba9 0x240c0a141298252 0x1a660f188808d07) (w 0x1b1a34dc0c710d1 0x20403046eb84b2 0x1c0c22f80608e07 0x246a2a6c54d00c3)) (q (w 0x2d742b080730ede 0x73c25d89b50ab2 0x19ac030841504d6 0x12ea238c54d08e2) (w 0x184135855d0632 0x7b41b582f28e07 0x2dac2b0817d0d4e 0x12940ac806104d6))) (q (q (w 0x1534030826b0aba 0x13ba179c45f08e2 0x1c0c5ae84c316d6 0x101449582d30c42) (w 0x50a169c06108c2 0xb4c5f287310fde 0xbcc39786950e6e 0xb7c2a681591152)) (q (w 0x2d2c03042d3915a 0x1841a680f285e7 0x2daa079c8ad05a6 0x13fc5a6403f807e) (w 0x5f4021878900c2 0x3cc32f42d381e6 0x78c17983aa869b 0xd3412080b7117e)))) (q (q (q (w 0x10c3c482d302da 0x3cc030826b02fa 0x271401fc0f3007e 0xbc409940438102) (w 0xfc3f8804280c3 0x1ef413d8492807f 0x2061f489868087 0x1cf2079cbcb03b9)) (q (w 0x19a2135c6af04c6 0x85c29842d38352 0x3403742f38736 0x24456a434d8012) (w 0xeae27887128737 0x1c8c3a682530f3d 0x130e1da854488e3 0x13be1ab8b0315e1))) (q (q (w 0x1cfa278c2590fcd 0x13fe45986cb0546 0x15361ac86351171 0x1c1a310c0c70e41) (w 0x31c219463586ce 0x1c0e2c6817c8cbf 0x1ca2382c2470ab9 0xb744db471b949e)) (q (w 0xba2398c4ed05ca 0x1dce08885410fbe 0x1b0a3d5c3971229 0x11ac11b814706ee) (w 0xdde62c846d1286 0x18bc42e80bb0791 0x110c1f489430f7b 0x12d418a8c5904f6)))))) (q (q (q (q (q (w 0xe6a3e1c4690222 0x144c1e585890716 0xccc4ec439b8222 0xe6e30d86030736) (w 0x185c2c4809b1379 0x192c199880510e6 0xe6c31f81690926 0x44428987350e72)) (q (w 0xcce1e5871b0606 0x124c325880512e5 0x1b841cd863f02d2 0xccc2b087930f42) (w 0x144c1d083c907c6 0x1c6c05e83030222 0x10ac298433398b2 0x13d411788b50416))) (q (q (w 0x19042c3817d0496 0x121c0b4817302ee 0x1ed4249849708fe 0x189c31185e50ff2) (w 0x144c38d80bd0666 0x114c62c89c50222 0x88c09286cc8667 0x168c2cf80e304b6)) (q (w 0x1dc2d385a90066 0x26c049815b0286 0x161c2ca861b0b12 0x5c40bc863f0c82) (w 0x124c24b848702d2 0xc0c08885130f6a 0xce1e5803f08d2 0x26540198a170c95)))) (q (q (q (w 0x316413d81a5094a 0xc7423e84b5062a 0x4445b5817d0632 0x187c22983330176) (w 0x129422184690f86 0xc5462c827b034a 0x1a52019c111096a 0x74c0a081c30506)) (q (w 0x163c40286130cae 0x112c32586490bee 0xf241d183fa80ef 0x3dc05b89950796) (w 0x2acc31f80b50c56 0x1dc249847f02d2 0x151c232845302d6 0xc0c17289c50a26))) (q (q (w 0x694190831d094a 0x12d418a8c5904f6 0x5f401f803301ba 0x1a5a03bc11116d6) (w 0x18e42ce819b00f6 0x24e11b844b08da 0x6e4009832b09b1 0x3e404780cd038a)) (q (w 0xd4049814700ce 0x5e4559863f0b2a 0x11fc243816902e2 0x1ecc3da8493092e) (w 0x37418182dd0a26 0x1bec07c4035807e 0x1924402882d06ee 0x117430f80350c96))))) (q (q (q (q (w 0x110c5b5817d00ee 0x129417282e3138a 0x9ec0d28321063a 0x12d418a8c590632) (w 0xf2a019c0330222 0x1cd42c0403591a6 0x594141809b043e 0x75c0a282330796)) (q (w 0x163c40285e5103a 0x281c3258649032e 0x31c0bb88eb092e 0x1e4c2b0873480ef) (w 0x1c6c03b866a8127 0x69462c827b0066 0x144c25284b5062a 0x124c0d240338222))) (q (q (w 0x1ea203bc47f0906 0x1f7413d8c590812 0x29da04dc11105d6 0x1ef462c40e38656) (w 0x106c204846b08d2 0x110c30f855d07ba 0x157207bc0330136 0xb8c01980f71236)) (q (w 0x20140da403385ba 0x158416f897d0c72 0x110c2b0876f1146 0x3de30f89c50066) (w 0x2dc07e8bf118b1 0x1c6c5fa81410dc6 0x18e44028111007e 0x19aa092c61f12fa)))) (q (q (q (w 0x24c092872b0be2 0x24e30f872d0dce 0x271422180f705be 0xee44ab892681ef) (w 0x44422e83950766 0x3bc48f88a3138a 0x8b413f81d6824b 0x2dac38d817d02ee)) (q (w 0x17943408753007e 0x25f431c85f70b1e 0x296c0d282470ac2 0x3dc09283290696) (w 0x228c48f86e10c3e 0x271416f84430222 0xaca07bc56101de 0x20142fb82470956))) (q (q (w 0x11a2092c97d0c72 0xfc137871b0fea 0x158416f81250ea6 0xcc4e284430c3e) (w 0x56e456812581ee 0xbac13d87a918b1 0x11a427f87c482f3 0x1a9c3f6816b0ea6)) (q (w 0x271416f810315da 0x5e42b084530dc2 0x3dc092841502b6 0x1c0c3a940f78222) (w 0x3dc38d803f16d6 0x3de2b089c505be 0x50c62c80b70f55 0x9b45f241258dc6))))))) (q (q (q (q (q (q (w 0x24a0adcbf10e36 0x3dc4e282df0886 0x3f405b815a8127 0x4440a08143024a) (w 0x3bc48f84510066 0x26a092c0f70126 0xb6c0e18aef094a 0x2dac3f6817d0d2a)) (q (w 0x20cc2f6895b0e56 0x4942d587bf1192 0x246c39f89c505be 0x91c22986cb08a2) (w 0x3bc049891f0066 0x314084403381ee 0x18e440281430182 0x27cc1b4804b08da))) (q (q (w 0x12c08440938fb6 0x50c1ab80c1018a 0x18bc40288970282 0x1ce41b3846d0c72) (w 0x46c04986950e62 0x187c17182e508ba 0x3164373872d08be 0x24e221803308c6)) (q (w 0x31a207bc9771285 0xecc05882e90696 0x24c21384630aee 0x426019845f0e5e) (w 0x9042ad85251169 0x31c5f2871b04da 0x118c62c8577016e 0x1fcc4be411b8222)))) (q (q (q (w 0x129439c88b500ee 0x4442ad855d0ee6 0x24c21385770886 0xcc22f861f0e5e) (w 0x16dc33440938212 0x15dc00c826d0352 0xbe407b412588be 0x49207bcc5908d2)) (q (w 0x110c04980f714c6 0x187c08884630aee 0x109c084811b08be 0x298c13d40938066) (w 0x31642bb84270126 0x24e088803308c6 0x1e8207bc3670e71 0x1c1c26483670e62))) (q (q (w 0x24c2b08469083a 0x255c13d845f0c3e 0x4442318c59084a 0x2b22084c3b30066) (w 0x156425280438086 0x110c1ee8109024a 0x187c213846318b2 0x6941d8847f08be)) (q (w 0xcc212811112ae 0x12940bf80428213 0x4242ad8557024a 0xec44ab847f034a) (w 0x4442318c590886 0x109c21280930ac2 0x10e019845f0c3e 0x9ec45184b50fb9))))) (q (q (q (q (w 0x25cc1e486e105d6 0x18e4317880510ba 0x11a40bf80bb08d6 0x4442318c590886) (w 0x187c049856101de 0x1dca049c03308be 0x42602180ef096e 0x1dc324861306b1)) (q (w 0x42416f88b506ce 0x9ec092855d094a 0x118c62c857714c6 0xcc22f861f084e) (w 0x692084c0930222 0x1dcc17e82df0a96 0x42420d83dd0aa6 0x117c30f80430126))) (q (q (w 0xcc2318c5901de 0xfe423740338222 0x1a403281188087 0x187c021835d06a2) (w 0x2afc2748111150e 0xcc21e84390716 0x103462c83dd0652 0x10e0778a990832)) (q (w 0x15dc05881a9197d 0x104c20d840d0086 0x3bc54c83290832 0x12ec03b867e8087) (w 0x9ec25e4065894a 0x2bf407e804308d2 0x3bc48d80730716 0x13cc2418a9680d3)))) (q (q (q (w 0x44448d832900d2 0xf74560406981de 0x107455d827b08d2 0x44402183bf00d2) (w 0x24e57a81a480d3 0x10c23483dd15e9 0x4440348b45034a 0x31644a580de8087)) (q (w 0x3bc01981110086 0x2942f585308087 0xcac1eb843b1346 0x118c06f83971352) (w 0xec09480f880d3 0x20604084688077 0x202058c32506b5 0xea040c61f064a))) (q (q (w 0xee1c480cd04da 0xd9c093873105bd 0x187c04080f986d2 0x3bc021806918b2) (w 0x2542040c1110066 0x31640588615100a 0xcc077804300d2 0x42623480fd0222)) (q (w 0x316413d84b50135 0xcc077804300d2 0xec084809b8222 0x1f9456a82e90026) (w 0x4440778043066a 0xcc21d832b0652 0x42419a80ac8213 0x42608880330876)))))) (q (q (q (q (q (w 0x183c42b80bb0795 0x10c0348c590162 0xba404d838b0066 0x3bc0888109072a) (w 0x31ba08cc4690652 0x157412181a5094a 0x46e021826d18e6 0x46c094c0c70e35)) (q (w 0x215c48783cb016e 0x26c08c80b10c1e 0x4241c5839505d2 0x3bc021806918b2) (w 0x2c619481110066 0x1a462c80c70265 0x26c192803301de 0x202084c0430222))) (q (q (w 0x1574084871b04da 0x26c058845f0086 0x640d486768103 0x1374487846900ee) (w 0xd9c4cd860f0e0e 0x129425b82df0f62 0x1a462c809b0102 0x44401980ef0086)) (q (w 0x2c422f861f064a 0x2ec1f483c880ef 0x9b43248469103a 0x5e425282190926) (w 0x156c2ab80a1034a 0xef423f84830a5e 0x1dc17487e50a82 0x2c422f84310c3e)))) (q (q (q (w 0x10c0348c590652 0x1de088803301de 0x12c41ca806505d1 0x188c16f843f0ff2) (w 0x25d41e4836701fa 0xfa403b80bb0e0e 0x3bc021806918b2 0x11a430f81110066)) (q (w 0x12dc31a82de80cb 0x1a462c861f00ca 0x44401980ef0086 0x1584370406588d2) (w 0x3e438340818d96 0x3bc021806918b2 0xba204dc1110066 0x142c2ab84e50a82))) (q (q (w 0xd741b382df09da 0x1c1c02180ef0222 0x316430f80650136 0xcc077804300d2) (w 0x49a032c4690222 0x2cfc1ba82df15da 0x2e6421c80fd072a 0x10c032845f08ee)) (q (w 0x1dc088803301de 0x26e543817880cb 0x444021806500ee 0x444021809a80cb) (w 0x2a1c088409b80ee 0x31c20540a180ee 0xec07cc71b0163 0x10c0348c5905c6))))) (q (q (q (q (w 0x2afc04d806501de 0xe541c5843d01fa 0x44401980770872 0x3e613680f88077) (w 0x13b401d84bb0aba 0x3bc021806918b2 0x10f407e809b00ca 0xcc03b84390716)) (q (w 0x1dc45a80a10222 0x148c021855a8077 0x44401980770872 0x316401d80f981f2) (w 0x444077804300d2 0x10f407e809b00ca 0xcc03b84390716 0x1dc55f80ef0026))) (q (q (w 0x9b4121403b8066 0x2c4205871b016e 0x1a462c8bc9031e 0x19408880ef0086) (w 0x10e41c580fd0136 0xec02a80070142 0x3e403b8033087a 0x3bc021806918b2)) (q (w 0x3f404d80650222 0xcc21e84390716 0x1fc334403b80ee 0x10fc0d485b71452) (w 0x120c092855b0a46 0x15dc22f8019116a 0x10c03b80650076 0xce019811101de)))) (q (q (q (w 0xf1c1e282f10c41 0x11bc1b18c1c8077 0x111c62c404388d6 0x2daa02ac3dd07ce) (w 0x44c5be406588be 0x116c1bd822480ef 0x26e0f68bba80ff 0x70c25280310a79)) (q (w 0x16644198c3500f6 0xc60f9836b1192 0x73203dc3ed15e9 0x8244cf40a187da) (w 0x71c0de8bb88163 0x42661182b681f3 0x1434287819309a9 0x312c39e41198aee))) (q (q (w 0x118c592411b8dbe 0x6cc1e741258012 0xa420adc4f5021e 0x146c1e34179840a) (w 0x16a0c7c85d109a 0x1e202dcc190ade 0x166c41680c3023a 0x19942d5411d86e2)) (q (w 0x2c520c9c14306d2 0xc0d141b589e6 0x6f62bf85810b86 0x27041ee87a90e89) (w 0x5042d5883312de 0x74e231853e839b 0x2c6c58383250a29 0x16ac41981cd06ba)))))))) (q (q (q (q (q (q (q (w 0x74c3a587450282 0x7360128027036a 0x66419389b11375 0xcc5b641998c16) (w 0x270430788571376 0x414083819906be 0xd8438a89330e56 0x41637487410e92)) (q (w 0x18bc0a183c108d5 0xd6c30a8897100a 0x110421d83250886 0x141c34b41078716) (w 0x1ac40c980330032 0xf9c1f483c10ea2 0xda41d2419988ca 0x1ac400c806d0d2e))) (q (q (w 0x41408381991582 0x5423281cd01fa 0x2c5c3a587450046 0x9401381b503a6) (w 0x201415c8c86820b 0xd6c2b086150e56 0x1d1422083250ea6 0x41e3a3845f03a6)) (q (w 0xd8438a893313c9 0x24cc2298a4a8333 0x267c19287150872 0xe2c08380fd137e) (w 0x1d1401280230332 0x7363a3845f03a6 0x21cc25285f913d9 0xcbc183891f0646)))) (q (q (q (w 0xc944e0843906ba 0x16ac4df890f1066 0x41c0a180fd0b52 0x144c1c583c10746) (w 0x743a087490e86 0x1d1c22f874b0e8a 0x2c5c08281cd07ba 0x9401381b503a6)) (q (w 0x1d140118b170332 0x9401381b503a6 0x13c0868840803b 0x41e40c8a2e820b) (w 0x743a180750106 0x1104029810d8ea6 0xca0ccc01d020a 0xd8438a803d1326))) (q (q (w 0x123c1df801d162e 0x210457c84530e8e 0x4140cc838b073a 0xcbc4e0403d803a) (w 0x26fc2d583271066 0x161430581031896 0x40c20580c1018a 0x30636686e90e82)) (q (w 0x1c52082c16b123d 0x1cac49b819986c2 0x11041c58b170182 0xefc022805100a6) (w 0xf6086803d091e 0x13c420811513c9 0xf600e803d008b 0x41a022c01d0089))))) (q (q (q (q (w 0x1ac434b801900d6 0x18bc4e0894306d2 0x1d0c2d587bf1066 0x1c52028c747003a) (w 0x142060c6e31962 0x1cac0608753089a 0x1d1c366804511b2 0x42a01ec03d08be)) (q (w 0x743a1872b0556 0x279201ec03d11b2 0x21041ce8531042e 0x1d2c279848311de) (w 0x279201ec01d007a 0x1a2c0298075020e 0x1d0c01e8745008a 0x17f4256401d803a))) (q (q (w 0x17419385050c12 0x5bc26f85a31192 0x17bc2f9805f06ae 0xa8c4af88950da2) (w 0xdd43cd83030d3e 0x1e2c1ae844f123e 0x110c39086ef0ebe 0x299a01ec54703d6)) (q (w 0x1dd405b80fd07ca 0x1aec46381430282 0x1efc018869f02aa 0x11f44af85ed0be6) (w 0x246c36c879b08be 0x231c3ba40458ebe 0x17b435d8bf30f7e 0xc644af8235123a)))) (q (q (q (w 0x1e6c2278045007a 0x114448d84530db2 0x2baa01ec75f123e 0x1a1c2ba84ed09ba) (w 0x91c29982b30bde 0xde425b855d0aae 0x246c151803d0f2a 0x114448f879b0db2)) (q (w 0xf6221875f08a6 0x11655d8b4505d1 0x1b62028c1e90335 0xf1202ec79b0546) (w 0x78c0e8405f87ce 0x204203ac2b70566 0x30613183ed0faa 0x13fa085cb570c8d))) (q (q (w 0x26a2086c2950522 0x61c25f412b8256 0x18e42fb8a8a839b 0x85e188849c83a3) (w 0x2bba038c0710f01 0x186c1c742198ffe 0x1de2110c09d0442 0x8b60638225951e)) (q (w 0x274a11ac0ab1525 0x4742e842ab87ce 0x3ae0f6896101d6 0x86a08ec9cd0f2d) (w 0x174a10dc03f046a 0x1e5c5c881ed02ee 0x13b44e6879d174e 0x15e4351803f0e4a)))))) (q (q (q (q (q (w 0x8d6386819f0682 0xae611a826f1765 0x22fa172c0c70ef1 0xfc3928177045a) (w 0xa9c16081e3023a 0x9bc38682b9025e 0x2e8c075412f846a 0x1e14153812f0f3a)) (q (w 0x1b7435182b902ae 0x1c3411a8b5b033e 0x87c0de40eb8436 0x32ac119823103ce) (w 0x20e43c786f3117e 0x10ca097c1430b52 0x117c3bc878516ce 0x1c9405c89cd08c6))) (q (q (w 0x5dc3cb86bf007e 0xfc39280b9025e 0x1e7407586bf04ee 0x2d9c112412f8e1a) (w 0x1de440288c6833f 0x6f62358a8f0c72 0x67c0de844d0f49 0x3ac09786bf0f0a)) (q (w 0x14445a38796833f 0x32ac0f1817718be 0x68427680b91212 0x1c9438682a7051a) (w 0x3ac35f821b007e 0x113c3b3812f06f2 0x6f629c822081d7 0x3ac11283cd0239)))) (q (q (q (w 0x4bc01f872508be 0x16c40cf86dc81d7 0x3ae08880eb0436 0x117c266891f0821) (w 0x4be2bd87a4823b 0x1b1c53085690f49 0x1afc13183f7025e 0x1de2097c0eb0e9e)) (q (w 0x67e2768a67118e 0x15b40f3c5870ac9 0x301412f825b127e 0x67c3ce821b9022) (w 0x11ac31c85f7100a 0x1d3c386878f0de6 0x67e019827701d6 0x1c343c786f30435))) (q (q (w 0x17dc4a680eb0e9e 0x224210dc03304ee 0x118c10d8639138a 0x11940cf8b670ef2) (w 0x67e09787a30d7e 0x7ac221856f0c09 0x86e38680eb0e9e 0x86c4c7856b03cd)) (q (w 0x1e3c379825f04b6 0x3ac3a7803304ee 0x1e920f3c3670e1a 0x3ac3a781eb0212) (w 0x22fa10dc3670e1a 0x118c0b687790176 0x86c12381e706a6 0x3ac3a7870d03d6))))) (q (q (q (q (w 0x10446e41e78066 0x11bc594835d02da 0x1e5c31782eb0962 0x231c57a87bf1582) (w 0x299c3bc83e90176 0x1c340f3879d09da 0x259402d87a48083 0x1bcc231877917ce)) (q (w 0x1c94386878f0eca 0x3ac3a786bf0082 0x4bc3d1819f138a 0xfc41fa85b880b7) (w 0x25ec59181090672 0x7ac3c7876506ce 0x20b438680eb0e9e 0x19cc2f985f51192))) (q (q (w 0x1c94128805b0f3a 0x67c01982770082 0x1afc386812f0f46 0x1e12020c0eb0e9e) (w 0x11ea02dc0410fe2 0x2bf41fe41098b7a 0x1de417580fd1446 0x231c0a180f50282)) (q (w 0x117c3b387650de6 0x1e7440885ed0f7e 0x1043c2870d00b6 0x16e075874f0d7e) (w 0x117c4e689c513c1 0x1e8c0208785048e 0x1d3c35f805b04c6 0x101c173404181d6)))) (q (q (q (w 0x404579405b92d2 0x225400dc01b012a 0xa8c41488e10c7a 0x1a8c0f48c3d0f4a) (w 0x47412781550dba 0x1c343b387650de6 0x117c02080eb0e9e 0x18f400d849e81eb)) (q (w 0x1f840f589611052 0x6e4af82a30bda 0x114c0b586dd0d46 0x1d9c3b286f3123e) (w 0x3d43ce845f0082 0x1e9438680eb0e9e 0x6c36e412f86da 0x313c23c86a30296))) (q (q (w 0x1bcc3d2836d025e 0x10402d845f0eca 0x1d3c07a879d0ece 0x181200dc70d01d6) (w 0xd9c2f88443089a 0x1e143c787650de6 0x7ac020801b0032 0x16e38680eb0e9e)) (q (w 0x185422186891605 0x444089819b0be2 0x1d94379805b0dba 0x6c00c87850f1e) (w 0x3ac3a781eb0082 0xf9c1e4405b8e1a 0x110c4f840eb85e2 0x3d6220843b064a))))))) (q (q (q (q (q (q (w 0xc9431788db0871 0x3f40a086110f7e 0x644e2412f81ea 0x16c3ce80410036) (w 0xc2c2a484ae8037 0x9641184041833a 0x5ae1f6830080b7 0xca0cec26d0481)) (q (w 0xb94392419f84ee 0x79e00d854308c6 0x6cc10dc30d0e75 0x2c0c3ce421f8036) (w 0x7040e483250232 0x13ec5528485119a 0x16ac41985770036 0x6c2a181e7027e))) (q (q (w 0x86c10f845f0f0a 0xc9c1ef897e8437 0x11b423780470676 0x20cc317807906ae) (w 0x50c2d587bf0b32 0x2ae4088404786d2 0x464341879c80f3 0x79c4668669064a)) (q (w 0x70422f87850a86 0x6c2bb81c90376 0x3f403c801a8233 0x72a03cc1190436) (w 0x6142df41198776 0x1e45b541bb8306 0x55c2d2401b8036 0x6140fd81da80f3)))) (q (q (q (w 0x19d40ed41cb89ee 0x23ca0f3c4f7030a 0xdac5948357094a 0x21d41928697004e) (w 0x19540e085b703f2 0x1d0c27b81db03c6 0x6cc0e5874d030a 0x25ac0094027807e)) (q (w 0x8440138add1712 0xfc0c286550e86 0x76a013c1b303ce 0x14c27b81850b6e) (w 0x72e01f88411162 0x72c00681f900dd 0x13dc0c288b103b6 0x6d414d41cb8352))) (q (q (w 0xfc43681cb0056 0x69a015c027030a 0x61401f81db1662 0x6e409a41a789ee) (w 0xa6c0158483034e 0x9e01f86fd004e 0x2102015c2190385 0x4d601f80d501a6)) (q (w 0x242c35a84030aa9 0x69c23089cc834f 0x6e62768878834f 0x11dc59f8393042d) (w 0x2fcc48f41cb88c2 0x13d45ea810683cf 0x5f40f181b31252 0x1efc2f68c05056a))))) (q (q (q (q (w 0xe5c4a080b7027e 0x69c23086b5088e 0x11a435881b90d7a 0xc9409941079216) (w 0x1a2c17580b70423 0x69c07e87a91282 0x41e083890b08c2 0x41c15184530d51)) (q (w 0x242a083c6b10d86 0x41c10bc6b500d2 0x5dc0f74107834e 0x27345b586bb0d56) (w 0x41c01f86ad08c2 0x7be36081b90d7a 0x2160ac87ed0109 0x41c0d384610d6a))) (q (q (w 0x5640f7868c82b3 0x2dbc15d84c682b3 0x247c1cb8941165e 0xfc0d384610d6a) (w 0x7be485810702b2 0x24d40f3801f062d 0x118435a81ef08fa 0x56408381b9034e)) (q (w 0x5661158142820f 0x41e0d38107042d 0x6d400d41a788d2 0x6a0dcc2eb036b) (w 0xb5426941ef95b2 0x8dc04d421785b2 0x1c7434e87830f02 0x68441c818a8137)))) (q (q (q (w 0x5dc0a18cab0b52 0x86621982088317 0x5bc5fc819703a9 0x16ac2e785a91072) (w 0x2f9c05c8106832f 0x1e6c0f68bec820f 0x2e40d3421b8f42 0x886298801a843f)) (q (w 0x8961c5847f0a42 0x1272115c1ed1211 0xb5c16e8461080a 0x8d618a891e845b) (w 0x1dea10fc21f17c5 0x1e7c44780c70d16 0x7dc0fd86a50ea2 0x7840ed806b00a6))) (q (q (w 0x24dc3938291052a 0x786432814280a7 0x14c49b80070321 0x1ee43cf400789ea) (w 0x78c0ec8b0f00da 0x9601285ae80a7 0x20a40638bf10ef5 0x940ec80530046)) (q (w 0xa4414a89370e4e 0xa9c3a882910382 0xa4c00388190522 0x17a2003c5e90ed6) (w 0x1e0d980070906 0x14aa011c4f51641 0xa1c4ea4007800e 0x107a012c76b000e)))))) (q (q (q (q (q (w 0x7dc3a88a190c02 0x2eac07e80250f3e 0x1a943b58007050e 0x13c055866300da) (w 0x30fc3a84025800e 0xd3451481e303ee 0x1c07e84f50ed6 0x6cc012828d052a)) (q (w 0x1b408a8662804b 0x1e003804f004a 0x6a012c93d0035 0x2c6c1d2404f824a) (w 0x742318745157a 0x9c3a5817d0e8e 0x21240b04053930a 0xba4190801d013e))) (q (q (w 0x9b42ad855d0a82 0xf9c1f487510d62 0x26140be805307ba 0x1d1c3a287430aee) (w 0xca092c45f08c6 0x31c0c9874b0c52 0x58623187450e2a 0x740b088490d2d)) (q (w 0x1ac400c81618aee 0x1d1c1f383e90ea2 0x118c3a2812508be 0x1a5c0f180468323) (w 0x6a4424899903ba 0x1d042bb8abd1636 0x10a423540478e92 0x6440a187bf0c5e)))) (q (q (q (w 0x1d1c0928715018e 0x496231874508be 0x2bd42728a5b0e95 0x6421986b10e9a) (w 0x11c23187470e8a 0x31c00e832912ca 0x4943a280530e2a 0x12ea023c4630e8e)) (q (w 0x298c136855d157a 0x15dc00e832902c2 0x1d44358801905c6 0x11c1ee83e707d2) (w 0x49423187450e8e 0x7f454d404788be 0x59c0b180fa80a7 0x260449040fb82ca))) (q (q (w 0x1f44313867b13be 0x1d32092c01b0426 0x7ec5cb4097812e 0xda441d814282c3) (w 0x646449801a82cf 0x6a0ecc3970035 0x14bc00d425f8a5a 0xa6e241801a850f)) (q (w 0x6a15cc8190035 0xe7400d42bb872a 0x84e109801a8583 0x6a16ec5410035) (w 0x1a2c00d4215842a 0xb9e289848485cb 0x6a17cc5131239 0x27a400d42fd92a6))))) (q (q (q (q (w 0xc0e50e801a8603 0x6a183c7a90035 0x144c262430b8982 0xc4656d801a861b) (w 0x6a18ac5131499 0x26cc00d4317958a 0xc765d0801a8633 0x6a190c4470035)) (q (w 0x162c00d40298052 0xcce60a801a8647 0x6a19acc170035 0x2ff400d405980b2) (w 0xcee5f8801a8673 0x27821a8c5131551 0x123400d43538a26 0xdc62898aa486db))) (q (q (w 0x442152c2a50035 0x155400d41118a26 0x6fe28981be86ef 0x3821bdcab30035) (w 0x144c2da40e18a26 0x2b6056801a8713 0x6a06fc0df0035 0x144c322438f8e1e)) (q (w 0xe5628988828727 0x6a1cbc9370035 0x2adc00d439b89ae 0xe1e1c3801a873b) (w 0x8ea1d8ccb10035 0x190c00d423b8a26 0x36606c801a8767 0x6a016c02d0035)))) (q (q (q (w 0x1a400d43b98fca 0x15602a801a80d3 0x6a071c0e30035 0x3e400d42f385e6) (w 0x116022801a81f3 0x6a00ec01d0035 0x1c4400d43bd8bce 0xf064a0801a877f)) (q (w 0x6a057c513015d 0x74c00d412b8256 0x72e0e5801a83a7 0x6a0f3c1e70035) (w 0x11c00d4235846a 0x11e3d789a48037 0x11da082c105189d 0x21940a243c7880e))) (q (q (w 0xf960ab821e879f 0x77e28181df0a01 0x1ca21f8c367130d 0xfa449843f58abe) (w 0x53c22c43f7918e 0xeb43db8b4287f3 0x1c6422f83f906ea 0x53c22f89230e36)) (q (w 0xfe65608016875b 0xe2c39080730089 0x5c1fc8a2b05e2 0x1161fa83dd0e32) (w 0xff41fcc32901bd 0x1ab41fa8719008a 0x562022c4530e4e 0x18320acc7bf112e))))))))) (q (q (q (q (q (q (q (q (w 0xbc4390830306e6 0x72a1b9c0170e32 0x10142298b3f0606 0x1c6403b430388c2) (w 0x5642f640778e36 0x1be41ae88d107f7 0x11840e58b7508ee 0x17b40ad41cb8e32)) (q (w 0x50c60787bf0df2 0xa1422981cb17ce 0x1a4c1fa871b008a 0x52c0a88715075a) (w 0x117c5d841cb80ee 0x1c6c1ad832508a6 0x2f9c0a185ab1066 0x52c38c830306e6))) (q (q (w 0x72e1fa81cb00ee 0x7641ab8be71355 0x117c5d88b43064a 0x1141fd881e8607) (w 0x54438a81f30296 0x72c391836b00ee 0x11623083ad0d26 0x197415b8925006d)) (q (w 0x11420281590bda 0x54438a81f308c2 0x72c391836b00ee 0xc0a01bc3ad0d26) (w 0x1c8c1b5871b07ea 0x52c1d686930396 0x11d4018404580ee 0x1142d58a7108e6)))) (q (q (q (w 0x1c8c01b8be70286 0x5440a587150396 0x1c641d6869300ee 0xde14d84fa8063) (w 0x1160a682a902f1 0x23a03bc46307a5 0x210a033c20700ce 0x28c110408f819e)) (q (w 0x28e1dd8337016a 0xcea05ac3670261 0x2b60f780ad014e 0x274c39441318622) (w 0x2dc0a187bf0c5e 0x118c5a186c907ba 0xfe41fe871d03b2 0x26fa0a6c3210e32))) (q (q (w 0x5341ed815985d6 0x10ec07e80df064a 0x53638d846303b2 0xa1c18983b50fed) (w 0x29405583db0782 0x10ec02b814d10ce 0x764231871901be 0x10bc37d833a80af)) (q (w 0x1c742358639100a 0x110c1ee87191222 0x260c17240ab80ae 0x11ac31c88050156) (w 0xf7438c89110e3a 0x1c6a02bc0570886 0xc8405288671252 0x76423180570782))))) (q (q (q (q (w 0x53617581328157 0xb941928307016e 0x15c23183c10156 0xbe017869c80af) (w 0x2ae27f829d0ea5 0x1caa0bcc6790f4d 0x1a9a055c0ab09fe 0x2cba0e5c7a10456)) (q (w 0x2f402d41ef87fe 0x2f6299828680b7 0xe820f9c46316d5 0x1cb2103c755018e) (w 0x15843b6422b8ac2 0xb3416589b0853b 0xc1e01987688607 0xc4616682cb06b5))) (q (q (w 0x23a2189c6490c26 0xd6a19bc2d10596 0xcdc1b9c6490c26 0xb3416584f30eba) (w 0xd045f38132866f 0x15e21d6c2cd0596 0x8a437f83ad066e 0x8a419b8a668453)) (q (w 0xb2c02f42298dfe 0x2dac114405f859e 0x215c103422988c6 0x8a4166835b0c1e) (w 0x31c4ca42078596 0xbf414e872c8453 0xa7610387170536 0x257417483291169)))) (q (q (q (w 0x13cc164862d0312 0x81c38b829b06f6 0xcac4768b988313 0x13cc14e82bb0312) (w 0xefc115429d8536 0xa74227876d0312 0x271a0c4c2070e2e 0xb4416682cb06e6)) (q (w 0x91c191422b8eba 0x1d042f988110066 0x20cc1038717007e 0x12640b682cd06b6) (w 0x1d7416586ff0626 0x194115876905a2 0x27143b041898312 0x6720c4c45f0312))) (q (q (w 0xe843598769016e 0xd5442b83e907ce 0xb2c3d883670c1e 0x81c38b82cf059a) (w 0x81c38b82130eaa 0xc1a115c1890eb2 0xb2c1b3835507ce 0x6243ac82cf059a)) (q (w 0x8ae3b087550456 0xdec316832b1169 0x118c50d84f30536 0xa76103871703b2) (w 0x38c39689730d9d 0xbfc31680b7077e 0x1c5c21181d908c6 0xf741f842c9840e)))))) (q (q (q (q (q (w 0x1d6416682cb0642 0xb463b0822b0312 0x185440282c90455 0xb340c487590f62) (w 0xa7416882cb0ec2 0xa76547822b8456 0x31a2164c9c50455 0x4ca168c57709ce)) (q (w 0xb2c1a086b30176 0x8543164307859a 0x1acc136819d1016 0xf141d083e9016e) (w 0xb2c168832b0606 0x1c5c1648307059e 0x8ac0c48759040e 0x17a10ac29d0eaa))) (q (q (w 0x1d6414e87550606 0x8543b4405f8312 0x13ec396405f80be 0x17c173805f0ac6) (w 0x118c18387548313 0x4ca0c4c189042b 0x8ae16682cb016e 0xa6614c81eb0ec1)) (q (w 0x1bfc1ad8615138a 0x1d0416682cb16d6 0x6241038717007e 0xcfc15a41898456) (w 0x18540f185f7137e 0x6140d9831103b6 0xfc3a082cd0596 0x158c396818909e6)))) (q (q (q (w 0x17e103871700be 0x272c30a80b70531 0x1bfc10a835b0266 0xb34165818900be) (w 0x81c38b803f0e82 0x2a408a801280bf 0x2a60c18381042e 0x61c162815300dd)) (q (w 0x76c0ee81c90656 0x6a4334819106da 0x117c13a801903ee 0x8e439c4187807e) (w 0xad427589888313 0x91c2f6823f0486 0x78c0a087cf0f7e 0x73c01381b303b6))) (q (q (w 0x77627a8185116e 0x6cc0ed81c5068d 0xb9c08880a909ea 0x7160c281608153) (w 0x117c1b780f10559 0x158c0c481f3139a 0x2a40ee8033038a 0x235c25984a08153)) (q (w 0x26a417d88cb13f2 0x45c0db831483b7 0x1e242c985c083bb 0xca457e80cf087a) (w 0xe441cc82e9107e 0x7ce2af876f08c6 0x2dc0888cad0629 0x1104175821083ef))))) (q (q (q (q (w 0x2dc0fb839900ee 0x5f40bb83dd08c6 0x1e6c08882e709f6 0x81e2af8729153e) (w 0x8461ee846307ad 0x1e24221883503ad 0x2b9c57e843d0342 0xf6417b82e90652)) (q (w 0x1c041ee876f08c6 0x5f40bb82110722 0x1e6c08882e709f6 0x20fc2af8729153e) (w 0x157c10382110732 0xf643dd8088840f 0x136411d86a7069e 0x7540d081e303da))) (q (q (w 0x5042d585cf03ae 0x5dc17383dd08c6 0x2262af8a9f0f36 0xf641c882f705d1) (w 0x1dbc231808907ae 0x5f42af870107ba 0x44454f82e709f6 0x10dc0ac83d48113)) (q (w 0xf742318089064a 0x1c145c6408981fa 0x243c24a8837094a 0x5141e785a90a3a) (w 0x45441f8089016e 0x5f40bb820701fa 0xf74088870109f6 0x1ca454f879b05ce)))) (q (q (q (w 0x6cc18a40898abe 0x226547808882b3 0x7720eac1170629 0x2260888089001a) (w 0xcac14881c909b1 0xca41c441dd836e 0x20544d4839105d2 0x1dbc23181dd107e)) (q (w 0x44454f82e70abe 0x7761ee80890586 0x91c33f86710f9d 0xe440be89ad05d2) (w 0x20544d480a907b2 0x3f408b883f01aa 0xfc161875303ba 0xf7454f82e70112))) (q (q (w 0x157c3b7811108c6 0x19c405f88228113 0x17b44e2803f0ea6 0x5042d587bf0b9e) (w 0x20fc06a80a902fa 0x3f40898115022e 0x2a62af811108c6 0x98c14980010e15)) (q (w 0x34441f85c1036e 0x157c01f875301aa 0x444123815d0152 0x22544e286708003) (w 0xfc3a98463021a 0x412181ad02da 0x444054855f048e 0x608881ad191a))))))) (q (q (q (q (q (q (w 0x48c1cc80d305e9 0x34e65e8110817f 0x44414881c906a1 0x5764e28700822f) (w 0x1d4c08b81a10406 0x299a0eec55f007e 0x2a400081dd099e 0x1944470420388c6)) (q (w 0x235c0af81a3063e 0xf6c40b85c907fa 0xbac1ae858307b2 0xd6c1ab80950202) (w 0x1efc44b81410286 0x43415981c70bda 0xc9419482030522 0x158c00a80d503ba))) (q (q (w 0x44437b876f08c6 0x4054803f0ea6 0x17c2af80d30dc2 0x2fe05f883e8003) (w 0x2fc0db832b022d 0x2a408884630002 0x14ea000c55f039e 0x2214195883f0306)) (q (w 0x13d40d983c31572 0x444054800102fa 0x311c41240018abe 0x2bc48a84da8153) (w 0x118c1498315014e 0x2be19480010222 0xff43c48ac302b9 0x2243b784631352)))) (q (q (q (w 0x20fc2af8329064a 0x4440578115086e 0x239a057c55f0656 0x2fe2d485190fa6) (w 0x2bc330800103a9 0x1892069c4630222 0xdc2054c0a9177a 0x17040548753054e)) (q (w 0x26a41c882e90bc2 0x1ca43b780d3107e 0x2bc330855f0002 0x23d2069c4630222) (w 0x2fe07e8ab5017e 0xffc2e0870b062a 0x2243b780d30802 0x19842af80010e52))) (q (q (w 0x34e2318111015e 0x40607e82ad0f11 0x1c2c05f83c70d85 0x1c0421e8101122e) (w 0x224270823b0696 0xd442af80010e52 0x2be0698463015e 0xf642e080bf03ed)) (q (w 0xe4417482f70bc2 0x1ca404484631352 0x4c0d9817d0002 0x4440db855f0ede) (w 0x13c42e040bf815e 0x2fc1fe84010f12 0x1c0423186610ede 0x13cc3cd817709da))))) (q (q (q (q (w 0x2bc0d9817d14ce 0x157c00087290222 0x7dc144818a817f 0xba417c8ae5016e) (w 0x1c2c1ff89a90722 0x13cc3cd8177017e 0x5f4000872914ce 0x118c33080130366)) (q (w 0x4440db855f0ede 0x25543c440bf815e 0x72c06484330ea6 0x5f40d08089016e) (w 0x2bc08884630366 0x34e380855f017e 0x232c0a083a90f35 0x684000872901a6))) (q (q (w 0x198400981b302fa 0x4440db876f08c6 0x10b44e2855f015e 0x4c4d480fd0516) (w 0x4440db876f0cc2 0x10f42af8463015e 0x232c1c940d388c6 0x4394870103e6)) (q (w 0x4c4d4842d05c6 0x6dc2af876f0cc2 0x34c23180af0222 0xe5417340d3817e) (w 0x4c4d480d30cfe 0x157c3b784630cc2 0x2fc0578111036e 0x1e6c31d8b8e81a7)))) (q (q (q (w 0x27143808a6709e6 0x224069830d0f12 0x5f40d080010e52 0x157c3b784630366) (w 0x1c02069c0af0222 0x123c173867f07a2 0x1962080c90f0fa6 0x4364ce87ad1842)) (q (w 0x21e43808b230f11 0x4043cd84f3138a 0x2fc2af84630112 0x20b42e680d30e16) (w 0x4342a841018ba2 0x21e425287010f12 0x13cc17d84a1138a 0x4040b681770f36))) (q (q (w 0x17343f087d30cba 0x1ca404487930dee 0x4c0d9817d0002 0x157c3b784630cc2) (w 0x2fc19680af036e 0x40608880d30e16 0x25e43f1853709c5 0x1c043c483670abe)) (q (w 0x12844e28879094a 0x5dc3cd84f305f6 0x1e4c37b816d02de 0x5f400087290112) (w 0x118c33080130366 0x2bc0db855f0ede 0x34c38580bf065a 0x68408081d70222)))))) (q (q (q (q (q (w 0x2bc08881b302fa 0x2fc2678878817f 0x132444c40d3815e 0x1a9c06987890a6a) (w 0x157c05f83250112 0x1e6c20081da81a7 0x75c41281770d86 0x4063b7858f100a)) (q (w 0x5b40bb84a30f35 0x2e440b86c2821b 0xd6c175810d1956 0x2b0c38081010c2a) (w 0x4394808908c6 0xca419281b70342 0x6cc0be84cf09a2 0x157c05f8111015e))) (q (q (w 0x4cc175810c8113 0x41408381019956 0x118c06980890f12 0x68400087290ede) (w 0x5f426784d1064a 0x2fc08880af0366 0x2e408040898abe 0x1b0c604891481a7)) (q (w 0x20fc26d839901a6 0x1ca43b784630112 0x5f40db81a10002 0xca419281110366) (w 0x2fc05784cf09a2 0xa6c18c40018abe 0x1a403983fc8113 0x237c12f40af83b2)))) (q (q (q (w 0x82c0b6829b0736 0x20e43e9822f0462 0x34e0ec83da817f 0x70421a8ab90065) (w 0x642bb82d30b6e 0x1c43ba410188ca 0x43622f861e80e3 0xe0403781a901e5)) (q (w 0x1be2bb829b039a 0x1e6446183e712dd 0x18bc4b1811a81e7 0x45e30a8897100a) (w 0x45c079c9c101e5 0x117c11b846318b2 0x43422f801900de 0x177c4b886a080df))) (q (q (w 0x22bc2b880268237 0x70c37182eb061e 0x2014464811b0bf6 0x73c23786390c66) (w 0x316411b80f301c2 0x642318c59022e 0x1bc22f8237021a 0x40c18287da804f)) (q (w 0x43439e86df0d4a 0x1c6c0c281b480df 0x71418740e185d6 0x1b8c079835901c2) (w 0x18bc44b8639100a 0x117c00c83e708de 0x3164037810d004e 0xcc086806308c6))))) (q (q (q (q (w 0x50c6258be4804f 0x1d1c13189ce80c7 0x83405e892080df 0x1c7447a82590416) (w 0x17b41c5806f007e 0x40c3df89970d8a 0x1ccc36a81430f0e 0x2ec0198b59055e)) (q (w 0x118c62c845f004e 0x1bc1b4861e80df 0x18c222406f88be 0x9c62c8639100a) (w 0x2c9c35c406388c6 0xcc5ac806300de 0x18e013845f08c6 0x1efc31780e908d5))) (q (q (w 0x40c05d86531332 0xbc34686950d1e 0x117c01380630d3a 0x14a017c46318b2) (w 0x118c443405382a6 0xdb2031c0cb081a 0xca037c9cd086a 0xd3401140bd835a)) (q (w 0x89c07340e182b2 0x3a608a82de81cf 0x1e0a079c45f0209 0x1024488879f0dd6) (w 0x92082c44307ba 0x2f4205ec0e9017a 0xa1c05e810d921a 0x2415c8221004a)))) (q (q (q (w 0xb04074800d0022 0x11e2006c70105be 0xdd41c240bd83ce 0x11f449a8bc305ba) (w 0x55c20c826f18c6 0x45e06583d681d3 0x17fa002c05f0009 0x17c439411b80be)) (q (w 0x56602f8bae8267 0x66a0aec05f1831 0x17c44d415f80be 0x60e02f85f082df) (w 0x102021c05f0085 0x17c028404180be 0x17e089839680a3 0x24e20cdc00d0c9d))) (q (q (w 0x66e0cd81af00b2 0x11f20dac1af0675 0x4b205ec407017a 0x54c1a180df068a) (w 0x10043c189710d42 0xf740e98763077a 0x7641ed80210642 0x274c3d0402188c6)) (q (w 0x66c19083dd025b 0x6dc1bb8782836f 0x1af455a87bf0c5e 0x25141ed82fb0042) (w 0xfc39184630ec6 0x2ba010c19b03b2 0x1d8c0dbc403123e 0x1e0a0e3c19b0642)))))))) (q (q (q (q (q (w 0x1efc31781c7025a 0xf7401080b7027e 0x3f40cd86db0642 0x262c14340218226) (w 0x41423585330c72 0x1af43c1879f04b2 0x110c384891103de 0x253c1ee80b7019e)) (q (w 0xc84220833b0876 0x66c004802103b2 0x118c3b1803f0e46 0x2dc2218c368013) (w 0x764231833b0876 0x11aa010c32107ba 0x167c31780e50242 0x1f1455a85a90f7e))) (q (q (w 0x912072c2510172 0x1e82082c21301aa 0x1af41d984711202 0x3f408986db01ca) (w 0x1e0c004874d0042 0x414391832107ba 0x2623181d91226 0x1004010c14d00ed)) (q (w 0x164192839701ae 0x193c220894f016e 0x1d8c00481af036a 0x2600681d908c6) (w 0x10ec19289110041 0x2423187630882 0x6dc190400d83b2 0x243b1800d035e)))) (q (q (q (w 0x6dc1e0400d816e 0x118c3b18009001a 0x3601f89848013 0x2122010c4630781) (w 0x1224020405989ea 0x1de27a82d28083 0x73206bc3e915e9 0x30c34940e589ee)) (q (w 0x36a061c7230e3a 0x1e241d2835d06ce 0x9dc2318c5908be 0x36c26483a481b7) (w 0x1e2413b846318b2 0x118c22f867908be 0x1e9c51b814281b7 0xcc082c35d0176))) (q (q (w 0x1d4c2bb83670f42 0x3164361817f007e 0x1b0c0bf80bb1506 0x4a090c27718b2) (w 0x9b440588c50356 0x67c39f412d8682 0x1282096c76f025a 0x1e8444e88dd0d32)) (q (w 0x165c1ae82eb05e2 0x5fc1fb8ac10866 0x15dc0be80190d86 0x1df439480c70f12) (w 0x197c05987a0829b 0x1df4361817f0b22 0x31c11483c88337 0x157424d8180833f))))) (q (q (q (q (w 0x14c3a9810f048e 0x2414446410f8ede 0x38419281151452 0x20cc2f6810f09de) (w 0x6cc2d587bf1192 0x1dbc27d86e3006e 0x1ca40a6819b0aee 0x1e243d083670efa)) (q (w 0x1e82059c14d0166 0x1efc270862f1646 0x118c3be86e30366 0xf7454c845f0f12) (w 0x5340cd81010166 0x118c3b787290066 0x165a059c45f0f12 0x10cc1ae87a10c1a))) (q (q (w 0x1b0c0bf80bb07ee 0x118c3be80b3025a 0x1e82059c45f0f12 0x2ec1fb8433020a) (w 0x1df42bb80190d86 0x622070c78902f2 0x4841fb8367020a 0x1d4c3be85770d86)) (q (w 0x2e2c04c4105807e 0x89c0f884a5171a 0x1fa415982b70aa2 0x1d4c3d386f70f26) (w 0x9f439f4099807e 0x2dc4d189990b76 0x233c56e84b9052a 0x91c405876f030a)))) (q (q (q (w 0x217431887d30132 0x2c8c31c85f70c5e 0x384082877d06ce 0x2cc0bc803f0ea6) (w 0x266231845f0f12 0x18bc04c80b50f35 0x2cc0bc877d1646 0x26622f878908c6)) (q (w 0x1cfc56781c913a9 0x1e843d3876f01b6 0x1d4c070879b0132 0x118c22f80b3007e) (w 0x38404c87a1038a 0x118c059803f0ea6 0x1b140ba409988be 0x13241008511094a))) (q (q (w 0x1df4063857706ba 0x1ca422f878908c6 0x2d605987a70132 0x18bc318818f017d) (w 0x2d406dc46f0fd2 0x5e43d3878904a6 0x1ca4063845f0166 0x2d6231877d0132)) (w 0x1df439480c701b5 0x1b7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761395),(2,1787947744971800582),(3,1116995523670302840),(4,1080982120619196528),(6,1008928924358934575),(11,14362787926),(12,123160269013145),(13,1004408280489803840),(14,105562713768000),(15,106115422748817),(16,118761685434482),(17,102816082509966),(18,842266599142613106),(19,1004404981955240080),(20,842274297670066290),(21,508963937195524113),(22,896319142465953906),(23,122608030023824),(24,123707273224246),(25,2039994),(26,103371348841231314441519126),(27,127006143799410),(29,12618608874393092939858),(30,75264118786715991558070319),(31,1581239),(32,4132543599405718667321),(33,15054128499942016950360),(34,869297542957056145),(35,11142698207316200529958),(39,1035946121862733938),(40,15975330763532491046929),(41,1121502421832638609),(42,6862796847897752903769),(43,118209714733110),(44,11745239182),(45,11437526309087280939033),(46,1035913683047817277),(47,842273747042017394),(48,56630687907862),(49,136903627317395),(50,1843375),(51,8892267480221964443784),(52,990910679707304050),(55,127005002784882),(56,8486511197880870289497),(57,15101214925),(58,11806979150154056605752),(59,126456052449455),(60,68010268644552503817937049),(61,66527366406169),(62,65288783350142316842197135),(63,75263934305749616066535569),(64,12483526684),(65,105565599539264),(66,8302034751046850977937),(67,1071963376895615151),(68,136354945450098),(69,1292595222442278960),(70,931005871798895159290219675704),(71,67707778687504694805348448),(73,1035930174782890009),(75,886437612163876186140134916160),(76,14966775932),(77,594280740356571452454466150447),(79,65289816507427531120648328),(80,1020135438933372122259186524185),(81,1103506163989913714),(84,842266593169170457),(85,105565599793213),(86,124259243548786),(87,1013430876867412082),(88,72544035183603199492153370),(89,16711934076),(90,8892371097649218027585),(94,68010268676072201369362546),(95,127247965455200005283831830),(96,36574175475925385258328089),(97,106394327572149129712468022),(100,842270994436988975),(105,999917328065020018),(107,56631359103001),(108,950343094393421938),(109,4685766511791050140674266422181944),(111,120960709116018),(113,118208037216370),(114,9150666051479267565703),(115,289711822990003856170797113378),(116,616566683415330993602401869938),(117,12618117938603604238358),(118,6715299469142836846608),(119,1597626),(120,9150593984536695742522),(121,123708078497937),(122,999914576332726352),(123,1080966171660525626),(124,102816619274354),(125,30239724167190),(128,9187514499229413482593),(131,8301877106365375635479),(132,596759038323855109586077221024),(133,554661820739554943554306932761),(134,9150688567277307388058),(136,1523827),(139,8191327264458147045523),(140,74055451198996003905839258),(141,1787984033285242952),(142,1085491218274844825),(143,35738087718959),(145,8486502191233452327059),(146,463044887513605116125365338137),(147,12483428368),(148,102266795909143),(149,74961739744345654419316850),(151,122059884339280),(152,1017931725769457778),(153,1747451636638908488),(154,968374535333167168),(155,55012581810496695578968118),(156,13208337187767973240879),(157,252231819058167830),(158,396364600662245398),(172,1841990941238583302),(173,1441254696840339512),(174,14942425704640249831496),(175,15975330763532558262306),(176,16174669990),(179,53332488142865),(180,23757471843),(181,12618117929805699014681),(183,15052993577442018426905),(186,113643491624268673533354039),(188,1117015867252506713),(190,1425454),(191,963853891463290969),(193,34155844189827761848049698),(195,9150657039879751802994),(197,6936818001473649893398),(198,8855446079355061403737),(200,129757875617906),(201,463924093771759633),(202,2940954),(203,1292580925502513193),(204,7084369427270908559424),(206,1121496924475826326),(207,48384350666807),(209,163831125205002),(210,15436562534),(211,123709487775768),(213,14966808715),(216,8265006121920630620221),(220,127004734013511),(221,8191178623677325320289),(222,4612231018311381049395),(223,122060153118835),(225,183626025713681),(232,1589839395790790712),(236,14430134386),(239,7464223873909382567510261274902562),(240,30239925518358),(243,8302030246898474434674),(250,1116992773347090489),(258,106115489947808),(260,1080990361923018823),(263,11289920815357093109778),(265,102816619585650),(267,13087760559),(268,72544035116049205081726998),(269,72544035237628250394116113),(270,107295856132375647535620130),(271,123705259122711),(272,124258908258418),(274,97863179329587),(276,23019053111),(278,1121522766153703619),(282,8597196169775274279026),(283,131956428898385),(286,136355616964783),(295,8892344075502973329561),(306,7158178974346951868550),(307,297135834677153679077911314456),(308,1040455773099319471),(309,9150422813657874776121),(316,508942495779250198),(317,126456320155719),(322,1116998272919207993),(327,67102836166825372690341910),(331,4464621029226292314160),(333,15504007282),(335,9150548933144977547322),(338,1099002566376079474),(341,12987070844371909402653),(343,1585320400987488281),(344,124259780763823),(348,7158178972145177116786),(349,14295916658),(350,9150422813660022513722),(351,8855473062466562695215),(365,8855274904080005603375),(366,136905641074802),(367,16107651184),(370,118211057238130),(377,1017931725836279922),(382,1017928977057505394),(383,8486502191235264069766),(384,1117016966630621298),(386,1116978477548707933),(388,12618009843414642122777),(389,8486344548204064129138),(395,68311208710241123220471862),(398,1117016964952678514),(400,118761685311602),(403,181424519471114),(409,16644595826),(410,1098993770350174322),(412,103366643867762),(413,118207835979890),(420,1589806406549569565),(425,1121528264047132787),(432,47834259308599),(443,8486515702033475453042),(444,1085491220087185602),(448,15168037003),(449,950307905725480982),(451,6899906522572792053874),(454,1540294300318351379),(455,107214867447922),(461,127558852329586),(462,846779546565034098),(463,7895909108658951888924),(469,9150449853955188408377),(471,8486511180284925698087),(472,102816619380850),(473,1121514514984001650),(475,71938244455054180923859099),(476,1121520566325100658),(478,1013428123927109746),(479,102816619257970),(486,999920070468231223),(487,247725469846421526),(498,1013416029835419671),(503,75264524574548275565707448),(505,16644522104),(512,977399330331181209),(523,1012731670813146649329471389730),(528,69520318880206195565912086),(529,126458267099283),(532,864776896872423488),(537,62128917250070),(549,1080969473349263407),(554,122059347435603),(563,14362239062),(564,12483493912),(568,9150666030035837517881),(576,62480652685583583982852178554145538070),(581,122601989398551),(596,106115422945456),(598,13282196222757367775272),(607,9150666055327894225062),(609,16645005529),(612,79173159493713),(624,16174915754),(644,999920077314154653),(651,292766964886224918),(659,106115422830749),(660,13623672858),(677,508963389251977303),(678,4464621029225822470182),(697,16175087803),(701,4612231005115496538168),(702,4827785482278861670450123736801302),(703,1747451634491129890),(704,282280554242613596177530372114),(707,1842027226665910306),(708,103375628089502813068115986),(710,62126769528879),(720,37783396411920546150154262),(726,9150593972441799458873),(727,102816149790862),(728,106115422896285),(729,1787984031137464354),(731,15973564593),(735,8486502173637977514081),(736,10201489432),(737,3186987),(738,3219755),(741,1292580925569687590),(743,3481903),(746,102816284008587),(747,3186995),(748,8302034753246343700633),(749,67707852753721205614714937),(750,8194885791725961331987755015806998),(753,29058850871),(757,124804368777350),(763,3547457),(771,3187019),(776,5369315354),(779,3187027),(780,121503618965526),(783,15033909344),(795,508942495779250214),(798,292766964282245137),(807,1080944184179867760),(811,11806997176648268120112),(813,1585333595798208599),(815,508960090113105975),(817,1116972981198831736),(819,56630687973431),(821,1818670),(822,544983388030206007),(823,4464634536726975143992),(824,1080969472007086127),(830,1504264404861640721),(833,62128917135382),(834,1585335794821365789),(840,648586520424751151),(845,1540287703248683063),(881,19193847863),(885,36574286124867380446683161),(896,16107069552),(901,16643981427),(909,12483739702),(991,3383583),(992,2629919),(998,2941215),(999,35737886392346),(1001,3449209),(1014,8302034751047320739985),(1018,508960090381279257),(1019,116561857282242),(1022,1013416581739552922),(1025,252231818252861462),(1026,3547423),(1032,1441214007528063023),(1033,157783073046566),(1041,11806997156850951454767),(1042,19193585689),(1043,2629654),(1044,35738154827798),(1047,8486322008206566809616),(1048,8855473083357954695207),(1049,3481935),(1051,30790016876566),(1052,3449143),(1054,72542633375177580191539238),(1056,864771402066083904),(1057,1008886590141939808),(1058,837749804301860922),(1059,463901551636111385),(1061,66524144779289),(1062,3383607),(1064,2398346976349900914710),(1067,3449175),(1068,2810143),(1069,1292581477405999126),(1070,3383639),(1071,3800277004654618165270),(1079,9150593984536427307062),(1080,2892119),(1083,8486466144289054720050),(1084,15973753047),(1093,122060220686486),(1098,292766964349526054),(1099,3383631),(1105,121509458231453),(1109,48384350666774),(1114,15973761226),(1117,35737886392342),(1119,26391433494550),(1123,19193847833),(1124,3481969),(1126,15973564605),(1128,1441187618644942865),(1130,122056126128203),(1139,13872496542762075086873),(1140,13208332681418425950255),(1150,1085498367650955313),(1151,14899765402),(1152,4612122915974116999197),(1156,26391433527318),(1159,3449191),(1162,8191349782456284315798),(1165,1121520016837673154),(1167,123709890822338),(1172,122059885076619),(1174,684627416971264024),(1175,2250768520160596934678),(1176,157786428866640),(1180,106115422830746),(1181,1013431976714641568),(1186,999917328870744214),(1191,122059885224090),(1196,62128917250118),(1197,1441220604597829661),(1200,1360149213027319825),(1201,1585333595798167632),(1202,53332153016342),(1203,842274297670353043),(1204,1013429226861772953),(1214,193521630584924),(1222,391843957598208026),(1226,2809878),(1227,48384350765078),(1228,436897547735482390),(1231,396364600662482970),(1232,193522167455817),(1243,9187564047073665368209),(1244,47832514355250),(1245,1540287703315832914),(1246,157236001693722),(1247,4966629402),(1248,183625354764368),(1250,1974494),(1253,16175128798),(1254,1892574),(1257,1585335794821431325),(1262,1504258906900848657),(1263,1540297598853333017),(1265,122060556353741),(1266,12886425664),(1267,1504264404861722711),(1271,124259780747418),(1274,1121530461929537689),(1281,36271648796553706417479720),(1284,106114617417881),(1288,8892344075504718160017),(1291,3547158),(1299,292766964282376209),(1301,66526292623385),(1303,102816284008602),(1306,12987624806370683658327),(1311,123709823844512),(1317,102265051635847),(1320,1085473625686147217),(1328,4464548965583463874585),(1334,1441220608355999797),(1337,8781695141208057626798),(1338,292766964282212369),(1343,122105197422654854925770786),(1348,122060556288083),(1351,1974487),(1353,12953542810),(1354,75264524673627466696622225),(1356,1121515617918664857),(1359,1892567),(1376,48384350666777),(1391,64684099083895969310842941),(1392,1360143716006101039),(1398,62127104802833),(1399,1657386792259026961),(1402,56630755123225),(1406,15101173914),(1408,463919145969926218),(1409,183626025934922),(1414,824256600088977543),(1416,12550815898),(1419,1035945574924869696),(1425,193521630584920),(1431,67103352950441142543122578),(1435,16175087791),(1437,111225640025577860217970735),(1447,9150422813659485626426),(1448,9150548930945954291766),(1452,1117015867252736089),(1453,1121502422637977753),(1461,1818799),(1469,1080963972637270070),(1475,126452159406151),(1478,1117019159747502185),(1482,819740354534367366),(1490,106115422945455),(1496,999920077112828061),(1522,963872585039691799),(1523,117659959230487),(1524,8486186851289478258711),(1525,183632468435031),(1526,463901001410535446),(1527,9150620988537844391975),(1530,62128917282838),(1532,1396163716999208998),(1538,1441214007528095791),(1543,292764765258956817),(1564,16175055023),(1574,123709823795354),(1580,14362820694),(1598,23690141751),(1600,1441218405574606903),(1605,309521583406453126157295878199),(1607,98412129615927),(1613,4612077867332855586845),(1621,25841342136342),(1627,873801142450143366),(1630,1532061),(1635,13208332681419566800943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x143c0a981c914a1 0x1cfa070c35d0992 0x36c08182470952 0x282437080e11332) (w 0x1ca406387890aee 0x19ea070c1ff0efa 0x144425285510bc6 0x1b0c12c80db06ba)) (q (w 0x2d43a981ff01c2 0x1e9c3c4877d0aee 0x117c23180b302f2 0x2fa05ac0990e52) (w 0x16a44cb89b90a3e 0x64361882504b2 0x197c3d040db818e 0x1e243be80db016a))) (q (q (w 0x118c05981790f4e 0x2d622f80990e52 0x2d43cd822901d5 0x1e9c04c8729018e) (w 0x117c3be87890166 0x76421d409988c6 0x2d617981308167 0x3243d080991389)) (q (w 0x1cfc01f87530426 0x28bc0e083b681b7 0x5f427a81b3051a 0x1cfc109876f01b6) (w 0x38604c857881b7 0x64a06dc27701b5 0x382082c77d018e 0x1854028817d09ea)))) (q (q (q (w 0xda437b87931382 0x1ca401f87530efa 0xd9c09740e1820a 0x43e1f38930820b) (w 0x1cf415e86eb0d5d 0x23e065808e8243 0x1ae2022c1130089 0xa6c539412d834e)) (q (w 0x100c3f6414d89e6 0x118c05e417988c6 0x4c60888130817b 0x82069c2eb01a5) (w 0x32c02741818802 0x32e2f58130809f 0x160028609064d 0x2d62098c62f13a5))) (q (q (w 0x1ae20c2c4630066 0x9920bfc46302fe 0x233419c41898356 0x15dc0c7cb11086a) (w 0x6142e0819b8426 0x26dc5fa818c8357 0x1ad42bb81670d1a 0x6ac5f38b590d72)) (q (w 0x9c42ad82dd08c6 0xf7465e839f089a 0x2d642e081850356 0x59e35c817f08c6) (w 0x62c2b9829b00e1 0xa9c0be8bf5031a 0xe7c2268167010e 0x1ae435a8577197a))))) (q (q (q (q (w 0x6ac3568be702fe 0x59e23185c1030a 0x6245888115196d 0x6262af809882ff) (w 0xfa400b819b18b1 0x6360c4816708c6 0x44c12381b10a2d 0x1d1c588802901fa)) (q (w 0x1d6c01f821302fe 0x94464d419b8132 0x1bc0c580708357 0x21c49c82a702fa) (w 0x1b540d681ab0e8e 0x2640cd871d197a 0x59c05d875b0aee 0x6240c2818d0ee2))) (q (q (w 0x82c112407188c6 0x59e0bb8cc70466 0x216a038c45f00e1 0x6163cc88c705e2) (w 0x262092c2630249 0x17720c6c73d0ac2 0x6cc1ce817d052a 0xc140ae805f0226)) (q (w 0x18bc157846b06c6 0x1e4446387bf0bda 0x2ec01f87510dea 0x63404c84630ef6) (w 0x298202fc18900e2 0x44c56f810b0ace 0x1c404c89010da6 0x98c0c48c590426)))) (q (q (q (w 0x17c231803f0e8a 0x29842b4866e8217 0x20c0cdc2630af6 0x17c01f80710132) (w 0x44c01140838216 0x3400d801d02fa 0xfc0c48083024a 0x187a006c10b00be)) (q (w 0x118c3b88189024a 0xfc00687470f0e 0x15dc14d857c801b 0x17e21987228047) (w 0x262041c00d0e35 0xbac560410b8336 0x63404982590046 0x118c5f3801700e2))) (q (q (w 0x8e041800d0312 0x17e14d857300bd 0x17c041c0d70e41 0x5c5f380230312) (w 0x17e0388463001a 0x222049c1f90b5d 0x42c0c24125991e 0x62403881f5024a)) (q (w 0x342318be7002e 0x5b40dc410b80be 0x20e442b82330612 0x224463820b0b52) (w 0x118c5f380170312 0x1d2a092c05f001a 0xaac36c418d95ea 0x1efc105862f0b62)))))) (q (q (q (q (q (w 0x5c46380d710ee 0x5c04c8259031a 0x42c092818508c6 0x118c5f3801700e2) (w 0x8e02f8023001a 0x16c0b584910f01 0x20e442b80bf0aa2 0x50a02dc2590fa6)) (q (w 0x1c743c3805b0b52 0x6240388be70046 0x36231800d002e 0x32011c85902d5) (w 0x16e2e0800d88be 0x259a02fc99501d5 0xbf419a80a5021a 0xa412080d9125a))) (q (q (w 0x2961df8213001a 0x1aec235887101d5 0x29412380890af6 0x1c404c84690426) (w 0x1ae423186b70d82 0x22602d800d08be 0x22414285a10131 0x117c35c86c100e2)) (q (w 0x11a2044c00d0d62 0x2f9c02d8247014a 0xec2052c00d08c6 0x240435484690226) (w 0x2f9c04c805b014a 0x1c422f86b90112 0x16e00686b108c6 0x1aa41b480450d19)))) (q (q (q (w 0x1efc31782ab08de 0x1b0c36084690286 0x1c422f86b917ce 0x16c01f84630d6e) (w 0x2404369400d801a 0xcc0064045848e 0xa4089804480b7 0x1dc406d817f1622)) (q (w 0x84c3ab807108be 0x1d14231801718b2 0xee2022c18908c6 0x84c0c740898576) (w 0x16e0c4857700b6 0x32f43df81310d91 0x6a052c071118e 0x6e0d68cbd0152))) (q (q (w 0x16c0198099014a 0x1160c4800d008a 0xcc022801b0e39 0x340c4805b08be) (w 0x1160fd80768037 0xa6c0d6806f13dd 0x1be00681890066 0x82c25482470275)) (q (w 0x3f421a828d0b6e 0x2a4c05282a7035a 0x2f9c00680330aee 0x264231803f002e) (w 0xbc40cf400d8036 0x1bc006871d0f02 0x6c01f801700e2 0x22aa006c45f08c6))))) (q (q (q (q (w 0x1aec178805b17ce 0x118c35b807100de 0x1f040ad400d801a 0x2774349401b8286) (w 0x5940b181d680b7 0x1c60fc807680df 0x2e94043826f0665 0x1de0c4800d0aee)) (q (w 0x4c11080a700f9 0x16413980a30986 0xe0407282d50862 0x22d41348b37054a) (w 0x62423185770536 0xcc00680270032 0x109c08c854480b3 0xa9415884d5086a))) (q (q (w 0xa6c45a81a904d2 0x640c484630aee 0x1660198059001a 0x1f63cc81930d49) (w 0x9ec2b080f112b1 0x6411e861f05be 0x1642318c59001a 0x217401d40598132)) (q (w 0x340228018810f 0x1660198058808b 0xec204cc189070d 0x2c3404c80a3822a) (w 0x640c482130baa 0x62401b4099801a 0x50a01bc00d0032 0x4da052c369021e)))) (q (q (q (w 0x24a053c09300da 0x1ac15c4007800e 0x1ae0c4809300da 0x5a01bc03700b1) (w 0x1b6231809900be 0x225c1b4862f12c5 0x9202dc05b0d26 0x6240d980a7022a)) (q (w 0x1c8402d800d0032 0x26423180170e4e 0x1a7a012c03700b2 0x5c03e80a500da) (w 0x19b202dc4630132 0x1c146801d052a 0x6cc02d806b0126 0x3400c8189042e))) (q (q (w 0x5c01280c7006e 0x1e23180590132 0x1c742d6848b0035 0x3400c80070e8e) (w 0x32003c0590132 0x16404c80370202 0x19f434e4007800e 0x16ac3c180711066)) (q (w 0x1e0438e86e3008a 0x3400c8037000e 0x118c02c8099002e 0x6e2e586e2800f) (w 0x7f40a98187058d 0x640c48577004e 0x6200ec007001a 0x74003800d1412))))))) (q (q (q (q (q (q (w 0x14c504802e803b 0x1c0068019003a 0x6403b8006803b 0x1e22f801d001a) (w 0x1c4e5400d96d6 0x7600389c48033 0x11b2012c0071399 0x10a013c35f0892)) (q (w 0x96c2c3802f82de 0x340be4037804e 0x1cf432d8732808b 0x1660f5815e80a7) (w 0x1a9a02dc33b18b1 0x1c508406b81c2 0x1c60038c3880db 0x16fa03bc58d0cd5))) (q (q (w 0x256203ec00701aa 0x1f419d409387ce 0x1b0c0a380668133 0x228c530837d0072) (w 0xc9458040398886 0xe421d843d0716 0x15462c80e1024e 0x3f447f85bf0132)) (q (w 0x40c370879b04fa 0x289c3534039800e 0x114c61c806d02fa 0x1e9c37080390f12) (w 0x1c141827d0206 0x19e03b87a08073 0x1cfc08880250072 0x31c02d4039800e)))) (q (q (q (w 0x94c428805b816e 0x9f401c87a70e36 0x44407e873f0502 0x1b649785168073) (w 0x37a03bc0070209 0xf6c45182eb0a52 0x26403e8a4b128a 0x1f600381d90b7e)) (q (w 0xde411a88fd023d 0x1e2461c80af02fa 0x1c276873f00fa 0x196c22a89ba8133) (w 0x15600385bf00aa 0x1b0c08f80f30d21 0x1e2461c80a102fa 0x26fc1ae832500aa))) (q (q (w 0x26462c82f11382 0x1efc42b88330c5e 0x1cfc0a085a90b56 0x19c00384ed0f36) (w 0x94199873f0f4e 0x19e00380390222 0x25f41ee844300d1 0x2c8c3ca40999646)) (q (w 0x202050c3e701d6 0x110c22b846b0692 0x10043c4832901be 0x1b0c01083dd080e) (w 0x2dc06380b918b2 0x1dbc394825300da 0xe4033873f0f4e 0xcac42240398222))))) (q (q (q (q (w 0xcec172842301aa 0x1c0dd816080cf 0xd6c192805480db 0x1efc42b88330c5e) (w 0xad202ac5a90b56 0x26842b7815d14fe 0x17b43178a6d00a6 0x187c39e86e70e6a)) (q (w 0xd6c46a89ba80a7 0x5f4029889710ba 0x3c4049873900da 0x9ec39b873d0c3e) (w 0x1c07e806718b2 0xc9442b803480a7 0x1cdc0a180610b52 0x3f40338c5904f6))) (q (q (w 0x12c0024035800e 0x164e0835b065e 0x185402880f3024d 0x314032817d000a) (w 0x14c01a809517ca 0x3f40338c5904f6 0x1cdc37387350666 0x1cf4199807c806b)) (q (w 0x2ac13585168097 0x245422980b701a2 0x12c30f80af00e6 0xe401a833303b2) (w 0x12e00380250222 0x1cf430f80550281 0x14e62c827b0e6e 0x185c19380030b11)))) (q (q (q (w 0x270419781330c0e 0x20cc2d48857137e 0xf8402ac13f0b56 0x1cdc39a813d07d6) (w 0x18f434a406784f6 0x47412781550156 0x15b459d406d800e 0x5f403682df180a)) (q (w 0x1efc46485ed00ca 0x2f940a087370b56 0x12c62c805300ce 0xe4012873d006a) (w 0x1201ac1110666 0x158401a404b818a 0x13c06540358072 0x15a45304053819e))) (q (q (w 0x1ccc02984690242 0x14e22187130e7a 0x114c05588271901 0x2cc05b832b00a6) (w 0xe4012833b05ca 0xd4389873d0222 0x322a029c00701fa 0x316439e873301e2)) (q (w 0xba42ec846880cb 0x31341c582bb1456 0x19e0038afd08a6 0x5ec2c481590c39) (w 0x189c4268bf904f6 0x320407f85e30bda 0x19403380ab0d96 0x3f40298c59018e)))))) (q (q (q (q (q (w 0x1b9c39781110072 0x1c4c01287370e7a 0x4a029c0350756 0x153c04883dd0642) (w 0x5cc3e980e30b02 0x16a405582a10ad2 0x4fc28b88030276 0x1b9c39a872f0072)) (q (w 0xeac38987370e7a 0x9401a811100a6 0x37c22b86ca80cf 0x100439983291202) (w 0x8435783dd080e 0x44403380b70172 0xeac389872f0072 0x93c5a74067806a))) (q (q (w 0x1f4c42b8481011a 0x16a4055856902e6 0x26f44c685171006 0x19c62c8065018e) (w 0x1cdc38983ab00a6 0xd401c872f0e7a 0xe42b08007004a 0x25141bb403593ca)) (q (w 0x46a01cc00703b2 0x20cc304835905de 0x50c34185ab064e 0x196003808480a7) (w 0x27d2033c00713c5 0x55c08e406d85ba 0x11ec49d838480fb 0x9fc4094085800e)))) (q (q (q (w 0x262046c3cf028a 0x18bc04c40918ebe 0x29607e805a8127 0x1efc3ca862f0121) (w 0x282048c14310be 0x1efc3cc88570c5e 0x3164371885f0b52 0x29414080330122)) (q (w 0x1e02048c5630506 0xa0c052809110be 0x1b0a048c5630502 0x76445180670802) (w 0x19c52582fe80cf 0x16c0ec8021128a 0x2dc44580b9004a 0x158c00380c718b2))) (q (q (w 0x264418405b8ac2 0x1efc3178563011a 0x19e2b1838f027e 0x215c04680a117dd) (w 0x4fc3df862f0b52 0xcc0be806718b2 0x19c1d7808c80cf 0x5f401f809100b6)) (q (w 0x10ca02dc025001a 0x15c62c886f0252 0xcc02d871d0e46 0xcea02dc03f0ac6) (w 0x7402d406781fa 0x3dc069854c80b7 0x2dc0638c590222 0x1ce4019873d0e66))))) (q (q (q (q (w 0x1c4c006817d02ee 0x9402d8737007e 0x134029408d800e 0x32ac34183a70662) (w 0x23407b8bf50866 0x5dc39c87330e6a 0xfc389800d02fa 0x14e012805b0e6e)) (q (w 0x75c0d084e10301 0x5dc0a085ab0b9e 0x4440338c3902fa 0x31c05c8c590d5e) (w 0x9439b872f016e 0x16c029803f0e26 0x1c40294067800e 0x68c001820e80a7))) (q (q (w 0x20e42e185d70466 0x93412b85a90afe 0x5dc41b81431956 0x19c088805302fa) (w 0x9439b86e70e6a 0xcc39e803f0e26 0x4440f3405380b6 0x3164203847d08f2)) (q (w 0x14c063821f07ca 0x1c01f87130e5e 0xb6c07986ae80b7 0x5f40bb88bf1096) (w 0xcc39e805b001a 0xfc39787370e26 0x3162006c053004a 0x2dc07781290072)))) (q (q (q (w 0x16e0298025007e 0x5e40be821b024d 0x1584012837716d6 0x3bc006856300b6) (w 0x267a033c00700a6 0x11e407e83dd04f6 0x940a884530ffa 0x1c6003805301de)) (q (w 0x1c603881030101 0x2141ee838300e5 0x692040c00708f2 0x204228807917d6) (w 0x3bc012815701e6 0x4fc2d5883300a6 0x16c0338c5900e2 0x206003800d0ac6))) (q (q (w 0xfcc13d816b08d1 0x4fc2d488570102 0x940338c5900e2 0x342b1805b0066) (w 0x206032869280cf 0xbc409e8aed07ba 0x15c3648c590206 0x19c39087230062)) (q (w 0x14c012803f01de 0x36006856300b6 0x1cdc357829f15e9 0x19e62c8033004a) (w 0x19c0388023027d 0x9ec234871b18b2 0x1f45478c5907e6 0x14c012803f00b6)))))))) (q (q (q (q (q (q (q (w 0x3bc0888033001a 0xcf4544803a801b 0x11e423d808507ba 0x45a011c007007e) (w 0x2b82029c0070732 0x1b6c34786d903da 0x19e00383da80b7 0x1102038c00708ed)) (q (w 0x1c4a74085800e 0x2460038b2e811b 0x6fa04cc0071251 0x1c2df40a1800e) (w 0x29e003828e814b 0x48a054c0071761 0x1c12740ab800e 0x31600383cc815f))) (q (q (w 0x3d203fc00700fd 0x1c09540cb800e 0x356003812e81a7 0x1e206cc0070211) (w 0x1c2844079800e 0x38600380e881bf 0xc2a003c0070165 0x73c05540b3839e)) (q (w 0x11e0e780468157 0x280a071c1cf0299 0xdfc34f40e589be 0x1d7c0f181e901b2) (w 0xcc006803481b3 0xce0a7807e801b 0xd654c806d07dd 0xe6a036c3df0081)))) (q (q (q (w 0x77a03fc16d094a 0x9c01740e989ba 0xbe0528842804f 0x32035c06b0f35) (w 0x149c00640a584ee 0x3be0d6800c81d7 0x32078c1130019 0xa3400640f58552)) (q (w 0x3fe05281a281ef 0x32080c2130019 0xbf40064103854e 0x2ce059800c820b) (w 0x32084ca930019 0xc74006410b862e 0x26604c800c821b 0x32087cb5b0019))) (q (q (w 0x7c00641118672 0x44e588800c803f 0x32054c0a90019 0xec40064115873a) (w 0x2960528580822f 0x32064c0c90019 0x3e4006402d805a 0x4661df800c81f3)) (q (w 0x32083c1070019 0x62c00640298052 0x37e06f800c8237 0x3208ec2650019) (w 0x36c00640a38146 0x26004800c81b7 0x1c9c39482ab0d91 0xf9c043862e801b))))) (q (q (q (q (w 0x199c3cc408792c6 0x4a043c237010e 0x2d60ec80b501a6 0x21bc1f3869b0f31) (w 0x1e2201dc0170076 0xbc331406b80d6 0x1ca415182b4805f 0x34e38a80310d92)) (q (w 0x8208fc14b147d 0x48605b8be7080a 0x195a091c2530035 0x1efc46485ed0a0a) (w 0x2c5c0cc41258b56 0x1243084127802e 0x31c5f64049809a 0x157c39486710f36))) (q (q (w 0x424022800108ce 0x147c1e7404d803a 0x2e1c0bb80c706c2 0x59c1e541098e52) (w 0x119c084879a8253 0x3f4022855f0002 0x1a92026c025009a 0x2a4364410981e6)) (q (w 0x25f422683250886 0x2a631c86151606 0x1df40af861513cd 0x1e843a986710f12) (w 0x157c3cd86f70f26 0x94026803f008a 0x143e7412b8002 0x189c00a8247071a)))) (q (q (q (w 0x57c08e83530c2a 0x1d4c3388b870192 0x2843cd86f70f26 0xfc2af870108ce) (w 0x94000804d008a 0x1a9c07985c0800b 0x2e345c3802b0182 0x1c2c23387530ce2)) (q (w 0x14022855f0e02 0x13401f80010256 0x105a000c01d004a 0x1601381e5006e) (w 0x12a00ac5ed0c5e 0x812015c09505e2 0x1b0201bc0eb01ea 0xbc4094404b8212))) (q (q (w 0x1c54423874a809b 0x3f408b40958d62 0x1e52050c0010282 0x1e7c35e877700f6) (w 0x11400081010192 0x2324074819080f7 0x16ac0b181a10446 0x50c45f89091052)) (q (w 0x1140f5848f0002 0x50c05f85a88183 0x32600087150ea2 0x38c45a84b50fed) (w 0xa6c27980450112 0x2fc39140898002 0x22ec2d481eb0f3e 0x32400080450286)))))) (q (q (q (q (q (w 0x2241428019017f 0x1ca2044ca9f17ce 0x18dc5f483af0152 0x25413c88110bee) (w 0x400480450112 0x10a407880068193 0x1c5435887f50886 0x1e00080090e8e)) (q (w 0x22fc3df8093075d 0x24e00080450286 0x76401080770bb5 0x7ac0008093016e) (w 0x1c0008009008a 0x9a003c0890192 0x92c3df862f0b0e 0x1d4c04a882504aa))) (q (q (w 0x1d243a387150d62 0x143cd40278dd2 0xebc0bb86bb0f16 0x18bc2f688bb106e) (w 0x1ca2049c1430f7e 0x1c7c38e86ad000a 0x17b4317806f0126 0x50c2d587bf0b9e)) (q (w 0x2a5434940059176 0x13b402281e303d2 0x1e00e80068127 0x1aea002c0050089) (w 0x20e40228251009a 0x1ab2064c90f10ae 0x324041c71d0106 0x2f9c00281430b52)))) (q (q (q (w 0x1140138007002e 0xc07f40058112 0x16cc11985c7014a 0x5dc2d48cab1072) (w 0x954083824b104a 0x1c54358874b012a 0x11400086e90e92 0xc44ad86c88007)) (q (w 0x53c06c40078e52 0x5dc41784ed00ba 0xacc00388371062 0x303c45d87bf0bda) (w 0x2f9a003c14304f2 0x114003810700ae 0x22400280030002 0x3240d386b6800f))) (q (q (w 0x113c038402784a2 0x3b4049837f081e 0x34c0f581e90e46 0x16a43df85ed004e) (w 0x4840fa80450286 0xc00381f50002 0x19a001c0050112 0x76409a8841005a)) (q (w 0x35c3a280ab0232 0x1ac43a580450002 0x1600180250e8e 0x1b5435486d70029) (w 0xadc14a811501e2 0x1efc2f6895b0566 0x2842d585cf00de 0x2ca003c0450002))))) (q (q (q (q (w 0x1a00ac0450002 0x406d8015048e 0x160018005004a 0x408c81350071) (w 0x44c07e8054800f 0xf2c57a83650746 0x1d1458b80bb1382 0x1ac43a48101000e)) (q (w 0x1400e874d0e96 0x20cc2d488570002 0xc01280a10b56 0x1a84019807a800f) (w 0x204446888230012 0x1efc2f68015048e 0x1c00080450142 0xc002801d004a))) (q (q (w 0x1603b87808007 0x2e5417284cb0159 0xfc01083210122 0x1e00081d90006) (w 0xc05c81030235 0x1dc0964027808a 0x940ec8005004e 0x15c000801d0012)) (q (w 0x9e0008003007e 0x215c1f482190611 0x1e02016c8c70b52 0x215c487802d009a) (w 0x11446385a91072 0xb6001803f002e 0x1ae45fa84430189 0x5c01686bd0d76)))) (q (q (q (w 0x740418003007e 0xfc0138be7002e 0x1a013c0250006 0x443c83770806) (w 0x140a003c027004a 0xdac0e1850501ca 0xf8c032869f057e 0xb63ca804507ba)) (q (w 0x12b407f85c50c99 0xdac4b085050092 0x246c032869f057e 0x2b041c582ed00e6) (w 0x1e6c3ca802d132e 0x173c464801d0a8e 0x11446385ab1066 0xce0268044805b))) (q (q (w 0x20e442b890f005a 0x11446385a9032e 0x215c4878032805b 0xb42d486bb1072) (w 0x2f9c00b80270286 0xc012803f000e 0xf7433e8080805b 0x50c2d58af51066)) (q (w 0xb435687210e46 0x2f9c00b8027003a 0x94001803f000e 0x277c0de822e804f) (w 0x1e641f6825911ce 0x215c41c87d30f36 0x13f41978040805b 0x270445f883707c6))))))) (q (q (q (q (q (q (w 0x5dc0308af50272 0x16ac4878833005a 0x402281430b52 0x1c5f38027002e) (w 0xb60128003007e 0x192c1e485490271 0xbc450b801b0c4e 0xb436086bb02ee)) (q (w 0x1c5f38017008a 0x9c0128003007e 0x1c845a88af4805b 0x5c013802d0d5a) (w 0xc01f8025000e 0x2dc30c808e8007 0x240348099000f 0xc20681d90042))) (q (q (w 0x7ac45f40278002 0xb63a383af0f06 0x23a2019c42917e9 0x8243ca86e30f9a) (w 0x7ac1b381248073 0x91c2ae84a50286 0xce01981eb1176 0x22fc0b482490439)) (q (w 0x1e3401c80418036 0xcc3a686f11062 0xce0228001005a 0x29c07e84330161) (w 0xcc1ee8a990652 0xc02280c7005a 0xce0128027002e 0x1ca4391844d0305)))) (q (q (q (w 0x1c7c38a86c90e3a 0xce02280330dca 0x126093838b00ed 0x12940a183670115) (w 0x7ac45d82470aba 0xb401280450092 0x31c0128027008a 0x102026c027002e)) (q (w 0x20c43c68039018e 0x114000874d0de2 0x10622b80de8073 0x9c00b804d0071) (w 0xcc0208a99004a 0x16405440278006 0x1c5438e87290e46 0x11401386e50e3e))) (q (q (w 0x28c0668012804f 0xc080819d0232 0x26400940338002 0xecc0ec80630083) (w 0x4a2026c0010006 0x16a4313864b1072 0x1d2c58b86e3142e 0x9a02ac0c7008a)) (q (w 0x1a2013c033003a 0x2640018021000e 0x23a2003c00103b2 0x33c03382eb032a) (w 0x3f405a801308fe 0x140038401011a 0x764004804f0132 0x9c0018001000b))))) (q (q (q (q (w 0x22fa003c025008a 0x7ac45d825317de 0x31c01680490013 0x5c01c8017008a) (w 0x1e0138025000e 0x7ac5bd8297002d 0x15c39387230e42 0x11400387150e3a)) (q (w 0x1e01380250002 0x4e3a8805f0e95 0x5d445d80e70a9d 0x1e6412983e70cda) (w 0x16a43e980fb12ca 0xf22016c0c70286 0xbc409c883700da 0x3541af802d02ee))) (q (q (w 0x215c487803b0716 0x31c02281430b52 0x31c27c8013002e 0x9c0038a8f002e) (w 0xebc41b4013804a 0x11406380130b5a 0x9c0038a8f002e 0x7443374013804a)) (q (w 0x502016c57b08d6 0x18bc40288970056 0x161c021403b8c72 0xb4130825d0076) (w 0x21bc390805f0e52 0x1c7c38a871d0e4e 0x2a3c00b80130dca 0x1e0038027004a)))) (q (q (q (w 0x1d1c3a6842912f9 0x4e2f6862f0566 0xa5400987bf0141 0x91c08b80f10222) (w 0x28c00e802f0052 0x9401380070232 0xa8413340078002 0x22fc41488bb02e2)) (q (w 0x4e00180dd008a 0x13400b80550e29 0x47c2104027804a 0x3cc20c8045007a) (w 0x112c45f40298006 0x1c00180f3008a 0x6842708034805b 0xb400d8cab048e))) (q (q (w 0x114063802902ee 0x1c00180250002 0x1854015863c8053 0x14415180130057) (w 0x1c8434986c903d2 0x1b9438f87290062 0x151c02280270052 0x1c00180f3004a)) (q (w 0xe2009c04d002e 0x2606380450012 0x112c023807f15dd 0x1d3400080450d2e) (w 0x23242e7800301e6 0x1c5406381430b56 0x1c00c8a9f002e 0x94c0608470804f)))))) (q (q (q (q (q (w 0xa600980c7017e 0xa8c44a816d097d 0xc439186c903d6 0x6401380290e52) (w 0xa6c2798a9f002e 0x4c0038001008a 0x129c079883c8033 0x1d2c0bb80030e9a)) (q (w 0x292013c0450e2a 0x7840cb824d013a 0x31c371801b8036 0x9c5478017024e) (w 0x1d2437480070002 0x1d2c0bb80130ea2 0x9e02287150032 0x101c0ec80530081))) (q (q (w 0xa60018001077a 0x48c45f81e90095 0x2bc079842102ee 0xc06e80c70012) (w 0xac53a4009808a 0xa8c079869300a2 0x1ca401887210d92 0x11400486e50e3e)) (q (w 0x9c01480170006 0x2600980070032 0x2c5c20380d10041 0x72403a8751012e) (w 0x11fc07c80ef0222 0x17b400a8247021a 0x2842d487bf121e 0x94000801d0006)))) (q (q (q (w 0x1e00380090066 0xc0038153003d 0x18bc342805a8013 0x1b8c2d587bf0b9e) (w 0x113401d80c28027 0x1a4c39086c90326 0x5c04d80130dca 0x74026806b046e)) (q (w 0x1c01f8003021e 0x560228009004a 0xc000800500ad 0xfc0128015008a) (w 0xe2c0654005800e 0x8dc009808701e2 0xfc02280090136 0x152a009c025000e))) (q (q (w 0x4c391872110de 0x5c04d801500d6 0xfc0228009000a 0xda002c025000e) (w 0x4e00380030292 0x199a00ccc7d1469 0xebc06386e30036 0x1dfc37687810f0e)) (q (w 0x11400480010032 0x540128a8f002e 0x1c0028013007e 0x3401d805e8013) (w 0x1b9438e87270e42 0x9454780170012 0x14009803f002a 0x3bc07b4005800e))))) (q (q (q (w 0x91c4dc820b0206 0x1e44b4831b013e 0x8c228844f123e 0x4c37185a910ae) (w 0x2f401f801700fa 0xc079800102ae 0xa5a004c007000a 0x1c9c390836b03da)) (q (w 0x38402286930e46 0x3cc05e801700fa 0xc000800502ae 0x940048007007e) (w 0x2001c2d90003 0xb5c00040058016 0x261708000800f 0x2005c00f0001))) (q (q (w 0xb54000400d8022 0x1c03b875a801f 0x14005864f0002 0x31c1e7400d801a) (w 0x884116820b0eae 0x3f43b7855f0602 0x1c0008025010a 0x5dc00780090006)) (q (w 0x1dbc2af81050216 0xc00680250ebe 0x4003800b000a 0x1d008a) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h39 h55 h59 h61 h79 h86 h90 h95 h109 h117 h123 h126 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1218,Z2253,Z3637⟩,⟨Z388,(R u61 Z1466 61),(R Z2513 u53 53),Z3871⟩,⟨(R u15 Z620 15),(R Z1798 u103 103),(R (R Z2881 u55 55) u64 64),Z4021⟩,⟨Z941,(R Z2058 u103 103),Z3324,Z4135⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1297 18),Z2274,Z3719⟩,⟨(R u65 Z440 65),Z1513,(R Z2645 u123 123),Z3914⟩,⟨Z690,(R u98 Z1841 98),Z2932,Z4044⟩,⟨Z1023,Z2117,Z3445,(R Z4164 u126 126)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1390 u95 95) u123 123),(R (R u109 Z2328 109) u125 125),Z3774⟩,⟨(R u15 Z525 15),(R (R Z1654 u95 95) u128 128),(R u117 Z2727 117),Z3938⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1937 98),Z2994,Z4065⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2174,Z3506,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1412,(R u127 Z2414 127),Z3829⟩,⟨Z574,(R u98 Z1732 98),(R (R Z2776 u22 22) u53 53),(R Z3960 u126 126)⟩,⟨(R Z827 u79 79),(R u39 Z2014 39),(R u63 (R u61 Z3128 61) 63),Z4095⟩,⟨(R Z1181 u95 95),Z2226,Z3577,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1228,Z2257,Z3665⟩,⟨Z402,Z1481,(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨(R Z643 u45 45),(R u34 Z1811 34),Z2904,Z4028⟩,⟨Z963,(R Z2062 u103 103),Z3333,(R Z4140 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R u109 Z2306 109),Z3726⟩,⟨(R u65 Z447 65),Z1529,Z2654,Z3918⟩,⟨Z698,(R u117 (R u109 Z1886 109) 117),Z2958,(R Z4049 u126 126)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u34 Z2132 34),Z3463,(R u117 (R u86 Z1053 86) 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1395,Z2343,Z3791⟩,⟨Z541,Z1659,(R u117 Z2736 117),Z3944⟩,⟨Z815,(R u98 Z1944 98),Z3091,Z4071⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2195 u47 47) u59 59),Z3524,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),Z1426,(R (R Z2456 u47 47) u64 64),Z3847⟩,⟨Z597,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u117 (R u86 Z2789 86) 117),Z3987⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2020 39),(R u61 Z3184 61),Z4099⟩,⟨Z1190,Z2230,Z3602,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1273,Z2262,Z3684⟩,⟨Z406,(R (R Z1497 u95 95) u125 125),Z2604,Z3900⟩,⟨(R u109 Z653 109),(R u98 Z1826 98),(R Z2910 u128 128),(R Z4033 u126 126)⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2091 109),Z3341,Z4149⟩⟩,⟨⟨Z141,(R (R Z1366 u31 31) u59 59),(R u109 Z2313 109),Z3760⟩,⟨Z486,Z1617,Z2678,Z3925⟩,⟨Z719,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4054⟩,⟨Z1063,(R u98 Z2151 98),Z3488,Z1063⟩⟩,⟨⟨(R u65 Z232 65),Z1400,(R u109 Z2357 109),Z3799⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),(R u117 Z2745 117),Z3948⟩,⟨Z819,Z1955,(R (R Z3096 u59 59) u64 64),Z4077⟩,⟨(R (R Z1150 u7 7) u31 31),Z2203,Z3542,(R (R Z1150 u7 7) u31 31)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1441 u84 84) u90 90),Z2468,Z3858⟩,⟨Z608,(R u39 Z1763 39),(R u127 Z2841 127),Z4009⟩,⟨Z924,Z2031,Z3194,Z4115⟩,⟨Z1200,Z2236,Z3616,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1282 u81 81) u90 90),Z2268,Z3703⟩,⟨(R u1 Z421 1),Z1503,(R (R Z2620 u55 55) u59 59),Z3905⟩,⟨(R Z665 u79 79),(R u98 Z1837 98),(R u61 Z2919 61),Z4037⟩,⟨(R u18 Z983 18),(R u109 Z2103 109),Z3395,Z4156⟩⟩,⟨⟨Z174,Z1375,(R (R u109 Z2323 109) u125 125),Z3764⟩,⟨(R u15 Z518 15),Z1643,(R (R Z2695 u84 84) u114 114),Z3931⟩,⟨Z723,(R u34 Z1922 34),Z2977,Z4061⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2160 98),Z3495,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1404,Z2368,Z3817⟩,⟨(R Z560 u79 79),(R u98 (R u65 Z1695 65) 98),(R (R u117 Z2751 117) u125 125),Z3955⟩,⟨Z823,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4085⟩,⟨(R Z1176 u95 95),(R Z2221 u123 123),Z3559,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u61 Z1454 61),(R Z2484 u128 128),Z3863⟩,⟨Z616,Z1782,Z2859,Z4017⟩,⟨Z936,Z2054,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4121⟩,⟨(R u86 Z1211 86),Z2247,Z3620,(R u86 Z1211 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u86 Z1222 86),Z2254,Z3639⟩,⟨Z397,(R u61 Z1467 61),(R u117 Z2525 117),Z3872⟩,⟨(R u15 Z621 15),Z1799,(R (R Z2883 u55 55) u64 64),Z4023⟩,⟨Z960,(R Z2059 u103 103),Z3325,Z4137⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1299 18),Z2275,Z3721⟩,⟨(R u65 Z441 65),Z1516,(R Z2646 u123 123),Z3915⟩,⟨Z691,Z1850,Z2946,Z4046⟩,⟨(R (R Z1048 u22 22) u53 53),(R u34 Z2119 34),Z3452,Z4165⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1392 u95 95) u123 123),Z2329,Z3784⟩,⟨(R u15 Z529 15),(R (R Z1655 u95 95) u128 128),(R u117 Z2729 117),(R Z3939 u126 126)⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1938 98),(R (R (R Z3016 u90 90) u114 114) u126 126),Z4066⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2179,Z3517,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1413,(R u127 (R u109 Z2420 109) 127),Z3830⟩,⟨(R Z586 u16 16),(R u98 Z1735 98),(R (R Z2778 u22 22) u53 53),Z3981⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2016 39),(R u63 (R u61 Z3137 61) 63),Z4096⟩,⟨Z1182,Z2227,Z3578,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2258,Z3670⟩,⟨Z403,Z1490,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z650,(R u34 Z1813 34),(R Z2906 u128 128),Z4030⟩,⟨(R (R Z964 u81 81) u84 84),Z2064,Z3335,Z4141⟩⟩,⟨⟨(R u65 Z129 65),Z1349,(R u109 Z2307 109),Z3730⟩,⟨(R u65 Z449 65),(R u86 Z1534 86),Z2670,Z3922⟩,⟨Z701,(R u117 (R u109 Z1898 109) 117),(R (R Z2959 u123 123) u125 125),Z4050⟩,⟨(R u86 Z1057 86),(R u34 Z2134 34),Z3464,(R u86 Z1057 86)⟩⟩,⟨⟨(R u1 Z212 1),Z1397,Z2344,Z3792⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),(R u117 Z2738 117),Z3945⟩,⟨Z816,(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2196 u47 47) u59 59),Z3536,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z329,Z1427,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3848⟩,⟨Z598,Z1746,(R u86 Z2795 86),Z3995⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u39 Z2021 39),(R u61 Z3185 61),Z4100⟩,⟨Z1191,Z2231,Z3613,Z1191⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1274,Z2265,Z3686⟩,⟨(R u1 Z415 1),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R u109 Z654 109),(R u98 Z1827 98),Z2912,Z4034⟩,⟨(R u18 Z972 18),Z2093,Z3351,(R Z4151 u126 126)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1367 u31 31) u59 59),(R u109 Z2315 109),Z3761⟩,⟨Z498,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2679,Z3926⟩,⟨Z720,(R u34 Z1911 34),Z2965,Z4056⟩,⟨(R u117 Z1064 117),(R u98 Z2154 98),Z3489,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1401,(R u109 Z2359 109),Z3800⟩,⟨Z554,(R u98 (R u65 Z1689 65) 98),(R (R u117 Z2747 117) u125 125),Z3950⟩,⟨Z820,(R u39 Z1959 39),Z3111,(R Z4078 u126 126)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2217 u123 123),Z3543,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1442 u84 84) u90 90),Z2474,Z3860⟩,⟨Z612,(R u39 Z1764 39),(R u127 (R u117 Z2843 117) 127),Z4011⟩,⟨Z926,Z2051,Z3196,Z4116⟩,⟨Z1202,Z2240,Z3617,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1285 u81 81) u90 90),Z2269,Z3704⟩,⟨(R u1 Z424 1),Z1504,Z2624,Z3907⟩,⟨Z671,(R u98 Z1838 98),Z2922,Z4039⟩,⟨(R u18 Z984 18),Z2106,Z3397,(R Z4157 u126 126)⟩⟩,⟨⟨Z176,Z1381,(R (R u109 Z2325 109) u125 125),Z3765⟩,⟨(R u15 Z519 15),Z1644,(R (R Z2696 u84 84) u114 114),Z3934⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u34 Z1923 34),Z2978,Z4062⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2163 98),Z3496,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z244,Z1406,Z2370,Z3823⟩,⟨(R Z564 u79 79),(R u34 (R Z1729 u2 2) 34),(R (R u117 Z2752 117) u125 125),Z3957⟩,⟨(R Z824 u79 79),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128),Z4086⟩,⟨(R Z1177 u95 95),(R Z2222 u123 123),Z3560,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u61 Z1456 61),(R Z2485 u128 128),Z3864⟩,⟨Z617,Z1792,Z2875,Z4018⟩,⟨Z937,Z2055,Z3317,Z4122⟩,⟨(R u86 Z1212 86),Z2249,Z3632,(R u86 Z1212 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u86 Z1223 86),Z2255,Z3641⟩,⟨Z400,Z1478,(R (R Z2538 u81 81) u114 114),Z3873⟩,⟨(R u15 Z630 15),(R u34 Z1801 34),(R (R Z2884 u55 55) u64 64),Z4025⟩,⟨Z961,(R Z2060 u103 103),Z3327,Z4138⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1302 18),(R u109 Z2303 109),Z3722⟩,⟨(R u65 Z443 65),(R Z1525 u22 22),Z2647,Z3916⟩,⟨(R Z694 u16 16),Z1852,Z2947,Z4047⟩,⟨(R u86 Z1051 86),(R u34 Z2125 34),Z3460,(R Z4166 u126 126)⟩⟩,⟨⟨Z194,(R (R Z1393 u95 95) u123 123),Z2341,Z3787⟩,⟨(R u15 Z530 15),(R (R Z1656 u95 95) u128 128),(R u117 Z2732 117),Z3941⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z1942 98),(R (R (R Z3017 u90 90) u114 114) u126 126),Z4068⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2191 u47 47) u59 59),Z3519,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u86 Z283 86),Z1414,Z2435,Z3831⟩,⟨(R Z588 u16 16),(R u98 Z1736 98),(R u117 Z2782 117),Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2017 39),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4097⟩,⟨Z1187,Z2228,Z3579,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z2259,Z3680⟩,⟨Z404,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u109 Z651 109),(R u34 Z1814 34),(R Z2907 u128 128),Z4031⟩,⟨(R (R Z965 u81 81) u84 84),Z2080,Z3337,Z4145⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1363 u31 31) u59 59),(R u109 Z2309 109),Z3756⟩,⟨(R u65 Z450 65),(R u86 Z1540 86),Z2671,Z3923⟩,⟨Z713,Z1905,(R (R Z2960 u123 123) u125 125),Z4051⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u98 Z2145 98),Z3465,(R u117 (R u86 Z1058 86) 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1398,Z2345,Z3794⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),(R u117 Z2739 117),Z3946⟩,⟨Z817,(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64),Z4075⟩,⟨(R u86 Z1126 86),Z2198,Z3539,(R u86 Z1126 86)⟩⟩,⟨⟨Z332,Z1430,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3849⟩,⟨Z603,(R u39 Z1751 39),(R u127 (R u117 Z2834 117) 127),Z3999⟩,⟨Z917,Z2026,(R u61 Z3186 61),(R Z4101 u126 126)⟩,⟨Z1192,Z2233,Z3614,Z1192⟩⟩⟩,⟨⟨⟨Z88,Z1277,Z2266,Z3688⟩,⟨(R u1 Z417 1),Z1500,(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R u109 Z663 109),(R u98 Z1828 98),(R u61 Z2917 61),Z4035⟩,⟨(R u18 Z974 18),(R u109 Z2096 109),Z3357,Z4154⟩⟩,⟨⟨(R Z165 u2 2),Z1369,(R u109 Z2317 109),Z3762⟩,⟨(R (R Z510 u66 66) u90 90),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2681,Z3927⟩,⟨Z721,(R u34 Z1917 34),Z2966,Z4057⟩,⟨(R u117 Z1065 117),(R u98 Z2157 98),Z3491,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1402,(R u109 Z2362 109),Z3813⟩,⟨Z558,(R u98 (R u65 Z1692 65) 98),(R (R u117 Z2748 117) u125 125),Z3952⟩,⟨Z821,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3112,Z4081⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2218,Z3546,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1444 u84 84) u90 90),Z2476,Z3861⟩,⟨Z614,Z1780,(R u127 (R u117 Z2847 117) 127),Z4013⟩,⟨Z934,Z2052,(R Z3203 u64 64),Z4118⟩,⟨(R Z1205 u22 22),Z2241,Z3618,(R Z1205 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1286 u81 81) u90 90),Z2271,Z3706⟩,⟨(R u1 Z426 1),Z1510,(R Z2641 u123 123),Z3909⟩,⟨Z680,(R u98 Z1839 98),(R u61 Z2930 61),Z4041⟩,⟨(R u18 Z985 18),(R u109 Z2109 109),Z3399,Z4162⟩⟩,⟨⟨Z185,(R Z1388 u95 95),(R (R u109 Z2326 109) u125 125),Z3771⟩,⟨Z522,Z1646,(R (R Z2697 u84 84) u114 114),Z3936⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1932 98),Z2989,Z4063⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2166,Z3498,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z249,Z1407,(R Z2381 u126 126),Z3826⟩,⟨Z565,(R u98 Z1730 98),Z2753,Z3958⟩,⟨(R Z825 u79 79),Z2011,(R (R Z3122 u123 123) u128 128),Z4091⟩,⟨(R Z1179 u95 95),Z2223,Z3572,(R Z1179 u95 95)⟩⟩,⟨⟨Z384,(R u61 Z1457 61),(R Z2486 u128 128),Z3866⟩,⟨Z618,(R Z1794 u103 103),Z2878,Z4019⟩,⟨Z938,Z2056,Z3318,(R Z4123 u126 126)⟩,⟨Z1216,Z2250,Z3633,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u86 Z1224 86),Z2256,Z3661⟩,⟨Z401,Z1479,(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨(R u15 Z632 15),(R u34 Z1810 34),Z2898,Z4026⟩,⟨Z962,(R Z2061 u103 103),Z3328,Z4139⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1306 18),(R u109 Z2304 109),Z3724⟩,⟨(R u65 Z446 65),(R u86 Z1528 86),Z2652,(R Z3917 u126 126)⟩,⟨(R Z695 u16 16),(R (R Z1877 u45 45) u53 53),Z2948,Z4048⟩,⟨(R u86 Z1052 86),(R u34 Z2128 34),Z3462,(R Z4167 u126 126)⟩⟩,⟨⟨(R u1 Z199 1),Z1394,Z2342,Z3789⟩,⟨(R u15 Z531 15),(R (R Z1657 u95 95) u128 128),(R u117 Z2733 117),Z3943⟩,⟨Z814,(R u98 Z1943 98),Z3071,Z4070⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2193 u47 47) u59 59),Z3521,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),Z1418,Z2446,Z3832⟩,⟨Z593,(R u98 Z1739 98),(R u117 (R u86 Z2783 86) 117),Z3985⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2019 39),(R u61 Z3183 61),Z4098⟩,⟨Z1189,Z2229,Z3582,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1260,Z2261,Z3683⟩,⟨Z405,(R (R Z1496 u95 95) u125 125),Z2594,Z3896⟩,⟨Z652,(R u34 Z1815 34),(R Z2909 u128 128),Z4032⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2089 u45 45),Z3339,Z4147⟩⟩,⟨⟨Z139,(R (R Z1364 u31 31) u59 59),(R u109 Z2311 109),Z3758⟩,⟨(R u65 Z452 65),Z1606,Z2673,Z3924⟩,⟨Z718,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z4052⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u98 Z2148 98),Z3467,(R u117 (R u86 Z1059 86) 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1399,(R u109 Z2356 109),Z3795⟩,⟨Z547,(R u34 (R u1 Z1668 1) 34),(R u117 Z2742 117),Z3947⟩,⟨Z818,(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64),Z4076⟩,⟨Z1129,Z2200,Z3540,Z1129⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1439,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3854⟩,⟨Z605,(R u39 Z1752 39),(R u127 Z2837 127),Z4005⟩,⟨Z922,Z2030,(R u61 Z3187 61),(R Z4102 u126 126)⟩,⟨Z1199,Z2235,Z3615,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1280,Z2267,Z3697⟩,⟨(R u1 Z420 1),Z1501,(R (R Z2619 u55 55) u59 59),Z3903⟩,⟨(R u109 Z664 109),(R u98 Z1836 98),(R u61 Z2918 61),Z4036⟩,⟨(R u18 Z981 18),(R u109 Z2102 109),Z3359,Z4155⟩⟩,⟨⟨Z172,Z1370,(R u109 Z2320 109),Z3763⟩,⟨Z512,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2690,Z3929⟩,⟨Z722,(R u34 Z1918 34),Z2969,Z4059⟩,⟨(R u117 Z1069 117),(R u98 Z2158 98),Z3493,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1403,(R u109 Z2364 109),Z3816⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1694 65) 98),(R (R u117 Z2750 117) u125 125),Z3953⟩,⟨Z822,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4082⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2219 u123 123),Z3553,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1447,(R Z2482 u128 128),Z3862⟩,⟨Z615,Z1781,(R u127 Z2850 127),(R Z4015 u126 126)⟩,⟨Z935,Z2053,(R u127 Z3260 127),Z4120⟩,⟨(R u86 Z1210 86),Z2242,Z3619,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1290 18),Z2272,Z3716⟩,⟨(R u65 Z434 65),Z1512,(R Z2642 u123 123),Z3912⟩,⟨Z681,(R u98 Z1840 98),(R u61 Z2931 61),Z4042⟩,⟨(R u18 Z986 18),Z2114,Z3434,Z4163⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z1389 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3773⟩,⟨(R u15 Z524 15),Z1649,(R (R Z2699 u84 84) u114 114),Z3937⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1936 98),Z2990,(R Z4064 u126 126)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2170,Z3505,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z262,Z1411,(R u127 (R u109 Z2411 109) 127),Z3828⟩,⟨Z573,(R u98 Z1731 98),Z2767,Z3959⟩,⟨(R Z826 u79 79),(R u39 Z2013 39),(R u63 (R u61 Z3125 61) 63),Z4092⟩,⟨(R Z1180 u95 95),Z2224,Z3575,(R Z1180 u95 95)⟩⟩,⟨⟨Z386,(R u61 Z1465 61),Z2488,Z3868⟩,⟨(R u15 Z619 15),(R Z1795 u103 103),(R (R Z2880 u55 55) u64 64),Z4020⟩,⟨Z940,Z2057,Z3321,Z4133⟩,⟨Z1217,Z2252,Z3635,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
