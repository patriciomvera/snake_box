import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (lf 155659) (lf 133603213631667) (lf 14832722075) (lf 3318163)) (node (lf 114910844559501) (lf 1548349) (lf 1071984270166999238) (lf 133051108442136)) (node (lf 1946378251) (lf 5436416009) (lf 13724936101522781798484) (lf 13087801408)) (node (lf 127005875298439) (lf 5973385237) (lf 3408159) (lf 127005875298439))) (node (node (lf 13355786375) (lf 1396146674501828630) (lf 15101305045) (lf 3309933)) (node (lf 10403094675) (lf 139101174472861) (lf 16040960227) (lf 136349911810076)) (node (lf 51131384569869) (lf 6241755211) (lf 1693419987324829752) (lf 1966147)) (node (lf 11745452171) (lf 1540279456911376406) (lf 3359023) (lf 11745452171))) (node (node (lf 1812045835) (lf 66524279136281) (lf 9298167940976408625308) (lf 3309947)) (node (lf 47832447000599) (lf 581699) (lf 16175177933) (lf 13087653934)) (node (lf 2342934) (lf 5436432455) (lf 139104664527069) (lf 126458870415456)) (node (lf 97318524510375) (lf 66526426882121) (lf 3350935) (lf 97318524510375))) (node (node (lf 112159850864778) (lf 4094124075) (lf 13060808269526108487714) (lf 126453501706256)) (node (lf 963870386017198214) (lf 1630279) (lf 7852679251) (lf 16107618358)) (node (lf 352291) (lf 132506252353681) (lf 3326211) (lf 16913399932)) (node (lf 132503030849681) (lf 136903762043033) (lf 3359055) (lf 132503030849681)))) (node (node (node (lf 1204359) (lf 1548467) (lf 122060556353738) (lf 3514795)) (node (lf 7674638247921714299016) (lf 35738221912093) (lf 1071983720075411622) (lf 95667980976156)) (node (lf 10404224881745549475850) (lf 15638012103) (lf 139104664576213) (lf 126456722931776)) (node (lf 126456052375686) (lf 14564368595) (lf 3522847) (lf 126456052375686))) (node (node (lf 11208417415) (lf 101717107859607) (lf 16980353237) (lf 3309941)) (node (lf 12013756563) (lf 1441187618913452080) (lf 15906660523) (lf 12885426211)) (node (lf 86322065875085) (lf 6241755149) (lf 136905573990584) (lf 16643981379)) (node (lf 4094009387) (lf 122610110881943) (lf 3522863) (lf 4094009387))) (node (node (lf 10403029131) (lf 12953526455) (lf 1843297) (lf 3383707)) (node (lf 5838659591) (lf 1630403) (lf 1974511) (lf 16107552814)) (node (lf 123705863938201) (lf 22414966854) (lf 139104597409980) (lf 138553498501216)) (node (lf 1071953480082866318) (lf 66526963769417) (lf 3506497) (lf 1071953480082866318))) (node (node (lf 79174434898054) (lf 3959775259) (lf 860261) (lf 138548129792016)) (node (lf 10330573028832560988168) (lf 127008023060679) (lf 7718330419) (lf 105565599039546)) (node (lf 1315106069726691362) (lf 12470512450370236071954) (lf 3514795) (lf 1315106069726691362)) (node (lf 131953275027600) (lf 136904298930377) (lf 3539279) (lf 131953275027600)))) (node (node (node (lf 1597587) (lf 1515669) (lf 122059885199514) (lf 3359079)) (node (lf 1204243) (lf 12953559227) (lf 136905372803303) (lf 10469531676)) (node (lf 10537361547) (lf 15638143177) (lf 16980582645) (lf 138551351017536)) (node (lf 3825606697) (lf 16443449557) (lf 3260709) (lf 3825606697))) (node (node (lf 9740205152083120300038) (lf 101167352037526) (lf 16980353181) (lf 3424633)) (node (lf 10537345173) (lf 106115557171377) (lf 15235375275) (lf 1966115)) (node (lf 8117288054694580748428) (lf 13758980237) (lf 942139) (lf 123159664394326)) (node (lf 7315267629) (lf 999917878962077846) (lf 3359031) (lf 7315267629))) (node (node (lf 11476787339) (lf 136902151184567) (lf 193520556769360) (lf 95667175669776)) (node (lf 100615582834823) (lf 11953940565911115726914) (lf 1958063) (lf 102266795671606)) (node (lf 106113677861009) (lf 6510223377) (lf 1958111) (lf 16643981413)) (node (lf 35737416622125) (lf 123709622509781) (lf 3195205) (lf 35737416622125))) (node (node (lf 1225023082331250700) (lf 103916399583387) (lf 57731273252903) (lf 102264782405656)) (node (lf 6789122479188201341064) (lf 1035945575462789314) (lf 133605898215603) (lf 123157785346106)) (node (lf 30239724199943) (lf 16309215443) (lf 3326217) (lf 30239724199943)) (node (lf 11289920815357025861650) (lf 9150593986187843240136) (lf 3359063) (lf 11289920815357025861650)))) (node (node (node (lf 2617434119) (lf 1098981675520901268) (lf 68725987057741) (lf 3539303)) (node (lf 3422740499) (lf 16980091067) (lf 136355549880550) (lf 10469810204)) (node (lf 837755303000948874) (lf 1486229663507824650) (lf 66528306077753) (lf 15033983072)) (node (lf 1400875) (lf 48934106587159) (lf 3309863) (lf 1400875))) (node (node (lf 110511187370119) (lf 35737953558553) (lf 123709890863261) (lf 3539321)) (node (lf 1677910035) (lf 106115490054304) (lf 129757540335786) (lf 100067235512366)) (node (lf 19193348118) (lf 15906611405) (lf 8389566525) (lf 133055269191766)) (node (lf 1360113478899417126) (lf 66526426882133) (lf 3522871) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 16711622809) (lf 1013431976714764448) (lf 13087408144)) (node (lf 118209782145159) (lf 1679561) (lf 1085498367919587504) (lf 117659958689846)) (node (lf 1008894837687255184) (lf 132505178579089) (lf 3195139) (lf 136354877866086)) (node (lf 35737416605713) (lf 136904298930391) (lf 3342661) (lf 35737416605713))) (node (node (lf 97316511015053) (lf 103366643826842) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 1646665) (lf 133605831098546) (lf 133053390143546)) (node (lf 88859811120682653817520134) (lf 8929188018558074372242) (lf 3522841) (lf 88859811120682653817520134)) (node (lf 12550824083) (lf 14967087307) (lf 3539287) (lf 12550824083))))) (node (node (node (node (lf 286739) (lf 133602945163411) (lf 14967005387) (lf 3375457)) (node (lf 97317584773257) (lf 35738222026781) (lf 1071984270166999206) (lf 136349643374616)) (node (lf 3959660571) (lf 5973286921) (lf 139104933028083) (lf 117660629778496)) (node (lf 100067236438150) (lf 7852499029) (lf 3440927) (lf 100067236438150))) (node (node (lf 10134610055) (lf 1396146674501730326) (lf 15101305037) (lf 3285391)) (node (lf 10403111059) (lf 16980091037) (lf 16040960203) (lf 138548935098396)) (node (lf 10478164998020038606868) (lf 6241787981) (lf 136905641238745) (lf 1966275)) (node (lf 12550758539) (lf 1540278906820018198) (lf 3440943) (lf 12550758539))) (node (node (lf 2885902347) (lf 66524816023593) (lf 1843423) (lf 3342715)) (node (lf 3691175955) (lf 614467) (lf 16980484301) (lf 117659421818926)) (node (lf 19193348118) (lf 183623811153990) (lf 139104664395965) (lf 16107962464)) (node (lf 97318524477583) (lf 66526426882073) (lf 3375425) (lf 97318524477583))) (node (node (lf 112160656171146) (lf 4094124059) (lf 16309346531) (lf 16107307024)) (node (lf 963870385950048390) (lf 5839069255) (lf 7852679219) (lf 133053121708086)) (node (lf 417827) (lf 1080987069898653896) (lf 3350935) (lf 136355683172466)) (node (lf 132504104607889) (lf 136904298930389) (lf 3440975) (lf 132504104607889)))) (node (node (node (lf 1597575) (lf 1466517) (lf 122060556353690) (lf 3539297)) (node (lf 7674638256168252850316) (lf 68723839311917) (lf 1908841) (lf 100066027552796)) (node (lf 102814874558611) (lf 14564335817) (lf 16980549875) (lf 16107700288)) (node (lf 3288670247) (lf 14832804051) (lf 3178789) (lf 3288670247))) (node (node (lf 13355901063) (lf 100617327796375) (lf 14832803997) (lf 3342709)) (node (lf 14161240211) (lf 175926223011896) (lf 15906463915) (lf 1597475)) (node (lf 121506840682645) (lf 14027432139) (lf 136904768684216) (lf 16644595832)) (node (lf 3020251149) (lf 122609976533143) (lf 3162419) (lf 3020251149))) (node (node (lf 11476770955) (lf 12416639129) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 5838921751) (lf 1663171) (lf 16175194343) (lf 133052584837166)) (node (lf 106113677893777) (lf 1712209) (lf 139104597278908) (lf 15435874405)) (node (lf 1071953480082833550) (lf 53332287234073) (lf 3522881) (lf 1071953480082833550))) (node (node (lf 95667109314694) (lf 11584825526706189451290) (lf 893029) (lf 85772107743256)) (node (lf 88520954929301) (lf 118210990497927) (lf 7718199347) (lf 12482797626)) (node (lf 1368103) (lf 14430150867) (lf 3547567) (lf 1368103)) (node (lf 131954281685136) (lf 123709622395033) (lf 3162451) (lf 131954281685136)))) (node (node (node (lf 106662426919046) (lf 2007225) (lf 1810525) (lf 3424615)) (node (lf 1812111379) (lf 106115557187741) (lf 132506789404873) (lf 13087506460)) (node (lf 12550643867) (lf 15638012041) (lf 16712114389) (lf 14362001475)) (node (lf 7046832169) (lf 16443482325) (lf 3309861) (lf 7046832169))) (node (node (lf 9740205152083657170950) (lf 100617260679318) (lf 139103322218709) (lf 3449251)) (node (lf 117108525703317) (lf 106115557105825) (lf 130857723248842) (lf 16241279011)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 207816020082746) (lf 14362124374)) (node (lf 4094009357) (lf 999917328870719638) (lf 3424567) (lf 4094009357))) (node (node (lf 13624270987) (lf 136901614297241) (lf 123709890961569) (lf 100065222246416)) (node (lf 118207768879239) (lf 1646787) (lf 16040911023) (lf 105565330604086)) (node (lf 123705863905425) (lf 53331750395921) (lf 1949918) (lf 16912449637)) (node (lf 26941189365777) (lf 136903762043093) (lf 3227973) (lf 26941189365777))) (node (node (lf 1225023082331250696) (lf 102816351084699) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 7969714099905612644488) (lf 963880284776317062) (lf 134156727894226) (lf 12483076154)) (node (lf 56628540203047) (lf 14430134419) (lf 3457297) (lf 56628540203047)) (node (lf 12550856883) (lf 8265118743802991411352) (lf 3424599) (lf 12550856883)))) (node (node (node (lf 9597689991) (lf 1499191) (lf 53332555702301) (lf 3211625)) (node (lf 5570224147) (lf 139100906021021) (lf 131957033582792) (lf 126454307012636)) (node (lf 1286173) (lf 1679563) (lf 1693419988130267224) (lf 1597541)) (node (lf 10994520700901422022666) (lf 48934106488855) (lf 3162411) (lf 10994520700901422022666))) (node (node (lf 110511187435657) (lf 66524816023607) (lf 139103322218653) (lf 3187075)) (node (lf 1677910023) (lf 106115489988768) (lf 130857051963562) (lf 102266258800686)) (node (lf 19193348118) (lf 14832738445) (lf 8389369917) (lf 136353804124246)) (node (lf 166029477404714) (lf 53332287348809) (lf 3211577) (lf 166029477404714))) (node (node (lf 7453250302387237781643) (lf 136902151184537) (lf 1013431976714698912) (lf 117657408552976)) (node (lf 819738705199775878) (lf 1745097) (lf 1085498367919390896) (lf 123157516910646)) (node (lf 1008911880453062808) (lf 132506252353737) (lf 3227907) (lf 138553901154406)) (node (lf 35737416572945) (lf 123709622509721) (lf 3162443) (lf 35737416572945))) (node (node (lf 97317584773263) (lf 103366643761306) (lf 131407277777123) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 5436416071) (lf 2007157) (lf 136351925076026)) (node (lf 100617059360903) (lf 1744981) (lf 3244315) (lf 100617059360903)) (node (lf 16308986035) (lf 14967087259) (lf 3211609) (lf 16308986035))))) (node (node (node (node (lf 9518817198302440800262) (lf 133603213598867) (lf 14967005339) (lf 3440993)) (node (lf 6493974569610265067656) (lf 68723839311931) (lf 8781695141208057757862) (lf 138548666662936)) (node (lf 3959644179) (lf 14027399367) (lf 136905641320661) (lf 123158187999296)) (node (lf 126456052433063) (lf 6241820693) (lf 3473695) (lf 126456052433063))) (node (node (lf 11208351879) (lf 1396146124410372118) (lf 16980386013) (lf 3482023)) (node (lf 12013723795) (lf 1581121) (lf 16040960171) (lf 12214255651)) (node (lf 10478164998020038606860) (lf 7315529805) (lf 136905574121688) (lf 16241279043)) (node (lf 102266259726474) (lf 122610110882003) (lf 3457327) (lf 102266259726474))) (node (node (lf 5033385995) (lf 66524816023577) (lf 15101321431) (lf 3391869)) (node (lf 5838659603) (lf 680003) (lf 139104396091597) (lf 123156980039726)) (node (lf 88521223381137) (lf 22415016010) (lf 139104127525053) (lf 133055940280416)) (node (lf 96218744414351) (lf 66526963769429) (lf 3440961) (lf 96218744414351))) (node (node (lf 96216999387275) (lf 3959840811) (lf 133056343859394) (lf 133050571571216)) (node (lf 1253401) (lf 6912925767) (lf 64329148424243) (lf 136351656640566)) (node (lf 811043) (lf 1008921229187940496) (lf 3449251) (lf 138554706460786)) (node (lf 105564995960976) (lf 123709622493337) (lf 3457359) (lf 105564995960976)))) (node (node (node (lf 1204363) (lf 2007219) (lf 122060556288154) (lf 3162467)) (node (lf 7674638256168252850312) (lf 68723839311901) (lf 13282128667113555558440) (lf 102265050841116)) (node (lf 10537361555) (lf 15638077641) (lf 16443662549) (lf 133053792796736)) (node (lf 3825541159) (lf 16443416787) (lf 3195173) (lf 3825541159))) (node (node (lf 13356032135) (lf 101167352135846) (lf 16980353229) (lf 3252619)) (node (lf 14161436819) (lf 175926223011888) (lf 16040878283) (lf 14362001443)) (node (lf 121508719763613) (lf 14832738507) (lf 1024115) (lf 16912449603)) (node (lf 4094042157) (lf 999917878962176198) (lf 3277107) (lf 4094042157))) (node (node (lf 13624254603) (lf 16711622839) (lf 193520556802136) (lf 85771570872336)) (node (lf 100615582834835) (lf 1728707) (lf 16175194287) (lf 136351119769646)) (node (lf 123705863938193) (lf 6510223437) (lf 139104060407996) (lf 1966181)) (node (lf 1071952929991475342) (lf 66526963769369) (lf 3547567) (lf 1071952929991475342))) (node (node (lf 1187857) (lf 103916399648939) (lf 958565) (lf 95667712540696)) (node (lf 119307817394327) (lf 127007083520135) (lf 63228563054643) (lf 13087752250)) (node (lf 30239724216359) (lf 133605092925651) (lf 3383707) (lf 30239724216359)) (node (lf 1466419) (lf 136904298930329) (lf 3277139) (lf 1466419)))) (node (node (node (lf 1105927) (lf 1548437) (lf 68725987057749) (lf 3457383)) (node (lf 3422724115) (lf 139101174472891) (lf 136904835915977) (lf 117658213859356)) (node (lf 12550627475) (lf 8560262142083443769480) (lf 16980549845) (lf 14362894422)) (node (lf 3825541129) (lf 14832803989) (lf 3326245) (lf 3825541129))) (node (node (lf 84122371432583) (lf 1515577) (lf 123709890928797) (lf 3473785)) (node (lf 954848893111279762) (lf 106115288670369) (lf 130857723248810) (lf 16643981347)) (node (lf 8117414155484147122316) (lf 15906513101) (lf 2072701) (lf 126458199326806)) (node (lf 1433647) (lf 1777753) (lf 3473719) (lf 1433647))) (node (node (lf 11476885643) (lf 12953526425) (lf 123709890896033) (lf 102264245534736)) (node (lf 118209782161559) (lf 1679555) (lf 132507057856689) (lf 12214362166)) (node (lf 123708011454617) (lf 132506252353741) (lf 3162371) (lf 16108011622)) (node (lf 35737416622121) (lf 119311441764505) (lf 3260741) (lf 35737416622121))) (node (node (lf 79724190736521) (lf 846779546229620890) (lf 1612345848116297766) (lf 10201096216)) (node (lf 7969822190145161576596) (lf 1035937878814244998) (lf 134156727894194) (lf 126456320278586)) (node (lf 56628540137479) (lf 133605092909203) (lf 3490065) (lf 56628540137479)) (node (lf 12282388627) (lf 9150593986187708924056) (lf 3473751) (lf 12282388627)))) (node (node (node (lf 10134560903) (lf 31339772698647) (lf 68725987057693) (lf 3309929)) (node (lf 5570453523) (lf 12953559197) (lf 136355080093896) (lf 16107405340)) (node (lf 51131384569883) (lf 1663115) (lf 1693419988130267192) (lf 15435874371)) (node (lf 102816082649227) (lf 1540279456911474758) (lf 3244331) (lf 102816082649227))) (node (node (lf 109960827576454) (lf 31339772715033) (lf 139103053717661) (lf 3219847)) (node (lf 3691192343) (lf 106115221553312) (lf 1639370194458083372) (lf 105564793733166)) (node (lf 19193348118) (lf 15906480269) (lf 68727329235005) (lf 138552827412566)) (node (lf 166029477404710) (lf 66526963769431) (lf 3391803) (lf 166029477404710))) (node (node (lf 86321394720907) (lf 1531963) (lf 1013431976446263456) (lf 123154966773776)) (node (lf 963853893275631750) (lf 1745101) (lf 1085498367650955440) (lf 12214640694)) (node (lf 1008911880453062800) (lf 123709085524113) (lf 3285391) (lf 16242311282)) (node (lf 106114751783057) (lf 136903762043081) (lf 3244363) (lf 106114751783057))) (node (node (lf 114909770817679) (lf 846779546229620890) (lf 128108608643239) (lf 126454038577176)) (node (lf 1269787) (lf 5973286983) (lf 68727597867123) (lf 138550948364346)) (node (lf 127005875364007) (lf 5973385299) (lf 3391773) (lf 127005875364007)) (node (lf 16308920467) (lf 14832787659) (lf 3244381) (lf 16308920467))))) (node (node (node (node (lf 1138823) (lf 1515699) (lf 14966939803) (lf 3490145)) (node (lf 7674566190327676371080) (lf 68723570860061) (lf 1071984270166769830) (lf 10469269532)) (node (lf 3959644171) (lf 14564270279) (lf 16712114419) (lf 12885729344)) (node (lf 126455515504774) (lf 7852433429) (lf 3490079) (lf 126455515504774))) (node (node (lf 13355835527) (lf 101717107957911) (lf 15101304989) (lf 3277173)) (node (lf 14161207443) (lf 35738222010417) (lf 15906660555) (lf 12482723875)) (node (lf 121506840682651) (lf 5436448781) (lf 136905574121656) (lf 16241942642)) (node (lf 3288703019) (lf 119311441748167) (lf 3506479) (lf 3288703019))) (node (node (lf 5033517067) (lf 11511308765289750265880) (lf 1827031) (lf 3416479)) (node (lf 3691175943) (lf 811075) (lf 138554573168844) (lf 126455514972206)) (node (lf 106113677893785) (lf 22415016006) (lf 139104597410012) (lf 136354475212896)) (node (lf 1071953480082866342) (lf 53332287332377) (lf 3473729) (lf 1071953480082866342))) (node (node (lf 96216999387271) (lf 3959840795) (lf 827491) (lf 136349106503696)) (node (lf 10330573028832560988180) (lf 5839052807) (lf 7718330451) (lf 138550679928886)) (node (lf 368681) (lf 1728595) (lf 3482023) (lf 138555109113976)) (node (lf 131954281685166) (lf 136903762026649) (lf 3490127) (lf 131954281685166)))) (node (node (node (lf 1597579) (lf 1548473) (lf 120960373571738) (lf 3260771)) (node (lf 7674638256168252833928) (lf 11658900734477227884572) (lf 13282196222757233557544) (lf 105563585773596)) (node (lf 102814874558603) (lf 14027399305) (lf 139104933028053) (lf 136352327729216)) (node (lf 7046766631) (lf 14832836821) (lf 3227941) (lf 7046766631))) (node (node (lf 7305658333200028598407) (lf 101167352135830) (lf 14832738461) (lf 3375481)) (node (lf 86321931657363) (lf 175926222979120) (lf 16040878251) (lf 15033172003)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 1024059) (lf 16913031292)) (node (lf 3288702989) (lf 999917878962176150) (lf 3326259) (lf 3288702989))) (node (node (lf 10403045515) (lf 106115288719513) (lf 193520556802128) (lf 9663963152)) (node (lf 118207768879251) (lf 1859779) (lf 1958119) (lf 138550143057966)) (node (lf 123708011454621) (lf 6510223433) (lf 1139544861982818492) (lf 16241279077)) (node (lf 1450033) (lf 103972048106303450790821912) (lf 3178821) (lf 1450033))) (node (node (lf 1225005488064790536) (lf 103916399648923) (lf 1892455) (lf 100065759117336)) (node (lf 119307817394313) (lf 127008023044231) (lf 134706483716307) (lf 117660227125306)) (node (lf 56628540153895) (lf 16309199059) (lf 3211529) (lf 56628540153895)) (node (lf 63225878470707) (lf 136903761928345) (lf 3342675) (lf 63225878470707)))) (node (node (node (lf 2617319431) (lf 2007229) (lf 53332555767837) (lf 3506535)) (node (lf 1812127763) (lf 12685107357) (lf 136905372803273) (lf 123155772080156)) (node (lf 12550627467) (lf 1663051) (lf 2039929) (lf 15033172035)) (node (lf 7046897705) (lf 1761367) (lf 3162407) (lf 7046897705))) (node (node (lf 110510650499207) (lf 35737953558569) (lf 139103322218701) (lf 3506553)) (node (lf 1237015) (lf 106115490054320) (lf 130857723052202) (lf 16912449571)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 8389566557) (lf 16107880534)) (node (lf 1360113478899417126) (lf 53332287348821) (lf 3506487) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 16711688377) (lf 1013431976714764496) (lf 105562780467216)) (node (lf 118209782145171) (lf 1745091) (lf 1085498367919587536) (lf 13087719478)) (node (lf 123708011454609) (lf 123709085556881) (lf 3187075) (lf 133056342933606)) (node (lf 35737416622097) (lf 123709622509769) (lf 3293509) (lf 35737416622097))) (node (node (lf 88520417992845) (lf 103366643826858) (lf 1612345848116068390) (lf 13087473688)) (node (lf 7969822186296669536392) (lf 1035945575395639430) (lf 134156727763122) (lf 16107651130)) (node (lf 88859811084653856798556166) (lf 16309182611) (lf 3424537) (lf 88859811084653856798556166)) (node (lf 16308953267) (lf 14967087315) (lf 3490135) (lf 16308953267)))) (node (node (node (lf 11208302727) (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3342697)) (node (lf 10134659219) (lf 16980123837) (lf 136355549880520) (lf 133051376877596)) (node (lf 51131384569877) (lf 5436448843) (lf 1693419988130136120) (lf 15436636262)) (node (lf 12550791339) (lf 1540279456911474710) (lf 3309867) (lf 12550791339))) (node (node (lf 1138699) (lf 66524279136297) (lf 139103053652125) (lf 3277179)) (node (lf 5838675991) (lf 1597507) (lf 16980517101) (lf 11677491246)) (node (lf 2342938) (lf 8707854109071898132620) (lf 14020088509751603462204) (lf 15033213024)) (node (lf 166029410254886) (lf 53332287348761) (lf 3277117) (lf 166029410254886))) (node (node (lf 112710479126669) (lf 4094124083) (lf 1859683) (lf 9664503824)) (node (lf 963870386017198226) (lf 116561924391106) (lf 1990771) (lf 126456051843126)) (node (lf 319523) (lf 132505178546321) (lf 3293443) (lf 16644964472)) (node (lf 132504104607919) (lf 119311441666201) (lf 3342667) (lf 132504104607919))) (node (node (lf 97316510998665) (lf 102816283967642) (lf 131407143526567) (lf 16107372568)) (node (lf 1946378259) (lf 5973352521) (lf 13724918087124272316500) (lf 12885450816)) (node (lf 127005338427527) (lf 6241820755) (lf 3359007) (lf 127005338427527)) (node (lf 102816619585683) (lf 14832787611) (lf 3293533) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7a3b4c3710759 0x1924308476b8616 0x1db6324857e8c23 0x1dc609e876f8b86) (w 0x170a2d1c6330b45 0xf3433f47738c92 0x172a3bac75f0e86 0x1dde15785cb8ad6)) (q (w 0x1de630986330b05 0x161c15785690b91 0x1df607e82788ef7 0x17143bfc6330c61) (w 0xabc3c1c51d0f03 0x1e1e18583f48f0b 0x162428f856b0c71 0x1e2e23184808f13))) (q (q (w 0x16823c6c3df05bd 0x18cc302478f8c92 0x1144318c6310f23 0x1db430147938a3e) (w 0x18ba3cbc1410f2b 0x192430147998c92 0x1e762b386148f37 0x16c23b9c7730b41)) (q (w 0x8d411747998f32 0x1e86195876a8f3f 0x16223d1c60308a1 0x1e9609f85898ad6) (w 0x7322bac6090ae9 0x5cc0dc47a7833e 0x1eae0cc827a8f53 0x168409f81bb01fa)))) (q (q (q (w 0x8c22bfc56d0afe 0x16123d6c0d102f6 0x1a723d7c5a50c4a 0xb3c25947b18506) (w 0x34c1d847b38596 0x1ede10280128f6b 0x87a2d5c63b0b55 0x1ebc09f47b98476)) (q (w 0x1df23dec1bf0f77 0xaac09f877d8502 0x15b42b385c30b0a 0x5022b6c5a10b4a) (w 0x109438845a1817a 0x12fc26b47bf8e0a 0x116c1c487a08f83 0x110c206840b08b2))) (q (q (w 0x1f0e28184f68f43 0x5023e2c4bf0965 0x1f2615687c78ede 0x4a3e5c4970a49) (w 0x182430347cd8e2a 0x113c3e8c5c90f9f 0x1f5631285e48fa7 0x179a3ebc35b08b9)) (q (w 0x1f662d385e78c12 0x113a2b2c5650b65 0x44400947db8f2a 0x191c2de47dd821a) (w 0x44c37687dc8b7b 0x1f4e3e982ac8fbf 0x4a3f0c72f0025 0x1c6400947e38e02))))) (q (q (q (q (w 0x1f9e37680128fcb 0x10ce21b843305bd 0x71a1eac3d50f19 0x159c2d2443782fa) (w 0x16962e381bd0acf 0x1e3600780110231 0x1fa616582cd0811 0x147a3f5c6490b61)) (q (w 0x1fac2e147ed8f02 0x1fc62b485b68fdf 0x17ca3f9c5870446 0x1fde2c187f58c66) (w 0x19242f847f98742 0x160a3fec62f0ff7 0x1fc411247ff8aca 0x28c07148018b0e))) (q (q (w 0x201636b80129007 0x178a2b5c56b0b51 0xd1c1d085a98fea 0x1b6411d873a900f) (w 0x5f411948098e06 0x203621682de9017 0x1b6c36c83bd0dc9 0x20463fd8602901f)) (q (w 0x161a322c6470c89 0xf8429445878ad2 0x1c1411d87469027 0x18f42c648158db6) (w 0x113a2ddc1690b76 0x4ea2b4c5690c0e 0x15742d6413b8ff2 0xb422aec59103e2)))) (q (q (q (w 0x158c2ca46078b9e 0xb442ec856382d2 0x205e28185288b2b 0x9ea40cc4450aa5) (w 0x141c294481b822e 0x207e14a8278903b 0x208613c805504ed 0xab2411c78f0c05)) (q (w 0x6743f248258fa2 0xb341d948278d8a 0x67c25b48298592 0x20b60ef82b69057) (w 0xab2417c4630969 0x19242f048318b4a 0xd1c419c6030bc3 0x4e63ff8138906b))) (q (q (w 0x20de3ad84910ec1 0x161241cc5030a49 0x124439a483b8faa 0x131426d483d8e6e) (w 0x21063ce85f4907f 0x5022d1c5a30b65 0x134c24345b38ff2 0x5f40e6484382fa)) (q (w 0xa1414186a2908b 0x1a7c14186f8908f 0xb2416784889093 0x21363bd81409097) (w 0x1d44123c5bb048d 0x213e36080128b77 0x722403c8070e05 0x1ebc0a04851833a)))))) (q (q (q (q (q (w 0xc3424e4853837a 0x1a6a42ac4db09b2 0x8ba42bc6f50206 0x137242cc0cd03fe) (w 0x1b3242dc30b0622 0x131a42ec6c3077a 0x75c1574335866a 0x21861b3841090bf)) (q (w 0x21602580510109 0x218e0cc81ed04ed 0x2196103820f04f1 0x6fa433c5c30555) (w 0x18ec2aa45a38b46 0x5a4002858b10d3 0x21b6245851c90d7 0x136a437c3cd0a3d))) (q (q (w 0x1dcc1564871839e 0x155400247738376 0x1e6429045558aae 0x8ec34145578446) (w 0x8ec35e47998472 0xa043d548738d72 0x21d6120851e8f57 0x11e2437c24110dd)) (q (w 0x14c25d487782e6 0x8ec157487980a2 0x21f625f84b490f7 0x21fe27d82810a95) (w 0x1caa440c4bf0a8d 0x2032441c7010476 0x2216204880d8852 0x1fbe15587ef0441)))) (q (q (q (w 0x2f409cc1390441 0x8342a548878482 0x104c27d854a9113 0x153410b85469117) (w 0x223e1c68378911b 0x1372448c49309ad 0xb342084893839e 0x18ec2f548958596)) (q (w 0x225e24584728bd7 0x152a2edc63b0bb5 0x75c3314899852a 0x1c3a44ec6c91137) (w 0xdc4208489f8482 0x184e31986129143 0x1a3a451c42305bd 0xb41d94287850e))) (q (q (w 0xe3c16f48a58052 0x127624e84d6914f 0x22a61e883d705bd 0xfa416f48ab875e) (w 0x1494109852a87d3 0x22be21088a2915b 0x1042458c3c30a3d 0x159c0dd48b3863a)) (q (w 0x22de0c38232916b 0x88245cc6770025 0x83c15d48bb8aca 0x21a42e748bd857a) (w 0xb7a2e7c2d1000a 0x804119486986b6 0x23062458526917f 0x1162461c20104fd))))) (q (q (q (q (w 0x151a462c45b0616 0x209422648c78722 0x23261b883ae904b 0x232e216831b0819) (w 0x11323dac3d50f69 0xc1c1d748cd877e 0x15740b448cf8766 0x1d72468c4e30abb)) (q (w 0x20ba469c53106e2 0x1fdc1cf482f899e 0x1e5422648d5827a 0x1044196840a91af) (w 0x236e05f813c91b3 0x8ba46ec20109f1 0xc1424348df83ea 0x118c27948e1861a))) (q (q (w 0x8843ff814091c7 0x239e107852891cb 0xaaa474c28d0555 0x12c413f47ed8fda) (w 0x23b624884dc91d7 0x204422848ef8aa2 0x51c15c48f18742 0xfac1f282de91e7)) (q (w 0x23de24584dc91eb 0x9141578521039e 0xfa61f183e891f3 0x9da434c35510d1) (w 0x114247dc20d042e 0x23fe09f88fd8f2a 0x40c09e490186a2 0x2fc1df87f89207)))) (q (q (q (w 0x130c259490591b6 0x242610084f4920f 0x13ca485c31d0975 0x243e231890d8a1a) (w 0x244622888330685 0x1fc611087f10bed 0x882489c28104f5 0x1ffc110491583da)) (q (w 0x24661038528922f 0x1e462f987910899 0x50248dc0cb0742 0x247e1cf891d8fee) (w 0x13da490c8fd0279 0x14141e989239232 0x249e065813a924b 0x16a494c4430d89))) (q (q (w 0x68c461492b80ba 0x24be1a78450925b 0x1aea498c52f0d9d 0x3f448249338a5e) (w 0x1b0c17286c5081e 0xfa41f3838f0cda 0x141449284f71232 0x249636382dd0d82)) (q (w 0x13da49ac29311e5 0xb4249bc2010a1a 0x24e61a685d98bb2 0x13da498c5091261) (w 0x1aec498893b83ee 0x4f2498c6b9126e 0x104c226493781fa 0x24f449b840e927b))))))) (q (q (q (q (q (q (w 0x192431986030b06 0x32c1d085f10be6 0x1b0c172885d1262 0x1b1c49284471252) (w 0x17c4253890c8be3 0x17ce01684828be3 0x12ea2f8c90f0be1 0x1e6c2d8464988be)) (q (w 0x154a2d8c221089a 0x17da3cdc4f30942 0x54c22e45f78c12 0x243612a82bc8c13) (w 0x154a487c2f50759 0x172c47444a38946 0x17342dc49258c16 0xeb401583ae8b73))) (q (q (w 0x10241c9879a9253 0x128e2f884a30be2 0x17c61d086250be9 0x243a3cdc1550571) (w 0xed4226490f9252 0x8bc01481869263 0x17c430a493d845a 0xb7c26086c88be3)) (q (w 0x128e36084a30c2b 0x13cc49fc20d09f1 0xe724a1c4631283 0x32c09e494585ca) (w 0x1b041b78614928f 0xdbc16f44a38946 0x252626485528c2b 0x1fd41cf494b8d92)))) (q (q (q (w 0x7dc27a494d8c0a 0x239c2a5494f8a0e 0x254e267855292a3 0xbca2e9c5d305a1) (w 0x25562408483005a 0x14924abc49f0901 0x140c2a349598922 0xc6c211840892b7)) (q (w 0x257e406895a92bb 0x19b249dc5071275 0x175c1684961817e 0x258e18d84088baf) (w 0x22124b2c2450555 0x18c428d49678636 0x25ae1ac84da92d3 0x11cc23c818f091d))) (q (q (w 0x123e1048548831f 0x113a4b6c50309ee 0xd44419c3451066 0x13dc0fd893292df) (w 0x161409f49338a0e 0xd1c2f2c5e50c4a 0x25b449986ce92e3 0xb9441a84509267)) (q (w 0x1b141a583bd12db 0x111c221849d0d86 0x132449986cd1296 0x24ce36384a30d92) (w 0x23c24b9c38f0811 0x32c1104975817e 0x1276264849c92ef 0x1b224bcc34b1221))))) (q (q (q (q (w 0x12b4204497b8992 0x25fe214854692fb 0x9e2492c9250899 0x122c26c49818526) (w 0x110c2a94983839e 0x261e18d82de930b 0x24ca4c4c0a50025 0x3f413f49339286)) (q (w 0x263612287ec9317 0x263e11780290459 0x11924c8c2510a51 0xb2417b4465859e) (w 0xbc616482f085ef 0xde2179c2c905e5 0xb2417a4379859a 0x228622388a085eb))) (q (q (w 0x1232447c2cd111d 0x11b4280448d88d2 0xc6616183188a03 0x13fa0cdc1610335) (w 0x58c0f844ff88da 0x12f623584bc83e3 0x5e21b4c2c506d1 0x57c0bb417982be)) (q (w 0x5960b2846082ef 0x2342230c6b50b75 0x157c00245bb88da 0x15862b080048abf) (w 0x122acc5590009 0x162c0b440058ab6 0x162e2c681688ab7 0x5a22c6c58f02d1)))) (q (q (q (w 0x164c0b4458f8b22 0x16462e882d082d3 0x14ca168c5d505a1 0x190429945938c7e) (w 0x14ce32185328ba3 0x15da2bec6470af9 0x18942b945778c66 0x15e62e685788ae7)) (q (w 0x165a2e6c63b0c19 0x18ec2cd45978c76 0x156631e85588b37 0x16422c5c63d0b15) (w 0x18b400245918c7a 0x1636316858c800b 0x183a2e9c62d0ba5 0x188c2c745d58c46))) (q (q (w 0xb4631182d08b1f 0x157a2ffc6010bfd 0x18042eb455f8c02 0x15c62e085708baf) (w 0x15822d7c5c10b5d 0xb1c0b245618b82 0xb3c009416588ce 0x1706355801288cf)) (q (w 0x4a15fc2bf0025 0x1c7c00946018e36 0x183e39380128c1b 0x4a311c7230025) (w 0x1cac00946258d26 0x18ce32c80128c5b 0x11ca2ddc1630b75 0x1854499463b9082)))))) (q (q (q (q (q (w 0x25ec4c2463d8d82 0x190618d84b28c7f 0x136a321c2830555 0x29c45b46478672) (w 0x1ff41cf46938012 0x1dfc290471b8a3e 0x16e411047fd8b06 0x16a62d483489083)) (q (w 0x234627a838d09f1 0xd224c9c0cb11c9 0x132c2a949958bca 0x3240628560932f) (w 0xa2c2b149998282 0x267628289589337 0x116a4cfc1810461 0x10e41ab89a1829a))) (q (q (w 0xabc3c085209347 0x136c26b81cf0916 0x26962c481408f03 0x15322f2c5e50689) (w 0xd9c1cf49a7852a 0x13ec14087ec9353 0xf8c4ce49ab8a9a 0x1c6e060871a935b)) (q (w 0x152a4d7c76f0555 0x2dc1d849b1871a 0x26d601280129367 0x247a38dc2410e35) (w 0x147a4dbc3c3017e 0x18bc43fc2ab10fe 0x26e62fc87fb0b96 0x12f625e85d70c41)))) (q (q (q (w 0x147a310c2e50275 0x26124ddc22109ca 0x170c47c49858992 0x26f62c1876d0efe) (w 0x23a24dfc20f0a95 0x3f420649c1846a 0xc5c20449c3862e 0x251a4e3c367138b)) (q (w 0x2b434949c981fa 0x272e0f682788d27 0x135a4e6c0270765 0x65c24649cf8916) (w 0x10f421f82de832f 0x231e1c788c693a3 0x9e24e9c4930901 0x78c15d49d5841a))) (q (q (w 0xc2418284d693af 0x136c18684d893b3 0x1e2e267878a861b 0x12ca4edc1e309b9) (w 0x277e26789dd88c6 0x13d24f0c5010a35 0xc841a149e38a16 0x26c1b449e58646)) (q (w 0x1e2a04dc39d0742 0x22324f3c4a30926 0xbb442749e9897e 0x104c4f486ce85db) (w 0x146c0cb851e93d7 0x27b614f82b8832f 0x174e2e985fd083d 0x154a2fec4c10c81))))) (q (q (q (q (w 0x78c15e4641888e 0x27c6198808693df 0x1af23e0c4c90f81 0x73c1408825053e) (w 0x277418d863c93e7 0x27d63c589e70926 0xb841b387910739 0xaac3e8844c8f23)) (q (w 0x27de08888a08fa3 0x22ca4fcc7a50c15 0xc7420648b3822e 0x14b44f549fb822e) (w 0x27542a449eb8d96 0x20341fd830d13e6 0x1b0425f89eb111a 0x1aec29686cf10ba))) (q (q (w 0x252c2a886cb0a62 0x27ce14c854a93d7 0x27f608b831d081d 0x11424ffc2990a91) (w 0x27ac3644a018f2e 0x280e18b834493d7 0x9e2502c4e1073d 0x68c1764a078802)) (q (w 0x118c4ee84bb0946 0xbb431e4a09899e 0x1aec504831b063a 0x1b3c4a1852f06ee) (w 0xbb626789f513d2 0x277425182d9098d 0xbb43644a09899e 0x279c50442ed93d6)))) (q (q (q (w 0x250c1fe879113ba 0x104c267885d0d86 0x1224184848287fb 0x27741fc855293cf) (w 0x118c26784f30a82 0x1e444fa86c89413 0xbb420983fd1412 0x27ac42e86c3099e)) (q (w 0xff614a827a85db 0x150e27b854304f1 0x22023c8c94d0899 0x4fa4a6c6c90a16) (w 0x253436749f581fa 0x23ea504c6bb0a5e 0x80446e84f70962 0x12c449386b88963))) (q (q (w 0xb94205840901fa 0x27ac1768a090d8e 0x24f2258c6c310ba 0x80427b8a0b8426) (w 0x28264f582ed1412 0x117c25389cf08e5 0x12fc2a649cf9282 0x273a507c295141b)) (q (w 0xc5c1a186c90696 0x1f543ce8937081e 0xe842fc85f50b12 0x154450486b90196) (w 0xb944f5885d0962 0xd0e36182ed0d8e 0x85c258c11304f1 0xb6416d84f70882)))))))) (q (q (q (q (q (q (q (w 0x14bc35d89330402 0xa0c41249cf8d9e 0x284614f85489413 0x73c50486bd0a16) (w 0x284e26484bf061a 0x1ae244bc8970f81 0x1b0c22489cf1236 0xe8248dc41310ba)) (q (w 0x8043fd86b90196 0x1aec22685430c06 0x203421886891426 0x1b244a583fb1236) (w 0x217436083430826 0xbb436382e513d6 0x85c27a43438d86 0x246e20e844c8a87))) (q (q (w 0xd22344c1130d12 0x17d43ea840d062e 0x1b3c29786bb0d12 0xd9c1ce87f50c0a) (w 0xbb436382e50686 0x135a4e7c85d0d86 0x11cc24584510696 0x13d422f84a90d92)) (q (w 0x1b1c1008a0b04fe 0x122c4ed4a0b8aa2 0x147c28d865110e6 0x114429b834b06a2) (w 0x18bc3fa8605089a 0x1b242a886cd0ff6 0x1aec34489cf1416 0x1e744f586cf0a5e)))) (q (q (q (w 0xe743fa86050bea 0xb9442e834306ce 0x253436182ed0d8e 0xfdc4a542ed93d6) (w 0x1b22176c34305da 0x1b2c29686cf13d2 0x9fc104827a8687 0x1b3617583b08d13)) (q (w 0x4f242ec9d90759 0xc443e047db8fb6 0x111c4a448738616 0x2452176c2ed1297) (w 0xbb436449158b72 0x12fc439885c85db 0x43c13d485d8992 0x2ac1bc494d8346))) (q (q (w 0xc6c4ae89cf881a 0x27ae22182dd0846 0xe82505c86908b5 0x26143624a1385ca) (w 0x131c25942ed85da 0x285e14882b8942b 0x2232176c2ed0d91 0x8041164a198986)) (q (w 0x287624987c09437 0xb7a50fc41d089d 0x131a510c42f0856 0x181a511c4b30672) (w 0xb941a34a258bb6 0x1b2424b87c0944f 0x78c26d4a298696 0x120401681829457))))) (q (q (q (q (w 0xe344404a2d8906 0x28be2a2827a871b 0x28c615782350a4d 0xf4e1ee83d305bd) (w 0x28ce240830712a9 0x28d61f783e705bd 0x1dae1c783330ed5 0x254a4e7c9cf0811)) (q (w 0x96c2954a37888e 0x28ee150854c9473 0x28f6288824d0a4d 0x28fe2eb861d031d) (w 0x27ca483c31b120d 0x12544564a418a22 0xbb43608a41101a 0x153413884b8915b))) (q (q (w 0x290e18d88cb0986 0x1aec522ca4105d9 0x14442924a478a62 0x22b451386c69493) (w 0x28a422786030bc2 0x104c17686c1101a 0x292e05b8140915b 0x111c52483090762)) (q (w 0x182c2c488ad0d86 0x104c4068a29089e 0x1aec36286c10686 0x1b2c29686cf0a62) (w 0x1544521434385da 0x133c23248ad920e 0x89451e86b89487 0x1b1c267848702d6)))) (q (q (q (w 0x1fec1cf82e509d6 0x180c05f89750b72 0x112c33686c30c16 0xc1c1f7831107ba) (w 0x2914209880d1452 0x1b3c35d8343076a 0x1b04362852d0a62 0x291a1a1c6cb05da)) (q (w 0x1b2c29686cf084a 0x7fc11943438686 0x23ba35dc0d70897 0x93429446cf8696) (w 0x29160f982789453 0x122c3e04a47852e 0x28cc1d389329493 0x1e2c23184cf060e))) (q (q (w 0xc241d643a78d82 0x141c51446c19266 0xdc422386c09453 0x29361bb84f88d83) (w 0x1022527c0bd0279 0x256a528c339065e 0x3444cf4a53885a 0x111c52883d2933f)) (q (w 0xccc16f4a5186e2 0x295e100827894ab 0xbb41b883dd1265 0x25ec2594a598686) (w 0x17d43ce847308be 0x277c36382e5073a 0x128c31e83670636 0x122c18884a39266)))))) (q (q (q (q (q (w 0x29643618343076a 0x24cc1f7896092f7 0xed41ce83a106ce 0x141c0fd84f692c3) (w 0x29761da845094b7 0x276c35e85071461 0xd4426e8651039e 0x172c3028a5d0696)) (q (w 0x13244b085f90fea 0xe9c36382e50d92 0x1b0c1a186c505da 0x294a1d3c97b14b2) (w 0x14a2328c3d314a2 0x13bc33686c784b2 0x128c49985fd077e 0x122c24b84c90c7a))) (q (q (w 0x128e36486c10d86 0x128c31ec5070a49 0xbb41a183a70d8a 0xd0e107854885db) (w 0x203416f84c512b5 0x80449e43a786de 0x19b624b863c8947 0xb7a176c63f05d9)) (q (w 0x12440c3463f8982 0x4fc08089988d83 0x24ce50c82de8d93 0x11324b0c7fb0739) (w 0x139411046318c62 0x25ee065814089cb 0x26662eb862909fd 0xae2196c32d114d)))) (q (q (q (w 0x45c49649db84aa 0xdd406b83ae9463 0x294e1b784f294a3 0x12fc43988c705bd) (w 0x2966102827e918f 0x1142314c5d70c51 0x25a42284a5d877a 0x297e262888c92d3)) (q (w 0x24ca530c4fd0fd9 0x144429449338866 0x2996285854a94c7 0xde2533c50b0a91) (w 0x59423940ad815a 0x29ae23184f494d3 0x182536c45f08e9 0x29c00943318662))) (q (q (w 0x67413d4a6f8052 0xc9c1c0859494e3 0x4940918191035e 0xe060cc81ba8247) (w 0x2092492c41d1249 0x1b92539c28d083a 0x182c2274a75848a 0x29e60cf827e94ef)) (q (w 0x113a53dc4630975 0x14bc3684a7d86a2 0xf3412287d094ff 0x41408385608fa3) (w 0x7440ea855a9503 0x10e421a82de9507 0x20fe1ac883e950b 0x2a1e0e881d502d1))))) (q (q (q (q (w 0x194a544c20904fd 0x44c13d4a8b86a2 0xe441c484f2951b 0x2a460f081c8951f) (w 0x2a3a549c19f04f5 0x8242a54a9588c6 0x228e1c788a2952f 0x2a6620680ab0811)) (q (w 0x9da2d9c0bf0b65 0x18a44f04a9b83f6 0x278614e89da8c53 0x2772102c20504f1) (w 0xc4416f49dd898e 0x133c54a8a33153b 0x141c27a4a9f88c6 0x2a413b4aa183f6))) (q (q (w 0x180c2264aa384f6 0x1bc41008744954b 0x102a553c52f0a5a 0x5ac0de4aa9901a) (w 0x155a556c56b1557 0x1204244848b02d6 0x2abe19583648aaf 0x2ac616f838f0815)) (q (w 0x2952559c22b04fd 0x2956208840d0716 0xebc17ac30705e9 0x2ade1b98ab58766) (w 0x250255cc37109f1 0x6a44354abb86e2 0x2ac646c8ab090d7 0x1bba55ec17d0461)))) (q (q (q (w 0x2afe140828504f2 0x12ea560c1830911 0x10c434a4ac3834a 0x170c3f5821e958b) (w 0x25ce2568972958f 0xbd2564c4c91585 0xbd61d983af004e 0xc6c20683390971)) (q (w 0x9401384889597 0xebc1748ab0959b 0x1d02174c8290766 0xdbc5544ab182e6) (w 0x26c45544acf85be 0x10a644a82db0852 0x165247bc34b11ed 0x216c31f49b18516))) (q (q (w 0x81c54e852695a3 0x123e261848e953b 0x2a72569c2070a4d 0x13d4279848f059a) (w 0x13d448c8a8f0a06 0xcbc25d448f8a06 0xc4424d432f896a 0x2ac655886da95ab)) (q (w 0x16ca56bc0cb11a9 0x32c1cf4ad985ca 0xc6c211840c95b7 0x2b5456944238886) (w 0x40c34e4ad389ea 0x14bc3a44add8dee 0x20f2570c6f115bf 0x4d43708add15ae))))))) (q (q (q (q (q (q (w 0xcf410481fb0416 0xfdc4ef89dd1466 0x133c1d28403080a 0xb34247846f12a6) (w 0xed427a84f306ce 0x17f454e43a595a6 0xb3454783a50992 0x13d448c84f509e6)) (q (w 0x24661b884f2874b 0x1d544eec2e50691 0xcbc26384b49467 0x167e2af859e865f) (w 0x2a7633281dd0e19 0x7240e3804f1369 0x2b4e13d8aa3136b 0x71a56bc21309e9))) (q (q (w 0x18c428f4ae3899a 0x2b964f382f28c63 0x1c0a573c4630911 0x120a574c70905ca) (w 0x83c13b4aeb88c6 0x2bbe170848895db 0x2bb24b0c2e512c1 0x21a426e4aed840e)) (q (w 0x2bce25f84d895e3 0x114257ac3751569 0x133c2434af786a2 0x2bee0cf8aec95f3) (w 0xae23d3c4d10f4d 0x12ea57ec29115da 0x13dc3864aff833e 0xa4457d82b89603)))) (q (q (q (w 0xebc49480da9607 0x2b340bf81ca960b 0xaa656382a8960f 0xd5e1ab835d05bd) (w 0x2b1e01180290395 0x8c411689890aa2 0x2c2e406854c9613 0x2c3618e81110819)) (q (w 0x85c47d805504f1 0xa6c5464b0f841a 0x2c4614a82b6951b 0x23460fd88d105bd) (w 0x1362448c4cb1121 0xc32589c4910996 0x15c08c4b158992 0x27fe28889fe962f))) (q (q (w 0x152258cc86908ad 0xd7c16f4b1b897e 0x1dde0e78776963b 0x152a58fc1130815) (w 0xc1c3c54b218546 0x111c1744b238622 0x1f663ec81bc85d3 0xe9238dc3c30e35)) (q (w 0x123a592c4f503ee 0x124c16f4b2788c6 0xf0c3384b298982 0xf0c3374b2b8df6) (w 0x9442954b2d8dca 0xef41e1867a965f 0x1a0c1df87469663 0xf3433c4b339662))))) (q (q (q (q (w 0xb9423b4b358e62 0x2ccc59a873a88ef 0x211626988449667 0x2cde1d68309121d) (w 0x2ce634083bf0e89 0x154a59dc051038d 0xef43874b3d89a2 0x72e59d81ca967f)) (q (w 0x12459dc33d00c1 0x12609981370a9a 0x4de16c88f50fad 0x14ac293839115a1) (w 0x2d060fc827895a3 0x9e413d819d1311 0x2d1626985529687 0xae25a3c4130815))) (q (q (w 0x23ea5a4c25b0526 0x144c16f4b4b833e 0x1e8621387a08a27 0x1f4a5a6c0b101f5) (w 0x9645a647d38506 0xf5c4514b4f946a 0x29be1668a6e9147 0x1da2026c04d0661)) (q (w 0x13242fe4331888e 0x1da6268882a8bfb 0x2cd2415c14713c1 0xb2c19649e19662) (w 0x2cc60a38b48865b 0x2bca4bfc50912fd 0x2c3da4af38992 0x266623689988f6b)))) (q (q (q (w 0xe9a4bac3bf12e9 0x225452a43a7859a 0x37c00480e094ab 0x386221895c81bf) (w 0xd1a456c42d1159 0x27324aec2e506a2 0x2408c49cd8046 0x17cc1794119800e)) (q (w 0xada179c78b08c6 0x2cd612485f3853e 0x19325a4c3510cd1 0x92415b4b5186a2) (w 0x2d56297873c96a7 0x127a5abc2e50eb5 0x6925acc48313ce 0x12d42598b5b80b2))) (q (q (w 0x20bc5ad89de96bb 0x2d6e10b8526905f 0x1d5a572cae50911 0x110c5a24b5f85ca) (w 0x36e05180da96c3 0x9e25b1c0110fcd 0x3541174b658146 0x2da61008ad696cf)) (q (w 0x16fa5b5c19904ed 0x134456945bf8b1e 0xdc44944b6d833e 0x40407f856096df) (w 0x2ee05d856096e3 0x2a425b9c1130819 0x7cc13f4a91899a 0x2dde03381cc96eb)))))) (q (q (q (q (q (w 0x12e625b8a430971 0x8ba521c20104ed 0x2de61008a1b0052 0x229a5bdc1f3045d) (w 0xebc1d98829060e 0x2df606b822e914f 0x2d1a5bfc17d0459 0xd2c1a34b4786ce)) (q (w 0x2e0e08a89b49703 0x9e2498c9310a55 0x1644504b858532 0x1544583405980aa) (w 0x6cc0ca8594960f 0xab4157844f0652 0x170c301807100e6 0x1db41dd83b70ae6))) (q (q (w 0xd4409f89010b0a 0xc0c1db8594970f 0x113c19481b3032a 0x1cc15682af08a2) (w 0x15cc2e1860300e2 0x8ba039c5850eda 0x13141b24195841e 0x2b0a0d9c4d909ba)) (q (w 0x149a181c00f0596 0x562262c54909aa 0xada561c23101a2 0x131614f8511098a) (w 0xb7a5c4c5030a4d 0x14c43f34b8b86b2 0x28b62658a2c971b 0x21f25c7c29504ed)))) (q (q (q (w 0xa542a44b918992 0x2e5612b84c49727 0x2e5e06580bd0cf1 0x2e6633880bf0ddd) (w 0x2e5c33780bf0db1 0x208e41181ba972f 0x1d625cdc17310a5 0x102a5cec6e502e6)) (q (w 0x111c1b888d9114e 0xc241888330973f 0xc1418583308613 0x2c3ef878c8617) (w 0x19740eb82ac8fbf 0x32c1114ba18e0a 0x2e960818a4e9747 0x19223b7c76f128d))) (q (q (w 0xb944ee8479062e 0x2ea63b6813e974f 0x8e41554bab8b86 0x2ebe19e84c6975b) (w 0x14c43a4850b0e89 0x4a5d8c6f10a5e 0xa410b8b0f16ca 0x834109822d045e)) (q (w 0x2ed638c8bb11767 0x1d245dbc52d0e89 0x2eee2dc8ba29773 0x6ec0cc82771761) (w 0x32c0a085850ace 0x1b1410684470e62 0xadc0e78bb50db6 0x2132362c2170426))))) (q (q (q (q (w 0x32c3984bb183ae 0x16bc3154bb5888e 0x2ef6218854a8b5f 0x22a44dc89b0e15) (w 0xb344a041e783ce 0x80427b4bbf859e 0x132425f8a2a9783 0x2f0e0cf8ad29457)) (q (w 0x17625e2c4150bad 0x24ba5e3c419082a 0x10645e2492f8792 0x12041828954978b) (w 0x2f2608b87cc92ab 0x206a5e5c10b0f99 0x34407a481b8346 0x2f3e0d081c8979b))) (q (q (w 0x1a52428c06510a1 0xf142ca4bd1883a 0x24bc227844d069a 0x13da5e9c5c90f9e) (w 0x41c2aa4bd586ee 0x2f66248852697af 0x1a525edc3ed0a51 0xc6c25b4bdd8206)) (q (w 0x10d41ab4bdf8982 0x268c47a845d08b2 0x2f8629786ee886b 0x154a5f1c16b0449) (w 0x31c2aa4be5899a 0x28d44ce82de8aab 0x23be477835906be 0x267610482071059)))) (q (q (q (w 0x2ef25f3c2a30e79 0x1cf45f38bbd8a16 0x13ec4364be797c2 0x2ef61518bbc90db) (w 0x1762535ca6b0e69 0x10944f44be9878a 0xab40818baa97d7 0x1a543818bed8506)) (q (w 0x2f9e0e786ef17ce 0xab25f7c41313d1 0x142c58d4bab9756 0x2f84440873c97e3) (w 0x2fd6186880c97e7 0x1c542858bf30a8a 0x2fce2668be10e7a 0x1cda4fcc9f9089d))) (q (q (w 0x2fd25f9cbe717e6 0x1c542668a0d097e 0x2fde1fb84f697eb 0x1cf45f98bf50e6d) (w 0x4f25f3cbe717c2 0x22ea5f9c76d04ce 0x22ee09e858304be 0xa8c5324bf584c6)) (q (w 0x2fe65f985c294cb 0x2c4a5fdc5310e71 0x2f9c5fd4bfd897e 0x40c09f4be78dde) (w 0x3006221840a97ff 0x2202601c42d1469 0xf941ab4c0589f6 0x152a1abc45908b6))))))))) (q (q (q (q (q (q (q (q (w 0x142c5fd4c078a06 0x1e6a604c29f0a96 0x2e94562479b84aa 0x2ccc226860b0b12) (w 0x1cc420986d90cf2 0x2e961868b0a958b 0x2f8439e8c0917cd 0x77c39b4c098dde)) (q (w 0xa7c12a82b69817 0x2f9c6048c0b158a 0x110c3778be10e7a 0x2e5439b4ac5967a) (w 0x2f8439e8be7158a 0x2c4c2658ad0958b 0x1cd438a8737107a 0x2f9e0b2847897c3))) (q (q (w 0x136c42d833905bd 0x20bc26a8a2c90b7 0x8740a04c0988c6 0x302e0b981be843b) (w 0x15525ebc10517ad 0x95c15c45558186 0x117421c83e8981b 0x2d54377443988b6)) (q (w 0x1ee41328c0a96ab 0xaac2e1878f0fd6 0x1c0c39d880902e6 0x1ef43614c0b8db2) (w 0x1ef61338265158a 0x2b1436186d902e6 0x125c4af4c0f8dde 0x73c39b84bf15e6)))) (q (q (q (w 0x130c4af4c118e2a 0x19e4609c3ef146a 0xaa411a8239102e 0x14c439c8c0f1822) (w 0x1bbc38a81731816 0x2d5456286c30db2 0x1ef437742a98e06 0x170c3f586d90f72)) (q (w 0x1c0c404873b0556 0xb7c2848a528f73 0x241c3dc816b13ce 0x14c439c84cf08c6) (w 0x1cd45aa86ef0e2a 0x2c9c39c47b98552 0xaa439a87b90a62 0x1402154cb550dde))) (q (q (w 0x12fc39b47b98706 0xa045aa84310a9a 0x1bbc15482830d2a 0x238444842a98e06) (w 0x25fc5c547bd8996 0x2fc24f3c4db061a 0x14c439c8737053e 0xaa63778b550552)) (q (w 0x136a529c1cf0379 0x2fc625f8ac58992 0x216a4d0c3611341 0x10cc22c485b871e) (w 0x303e3d781ba9817 0x1ce2608cad7045d 0x17ec1e74c158a5a 0xd6458e43cf8b22))))) (q (q (q (q (w 0x1e3c55582308bf7 0xab43e485c3016e 0x2c760fb893c9557 0x8b40e58ac71311) (w 0xd0a563c17d157a 0x305e25f83438426 0x2fde0fb850b17ed 0x1bbc4a489e917f6)) (q (w 0x72c5844c198552 0x2d5460c87369613 0x306e06687cc9833 0x2b5640b8ad51711) (w 0x2e24603831113a1 0x7dc4f149d1902e 0x224260ec46313c7 0x9840dd4c1f86be))) (q (q (w 0x124c1af84dc9843 0x12541f7852a86bf 0x83c1164c2384a6 0x80c5264c258412) (w 0x309e1f48458949b 0x30a60b580b70461 0x54c1ab4c2b8282 0x136656884d886af)) (q (w 0x94424881df1279 0x1c440eb81ba95a3 0x30be11d82aa985b 0x2092618c7110dce) (w 0x8ec3454c3383ae 0x30de29b87ec986b 0x7223d1c3510f45 0x25ec3694c39833e)))) (q (q (q (w 0x67c14b827a9877 0x1ff624587fc987b 0x25ec3d1c76d0f45 0x30f60898c3c987f) (w 0x5a259dcb3b0269 0xaac156823703b2 0x158c0ed807283b3 0x2f1c5e281d90516)) (q (w 0x1db430185c3089e 0x30f40ae41d992f6 0x21ee0eb887a83b7 0x1eae15687ab0375) (w 0x114430585cb0ad6 0x44c36981d706a2 0x8dc4d84c41987e 0x76442687c906a6))) (q (q (w 0x1c3c3b381d70196 0x203c39487510d6a 0x31041de83bb076e 0x5741cb81db05da) (w 0xd4e05b8b7a83b7 0x5ac0db49b18282 0x2dc13d82310332 0x4fc0a0828101fa)) (q (w 0x172c2b58589055a 0x1e8e3d189b09887 0x3116005817b1611 0x311e0ce810f16e9) (w 0x1c32624cb4908a1 0x311c3164c4b8a5a 0x1f22626cc45188f 0x113c1a3839b0a76)))))) (q (q (q (q (q (w 0x310c2f4860b06a2 0xef462682ed03ae 0x21643d68c46989b 0x1c3c3b38c4d03ca) (w 0x76c42c87a3077a 0x14f422647a382ba 0x170c301851f0556 0x14f62c1876d0efe)) (q (w 0x313611d8c4792f6 0x195c627c6690ca6 0xa5c13c4c51877a 0x31560898a4698a7) (w 0x1e8c3338c5102ba 0x1ffe3ff8ba28f47 0x76e0ed8c510ccd 0x76a5bac11316e9))) (q (q (w 0xaaa0edc7a30496 0x170c4a3844d023a 0x16dc3f585870f9e 0x314629686e28f47) (w 0x27d462bc1fb14f1 0x182c2c4852d0dc6 0x8ec345841d089a 0x29843714c59877a)) (q (w 0x25ec345828d18ae 0x1a2c4e483bd0a7a 0xef462c853d124a 0x73c26e87609393) (w 0x170c29082af0916 0x160c3b6834b0efe 0x25ea530c13d1242 0x30c462bc5c30eda)))) (q (q (q (w 0x298407e82790502 0x32c3d1822103da 0x272437386a30476 0x16244bd49c9877a) (w 0x113462dc60b18b3 0x1d9c20e86e518bb 0x18b40fc8a7898bf 0x30e661c806700ca)) (q (w 0x30e2630c1e10ebd 0x30e60ed81451392 0x4940d783270b29 0xab42278c3901fa) (w 0x1db42be85c30c06 0x8dc630897b0b02 0x1b9435a87510e52 0xeec3b3828d083a))) (q (q (w 0x27243508c5f076e 0x23a20d7c1db028a 0x1b940d7859598ae 0x5144e487670d42) (w 0x250c38641af83b6 0xe841b38ae90a5a 0x113430187fb15b6 0x1b4c1de841d0196)) (q (w 0xe5c388870f0d1e 0x314080855e9873 0x16240a0813f0192 0x744305816918bf) (w 0x29cc630c44d03aa 0x1a9436a868b083a 0x422631c3bd0dba 0x502084c0050af6))))) (q (q (q (q (w 0x3134631457b8a7a 0x2a1c4264c4d877a 0x40407f81710abe 0x32c3d18a611746) (w 0x1b9c35b86a30476 0xef4626872d0ea6 0x1e8e20e8c5c82e3 0xc9429f852d09fd)) (q (w 0x2a1c2b185d70c56 0x23a427fc1d1046e 0x170c30182ad089e 0x25ec2c0876d0c8a) (w 0xa343d183bb076e 0x1d9c35086e5083a 0x5c439487510d6a 0x51461c81af05da))) (q (q (w 0x45c13f41af83b6 0x1894315c19d03e6 0x27d40f98a7898c7 0x1074226860b0b12) (w 0x318e3d6885918c6 0xef4631862b0fc1 0x24da631c7ad10b2 0x9fc3b68937816e)) (q (w 0xab40f985c3045e 0x67403281c9039e 0x1d9c350862d051a 0x318e42c87ad18c6) (w 0x804632c52d0d3d 0x1ebe3d781be98cf 0x31ae0cc8c698282 0x8bc13f816b016e)))) (q (q (q (w 0xbb46338c6d845a 0x18945bc8c6498cf 0x318c42c8c67022e 0x182c2c489b098cb) (w 0xef4632841d089a 0x31961b38bc09363 0xb8c497834f1069 0x319e0f98c6c906b)) (q (w 0x31c66318c6f85da 0x9cc0c084650975 0x2de4068822f0462 0x31c408b84070fc2) (w 0x31b20c0c8591362 0x1d8a4d8c2ed0402 0x318c4d88c718a5a 0x26c60a281810ece))) (q (q (w 0x1cac5bc81170025 0x6043b389b118e2 0x2c020c0c859028a 0x85c1cf852d06ce) (w 0x1c441178279016e 0x2c061008c4a9363 0x2c0411789371361 0x180c3fd860b0b12)) (q (w 0x1a3c20e83bd089a 0x6060c0870f0e22 0x6be0ed8145035e 0x249429e897b0d15) (w 0x14f61258235077a 0x14f629e824b1871 0x32c53080fd10c9 0x24de38883bd046a))))))) (q (q (q (q (q (q (w 0x14f449b824b0dcd 0x24de4bd86e48a7b 0x23a42e1876d0496 0x14f438787670d42) (w 0x76c0a281af046a 0x76e62b82aa835f 0x264c0f682790502 0x1c1436d88150226)) (q (w 0x44c5538c529363 0x5740d787491362 0x1b6c40a85949363 0x16563a487050d2e) (w 0x8bc0688c6d104d 0x2a9c413c85904fe 0x1f92530c24b0e92 0x216411780d1022e))) (q (q (w 0x29841258749154e 0x26c40a2859514c3 0xb141d141af835e 0x57c11249b18582) (w 0x67c1764c5382c6 0x318e0eb877298af 0x664329819f05da 0xbb263ac97b18e7)) (q (w 0x31de32f819f03ae 0xda40018a8718ad 0xbec5e286070bd6 0xe842288419082a) (w 0x32c4d8844d15b6 0x12f2001c2ad18ee 0x14fc22781b1064a 0xc960e88c568363)))) (q (q (q (w 0x2f1c1928c530ac5 0xedc29484fb0362 0x31dc00183b50776 0x26c415682ab0322) (w 0x15943fa85c30c06 0x16042c1876d0c8a 0x14b463980cb18ea 0xe13f82790502)) (q (w 0x1341f38379081d 0x8340fc81350a52 0xe5c14b80b103f6 0xed455240038006) (w 0x514001404d8eda 0x251a001c113035e 0xa192c0cb122e 0xa3a001c1af04b2))) (q (q (w 0x20dc295428f8b7e 0x289c22884bd876a 0x16143b687d50c06 0x5140d78b4912f6) (w 0x6bc12c80030dce 0x119c25d400398aa 0x12e4260875c8b7f 0x2c51a49178a5a)) (q (w 0x14a429689170c1e 0x14fc23581b0922f 0x14fe172887688d7 0x13fa48bc8fb122d) (w 0x1e8c47482ad076e 0xbb41a786450b86 0x67c3ed85810eda 0x107414680cb128e))))) (q (q (q (q (w 0x1b8c39286b30e9e 0x296c48b852d0d3e 0x45c2038405022a 0xc07e81af0a2e) (w 0x12f625e844c89ff 0xd341db82e5147d 0x1f6c22684bd069e 0x1e8e3a9872d0a2e)) (q (w 0x245e1d082e5106d 0x2ddc1768173106d 0x894106816b0a4e 0x28fe37381ed04e6) (w 0x1e8c17284e70745 0xed448b44bd897a 0x1362273c5290a4e 0x5cc0e78761106e))) (q (q (w 0x67c17681bf0376 0x2c27388fb0332 0x159c08b81150fc2 0x251c2c185850fea) (w 0x6bc27f86e70196 0x13fe0d7825901fa 0x14a41b383b50f21 0x22d23c8c50714b6)) (q (w 0x23943d1c585054e 0x6640cf82ed0282 0x6c245ac28104f6 0xd3c1a683b71332) (w 0x180c156844f089a 0x16043b686450b86 0xedc4cc846a8363 0xab422683270776)))) (q (q (q (w 0x170c30181251362 0x1db42be86450fea 0x251c3ed85810b06 0x11aa092c28d0196) (w 0xeec1db852909f6 0x26c4156844d076a 0x19143fa85c30c06 0xc9e2c085830eda)) (q (w 0x1a22235c0cb0f21 0xc9c4bd4645833e 0x11ac296869f051a 0x67c5bb446b8196) (w 0xbc03b833e8fb7 0x126c312807786b2 0x3bc51a818505e2 0x12a40d180ed07de))) (q (q (w 0xb342018463033e 0x9fc5ea85290a4e 0x7ec2838a5b1542 0x11ac20e852d0d3e) (w 0xc0ae84ff072e 0xc9c0a0433f835e 0xbc403b849a88d7 0xfbc0778a35030a)) (q (w 0x67c25481a30026 0xb342018463016e 0x9fc5ea85290a4e 0x141c52d8aa10f22) (w 0x107429686e303f6 0x6bc1cb833f0d16 0x964001815d09fe 0x1e8c4bd4077835e)))))) (q (q (q (q (q (w 0x22d2077c0cb11ca 0x25ea178c2811396 0x834026c529009a 0x9e410b804c867f) (w 0xd3c478404d867e 0x1f22171c2e30776 0x1e8e0cf82ed150e 0x5a40f682370649)) (q (w 0xa04144811d04f2 0xb2c18d8a3482d3 0x14a41f38379081e 0x8de0fd820d03f2) (w 0x5a411b87a304fd 0x105c20d82e30bae 0x1d4c3968397009a 0x5a606586a30d6e))) (q (q (w 0x13fc03b86e704b2 0x28a203bc1af0006 0x94c100822f01da 0x85c0768528846f) (w 0xde61298279045e 0xf9e0b58043037d 0x13fe34f8b790c49 0x2dc09e841d064d)) (q (w 0x13fc14681f3045e 0x94c42c80fd022e 0x7cc1bc44ff8a5a 0x1f8227fc4ff0c4b) (w 0x216411780d1022e 0x11923d1c4ff04a6 0x101c25d87e1133e 0x1e8c1008273022e)))) (q (q (q (w 0x189427f825310b2 0xe0d7800300ee 0x1de1a88c5b089d 0x289c38484631541) (w 0xd444bd85850faa 0x51432b852d0e1a 0x296a27fc6d30e22 0x9643c84625880a)) (q (w 0x1074065852d0e1a 0x6bc36984ff0d1e 0x1f8a27fc0030e22 0x3442948791961e) (w 0x94c42c822f01da 0x13fc38881af1602 0x15945f140038006 0x1e8e0eb87c889ff))) (q (q (w 0x9fc0e381ed17c5 0x73c1768565033e 0x25ec3e487a30b06 0x2ed40ae811305e2) (w 0xc36d87050cba 0xb942e68be685e3 0x23bc3a08a8302e6 0x160c0e786130e86)) (q (w 0x1abc39f897b0f92 0x1d14065828d0e32 0x14b40fd8744916b 0x189413f49178e92) (w 0x22d4176819f122e 0x51434b852d0e8a 0x1c140d786db05e2 0x1f92178c0030e92))))) (q (q (q (q (w 0x209c3a2811716f2 0xc3a4852d154e 0xbc40d7825310b2 0x6be27f85828007) (w 0x199a178c3bd0899 0x13fe53e844d077a 0x18963508b5114b9 0x10743b38b4914b9)) (q (w 0x1b8227fc4ff0c4a 0x198a413c6df0922 0xd44330499986a2 0xed451c89990922) (w 0x2bba4e5c44f089a 0x1a6c1a38a7d88c6 0x272c20e8b510d3e 0x180c112816b02e6))) (q (q (w 0x16143b685650faa 0x2bbe065897b0b06 0x2bbc580c1fb0dc5 0x26744cc4aef83da) (w 0xc5c53d499d889e 0x289c0cf83450dbe 0x17844bd8a8b0dc6 0x29ee30586030b12)) (q (w 0x267420e81fb0d3d 0x14b457782ed14f6 0xb8441b8486933b 0x289c1a3816b0eb6) (w 0x16142b287d5044a 0x2d24065897b0b06 0x26760f6899d0dce 0x5cc51c848b08ed)))) (q (q (q (w 0x180c22689cb076a 0x25ec2c1876d0c26 0x272e148827888ef 0x162409f8a7b81fa) (w 0x11dc545844f0c16 0x2664148882c88ef 0x262a577c25b089e 0x16244c5c13f033e)) (q (w 0x11dc1768aef0c16 0x1b9c03b866888ef 0x11441da881c95df 0x1a7c4bd876d0c06) (w 0x14b420e868b16a2 0xed441b8a3896ef 0x1f543018a2708a2 0x2d244bd85850eda))) (q (q (w 0x267423b8b770dce 0x11de12d8151028e 0x2676296897b1601 0x240251cc97b0dcd) (w 0x25ec407865314f6 0x182c2c48a39133a 0x51c23b839709fe 0x26760f9847782a2)) (q (w 0x14b43074a398006 0x264440e8b0f0fc2 0x28e411780ed01a2 0xc23b824f10b2) (w 0x29ee3cb84fe9473 0x28e40f9822f016e 0x11dc1278151028e 0x9b457144778006)))))))) (q (q (q (q (q (q (q (w 0x250a136c1df105a 0x122417083a306ce 0x9b43a14a3988c6 0x9b60b5817305da) (w 0x9b43a08a39176d 0x15943fa822502d6 0x32c3a4897b0b06 0x9b612a81ed0db6)) (q (w 0x11e418b81990c91 0x5cc17289dd037e 0x77c5c1840e8c93 0x1d0c18b8367033e) (w 0x19241a483a305da 0x28e6065871905ca 0x118c27c84051395 0x159c3ea8a390e82))) (q (q (w 0x160c2c287f50c26 0x1b6c3a48bb712f6 0x9b6001847704da 0x208251ccaa70e91) (w 0x8bc06887e50522 0x9b451c824f10b2 0x1b8a001c00308ee 0x104c29681fb00ee)) (q (w 0x14b40fd866484db 0xc2098aef04da 0xef411d85b084db 0x1c4437387670196) (w 0x1a7c146846a88ef 0x32c296841303f6 0x16c40fd870c8b63 0x5142968b010a5a)))) (q (q (q (w 0x1b9a2d8c00304da 0x104c2d88a39809a 0xbb22d8c00307f6 0x2b8e61c8c4d1392) (w 0x2b8c29681fb0ec5 0x9b40a285b108ee 0x9b60f680030826 0x4b6096812704f1)) (q (w 0x28e4628841318b9 0x104c52d8529076a 0xfec13c821707ee 0x31c223bc00304da) (w 0x5c417645b195c6 0x30e42d887671392 0x9e410b84f708ee 0x9b409683f707f6))) (q (q (w 0xfec432426d8006 0x9b6001826d08ef 0x31c43b345b183e6 0xfec1bc81809393) (w 0x16c4096847702ba 0x2674096c26d0006 0xc09683fb1396 0x2eda0c0c917025b)) (q (w 0xfec13c821709ee 0x4b43a4818107ee 0x3043f740038006 0xc441f9412d8472) (w 0x14a4293838f0303 0x194c11c864a84db 0x1e6453a866e86f3 0x1e6444f86728b63))))) (q (q (q (q (w 0x227e29686848f33 0x50248bc52d0d01 0x245c342499d817e 0x1b1e28886c69397) (w 0x113251cc1a90375 0x1dfc3e7851f1116 0x217a445c5c50b92 0x75c2e58c43046a)) (q (w 0x2b8e25f875e94eb 0x2bbe14c8bb30a91 0x18c2580c24b045d 0x1534587c4fb0826) (w 0xe0413b4b778a92 0x3c00886228703 0x130c3638a350016 0x2ed62a88003097e))) (q (q (w 0x13cc5dbc2cf1469 0xc5da89fe97c7 0xfec13c4bb58aa2 0x28d43634be78a9a) (w 0x27fc38c84c3189b 0x208e411844e93ff 0x1b1a629c34b17e1 0x30ca601ca411806)) (q (w 0x27542a54c338502 0x315e218829b0226 0x1b844a3823b0f11 0x1dbc1554c5d877a) (w 0x152c14086e10476 0x3f41fd8c5d09f6 0x317611d89928edf 0x31c613c81ed0dc2)))) (q (q (q (w 0xa04370823b03b5 0x76e3af876f18e2 0x307c5ce4c71897e 0x15340f6880d044a) (w 0xa64372872b17ce 0x24dc06585830aca 0xa645bb49378dca 0x146a5bbc3bd0476)) (q (w 0x15ac3bf81bb1306 0x9ec30586050332 0x104c1fd84fb089a 0xa642a8854d0a92) (w 0x76c49b83bd1307 0x1402639c2ed18e2 0x189c30d819709c2 0xb941a682d10b22))) (q (q (w 0xe84228844d06fe 0x1dfc3fa860315b6 0x20d41de85830eda 0x1c3c36980cb12f6) (w 0x14d463987070dfe 0x31ce25f8be68b23 0x1d0c2e182ab0502 0x23944bd81ed0eda)) (q (w 0x1c1436d88150196 0x2ed462b815d0b22 0x12da2c8c5510006 0x31d62a88bb5863a) (w 0x188a63bc81b0fc9 0x15345bd80d1097e 0x291442c83fb022e 0x9bc4c785be948b)))))) (q (q (q (q (q (w 0x154408b840704e2 0xc14c8a448b7f 0x7cc4c74c798aa2 0x92c63c859098f7) (w 0xa343e445918b22 0x266444d882298f3 0x111c398482385da 0x1a74146876098fb)) (q (w 0x275614b89d498ff 0x162442f821d0379 0x8760eb85cb0ad6 0x105417ec2fd079d) (w 0xd1c22784510642 0x8742f4860b068a 0x1b6439e865b06a2 0x111c38987330e06))) (q (q (w 0xbb428b859101ca 0x30521e7c59118fa 0x66a640c5290a0e 0x5cc0df813f0086) (w 0x2f842cd856b0b12 0x73c0e88a830c16 0x32041da8a73089a 0x1cf420e86ad0e66)) (q (w 0x1c0c36c869504b2 0x31f45f0c25d088e 0xbb42c883cf028a 0x32062eb8a86879f) (w 0x2f1c63180470ac1 0xd14497844f0a76 0x17a430580c3018e 0x202410e83511762)))) (q (q (q (w 0x1b6439e865b0e76 0x1ccc35687310e06 0x173a023c4470e26 0x3fc08080c7069a) (w 0x1f3c09f8141089e 0x17241e283c90eda 0x23a420e89250b86 0x1cf439d88090d2a)) (q (w 0x1ccc35687030db2 0x1a1c64040c38e26 0x111c06143c58d32 0xf3c023814518fa) (w 0x29da023c2ed0b22 0xa3a1e4c351043a 0xab40dd82430352 0xf3e2e5856b10be))) (q (q (w 0x11c53bcc5702b9 0x15fe2bf85c298fb 0x6f2641c7151805 0x111c6414c858ad6) (w 0x15fe2bf82ae990f 0x2dc45f4c34d17d1 0x4fc497844f089a 0x170c2e4876d0f9e)) (q (w 0x12fc2a88ba49913 0x1cdc2bf81cf174b 0x1762645c2ed0e2a 0x1132646c41b082e) (w 0x32345f4c44f17d2 0x4fc49780c716e2 0x17243b687cf0282 0x322c14082ab0b86))))) (q (q (q (q (w 0x1b6439d88090d2a 0x1ccc35687310e06 0x321c22380c78e26 0x16440238c7d028a) (w 0x2f265bc8bc8808f 0x320c39e82371829 0x8de22380470b22 0x90c0cc899b18c5)) (q (w 0xa5c0eb857f04f6 0x182c497844f178e 0x1ccc389811314ea 0x57439883510d5a) (w 0x8c24cdc65b0e06 0x1cf253ac60b155a 0x1cec023899b14ee 0x266e2c882ed046e))) (q (q (w 0x304400a8463030d 0xab405b8c89117e 0x80420e828d18f2 0x21645e48c6c94ef) (w 0x7545e988e9046a 0x1ce41008a7703a2 0x1c4c39e841d0a5a 0xbb439d86ad0e66)) (q (w 0x182c4978be894ef 0x8d41218c430ac6 0x2ab614082890afe 0x32243c780190379) (w 0x2ab415687c90b86 0x73c38a8ba4955b 0x1c4c55682990e6e 0x51434a86ad0e66)))) (q (q (q (w 0x24bc6464aad85da 0x90c3b685630c06 0xa2408e857f027e 0x15846464ba58502) (w 0x24bc04b81010032 0x1e3c3e7813f037a 0x1f242e185c90eda 0x24ba5d2cba5055a)) (q (w 0x4fc2eb876d0c06 0x105c20d811d150e 0x1cdc14c8a0c823b 0x1a5453b8aad0826) (w 0x1c0c39d899b028a 0x8dc2c880470e62 0x8de0eb83ce808f 0x11a1e7c1f31601))) (q (q (w 0x32c3d14047888e 0x197437882850b23 0x7624cdc7490db6 0x766065835105c6) (w 0x1bac37986550dfa 0x1e8a506c6d10d4e 0x159c3348c2d04c2 0x32c4bd85850a5e)) (q (w 0x2ab629786e694ef 0x30644cd8a0d14ee 0x1ce0eb80729337 0x1bcc32a897b06a2) (w 0x1b4437886a70dd6 0x75c61087a2941b 0x1924593866094ef 0x159c3ea8a770cca))))))) (q (q (q (q (q (q (w 0x160c2c285310c26 0x2f262a880cb12f6 0x1b8c28188810dc1 0x28342188bc90a62) (w 0x266c60c815d17a7 0x289a5f4c04705da 0x27023ecc1730fb2 0x5043b683270b86)) (q (w 0x1a34065841d051a 0xbca4e0c6d10dfa 0x192441b875b06be 0x184c2b387d50ec2) (w 0x160c2c281cf0eca 0x25ec3e4852f0a62 0x211c608c5510196 0x24c24e0c9c1155a))) (q (q (w 0x158c37a8c8d0922 0x21340b68173046a 0x1bcc37586a710a6 0x113c36786f49263) (w 0x158c5d18c8d02e6 0x24c40e781d5054e 0x1bac35382890dee 0x159406582e30de6)) (q (w 0x25ec3b686030b06 0x113c1db89388d9f 0x7542b18c8d089a 0x180c36787c903a2) (w 0x32c4bd82e30eda 0x1a9c37586f30d1a 0x97c07746cf8da2 0x1544324425f84c2)))) (q (q (q (w 0x159c2c186131263 0x24e64bd85850faa 0x123c40b8359176d 0x2ede3aa875717e2) (w 0x2edc5938bfd0eb9 0x73c11a8939176f 0x170c12f87c90556 0x32c4bd85310eda)) (q (w 0x2fc41a58a269273 0x8d43708531176e 0xab45dbc2ab039e 0x16143b687d50b86) (w 0x1a2c1418103027e 0xbb44e086cf1272 0xa0c6084bfd828a 0x1b6c37886971272))) (q (q (w 0x2fa40a282ed17fa 0x30ba5f4c0471832 0x170c53b866704be 0x25ec2c2876d0ace) (w 0x98c6314a778196 0x194c407890104d2 0x30645068a770db6 0x28365f4804705da)) (q (w 0x2b6c2ddc09d0b75 0x7543bf87f50a3e 0x21344c9858303a2 0x1bec1de823b12f6) (w 0x170c6184adb8196 0x25ec297876d0ece 0x1d8a5fecadb108e 0x30b63af8ae313ce))))) (q (q (q (q (w 0x73c155823b1106 0x97c3b687c90b86 0x2b6c5fe897b0a62 0x219a441c0cb0aa2) (w 0x1bc44c98bf517e6 0x219e0658883102a 0x744441c5631919 0xaac156844d0486)) (q (w 0x4fc3b685c30c06 0x1a2c1418103106a 0x1b6c36886e5101e 0x219c36e86a50daa) (w 0x28340a288679832 0x283602382ed17d2 0x2fa659386490e11 0x1c3430985670faa))) (q (q (w 0x14c42c185850e22 0x1b4c2a8897b0a5e 0x1c3c1de8c3e97fb 0x1ba436982ed17fa) (w 0x28343828c190cae 0x2fa43864bfd808e 0x154429785310e22 0x1f542b385830c26)) (q (w 0x1b4c08189470b0a 0x65c602870a97d3 0x105c2eb861d05ca 0x113419182fb0826) (w 0x30e41de89271242 0x1bfc3838be90e1e 0x180c2c1877f0196 0x1a3c08189470eda)))) (q (q (q (w 0x1ba45fe81450da6 0x30641768a0d0e0a 0x28a437c42fb808e 0x29d42284a0d8a5a) (w 0x1bf253ac3b501da 0x94c53a8a0d0d8e 0x195417d835103ae 0x66a53ac04705da)) (q (w 0x6fc09f80430b3e 0x182c0b5856b0b12 0x8c406480c503a2 0x3b42358a73089a) (w 0x10741468a0d076a 0xbb437586a704a6 0x28361da86c68b3f 0x1144226834f1919))) (q (q (w 0x2fa62c387cf0d92 0x6f4144818d048d 0x169c2e482ad055e 0x13cc53686f497fb) (w 0x2e241d38bd90916 0x124423243a78a06 0x6641d38af310fa 0xfbc118816b037e)) (q (w 0x73c37b86c701da 0x2fa42d3861717fa 0x15442cf86fd141a 0x94c28b821b01ca) (w 0x1a3437986eb0d4e 0x306453a82ed028a 0x2e1a1d3c2fb008e 0x14bc334459f84c6)))))) (q (q (q (q (q (w 0x29b64238aaa941b 0xbca53ac46f1639 0x29d43ad88371846 0x154429785310eca) (w 0x1d3c2cf4a7584a6 0x301c33286b30e4a 0x167e55585310502 0xfbc0d985231641)) (q (w 0x167c0e7889d0d8e 0x94c2a8815d0862 0xbec1d38a7505da 0x2f8a0d9c0471832) (w 0x205c28183f7085a 0x14c41408849180e 0x8ba291c2531556 0x205c076859f83ee))) (q (q (w 0x2e1e129875d1643 0x1d5a590c2531641 0x2fc4589834b144e 0x16143ea8b21097e) (w 0xfbc005895e9643 0x205c5c484bf0d82 0x40c05b869f0462 0x2e1c590813f0282)) (q (w 0x51429181cf0a62 0x30641768a750366 0xe9c17d8253008e 0xa044e887448367) (w 0x5740eb8aab0a62 0x28d21d3c7190cba 0x1d1440b8bf106b2 0x2aac0e787430a62)))) (q (q (q (w 0xe9c0a286970506 0x94c176852f0e92 0x6cc378871905f6 0x9a45d441b3808e) (w 0xe9e15687730b86 0x6f40a082351851 0x172c2b5858910be 0x19541a884510c16)) (q (w 0x2746539868d028a 0x1a3453ac41d18c1 0x27440eb8655028a 0xef437986eb0d4e) (w 0x114411b860a93a3 0x19540ae83510236 0x113211bc6f30d4e 0x2e1e05b8b218f2e))) (q (q (w 0x5ac2b18231191a 0x6f414482350486 0x2e02144c2ad055e 0x180c26e82e50bc2) (w 0x113430d848b091a 0xa9c08e858b0a42 0x2fa431b88350aa2 0x7540e881cf077a)) (q (w 0x113462f860a823b 0x7545438563191a 0x17242d3828903a2 0x8dc0a2868d17d2) (w 0x1bcc1de883513a2 0x306437d86a70dd6 0x16142b38c20846f 0x18de131813e891b))))) (q (q (q (q (w 0x25a21d3c3a7091a 0x2fc427d848b0696 0x19a4218888115e6 0x227433383bd0a5e) (w 0x5741d381cf03ae 0xbec0d982371832 0x2bca0aec04705da 0xef4131813f0ffa)) (q (w 0xa0c15386a10d3a 0x279a246c1cf108e 0x118415547fd897e 0x40c09f876d0b86) (w 0x220c22644618d42 0x40c09f876d0c06 0x1d4c35b86a3106a 0x1a72441c3bd0e5a))) (q (q (w 0xb0404d49d197e2 0x2a0c54385eb0bae 0x11b4234851a93cf 0x58c081826a95e7) (w 0x105c57989e702c2 0xd2c191883513a2 0x1fd4301844d08a2 0x160c3b685bd0efe)) (q (w 0x58e1de81cf0b02 0x1a643438bd71505 0x4fc06481030d22 0x14c444181630282) (w 0x75424684610a5e 0x5740a283a703a2 0x306417680e5046e 0x6cc17d821b008e)))) (q (q (q (w 0x58e3dd81ba82bb 0x14c43a487fd0e89 0x75c3a1865d0a5e 0x1c6437883a7039e) (w 0x11c176855102ba 0x6ce4bf82de82bb 0x263c07686c10a55 0x8de129822f045a)) (q (w 0x1c34135cc13102d 0x94c29785310e22 0x574374870105f6 0x29f438442fb808e) (w 0x6fc4ae834702d6 0x180c386856b0bc2 0x114413485310c16 0xef42a883511202))) (q (q (w 0x16f6524870a88c3 0x106c20b834b0c52 0x1dfc301844d08a2 0x14c42c1876d0e22) (w 0x1a3c081813f0a5e 0x20d42308657028a 0xbb417d870f077a 0x1c1437f87071832)) (w 0x11e023815d0dd2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,623993719151244479538979348567),(2,14647012050793696149510),(35,67708074110151993295380633),(36,76472675504782428916056208),(38,616550663635281787613900103735),(44,133605092581515),(57,47688082829930886817183189633882931217),(59,436899747228737553),(66,6494024117452704669832),(77,103375628089503363965288518),(86,1089988771796639923),(93,123615100178949695544115210),(97,623996741096719020300161523798),(99,344406965935670994577106316686770287378518),(109,819740354534367366),(111,117659959230615),(112,15101214925),(119,26296534928097583986761770),(132,163425615864559321056148537350),(140,102265051635847),(142,22016355110099644277213964860783083269302624993309),(145,25942769225122153660684405521167855167062856146970),(146,20771621605571397517357974889479512090),(150,3210026235790281293849),(155,72846082666524208289546393),(156,252231819058167830),(157,396364600662245398),(177,26391433527322),(178,23757471843),(180,23021427530218495351466128481958897312105570508855),(184,5111756534590801509451071201222703),(187,10847144907794660253702),(188,10847144912192706764806),(192,8597191663976556691608),(199,891425031574011810672575840326),(202,103916131205270),(203,113652309244507546731610184),(205,1342104577746755594),(215,1292624905967648790),(216,390664928846842928360350261988361866059836),(217,9335147005762548072642),(229,1071953480082833547),(236,2535548817783977035445282409824273),(237,5132063720527135432882821870051393),(243,594274090083935931278956806284),(248,1378164162030886930),(258,1094478076094660755),(270,1950094376470700049),(283,75264524425910794151272601),(291,297135834677153674679864803352),(303,3210026236340305584175),(309,9335174031207931773081),(310,75264635291046463315312792),(323,7084252354570109820987),(324,239480016144382653859532128152500462611426988322471965),(327,307039355139028683867243692060),(340,117660227911766),(351,80273610948675),(360,14794739153262386675778),(369,53332153016342),(372,1040449725516693654),(374,1425454),(376,1585333595798208599),(377,8966189604093008986312),(378,8486502191235264069775),(379,126458200121478),(382,2434136767347830231678982065504280),(385,1071980969215869102),(388,133606300901577),(389,133605092892873),(390,1085498367919333552),(396,181424519471114),(402,391843957598208026),(403,47691105124374883174325268776204337174),(406,121510599155912),(407,1135039063466459306),(408,133605160050886),(410,138554573168849),(415,75262421479027457028448311),(417,16980476089),(425,102816686727191),(427,8302034753245873905809),(431,8892402627246401388689),(436,1522279351851835410),(444,6715299469142836846608),(448,11142680200066797797423),(454,1139543211641577683),(466,1121530463943147702),(467,35738087718959),(482,3164263895068507731119835571413020),(484,3579082717203190374417),(487,102816619372694),(489,1121515618656944322),(490,977399330331181209),(499,1360178899841146891),(500,1121520016837673154),(510,1139516821147566234),(529,15101173914),(532,1139532765811146906),(537,1139534415615557826),(538,68010268581477917295583377),(539,8781690611216795689130),(540,75263934305757314929655965),(549,842273746773524627),(562,16242229475),(563,124804368777350),(565,5050775591026233901190488646975510),(571,122610379088057),(582,614065411171573786093235429425),(583,139104933011682),(590,9150670557827942711496),(593,8966153550553824026798),(600,103366643826845),(604,133056746307754),(606,32705024531982047864966992011002303159717576523798),(610,1139547611097211064),(620,75264524673638461812965552),(626,93696068076206599713513494),(627,846827158385413357848834531350),(639,106394770402078996147478615),(640,1675407238955417684),(649,1121531011081502914),(657,344407132068796441154528220324963365027887),(665,224308694499386),(670,343045836751864214731432834171947199504471),(671,13208332681419566800943),(673,133605830926514),(682,14351864157160289263626),(683,4827785482278861670450123736801302),(684,14499438098204019736582),(685,1747451633954258978),(686,282280554242609088729612304402),(687,14942159955973048975366),(688,15089733908562725388294),(689,1842027226129039394),(690,3449143),(691,3481903),(692,235851754471504),(693,3547439),(694,1364693503376367672),(696,3350793),(697,3481873),(698,3514641),(699,3449113),(700,3547417),(701,37783396411920546150154262),(702,3416349),(703,6936817980582996082735),(707,3514655),(708,3547423),(709,1769969632091111458),(710,1787984030600593442),(711,1805998429110075426),(712,3210026235790281269265),(713,219910647988282),(714,623996741465653901774352547927),(715,3186983),(717,3186987),(719,133603012305046),(720,19193585689),(721,170977212579878),(722,176474837868582),(724,23018946630),(725,3186995),(727,3055923),(728,1116992773347090489),(729,48384350666777),(732,3547447),(733,4316911943906366947368),(734,1139525067819786304),(735,67404588155049736370610322),(736,80273610948643),(741,3547457),(742,3187043),(743,2028448957264014187361744988487686),(744,222109671243834),(745,307039356319737415769300418588),(746,3285347),(747,14942313105852063088706),(748,15052993570294320398402),(749,3187019),(752,3383631),(754,5369315354),(755,3514703),(757,3187027),(760,1616840650576674838),(761,139101174431920),(763,3514711),(765,1085484072456175761),(766,16175087821),(767,3318109),(768,80273610948709),(771,14315123807345938333762),(772,8302034751047790174353),(774,1035908187906162790),(775,1089951383434608754),(776,3383655),(777,3449191),(778,1094490721619607746),(784,463919145969467414),(785,131951194357894),(786,106394622413788640529014812),(789,102816619552907),(790,1116972981198831736),(792,4464634536726975152184),(793,657604719695413264),(795,19193634875),(797,1544791853705740358),(798,136905507012824),(799,1085497816552898754),(800,1949911),(801,1441187618846343197),(802,12550791322),(803,8892402621749313249456),(804,886466024577175432226432016431),(808,9335174031209475530946),(822,1121529914053034185),(836,12550750362),(841,1035943925054292115),(861,968376736504135827),(866,9039913525042711216224),(867,139104932790425),(868,15090724729621026455581),(870,8191327264457543041159),(871,41376744806715827361410510872539250735),(909,4464634531228745654297),(948,129755929600175),(949,121510599205058),(950,3383583),(951,5132043908347059356273482127827009),(952,21542158358),(953,292766964349526058),(954,1117024664016846937),(955,238056146214968),(956,2941215),(957,157784281120816),(958,102816283074587),(959,3449209),(960,596759038729620380977033912376),(961,1445722008624889912),(962,4464634540573453647920),(963,9150593986187708997784),(964,1292599621294161976),(965,133606233923782),(966,107214867234971),(967,3383599),(968,9039769390060271616064),(969,4464634536726706651192),(970,2892063),(971,2891798),(972,1116998270905163831),(973,123708011675801),(974,3481959),(975,100617260548153),(976,1013416579524960410),(977,292766964282212369),(978,3547162),(979,102816082608270),(980,11142297321521979711530),(981,96725208244848651621761071),(982,828762948495417479),(983,157783073046566),(984,1080949676838461499),(985,15973843139),(986,8191322754810400415879),(987,8965991420966902775942),(988,1675407238955417693),(990,1085497268072161446),(991,995401079087431744),(992,139104396050640),(993,1139547611231568050),(994,1139543212849643722),(995,2629654),(996,35738154827798),(997,1121530463808848073),(998,963850593868234838),(999,3514721),(1000,4464548965583463874585),(1001,29319845686888028321480733),(1002,3481935),(1003,8892344075504450085024),(1004,3800421136335905357871),(1005,8781492448434473541767),(1006,106663165255814),(1007,107214867226682),(1008,1134987379708313724),(1009,864771402066083904),(1010,1008886590141939808),(1011,837749804301860922),(1012,14899970243),(1013,3383607),(1014,4464634531777360658488),(1015,2398346976349900914710),(1016,1544765462205054998),(1017,1292563883072208918),(1018,3449175),(1019,2810143),(1020,1292581477405999126),(1021,3383639),(1022,76473524293743483242807441),(1023,1292580925569687590),(1024,1292563332980850710),(1025,963870386218524806),(1026,819735405792378934),(1027,64684615295467717686460438),(1028,9150548936445525671993),(1029,1040432131183337622),(1030,139103053611202),(1031,9150593984536427307062),(1032,2892119),(1033,1121530462063755417),(1034,9150593972441799458873),(1035,1139547611231617208),(1036,15973753047),(1037,12617998475),(1038,136905506881720),(1039,1139516821147631770),(1040,103366643826827),(1041,72542633510307561460170794),(1042,3579082729848245289008),(1043,1121524412534538294),(1044,122060220686486),(1045,12953297049),(1046,1085473625686343855),(1047,1094504467326779566),(1048,292766964349526054),(1049,53332488618058),(1050,66526963753033),(1051,1135044010932404326),(1052,1139547611231748312),(1053,2744607),(1054,1121524414682021974),(1055,9335137999662871871633),(1056,1950089428668399638),(1057,1044962120432017583),(1058,1040432130981970062),(1059,1134992872366907451),(1060,8929061886975671803965),(1061,130857387450534),(1062,35737886392342),(1063,783706608773414958),(1064,8781492448984833335435),(1065,26391433494550),(1066,9150670558927857172656),(1067,1035930179346415643),(1068,842274297670213779),(1069,72846562277375322143342768),(1070,9335137990867450216649),(1071,1441187618644942865),(1072,122059347935315),(1073,103366642786347),(1074,12550873242),(1075,337597330892960171386547914506419936174127),(1076,1085491219483205826),(1077,2028404386888058061867123749240838),(1078,1693488165703065656),(1079,13872496542762679066649),(1080,1085498367919390769),(1081,139104395927753),(1082,13872496542762075086873),(1083,13208332681418425950255),(1084,130857051480203),(1085,11806461178466844139537),(1086,1139543212849643690),(1087,931027632943218496799532130360),(1088,139104597450972),(1090,9335052415876587913410),(1091,544965794837250073),(1092,139102986404019),(1093,97025631923318545212702776),(1094,16980476124),(1095,1103514963975757970),(1096,1085497268072218825),(1097,1085498367650955313),(1098,14899765402),(1099,108208195993492474487914566),(1100,1139544860908855483),(1101,1080969473349263407),(1102,1080959577744744497),(1103,138548666589208),(1104,133605092835482),(1105,1013431426757615810),(1106,999917328870465671),(1107,8191349782456284315798),(1108,1013429227600052418),(1109,68010268676081000415510678),(1110,139103389196475),(1111,123709890822338),(1112,13872496542762007986201),(1113,122059885076619),(1114,22747117217981707814492105132234708518114557288477),(1115,8486326530506415587462),(1116,684627416971264024),(1117,2250768520160596934678),(1118,12953452704),(1119,1094477526070509718),(1120,136905573728361),(1121,1094477526070542490),(1122,1013431976714641568),(1123,1139543211440177346),(1124,1094496769738989718),(1125,139103120760986),(1126,1585320401323089945),(1127,999917328870744214),(1128,8966135545502237212859),(1129,131955825467451),(1130,396364601467551766),(1131,157786428899416),(1132,122059885224090),(1133,157236001456153),(1134,1094498968359362743),(1135,101167351906451),(1136,1071983718934585510),(1137,134156727935186),(1138,30790016974870),(1139,136905573990589),(1140,1441220604597829661),(1141,1022428728394137754),(1142,9187564047074940551344),(1143,5050921703014662662329309477413009),(1144,3579064714900986707990),(1145,869298094524833945),(1146,1013429226861772953),(1147,1085498363892015185),(1148,7626978365444732941555844298317849),(1149,16443203754),(1150,157786428866640),(1151,53332220182554),(1152,53332219740177),(1153,157234122432534),(1154,436896997308579865),(1155,139104194674893),(1156,1099011914909311159),(1157,130857051701387),(1158,106114684551321),(1159,69521425955105635693035714),(1160,436897547735875654),(1161,102815746965565),(1162,1950157048700657686),(1163,133051108532248),(1164,134156727894231),(1165,1585335794821431325),(1166,2809878),(1167,48384350765078),(1168,436897547735482390),(1169,1121530463943065810),(1170,4612122915974116999197),(1171,396364600662482970),(1172,999917878962176135),(1173,61057026490673648194666635),(1174,1094477526070411403),(1175,193522167455817),(1176,886466024577107878232021458991),(1177,1139534415011578050),(1178,869297544769020057),(1179,344406966280504147000104737934856757633071),(1180,42041886238856778030345953599317008431),(1181,136905506832567),(1182,1035929081647349934),(1183,134706483708114),(1184,16309305554),(1185,16309346514),(1186,1540287703315832914),(1187,157236001693722),(1188,1974494),(1189,1974487),(1190,103366643654795),(1191,136905506963639),(1192,1139547611298758872),(1193,1892574),(1194,71939646596776410226499778),(1195,74962256325246109491986630),(1196,1121530463808970968),(1197,1139547611231781084),(1199,9335174031210750476482),(1200,1860043276859138130),(1201,122060556353741),(1202,1441218405574606873),(1203,9335052415876789240002),(1204,4464634540575601393744),(1205,8892402629995448893585),(1206,463924093839401040),(1207,53332488568849),(1208,5369282586),(1209,8818566106408933826770),(1210,436896997980028953),(1211,1396163716999209010),(1212,941305654340567110),(1213,19193847863),(1214,1076485120411271378),(1215,139104530301141),(1216,869297544366366874),(1217,5132046388157659617910809002967087),(1218,1974497),(1219,116561857282242),(1220,873796744135131270),(1221,157242713587887),(1222,4464634531777360658457),(1223,101167352135815),(1224,1121530462130938039),(1225,47832514355250),(1226,4966629402),(1227,16175128798),(1228,131951059804241),(1229,5111721881942436534074423359578159),(1230,19193847833),(1231,1040432681274515591),(1232,8892344075504718160017),(1233,1013431975707648145),(1234,3547158),(1235,1139540462862344379),(1236,1540347076943732758),(1237,626471715292707876371197075512),(1238,9187573055923462873301),(1239,157784281153592),(1240,188022327369750),(1241,999917878962077719),(1242,71938244396500788295458962),(1243,66526292623385),(1244,103674724075314193145274424),(1245,7626953570371634206016490371997718),(1246,710650429112027053534472577049),(1247,139104597278905),(1248,2810232853308883049271527933118196273407074351),(1249,122060555247643),(1250,122060556353611),(1251,122060555313227),(1252,138555110080632),(1253,138554706690072),(1254,999917328870269063),(1255,8929224051753341321418),(1257,8892402627248079315142),(1258,134702725046426),(1259,1085473625686147217),(1260,1085498367919333575),(1261,106115489857689),(1262,183625354764362),(1263,133606502359242),(1264,1008923974476701785),(1265,139104530219191),(1266,183624683593798),(1267,3813582614325187519925473963836223475000139810),(1268,16980517084),(1269,133056008208589),(1270,139101174431904),(1271,1085473625417711761),(1272,62871706699349633019265160),(1273,139104597278907),(1274,2343067),(1275,1094492920508293259),(1276,53332488618010),(1277,122060556165259),(1278,120960373448843),(1279,9335174020762101293152),(1280,53332220182550),(1281,22416023632),(1282,12618099930801560543254),(1283,995407130697097394),(1284,29319845722916825340444701),(1285,72846082666534654858248352),(1286,138548129259536),(1287,1139543211641413819),(1288,139104597409985),(1289,1540287703315832854),(1290,9298240007917234913482),(1291,106115422945440),(1292,16980345037),(1293,1094477526137757862),(1294,1139543212379734217),(1295,1585335794821365789),(1296,121509458231453),(1297,9298240007917235052746),(1298,12212194982943049449538),(1299,183625354764368),(1300,136905506881719),(1301,1139543210836107409),(1302,8892375605650314936494),(1303,9335119975917305544858),(1304,133603213631627),(1305,1504334232372830282),(1306,1121515617918664857),(1307,1892567),(1308,1360120625792147501),(1309,1139540462862344349),(1310,139104932921527),(1311,28319404456142044678107750821169148662448158375958),(1312,139104932823227),(1313,1094478076094898346),(1314,76472786185261716392566937),(1315,102816619405466),(1317,2343063),(1318,133605830877331),(1319,157233853972505),(1320,8966117537701804040339),(1321,166038134448166),(1322,999914029798981786),(1323,1094478076094898330),(1324,1094477525197996179),(1325,136905506832571),(1326,1585333595798167632),(1327,139104395952333),(1328,9298167922282764378208),(1329,139104932790456),(1330,139104530170013),(1331,139104530301116),(1332,13209463093723271061574),(1333,9003105600339402604630),(1334,623977397139744859748848500783),(1335,116009685147786),(1336,846779546028163211),(1337,4612122915974116933661),(1338,170157800778028178477796698952234409672733),(1339,74958713870249142851657775),(1340,102816284008602),(1341,76171476923422911161360406),(1343,102266796220470),(1344,15089733922307694616582),(1345,14315123796898765725730),(1346,1013431425616593053),(1347,14905419607257471377442),(1348,103916399575194),(1349,819734303528853558),(1350,139100771664029),(1351,133605831155925),(1352,1085463728873414798),(1353,103366643802266),(1354,133606166700245),(1355,139104597278899),(1356,122060556288147),(1357,133603280773290),(1358,8929021365024385925136),(1359,8966158070648139251906),(1360,136905506963643),(1361,103366643761299),(1362,226505905635416),(1363,1008906933858443360),(1364,9335052415876453646490),(1365,6789226013595078623279),(1366,138550679396406),(1367,1008921229120831632),(1368,8486511180284925698087),(1369,6899906535768877908119),(1370,8486502191235264069766),(1371,8486502191231237513350),(1372,133605831139506),(1373,16309305559),(1374,1040432681274695830),(1375,64684099083895969310842941),(1376,71939609680754869359984774),(1377,554652754939808653133839728775),(1378,132506990543024),(1379,71939609536631984769859759),(1380,8892348568106947690634),(1381,1017935575335125146),(1382,1071983720074961031),(1383,76473524208156399027896474),(1384,75264524651099022461124785),(1385,71938244450550581296488618),(1386,9335174031211019157688),(1387,133605830893746),(1388,56630755123225),(1389,614074478115220895811844366383),(1390,131953878859803),(1391,138553498271803),(1392,138553499009120),(1393,139104865853560),(1394,8781690634858845749382),(1395,1094505566838505638),(1396,1035945574924869696),(1397,1094505566905884838),(1398,12550873258),(1399,1139540461117464759),(1400,72846562326919316359364784),(1401,206716307021912),(1402,73450730043779953600913542),(1403,193520556769297),(1404,127558852591782),(1405,12550873263),(1406,106115422830752),(1407,1071980969685639343),(1408,100617260572822),(1409,106115422871712),(1410,67103352950441142543122578),(1411,8523413698176957669511),(1412,589326863472449989976341733542),(1413,1139540461520175292),(1414,122060555919499),(1415,9039899958162292932664),(1416,1139516821147680944),(1417,1121528814205984944),(1418,132506990485680),(1419,914332989407846546),(1420,72846082666534655126831298),(1421,139104597450940),(1422,1094501165637755054),(1423,999920077649698973),(1424,53332488683542),(1425,133606166700233),(1426,136905574211810),(1427,139104933011687),(1428,8892398124748299206850),(1429,9150422813659485626426),(1430,9150404799260976144438),(1431,1121523865061171383),(1432,1121502422637977753),(1433,1117015867252736089),(1434,139101174423728),(1435,70428415494743934782554306),(1436,8929233021562488823895),(1437,586850076478031976435410927754),(1438,1818799),(1439,9150449805020680085568),(1440,103366643630227),(1441,58639839069350577686372486),(1442,15503966383),(1443,122056126210131),(1444,1134986279256858705),(1445,16443203759),(1446,7969822190145430036616),(1447,75263159416379038799962248),(1448,702640713217220636),(1449,106115490046128),(1450,138552827920470),(1451,1135033558256771143),(1452,9150666055327894225062),(1453,136904768463032),(1454,1071986468854382766),(1455,1089997561311977543),(1456,15503990959),(1457,878304191180750906),(1458,846779546229465235),(1459,968375087236792473),(1460,1094498966815842487),(1461,103366643826731),(1462,873801694353686703),(1463,1094496769738989703),(1464,15089733908563463725062),(1465,999920077112828061),(1466,102816619511965),(1467,626468993401386954674701606967),(1468,1094477526137757831),(1469,102816686727318),(1470,968375087236792467),(1471,1040432681274720431),(1473,71938244446040934288015515),(1474,139100771729562),(1475,83019638210648),(1476,1139547611231748280),(1477,8892285521561394888849),(1478,837749804301860979),(1479,1139516821147631786),(1480,139104396001450),(1481,1139544861982597307),(1482,139104932995265),(1483,117659959230487),(1484,963872585039691799),(1485,463901001410535446),(1486,9150620988537844391975),(1487,133605092442262),(1488,96722330575285655590895663),(1489,1396163716999208998),(1490,254551317058779366365930851627030106357789),(1491,108211184352500725832146982),(1493,35738154827802),(1494,1441187618913443865),(1495,138554573168781),(1496,292764765258956817),(1497,134703195054263),(1498,130857722790027),(1499,30512415142921494554340498472751596277476203348017),(1500,138554707279968),(1501,1950106471165780006),(1502,16980533405),(1503,1990851),(1504,1099011913835569335),(1505,8781523980780100255919),(1506,122408351372412926619615298),(1507,123315045737123898500644930),(1508,5132066191266364234293264848969775),(1509,64684431138816591129526358),(1510,65288783485255803557019783),(1511,1071953480082636939),(1512,7895909093815544946774),(1513,344407132089170459228740622349889027186735),(1514,134156727500947),(1516,1121530463808970936),(1517,1121530462734844057),(1518,963856087936098331),(1519,132507124736170),(1520,343046002601127543791031210324177097244719),(1522,16175055023),(1523,9335115473417257050290),(1524,1062182780431411356492863127581),(1525,16980517089),(1526,35738087718941),(1527,16980516957),(1528,139104395854000),(1529,227053110976534),(1530,274752016621166614),(1531,1139544311354597559),(1532,176475576098838),(1533,133055268962363),(1534,71116131911253092294913902682617126936),(1535,19193618461),(1536,123709823795354),(1537,1139547607943045273),(1538,139104395952245),(1539,1139547611231649980),(1540,73451135912666031086510254),(1541,76472860125376342553804960),(1542,136902151209120),(1543,157783140196394),(1544,343046002601182000455533369849965577691183),(1546,133055269281878),(1547,16980517049),(1548,14362820694),(1549,64684283546847403920375894),(1550,139104530260151),(1551,1085497268072161425),(1553,1121523314298642585),(1554,12685074598),(1555,75263934305763912670789792),(1557,157242512302119),(1558,626472622060742500288000098418),(1559,1441218405574606903),(1560,96723363592974675926261820),(1561,57125324059521076750049297),(1562,6715317470896962609180),(1563,37783396393906147640705080),(1565,1288135058758754368),(1566,12550791325),(1568,3894685688487730960623004973129745),(1570,71939314343690258917744775),(1571,309521583406453126157295878199),(1572,12987642814170781196376),(1573,133053792886848),(1574,1139547608614191257),(1575,5111617873820314880344806811770896),(1576,133053121798198),(1577,139104395591761),(1578,12550856861),(1579,16980074653),(1580,29058850871),(1581,23690141751),(1582,544983388030165042),(1585,292766964282376209),(1586,1099011912292032595),(1587,842274297670221871),(1588,25841342136342),(1589,94011398602774),(1591,842274297670385818),(1592,5132063719620441068171849989021761),(1593,9335137991415393902770),(1594,129757338747019),(1595,8264988124565960966240),(1597,102816686727303),(1599,1135039057962213437),(1600,2028448957264014187378789499396130),(1601,9335174015264543154262),(1602,238047489024038),(1606,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc0b582350461 0x159c2e1815d837a 0x11a17dc5850eda 0x1b741234047888e) (w 0x11860eb8aaa848f 0x120616782c90901 0x28d2314ca39051d 0x4cc09785290676)) (q (w 0x2c412c829713aa 0x1a4602f80868d0f 0x24f2360c53b186d 0x43c5e547bb83e6) (w 0x257663f82aa9107 0x2e124e8c20b01e1 0x7643f049d583e6 0xafc2e086010f9a))) (q (q (w 0x1a1a0ecc633100a 0xafe02381130016 0xbf61a382fd08a1 0x44c0ec80110d0d) (w 0x764007868683b3 0x7660898047057e 0xafe37285910ccd 0x16461de8c41189d)) (q (w 0x1d9c15f853b0791 0x16462c886e50cce 0x20240eb82970afd 0xbb40ec85910cb6) (w 0xcfc40241d998ae 0x2c00780110826 0x2c434382790266 0x10c0844591852e)))) (q (q (q (w 0x3142e1876d027e 0x1dcc3e482ad0192 0x164608985908b83 0x44c2c887150d0d) (w 0x2e1a2c8c11310ca 0x2c45a680f1076a 0xfc407180f48c03 0x10ac300803b006a)) (q (w 0x9e409981f90826 0xfc608982970162 0x25c084804513b9 0x6fc09f814102f2) (w 0x180c2b585890bc2 0x2f142cb844d0c16 0x6c2084ca871506 0x1d9c543852d178a))) (q (q (w 0xaac11d87510d6a 0x1db43fa85c31362 0x25ec17187c90b06 0x10c3d241798196) (w 0x166c226819b0c16 0x2a1c5418109178a 0x25343db410983a2 0x32459041b184f2)) (q (w 0x4265438109178a 0x11c0ec859107e1 0x12ea0ecc11310ca 0x14b43ae43f18596) (w 0x44c52381d88b23 0x91c1e4864c83b3 0x6a4146853b031a 0x6ec15681bd02c2))))) (q (q (q (q (w 0xa3419341a98afe 0x194c32680cb083a 0xab414081a8848f 0x159c28b824703ae) (w 0x6a63b685c30b0a 0x1cb435b875300e5 0x2904039c6691692 0x3f41fd813f0352)) (q (w 0x113c3e78bfc848f 0x194c545841d03ae 0x25ec36e86a50d16 0x113a0d4c5170352) (w 0x194c54580710242 0x3bc2ba87cf0d16 0x4860dd87730b4e 0x15d65208413067d))) (q (q (w 0x4840eb86530cd2 0x9e413d81ed0332 0x664544457f85da 0x19a22cbc2810ee6) (w 0x15fc2cb81d70532 0x6a617681a9048e 0x9ec0f681990241 0x3940d4412184f2)) (q (w 0x105c17e41a984b2 0xf242f4860b0836 0x1b6434a8351043a 0x6a438987330cb6) (w 0x145c0ec82ed01ca 0x1b8c20e81248353 0x145c52d852d0d3e 0x32040dd412581fa)))) (q (q (q (w 0x12f40cc841b082e 0x28fc171876504ee 0x1d4c3f080cb14b6 0x1b9c351872d0d6e) (w 0x10141fd85511482 0x1fd42b28115022e 0x16142b385830c26 0x3f409f876d0c06)) (q (w 0x32c47d84e6843b 0x87414c82710dce 0x3f409f85830fea 0x764202812505da) (w 0x107434f41258352 0x7ec628833f0a5a 0x10541e2421d84f2 0xc9c4d8841d0832))) (q (q (w 0xb8c3e485830fea 0x4a123c0cb12f6 0xb3c07881a3006a 0x85c10a827f17aa) (w 0x11ac05b82091542 0x1a2c296841d0dc6 0x87610e8281048e 0x1360b484130099)) (q (w 0x20120b4c2790aea 0x300c0fc800b001e 0x5a613c81690dce 0x5a414c804d0dcd) (w 0xbb40238125043a 0x13612c81a903b2 0xbb40268c8317c1 0x31c42a6404d83b2)))))) (q (q (q (q (q (w 0x5a661782be824b 0xfec0b482810249 0x1db430184ff0b86 0x49617680fd027e) (w 0x494329880f1201 0xa343b3412581fa 0x15440b881790d42 0x76c5bb893682f3)) (q (w 0x5e6176817918e2 0x2e941a58c7110e1 0x113422881710ede 0x1b54345880f0dca) (w 0x4940bc86dd0d4a 0x3f409f876d0c06 0x1340ec82ed0aa2 0x197c08e8666824b))) (q (q (w 0x18940eb889d0c9e 0x180c4d887ab02d2 0x1db43fa85670b86 0x32c4bd85830b0a) (w 0x2e94619416985da 0x203c37281d70242 0x1a9436a868b0ca6 0x48617681690dba)) (q (w 0x5c4638898303b5 0x4840bc880f0dca 0x7641768551024a 0x31c0614121809a) (w 0x1360ec804d0242 0x263c118801f13a1 0xa3423040c381a2 0x14b43e287e0818f)))) (q (q (q (w 0x237430786230243 0x101408b840708ce 0x319c092c8590aa2 0xbb402382530186) (w 0x30c0924169809a 0x1a844748766824b 0x154409282350a7a 0x3f409f876d0b86)) (q (w 0x4542df8a44824b 0x31bc02381250496 0x92c0ec804d02d2 0x2fa42e44125809a) (w 0x5c660a873c82d3 0x4543e680d1079d 0x4941258c67022e 0x1bda026c2ed009a))) (q (q (w 0x2d3a092c7610a5e 0x5e600980350d22 0x28d401d85130a51 0x10fc2a541a9969e) (w 0x96428882a30352 0x20141428c1083b3 0x76e00587df0fc2 0x1134130853b0df9)) (q (w 0x73c1da81bb055a 0xd4011808f01f2 0x23e17681e700d6 0x3d407d801d1005) (w 0x7602f8129146a 0x15440478335096d 0x159c203899b008e 0x1db430185c30b0a))))) (q (q (q (q (w 0x69417680fd027e 0x14aa047c111009a 0x3d651a82df092e 0x4c01a802301e1) (w 0x6a2094c0b102f2 0x74047812906b2 0x266c088810d03b6 0x11c176804d1832)) (q (w 0xb3c181401d84b2 0x4c2094c551011f 0x17c0d441798162 0x3d409241db82f2) (w 0x9640ed842f0856 0xbb4023899b003a 0x2f4a00ec04d0252 0x11c094801d03b2))) (q (q (w 0x760268c1905da 0xb6c059803d01f5 0x2f3201eca3501ea 0x28d407a803d0166) (w 0x79426d403d84a6 0x94c0d440f58aa2 0x10ac059813081f7 0x4a605880f08167)) (q (w 0xc4c49e822b01f1 0x14a428782df1846 0x4c61298a350a56 0x12605882a30091) (w 0x6a641182610ded 0x19520edc52f0ca9 0x14bc3f041e7941a 0x2c00780110fce)))) (q (q (q (w 0x8c400f8128843b 0x1cc31b424781a2 0x2aac0d4853b0dfa 0x874176803d1136) (w 0x2c4099403d84a6 0x3d444d8aab0502 0x10bc0bc833d066e 0x91c3ee82ed007a)) (q (w 0x5e201ec253043a 0xf407d805f085e 0x94c10e82470fba 0x10c40ec8048807b) (w 0x154400e803d011e 0x760268c19008e 0x306417689c11335 0x24041cd8970807b))) (q (q (w 0x2a2c14181030f46 0x1265e4868b0ca6 0x1f542e18bb717f9 0x4fc2c2876d0b0e) (w 0x1a9434582830206 0x1b3c02489390dba 0x306417680e5007a 0xf600e8517009a)) (q (w 0x1bf432a80c70d19 0x211c2308a0c8093 0x1be2024c2ed0092 0x24f40fb805f8a5a) (w 0x1bdc0e784d90922 0x1bf4346828d1556 0x94c10e82ed0aa2 0x1d944778b1c80e7))))))) (q (q (q (q (q (q (w 0x73c298852f0ec2 0x12410e807314da 0x297a024c25305da 0x31e6268073885a) (w 0x1bdc063800f16c5 0xd3c20b89e681eb 0x180c228844d069a 0x160c3b683b50fea)) (q (w 0x1d34358813f102e 0x3ee56e869d0eba 0x14c407d808f018d 0x30c02480f50a46) (w 0x154400e803d04a6 0x13460c82ed008e 0xf656d86d0803b 0x170c3b3825f1861))) (q (q (w 0x2ab44bd876d0a5e 0x12660c82ed007a 0x1f22047cbf90fdd 0x30b2063c0cb04be) (w 0xaaa07ac5510e56 0x3d411d8bf5011e 0x32c06381cf0a62 0x27a4370408f94ee)) (q (w 0xbb401e8431011e 0x194a024c0491832 0xf41d38a7703ae 0x3064176804910ce) (w 0x12644582ae807b 0x15ac2c48a4b02b9 0x14ec226860b0b96 0x422047ca730b82)))) (q (q (q (w 0x86c04781d514ea 0x18a2047c835077a 0x31e2e5856b0512 0x153407dc4bf0ded) (w 0x31c305844d0826 0x1a9c14080490486 0x12637e86f30dd6 0x1242e081690559)) (q (w 0x1bcc0478835077a 0xa3a024c6a70dd6 0x1bcc37586a7023a 0x31e37b81d503a2) (w 0x31411883e70abd 0x4fc0a080b70192 0x146a084c56b0b12 0x13742eb848b0706))) (q (q (w 0x1134228834b069a 0x2a1c084860b0c72 0x20d41de8551046a 0x23dc228411d839e) (w 0x17243bf87cf0a42 0x47608e82ab0b8a 0x1240e786f7018e 0x1bcc37d83bd011e)) (q (w 0x1262a886a70dd6 0x3d2047c3a705d9 0x73c29787670a62 0x23c17681d70cce) (w 0x174a063c2ed0092 0x113207ac34d0706 0x1dfc301851f0f72 0x98c09f85830eda))))) (q (q (q (q (w 0x1d4c2c786270a62 0x4fa0aec3bd0d6e 0x152c13184fb0f12 0xa14153815d0862) (w 0x7441de8281091a 0x4743b0415d83aa 0x154435b87530e5a 0x65a08ec1cf077a)) (q (w 0xdfc1c1839d05ca 0x11341a68c8d083e 0x17e4305863908a2 0x158c2ff81090c36) (w 0xef411a8a870b16 0x42641a81d503a2 0x2fa422880f50899 0xaac3f685c90f9e))) (q (q (w 0x3d641a83bd0212 0x193c35887fd0d65 0x2442084c5510d56 0xb04161872118a6) (w 0x1d34629896882d3 0x5a407a846d08d2 0x14c4297811d0212 0x23c0e781d702ba)) (q (w 0xf402480c7077a 0xbb40268c19003a 0x2d9c1068528803b 0x20fa01ec3e104a6) (w 0x9a409f40498aa2 0x72026c2fb0ee6 0x92c49e401d888e 0x12a4589408f83e6)))) (q (q (q (w 0x5cc3a084910906 0x73c112874302d6 0x160c3a387c90aca 0x32c4bd8c5d01de) (w 0x31e0cc81ed0aa2 0x1b6c5538c570e91 0xbb413c827b018e 0x2052063c1130e62)) (q (w 0x1924155874111de 0x159c3ea85c30e86 0x1db432e81cf0c26 0x1e8c3e485830b0a) (w 0x154436d80cb12f6 0xa5c06340ef8e32 0x31cc3a140c7803a 0x27fc3a38c5d03da))) (q (q (w 0x2e8207ac01d0db6 0x1d24296828d116a 0x1db42e180f50b2a 0x1a5c17686db12f6) (w 0x30c63b40f5803a 0x11c07a824b10b2 0x14b445a40c3803a 0x3d414c874881eb)) (q (w 0x19742e182ab102a 0x32c4bd87a30eda 0x298207ac2810db6 0x1a5c06180f50532) (w 0x7439882ed018e 0x31e2d182248187 0x3ba07ac551174d 0x1b6c298874504be)))))) (q (q (q (q (q (w 0x12fc18681b281df 0x12fc3a140498092 0xa0c34b84310a9a 0x42629787490502) (w 0x13602680b70f91 0x75c3a180490cb9 0x12638c8551039e 0x1d2402481090099)) (q (w 0x3bc29887450a5e 0xbb439880c30de2 0x21a00ec447003a 0x96440e40498676) (w 0x1544260896a809b 0x8ec1de85208187 0x4260fd827881df 0x2bba08ec5cd1505))) (q (q (w 0x30d4350415d897e 0x5e617286f482d3 0x2b220d4c55116b9 0x6ce167800f0596) (w 0x7662a8887d0e15 0x24c2121c7011899 0x17d42b587d50f3a 0x241c12142478bf2)) (q (w 0x8d45dd42438aa2 0x119429f88170c32 0xef4387824308be 0x2ba412383a1076a) (w 0xe5c38481730e0a 0x1c0a121c6d30196 0x90e121825f888e 0x6643ea879d01e9)))) (q (q (q (w 0x5cc11280c70b6a 0x179c51340f58196 0x14fc1688617069a 0x13e41b4845f0bda) (w 0xd9c07a81ed013a 0xe841d183bb076e 0x1c0c12380cb15d2 0x1c44296870d088e)) (q (w 0x1c1437f87070486 0x7436987090d7a 0x5ac529808c81eb 0x2b042448acd003e) (w 0xd2c1a886570aa2 0x1af41a4834505c2 0x91e0f682248487 0x9da142c5070a4d))) (q (q (w 0x300c3884247848e 0xa26298852d0dd2 0x141c1d242a78e02 0xa9e00e82a70e1a) (w 0xa9c23182890e19 0xa2600e80f50e02 0x13841a585bd0a35 0x1fd4301839f08a2)) (q (w 0x25ec2c1876d0efe 0x111c38180cb077a 0x12fc41742a78e1e 0xa9c386825d0e16) (w 0x114215fc7050da6 0x180c1d082430682 0x1db43fa85670faa 0x1a3c36485830b0a))))) (q (q (q (q (w 0xafc374853318ae 0x111c38180cb077a 0x14d4153870d08c6 0x1b4c38286ff0d52) (w 0x124c51642438e1e 0x17f4231870111a2 0x1c34374870b08c6 0x90c388852d0a5e)) (q (w 0x3d400e80470512 0x14c404786e881eb 0x23e00e80f50e1a 0x2de442c8a310fc5) (w 0x90e388852f0dd2 0x74129870104d6 0x1f14385426b81ea 0x34406687e3063a))) (q (q (w 0x6640ec42898aa2 0x3e20ecc567037e 0x122c43987c1061e 0x142428d82df0e16) (w 0xe741b384f309f6 0x5ac0ec86350bea 0x154448382890462 0xef438482e50e02)) (q (w 0x1e7444b870a83b3 0xe8440385f50696 0xa2638482e5072e 0x73c1a58bf10e15) (w 0x15ac2f381bd144e 0x5ac23c86190c2e 0x117c14480b70462 0xef438482e503b2)))) (q (q (q (w 0x1c14023824b0486 0x3d4047826b0e1e 0x7412f801d0d7a 0x7660e78852811f) (w 0x1544483813115c9 0x1532098c253133e 0x8b462684c30412 0x1c04611880d04a6)) (q (w 0x90c23e8a3c8487 0xf6380803d0262 0x1ba2098cc4b0e21 0x118c4a742438a5e) (w 0x11c00e803d0262 0x26a201ec0f5011e 0x15142c189fd0fea 0x68c05b84b90282))) (q (q (w 0x1f8c5bd831d1036 0x14b4374871110b2 0x23c07a899f0a62 0x1c3c38183bd0e1a) (w 0xf600e8705007a 0xf2023c5310dd1 0xf622380f50496 0x1ba442c87911211)) (q (w 0x267c60e87110a5e 0xf423180f5003a 0x2da41214131811e 0x3d40988c1d0e22) (w 0x23c01e8463003a 0xf612a89ec803b 0x276a047c2090a85 0x2fdc2a540f58522)))))))) (q (q (q (q (q (q (q (w 0x5444f741318a16 0xa2606a873684d7 0x1d943ec8c090eb5 0xd4429785310dce) (w 0xa9e0e782ed141a 0x1a3437e841d00ed 0xa9c03bc6d10caa 0x2d5215fc2bd054f)) (q (w 0x9ac41582bf088e 0xf4570801d007a 0x27b400e403d803a 0xb462978760857f) (w 0xf615f803d0249 0xc344068a5f06c9 0x12fc0d9855117e2 0x1c0c188e0857f))) (q (q (w 0x12dc23281a51122 0x15241fc880d0a16 0x154415f82b30a9a 0x60e25f81a90366) (w 0x23c4b8846316ad 0x2d2435187650206 0xaa403b852f0a62 0x6960a88147088e)) (q (w 0x51c0a882a70551 0x69415b8447003a 0x7401e81510306 0xa9e2f9801c834b) (w 0x74159c15103d1 0xa9e01e81a5054e 0x111c15482d100ed 0x5440a381a5054e)))) (q (q (q (w 0x2b7a03bc01d007a 0x1dc3a186f10306 0xf600e803d02a2 0x1de298852f0ec9) (w 0x17e03b805f0df9 0xf20c1c52f0de1 0x3d201ec01d04aa 0xa4415b40f582a2)) (q (w 0x2f9a153c255034b 0xa5425f8549041a 0xe0215fc01d007a 0x1ce430581fb0ad6) (w 0x10741a8852d089e 0x1cf434a865b0e62 0xa4415c8003088e 0x73c2a88935057e))) (q (q (w 0xbb401e80f5054e 0xe00e8255003a 0xa4415c82b3056d 0x954001803d003a) (w 0x31ac25d4003803a 0x13fc377403d8aa2 0x5043b680770c06 0x8dc570803d08c6)) (q (w 0xa7c17682bd028e 0xc740b580b7127a 0x334116898f0026 0x8245b381b3045e) (w 0x74001824f04d6 0x8b405b816b03b2 0xbb41278209045e 0xbb201ec01d0006))))) (q (q (q (q (w 0x8bc05b81cf10a6 0x93c612820902d6 0x29ea07ac01d0006 0x2dc07682891322) (w 0x93c10b8209045e 0x26220a3c151028e 0x51a11bc2311586 0xa7c07a82bd007a)) (q (w 0x2b8400e8003049e 0x169a01ec01d053e 0x5ac0db834b0ad2 0x119411681991122) (w 0x1b14285820d096e 0x152420983f9101a 0x154425f81a90a9a 0xadc0d981cf05da))) (q (q (w 0x51e0b5885281eb 0x6a6117822d016e 0xf417682b7039e 0x6de00e8003049e) (w 0x2cbc27f80770ddd 0x66463a84d503ee 0x180c22381cf0376 0x5042c2876d0ace)) (q (w 0x2dc0768ae102a2 0x5441278231046e 0x28d423285fc846f 0xa261278bd91322) (w 0xa22153cbdd0ddd 0xa9a144c20d03ee 0x161c3e7813f09fe 0xacc2d381bc8567)))) (q (q (q (w 0x8dc0b5828915c2 0x23cc0d980f5036e 0xae40a882b7039e 0x74001824f007a) (w 0x5440f4844705da 0x93c01e82b9056e 0x213a01ec01d0006 0x208405b816b10a6)) (q (w 0x3d6117822d131e 0xa4415b81cf03e6 0xc127803d10b2 0x78c0ac4003803a) (w 0x4fa00ec2b9056e 0x14c43ae403d854e 0x3d20dbc6f70367 0x73c0f9822f16ca))) (q (q (w 0x4c40db80f5856e 0x6d4001829f003a 0xb943aa42378892 0x8da153c5b30513) (w 0xf3437d42378492 0x162461581bc8567 0xf3432542bf8ad6 0x113422783510cce)) (q (w 0xc0f48b9517de 0x52c3058449036a 0xafc15082b70572 0xa8412482b7039e) (w 0x92415c4237846e 0x97e4ce825e85a3 0xbee20989e90e15 0x97c3b68603089a)))))) (q (q (q (q (q (w 0x11240da80030ce6 0x934531425f846e 0x97c1da83cd0e1e 0x6d400182370ce6) (w 0xacc33842378892 0xace4ce868484bf 0xbf622484471665 0x1cf201ec4470079)) (q (w 0xf2181c44717a2 0xc0c226860b0b12 0xc0e4ce8670807b 0x182c2c482b30a5e) (w 0x6d400182fd007a 0x107435042b38892 0x2cbc1068ad0861b 0xafc305430f9322))) (q (q (w 0x111c32d42bf839e 0xd440ed431386a2 0x2d2415c814b03b7 0x6d400182fd08a2) (w 0xc9e15c814b0892 0xed418784470e6d 0x2d22189c31308a2 0x19fa0edc45103b6)) (q (w 0x76c1da83bf061e 0xc4c22481b50006 0xae40a582bf064e 0x1a020edc249056e) (w 0x49215fc6710a62 0xc12481db003a 0x3d200ec449036a 0x1cf200ec01d036a)))) (q (q (q (w 0x1d9a07ac685077e 0x92400e41db861a 0xb742638b5c803b 0x2f6424a83a907e6) (w 0x24f44c8852708fa 0x82410b8c25045e 0x11240da80030aa2 0x1074346430d803a)) (q (w 0x29c27b80770dfa 0xf4226839701ba 0x11240da800305fa 0x85c117898f0566) (w 0xc3400e829d0412 0x76124801d0522 0x113201ec52f0df5 0x1c4203bc4490eea))) (q (q (w 0xace11b801d0486 0xbf620e8c550d1d 0xc361df88d71339 0xc33984470e06) (w 0x1c4417e8449036a 0x761598237003a 0x301a11bc9991401 0x11fc4a742b3853e)) (q (w 0x154c1288a1b0946 0xc3e25788dc85fb 0x37434980a314b2 0x140c13682b28627) (w 0xa9400e8952864f 0xcd44a482a6866b 0xa9e152801d077e 0xcde26484bf16b9))))) (q (q (q (q (w 0x22fa19ec99708ca 0x9443dd433f8046 0x9e421480ac86b3 0x2b60898431163e) (w 0x8c41d9802d1569 0x4f43ca807686cb 0x104420480fd0826 0xe0610984f680ef)) (q (w 0xfd4510897d151d 0xebc55a811905d6 0xe041138b9f0766 0xdc42a98bbf12a6) (w 0xe6e4a98b1c8707 0xea60da82a5003a 0x2d5412884490705 0x394152801d0752))) (q (q (w 0x254c2514383854e 0x6d41c183a98492 0x19921c1c2a5003a 0x744a443c586a2) (w 0x16443b043c9854a 0xe0e1c1805e87cf 0x92420fc1b50f75 0xe0e19a83830853)) (q (w 0xd92215c52d0e79 0x15c4c4436586e2 0x1fa449e80770816 0x36405b82b306e2) (w 0x1db4301844d0826 0x740da87370282 0x1da21fc0b7054a 0x1cdc1b88ab9095a)))) (q (q (q (w 0x94411380b701ca 0xf2415380e5087e 0xe0c152801d0aa6 0x234c37b42a7866a) (w 0xa9e153859e887f 0xebc1d9830707e9 0xa9e12482a687eb 0xed422488170ee9)) (q (w 0xe0c07282a70492 0xa7c44442a78792 0x1134209893d08c3 0x2dc0a0876d0c06) (w 0x32143054469836a 0x2d4c20981cf089a 0x8c40b58461053e 0x11861248469045e))) (q (q (w 0x97c234c5310ec5 0x11ac1288a6288d7 0x39423083b5079a 0xa9e19a82a70706) (w 0xa5452184af13c5 0xa9c19a84288707 0x19c42978684854f 0x118606688de8853)) (q (w 0x182c2c48add027d 0x492235c99908a2 0x6d40f4446d8792 0xf24153867e88fb) (w 0x12261278ad48907 0xaca1b2c0d506c9 0x11ec27982cd101a 0x2e242818489092a))))))) (q (q (q (q (q (q (w 0x25243af82b3849e 0xa9400e85530906 0x5444f6447b88da 0x2dc2cf4237846e) (w 0x11b4241824f046e 0xef439b42378792 0x8de1e4847b046e 0x7411b824f06c9)) (q (w 0x8de19a8483054a 0xa9400e81b50679 0xd9629886f6867b 0x11b411b833d036d) (w 0xcf623486fa846f 0x93c26282b30aa5 0x1a141d489168567 0xa9c152801d036a))) (q (q (w 0x6d41ac42a7846e 0x93c19a841e8793 0x58a153c237054e 0x2e3c13c819901fa) (w 0xa5458881cf03e6 0x8de12482a7046e 0x2c440f489970f75 0x2d2420e8b50854f)) (q (w 0x19fc1df8736866b 0x19c41df86ee883f 0xfd44b98a8e88d3 0x2dba236c37116de) (w 0x132c1af447b888e 0x120e2a88c4486bf 0x2d92179c4cf05e5 0xb4c09b4489814a)))) (q (q (q (w 0x12362698ac6826f 0x10d2257c5511611 0xa6c0564435828a 0x12f6200827a815b) (w 0xd12262c4d10fb5 0x7a45a944d986a2 0x9244f644e7853e 0xdc42368ab48a1f)) (q (w 0x144e1b889cc88db 0x2ee228dc5310de1 0x2d5c2d94523846e 0x14b44a9852b8d0a) (w 0x272a29ec1710eba 0x14f40b885438786 0x265c295453d9392 0x2d7a2b4c53d0a5a))) (q (q (w 0x15a434085b3132e 0x27240b885430a7a 0x2602291c52302aa 0x92449e453d8226) (w 0x6d43a48aa712a6 0xea40bc4543846e 0x1fd41d08b570a5e 0x6d426781410b06)) (q (w 0xea45cc45698aa6 0x15d605f86850a5e 0x14bc3b383c30d09 0x15d42b483a91656) (w 0x148c2a18155036a 0x14bc1d486ee8a87 0x148c0da85430e7a 0x25240da84e68753))))) (q (q (q (q (w 0x2b605681588a47 0x6d4056824f054d 0x2b6433d40ad8752 0x1d0405681511666) (w 0x146c11b873112a6 0xea2056c2370e8a 0x2b605681570a46 0x19c2153c5310ca9)) (q (w 0x25243a145238a62 0x80c58b4543846e 0x12b427c840b0812 0x15a61b384250812) (w 0x26dc1d182e50eb1 0x5042c187f50ad2 0xe0c39b867f017e 0x53c0aa894912a6))) (q (q (w 0xea405685530a86 0x1bc42678358815b 0x6d43a285310aa6 0x240a1acc237015a) (w 0xbf40c14383817e 0x2b41ac81b50e92 0xacc1934183846e 0x2b412883590306)) (q (w 0x17c1e480ac8307 0x2e5427342b392a6 0xacc0c18157015a 0x1f5451342b3836a) (w 0xbf44a48124864f 0xbf60da80ad0566 0xfa41acc2cd09e5 0x114c2a384c30942)))) (q (q (q (w 0xbf42a988170a06 0x60c05682510566 0x60e1248a16815b 0x282a128c05f015a) (w 0x1d12159c45907ca 0x143c12842fd8a36 0x2b41684251815a 0xea64d8871285a3)) (q (w 0x9440da82b10735 0x2b605688bd05a2 0x4a128c42508b5 0xef437842b183fe) (w 0x2cf417642d18dde 0x1cf2056c0ad0737 0x18e21e4c749077a 0x14b43b043e5934a))) (q (q (w 0x2df4518801288a7 0x8045df824916f2 0x26ca22cc0ad07ce 0x116402f44e785c2) (w 0x150c59e8b1c8a87 0x38411388aa8ad3 0x2efc37883710702 0x384454890e8703)) (q (w 0x14bc1c0457586e2 0xbb411b80ad0ad2 0x1d8422c8543167a 0xdc420440ad92a6) (w 0x2b64a480ac8703 0xa545a982b50f75 0x60e59e8183015a 0x8dc0f4815705f9)))))) (q (q (q (q (q (w 0x143c0c18b5305da 0x2c74056829f015a 0x14c437a40ad8492 0x1cdc1de87428307) (w 0x14c437d44598ebe 0xef45fd82d08a87 0x1bea2b4c2fd067a 0x2cf4056457f85a2)) (q (w 0x109420440ad9292 0x2b64a980ac8b17 0x37400880a31685 0x8b40e082768b1f) (w 0xc7403b459183e6 0x1945e7459586e2 0x13dc1c883f48b2f 0xdd4528820301ae))) (q (q (w 0x167e0c388be86eb 0xf9c2a984d10626 0x2b2c2634313824a 0x45c18e81a30972) (w 0x35c45b43e788ca 0xf9c31144c783fe 0x2cf418984c707cf 0xdd45188622898f)) (q (w 0x131e1898449098e 0x11b418e80b700ed 0x19041b883750c46 0x131c189805f0892) (w 0x3340c3844a80ef 0x2cf403b83e7030f 0x28c45df80128627 0xc4c2a984d1030e)))) (q (q (q (w 0x9e203bc12500ee 0x275403b41878562 0xac606a8c1a80ef 0xc4e08b81150c45) (w 0x14c4386407780ee 0xef41d78c1886eb 0x165415f43e7876a 0x180a15fc0b701aa)) (q (w 0xd9c209844d12c2 0x10442068c1908b2 0x14c43ae831d1142 0x1d5403b86f70892) (w 0xd3420b8c808897 0x1ac45d58451089a 0x180c141874d0e42 0x2ad2236c13f0eda))) (q (q (w 0x11b422c82bf087e 0x170c3018965125e 0x1a74141813f0eda 0x112422580fd0222) (w 0x1bdc056870b05da 0x12b42a942bf80ee 0xddc27c84110897 0x1bdc298875d0406)) (q (w 0x1e7c3f6446d8c46 0x13dc34e84fb0506 0xf9c298875d021a 0x11b405480a30156) (w 0x2b438582bf0c46 0x242a03bc0770dee 0xf9e26882bf8342 0x13da03bcb3d00ed))))) (q (q (q (q (w 0x35c55b446d86da 0x1656218840a898f 0x1d7a2d1c4d10b2d 0x194548407780ee) (w 0x16fe3498ab48b7b 0x2a5a0c3ca71030d 0x14bc0bc45c1841a 0x1074347417996ae)) (q (w 0x1ddc30545ed8e22 0x2a405584f88bff 0xd9c20984088c03 0x18964a480768c37) (w 0x1ba2313c38f121d 0xec5c5437586ea 0x19404280b30116 0x78400785bd00ba))) (q (q (w 0x22e18b8994810b 0x11b2059c0d7173d 0xb241d6446d8a12 0xf4449945bd859a) (w 0x18ce2e586428c53 0x21a31acb85066d 0x239c603408780c6 0xc141d646378a06)) (q (w 0x192639182de860b 0x3e2327cbaf096d 0x1b4a07cc0f30422 0x2e6c36942118f32) (w 0x8c1d846878e12 0x14bc3884691804e 0x1aae12085568d27 0x1b165d680bd0ee1)))) (q (q (q (w 0x154a367c50712b1 0xd444fc46ef8006 0x191e19986468e5b 0x1ed2304c35d0c11) (w 0x1fcc09e476f85d6 0xd7e0f0835e8eeb 0x1b323bbc4bf1629 0x5ac01746cd81b2)) (q (w 0xa0c4d789028f13 0x1e665f988408f23 0x194a3cfc7b10e15 0x4a3d1c66102e6) (w 0x2b4a085c10f0216 0x43e15581cf0502 0x1b821c5c38b0c4d 0x502313c75502e6))) (q (q (w 0x1eae05e87a58fe6 0x1eaa087c10f055d 0xd8c04447ab82e6 0x295c02a8a428113) (w 0x1ec614087c880ab 0x1ee60f98aed045d 0x8ac00980230399 0xb3c1ac47bb83fe)) (q (w 0x18ee31d839c86b3 0xe8a063c173018d 0x264c36f47d98fee 0x1e3444a47db8e6a) (w 0x1f7e01281888f1b 0x1762273c4e7068d 0x11721e3c3c70796 0xf1422743cb90b6))))))))) (q (q (q (q (q (q (q (q (w 0xf14228445d8c06 0x131e22384c68fdb 0x3723f9cc0f0281 0x173a3fec007001a) (w 0x21aa049c3850126 0x25c0218019031a 0x50409f81bd0376 0x23b2021c5890ad6)) (q (w 0x242df41bb8996 0xabc02182ac870b 0x109c22d40438b96 0x1dfc2e1887e8b7f) (w 0x8ba2e7c5830eda 0x16242d048038426 0x206e28f8639100f 0x1d7240ec31b07a5))) (q (q (w 0x14542a348239292 0x14042d781f08a2b 0xef436387628a03 0x151e3a283b51672) (w 0x1a7a2d7c4470e71 0x1e5c363c91b16ea 0x1d143408b39017e 0x67c363482f833e)) (q (w 0x14a2363c53500be 0xef43b1825311f6 0x111c39c819f076a 0x20fe23282be906b) (w 0x1eb442c8abd0c1e 0x23a438648418aa2 0x1a7c4208235049e 0x1e5c2e580b716ea)))) (q (q (q (w 0x20bc41a86c70c16 0x17c223819f0e72 0x1f22127c4490a6a 0x1234140870d039e) (w 0x45c232827b07fa 0x210430780b7057e 0x1c9c57d87ad10b2 0x175a15fc19f0aa2)) (q (w 0xb8c466841b082e 0xafc34080bf0f2e 0x2a342e887390d3e 0x1d94392874f088e) (w 0x1d140cf825d049e 0x27a43ae424f8886 0x93c02f8431057f 0x152c20987d08837))) (q (q (w 0x84c10786810ec6 0x1a022e8c24b049a 0x1d5c23082e5120a 0x1744241848d0c1e) (w 0x151c48086650b2e 0x1c9c59a870d1092 0x1d1422387390aa2 0x1a7c081805f0886)) (q (w 0x106e12786f90836 0x40c50489011539 0x73c20984310d3e 0x1d1420d8547057e) (w 0x17c22384430e72 0xe7a127c24f0df2 0x28c13f42bf8ff6 0x20441d041ff83fe))))) (q (q (q (q (w 0x120e27d8c648837 0x6c200ec01d0e09 0x1f640a1410b8216 0x123608183248363) (w 0x149a2a3c51112a1 0x16c410845d18622 0x1b1e3eb8c0a8423 0x17923ebc4c90f65)) (q (w 0x1024554831701fa 0xe8c4e38348905f 0x160c2c287f50faa 0x1a5a41ac97b0196) (w 0x190e38286f10c86 0x1ece25f87b31615 0x21062888aed0a51 0x21261e180bf073d))) (q (q (w 0x1624155877d11b5 0x82427b477d8b96 0x164415b485b842e 0x267433545918522) (w 0x21ae38a88ae90cf 0x21c63e688831681 0x21f609b8a850565 0x4fa43fc1131831)) (q (w 0x110c21a477b8ef6 0x44c15444358e2a 0x1e5e3cb844e9113 0xaac14081330826) (w 0x11342ff808c9117 0x17fe20983b50ed6 0x2c4097805d10e1 0xaa414b814510fe)))) (q (q (q (w 0x182c2e5888a80bb 0x73c426476b889e 0x1c0c3b5834b011a 0x104c05b823504aa) (w 0x21fc099805d006a 0x1cc41548297028a 0x20242ff408d886a 0x2345a689350e06)) (q (w 0x4cc097833b169e 0xaa414b87310e2a 0xd40a2843510fe 0x1c0a046c0b100ba) (w 0x3cc11a82550bfe 0x234058813301e2 0x1cc438a805d006a 0x10d443f82a9052e))) (q (q (w 0x10ac0f8405d828a 0x156c14785ab0a6a 0x88411181ad0316 0x1c0c40482af0556) (w 0x1e403a82bb169e 0x170c099812f0676 0x1db404880af0aca 0x50444180e30b06)) (q (w 0x1ccc38a80b70046 0x46c12e86d90d5a 0x1741548297028a 0x64c29c828e80f3) (w 0xabc1558521035a 0x182c30285cb0efe 0x1cec381844d0c62 0x2d3c12a83b5046a)))))) (q (q (q (q (q (w 0xcec03a80f301e2 0x1c54099812f0826 0x46c12e86ad0e66 0xa5c21a8731028a) (w 0x2c403c805d0552 0x83c5ad405d9112 0x1e602e867880eb 0xa046c2570509)) (q (w 0x110c00140af82aa 0x9e420284f881c7 0x71a078c1fb011e 0x13da079c1c90fbe) (w 0x7ec47d8a79080a 0x1fca08dc2a9033e 0x8e403c412f8332 0xfac30440798d2a))) (q (q (w 0x62e1ab843302ab 0x64e36c8b970f49 0x6b62dc8b970445 0x43a08dc11b1679) (w 0x1da2087c19f09a2 0x2102142c4c30636 0xa160cf8285146a 0x15220c5c4430315)) (q (w 0x2e42147c29911f6 0x1e0c47442bb833e 0xcee28b87031012 0x3ca1f5c14910f9) (w 0xa3a21ac4cd033e 0xaa40cf8171097e 0x7943bb428f8e6e 0x1e122ffcb0b0bf6)))) (q (q (q (w 0x136c26b81cf0916 0x144439d88090bfe 0xe4c27d87030e2a 0x1cdc25f85490a9a) (w 0xa3c26bc2a90532 0x1cc22ffc7370992 0x115620984550e5a 0x10cc4a9800302b1)) (q (w 0x3f409384551122 0x8340f18b850cb6 0x2e4c1a182b91622 0x12fc2ff8295134e) (w 0x1cdc14787150552 0xa3403c443388ca 0x1e636c82ad055e 0x18d2219c43302e1))) (q (q (w 0x22345c98401041a 0x5c425f84b309ae 0xaa4219828f0e6e 0x13da0b8c7370992) (w 0x2e1444c828f87fe 0x422219c1fb0a16 0x142c2a581fb051e 0xaa414c82a902e2)) (q (w 0x5942ea85ac851f 0x88c23a809903e2 0x29ac22ac173043e 0x135e30887eb09be) (w 0x118c47185fd0c29 0x115439a45ad8926 0x122c26f87150b5a 0x23a42e186110fd6))))) (q (q (q (q (w 0x1a54381873d04ba 0xfb437745ad852e 0x202411c85290cf2 0x1b6438185ad046a) (w 0xaa439b828f02e2 0x16b61548291036a 0xed41f6891b0e61 0x202411c85290cf2)) (q (w 0x1c0c147873d0db2 0xbb408d81708bff 0x85c39b84c90b5a 0x1b0c0b98a6a8237) (w 0x16b45b084348b5b 0x160c3bf85211666 0x84c07e8775027a 0x9545cb81fb10ca))) (q (q (w 0x5c436c82b7046a 0x46c24582a90e6e 0x135c2e145ad8e76 0x97436c88e909af) (w 0xaa4147873d02e2 0x21ea304c7030916 0x1a5402e865b09ae 0x5c412e86d90c12)) (q (w 0x135e381848b0552 0x172c02e887b0cb5 0x147419d86390d2a 0x122c147873d0db2) (w 0xf9428e433b8e06 0x2e5c3e382ab0a72 0x1cec245828f0e7a 0x135a28ec8090e06)))) (q (q (q (w 0x147419d84fb03f6 0x202439d82a902e2 0xbb42668bc28677 0x1c542d6833b09af) (w 0xcee08d82a90e6e 0x16ac2e58a83055d 0x26422a81f10c32 0x2660b98223043e)) (q (w 0xabc08ec11d02c9 0x1fac3ce85c308ea 0x1ab439980990b6a 0x2dca04cc17304ba) (w 0xc34a86470636 0x14a45ed85ff146a 0x1cdc26482a90e2a 0x117c23a86170f9e))) (q (q (w 0xa940b981b5074a 0x26411a82390cf2 0x137c245833b107a 0x26615486d902e2) (w 0x186411a825b0359 0x117c3818475056e 0x5c428383a50132 0x1b640b9811b0916)) (q (w 0x1c5426b833b107a 0x26608d82a90e6e 0x7ec0d6c19f04ed 0x169c2c389f4843f) (w 0x3c20dcc1730372 0x6e439a899708c6 0x7ec13b82790332 0xaa439b81710db2))))))) (q (q (q (q (q (q (w 0x26604c81cf0236 0x46c04c821f05d9 0x262a04cc2a902e2 0xa0415685c30eda) (w 0x5c415481fb039e 0x6b439b81df0e06 0x46e154817103f6 0x6b639a84631459)) (q (w 0x9dc13c81990372 0x5c436c829103f6 0x73c04c82a90e6e 0x1cda0dcc11b0d86) (w 0x46c04c8171035a 0x6b45b587a8835b 0x79403c85c30f1e 0xaa4147873d0db2))) (q (q (w 0x1c0c08d86c3039e 0xa0441840798372 0x6e438181cf00f2 0x1b0c36c81ad02e6) (w 0xaa40b881fb0236 0x5cc0eb883080f3 0x19e411c81928237 0x1c0c08d865b00ba)) (q (w 0x107434a81131302 0x13741a5844f0a76 0xa3c39e860b0992 0x1e404c82a90e6e) (w 0x6fa02ec6d902e6 0x16244fa827f0332 0xaa402e811b8ad6 0x102202ec6d902e6)))) (q (q (q (w 0xd6c435836f1406 0x110c26e8af10696 0x1c5408d85e90992 0x5cc0fd805d0e62) (w 0x26415481710e6e 0x255202ec6d900f2 0x137438a811b88c6 0x1e402e87350996)) (q (w 0x17639b81710132 0x1b0c03c84350e6d 0x137408d82a900ba 0x1e402e86c3099a) (w 0x1c5439b81710132 0xedc1dd85d880bb 0x170c31788f880f3 0x46e1df84508133))) (q (q (w 0x182a0b8c5310da1 0xd6c45741938c66 0x6e61eb8628835b 0x7962048b170815) (w 0x65210fc1170c45 0x1c8c0c3419583e6 0x5ec189819502f6 0x61c0f98232830f)) (q (w 0x73403281ea830f 0x1aec2c741958396 0x9d212dc1870046 0x96c009819d009e) (w 0x89c11487230046 0x8a43d3820f030e 0xaaa0cec24b030e 0x67411642278ee2))))) (q (q (q (q (w 0x6740bd821e833b 0x7cc0c381ff04fe 0x73402787ba830f 0x67c0c3419d8456) (w 0x35c06c8622830f 0x1bec11d86e8843f 0x8ae12485908453 0xe841d1837d06d1)) (q (w 0x9d6081869e84b7 0xa3e0b182630ee5 0xae2152c32b13e1 0x67c54842a98426) (w 0xe601c80f68677 0xda621882a30a99 0x3ea1ddc1491189 0x3ee1b488230a62))) (q (q (w 0x2e4a1b4c2d90edd 0x23ec2a54435841a 0xac606882b088ab 0x10d621a84bf03d1) (w 0x58a23ac2070571 0x281445841638332 0x283c5878b1a899b 0x138c275871a89af)) (q (w 0x75c2d2885e89c7 0x32c3ec897a8a3b 0x161e25f87d68a77 0x1cf22c7c4d115fd) (w 0x14ae3a480f50a56 0x309a2c8c3bf0c95 0x169654289a3029a 0xd2220fc41f0e85)))) (q (q (q (w 0x1d0a2d3c1411076 0x315c0ac45ad9332 0x1f9411b884e8b6b 0x263c11788210912) (w 0x924115829103e6 0x70423284b48457 0x2cd4106822d16fe 0x15242a8850b0686)) (q (w 0x17fe1fb84f2896b 0x1e5a25ac29f0969 0x2dc59a81dd1332 0x104c14f882d0462) (w 0x1826124822d0b82 0x185637685310e4d 0x15441f8c2cf07e1 0x8642a08b3a8c33))) (q (q (w 0x8bc0ac80a3013e 0x27e00981f508c2 0x15442a5850b107d 0x4ac075815883eb) (w 0x8bc0fa85410432 0x3ac0fb81b281d7 0x70430c809f0dee 0x774304817b02fa)) (q (w 0x143c1248b35105a 0x27e11584b5053e 0xbf2075c1f71601 0x1bc429787490262) (w 0x14bc3a4829f0456 0x17a095c22b0de2 0x8ac11781f7013e 0x1d6a098c2490256)))))) (q (q (q (q (q (w 0x4920bdc6f50a5e 0x77c095822b013e 0xdbc0768180813f 0x24ec514808d088e) (w 0x2d52076c22b00be 0x5043b6860309fe 0x17c42d8a6f0b2e 0x3094095822b0aa2)) (q (w 0x27c59a82b7053a 0x3b41248131016e 0x111c04f8b350262 0x3b404f82bc81db) (w 0x8340d4409f8492 0xa7c59a8b1b039e 0x2b7c04f824905da 0x8ac17682370de2))) (q (q (w 0x3041d040ed813e 0x1702098c3bf0257 0x60614a8b8f097a 0x6a6016802b117d) (w 0x23720d9c025067d 0x7060098467059a 0x29c18741f58912 0x83c52b41ff83fe)) (q (w 0x167a115c201045e 0x8ac30084d108fe 0x80400481ff0466 0x45408b860e83ff) (w 0xa763fd8a048493 0xaf616d836b1551 0x1b3217ec2e51069 0x7d2187c2df07a6)))) (q (q (q (w 0xdc406e41f580aa 0xdbc27b433f86ee 0x270c1a4447f8a12 0x17d42c487d5027e) (w 0x12c2244c39d0bf2 0x111c1c0429b8536 0x12c62678aea8703 0x118225acae31391)) (q (w 0x2426344618496 0x9462218250897b 0x243a263c4c917bd 0x16f459b450f8b7a) (w 0xb6e16d838a8a83 0x2120cec2730339 0x11142ba4085828a 0x15d6406882e8717))) (q (q (w 0x7260cf84d10391 0xaf22cbc5170c49 0xb5c16d42bd888e 0xe1606b838485b7) (w 0x11ea042c1110109 0x75c5d5411187b6 0x18261f0847a8b7b 0x16ee1cf85bb0a3d)) (q (w 0x1402307c2e50a75 0x39c1108387012a 0xf0c060824110ea 0x18bc2fc85b90af2) (w 0xed415f40958ff6 0xef431842bf8b86 0x51e0e78146870f 0x18c2280c4431631))))) (q (q (q (q (w 0x3b405646198482 0xbb411b874281db 0x27e07680ad013e 0x110c3f48355118d) (w 0x110c05640ed84a2 0xb942d3409f813e 0x18440bc8472815b 0x19c412286fa846f)) (q (w 0x24006806884a3 0x8a611486d086ab 0x1b84385823b0ebd 0x1a3414686fc8c53) (w 0x8ec3f74633908e 0x11843d680128c6b 0x32c36f46478496 0x130c216888c8cb7))) (q (q (w 0x1cc46346bb80be 0x1d7402f87270d87 0x1aec46386f68d9b 0x1b3429886ed00be) (w 0x3ee07d805e8d77 0x8942cc818d02ed 0xb9c2dc855f12ee 0x41c133810505ca)) (q (w 0x114449088f10c16 0x14c435987250196 0x83c58d81b6820b 0x17c28886bb14c6) (w 0x636275839e82ef 0xb4c0bb88c71071 0x1b9a0dbc49705b2 0x141c0bb42e794fe)))) (q (q (q (w 0x5ec0bc863a8b33 0x140c1ac880c8c77 0x1d4593849a8d77 0x1b6635d81768d9b) (w 0xe72377c2070f85 0x11cc30b85f7083e 0x123c22f875505ca 0x1bbc60c836704b2)) (q (w 0x205c2458309092a 0x190a24ac1771072 0x1fec2e58603089a 0x30433e45cb8bf2) (w 0x172c4a2839f0dbe 0x23451e86ef06ce 0x8d4212841302ee 0xf741888c1904da))) (q (q (w 0x12541da8b2307de 0x1b640bb85031292 0x14fc1cd4495884a 0x125621884948737) (w 0xe8a188c311102d 0x14bc37945cb90c2 0x11cc0bd46d98ea6 0x27da38dc45f08c6)) (q (w 0x7b42464733863a 0x252424a8124891b 0x19b63368176892b 0x106c46647358dee) (w 0x10a45cc81790837 0x1cd41da83ef1646 0x5dc2238c190826 0xfbe24a844315c2)))))))) (q (q (q (q (q (q (w 0x2dc065823105cd 0x96423c83a102d6 0x277c22f817b02f2 0xce43fd86110966) (w 0xfcc22682df0c06 0x154420983b5071e 0xfe40bb84471832 0x110c57086ed07de)) (q (w 0x24ec1734339892a 0x5dc2238c190196 0xce42cc8528871f 0x10a4234841a8673) (w 0x104c19c82591832 0xe3c2218ae1088e 0x288a19cc49507ee 0x5e417984630922))) (q (q (w 0x15441fc83ef0672 0x5dc24a84471832 0x1aec0db86f685e7 0x205a0dbc17705e6) (w 0x1bbc13642f38dde 0xd6422382f3146a 0xfdc21684250a06 0x9b2179c177092a)) (q (w 0xfdc27b8443040e 0xce624a8177088e 0x122c11bc2371549 0xed419c82590a4e) (w 0x2b842238c190826 0x5ec2ff845f0886 0x12541fb817711c6 0x3d411b433985e6)))) (q (q (q (w 0x14a429282590916 0x238c22f817b0672 0x111c60c84130bfe 0xfdc0db852f02ee) (w 0xbcc24a844315c2 0x18ea0dbc1770a0e 0x17c438d42379182 0xe94065846302f2)) (q (w 0x18ea179c17705ce 0x253c1b3845f08c6 0x149c24582f31276 0x17f2179c1770a0e) (w 0xce6245849b0e36 0xf8460c825905e5 0x141c59242f3876a 0x1e741cd82e686b3))) (q (q (w 0x251429385f5049a 0x118c31d817b0916 0x3841b3835908be 0xb6416e83f30886) (w 0xbcc1cb8507076a 0x15c430f42d982ee 0xb8c1a88031031e 0x149c11a845101d2)) (q (w 0x11e4245816f02ea 0x15e43ce86030e36 0x4c42fc85f50ff6 0xed436c85170182) (w 0x5e40bd85070852 0x2b841798397153e 0x117c10e82d907d2 0x8da018c17706b2))))) (q (q (q (q (w 0xb9c49d824d06ce 0xed41ac845f0062 0x5dc16c8a9f0a0e 0xe02018c21d072e) (w 0x5dc0188c19103a 0x13e2018c21d036e 0x102c4c480a308ce 0xdc4494831d075e)) (q (w 0x4920c7c4470702 0x250211bc0310cda 0xb7a16cc1770896 0x5dc16c836f046e) (w 0x5da16cc31b043a 0x49216ec0310c7a 0x141449142f3892e 0xb64201823705be))) (q (q (w 0x5dc10e80310636 0xdbc19c82de846f 0x494207879d0922 0x24141d080fd0bea) (w 0x30641df8237017e 0x6dc10e8031031e 0xbcc2148ae102ee 0x1a3429786a285b3)) (q (w 0xb6616c82dc85e7 0x10241b78b190249 0x87401882d90886 0x8de11b8177036e) (w 0x4a16cc46306b1 0xb640bc42dd82fe 0xc40c78c19046e 0x8de0bb81b7043a)))) (q (q (q (w 0x8dc018804d02ed 0x8de2fb8a128063 0x83c03a83110d99 0xc44ad8c07097e) (w 0x196a018c177036e 0x1d61cf839d05ca 0x2f1a0bbc1a10329 0x6562268451069e)) (q (w 0x3062091c2ff0245 0x6de1da83bd08f6 0x1e82188c4431679 0xd742d243398226) (w 0xf0c56c43598872 0x2661e1809886bb 0x11321c7c213137d 0xab4155844f0246))) (q (q (w 0x1db42be85c30c06 0xcf2091c2830b02 0x1cec1c1868301d6 0x40c09e80b7088e) (w 0x3062141c6a10df6 0xa0c3728947088e 0xa0e35086fb0206 0xcf6004844715e9)) (q (w 0x1344087819f07e1 0x1fac272839e821f 0x2fb4378439b8ff6 0x18021d2c6970e0a) (w 0xc9c2c243af88c6 0x115a193c14106a2 0x1c0438887bf0372 0x206a1f0c705088e)))))) (q (q (q (q (q (w 0xd2c3e0871109fa 0x122c38583cd08a2 0x201c30586390a42 0x844369870f079a) (w 0x1f0438543e98ce6 0x24e180809287df 0xc0606780d30fc5 0x1c2c57484bf183d)) (q (w 0x296c01843f18692 0x180c1fcc2f10e1e 0x25bc32b83f10bc2 0x133c57343f1872e) (w 0xed419887028807 0x16143ea88ff144e 0x111c289440f827e 0x102420983f88837))) (q (q (w 0x1c3c45f803087f3 0x251429d83bd0da6 0x19cc00183f906ce 0x19c4ee8905062e) (w 0x180c20783510cae 0x16143b687f50faa 0x1c0c011813f0b06 0x100c20d8ae90e12)) (q (w 0xfe62248025004e 0xc64216c5a91289 0x2cfa03cc5df00f2 0x178c3fa89450062) (w 0x41c03c834d144e 0x1b4c45f86e91502 0x1aa437f87070a76 0x5041cc844c80f3)))) (q (q (q (w 0x17a42f085890c06 0x102c18b84130692 0x195a21cc3670822 0xc9c0188003098a) (w 0xefc1cc870f0ce6 0x25b2225c449077a 0xc033865706a2 0x10e422585b30ce6)) (q (w 0x11241fc80fd00f2 0x1c243818023002a 0x9c201841b15d2 0x6cc61d4079804a) (w 0x14bc2f486e90b12 0x102c18b87bf0692 0x110c20d87030822 0x14bc3df41b38e0a))) (q (q (w 0x22fc374848907f3 0x1c14221853b0da6 0x22fc21381188873 0x249c18b86d30812) (w 0xd9c0d980fd132a 0x1c0c01280230872 0x10e638284430836 0x181c24585cd14d1)) (q (w 0xc7c17f88af062a 0xc5c51384090696 0x16144ca86130faa 0x6cc0a080fd0b06) (w 0x137c1b3839906fa 0x6c37f87070e02 0x1c1422187090e06 0x2ba403c8439076a))))) (q (q (q (q (w 0x9401384030836 0x265421389c485ff 0x110c0d980fd0232 0x140438541b38e0a) (w 0x6cc1b783f90e02 0x14ec36988bf0dd2 0x1c1421c83b505fe 0x1c0c0118ae900f2)) (q (w 0x9401384030836 0x13c08687e280f3 0x6ce3db8a78821b 0x1e4380806b0486) (w 0x14c2ca871105ff 0xdf603c810d0822 0x1b4c312892d0061 0xe5c03c8ae90a76))) (q (q (w 0x2c34213870508de 0xdf41b383770fc6 0x289a086c079021a 0x161418c87d5063e) (w 0x177c0818bff132a 0x6c406280c90ac2 0x1a3c35486ff0206 0x5560aa88ae8363)) (q (w 0x1ba4461853b0da5 0x10441b38ae90362 0xe5c01f805100a6 0x2032028c10d08de) (w 0xbfc38887bf07e2 0x102c2088413062e 0x1c0402887e306ee 0xbc4387405180f2)))) (q (q (w 0x14bc01884130f7e 0x1db418b86031532 0x2ba43748bff132a 0x1f8c347846f072e) (w 0x3f402787e3022a 0x14603c810d00a2 0x7843748bf10d25 0x1a41a5870b022a)) (w 0x13c20787e300d6 0xbdc221870501fa 0x34c46f00f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,14647012050793696149510),(14,8265145753304180457519),(24,2039994),(28,65289410679054060817121415),(30,136351925117048),(33,130869909619371662828232738),(35,105565599457344),(36,66800826302568819349110920),(38,136905506881689),(40,73450434760727199853764672),(42,1094478076094898315),(44,133605092581515),(46,14362787926),(47,16913416378),(52,601706264603209569075356033088),(57,16980517069),(58,12618608874393092939858),(59,74962256289212361784475745),(60,1094480272164970560),(66,8892118859784725340299),(67,515044717463179285298995609736),(68,4868332963676597042799325387784328),(69,13623672858),(70,136905507012801),(71,16309305533),(73,136128400686889749762659555718424179056646),(74,849264348114804446113095409689),(76,1020135438933372122259186524185),(77,103375628089503363965288518),(79,1581239),(86,56630687907862),(87,1004408831453962393),(89,1094492919233200275),(93,123615100178949695544115210),(97,1085490119501545617),(99,3800277004654618165270),(109,819740354534367366),(111,117659959230615),(112,15101214925),(113,14966702233),(117,133602944950422),(118,9335137992517053259936),(119,113643491624268673533354039),(120,133605831205051),(121,8781686107067412504746),(122,9298122867041077305433),(124,972865490711134344),(125,133055806652573),(130,599192298712268521933550051374),(132,133603280773274),(133,8965991421517195616390),(135,1441254696840339512),(136,1094498418938814599),(140,102265051635847),(141,1585320400987488281),(142,34458075653723773915750434),(144,596759038360658491652330012787),(145,47688082829932397457944366957449158682),(146,16913399994),(148,6789122481387425939592),(149,12617969311017995788313),(150,3210026235790281293849),(151,94011465785366),(152,12618009843414642122777),(155,8892344075503443116185),(156,252231819058167830),(157,396364600662245398),(163,97317986623510),(170,8302034753795629719697),(174,1139543209896534199),(177,94011465785370),(178,23757471843),(180,9150404801458388541468),(184,102266796138550),(187,8855509117656760631435),(188,1135033562417520711),(189,138553901662310),(192,1139522319108497578),(193,126456320385126),(195,131953946189999),(197,1139534413803233425),(198,12618090908758831423510),(199,1094495670227361986),(201,1589806406549569565),(202,123323420671525002857349186),(203,113652309244507546731610184),(205,1342104577746755594),(206,589318098501998861084173492375),(210,106115422945456),(212,1094484123408851079),(214,1085491220087185602),(215,1292624905967648790),(217,73449401720558669591036038),(219,8965955363578688839769),(220,1139534415347245250),(221,1121528813870252208),(224,8965959893568273334406),(228,102816149790862),(229,1071953480082833547),(236,97309933486102),(237,9298275991627162722397),(242,8191345276106266869906),(243,138550948528144),(248,1378164162030886930),(250,8965964399369407094918),(255,1094506113641406611),(258,1094478076094660755),(264,1116998272919207993),(270,16913031354),(271,1080982120351064202),(275,292766964886224918),(276,9150449853955188408377),(277,1094477526070411414),(283,1932100870897066006),(289,105565599539264),(291,93698687838172068329078806),(292,1089973924563828850),(295,1089993717652512882),(296,9150422813657874776121),(301,103375628089502813068115986),(303,9150422813660022513722),(309,1085473625417654417),(310,75264635291046463315312792),(314,1089956879381520411),(321,10552654625477481431160),(322,9335174004269427056793),(323,7084252354570109820987),(324,131956831084615),(327,292766414593712170),(333,139100771729565),(334,15237537589268316872726),(338,7564079388915934544008),(339,102264246001680),(340,134703127953568),(344,824242854582894678),(345,72846082666534653650010265),(349,1139543212044017839),(350,1139528917520498842),(351,1445774783236685846),(360,8265105217604838694970),(364,16712098023),(365,1035949974918717653),(366,8523269556599998529674),(369,53332153016342),(371,138550948839478),(372,1040449725516693654),(374,1425454),(376,1585333595798208599),(377,138550948626460),(378,8486502191235264069775),(379,126458200121478),(381,139101106577472),(382,999920070468231223),(384,7932964726946336424000),(385,1288131758210605114),(386,8191327264458147504329),(388,133606300901577),(389,133605092892873),(390,53332488675353),(391,616561242880162815798276448391),(392,1843375),(393,131953945960582),(396,181424519471114),(402,391843957598208026),(403,463924093771759633),(406,121510599155912),(407,1135039063466459306),(408,133605160050886),(410,9297861653862831333457),(411,1139543212044009646),(412,1013416581336924317),(413,1085470326278725774),(414,1094501167717859475),(415,1094490718129545350),(417,16980476089),(425,102816686727191),(426,9866182799),(427,8302034753245873905809),(428,75263934305749616066535569),(430,66527366406169),(431,1085494517279613073),(434,16107651187),(436,999917328266371207),(442,133053793386560),(444,6715299469142836846608),(448,133605428486346),(449,1288077326143430681),(450,8486502191233452327059),(451,4464634536726975143992),(453,8966153571446625468610),(454,1139543211641577683),(455,16980345017),(461,1022573837773095336522956595222),(466,8265006138415385411632),(467,35738087718959),(468,188030850195478),(471,133606166192275),(477,8302034753246343700633),(482,1089950282312065105),(483,123314123386405014953541657),(484,9298167937122211668057),(485,4888650041949021116283637539930272),(487,102816619372694),(489,1121515618656944322),(490,977399330331181209),(496,7933036805979038810176),(498,3088406),(499,15168037003),(500,74960485185570016083058752),(501,8892344075502973329561),(503,1139538263033774144),(506,614085967522769794793001386134),(510,1139516821147566234),(513,133606166544550),(519,601698708004779386142892490778),(525,133605092352135),(527,1080987070233772121),(529,15101173914),(532,138550948593688),(533,138552827338838),(534,3800425643785635577926),(537,139104529948859),(538,76471679376109295675752592),(539,8781690611216795689130),(543,131955825467578),(553,16913399923),(554,1139531664621789354),(556,1117024664017354841),(558,15201207067018982596700),(560,12282175635),(562,16242229475),(563,124804368777350),(565,8855274910682847125592),(566,1139544310817661106),(570,106115490013344),(571,122610379088057),(573,133605160050823),(574,131953274781743),(575,139104530112690),(576,130857454854339),(577,1094477526070108243),(582,6604326223994952278045),(583,139104933011682),(590,9150670557827942711496),(593,8966153550553824026798),(599,67404772608979124358602918),(600,133606233923750),(602,136355684130936),(604,133056746307754),(606,126458267099283),(611,16174915754),(614,7627032798534148470356282938957846),(619,5132046375160415784968385706262584),(620,183624952004625),(625,4464630027627306311705),(627,12323424959116941590551),(639,106394770402078996147478615),(640,8892344074404938547394),(647,8486502191785355919560),(650,139104060408021),(653,123157785501792),(654,292764765259087889),(657,102264782872600),(661,9298194964223574081660),(665,224308694499386),(669,47834259308599),(670,106115422896285),(671,13208332681419566800943),(672,8597218688323234226386),(673,136351925076083),(675,139104932823256),(682,14351864157160289263626),(683,4827785482278861670450123736801302),(684,14499438098204019736582),(685,1747451633954258978),(686,282280554242609088729612304402),(687,14942159955973048975366),(689,1842027226129039394),(690,3449143),(691,3481903),(692,9150675054829426393177),(693,3547439),(694,1364693503376367672),(697,3481873),(698,9335052415876453646416),(699,3449113),(700,3547417),(701,37783396411920546150154262),(703,9150593984536695742522),(707,16980517059),(708,3547423),(709,1139534415682748618),(710,1787984030600593442),(711,124258371461295),(712,5608458770086332391440),(713,219910647988282),(714,1139532765609566362),(715,8486502173637977514081),(717,3186987),(719,73450729886136376067539078),(720,19193585689),(721,96768768483467),(723,4966629398),(724,23018946630),(725,3186995),(726,131956428898385),(727,133055873171542),(728,1116992773347090489),(729,48384350666777),(730,9335061410428707078288),(732,3547447),(733,511841506800300719987525046715560516452374),(734,292766964282245137),(735,1013431975908999325),(736,16980345011),(741,103371348841231314441519126),(743,86749762600709384699387960),(744,1121530462198112440),(745,307039356319737415769300418588),(746,3285347),(747,14942313105852063088706),(748,15052993570294320398402),(749,3187019),(752,3383631),(754,5369315354),(755,3514703),(757,3187027),(758,9298023790046486437952),(761,139101174431920),(765,1085484072456175761),(766,16175087821),(767,1099011914909606109),(768,133605830647955),(771,14315123807345938333762),(772,1121529912307687559),(774,1035908187906162790),(775,56630687973431),(777,3449191),(778,16241942714),(780,36574286124867380446683161),(781,122059347435603),(784,463919145969467414),(785,131951194357894),(787,1080990366620311591),(788,1117024661869609017),(789,102816619552907),(790,1116972981198831736),(792,4464634536726975152184),(793,1135009371148263485),(794,4464404832802530803734),(795,1139547611231650008),(799,1085497816552898754),(800,1949911),(801,96722330575308749361905720),(802,12550791322),(803,873798944769122442),(804,131955624083656),(807,9298240007915624022157),(808,9335174031209475530946),(835,69520318997255801788555286),(836,12550750362),(840,999917878961627271),(841,138551350526011),(853,4827785482278861670450123669446678),(864,4612231005115496538168),(865,139104395927746),(866,292766964819116057),(867,76473450434700799750193312),(868,15090724729621026455581),(871,1121529914053157080),(918,53332488175633),(921,133605092466827),(950,3383583),(953,292766964349526058),(954,252231818252861462),(955,139104395796656),(956,2941215),(957,35737886392346),(958,130873119857255742324539417),(959,3449209),(960,596759038729620380977033912376),(963,9150593986187708997784),(964,7305586271207541497895),(965,133606233923782),(966,122058878435484),(967,3383599),(968,292766415130435606),(969,4464634536726706651192),(970,2892063),(972,15976740386917927280662),(973,123708011675801),(974,3481959),(975,1080969474154668091),(977,8486322008206566809616),(978,30790016876566),(979,102816082608270),(981,463901551636111385),(982,828762948495417479),(983,157783073046566),(984,103908211294230),(985,1139543212849430716),(986,8191322754810400415879),(987,8965991420966902775942),(988,102816619511958),(990,1085497268072161446),(992,139104396050640),(993,1139547611231568050),(994,1139543212849643722),(995,2629654),(996,35738154827798),(997,1121530463808848073),(998,963850593868234838),(999,3514721),(1000,4464548965583463874585),(1001,29319845686888028321480733),(1002,3481935),(1003,16175169731),(1005,8486466144289054720050),(1006,106663165255814),(1008,1134987379708313724),(1009,864771402066083904),(1010,1008886590141939808),(1011,837749804301860922),(1012,14899970243),(1013,3383607),(1014,12987597778173836402776),(1015,2398346976349900914710),(1016,1544765462205054998),(1017,26391433527318),(1018,3449175),(1019,2810143),(1020,1292581477405999126),(1021,3383639),(1022,117657945956491),(1023,1292580925569687590),(1024,1292563332980850710),(1025,134702456782998),(1026,819735405792378934),(1027,29058588697),(1029,1040432131183337622),(1030,139103053611202),(1031,9150593984536427307062),(1032,2892119),(1033,1121530462063755417),(1034,9150593972441799458873),(1036,15973753047),(1039,1139516821147631770),(1041,16242163826),(1042,3579082729848245289008),(1043,1121524412534538294),(1044,122060220686486),(1045,12953297049),(1048,292766964349526054),(1049,53332488618058),(1051,1135044010932404326),(1057,1044962120432017583),(1058,1040432130981970062),(1060,1540297598853333017),(1061,130857387450534),(1062,35737886392342),(1064,8781492448984833335435),(1065,26391433494550),(1066,9150670558927857172656),(1067,1035930179346415643),(1068,842274297670213779),(1069,16309174461),(1070,9335137990867450216649),(1071,1441187618644942865),(1073,103366642786347),(1074,12550873242),(1075,1288115265536188444),(1076,1085491219483205826),(1078,1693488165703065656),(1079,13872496542762679066649),(1081,139104395927753),(1082,13872496542762075086873),(1083,13208332681418425950255),(1084,130857051480203),(1088,139104597450972),(1090,9335052415876587913410),(1091,544965794837250073),(1094,16980476124),(1095,1103514963975757970),(1097,1085498367650955313),(1098,14899765402),(1100,1139544860908855483),(1101,1080969473349263407),(1102,1080959577744744497),(1103,138548666589208),(1104,133605092835482),(1105,1013431426757615810),(1106,999917328870465671),(1107,8191349782456284315798),(1108,1013429227600052418),(1110,139103389196475),(1111,123709890822338),(1112,13872496542762007986201),(1113,122059885076619),(1115,8486326530506415587462),(1116,684627416971264024),(1117,2250768520160596934678),(1118,12953452704),(1119,1094477526070509718),(1123,1139543211440177346),(1124,1094496769738989718),(1125,139103120760986),(1126,1585320401323089945),(1127,999917328870744214),(1130,396364601467551766),(1132,122059885224090),(1137,134156727935186),(1138,30790016974870),(1140,1441220604597829661),(1141,1022428728394137754),(1144,3579064714900986707990),(1146,1013429226861772953),(1149,16443203754),(1150,157786428866640),(1151,53332220182554),(1152,53332219740177),(1153,157234122432534),(1154,436896997308579865),(1158,106114684551321),(1161,102815746965565),(1162,1950157048700657686),(1164,134156727894231),(1165,1585335794821431325),(1166,2809878),(1167,48384350765078),(1168,436897547735482390),(1170,4612122915974116999197),(1171,396364600662482970),(1173,61057026490673648194666635),(1174,1094477526070411403),(1175,193522167455817),(1183,134706483708114),(1184,16309305554),(1185,16309346514),(1186,1540287703315832914),(1187,157236001693722),(1188,1974494),(1189,1974487),(1193,1892574),(1195,74962256325246109491986630),(1198,11807051246232075247672),(1199,9335174031210750476482),(1201,122060556353741),(1203,9335052415876789240002),(1206,463924093839401040),(1210,436896997980028953),(1211,1396163716999209010),(1212,941305654340567110),(1213,19193847863),(1215,139104530301141),(1218,1974497),(1219,116561857282242),(1220,873796744135131270),(1222,4464634531777360658457),(1225,47832514355250),(1226,4966629402),(1227,16175128798),(1230,19193847833),(1231,1040432681274515591),(1232,8892344075504718160017),(1234,3547158),(1235,1139540462862344379),(1237,626471715292707876371197075512),(1238,9187573055923462873301),(1242,71938244396500788295458962),(1243,66526292623385),(1244,103674724075314193145274424),(1245,7626953570371634206016490371997718),(1246,710650429112027053534472577049),(1252,138555110080632),(1255,8929224051753341321418),(1257,8892402627248079315142),(1259,1085473625686147217),(1260,1085498367919333575),(1261,106115489857689),(1262,183625354764362),(1263,133606502359242),(1264,1008923974476701785),(1265,139104530219191),(1266,183624683593798),(1268,16980517084),(1269,133056008208589),(1273,139104597278907),(1274,2343067),(1277,122060556165259),(1280,53332220182550),(1283,995407130697097394),(1287,1139543211641413819),(1288,139104597409985),(1290,9298240007917234913482),(1292,16980345037),(1293,1094477526137757862),(1294,1139543212379734217),(1295,1585335794821365789),(1296,121509458231453),(1298,12212194982943049449538),(1299,183625354764368),(1300,136905506881719),(1301,1139543210836107409),(1303,9335119975917305544858),(1304,133603213631627),(1305,1504334232372830282),(1307,1892567),(1309,1139540462862344349),(1312,139104932823227),(1317,2343063),(1318,133605830877331),(1319,157233853972505),(1322,999914029798981786),(1323,1094478076094898330),(1325,136905506832571),(1326,1585333595798167632),(1329,139104932790456),(1330,139104530170013),(1331,139104530301116),(1335,116009685147786),(1340,102816284008602),(1343,102266796220470),(1344,15089733922307694616582),(1347,14905419607257471377442),(1353,103366643802266),(1354,133606166700245),(1356,122060556288147),(1357,133603280773290),(1359,8966158070648139251906),(1361,103366643761299),(1364,9335052415876453646490),(1366,138550679396406),(1367,1008921229120831632),(1368,8486511180284925698087),(1369,6899906535768877908119),(1370,8486502191235264069766),(1372,133605831139506),(1373,16309305559),(1374,1040432681274695830),(1375,64684099083895969310842941),(1376,71939609680754869359984774),(1378,132506990543024),(1383,76473524208156399027896474),(1387,133605830893746),(1388,56630755123225),(1390,131953878859803),(1392,138553499009120),(1396,1035945574924869696),(1398,12550873258),(1400,72846562326919316359364784),(1401,206716307021912),(1403,193520556769297),(1404,127558852591782),(1405,12550873263),(1406,106115422830752),(1409,106115422871712),(1410,67103352950441142543122578),(1411,8523413698176957669511),(1416,1139516821147680944),(1420,72846082666534655126831298),(1421,139104597450940),(1423,999920077649698973),(1424,53332488683542),(1425,133606166700233),(1427,139104933011687),(1428,8892398124748299206850),(1429,9150422813659485626426),(1430,9150404799260976144438),(1432,1121502422637977753),(1433,1117015867252736089),(1436,8929233021562488823895),(1438,1818799),(1441,58639839069350577686372486),(1442,15503966383),(1443,122056126210131),(1444,1134986279256858705),(1445,16443203759),(1448,702640713217220636),(1451,1135033558256771143),(1452,9150666055327894225062),(1462,873801694353686703),(1464,15089733908563463725062),(1465,999920077112828061),(1468,1094477526137757831),(1469,102816686727318),(1471,1040432681274720431),(1473,71938244446040934288015515),(1474,139100771729562),(1478,837749804301860979),(1479,1139516821147631786),(1480,139104396001450),(1482,139104932995265),(1483,117659959230487),(1484,963872585039691799),(1486,9150620988537844391975),(1487,133605092442262),(1489,1396163716999208998),(1493,35738154827802),(1496,292764765258956817),(1497,134703195054263),(1498,130857722790027),(1502,16980533405),(1503,1990851),(1504,1099011913835569335),(1516,1121530463808970936),(1522,16175055023),(1525,16980517089),(1526,35738087718941),(1527,16980516957),(1528,139104395854000),(1535,19193618461),(1536,123709823795354),(1538,139104395952245),(1542,136902151209120),(1547,16980517049),(1548,14362820694),(1550,139104530260151),(1559,1441218405574606903),(1566,12550791325),(1571,309521583406453126157295878199),(1572,12987642814170781196376),(1578,12550856861),(1579,16980074653),(1580,29058850871),(1581,23690141751),(1585,292766964282376209),(1588,25841342136342),(1597,102816686727303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc0f08bf10e21 0xd4438580030cae 0x241420786730696 0x2ba422187050206) (w 0xfba086c39708de 0x11cc513848b0696 0x16140b286130faa 0x164c36485d50b06)) (q (w 0x1aa437f87110a66 0x5961cb846f15d2 0x195c00180650365 0x289c46683510ce6) (w 0x16143b687d50c06 0x6c638280790e02 0x50436980b70455 0x10740d842ff92f6))) (q (q (w 0x43437482ff02ca 0x1c1426f868f00d2 0x1e402882f70886 0x42a028c39708de) (w 0x1e438086e9052e 0x14bc5de871080d3 0x238a028c05100d2 0x21e43f18377127e)) (q (w 0x14438484cf08c6 0xebc5cf405180f2 0x21e455c87e3014a 0x1c0c03c84cf08c6) (w 0x28c17a406980a2 0x111c03c804f0fc6 0x1a4028870306e2 0xf841e686308217)))) (q (q (q (w 0x13ec297870f0422 0x19cc27b86e90062 0x262418581b30166 0xb7c03587e30602) (w 0x2364029841305b6 0x42c5cf88a10816 0x1c0c223837100d2 0x14603c870100a2)) (q (w 0xb7a034c2911535 0x10a035ca951646 0xa3434d407983ae 0xef41ce40b38eb6) (w 0x43612581288217 0x4c2094c9e11319 0x5fc5ac416585c2 0x6ce182850e8363))) (q (q (w 0xa5e0cf84d1065d 0x1a2217ac94b0e71 0xef448d42ff825e 0x73c06582fe8603) (w 0x1d744a582b70e72 0x824365809f0dc6 0xb843c442ff840e 0x2414429807b0106)) (q (w 0x1d140ac81cf0d02 0x2bc39c8b9701be 0x2bf42238443056e 0x27c10382090d96) (w 0x924089827301fa 0x254c3ab408385fe 0x1594112817301bf 0x1b8c05e8a4f0b06))))) (q (q (q (q (w 0x107422e4249813e 0x10d409f87650eda 0x1a043cd81510e8a 0x7b436582b90492) (w 0x1a7c07e82070412 0xadc04182ff0226 0x154a041c209040e 0x38c41140af815e)) (q (w 0xbfe06587388493 0x2672182cb3905e9 0x252c30587390b12 0x283c3b2432f889a) (w 0xc141978413083a 0x9243ae86810e8a 0x13745948756860b 0x31a40e78173158a))) (q (q (w 0x66426480bd0fe6 0x1b8c365829104ee 0x9243408083013e 0x1084393875d035a) (w 0xbd417e80de8493 0x27c37184430492 0xc1434f40df8eba 0x20e06f80830a7a)) (q (w 0xf1206fc2a90a95 0x11443ae834b1456 0xc43018763079a 0x1b8c2d0876d00be) (w 0x15a43f64249813e 0x954224894b04d6 0x1db4301875d0062 0x1be407d869f17fe)))) (q (q (q (w 0x112412486810006 0x22bc15940838106 0x208a09bc443026e 0x20e04187450886) (w 0x10c4150814b01bd 0x12fc4d5888081bf 0x52e20986c10eca 0xa0429c8b1b0ec9)) (q (w 0x52c31887d109f6 0x1a0412283cd0eba 0x6ea0a5c0830e1a 0x2be41a5816b03b2) (w 0x180c170849108a2 0x2b643b685b30eae 0x1ce41df80bf133a 0x1b2c3ae84c90c82))) (q (q (w 0x52e0a587630d02 0x52e0a589850e89 0x1d720ecc3cb08b5 0xf6c4f5414b8296) (w 0xa343b2424991ea 0xdac44785bd1102 0x295454c840901fa 0xd2c1ad8345062e)) (q (w 0x1a7c12484571632 0x1d3c03c85e907d6 0x20c38686b30e4a 0x1c9c09b81530cca) (w 0x92636584430296 0x59c0d5803300dd 0x15642ce856f0336 0x25c0808573000a)))))) (q (q (q (q (q (w 0x16f441885c70032 0xa3415687c90ee6 0x22bc21282f90eca 0x19940eb8bed0492) (w 0x4dc1f581530d3e 0x1b2c39387250d66 0x52c07280830e1a 0x4ba00cc75d0886)) (q (w 0xce5f88b91039e 0x1be17283bd0741 0x102c18b84131065 0xc4a440838822) (w 0x663ae814b0032 0x1c32072ca930df1 0x8c3d34137855a 0x90411140238052))) (q (q (w 0x2bb447d85268297 0x77c09b4167833e 0xf0c0954137839e 0x6ae200854c8257) (w 0x1eca09bc1370031 0x20344f442498eee 0x1f4a150c7270eee 0x10c43a2869f078a)) (q (w 0x1c344f48413084a 0xa840e781df03c2 0xa8629787650032 0x1b8a154c25d0061) (w 0x64127844705fe 0x1be4150875c8567 0xbd600c819f0543 0x4dc17ccb830c89)))) (q (q (q (w 0x4de14080190e4e 0xfec2e08bd909fd 0x9dc5a581e10226 0x1d7409b8b6d04f6) (w 0x4de2a880190e4e 0x1194172808b0975 0x180c57681370eae 0xacc09e876d0b86)) (q (w 0xbd422187450aa2 0x1be209bc2a10b5e 0x8940f6826714f2 0x93c2c186e30aca) (w 0x71c0b582b30282 0x4dc07e85510032 0x98c61787628543 0x67c2e186f90062))) (q (q (w 0x504257876d0dc6 0x4dc00c8727038a 0x99c31a8762838b 0x1b8c37c803104c6) (w 0x71400c824f0392 0x514486870d0542 0x17a0e2c2b3026e 0x2c443281330862)) (q (w 0x5140e280fd041e 0x502099c665026e 0x29e40e381ed035e 0x191c37180cb033e) (w 0x1be422388510e72 0x1994099869f0206 0x3f42a880190e4e 0xedc5124133826e))))) (q (q (q (q (w 0x11419081af8632 0x180c1a2844f08a2 0x5042c2876d0faa 0xacc39c83c505c6) (w 0x1c94099806d088e 0x110c3a281370e9e 0x10419481ae80db 0x1c41a2844f08a2)) (q (w 0x1db42b987d50c06 0x1061a881410b0a 0x10433281e10eb9 0x111c159873905c6) (w 0x4dc00c874f0e4a 0x1060e784430e8a 0x98c072406d80da 0x4dc14080fd0032))) (q (q (w 0x29e41048b6c80e3 0x3f400c872700be 0x1be2020c041026e 0x39614c82a304ea) (w 0x4b41e280df0e19 0x40c13381050d3e 0x1ce459c8a930df2 0x6d412784470dc6)) (q (w 0x1d1409b80fd0032 0x10407286810886 0x2cf4036813700e2 0xa440f540198032) (w 0x7cc5768b7e8083 0xeac3fe406d833e 0x1354125884317ca 0x202c04f84b703d6)))) (q (q (q (w 0x134c5bf817d038e 0x1f8c422805300ca 0x13dc1ba4053813e 0x1b402980a70426) (w 0x14e4058b7f013e 0x29c10988e306e9 0x1b402981a10fc6 0x14e5bf880b013e)) (q (w 0x14c015840306e9 0x1b40be809f1016 0x1af4036837503ee 0x35c3f1402b813e) (w 0x2062029c09f01b2 0xdb40d9406d8992 0x1c622284571632 0x502036c06d0cfd))) (q (q (w 0x17f454f40a789ce 0x100c00c40df88c6 0x416247801881cb 0x1a2096cab90031) (w 0xb2c2c74069833e 0x10042c74133859e 0x4de44c82951526 0x6be14a81171525)) (q (w 0x3dc3a183b511fd 0x6c21281590b5a 0x4c011817f0f4e 0x4cc09b8465035e) (w 0x49c13b8aa30416 0x2264549819f01fa 0xad40ee8069052a 0x6e5a581df1606))))))) (q (q (q (q (q (q (w 0xa5400d8afb056d 0x7a40ab826c8037 0x6c1038b110572 0x8e5ca82950a22) (w 0x1a61ca80a10169 0x49c03482570431 0x14440118279181a 0x2392011ca41052a)) (q (w 0x19f2034c7f310c6 0x1a45ce81730482 0x8d45d1406990a6 0x160c15b81730aca) (w 0x1a40a081cf0eaa 0xbb45cb86e1013e 0x8c00d829500ba 0x15941234069813e))) (q (q (w 0x50463485830332 0x261403440a182e6 0x3de04f8b96816b 0x90411182370b6d) (w 0x2ac43a086db0cf6 0x8c59982ed0e8e 0x6c04f805d016a 0x90426b412781ee)) (q (w 0x17e209bc2950eb2 0x4dc17283a1100e 0x2d40118b3300d2 0x49c07b809f00ba) (w 0x1a4050867c80d3 0x3dc00d82ed052a 0x1745998ad880d3 0x1b7c3378023016a)))) (q (q (q (w 0x23c2034c09f00d2 0x162a05ac2e506a2 0xd0422886db0886 0x1b8207bc367062e) (w 0x136436d8443132e 0x1db43ea860301ee 0x5042d989b70b0a 0x1745968069172e)) (q (w 0x27c33780230dca 0xada07bc09f0ca6 0x3dc37081e3182e 0x235207bc295013e) (w 0x219407e88e509d6 0x12ac0c04127846a 0x9ec1fd8454826f 0x2c440e78953025e))) (q (q (w 0x10cc00c8295024e 0x55c5998b9705da 0x6c011806901ee 0x281a093c09f00ba) (w 0x4dc4d38549041a 0x254c034412f852a 0x49c2da41378886 0x14843a34127826e)) (q (w 0x1dfc301848b089a 0x160c3b6816b090a 0x249c4a3877505c2 0x3dc034805d172e) (w 0x129425480fd046a 0x104c1a18aed10ca 0x27c59982131132 0xa5409382b90046))))) (q (q (q (q (w 0x2bc15c4023826e 0x8c00d829504aa 0x2c4400d81e880d3 0xa5412a82b902a2) (w 0x6e03484c90046 0x5b45d181910379 0x16142b385830aca 0x110c07686c68047)) (q (w 0x2f40364069884a 0x109460040af972e 0x3de27c801881db 0x49e22184250fd1) (w 0xd9c22f84ed01ed 0x55e240871e826f 0x22ba0acc207056d 0x1f0c00c416d8612))) (q (q (w 0x6061e98a6282ff 0x27220c8c8010281 0x100c3af81af9636 0x7ec0d741c5841a) (w 0x6be322826f1696 0x163c14b812f03d5 0x2db40d781fb08ca 0x714395864504de)) (q (w 0x18b40e18067004e 0x1cac13780a916da 0x1c3a013c645009e 0x1044da412f9756) (w 0x1914268872b06aa 0x1060cf802704ee 0x10403381150c59 0x2e0a020c645009e)))) (q (q (q (w 0x67c268872b03c2 0x4ba027c0410c8a 0xd544da81cf03be 0x13443958041009e) (w 0x9c13b828101fa 0x62013c645033e 0x3ac3394041867a 0x111c38180b7017e)) (q (w 0x1c2c19d86e8809f 0x4ec19381030cae 0x1a3c5748051009e 0xbb422387050e06) (w 0x13e00e802b0e12 0xed41de8a290e1d 0x111c3828703009e 0x134339404f8886))) (q (q (w 0xed41de83bf0e1e 0x1c0c221870500a3 0x1914374412f888e 0xb7a0d7c0fd0206) (w 0xd9c1af88e30a1a 0x235432b8ae90e16 0x1c040d789010276 0xca0e1c4470e06)) (q (w 0x114423185ed0696 0x2b643018709089a 0x504339876d0e16 0x4bc0e182ed0006) (w 0x1c1402786d30196 0x111c381868f0886 0x13044ef87088067 0xc339870b15b2)))))) (q (q (q (q (q (w 0x30a027c4470e06 0x240432b870b03c2 0x1a3c18d804f035e 0x1c1402887050066) (w 0xce22184470e06 0x22c2027c551086d 0x17e431c88490906 0x14600c82010efa)) (q (w 0x62061c0651255 0x7dc00c412f86e2 0x70e0fd8018835f 0x620e2c1fd0031) (w 0x142c00c41c98a0e 0x7de27a801883d3 0x620fdc4f30031 0x118c00c41fd89ee))) (q (q (w 0x8de3db80188433 0x62123c4f10031 0x140c00c424f89de 0x95e284801884ab) (w 0x62137c36f0031 0x80400c427586ee 0x80e10180188403 0x119213bc8a10031)) (q (w 0x250400c427989be 0xa8e49680188543 0x62159c8bf0031 0x1e2c00c42b5935a) (w 0xb8e4bf80188573 0x6217ac9df0031 0x194400c42ff8662 0xc2626f89ce860b)))) (q (q (q (w 0x62190ca290031 0x2aec00c43298946 0xcc65678018865f 0x62102c2050031) (w 0x11ec00c433b95ae 0xd0648c8018867b 0x621a2cb790031 0x2efc00c43559436)) (q (w 0xd7e5e0801886b7 0x621b6ca5b0031 0x257c00c405980b2 0xc2e185801886df) (w 0x12e21b8cb9f0031 0x307400c437589be 0xdf64f1801886ef 0x12d21cacb270031))) (q (q (w 0x23c00c439789be 0xe664718018811f 0x6202fc4df00bd 0x167c00c438b8716) (w 0xede52680188757 0x15a21e2c46d0031 0x180400c43cb89be 0xe061c08018879b)) (q (w 0x6202ac0550031 0x1b3c00c41098212 0x3c6078801887c3 0x621f7c4b10031) (w 0x295c00c408d811a 0xfe642d801887e3 0x62201c5ff0031 0x8ac00c41c18382))))) (q (q (q (q (w 0x7d60fa80188457 0x62207c6090031 0x11fc00c41ff83fe 0xcfe19f8018883b) (w 0x620d4c1a90031 0x299400c418f831e 0x3ee26f80fa8867 0x620dbc1b70031)) (q (w 0x137c30a44358e66 0xebe1d78018886f 0x62035c06b0031 0x18dc00c41118222) (w 0x112e51880188873 0x6222ac8c90031 0x1c400c441b8836 0x37e06f801880e3))) (q (q (w 0x6222dca670031 0x13400c416d82da 0x3ae0758018809b 0x62019c0330031) (w 0xb6400c445d9286 0x5560aa83568033 0x1bda124c4c90491 0x20040a142d98f3e)) (q (w 0x1b5c36186e086af 0xc22231c52d0dce 0x23f2184c4090712 0xd8a232c99d077e) (w 0xb7c0c783d1118e 0xc2e1c0830b0656 0x110c2df83610dc1 0x16cc02e432b829a)))) (q (q (q (w 0x1b7c070806a86c7 0xd8c4db82e506ce 0x118c1da86d700ba 0xd8e18d838080d7) (w 0x118c36b806b1152 0x1ae21386e50cde 0x140458f838d0dcd 0x5c429684270886)) (q (w 0xe3637084630dae 0x29e3b685e1014d 0x2f6436982351099 0xfb40e4808d172e) (w 0xad457881cf07c2 0xb9436f88270996 0x1c2046c05d0dae 0xf642138b19056a))) (q (q (w 0x10ec21942b5888a 0xf4653f86e7071a 0xce61e886d70671 0xd2c42f80a70b85) (w 0x1c45a284570d72 0x43a038c6d7088a 0x2ec43b686b90b86 0x109c0388b970282)) (q (w 0xe341e8806b0422 0x53c369832b0ca6 0x2dca035c3390292 0xd2418b84270886) (w 0x5042c287d507a2 0x1b5c15a808d172e 0xe3403583390292 0xa4c084406b8dc2)))))))) (q (q (q (q (q (q (q (w 0x23622383ac80e3 0x2c6a053c9d913a5 0x2941b84109853e 0x1b9a096c12d079a) (w 0x1b8430188c71236 0xed405b81410eda 0x4bc2238b1f0d16 0x1b5c1b188a90db6)) (q (w 0xb844ca4149867a 0xe0418b81490766 0x111c097840b01fa 0x1b8446382e68293) (w 0xcf41c086d70636 0xe444c341498292 0xecc22a81fd060e 0x52440280a30152))) (q (q (w 0x1b5c1c0840b00ae 0xdc202bc12f088e 0x182c2c484011496 0x1b5c45186db089a) (w 0x52602b8413076a 0x16240a489f504ed 0x228c36d844d0c16 0x15c20983b50dae)) (q (w 0x1b9c3e086e080af 0x201445986d10a5e 0x150422a833d0146 0x15c19782190366) (w 0x169a0a4c12f088e 0xbfc05b814f85c2 0x11540a48277062e 0x1b8202bc057088e)))) (q (q (q (w 0x1fdc09f41498992 0x181c54085eb0136 0x1b9a04dc0c90bb2 0xdec20a82df143a) (w 0x1144191834b0136 0x1a9436e82f1125e 0x15c02e86d70daa 0xb7a04dc2190bfa)) (q (w 0x17f425f82e3014e 0xd9c15040a78432 0x26c30187fb073a 0x37c1f086e5101e) (w 0x15c02e86d70432 0x21cc3e5409b8892 0x37e25f836f04aa 0x78436983a70d71))) (q (q (w 0x2fc432981cf03c6 0x203c4b6834b06a2 0x26c36f82e701be 0x1b4436b84490dc2) (w 0x2ab204dc05700ba 0x1b6c37086d117d6 0x9bc150409b8136 0x1b842fe849305be)) (q (w 0xb9436f82190572 0x17436b809b05c2 0x29c173409b80ae 0x17436b82e50dbe) (w 0x55a0a4c0570292 0x55e2a882d3093e 0x19720d9c01d0055 0xa1c38841e38b22))))) (q (q (q (q (w 0x49c0c542878c66 0xa4e1e487668317 0xa1e14386330dd1 0x2c12025c04b0c9d) (w 0x3040a5429f87a6 0xad627d81fc8297 0x3a215cc0cb0f21 0x24e19180e70126)) (q (w 0x31ea17fc4fb10dd 0x32c1d44307849a 0x85c0fe43238e26 0x73c14082488657) (w 0xce611d82af185e 0xd8e16182c10b51 0xb1e16382c110ed 0xb1c30b85e70691))) (q (q (w 0xb0c16084cf0e3a 0x38c5cb85a6858f 0x154a1b7c2c30582 0x86c35f836f058e) (w 0xdbc163864086df 0xb0408542c78d7e 0x2cf4163410b858a 0x1fd419142c7888e)) (q (w 0xb1c16183490bc6 0x32c48e42c78582 0xdbe4a487208647 0x252c390437b8886) (w 0x19d405f85a6871b 0xb0616182c101c6 0xed438e83631289 0x1b5416283210032)))) (q (q (q (w 0xb0e1c68713058e 0xe3438983630215 0x1ca2085c37b0e2e 0xea2085c10b0586) (w 0x1ee2161c44706c6 0x1b5429886eb033e 0xb0c05b810b058e 0x111c16087128217)) (q (w 0x2b02085c36f0216 0x2e405d42c1899e 0x17ec26d40b98216 0xe4421e854e8177) (w 0xb160c386f68587 0x8c4156819d1225 0x1db411a85c3045a 0x71c0e7813f0ef6))) (q (q (w 0x212c0da802b033e 0x1452015c4d102fa 0x1cc3de82df101a 0x13440be884b097e) (w 0x67611c87a480e7 0xba20e3c94b08a5 0x8b61c2837301ae 0x8c61b582db0815)) (q (w 0x1ed43c3815b010d 0x130c18d8374810f 0xb542c3864882b7 0x22a2163c2d305ae) (w 0x63e097818f01c2 0x8641f7886d03ed 0x88411181ed02d6 0x1320fbc5650efe)))))) (q (q (q (q (q (w 0x77c3a1404d876a 0x110c00181cf074a 0x12fc053885485af 0xb5c3a182db8aa2) (w 0x1c640188ae10a36 0x9d415042d78886 0x6c40ab83e70026 0x55e2a8846f0432)) (q (w 0x1d6442b83bd11fd 0x180c52e82828543 0xa0e2f485e10b12 0xa0c150ca270541) (w 0x110c2d684471832 0xb5c221800302ae 0x111c1e5846a85d3 0xba6174844305ae))) (q (q (w 0xc5c2a184bf05e9 0xa0c0ed82a10bca 0x199c08183510e5a 0x111c60c86fb0d42) (w 0x392141c2e905ae 0x396170814902fa 0x39402f807302e1 0x16244bd82a1068e)) (q (w 0x114430185e10c16 0xba42218003077a 0x111c60c828305ae 0xa9c05381e681cb) (w 0x3aa0a4c6590aa2 0x4ec32980b7054e 0x52433082e5124e 0x2d441a886550206)))) (q (q (q (w 0x306414183bd01ca 0xc417482d7088e 0x5045ff8b9881cb 0x1c1412286428293) (w 0x7bc15a88b08507 0x1b6c443824103da 0x170c1b38283013e 0x40c3b6891f07ca)) (q (w 0x1bc434b81410e8e 0x2fc0188b330236 0x111c60c844301ca 0x2b8428d80a683df) (w 0x1a5c08186210e82 0x306405f87190de2 0x15440f783510b5a 0x110c07280311666))) (q (q (w 0x52443341ef888e 0x39460c860b0b12 0x2bdc33d4149888e 0xc4599814903de) (w 0x5260728443088e 0x199c0378c05032d 0xc4490834f1832 0xcd420b85d70c3a)) (q (w 0x1fd4301844d0826 0x16b41a7834d0efe 0xe0c49085830eda 0x197c3268103017e) (w 0x19740f1864b0caa 0x306422180e50292 0x19120a4c10b088e 0x78e4a3819781fa))))) (q (q (q (q (w 0x104c21282f10e85 0x45c0d18ab283df 0x10943a1428386ca 0x10fc03b843503ca) (w 0xa0c2258031024a 0x35c10f80d9088e 0xb6456e822681af 0xc43af8435048a)) (q (w 0x3f411342838e16 0xd541518281046a 0x87c05b828300aa 0x35433f809f0e16) (w 0x68c517837480ab 0xd9408b831d13f6 0x254c06b428388a6 0x87c223828300aa))) (q (q (w 0x22dc09788a480ab 0x111c10081870566 0xf1206bc055146e 0x221418d82df035e) (w 0x35c092843f119e 0x35e02a84470e46 0x87e06b81f306c9 0x6640ad830f010d)) (q (w 0x15b428e81bf0cc6 0x941b583b10372 0x1c8c00f88a5005a 0x111c141809f0e16) (w 0x114c14d818705da 0x8bc11a823302d6 0x15406b8365043e 0x4c08a822c803f)))) (q (q (q (w 0xd941418187003e 0x7e223872301ae 0x2412012c0bd0339 0x200c0fe402d8512) (w 0xd9405580a90146 0x4541b24055822a 0x2a60518040810f 0x1bc17e84430e85)) (q (w 0x1cda055c0cb03de 0xc43af80ab0082 0x1db43fa8603024a 0x28c07e813f0b06) (w 0x1543708755022a 0x110c0aa4055810e 0xd941d78054810f 0x18643a14055822a))) (q (q (w 0xed41ee88a30ebe 0x53c1d640a38826 0x13ec1c982df0146 0x33c052867f03fa) (w 0x23640088371016e 0x1542058411062e 0x165409240a584ea 0xbc2055c27500aa)) (q (w 0x2ac34e89030f2a 0x15420584130e86 0x32c3af86f704ea 0x492052c0a50e6e) (w 0x9d402a80a501da 0x1da052c0310dc2 0x5fc21287430432 0xedc2058009024a))))))) (q (q (q (q (q (q (w 0x9d4052820300aa 0x8dc47580f680ef 0x104403b80110012 0x1de006805504ea) (w 0x2411b832b0409 0x9d402a800d0022 0x340f48124801b 0x19fc4158628814b)) (q (w 0x240c43a851f0d3a 0x17e43fd85890c5e 0x1d7c10d80cb00de 0x25dc28c84728157) (w 0x17e42fa85b90f3a 0x1b8406580ab00de 0x80c22f87550512 0x7f40fd839903da))) (q (q (w 0xc43af8459014a 0x1cdc3a1800d0dee 0x9d403b84470886 0x2e140fc8365001b) (w 0xd94006845300aa 0x7fc2a9400d801a 0x16085800480ab 0x174a03bc10b0abd)) (q (w 0x42c30340a58216 0x35e08585d88157 0x15520aac10b16e1 0x42c364415b8216) (w 0x10e085804282d7 0x6520bfc10b078d 0x42c09141878216 0x1e608580788247)))) (q (q (q (w 0x188a049c10b0125 0x16413f410b801a 0x6560e1810b0626 0xa941c083330091) (w 0x1d0c480866302a2 0x106c391811107aa 0xecc010833d076a 0xfd2010c447025e)) (q (w 0xa54182854b04ae 0x246c22687610826 0x4bc22387230892 0x1260ca833d076a) (w 0x180c024838b0e85 0x8433f8a4f0eda 0x1c8c46783b305de 0x4bc04f86e1088e))) (q (q (w 0x22bc0c74021832a 0xcf4391804987ae 0xbfc3af4111832a 0x104c14a83050a96) (w 0x1d0c48d844d0ec2 0x1db43bf86030222 0x34c09e867f0b06 0xcf41da8021016e)) (q (w 0x27c37087230d3a 0x8608980fd032a 0x13ec305891503f9 0x1d7c12080a3089a) (w 0x228c14f867f0e86 0x2dc0698413065a 0xdc420588d9076a 0x84097833d0822))))) (q (q (q (q (w 0x27c37081950012 0x2c82004c4470e46 0x102c05b80218826 0xed4097844706e2) (w 0x47c22640a3867a 0x1db42bb860301ce 0x2f43628a4f0b06 0x36411940e78472)) (q (w 0x259c3b041118402 0x103c1ea8629124a 0x1a74073867f06d2 0x1c8c05180fd0226) (w 0xed43a180090e16 0x229408886e1067a 0x1a22004c447025e 0x24189862300b2))) (q (q (w 0x53c0464009801a 0x104420583171146 0x4bc00484470e46 0xc4c024833c80b3) (w 0x2dc004872300b2 0x164024845480b3 0x2622387230012 0x72024c25d1831)) (q (w 0x111c22a401d813e 0x1a6093806880b3 0x2b62046c09f0365 0x134c0d840a3877e) (w 0x446223823081cf 0xb6a08fc4d102ed 0x2dc07540df81be 0x1a8c08185310276)))) (q (q (q (w 0x49e12e84471832 0x1cbc09280850c8d 0x25b2042c25d01c6 0x111c60c80851692) (w 0x49c221874904ba 0x1c4412283c90d0a 0x2162238443013e 0x2fc3b389bd0281)) (q (w 0x1d8401881258696 0x3d404f87110aa2 0x2fc5008c190d0a 0x97460c868501ea) (w 0x21643158012824f 0x38e07182530f5a 0x1cbc07182a90df9 0x6ec0a3848681c7))) (q (q (w 0xb841728761106e 0x11942d9852b0696 0xbb4001868501ea 0x1b9c06587490aa2) (w 0x20dc0b341478e7a 0x16240f1414f88de 0x2d5c0cb890482cf 0x5de39e8685029e)) (q (w 0x32c1d081670bf1 0x67c0f080f282cf 0x13413c8551052e 0x2d5c193866902ce) (w 0x13637380cb0eb6 0x5dc026814f028d 0x111c39e8031028e 0x2f62026c4430e92)))))) (q (q (q (q (q (w 0x1d84295824d1766 0x13407181270dfa 0x110c3a484470e5e 0x11940928760809b) (w 0x1cf42a880030d0a 0xb12071c7490526 0x1a140938465024a 0x27c388873d0aa2)) (q (w 0x13840d781fc824b 0x1bf2093c36709f6 0x8d4042822f03e6 0x1cf45ab875b0ece) (w 0x2920a3c447009a 0xdfc1a780d702d6 0x51c1c3879313ca 0x1bc4a280b7024e))) (q (q (w 0x1d4c3b685e10ff6 0x13414987670d6e 0x2d5c3ad84430e92 0x4a052c4470e7a) (w 0x1eb437e80cd10a2 0x148411a8085028e 0x2d240f084dd0916 0x180c31784510696)) (q (w 0x4943b385510e5e 0xa4c04f871101c6 0x1d842218749009a 0x111c39e8b570eb6) (w 0x81c55e4085814a 0x78462440a59016 0x1f843b681cb0c06 0x29406680d11496)))) (q (q (q (w 0x4943b0808502fa 0x154404f871101c6 0x111c02682930e92 0xf9407740858886) (w 0x2d240f084dd0916 0x1cf406585510696 0x1b9c2218749088e 0x2960268767010a)) (q (w 0x180c302839b03ed 0x294066c4510f26 0xa4c3b387490476 0x1b9c0658443009a) (w 0x296223873d010a 0x1cf437380cb0199 0x54410789d6819b 0x1bf206bcb4904d6))) (q (q (w 0x3340818235034a 0x20ac35180d71242 0x1cf437380cb0e92 0x316431c40d783be) (w 0xd2c26e848b0a42 0x35c3428241019a 0x1544052871103be 0xa4c3b387490e7a)) (q (w 0x1b9c2218447009a 0x13ac0fb40a5810a 0x9042c1891f1326 0x32c00186850b42) (w 0x3340528760819b 0x13414987670e7a 0x110c04286e7088e 0x1d6c191806e814b))))) (q (q (q (q (w 0x21437380cb014a 0x1cf43a4804d0ece 0x102a026c4470886 0x9040494085825e) (w 0x1d8402689488127 0x3360268552814b 0x8041a281f5045d 0x38e065832681af)) (q (w 0x134406640ef8e7a 0x289c2f4807905da 0x1cf41a886b70ea6 0x3bc373809f0e22) (w 0x3be11d89ba819b 0x30e0d080c303d5 0x1f3c1cf8b470899 0x4962e185c90ff6))) (q (q (w 0xb02093c2190675 0xd6c0094147833e 0xfec4a9414f971a 0x28544ab8b851482) (w 0xb541698121099e 0x53c0f982cb0382 0x4c23382c9099e 0x119c16481468243)) (q (w 0x4860a781210026 0x119c07b82731129 0x3de2a88013059a 0x4c29682c70e5d) (w 0x10dc1ad40f781ee 0x6a07bc01301ee 0x111c3e641478c82 0x1f9400188b90146)))) (q (q (q (w 0x154c090860d0886 0x486009813301ee 0x48410e87c50c45 0x3dc00982cb08ce) (w 0x1fa4218878c81ef 0x19fc144812a8243 0x5ae0d08bb482cf 0x19c20bbc34b11fd)) (q (w 0x5f637d825f0c32 0x1c20cac4310865 0x81c0fe40718226 0x3ec19741978426) (w 0xf5402c40fb888e 0x20a446782de833b 0x33c02041a5888e 0x33e23380fa8083))) (q (q (w 0x1600285dd0631 0x3ee1a587cf0235 0x1c541268bb30a51 0x46e223805d1832) (w 0x111c07a85111665 0x125c20f41b18cf6 0x151c2928677101a 0x2ccc33d80f50362)) (q (w 0x2cca07ac3b5088e 0x227a0d8c4470062 0x14a207ac0f50a6a 0xdb40e4840510ca) (w 0xed40d8c1b10367 0x3d607a84471666 0x2ccc07a83bf0235 0x13207ac3b5088e))))))))) (q (q (q (q (q (q (q (q (w 0x11dc531411b8a5a 0x14b41da87490a8e 0x111c07a8b330062 0xed42238b330362) (w 0x8940f6813681eb 0x3d209bc1730a7e 0x173c0a040f58886 0xe3a010c2450042)) (q (w 0x30640d8cb7b08ee 0x1c0c39e8021016e 0x14b4223873b013e 0xc320dcc4470e62) (w 0xe5c44641bb8826 0x14b402687470376 0xe1c14e86028377 0x1fd426641c1919a))) (q (q (w 0x160c4ce41cb8efe 0x72e07a82450396 0x1fe20ddc08d0376 0x7ae3ac899d05ca) (w 0x1bc0e084131371 0x146c023818304a2 0x7aa0c1c53101ea 0x1c2a0e0c0f50396)) (q (w 0x70400e82ed0576 0x6ec13c81eb0306 0x14b4026809f01ea 0x2dc0d88b988307) (w 0x14b4298804d0306 0x60e07a84470372 0x15943fa818d0441 0x267400d85830422)))) (q (q (q (w 0x2e5c02e86fb0dca 0x9044c9418d8a62 0x1c120d8c17109c6 0x6c400d81cb07d2) (w 0x2e5c296804d031a 0x111c07a818300ba 0x1e0407d85c88307 0x3ee2a884bf0672)) (q (w 0x37a028c24500a1 0x28c3ac40df83c2 0x636223873b06ee 0x14bc02641b18306) (w 0x76a0d8c6fb0362 0x1db4301844d18aa 0x634223873b133a 0x6360c180f50362))) (q (q (w 0x2e43c0810102ed 0x1a542998021097e 0x30642a885350536 0x91422386ad0092) (w 0x4a429b87d08043 0x249434a8113157e 0x3d439b8021009a 0x9140c18c190402)) (q (w 0x634223809f0e06 0x13ec1f2851e8043 0x9144db83670732 0x3d40468049817e) (w 0x4a621888808173 0x17ec3c9814909f6 0x1f5c17187810696 0x26e20bbc551097e))))) (q (q (q (q (w 0xb456e83a10862 0xb605f82450512 0x8412281770172 0x2e607a8183031a) (w 0x27c05c81950065 0x14e41c340b98306 0x6c612286c10fa2 0x3d405c804d0486)) (q (w 0x2e6010818d013e 0x740198c3d05d9 0x27c0c180b900a2 0x1a5a00ec021031a) (w 0x26e408180218862 0x111c39883a10276 0xb941bb87408173 0x1443788ae10172))) (q (q (w 0x1cc40c180f5017e 0x1c143a38245088e 0x1fc200ec09f003a 0xb844a3813104ce) (w 0x8640fb86ab0b06 0x14612080c10aa2 0x2e631c87990c5d 0x24a060c2190aad)) (q (w 0x3a4111844d002e 0x41c2bc85b90c06 0x249c4ba85f90ff6 0x154406040178262) (w 0x1240bb802c8127 0x60c07a85b105ce 0x74372844700ba 0x154405386e08183)))) (q (q (q (w 0x28ac37040e986b6 0x2d44ba86530696 0x3a436f410785ca 0x60c06086d3020e) (w 0x111c02e8b9705ce 0x132060c0f5003a 0xae429786a1032a 0x12401640e98df6)) (q (w 0x3d40d8804d01f6 0x1740c185b101d2 0xb6060801d088e 0x1342a880a70ebd) (w 0x28ac3af40498a5e 0x2d44ba86670696 0x134024875905ca 0x12638786fb0a5e))) (q (q (w 0x144049809502c9 0x2ba400b40518482 0x90435487070dd2 0x25403786f4816b) (w 0xa24358801681d3 0x2bcc27d81090482 0x2d407480b910ea 0x14d4120844700a2)) (q (w 0x24c17085b2802f 0x5e42d940518482 0xb4024801700a2 0x111c5cb805d01ea) (w 0x30400e818306b6 0xb610c80f0802f 0xb4024c0a30dbd 0x7402e80170306)))))) (q (q (q (q (q (w 0x3ec0b34051888e 0x7ac0d8804d012a 0x60c07a85b1005a 0x742238b9700ba) (w 0x24e028801704ba 0xb600b81830059 0x6c04a8ae90261 0x1c2204ac25d0a6a)) (q (w 0xc0434d40b595b2 0x1db40f686030a7a 0x1744ce80a30fb6 0x2540268241016a) (w 0xb40f5844700ba 0x1740c180f50126 0x5c00e8447172e 0x11c43a0401780a2))) (q (q (w 0x7dc290814b0256 0x9043bf85650fea 0xb42c18140805b 0x2e5c00b86db0e8e) (w 0x7402e818301ea 0x19fa00bc443088e 0x5c291867702ba 0x1fd4077839e803b)) (q (w 0x160c016c77f0aca 0x7444f40518282 0x19e407a80510cde 0x7600b8683088e) (w 0x19f2028c91d00dd 0x111c33c805106ee 0x5c221867b0d06 0xcfc10b835e8127)))) (q (q (q (w 0x8041a280d7045e 0x1134408806e812b 0x8d409386c10cfa 0x1342148201012a) (w 0x19e434180f50126 0x5c221867b088e 0x29c33f4093803a 0x19dc028867d014f)) (q (w 0x2d42bd804c816b 0x154400e80930422 0x111c33c868301ea 0x5c33984430cf6) (w 0x111c1a98b96803b 0x24c60b867e8127 0x24e00b801d0a46 0x2dc11a81af045d))) (q (q (w 0x24c223801d172e 0x5dc1a18094816b 0x19ec34180f5097e 0x2e5c00b86730886) (w 0x2d40498447003a 0x227a049c0170cfe 0x25421440b5802e 0x111c5cb80b5046a)) (q (w 0x44c1154095802e 0x254492866b0852 0x2e5c049804d016a 0x110c33d801d016e) (w 0x5c339844701ea 0x19f429180a6803b 0x19dc2a88b9700a2 0x19ec04f86790d06))))) (q (q (q (q (w 0x111c00e801b0886 0x5c44f8093802e 0xc04038866a812b 0x10a40a0876d0c06) (w 0x2e5c04a86850d06 0x111c33c84430cf6 0x5c049801d013e 0x9b200ec031002f)) (q (w 0x290428883fb10ca 0x742218017088e 0x21942e8401d8236 0xdb41c4840507e6) (w 0x5c22381c90366 0x5c018801d0886 0x14b400d804c802f 0x1740398458803b))) (q (q (w 0xc223852d0526 0x73c3d84093802e 0x3f44cf80b71686 0xac57d87b9009e) (w 0xc0cf8133011a 0x45c16e402b802e 0x9c32287a7022a 0x205408740278266)) (q (w 0x203c0f1876d0b86 0xf2c00b80030056 0x9c1de8705088e 0xc22383cb0126) (w 0xac60c404f802e 0xb12015c44700ba 0x14c400b800300e6 0x1bda039c52d009a)))) (q (q (q (w 0x11c01685c50672 0x11e29881710a86 0x43c1788bef0c51 0x1a22046c5c30c06) (w 0x24e0cf813d01fa 0x180c04682fb05e1 0x11c01380930eda 0x27ca013c52d009a)) (q (w 0x67c5a5868907f6 0x13401380cb02e2 0xb42e240278a5a 0x1b6c378810f0196) (w 0x9c3a38705102a 0x13c00b800300e6 0x132013c02b0a62 0xc42968133050a))) (q (q (w 0x9e00b8003004e 0x111c60c82b1079d 0xae223805d002e 0xf9c016c647002d) (w 0x1b440718654808f 0x101c322404f8dea 0x9e402780738b1e 0x11c09986ec809f)) (q (w 0x9e41f3802b009e 0x9c29880170006 0xc03986f0808f 0x11c13c8531002e) (w 0xc5c4bc4047804e 0xb9402f87c517e2 0x154437a86fb05a2 0x9e422383e70056))))))) (q (q (q (q (q (q (w 0xbe2015c0170006 0x7842a8819f0266 0x14c401586f0809f 0xc01381e1009e) (w 0x1bda015c047002e 0x9e400b800300e6 0xae29880270056 0xac018827900e5)) (q (w 0x9e01380170006 0xae0b0815f037d 0x22f2013c443004d 0x11e07281dd02a2) (w 0x5a027c027002e 0x20ac02740739056 0x7400b8003004e 0x762218447004e))) (q (q (w 0x23c0f484030a95 0x7a40944027803a 0x39c0f08b06809f 0x11741f38275029e) (w 0x5c001801d0432 0xc400b80e5011b 0x4d42fe80608127 0xf9c20283f702ae)) (q (w 0x86422e808d011e 0x5c0588003003a 0x2152030c0310126 0x2362a884bf03c2) (w 0xa0418a82bf0559 0x152c16f808100fe 0xfdc26181cf00b6 0x168c0d08367080a)))) (q (q (q (w 0xbdc18e816b00ca 0x2dc20e82cf03fa 0xdf40f487ad08ce 0x92c23080eb035e) (w 0xc00e84470aa2 0xcc0468499002e 0x5c001801d01ca 0x65403084471832)) (q (w 0x168c016407f803a 0x15fc09d402d83c2 0x16c29780fd02f2 0xc74032804b0342) (w 0x15440758647016e 0xb402684471832 0x5c001801d06b6 0x1fc030801701ca))) (q (q (w 0x5ec19381e68097 0x2b8403084471832 0x1fc00b80eb016e 0x30c2d1405b803a) (w 0x191c3d687dd063a 0xb400b80030496 0x5c001804b00b6 0x522016c01d06b6)) (q (w 0x26a025c01d032a 0x7406f405b8196 0x7f2032c0170006 0x47c2338275038a) (w 0xc00e81e9004e 0x209203fc189002e 0xa401c83b505b2 0x12a407981cd039e))))) (q (q (q (q (w 0x65c0fe845b0416 0x104c1fb880d07f2 0x19c01381e90aa2 0xcc00b800300fe) (w 0xb41ad804b00ca 0x1d2014c061003a 0xed42e180758ff6 0x29bc0e78039055a)) (q (w 0x3cc0e682df06ce 0x10740fe8281042a 0xe3c2e0854b0952 0xc2a8888d1432) (w 0x9c00e81e9002e 0x20542464007800e 0x7f437886970db6 0xcc00383f70052))) (q (q (w 0x19c0f484471832 0x741ad806500fe 0x5c0018061005a 0x1e00e81950096) (w 0x26942fc806f02f5 0x1342238c19007a 0x111c60c801d00b6 0x2b84003802d00c2)) (q (w 0x7f2003c031000e 0x70c5a58689080a 0x5c001819f003a 0x25ea003c007003b) (w 0x11c00140278ffe 0x1a001c007002e 0x110c00e800300e6 0x265a003cb3d0007)))) (q (q (q (w 0xc4a440178006 0xa60018952803b 0xb61a68419089d 0xb42b1817f030d) (w 0xce00382ec805b 0x19fa01cc3711831 0x173a01ec89d0316 0x11e1818b2b04a2)) (q (w 0x9e4025c007066d 0x13629886f70052 0x17a030c0cd0cd1 0xc4d0404d809a) (w 0x19e0018be480cb 0x1a5a039c33900ad 0x1fe00180ed0b2a 0x165a010c4250041))) (q (q (w 0x1bda040c00301b2 0x22540978aa910ba 0x23600186fd01fa 0x1a9c34681550a65) (w 0x23e0018597002a 0x10341b383170859 0xef404784310b2a 0x23460c82e501fa)) (q (w 0x23e00186fd0dea 0x19541a480790bd1 0x10340238153062e 0x23c378842500d2) (w 0x1bcc07e806705da 0x306417286fd0d4e 0x1bd402686fb011a 0x11e37b80030052)))))) (q (q (q (q (q (w 0x32c1de81250671 0x231c28040698006 0x3b4212826f1196 0x1bec44a80690de2) (w 0x1bdc00186d11832 0x13437e808d008e 0x2041b8404781fa 0x232c3bb833080d3)) (q (w 0x22543b981cf0006 0xbb4134826301fa 0xcda046c00300ce 0x432047c881049e) (w 0xdc34280d1028a 0x24e2098a210fa2 0x25142fa87d513b9 0x10341b38317012b))) (q (q (w 0x3340f380930816 0x165c03481b71832 0x1d6c13180fd112a 0x24e00181030d46) (w 0x1941768c630cd1 0x24c3a4842717ca 0x40c04687670d46 0x196001826904c6)) (q (w 0xd9c18b80950ea9 0x1a742188595081a 0x165c03481b71832 0x236001810301fa) (w 0x2b43a180bf0079 0x1d5400382ed074e 0x4bc2068c19062e 0x1d7c046807f0042)))) (q (q (q (w 0x1d84001810301fa 0x11c026802900ca 0x2dc06580388043 0x1a2c032c7ef0073) (w 0x8ec032407f82d2 0x1fc0ca876705ce 0x40c13382630042 0x8602680fd008e)) (q (w 0x1272023c8bb044d 0x19600184bf10ba 0x2174032834b0ae9 0x10940c7407f8006) (w 0x129c16181a4811b 0x221414081e50636 0x233c0548c2f101a 0x15c197837100b2))) (q (q (w 0x24e0018121025e 0x1bdc097835b00fd 0x12dc0e78162812b 0xd2c25f84c917e2) (w 0x161418b87d5068e 0x19c176813f132a 0x1bd404a8c1905ca 0x4bc03f40958dee)) (q (w 0x2abc047840880ff 0x2fc405d880d10d2 0x12fc17184c90eee 0x984156408f8006) (w 0x73c047409b851e 0x4fc3b685c30136 0x13403382ed06b6 0xa40268021012a))))) (q (q (q (q (w 0xe7401e8458811f 0xc5c20483671092 0x26c0f782891466 0x30643af800705da) (w 0x1f542c187f5003e 0x1db430185c30b0a 0x23c04a8003027e 0x23e02680210052)) (q (w 0x2884170808b0701 0x20408c88cf0766 0xc097859700d2 0x5b444983a680d3) (w 0x2f940c782ed035a 0x132437e80690e92 0x186c4a240818006 0xc2cb81b705e2))) (q (q (w 0x21c0eb86688117 0x2641768685074e 0xc5c045874917ca 0xb9451389950696) (w 0x1f5430180811832 0x160c2c2876d0fea 0x13243ad86fd027e 0x23c3b387610006)) (q (w 0x84026802906b6 0x205409186a08103 0x11c20984250862 0x1fc60c80cb05fa) (w 0x1340908021027e 0xa43ac86b50ea2 0xc04086e50df6 0x1bc5f586da811f)))) (q (q (q (w 0x1fd419c805b0dbe 0x170c0398c190b06 0x4fc014804d0eda 0x1ce0408021011e) (w 0x233c032880d0615 0x3062032c003025e 0x2dc090806500b6 0x11c37b40658006)) (q (w 0x8ec04980b7011f 0x4fc3b685c30ebe 0x1cc3af409380ae 0x1b8411d808e812b) (w 0x24c60c805b012a 0x13404080210052 0x64c179405b80e6 0xe04209842f089a))) (q (q (w 0xf6c1ea87490636 0x30643428059076a 0x11c05b80cb017a 0x1d9c39786e70476) (w 0x84040805b0dfa 0xc743f34021809a 0xdc413b84bd01b2 0x16e06880ea808f)) (q (w 0x180c1a483170115 0x16143b687f50faa 0x16c21440738b06 0x2b842bf85970362) (w 0x3f40238c190df6 0x172a02dc0030a6a 0x2b42c183170fea 0x30640bc86f50282)))))))) (q (q (q (q (q (q (w 0xc29a80fd008e 0xc7c02280048103 0x79a002ca270692 0x142f48079010e) (w 0x2e64064831105da 0x5e402d8081012e 0x14d407e80471832 0x1bd435386f306b6)) (q (w 0x1bec1ad8068808b 0xa1c1288226808f 0x229c21380b701aa 0x11c570818f01c2) (w 0x1141ad8535025e 0xc014804d0042 0xc64000825a808f 0xc7c05585db0bd6))) (q (q (w 0x160c3fa8995144e 0xee409e85850faa 0x1bd4379813b0782 0x2e6202dc53502f2) (w 0x306402d80b701d6 0xa437d8045008e 0x12022c04d0042 0x14bc02240058192)) (q (w 0x10406740458042 0x14e43e8404181a6 0x1104020842902fa 0x1b4437d85350de2) (w 0x1f1c61740418826 0x4440208427050e 0x21446c80b7063a 0xa4097837104ee)))) (q (q (q (w 0x1bec02680210a6a 0xc07e80450da2 0x1bc42bf8c468083 0x10a2023cc190df6) (w 0x9bc4db82df0776 0x108c2138c0106ce 0x5542f7405b8006 0x2e8c0bc817504b6)) (q (w 0x31642e185f90fd6 0xa1c3468c2f01fe 0x3064065804700b6 0x8429a80fd0082) (w 0x1bec35386ed009a 0x8a436880290dea 0xcf40094041808a 0x157428f8091076a))) (q (q (w 0x14e40b7877f086a 0x4e42c182870516 0x14d409e82270eea 0x1a9c37986ed0042) (w 0x8a436886f50df6 0xa4022804d0082 0xe04217868c8027 0xf54378831b124a)) (q (w 0x16433883b507b6 0x13400980b7017a 0x8a436886ed0042 0xfac5954013808a) (w 0x1dfc3fa85bb0dee 0x160c143828b02de 0x251c19282270eea 0x4c60c80470196))))) (q (q (q (q (w 0x1bd436882290082 0x8429a86ed0df6 0x14bc0018029008a 0x13c34740138042) (w 0x1ca010c6e90206 0x1fc09f8c1915d2 0xa4384870f0e02 0x1ba429787110042)) (q (w 0x3062020c04d0026 0x160c3fa806f0c82 0x840208065027a 0x1ba4264852f0e22) (w 0x13401487090e1e 0x1c2a010c0130e0a 0x1a4a010c0210026 0x8400986e917d6))) (q (q (w 0x1061e185b28043 0xc09788cf0715 0x4c010870a808b 0x15ac01580428027) (w 0x11e1da84388043 0x95418285410a49 0x258a026c003025e 0x9943d7404f8006)) (q (w 0x28ea02dc3570286 0x3f401c40658862 0x99c063875480d3 0x1a6298826900d2) (w 0x129c1ea80650d09 0x4bc5108381009e 0x13c08c8ab4809f 0xcbc0978059119e)))) (q (q (q (w 0x20a405e80290072 0xc0658c19016e 0x16a01cc52f0a62 0x1a401c82ed0c4e) (w 0xa400382ed013e 0x18fa003c09f0dc2 0x3f41b84039892e 0x1e00e8006809f)) (q (w 0x77c42a405b8dee 0x9e402f84bf066e 0x672032c4c90062 0x159c0df8199098e) (w 0xbb40b9813f0b0a 0x19c4032804f17ca 0x2dc06580bd1832 0x1b4401486f50dda))) (q (q (w 0xc003805b013e 0x9e4025805e809f 0x17e033805a8097 0x8940cd800103e1) (w 0x156c2b2859b0b56 0x31a40d3823f0b06 0x5cc42987a50282 0x13c025805f05da)) (q (w 0xa437a86a70de6 0xc437d809f0da2 0xeca003c05b000e 0xc22b404b8006) (w 0x16e0018410809f 0x232a02fc0030811 0xc4fd40658006 0x1a60018b0480cf)))))) (q (q (q (q (w 0xda2037c0030d21 0xc1c240738006 0x1fe001835880f3 0x762040c0030105) (w 0xc18440838006 0xe0018054810b 0xca202ac1b50309 0x6d41d54087836a)) (q (w 0x1e60da80788117 0x198201ec1b50079 0x73c0eb808306c2 0xd9c02f40838e3e) (w 0x1fe0a6807e80bf 0x17ec05d803909b9 0xc400380128073 0x4e030875a800f))) (q (q (w 0x1a018c25d000d 0x315c0034061828e 0x2460fc8006811f 0x1a049c291000d) (w 0x68c00340958532 0x26e08b80068133 0x1a053c115000d 0x9ec00340a98226)) (q (w 0x2b613e80068157 0x1a058c0310335 0x19c00340b584e2 0x21e043800680cf) (w 0x1a05cc8ad000d 0x219400340bb87fa 0x3065078006817f 0x1a061cb31000d)))) (q (q (w 0x2e1400340c786da 0x3365c780068193 0x1a045c08b000d 0x8ac00340cf87e2) (w 0xc6018855c81a3 0x1a069c1a9000d 0x112c00340d5903e 0x6e00d800681af)) (w 0x1a06cc689000d 0xc1c00340a18142 0x1bf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,102816619323506),(2,826975079292537839826751381522),(3,186),(4,131955825270898),(6,1966227),(9,9298194958721318092897),(11,1974503),(12,16711999602),(13,16980295873),(14,241),(15,16107888823),(16,1950113618595282991),(17,1292580925502513193),(18,35737819201561),(19,47832514355238),(20,231),(21,20267261987),(22,871547570278556358788398727193),(24,34458075437539446325788690),(25,46),(28,75264524673627466696622225),(30,76473413541126329459925016),(32,66526292525081),(33,15975330763532558262306),(34,8486515702033072439410),(35,1139547609687277657),(36,8486321982370728034329),(37,118211594469526),(38,9335174024062515560562),(39,123709823844560),(40,544992186270933014),(41,968374535333167168),(42,126456052375599),(43,118209714733110),(44,118761685434482),(45,14094516378),(46,14362787926),(47,14765604947),(48,16980492481),(50,16980222106),(51,1802379),(52,7969961829223346929810),(53,123707273224246),(54,123709487775768),(55,118761685377159),(56,106115422724210),(57,118210990121095),(58,15238046532859849269330),(59,1823976541990764550),(60,1035946124077326383),(63,1121520015293784209),(64,115459056476240),(65,4888650043460288796488506221666351),(66,990911229396074611),(67,1035929081646825519),(68,4868332963676597042799325387784328),(69,8486326515110568149039),(70,1139534415212855410),(71,2072733),(72,1466515),(73,1581245),(74,2072765),(76,1400971),(77,1269899),(79,1581239),(80,846733358485856278),(81,56631359103001),(82,2064508),(83,1269907),(84,1286299),(85,12617859226),(86,103366039781530),(87,1013409981917487127),(88,163830185680906),(89,9298194926832661831741),(90,12684976283),(92,16980394189),(93,139101174317210),(95,1515674),(96,139104395952321),(97,136902150955161),(99,16711827570),(100,16980000922),(102,139101174382762),(103,103366375194738),(104,100615649935474),(105,109413688991858),(106,139101174382746),(107,12282060914),(108,1392794),(109,819740354534367366),(111,16711606407),(123,94018043199622),(124,972865490711134344),(130,139104932872306),(133,16107257990),(142,34458075653723773915750434),(150,124259243548786),(151,14430134386),(152,12618009843414642122777),(155,886458763679773548573985464342),(172,106115490013360),(173,1751930493898776586),(192,9335174015815440154808),(200,30239925518358),(213,1139540461721452699),(227,16913195123),(244,16980549746),(247,12987647370553476456535),(251,127247965455200005283831830),(264,1116998272919207993),(291,124808731189362),(292,139104395690160),(298,139104933027954),(315,118211057238130),(316,15436898419),(324,131956831084615),(350,1139528917520498842),(384,12987070844371909402653),(414,118761685311602),(416,134155586953330),(427,247725469846421526),(430,66527366406169),(442,129755929460851),(444,6715299469142836846608),(453,8486515702033475453042),(458,139104932913266),(490,977399330331181209),(533,138552827338838),(553,16913399923),(556,1117024664017354841),(570,106115490013344),(574,131953274781743),(639,106394770402078996147478615),(669,47834259308599),(671,13208332681419566800943),(685,1747451633954258978),(690,3449143),(691,3481903),(708,3547423),(710,1787984030600593442),(720,19193585689),(726,131956428898385),(728,1116992773347090489),(752,3383631),(761,139101174431920),(775,56630687973431),(777,3449191),(785,131951194357894),(787,1080990366620311591),(788,1117024661869609017),(835,69520318997255801788555286),(950,3383583),(956,2941215),(967,3383599),(973,123708011675801),(977,8486322008206566809616),(978,30790016876566),(981,463901551636111385),(994,1139543212849643722),(1009,864771402066083904),(1017,26391433527318),(1018,3449175),(1033,1121530462063755417),(1036,15973753047),(1062,35737886392342),(1065,26391433494550),(1071,1441187618644942865),(1083,13208332681418425950255),(1101,1080969473349263407),(1130,396364601467551766),(1140,1441220604597829661),(1186,1540287703315832914),(1187,157236001693722),(1189,1974487),(1198,11807051246232075247672),(1213,19193847863),(1230,19193847833),(1261,106115489857689),(1262,183625354764362),(1288,139104597409985),(1295,1585335794821365789),(1299,183625354764368),(1307,1892567),(1326,1585333595798167632),(1347,14905419607257471377442),(1368,8486511180284925698087),(1396,1035945574924869696),(1421,139104597450940),(1451,1135033558256771143),(1480,139104396001450),(1483,117659959230487),(1496,292764765258956817),(1581,23690141751),(1588,25841342136342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1a001c003000d 0x1c400340098012 0x1b9c180868a800f 0x1d430140718dca) (w 0x1d6203aca5d077a 0x1d62d680750c1e 0x1d2202fc31700bd 0x24c3cd40138026)) (q (w 0x38e104815881c3 0x1a2c373828d0559 0x162072c6d300d6 0x39e05b8b9707b2) (w 0x362013c23b004d 0x83406440d98332 0xba064c0951636 0xbac01b80b700f6))) (q (q (w 0xb7c07b87f308fa 0x11d40cc8099056e 0x2ec05f82bd0122 0x254019801b01aa) (w 0x3243aa403780ca 0x24605f85f280f7 0x214a03dc07b0eb5 0xcc0e3842b0196)) (q (w 0xcc0b980c90177 0x8ec0c0875e817f 0x17438582af046a 0xdc3c780cb0b86) (w 0x2ec03281bd10a6 0xcc02a803302e6 0xde296807b017e 0x32c01980d918d1)))) (q (q (q (w 0x92205dc1c70856 0x1c2a05fc0bb012a 0x28206ac1cf0122 0x964409805d0196) (w 0x5cc28880250cfe 0xc52050c0950066 0x188c175802f00fa 0xf7c01d80f9007e)) (q (w 0x1e9433f80b702b6 0x17415e82df004a 0x12643af8629004e 0x1d34006855b0142) (w 0x3540ea81d10d62 0x19403d817300aa 0xcc0e780911136 0x1ec0b980bf0176))) (q (q (w 0xdc0e780330a5a 0x1b9c06486e0801b 0xd5a006c52d001a 0x5cc065853b09d6) (w 0xe8a013c6e716ae 0x9c3ad402f826e 0xcc29681c70856 0x302013c00d01fa)) (q (w 0xde26487c50802 0x73c0cc80e30199 0xdc31381bd037e 0xcc09f85850ace) (w 0x6aa01bc0fd04f2 0x2e4425f87c5016a 0x9c3aa803b8992 0x14fa01fc279001a))))) (q (q (q (q (w 0xfc0b9835709d2 0x160c30980cb0066 0x15600680fd128e 0xd4039806f0111) (w 0x9433f803d07aa 0x226c0e7870b0c46 0x5cc0de80630066 0x4fc2c28567007e)) (q (w 0xec05c805500ba 0x2a4053809b006e 0x3407e82790066 0x9e401d4025804e) (w 0x3401380250dc2 0x2641ba400d8052 0x15140554025863a 0x264033809b004a))) (q (q (w 0x7e00f800c804b 0x3401280df0215 0x17a013c52d0ec2 0x182c4ee894503de) (w 0x10a01ac5e90bf2 0x3140808077150e 0xd42c48141027e 0x1d5434e810b002a)) (q (w 0x1ac43af873708b2 0x23c012870b0e9a 0xa4006809f0066 0x562298027003e) (w 0xc5c1a58085009d 0xf2012c9dd144e 0x17a42c48021133a 0x1c2c39b8755004a)))) (q (q (q (w 0x3404f84250e9a 0x5400f80290066 0xb2006c01d08a6 0x180c00ac1d103aa) (w 0x25c1728004803f 0x86172802e800b 0x12a402d82470159 0x25412a8549094e)) (q (w 0x340634025801a 0xffc02388d4804f 0x9c1b3802501fa 0x414026805d172e) (w 0x22a012c00d072a 0xc02680df01ba 0x9400680330052 0x9600680088007))) (q (q (w 0x19cc36987ab0e11 0x1cdc0518754804f 0x3400487430cfe 0x2dc07e80d0805f) (w 0xd60068141027e 0x74014808d005d 0x104381402f801a 0xde3398ae90e1e)) (q (w 0x19fc39b835d0ea9 0xa4017803b8ebe 0x62001c003003a 0x7dc3704019801a) (w 0x340a085830ebe 0x2e5c00c8211002e 0x69c0164017946e 0x1db43438c690c06)))))) (q (q (q (q (q (w 0x168411e80bd02e6 0x19cc3888709004e 0x1aa438387050da6 0x1d2c00a875a8033) (w 0x1e9455881730cfa 0x5043b68603109a 0x19bc00a86e6805b 0xac01686dd0db6)) (q (w 0x16143b685670c06 0x194a00ac84d0282 0xcc0e781d70072 0x74012402d8992) (w 0x5600a8032805f 0xcc11c80210cf9 0xe630987f50aca 0xf636d80490cdd))) (q (q (w 0x540a085830072 0x64017805d172e 0x5600b80030066 0x167401880010161) (w 0x69c2b2858d044a 0x5cc343858318d2 0x9c11e80af0b42 0x1c1c36986730e12)) (q (w 0x6019800d0d52 0x1b9c03588e90d15 0x2cc0a680828033 0x189c0b987a30992) (w 0x170c15580190f4a 0x5045d8884d0eda 0x2bc02b8b968033 0xc00680330032)))) (q (q (q (w 0x6600b80150002 0x8e401c806d0cf1 0xf8c210804e804f 0x1b841bc802d06c2) (w 0x170c01380e503ae 0xcc0a085830eda 0x16c400680e70b62 0x5c00080190006)) (q (w 0x34c0254001802a 0x35c09780530fc6 0x34051870300f2 0x1c1433987090066) (w 0x7a00ac0010052 0x2a434b866b0d32 0xaac1578281019e 0xac3b685c311d2))) (q (q (w 0x3401a85850ace 0x3404340178066 0x8d400b40198066 0x5401480a50032) (w 0x11200ac0030002 0x5e00680d700a6 0x5400b824d006d 0x5e00080290032)) (q (w 0x24331807f0075 0x6411a885f12ba 0xcc01a876d0b86 0xc0148017001a) (w 0x60008015003a 0x18450884a10681 0xe00681e90036 0x36c13b84ad0259))))) (q (q (q (q (w 0x27c02c833d00d2 0x26006812f0002 0x56006812f018d 0x160c3fa82890261) (w 0x843a04017933a 0x15943fa8613002e 0x174019899d0b06 0xf433f8001013e)) (q (w 0xbc5cb805d003a 0x5e0148001013e 0x20641c583d70011 0x2600b8029001a) (w 0xca00bc01d0ea9 0x184c00b801b8042 0x26742c185650fea 0x1fd4309801a802f))) (q (q (w 0x5c2c1867d0aca 0x245cb805d0282 0x1b840008029013e 0x6000809f003a) (w 0x21da003c00d000d 0xa243aa897b0ef2 0x2408e88528013 0x1c2c35886270e9a)) (q (w 0x1740658033001a 0x743708029004a 0x1784002813e8013 0x1630586030b12) (w 0x8c0e9809d0061 0x92c00c40178322 0x2600480290002 0x24c4ed40038006)))) (q (q (q (w 0x66000800902a2 0x1db43018a1f0d39 0x1d0c370801b92f6 0x5400985ad00ba) (w 0x27c00080c3003a 0x6401480030012 0x2a41b38080802b 0x1d0c2d6801b00ea)) (q (w 0xa4004809f0032 0x5400180130dc2 0x27c00c802500ba 0x22009c0290012) (w 0x316c27f4007800e 0x183c00b88528037 0x1d0455880cb12f6 0x6c39f86af0cba))) (q (q (w 0xcc00c8003001a 0x54014894b00ba 0x240098007013e 0x1c40028050801b) (w 0x1a9436d86e50dbe 0x252c02e8003001a 0x1c04f80150052 0x2001c0090026)) (q (w 0x6004800301c2 0x3c00040038016 0x60088000800b 0x400180050c45) (w 0x3a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h7 h15 h16 h39 h55 h56 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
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
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1274,(R u109 Z2311 109),Z3756⟩,⟨Z395,Z1500,(R Z2641 u123 123),Z3937⟩,⟨(R u15 Z620 15),(R u34 Z1812 34),(R Z2990 u26 26),Z4066⟩,⟨Z963,(R u34 Z2132 34),Z3462,Z963⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1364 u31 31) u59 59),(R u109 Z2356 109),Z3816⟩,⟨(R u65 Z437 65),Z1542,(R u117 Z2727 117),Z3959⟩,⟨Z691,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),(R Z4095 u56 56)⟩,⟨(R u117 Z1065 117),(R (R Z2195 u47 47) u59 59),Z3536,(R u117 Z1065 117)⟩⟩,⟨⟨(R u1 Z199 1),Z1404,Z2381,Z3871⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),(R u117 Z2782 117),Z4021⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u39 Z1959 39),Z3220,Z4135⟩,⟨Z1156,Z2231,Z3613,Z1156⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u61 Z1456 61),(R Z2513 u53 53),Z3912⟩,⟨(R Z563 u79 79),Z1746,(R u61 Z2918 61),(R Z4046 u56 56)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2057,Z3327,(R Z4164 u56 56)⟩,⟨Z1218,Z2259,Z3680,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 (R u82 Z1319 82) 90),(R (R u109 Z2323 109) u125 125),Z3763⟩,⟨Z402,Z1514,(R Z2646 u123 123),Z3943⟩,⟨(R Z643 u45 45),(R u98 Z1828 98),Z2997,Z4073⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z2145 98),Z3467,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1375,(R u109 Z2361 109),Z3848⟩,⟨(R u65 Z449 65),(R (R Z1628 u31 31) u64 64),(R u117 Z2733 117),Z3987⟩,⟨Z702,(R u34 Z1923 34),(R (R Z3120 u123 123) u128 128),Z4099⟩,⟨(R u18 Z1081 18),Z2203,Z3543,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1421 90),Z2435,Z3881⟩,⟨(R u15 Z530 15),(R u98 (R u65 Z1689 65) 98),(R u127 (R u117 Z2834 117) 127),(R Z4030 u56 56)⟩,⟨Z816,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z4140⟩,⟨(R Z1179 u95 95),Z2240,Z3618,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u61 Z1467 61),(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨(R Z590 u16 16),Z1780,(R u61 Z2930 61),Z4050⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R Z2089 u45 45),Z3337,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2266,Z3688,(R (R Z1231 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 (R u82 Z1328 82) 90),(R (R u109 Z2328 109) u125 125),Z3784⟩,⟨Z406,(R u90 Z1527 90),Z2678,Z3947⟩,⟨(R u109 Z653 109),(R u98 Z1839 98),(R u90 Z3004 90),Z4078⟩,⟨(R u18 Z981 18),(R u98 Z2157 98),Z3493,(R u18 Z981 18)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1392 u95 95) u123 123),(R u109 Z2365 109),Z3860⟩,⟨(R u90 Z497 90),Z1643,(R u117 Z2745 117),(R Z4009 u56 56)⟩,⟨Z719,(R u98 Z1938 98),(R u63 (R u61 Z3137 61) 63),Z4115⟩,⟨(R u18 Z1089 18),(R Z2221 u123 123),Z3572,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1427,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3900⟩,⟨Z546,(R u34 (R Z1729 u2 2) 34),(R u127 (R u117 Z2847 117) 127),Z4034⟩,⟨Z820,(R u39 Z2020 39),(R u127 Z3260 127),Z4149⟩,⟨Z1184,Z2250,Z3633,Z1184⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1481,Z2604,Z3924⟩,⟨Z612,(R Z1793 u103 103),Z2958,Z4056⟩,⟨Z934,(R u109 Z2102 109),Z3359,Z934⟩,⟨(R Z1260 u26 26),Z2270,Z3716,(R Z1260 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1337 90),Z2343,Z3792⟩,⟨(R u1 Z420 1),(R u90 Z1533 90),(R (R Z2695 u84 84) u114 114),Z3953⟩,⟨(R Z665 u79 79),(R (R Z1877 u45 45) u53 53),Z3086,Z4086⟩,⟨Z1023,Z2174,Z3505,Z1023⟩⟩,⟨⟨Z176,Z1400,Z2370,Z3864⟩,⟨(R u15 Z513 15),(R (R Z1655 u95 95) u128 128),(R (R u117 Z2751 117) u125 125),Z4017⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u98 Z1948 98),(R u61 Z3184 61),Z4121⟩,⟨(R (R Z1151 u31 31) u55 55),Z2226,Z3579,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1436 90),(R Z2484 u128 128),Z3905⟩,⟨Z558,(R u98 Z1735 98),(R Z2907 u128 128),Z4039⟩,⟨(R Z825 u79 79),Z2053,Z3319,Z4156⟩,⟨Z1196,Z2255,Z3641,Z1196⟩⟩,⟨⟨Z382,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨Z616,Z1799,(R (R Z2964 u123 123) u125 125),Z4062⟩,⟨Z941,Z2114,Z3439,Z941⟩,⟨(R u90 Z1267 90),(R u109 Z2304 109),Z3724,(R u90 Z1267 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1277,(R u109 Z2313 109),Z3758⟩,⟨Z396,Z1503,(R Z2642 u123 123),Z3938⟩,⟨(R u15 Z621 15),(R u34 Z1814 34),Z2992,Z4068⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2134 34),Z3463,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1366 u31 31) u59 59),(R u109 Z2357 109),Z3823⟩,⟨(R u65 Z443 65),(R u90 Z1545 90),(R u117 Z2729 117),Z3960⟩,⟨(R Z694 u16 16),(R u34 Z1916 34),Z3111,(R Z4096 u56 56)⟩,⟨(R u117 Z1069 117),(R (R Z2196 u47 47) u59 59),Z3539,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1412,(R u127 (R u109 Z2411 109) 127),Z3872⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1666 1) 34),(R u117 Z2787 117),Z4023⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3222,(R Z4137 u56 56)⟩,⟨Z1161,Z2233,Z3614,Z1161⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1457 61),(R u117 Z2525 117),(R Z3914 u56 56)⟩,⟨(R Z564 u79 79),(R u39 Z1751 39),(R u61 Z2919 61),Z4047⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2058 u103 103),Z3328,Z4165⟩,⟨Z1228,Z2261,Z3683,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 (R u82 Z1322 82) 90),(R (R u109 Z2325 109) u125 125),Z3764⟩,⟨Z403,Z1515,Z2647,Z3944⟩,⟨Z650,(R u98 Z1836 98),(R u90 Z2998 90),(R Z4075 u56 56)⟩,⟨(R u18 Z971 18),(R u98 Z2148 98),Z3488,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1381,(R u109 Z2362 109),Z3849⟩,⟨(R u65 Z450 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u117 Z2736 117),Z3990⟩,⟨Z710,(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),Z4100⟩,⟨(R u18 Z1082 18),Z2214,Z3553,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1423 90),(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1692 65) 98),(R u127 Z2837 127),Z4031⟩,⟨Z817,Z2011,(R (R Z3226 u125 125) u128 128),Z4141⟩,⟨(R Z1180 u95 95),Z2241,Z3619,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1468 u31 31),(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨Z592,Z1781,(R u61 Z2931 61),Z4051⟩,⟨Z917,(R u109 Z2091 109),Z3339,Z917⟩,⟨(R (R Z1234 u84 84) u86 86),Z2267,Z3697,(R (R Z1234 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 (R u82 Z1329 82) 90),Z2329,Z3787⟩,⟨(R u1 Z411 1),Z1529,Z2679,Z3948⟩,⟨(R u109 Z654 109),(R u98 Z1841 98),(R u90 Z3007 90),Z4081⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3495,(R u18 Z983 18)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1393 u95 95) u123 123),Z2367,Z3861⟩,⟨Z498,Z1646,(R (R u117 Z2747 117) u125 125),Z4011⟩,⟨Z720,(R u98 Z1942 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4116⟩,⟨(R u18 Z1093 18),(R Z2222 u123 123),Z3575,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1430,Z2474,Z3901⟩,⟨Z547,(R u98 Z1730 98),(R u127 Z2850 127),Z4035⟩,⟨Z821,Z2026,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4151⟩,⟨Z1185,Z2252,Z3635,Z1185⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1490,(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨Z613,(R Z1794 u103 103),(R (R Z2959 u123 123) u125 125),Z4057⟩,⟨Z935,(R u109 Z2103 109),Z3395,Z935⟩,⟨(R u90 Z1262 90),Z2271,Z3719,(R u90 Z1262 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1341,Z2344,Z3794⟩,⟨(R u1 Z421 1),Z1536,(R (R Z2696 u84 84) u114 114),Z3955⟩,⟨Z671,(R u117 (R u109 Z1886 109) 117),(R (R Z3092 u59 59) u64 64),Z4089⟩,⟨(R Z1048 u53 53),Z2179,Z3517,(R Z1048 u53 53)⟩⟩,⟨⟨Z185,Z1401,Z2371,Z3866⟩,⟨(R u15 Z517 15),(R (R Z1656 u95 95) u128 128),(R (R u117 Z2752 117) u125 125),Z4018⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u98 Z1949 98),(R u61 Z3187 61),Z4122⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2228,Z3582,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1439,(R Z2485 u128 128),Z3907⟩,⟨(R Z559 u79 79),(R u98 Z1736 98),(R Z2909 u128 128),Z4041⟩,⟨(R Z826 u79 79),Z2054,Z3321,Z4157⟩,⟨Z1199,Z2256,Z3661,Z1199⟩⟩,⟨⟨Z387,(R (R Z1497 u95 95) u125 125),Z2621,Z3931⟩,⟨Z617,(R u34 Z1800 34),Z2965,Z4063⟩,⟨Z960,Z2117,Z3445,Z960⟩,⟨(R u90 Z1268 90),(R u109 Z2306 109),Z3726,(R u90 Z1268 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1280,(R u109 Z2315 109),Z3760⟩,⟨Z400,Z1504,Z2643,Z3939⟩,⟨(R u15 Z630 15),(R u98 Z1826 98),Z2994,Z4070⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 Z2135 34),Z3464,(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1367 u31 31) u59 59),(R u109 Z2358 109),Z3830⟩,⟨(R u65 Z446 65),Z1606,(R u117 Z2730 117),Z3983⟩,⟨(R Z695 u16 16),(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),Z4097⟩,⟨(R (R Z1070 u81 81) u86 86),Z2197,Z3540,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),Z1413,(R u127 Z2414 127),Z3874⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1668 1) 34),Z2793,Z4025⟩,⟨Z814,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3223,Z4138⟩,⟨Z1167,Z2235,Z3616,Z1167⟩⟩,⟨⟨Z329,(R u61 Z1465 61),(R (R Z2538 u81 81) u114 114),Z3915⟩,⟨Z565,(R u39 Z1763 39),Z2922,Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2059 u103 103),Z3333,Z4166⟩,⟨(R (R Z1229 u84 84) u86 86),Z2262,Z3684,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 (R u82 Z1323 82) 90),(R (R u109 Z2326 109) u125 125),Z3765⟩,⟨Z404,Z1516,(R Z2670 u56 56),Z3945⟩,⟨(R u109 Z651 109),(R u98 Z1837 98),(R u90 Z3001 90),Z4076⟩,⟨(R u18 Z972 18),(R u98 Z2151 98),Z3489,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1389 u95 95) u123 123),(R u109 Z2363 109),Z3854⟩,⟨(R u65 Z452 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u117 Z2738 117),Z3995⟩,⟨Z713,(R u98 Z1936 98),(R u63 (R u61 Z3125 61) 63),Z4101⟩,⟨(R u18 Z1087 18),(R Z2217 u123 123),Z3559,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u90 Z1424 90),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3896⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),(R u127 Z2841 127),Z4032⟩,⟨Z818,(R u39 Z2013 39),(R (R Z3227 u125 125) u128 128),(R Z4145 u56 56)⟩,⟨(R Z1181 u95 95),Z2242,Z3620,(R Z1181 u95 95)⟩⟩,⟨⟨Z353,Z1478,(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨Z598,Z1782,Z2932,Z4052⟩,⟨Z922,Z2093,Z3341,Z922⟩,⟨Z1235,Z2268,Z3703,Z1235⟩⟩⟩,⟨⟨⟨Z88,(R u90 (R u82 Z1331 82) 90),Z2341,Z3789⟩,⟨(R u1 Z414 1),Z1530,Z2681,Z3950⟩,⟨(R u109 Z663 109),Z1850,(R u90 Z3010 90),Z4082⟩,⟨(R u18 Z984 18),(R u98 Z2161 98),Z3496,(R u18 Z984 18)⟩⟩,⟨⟨Z172,Z1394,Z2368,Z3862⟩,⟨(R Z507 u66 66),Z1649,(R (R u117 Z2748 117) u125 125),Z4013⟩,⟨Z722,(R u98 Z1943 98),Z3177,Z4118⟩,⟨Z1129,Z2223,Z3577,Z1129⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1432 90),Z2476,Z3902⟩,⟨Z548,(R u98 Z1731 98),Z2898,Z4036⟩,⟨Z822,Z2051,Z3317,(R Z4154 u56 56)⟩,⟨Z1187,Z2253,Z3637,Z1187⟩⟩,⟨⟨Z380,(R Z1494 u95 95),(R (R Z2616 u55 55) u59 59),Z3926⟩,⟨Z614,(R Z1795 u103 103),(R (R Z2960 u123 123) u125 125),Z4059⟩,⟨Z937,Z2106,Z3397,Z937⟩,⟨(R u90 Z1264 90),Z2275,Z3721,(R u90 Z1264 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1349,Z2345,Z3799⟩,⟨(R u1 Z426 1),(R u90 Z1538 90),(R (R Z2697 u84 84) u114 114),(R Z3957 u56 56)⟩,⟨Z681,(R u117 (R u109 Z1898 109) 117),(R (R Z3093 u59 59) u64 64),Z4091⟩,⟨Z1063,(R (R Z2191 u47 47) u59 59),Z3521,Z1063⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1402,Z2374,Z3868⟩,⟨(R u15 Z518 15),(R (R Z1657 u95 95) u128 128),(R (R Z2776 u53 53) u56 56),Z4019⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1950 98),Z3196,Z4123⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2229,Z3591,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1447,(R Z2486 u128 128),Z3909⟩,⟨(R Z560 u79 79),(R u98 Z1739 98),(R Z2910 u128 128),Z4042⟩,⟨(R Z827 u79 79),Z2055,Z3324,(R Z4162 u56 56)⟩,⟨Z1216,Z2257,Z3665,Z1216⟩⟩,⟨⟨Z388,(R Z1498 u125 125),Z2624,Z3934⟩,⟨Z618,(R u34 Z1801 34),Z2966,Z4064⟩,⟨Z961,(R u34 Z2119 34),Z3452,Z961⟩,⟨(R u90 Z1271 90),(R u109 Z2307 109),Z3745,(R u90 Z1271 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 (R u82 Z1316 82) 90),(R u109 Z2317 109),Z3762⟩,⟨Z401,Z1510,(R Z2645 u123 123),Z3941⟩,⟨(R u15 Z632 15),(R u98 Z1827 98),(R u90 Z2995 90),Z4071⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2137 34),Z3465,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1370,(R u109 Z2359 109),Z3847⟩,⟨(R u65 Z447 65),Z1617,(R u117 Z2732 117),Z3985⟩,⟨Z701,(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128),Z4098⟩,⟨(R u18 Z1077 18),Z2198,Z3542,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1418 u26 26),(R u127 (R u109 Z2420 109) 127),Z3875⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2805 u86 86) u114 114),Z4028⟩,⟨Z815,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z4139⟩,⟨(R Z1177 u95 95),Z2236,Z3617,(R Z1177 u95 95)⟩⟩,⟨⟨Z332,(R u61 Z1466 61),(R u34 (R u18 Z2551 18) 34),Z3916⟩,⟨(R Z588 u16 16),(R u39 Z1764 39),(R u61 Z2929 61),Z4049⟩,⟨(R u18 Z890 18),Z2064,Z3335,Z4167⟩,⟨(R (R Z1230 u84 84) u86 86),Z2265,Z3686,(R (R Z1230 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 (R u82 Z1325 82) 90),(R (R u109 Z2327 109) u125 125),Z3771⟩,⟨Z405,(R Z1525 u26 26),(R Z2673 u56 56),Z3946⟩,⟨Z652,(R u98 Z1838 98),Z3003,Z4077⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),Z3491,(R u18 Z974 18)⟩⟩,⟨⟨Z139,(R (R Z1390 u95 95) u123 123),(R u109 Z2364 109),Z3858⟩,⟨Z486,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u117 Z2739 117),Z3999⟩,⟨Z718,(R u98 Z1937 98),(R u63 (R u61 Z3128 61) 63),Z4102⟩,⟨(R u18 Z1088 18),(R Z2219 u123 123),Z3561,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1426,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3898⟩,⟨Z542,(R u98 (R u65 Z1695 65) 98),(R u127 (R u117 Z2843 117) 127),Z4033⟩,⟨Z819,(R u39 Z2016 39),(R Z3228 u125 125),Z4147⟩,⟨Z1182,Z2247,Z3632,Z1182⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z1479,Z2594,Z3923⟩,⟨Z609,Z1792,Z2946,Z4054⟩,⟨Z926,(R u109 Z2096 109),Z3352,Z926⟩,⟨Z1248,Z2269,Z3706,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 (R u82 Z1332 82) 90),Z2342,Z3791⟩,⟨(R u1 Z417 1),(R u90 Z1532 90),Z2690,Z3952⟩,⟨(R u109 Z664 109),Z1852,Z3071,Z4085⟩,⟨(R u18 Z985 18),Z2170,Z3498,(R u18 Z985 18)⟩⟩,⟨⟨Z174,Z1399,Z2369,Z3863⟩,⟨Z512,(R (R Z1654 u95 95) u128 128),(R (R u117 Z2750 117) u125 125),Z4015⟩,⟨Z723,(R u98 Z1944 98),(R u61 Z3183 61),(R Z4120 u56 56)⟩,⟨(R (R Z1150 u7 7) u31 31),Z2224,Z3578,(R (R Z1150 u7 7) u31 31)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1433 90),(R Z2482 u128 128),Z3903⟩,⟨Z554,(R u98 Z1732 98),(R Z2906 u128 128),Z4037⟩,⟨Z823,Z2052,Z3318,Z4155⟩,⟨Z1190,Z2254,Z3639,Z1190⟩⟩,⟨⟨Z381,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3927⟩,⟨Z615,(R Z1798 u103 103),(R (R Z2961 u123 123) u125 125),(R Z4061 u56 56)⟩,⟨Z940,(R u109 Z2109 109),Z3434,Z940⟩,⟨(R u90 Z1265 90),(R u109 Z2303 109),Z3722,(R u90 Z1265 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1363 u31 31) u59 59),(R Z2354 u45 45),Z3800⟩,⟨(R u65 Z434 65),(R u90 Z1539 90),(R (R Z2699 u84 84) u114 114),Z3958⟩,⟨Z690,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),Z4092⟩,⟨(R u117 Z1064 117),(R (R Z2193 u47 47) u59 59),Z3524,(R u117 Z1064 117)⟩⟩,⟨⟨Z194,Z1403,Z2375,Z3870⟩,⟨(R u15 Z519 15),Z1659,(R u117 Z2781 117),Z4020⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z1955,(R Z3203 u64 64),Z4133⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2230,Z3602,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z288,(R u61 Z1454 61),Z2488,Z3910⟩,⟨(R Z561 u79 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2912,Z4044⟩,⟨(R u18 (R u1 Z833 1) 18),Z2056,Z3325,(R Z4163 u56 56)⟩,⟨Z1217,Z2258,Z3670,Z1217⟩⟩,⟨⟨Z391,(R (R Z1499 u95 95) u125 125),Z2633,(R Z3936 u56 56)⟩,⟨(R u15 Z619 15),(R u34 Z1810 34),(R Z2989 u26 26),Z4065⟩,⟨Z962,(R u34 Z2122 34),Z3460,Z962⟩,⟨Z1273,(R u109 Z2309 109),Z3747,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
