import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2519408 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 868419) (lf 548871) (lf 548871)) (lf 101167352135846) (lf 12765570287955625000986) (lf 3162395)) (node (node (lf 1761431) (lf 133057014022256) (lf 1761431) (lf 1761431)) (lf 139100905906333) (lf 63229100089443) (lf 3277139)) (node (lf 125356406571176) (lf 14631403723) (lf 110016824868412175078228012) (lf 3219847)) (node (lf 1360113478899417126) (lf 14832836821) (lf 2039929) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 3825541145) (lf 68725718605909) (lf 3309863)) (node (lf 1270064574820999178) (lf 11953940565911115726914) (lf 57731273252903) (lf 3375457)) (node (lf 126455515512999) (lf 1695823) (lf 7584194665) (lf 100065222246416)) (node (lf 7583703085) (lf 118761685827734) (lf 136904768684216) (lf 100067235512366))) (node (node (node (lf 13892722831) (lf 133055537627226) (lf 13892722831) (lf 13892722831)) (lf 33539064422427) (lf 139103053766813) (lf 3359035)) (node (lf 121508719730843) (lf 98530627489893313900199942) (lf 66527500755017) (lf 3342697)) (node (lf 1400875) (lf 6510206993) (lf 1666395641519685682) (lf 95667712540696)) (node (lf 133603213615283) (lf 66526963769369) (lf 139104060407996) (lf 12214362166))) (node (node (node (lf 10537345173) (lf 16108003440) (lf 10537345173) (lf 10537345173)) (lf 8389107771) (lf 6510338127) (lf 3227973)) (node (lf 2214797329) (lf 15638143177) (lf 59930565173291) (lf 3482023)) (node (lf 7315234859) (lf 133605361377491) (lf 68727597867093) (lf 10469269532)) (node (lf 16443154611) (lf 123709622395033) (lf 3195139) (lf 119859250413626)))) (node (node (node (node (lf 2617368583) (lf 16912449603) (lf 2617368583) (lf 2617368583)) (lf 1515577) (lf 121510733439131) (lf 3490077)) (node (node (lf 48930482233367) (lf 138554706460786) (lf 48930482233367) (lf 48930482233367)) (lf 4094042145) (lf 15436906723) (lf 3473751)) (node (lf 56628540153895) (lf 6241755211) (lf 139104127393965) (lf 3539325)) (node (lf 11745452199) (lf 16443416725) (lf 66527500640313) (lf 548899))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 101717107875993) (lf 68725987057741) (lf 3359023)) (node (lf 12550643867) (lf 1745101) (lf 1612345848116068390) (lf 3539297)) (node (lf 7046766631) (lf 52232104534031) (lf 13577380161132188991536) (lf 119856431841296)) (node (lf 132503030849709) (lf 66526426882133) (lf 68727329235005) (lf 117659421818926))) (node (node (node (lf 96766755192972) (lf 15369764960) (lf 96766755192972) (lf 96766755192972)) (lf 1414163272302936090) (lf 123709890863261) (lf 3522875)) (node (lf 990895282651873420) (lf 127008023109831) (lf 108807456308923179341512744) (lf 3457387)) (node (lf 32438747488267) (lf 6510157841) (lf 133605898215603) (lf 113259898847256)) (node (lf 16308986035) (lf 136903762043093) (lf 8658067577) (lf 123157516910646))) (node (node (node (lf 47830433718279) (lf 16644874360) (lf 47830433718279) (lf 47830433718279)) (lf 4094074909) (lf 1843297) (lf 3162439)) (node (lf 10625756950164750401552) (lf 1663051) (lf 1630362445917470762) (lf 3473779)) (node (lf 7315365933) (lf 1089990970954121427) (lf 112434676557187076642734132) (lf 10469531676)) (node (lf 16443220149) (lf 8265118743802991411352) (lf 3326211) (lf 126456320278586)))) (node (node (node (node (lf 4765048839) (lf 13825253454) (lf 4765048839) (lf 4765048839)) (lf 3825655849) (lf 120960977617050) (lf 3178789)) (node (lf 828746454143238280) (lf 1441222253529661472) (lf 860261) (lf 3211609)) (node (lf 56628540137479) (lf 630797) (lf 1974503) (lf 3441023)) (node (lf 3288719405) (lf 47834326425623) (lf 13872528070709319761976) (lf 15033172003))) (node (node (node (lf 25839664226315) (lf 136353804124246) (lf 25839664226315) (lf 25839664226315)) (lf 136901614182553) (lf 105181121517887267174711324) (lf 3522863)) (node (lf 1794203) (lf 1630279) (lf 15504007335) (lf 3359079)) (node (lf 11879653543) (lf 113813011087502) (lf 132506990739632) (lf 126453501706256)) (node (lf 32439284441139) (lf 53332287348761) (lf 14020102025498824769596) (lf 15369355310))) (node (node (node (lf 1269909) (lf 133055940280416) (lf 1269909) (lf 1269909)) (lf 103366643826858) (lf 9298167940976811344076) (lf 3408193)) (node (lf 1228942) (lf 598087) (lf 136904835915977) (lf 3244397)) (node (lf 90067113590792198824411146) (lf 63227757764691) (lf 1099011914909499570) (lf 10201374744)) (node (lf 3557187605) (lf 123709622509721) (lf 8658034801) (lf 12214681654))) (node (node (node (lf 1252047977019793414) (lf 131956831289446) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 8389107741) (lf 6510288929) (lf 3244363)) (node (lf 811043) (lf 58829979639883) (lf 68727060930667) (lf 3309941)) (node (lf 12685025453) (lf 7852433491) (lf 139104664576213) (lf 123155772080156)) (node (lf 30239992635415) (lf 9150593986187708924056) (lf 3514795) (lf 136351925076026)))) (node (node (node (node (lf 109962438312073) (lf 131955220676686) (lf 109962438312073) (lf 109962438312073)) (lf 66524279136297) (lf 53332555817045) (lf 3309861)) (node (lf 50029725442059) (lf 614467) (lf 1908965) (lf 3490139)) (node (lf 100617059377319) (lf 13758980237) (lf 1892527) (lf 83572547584016)) (node (lf 3288719377) (lf 12617996332616565440534) (lf 136905574121688) (lf 16107044899))) (node (node (node (lf 43433863536647) (lf 15369715802) (lf 43433863536647) (lf 43433863536647)) (lf 1116994424628641944) (lf 123709890977949) (lf 3408183)) (node (lf 33537319477275) (lf 56630687948871) (lf 1908841) (lf 3506535)) (node (lf 11879653513) (lf 6510207049) (lf 64329148424243) (lf 136349106503696)) (node (lf 11289920813158069854242) (lf 66526963769429) (lf 139104127525053) (lf 133052584837166))) (node (node (node (lf 1466523) (lf 15436914790) (lf 1466523) (lf 1466523)) (lf 1548349) (lf 9298154428528259072156) (lf 3522881)) (node (lf 53328528777241) (lf 860233) (lf 136904835670185) (lf 3375473)) (node (lf 1417261) (lf 12470512451469814947906) (lf 66528306159701) (lf 131951596797976)) (node (lf 7852204085) (lf 136904298930389) (lf 1056881) (lf 138550679928886))) (node (node (node (lf 12282175639) (lf 16107044970) (lf 12282175639) (lf 12282175639)) (lf 103916399599773) (lf 1843420) (lf 3440975)) (node (lf 1876137) (lf 99739700883462732043010058) (lf 68726792478765) (lf 3408249)) (node (lf 15906218125) (lf 7852499029) (lf 9298276040563618513076) (lf 10469851164)) (node (lf 1396146124410372118) (lf 51133398212635) (lf 3211535) (lf 14630469699))))) (node (node (node (node (node (lf 548875) (lf 16107044931) (lf 548875) (lf 548875)) (lf 101167352135830) (lf 12765570287955624935450) (lf 3244315)) (node (node (lf 14429905047) (lf 136355548954736) (lf 14429905047) (lf 14429905047)) (lf 851282596235411612) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 1368103) (lf 14631420107) (lf 110016824881924623227781164) (lf 3375485)) (node (lf 1360113478899417102) (lf 16443449557) (lf 66528306077785) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 123159664394326) (lf 5033385995) (lf 5033385995)) (lf 8120639529) (lf 68725718605853) (lf 3162411)) (node (lf 1286299) (lf 1679561) (lf 56631493189671) (lf 3408225)) (node (lf 1384489) (lf 5302214727) (lf 62129722695729) (lf 102264245534736)) (node (lf 3288670225) (lf 118211594469526) (lf 1121530463204868280) (lf 102266258800686))) (node (node (node (lf 13892968591) (lf 136354072559706) (lf 13892968591) (lf 13892968591)) (lf 32439015923739) (lf 139103322218709) (lf 3391803)) (node (lf 121508719730837) (lf 98531217785703672605851654) (lf 66527500754985) (lf 3359083)) (node (lf 32438747504683) (lf 7583948817) (lf 1666395090623021106) (lf 100065759117336)) (node (lf 12550856883) (lf 103972048106303450790821912) (lf 1139544861982818492) (lf 113261912113206))) (node (node (node (lf 954862087519273109) (lf 16241279077) (lf 954862087519273109) (lf 954862087519273109)) (lf 68723570860085) (lf 6376087639) (lf 3260741)) (node (lf 53328528744465) (lf 14564270217) (lf 59930564976683) (lf 3359091)) (node (lf 4094042157) (lf 14698602707) (lf 68727597867061) (lf 95667980976156)) (node (lf 12685090997) (lf 136904298930329) (lf 3227907) (lf 123157785346106)))) (node (node (node (node (lf 4764852231) (lf 117661569302606) (lf 4764852231) (lf 4764852231)) (lf 3825655861) (lf 121510733373595) (lf 3522845)) (node (node (lf 48932092846103) (lf 138555109113976) (lf 48932092846103) (lf 48932092846103)) (lf 3825606689) (lf 16242213091) (lf 3490135)) (node (lf 30239724199943) (lf 7315497035) (lf 1135039063399366860) (lf 3359103)) (node (lf 11745452175) (lf 1761367) (lf 13872528070710125199448) (lf 13825064995))) (node (node (node (lf 112711552868493) (lf 14362165334) (lf 112711552868493) (lf 112711552868493)) (lf 136901614297257) (lf 53332555702301) (lf 3408175)) (node (lf 14698127515) (lf 1876173) (lf 1612345298024710182) (lf 3162467)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 16175177961) (lf 123154966773776)) (node (lf 132503030833297) (lf 48934106603545) (lf 68726792364093) (lf 119858445107246))) (node (node (node (lf 96766755192968) (lf 126458870415456) (lf 96766755192968) (lf 96766755192968)) (lf 1414162721943142426) (lf 139103322218653) (lf 3277117)) (node (lf 10335993998) (lf 126457663258823) (lf 108807751456828358694338600) (lf 3506539)) (node (lf 58827831894059) (lf 7584096273) (lf 134156727894226) (lf 117657945423896)) (node (lf 1482805) (lf 119311441764505) (lf 8658067569) (lf 12214640694))) (node (node (node (lf 47832447000599) (lf 16912449637) (lf 47832447000599) (lf 47832447000599)) (lf 8389107765) (lf 6510321753) (lf 3211591)) (node (lf 319523) (lf 50033081294923) (lf 1630362445917274154) (lf 3506547)) (node (lf 11879686315) (lf 1744981) (lf 139104933028083) (lf 113260167282716)) (node (lf 1499191) (lf 9150593986187843240088) (lf 3350935) (lf 12483117114)))) (node (node (node (node (lf 92919001391241) (lf 15369617486) (lf 92919001391241) (lf 92919001391241)) (lf 3825655833) (lf 120960977551514) (lf 3195173)) (node (lf 972878684850667668) (lf 1441222253261226016) (lf 893029) (lf 3359067)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 1974479) (lf 3473791)) (node (lf 26941189365777) (lf 12617996333166656897094) (lf 136905641238745) (lf 1876003))) (node (node (node (lf 25839664226311) (lf 138552827412566) (lf 25839664226311) (lf 25839664226311)) (lf 833265998702641304) (lf 123709890978005) (lf 3162419)) (node (lf 14698373275) (lf 47834058006599) (lf 127008828350631) (lf 3408231)) (node (lf 12416524455) (lf 6510207053) (lf 1990771) (lf 9664544784)) (node (lf 63225610018867) (lf 66526426882121) (lf 14020102025498287898684) (lf 126455514972206))) (node (node (node (lf 1269911) (lf 136354475212896) (lf 1269911) (lf 1269911)) (lf 103366643826842) (lf 8265136760400524181660) (lf 3440961)) (node (lf 10335993998) (lf 5973286983) (lf 136904835915945) (lf 3309933)) (node (lf 90068884478223274941366282) (lf 63228026200147) (lf 133605831098546) (lf 15369175064)) (node (lf 7852171315) (lf 136903762043081) (lf 8658034785) (lf 131953610063926))) (node (node (node (lf 1253527) (lf 133056342933606) (lf 1253527) (lf 1253527)) (lf 95509714816837451367415836) (lf 106390194929471084095537184) (lf 3293515)) (node (lf 10773348927599370633250) (lf 50033081278475) (lf 62129722712141) (lf 3342709)) (node (lf 11879686285) (lf 6241853525) (lf 139104664576181) (lf 10469810204)) (node (lf 1396146674501828646) (lf 1794139) (lf 3547567) (lf 138550948364346)))) (node (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 66524279136281) (lf 53332555817037) (lf 3326245)) (node (lf 50031738724379) (lf 680003) (lf 1941733) (lf 3539291)) (node (lf 127005875314855) (lf 15906611405) (lf 1695919) (lf 85771570872336)) (node (lf 7583703087) (lf 119311441649815) (lf 136905574121656) (lf 16241279011))) (node (node (node (lf 9961448974183116652550) (lf 126458467762266) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1116994424494424216) (lf 139103053766869) (lf 3424567)) (node (lf 51129505521691) (lf 47834057990151) (lf 66528037642343) (lf 3211625)) (node (lf 12416524425) (lf 7583948873) (lf 63228563054643) (lf 138548129792016)) (node (lf 11289920815357093109794) (lf 53332287332377) (lf 139104597410012) (lf 136351119769646))) (node (node (node (lf 1728667) (lf 868453) (lf 1728667) (lf 1728667)) (lf 4094124085) (lf 9298167940976408625308) (lf 3547567)) (node (lf 2214830097) (lf 14564270279) (lf 8855486620552901755048) (lf 3408241)) (node (lf 3288703019) (lf 12470512453668838203458) (lf 66528306159669) (lf 133051108442136)) (node (lf 7852236853) (lf 123709622493337) (lf 1056865) (lf 12482797626))) (node (node (node (lf 14429659287) (lf 16241279082) (lf 14429659287) (lf 14429659287)) (lf 139100906021037) (lf 1843416) (lf 3457359)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 59930564993069) (lf 3424633)) (node (lf 1433647) (lf 14564368595) (lf 9150688575524852891828) (lf 131951865233436)) (node (lf 101717107957911) (lf 52232909840411) (lf 3293455) (lf 15033172035))))) (node (node (node (node (node (lf 1161964990027087878) (lf 16241279043) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 101167352037526) (lf 12765570287405265141786) (lf 3293467)) (node (node (lf 14429905047) (lf 138554572243056) (lf 14429905047) (lf 14429905047)) (lf 4094107697) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 30239724216359) (lf 1679437) (lf 139104396091597) (lf 3391869)) (node (lf 1360113478899384334) (lf 16443482325) (lf 66528306077753) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 8120639513) (lf 68725987057749) (lf 3244331)) (node (lf 12550643867) (lf 1745097) (lf 1612345848116297798) (lf 3490145)) (node (lf 3288670247) (lf 5302214671) (lf 7584194609) (lf 113259361976336)) (node (lf 7583703081) (lf 1777753) (lf 2072701) (lf 11677491246))) (node (node (node (lf 113261375783055) (lf 138553095848026) (lf 113261375783055) (lf 113261375783055)) (lf 1414163272303001642) (lf 123709890928797) (lf 3473723)) (node (lf 990878240020267148) (lf 118211393167559) (lf 66528037642313) (lf 3391851)) (node (lf 58827026571307) (lf 7584096333) (lf 134706483716307) (lf 102264782405656)) (node (lf 133603213631667) (lf 103972048137830297449857048) (lf 1056863) (lf 117659958689846))) (node (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 68723570860077) (lf 6376087631) (lf 3293509)) (node (lf 6509830169) (lf 15638012041) (lf 58830516477995) (lf 3391859)) (node (lf 3288702989) (lf 16309215443) (lf 112434528969722038816768052) (lf 100066027552796)) (node (lf 16443187381) (lf 136903761928345) (lf 3285391) (lf 12483076154)))) (node (node (node (node (lf 2617434119) (lf 119860592590926) (lf 2617434119) (lf 2617434119)) (lf 31339772813337) (lf 120960977617098) (lf 3178785)) (node (lf 119307280507017) (lf 1441222253529727024) (lf 1876069) (lf 3539287)) (node (lf 56628540203047) (lf 761933) (lf 1080994217999302828) (lf 3383707)) (node (lf 11745419407) (lf 48934106587207) (lf 13872528070710125199416) (lf 14362001443))) (node (node (node (lf 112161730035853) (lf 131955757547606) (lf 112161730035853) (lf 112161730035853)) (lf 136901614297241) (lf 68725987057693) (lf 3440943)) (node (lf 120409073885339) (lf 1876181) (lf 15638257891) (lf 3309923)) (node (lf 7046832169) (lf 13893198023) (lf 16175177905) (lf 9664503824)) (node (lf 132503030800529) (lf 53332287348809) (lf 14020102025498824900700) (lf 123156980039726))) (node (node (node (lf 96766755176584) (lf 15033253984) (lf 96766755176584) (lf 96766755176584)) (lf 103916399648923) (lf 139103053717661) (lf 3350935)) (node (lf 1261718) (lf 126458200129735) (lf 108807751488355205353373736) (lf 3539307)) (node (lf 58827026554891) (lf 1728595) (lf 134156727894194) (lf 119856968712216)) (node (lf 3825639475) (lf 123709622509769) (lf 8658067553) (lf 15369420854))) (node (node (node (lf 47832446984199) (lf 16913309820) (lf 47832446984199) (lf 47832446984199)) (lf 4094009373) (lf 53332555800609) (lf 3342663)) (node (lf 352291) (lf 58829174317131) (lf 1630361895557480490) (lf 3539315)) (node (lf 12684992683) (lf 5973385299) (lf 136905641320661) (lf 117658213859356)) (node (lf 31339772796967) (lf 9150562459341049888920) (lf 3449251) (lf 131953878499386)))) (node (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 8120639543) (lf 120410617757850) (lf 3227941)) (node (lf 972878684850667656) (lf 11806492700915523780640) (lf 958565) (lf 3391835)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 1974447) (lf 3506559)) (node (lf 3288719401) (lf 12617996333166656897046) (lf 136905641238713) (lf 15435874339))) (node (node (node (lf 43433863553039) (lf 123159932829786) (lf 43433863553039) (lf 43433863553039)) (lf 1116994424628740264) (lf 123709890977997) (lf 3277107)) (node (lf 14698373275) (lf 56630151028807) (lf 15503777959) (lf 3424615)) (node (lf 15637749927) (lf 7583948877) (lf 64329148555347) (lf 131951059927056)) (node (lf 63225878454323) (lf 48934106505241) (lf 139104664527069) (lf 11677810734))) (node (node (node (lf 1466519) (lf 138553498501216) (lf 1466519) (lf 1466519)) (lf 103366643761306) (lf 9298167940976811344028) (lf 3473729)) (node (lf 18143888220177) (lf 7047028807) (lf 136905372803273) (lf 3342701)) (node (lf 90068884532266470469812234) (lf 63228026216531) (lf 2007157) (lf 126454038577176)) (node (lf 4094107701) (lf 119311441666201) (lf 1056889) (lf 133053121708086))) (node (node (node (lf 12282175639) (lf 136354877866086) (lf 12282175639) (lf 12282175639)) (lf 103916399665309) (lf 15101296856) (lf 3342667)) (node (lf 1417385) (lf 58829174300683) (lf 62129722712109) (lf 3252619)) (node (lf 15906250925) (lf 7852466261) (lf 139104933028053) (lf 15369207836)) (node (lf 1396146674501828630) (lf 51133398278219) (lf 3383707) (lf 13825065027)))) (node (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 3825639449) (lf 68725987057755) (lf 3162407)) (node (lf 50031738707979) (lf 811075) (lf 2007269) (lf 3244381)) (node (lf 127005875364007) (lf 14832738445) (lf 131956832059566) (lf 9663963152)) (node (lf 62125695688721) (lf 118761685926086) (lf 136905573990584) (lf 16643981347))) (node (node (node (lf 9961593089371192508422) (lf 14630600794) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1531963) (lf 139103053766861) (lf 3473719)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 62129454243913) (lf 3228009)) (node (lf 15637881001) (lf 5302198289) (lf 1666395641519816786) (lf 85772107743256)) (node (lf 102816619602099) (lf 66526963769417) (lf 139104597409980) (lf 138550143057966))) (node (node (node (lf 1728691) (lf 1876074) (lf 1728691) (lf 1728691)) (lf 4094124077) (lf 6510338139) (lf 3178821)) (node (lf 53328528777233) (lf 15638012103) (lf 9150634525732254580904) (lf 3441009)) (node (lf 4094009387) (lf 133605092925651) (lf 68727329415253) (lf 136349643374616)) (node (lf 12416622771) (lf 136903762026649) (lf 3162371) (lf 113262180548666))) (node (node (node (lf 118209782161559) (lf 16643981418) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021021) (lf 15101296856) (lf 3490127)) (node (lf 1876141) (lf 120410416455883) (lf 68727060930637) (lf 3449251)) (node (lf 26941189349415) (lf 14832804051) (lf 9298262528114529304756) (lf 133051376877596)) (node (lf 101717107859607) (lf 50033349713947) (lf 3162391) (lf 1876035))))) (node (node (node (node (node (lf 1543626759) (lf 16643981379) (lf 1543626759) (lf 1543626759)) (lf 100617260679318) (lf 121510733439179) (lf 3375389)) (node (node (lf 1253401) (lf 136355683172466) (lf 1253401) (lf 1253401)) (lf 4094107681) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 56628003282983) (lf 630859) (lf 139104396091565) (lf 3416479)) (node (lf 1360112928808026126) (lf 14832803989) (lf 66528305946681) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 15369683030) (lf 95118293082253) (lf 95118293082253)) (lf 136901614297269) (lf 53332555767837) (lf 3309867)) (node (lf 14698127515) (lf 1876169) (lf 1612345848116297766) (lf 3514795)) (node (lf 3825541159) (lf 43435743043599) (lf 7584161841) (lf 117657408552976)) (node (lf 7583703057) (lf 53332287348821) (lf 68727329366109) (lf 113261375242286))) (node (node (node (lf 79724123619464) (lf 15033213024) (lf 79724123619464) (lf 79724123619464)) (lf 1414163272303001626) (lf 139103322218701) (lf 3506491)) (node (lf 990895282651873428) (lf 127008023060679) (lf 66528037642281) (lf 3441003)) (node (lf 58827831877675) (lf 7584096329) (lf 134706483585203) (lf 10201096216)) (node (lf 16308953267) (lf 123709622509781) (lf 25636634718) (lf 119858981978166))) (node (node (node (lf 30238247673863) (lf 16643981413) (lf 30238247673863) (lf 30238247673863)) (lf 68723570860061) (lf 6376054863) (lf 3342661)) (node (lf 6509830161) (lf 1044953874296258696) (lf 1630362445917470794) (lf 3424627)) (node (lf 7315267629) (lf 16309248211) (lf 112434676543674628493180980) (lf 102265050841116)) (node (lf 12685058197) (lf 9150593986187843240136) (lf 3293443) (lf 15369453626)))) (node (node (node (node (lf 4764917767) (lf 123159127523406) (lf 4764917767) (lf 4764917767)) (lf 66524279136309) (lf 990912328639266970) (lf 3244321)) (node (lf 119309428007049) (lf 1441222253529727008) (lf 827491) (lf 3178841)) (node (lf 56628003266567) (lf 893005) (lf 1135037413527748780) (lf 3408255)) (node (lf 1450033) (lf 48934106587159) (lf 13872528070710125068344) (lf 14630469667))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 136901614280857) (lf 68725718491165) (lf 3457327)) (node (lf 1532059) (lf 125358554317000) (lf 15504007367) (lf 3342691)) (node (lf 7046897705) (lf 13893197967) (lf 16175145137) (lf 15369109520)) (node (lf 1466419) (lf 66526963769431) (lf 14020102025498824900668) (lf 11677769774))) (node (node (node (lf 1237141) (lf 131956428636256) (lf 1237141) (lf 1237141)) (lf 846779546229620890) (lf 139103053652125) (lf 3375425)) (node (lf 1261710) (lf 1646665) (lf 136905372803303) (lf 3178861)) (node (lf 58827831861259) (lf 50033618231379) (lf 134156727763122) (lf 123155503644696)) (node (lf 4094074931) (lf 136904298930391) (lf 1056893) (lf 126456051843126))) (node (node (node (lf 1252030384833748998) (lf 15435907174) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 8389107757) (lf 6510321697) (lf 3162443)) (node (lf 417827) (lf 58829979623499) (lf 1941613) (lf 3277173)) (node (lf 15906218155) (lf 6241820755) (lf 136905641320629) (lf 119857237147676)) (node (lf 31339772796951) (lf 9150593986187843141784) (lf 3482023) (lf 133053390143546)))) (node (node (node (node (lf 109962438246537) (lf 13825294414) (lf 109962438246537) (lf 109962438246537)) (lf 31339772715033) (lf 1810525) (lf 3260709)) (node (lf 1269787) (lf 581699) (lf 1876195) (lf 3473755)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 1892559) (lf 3539327)) (node (lf 62125695688745) (lf 12617996333166656798742) (lf 136905641107641) (lf 868387))) (node (node (node (lf 43433863536651) (lf 14630559834) (lf 43433863536651) (lf 43433863536651)) (lf 1116994424628740248) (lf 139103322218715) (lf 3359031)) (node (lf 1286173) (lf 56630687899719) (lf 1044962122311188646) (lf 3457383)) (node (lf 12416589993) (lf 5302231057) (lf 64329148555315) (lf 133050571571216)) (node (lf 63225878470707) (lf 66526426882073) (lf 139104664395965) (lf 131953073193006))) (node (node (node (lf 1728663) (lf 15435874405) (lf 1728663) (lf 1728663)) (lf 102816283967642) (lf 9298167940976811278492) (lf 3506497)) (node (lf 2214830105) (lf 729161) (lf 136905372803241) (lf 3285391)) (node (lf 11678351531) (lf 12470404365078758056002) (lf 68727597867123) (lf 10201415704)) (node (lf 3825639445) (lf 136903762043033) (lf 8657969249) (lf 136351656640566))) (node (node (node (lf 14429659287) (lf 138553901154406) (lf 14429659287) (lf 14429659287)) (lf 139100906021045) (lf 15101296856) (lf 3408207)) (node (lf 1482921) (lf 58829979607051) (lf 68726792478797) (lf 3375481)) (node (lf 15906349229) (lf 5973385237) (lf 139104933028021) (lf 126454307012636)) (node (lf 1396146674501730326) (lf 51133398278171) (lf 3162383) (lf 14362001475)))) (node (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 8120639541) (lf 53332555816989) (lf 3211559)) (node (lf 1270046982634954762) (lf 598083) (lf 1892455) (lf 3318163)) (node (lf 100067236446375) (lf 1062970472097464460) (lf 1974385) (lf 95667175669776)) (node (lf 3288702993) (lf 118761685926038) (lf 1121530463204868280) (lf 16912449571))) (node (node (node (lf 11745239183) (lf 131956025983066) (lf 11745239183) (lf 11745239183)) (lf 33539064487979) (lf 121510733389981) (lf 3522871)) (node (lf 85837127663781805736280076) (lf 56630687883271) (lf 62129454243881) (lf 3309929)) (node (lf 15637749897) (lf 7584096335) (lf 1666395641519816754) (lf 10200834072)) (node (lf 133602945179827) (lf 53332287234073) (lf 139104597278908) (lf 102266795671606))) (node (node (node (lf 945853788618670228) (lf 16107044965) (lf 945853788618670228) (lf 945853788618670228)) (lf 4094124061) (lf 6510338135) (lf 3195205)) (node (lf 6509830173) (lf 13490512009) (lf 59930565173323) (lf 3457393)) (node (lf 3020251149) (lf 133605361361107) (lf 68727329415221) (lf 138548666662936)) (node (lf 12685058227) (lf 136904298930377) (lf 3187075) (lf 117660227125306))) (node (node (node (lf 1499287) (lf 16912449642) (lf 1499287) (lf 1499287)) (lf 139100905971869) (lf 1859683) (lf 3162451)) (node (lf 1876149) (lf 13826097355) (lf 68727060930605) (lf 3187075)) (node (lf 25841409253391) (lf 16443416787) (lf 9298276040562678857908) (lf 136349911810076)) (node (lf 828762948696850582) (lf 12765570287955625001034) (lf 3293463) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7a446c3610739 0x2072447c1a70336 0x220c4298891867e 0xa5c14e84a49127) (w 0x80c2a3839e912b 0x3ac07884a6912f 0x1ac638686b09133 0x214a44dc6fd0c59)) (q (w 0x1d5244ec84b0976 0x1c34327489f8782 0x213c1e087589143 0x17cc32c48a39106) (w 0x21d444f884a8cb3 0x229604b8252913f 0x194c453c6fd0df5 0x1bec37e86dc9153))) (q (q (w 0x1bee1ea82ae8dbb 0x162a455c70d0c51 0x1c2c2e348ad8976 0x1c3438548af8bea) (w 0x22ce2e386a11163 0x190245ac6b10ded 0x1a7c30c48b78e1a 0xa8445cc0f30cca)) (q (w 0x22f62f786b69177 0x4cc10148bf8956 0x22c645886f69183 0x231645688c38b8e) (w 0x80a314c8a10c51 0x1bd436848c78412 0x602280c5010c2a 0x66c14948c9821a)))) (q (q (q (w 0x20fc20f877a9197 0x233e38a85c6919b 0x81a468c25f0ef5 0x117c41048d38206) (w 0x118c41a48d588ba 0x60a46ac8d51046 0x1bfc31948d78296 0x3cc0dc86110c67)) (q (w 0x236604280d28373 0xa3246dc21503e5 0x7942bf48dd84c2 0x60431488dc91bf) (w 0x131c29448e18336 0x1b742944197832e 0x172427884bb0b22 0x238e12c88a48dbb))) (q (q (w 0x23960b6816f0b79 0x11e2473c8b70c9d 0x15ac2a748e9886e 0x23b61f0847a91d7) (w 0x23be38287070d45 0x1662478c3e308f5 0x1ec06848f389aa 0x23de03d80cc91eb)) (q (w 0x1ec3e248f98f52 0x33a47dc0cd00f2 0x10c3e148fd8086 0x17d438148ff8f42) (w 0x1a9635386a49203 0x1b8433d49038cae 0x24161f185a28cf7 0x18ea33ec6a70cf9))))) (q (q (q (q (w 0x1c1c32849078bda 0x242e14889098e0a 0x1a84486c70d0d25 0x17c62f88646921f) (w 0x1a62488c7070c85 0x176c3f145f18be2 0x24562e788549227 0x235248bc5db1069)) (q (w 0x2434381491991ee 0x211423188329237 0x1c4638885c6923b 0xabc48fc44708f1) (w 0x248623d83e107b6 0x248e2238443055d 0x249621e82fd0825 0x20321e5c3cb0df5))) (q (q (w 0x208237dc7ab0086 0x2482493c46508ce 0x18ba494c463104e 0x19540c2892b8bde) (w 0x127414185bc925b 0x24be07e80ff0936 0x24c623084671045 0x24ce3e284630f8d)) (q (w 0x24d641384631071 0x119423380b11041 0x24e63868636926f 0x193a49dc8a90b1d) (w 0x91a49ec1f71272 0x12742dd493f835e 0x1bf434349418936 0x250e37087128d0f)))) (q (q (q (w 0x614317c5c70c5e 0x18c62f98630928b 0x19e2346c68d030a 0x85441846798d0e) (w 0x47410349478f8a 0x252e21e82ae9293 0x1f243e283af0fad 0x253e3838704929b)) (q (w 0x25463e4821510a5 0x18d24a9c04301a5 0x179630b81bb0bca 0xa8231ac8270201) (w 0x12742de49558cba 0x21b408049578936 0x3cc2f5861a92b3 0xa840eb88b88bd7))) (q (q (w 0x186e03980cc83af 0x15ac2ce48b9815e 0x257624e854c92b7 0x240c148495f892e) (w 0x25861b1839e9207 0x1532280c50101e5 0x24b414849638ad6 0x259e05880cc92cb)) (q (w 0x1a144b4c7070d29 0x1354491847492d7 0x1754418496d8b42 0x25c62b5859892df) (w 0x20a24b9c92308f1 0x214a4bac82d099e 0x18ea4bbc5db0baa 0xd5441d489b9136)))))) (q (q (q (q (q (w 0x1e024bdc87312f3 0x1c2a4bec26104be 0x1c2e2e382911142 0x97c3bb497f84e2) (w 0x97c3f749818fd2 0x9c43de49838efa 0x12ec25449858ec6 0x2626240884c930f)) (q (w 0x262e24b849d0a95 0x166a38ac6a70e29 0x80a4c6c499093a 0x264603a898f8386) (w 0x1eea4c9c5ef0dbd 0x1b0a4cac7a9075e 0x190412449978e1a 0x52c12446418bea))) (q (q (w 0x8da4cdc2671333 0xa4a11bc23901ee 0x24b414942398332 0x1b9a4cec5c50332) (w 0x1c34371499f8dfa 0xa3c45086c28e1b 0x4344ce87288d87 0x117440686fb0082)) (q (w 0xa3a37dc02f08c2 0x20ea450c5b11212 0x1c0a4cec7c7021a 0x240437149a1932e) (w 0x240605180cc8dc7 0x143a4d1c6f70b21 0x78c12949a58936 0x253c37c49a783ba)))) (q (q (q (w 0x26a62c685ad0df3 0x26ae14788e7048d 0x26b640784651069 0x18444d7c6ff0bb9) (w 0x5344d8c0f3000a 0x10439149b3828a 0xf042c749b58fba 0x26e638386e4936f)) (q (w 0x1aca4ddc14b030d 0x5a4dec6e50e0e 0x85443e49bf85c6 0x60c31482909383) (w 0x40c0d781fe9387 0x177c2ee8004938b 0x177e05380ce8bbb 0x16ba36dc94f0db5))) (q (q (w 0x24ac0c049c78aaa 0x272e383862a9393 0xdf422d46438c86 0x84c10a875c88b7) (w 0x239e4738248939b 0x273e3f8814b0f75 0x10424e8c2150f41 0x118440649d38166)) (q (w 0x61a4d6c9ad08ba 0x17cc32449d5821a 0x19262ab85b08be7 0x12aa4dbc21b136d) (w 0x17bc31e49d7821a 0x203c22f880a93b3 0x277610a829293b7 0x268a4efc34b1031))))) (q (q (q (q (w 0x17bc32a49a38976 0x27862aa85ba8cab 0x26ae2e2825f1355 0x16fa32ac6550dbd) (w 0x26aa36fc55504b2 0x10ec4a549ab836e 0x276a4a5c40d0877 0x15c06649319262)) (q (w 0x2c44f1c41513b7 0x279e1c1857a93cb 0x2782372c9cb0dc9 0x16fa4e5c53d09de) (w 0xb1421d49e18aaa 0x1b2637086c893d3 0x16ea370c4ed0c8a 0x1ada4f5c5c103d2))) (q (q (w 0x7a42bd49d993b2 0x91a4f6c5c10b76 0x52c27549ef836e 0x1b1638386c493e3) (w 0x13bc2e049f38c72 0x1b9c37e86c693eb 0x27de29e84e70dcf 0x7ca4fcc5f30489)) (q (w 0x11743f149fb821a 0x27f605880af0fc2 0x27fe425845d1075 0x19fa500c3850b81) (w 0x280e32e867f8dfe 0x19ba502c5550b1d 0xbe432e866f8dfe 0x155c40f4a078542)))) (q (q (q (w 0x282e21b84749413 0x28363db81990e69 0x2832507c17b0336 0x13c42d94a0d911e) (w 0x284e03f80cc9423 0x48235ac6fd0d69 0x10d415746fd9182 0x28561c082ae9183)) (q (w 0x60425384e10a51 0xf1c1e682ae942f 0x7dc44d81809433 0x286e1ef82ae9137) (w 0x1b6e2d986db0a51 0x8ea50ec1af040d 0x22d42534a1f81ea 0x16840f2857c916b))) (q (q (w 0x77c141457d8b32 0x288621988c083bf 0x332511c05b0199 0x289e1038a2580b2) (w 0x155c514c3b70b1d 0x28b650c847a9457 0x4dc1194a2f886a 0x272e4e584e69463)) (q (w 0x1682519c5550b31 0x285a51ac2090972 0x17bc36c862d0d6e 0x18ec31e85f50bda) (w 0x86c25d81f70c6e 0x136a2f6c10d0b8a 0x17be2cc859d027a 0xcc231bc6c909d5))))))) (q (q (q (q (q (q (w 0x4cc090463b8082 0x28de37e8206942f 0x1fc51cc0cd00b2 0x28f61e7847a9477) (w 0x28fe40984651071 0x17d62fa87030b65 0xa8400289af0cb9 0x26be28c84888cbb)) (q (w 0x15fa520c1b11361 0x210a521c5b703d2 0x15f2522c81d08ca 0x1f0a523c599093a) (w 0x1d32524c7c708ca 0x1532525c74908ca 0xd0c41f4a4d88fe 0x7141034a4f8e52))) (q (q (w 0x2034231880a94a3 0x14342dd4927924e 0x342529c2af0706 0x119c4094a5580a6) (w 0x71412b4a57904e 0x296e0c7853094b3 0x16ea52ec3df08f5 0x288423c4a5f8706)) (q (w 0x1c9c233872494c3 0x1e9c23387a894c7 0x20b4233881894cb 0x1f7c23187e094cf) (w 0x208404d876c94d3 0x298c0cc8a6494d7 0x1e9a531ca0d0a26 0x283428987250332)))) (q (q (q (w 0x20a4231883a94db 0x1ea423187aa94df 0x1d2c231874c94e3 0x1e84109874094e7) (w 0x13c421185b294eb 0x118c41f4a778b8a 0x125c2444a79905a 0x240e48184728913)) (q (w 0x115622a82a908ad 0x16fa22bc3850a95 0x4f42ce4a7b886e 0x16fc3de413d8b32) (w 0x17962f280f294fb 0x29fe20a83150821 0x163a540c1c50aa5 0x155c458c5c71162))) (q (q (w 0x2a1645984729507 0xffc543c9690e1d 0x173420e8a898b8e 0xbcc32e4a8b88ba) (w 0xf3c1cf4a8d85d6 0x2a4617f840c951f 0x2a4e2e78271051d 0x24ee2ea893b051d)) (q (w 0x150a287c31b0a1d 0x1a4a54ac4ed0486 0x139a2fac3ff0bea 0xb7c00c469389e2) (w 0x2a5e1a7865c85bf 0xf6e1f083db055d 0x163a50dc3d91435 0x94254cc473050e))))) (q (q (q (q (w 0x13254dc1e103d2 0x6cc45d4a9d8032 0xb241d14a9f86a2 0x2a8e20e84029543) (w 0xebc2ab8a990b61 0x14f435386ea9533 0x10406846eb8d32 0x2a9e1a5871e954b)) (q (w 0x1532554c1a50a51 0x131c5544aab838a 0x2ab619f87ac9553 0xa82557c33f0f6d) (w 0x11ca558c6670672 0x4c40904ab38782 0x171c38a868a956b 0x2ade38785c68e2b))) (q (q (w 0x1d8a55cc42d1509 0x107420f87bd04fa 0x29f620e8a7d1577 0x2af63a080650125) (w 0x2afe3828707156d 0x10745424ac18b5a 0x29f620b8a7c9587 0x1c1638287070e1d)) (q (w 0x1d02333c6670541 0x250c35b4ac58126 0x1edc25d84a50b8e 0x250e03e87408d6f) (w 0x1a2a484c9090b65 0x1c142d9468b8d4e 0x17cc38b47058b8e 0x2b262e3824b158f)))) (q (q (q (w 0x1e9a565c6591525 0x196c31f4acd867e 0x171c0fa87170c7f 0x2b46035821b159f) (w 0x2a12569c2670ec5 0x8b42ce4ad581ca 0x2b66133824695af 0xe7256dc2510f45)) (q (w 0x2b7e1d28add8596 0x1eb2570c3cf08e9 0x4841004ae388f2 0x80407b812095cb) (w 0x2ba625d84a495cf 0x1532575c0570405 0xa82576c56f037e 0x133c2cc46618cc2))) (q (q (w 0x2bc62b585ba95df 0x80a566cacd0f6d 0x248c5784af38b2e 0x172c2eb87bd0f5a) (w 0xe9423d4af58f62 0x2be620b847895ef 0x16c209ac13509b5 0x2ab43db4afb8aaa)) (q (w 0x129257fc7a715fb 0x105c23e4b018a42 0x199633282a09607 0x15fa582c47f0a95) (w 0x2c1e2a5855303c2 0xa3a389c7130b8d 0x1332584c22501ae 0x4a625284ab0252)))))) (q (q (q (q (q (w 0xf041cf80770e81 0x28c3b14077874a 0x23e61c580df11f2 0x1672501ca030541) (w 0x1a9c34c4b0b87ba 0x2b1e56385c68d33 0x1eca586c8c50f6d 0x2c343d946b78d6e)) (q (w 0x2c3e23d87ac961b 0x91a588c3c715b9 0x8944a14ac7958e 0x110c2dd494393a2) (w 0x2c562dd87bc9627 0x91258bc417083a 0x25c2004b19835e 0x171c54384009637))) (q (q (w 0x11e41c0847a950f 0x2c7e49185ba963b 0x288a590c2c90739 0x25c0664a2380ae) (w 0x1c1c34a84011647 0xe4a34ac5c70e1e 0x2c343dd47078e2a 0x2c9610982928e1f)) (q (w 0x1eea593c2490f45 0x15ea57acaf50ba2 0x12742bc457b893a 0x237e24e88de8af3) (w 0x14322bfc49d0afd 0x126426d450d8936 0x142e24d850a89b7 0x279a26ec49909b9)))) (q (q (q (w 0xe1452149e7893a 0x54e0768152870b 0x1322456c5d11159 0x12542b344c98922) (w 0xbee14c82fa8acf 0x55217cc29905f1 0x1244265415581da 0x133624884cc8997)) (q (w 0x15922b4c4950ad1 0x3bc0dd4565892a 0x44e07581128377 0xd6a281c4930a05) (w 0xa6c1ab435b8536 0xd6614d835886af 0x45a0a8c0ed02a1 0x3ac08a411781d6))) (q (q (w 0xb0e14b82c2822b 0x1212160c2970581 0x3c4241448581e2 0x121e07884868907) (w 0x2a8a4dbc5d3136d 0x17440cb4a4388ba 0x6e607781b8832f 0x26ca470c5d911c1)) (q (w 0xa6454649b381da 0x240e2ed8902951b 0x2a5a551c45d1585 0x26344b64a978536) (w 0x25fe2e7897e92db 0x1254fc29b153d 0x17a400245e78bce 0x17862f080048bd3))))) (q (q (q (q (w 0x3ca002c5e30009 0x184c07945e38c22 0x184e30a80f28c23 0x3ca30ac61701e5) (w 0x197c15040f38c32 0xa8633182a08c2f 0x18222e3c7170b8d 0x196c30546098d4e)) (q (w 0x186637f86aa8c17 0x17da32dc6ff0cd1 0x1bfc2fe45f78dfe 0x180637f86008bfb) (w 0x188a30ec6ff0c39 0x1c042f046238dfe 0x184638086108bc3 0x1af230bc7010c2d))) (q (q (w 0x1bd4002465f8dea 0x184e37a8612800b 0x1852330c6f50cc1 0x1b5c15046158dae) (w 0x17ee34f85fa8543 0x18122ffc69f0bfd 0x1a7c33946058d3e 0x19a634f86828cc7)) (q (w 0x19922f3c69f0bcd 0x19342f446658d3e 0x121614e84848bd3 0x121a241c29d0905) (w 0x123c2424487853a 0x120e2478482890b 0x122a243c48f090d 0x125c4d7448b892e)))) (q (q (q (w 0xe1624e83848c9b 0x2a8a339c5cf11b9 0x3bc54f46838b9a 0xecc1d486648d3f) (w 0x1ec458e82ae8767 0x1aae04d8ad88d4f 0x14a42d782850b19 0x22bc4c9894f0dee)) (q (w 0x11e235ec713156e 0x1bd63b186d78892 0x1bfe55b89110d56 0x1ef2380c4890a95) (w 0x97c1474717923e 0x122402e854c91bb 0x25a455b49af8e02 0x2a261788a88953f))) (q (q (w 0x152a551c5cf0f79 0xb5c45d4a239446 0x1ec448f8b069587 0x2b6635382a90912) (w 0x2ca626084c31175 0x3cc17b84f909cd 0x128c15b8665152e 0xd3c093820d0222)) (q (w 0xe5456781f9072e 0x18fc0e287a100d6 0x171c3d186c50d16 0x1d0437f8ab7119e) (w 0xf3c1f187a914e2 0x154c0d7847b074a 0x12243c187a50f5e 0x1eac35383050f66)))))))) (q (q (q (q (q (q (q (w 0x2b642b587bd0f6a 0x2ad410044a3935e 0x112456985b08dff 0x3ec0ab4ab5882e) (w 0x248c1c2857f04a2 0x2b4e50b8206870b 0x55a56cc057146d 0x95c595c25302da)) (q (w 0x193a597c05b165b 0x1ec41c24b31915e 0x16c44718400870b 0x22bc55b870312d2) (w 0x151c15483849667 0x1a9c4d784a308f2 0x22bc1b28a70870b 0x248c3de8ab50e06))) (q (q (w 0xe143d184790f62 0x26bc25185550d4e 0x1ac56c87a0870b 0x1d04467868b072a) (w 0xf3c1f187a914e2 0x151c23d83a5070a 0xe164d784a3069a 0x1a9c3dd85c90e2d)) (q (w 0x128c2b58aa28947 0x11e21c2c9af070a 0xe1435384a3886a 0x151e33c832a870b) (w 0x154a22bc37d08ad 0x1eea33cc54d06fe 0x15c42b687bd0b92 0x2a8e04b80ce8e2f)))) (q (q (q (w 0x145c3d34ab5805e 0x1a4c3648712966b 0x143259bc7b50f6e 0x2c4c59cc5bf02ee) (w 0x26864d086929627 0x17aa59dc0a504a5 0x246c2014b3d84de 0x99c211809b0b66)) (q (w 0x2d062b68aee967f 0x2d0e15d82b30cb9 0x265c5a2c47f09cd 0x16cc1a68703160e) (w 0x105c22489850bea 0x13c42d282a90f62 0x2d2623f8552968f 0x29625a5c5e90d5d))) (q (q (w 0x13ac53a80970282 0x24344cb8a930806 0x16cc38487030cb2 0xf8c3a0827101ae) (w 0x2cfc3d18423168e 0x1a9c23c87b509e2 0x1ed417887b708f6 0xa4a37ac6a70dea)) (q (w 0x1bd459a4a759662 0x4ac0dc46f5870a 0xa4c4548590968f 0x1bd428883849153) (w 0x2d361a6854e8deb 0x247c3534b4f835e 0x1bd637a8b518f7a 0x2d260d7834d1691))))) (q (q (q (q (w 0x29325a9c1471175 0x13c43824a4d835e 0x100a382c7b50f6e 0x1fc1014a9f953e) (w 0x6bc4634b55838e 0x2d5e27887b6918f 0x1a9c37a84a30f55 0x2d6601282f88deb)) (q (w 0x1d8a5adc32309cd 0x2cac52c4b5d814e 0xd941d14b2b838a 0x1eac2328b3496bf) (w 0x2d8e28b8a6496c3 0xd845b2c0b114fd 0x1a9c37a8b6116c6 0x2d043dd46f5870a))) (q (q (w 0x1ef42e585c90f6e 0x2bd25a0c3810886 0x1c5c3db8b130a16 0x1bd43d882af1682) (w 0x142e1c28511070a 0xc6c57a85110f6d 0x11e437a850b070a 0x142e4a785b0870b)) (q (w 0x100237ac659051d 0xbc42fa47179236 0x1a6435c45f589e2 0xbc415c84a507fe) (w 0x2bd6598828e8d73 0x99c04d87170b61 0x142e2858ab68e2f 0xa5638486590529)))) (q (q (q (w 0x16c435585390801 0x2cc629c85b08e13 0x2ccc4dc81af0a81 0x9f42df4b33956e) (w 0x250c1128ac49683 0x1ac1ca4ac58412 0x2d8e33286be96c3 0x13225b3c5e90d81)) (q (w 0x120a5b4c6110d76 0x1b243444b4b9696 0xae4240839309ce 0x10425b5c35505e2) (w 0x1c5a5b6c39f00a6 0x19406847178846 0x13fc27e88ba96df 0x2dce03280cc96e3))) (q (q (w 0x98449d4b75812e 0x2ce42dd4b77844a 0x2de62ba85ba9673 0x8245bdc5550b39) (w 0x108c04d870896fb 0x9c44858a768e13 0x15542ab8b149217 0x2b6602e8ad894ef)) (q (w 0x16c258ac1e90af5 0x1bac1ff4b7f930a 0x1c5c59987a28dd7 0x11243b184170aae) (w 0x1d041128a828e2f 0x1c5c1aa87a907a2 0x1ee43538479074a 0x170238bc7bb070a)))))) (q (q (q (q (q (w 0x2d4258ac5bb162a 0x1c5e23d87ab0e2e 0x1c7c0148303063d 0x105c20f87630682) (w 0xc0e28287ab0f4e 0x33c599c02f0655 0x25c28887b30572 0x1eac17883030806)) (q (w 0x233c33e8ab712d2 0xe4a181c7a70f6a 0xd343328485056e 0x178c2a580f30c32) (w 0x139c0a3847f043e 0x29f427787a309d6 0x1e943d7841b162e 0x13225a8c7b90f06))) (q (q (w 0x152c35d8489093e 0xb64199834d0c2e 0xdac2b88b5107fe 0x162c0978303055e) (w 0x1a1c45389690d8a 0xbc43888ab71162 0x1e943d787b10f6a 0x147c3dc87ab0f4e)) (q (w 0xe4a181c7a90f76 0x11fc2a5834d1686 0x1e8c27584e7029e 0xde458b8a7d09de) (w 0x1e0c3d287af0836 0x140a5a8c2f10aaa 0x2e0627684e702c2 0x152c330847f0da2)))) (q (q (q (w 0xd341a783390666 0x25a43628b5107fe 0xbc43888ab70d0e 0x155428f87a50f5e) (w 0x1e9c3d483030f6a 0xc0e3dc87bd0f56 0x2c5c4a1889713a1 0x2d1244bc2090a0a)) (q (w 0xd7458b854b09de 0x1ec444b82af0ae2 0xd344a1839e912f 0x25a4362889707fe) (w 0x225e1788ab71162 0x240a5a2c7b10201 0x280c1ac4b5181be 0x1ed444b87b886b3))) (q (q (w 0x144438048978f76 0x1414157835d0e03 0xffa5c1c7b1162e 0x2b743da834d05e2) (w 0x14445c2cab712d2 0x15543d38b83170f 0x1e9c5668303112e 0x225e3dc87bd0f56)) (q (w 0x2aee20b8abb0b81 0x13ac20280210bd1 0xaec20d866705e2 0x1b141c983ff0566) (w 0x1c4455b868712d2 0xabc3da836b05e2 0x1ebc3d884ef0a0a 0xe525c1c7830f4a))))) (q (q (q (q (w 0x1a1c1048225157a 0x29dc1c487111162 0x14cc20b8b17162a 0x1e9c3dd83551706) (w 0xc8c1ff4abd8f5a 0x2adc34389690726 0x2b3455e8b838e22 0x1e9c3d687a906aa)) (q (w 0x2b361fa853c957b 0x29dc1c48ac51161 0x1eca1c4cb17162a 0x139c2408a778a22) (w 0xe22562c2f109de 0xe2620b87bb0a66 0xe245c4cac50f69 0xcfc3db8ab70d8a))) (q (q (w 0xe2655e87a70f5a 0x162c264c12f0991 0x120429a8abd9162 0x1b445c08711114e) (w 0xd4c30b86610d76 0x2adc36282f11512 0xce419987b51703 0xcfc5c5c7a50f5e)) (q (w 0x1e9c3d683890f76 0xd545c143898f7a 0x1eb41c48896971b 0x1ec1cf43898f56) (w 0x113422782ae912f 0x25c01780ca889b 0x2e461a68896971f 0x2e1c3db4b939512)))) (q (q (q (w 0x1eac23587a7067e 0xe263d68389132a 0x2b125c3c5eb0da9 0x2b163da8ab70d8a) (w 0x297a5c5c51f1715 0x2e2c3d64a5f8702 0x139a5c5c3a50f76 0xbc455b86c5160a)) (q (w 0x1ed4157857106f6 0x2c163d884ef0a0a 0xe8c06582b11665 0x2a24201834d012e) (w 0x19f403d87b505e2 0x2cce55b88cf12d2 0xf9a5cac1ab1689 0x2c1452f83f11666))) (q (q (w 0x1ef43d38b8b0f72 0x2c163d5838915fe 0x2b14599ca5f1629 0x1b0c2734ac58a66) (w 0x1d0423f80e5044a 0xc0c3d883cb0a96 0x15c41bd85bf04b2 0x14143da82af05e2)) (q (w 0x1e9c3dd87b109de 0x1ef43dc83a50f56 0x80c0a38b188607 0x162c260866501e6) (w 0x8244e8821f1286 0x1c4445885f3114e 0x48c3d987b50b8e 0x9641408b450a22))))))) (q (q (q (q (q (q (w 0x1e8c2aa857307ce 0x2aec58b8a5f0b82 0x1d8c56287b90606 0x105c20d8419083e) (w 0xe241d28aff160a 0x1eb43c187a50f5e 0x1ef43d587a70f76 0xa3c07287408607)) (q (w 0x10145ba83948713 0xce41998b808d87 0x2b16072828e93a3 0x1d0257fc4f10b59) (w 0xd341ce48f991f2 0xe8402b839c960b 0x1ed25c0c2c71633 0x26541e087411726))) (q (q (w 0x3ca5c5c7bb074a 0x16c40ea812f09f2 0x2a0c332858b0b5a 0x2a244e883530aae) (w 0x2e2c19c83330f6a 0x1c4455b88a7129e 0x1eec3c187a50f5e 0x39447c49d1867e)) (q (w 0x2e4e23589d091f3 0xa9452f837f15b9 0x2e2428889ed0b76 0x1ef429983210f62) (w 0x2e2615c8a7693db 0x1ea41aa8b978726 0x2adc34586c513da 0x274420e8417119e)))) (q (q (q (w 0x27465c9833f0f6e 0xa4a4f6c07b0741 0x9bc0794b93831e 0x23e647c8a849733) (w 0x1c1954b9b9716 0x12125cec2bb072e 0x2e7e19584ed0572 0x2e742ee801b0042)) (q (w 0xccc33289550d5a 0x1b1433e84030672 0x2adc467868712d2 0xd3c3da82f10e22) (w 0x1ebc5cd87a91706 0x2e2c4e887830f4a 0x159a5cdc46b1717 0x152a5d0c59103b2))) (q (q (w 0x1444557435d86ba 0xd762b8835c9747 0xa3a5d0cba10b15 0x1964458856703b6) (w 0x5404a4ba58b8e 0x250c112874107aa 0x1c7c5d280158412 0xa84377834108de)) (q (w 0x12241ae82af059e 0x1e943d787b10a0a 0x1ef420c841b0f72 0x5438f43d5883a) (w 0x11a43dd80e70606 0x5452d8290802b 0x1554458858b0972 0xf542e08b1704b2))))) (q (q (q (q (w 0x171c3888659114e 0x1eec1908aaf1746 0x10743de841707e6 0x565cd89d11716) (w 0xc0e19f8a770f6d 0xf5627784eb0f69 0x170455d8259164d 0xce454b801d07aa)) (q (w 0xfd41fb8b9d0656 0x1a1c362867d0726 0x1c4455b88cf0be6 0x1ea418182b90b8e) (w 0x105c3c187af002a 0x2e2c20e87bd0836 0x15cc2a640159736 0xc842828a9087ab))) (q (q (w 0x1ebc19c82a087ef 0x19945cc45738f4a 0x16bc09784c103aa 0xd6c2ab8a830b16) (w 0x1ef421485730d02 0x1e943d784ef07ee 0x229c20b87ab0f06 0xdbc1a68ab7129e)) (q (w 0xae438886870726 0x2c541548a9087ef 0x2e7408984aa9287 0x1ed41748481042a) (w 0xe4c1a687bb081a 0x187c3d482b9132a 0x162c09784c10c2e 0x250c3de85571506)))) (q (q (q (w 0x15cc340835b0a66 0xd341b783f7061a 0x1ad4453867d0726 0xae438888cf0d0e) (w 0x1eec19087a50f5e 0x1ea420b80150f56 0x88c07943f7932a 0xa4c0e5826d0ae7)) (q (w 0x63c0d68b450522 0xe4a136c7830f5e 0x29c065435b86b6 0x2c9e19c866493a3) (w 0x2af638888a71579 0x2746032802f13a1 0x250c2dd837f1629 0x185c35d8abc86ff))) (q (q (w 0xfde1fb8a769287 0x9b2501ca0306b5 0x29c208426d8356 0x162c264858e957b) (w 0x2e2e4ed84108993 0x10c6330869d0861 0xe5434ec34d0a95 0xfde1fb8aae9733)) (q (w 0x120a5cdc3570a79 0x59c1484ba58d5a 0x87c079826f0b5e 0x19943c187af08de) (w 0x155c2c584c30982 0x19643d287af1506 0x253c38888a70b8e 0x2e9e2128429156e)))))) (q (q (q (q (q (w 0x1d8c20b83611579 0x2e9c4a14ba9885a 0x1e943d78339067e 0x1ee42ab84250852) (w 0x543d587bb1752 0x2c4209494387ee 0x120427382e9174f 0x13bc3da85110f66)) (q (w 0x1b1420b832106fe 0x1eac4a187bd156e 0x2eae5578533002a 0x2a44282826d0a61) (w 0x19943788ba10972 0x105c3d287af0862 0x2d72136c7bd0f56 0x1edc38f826d084e))) (q (q (w 0xcfc199834108de 0x10443dd83210672 0x1eac3dc8361082e 0x196445389431756) (w 0x541fb85c70e22 0xfde15883a084db 0xc26189830909cd 0x2db2136c46b04d9)) (q (w 0x197c368431386c2 0x2a441a68b968cbf 0x2a643de837f0a0a 0x1a1c453894f0d4a) (w 0xc843888ab7119e 0x1ea400a87ab0f76 0x14cc136833f0f6e 0x1b4606f876286ff)))) (q (q (q (w 0x2a643de89438882 0x2a14453894f0d4a 0xdfc3888ab7119e 0x1ea400a87ab0f76) (w 0x17ac360437f84da 0x22c414385b09533 0x280a5aecab7129e 0xc0c15c8b5d0ac2)) (q (w 0x543dd87a50f5e 0x1a1c542837f0f52 0x9b419983390e22 0xcac174840c86ff) (w 0xd3406f876313a2 0xc0c15c8393072e 0x19f43888687150a 0xdfc3de8943119e))) (q (q (w 0x543d587a9150a 0xb1c1ce430384da 0xc0c13688f886ff 0xc0e477847284db) (w 0x6bc56748ef8b62 0x1eac1b180769287 0x543dd826d132a 0x1de2ab8afe802b)) (q (w 0x55a136c5550a99 0x94a4e8c25704f6 0x2b9a57fc54f0b6e 0x2d42573c57f11be) (w 0x72412b4b5184be 0x2db6327829296bb 0x2b8a5cbc0590405 0x25c49f4ae3802a))))) (q (q (q (q (w 0x1c2a5d5c4110a9e 0x13bc2984bad84c2 0x105c21c8b7e975f 0x1eec3dc855715c6) (w 0x253c3de80150f5a 0x2be45444b7f956e 0x1ed45bf87ab06aa 0x1ee43d480150f5a)) (q (w 0x2ec615c839296ff 0x2c1c5d9c34d0725 0x14443d984890572 0xa943d487b1074a) (w 0xe14388868708f6 0x2ed600a87ad16fe 0x2c22597c05d165d 0xe5a584c763130a))) (q (q (w 0x2c243a04bb78572 0x19643dd847b07c2 0x10e45bf83850b8e 0x2c2600a87ad15c6) (w 0x178c59b86190909 0x16cc3da826f05e2 0x131c2b1856116e2 0x8942c888b10976)) (q (w 0x1ebc1d283e10e82 0x1ef43dd87830f4a 0x2adc4a78711114e 0xe1416785330f6e) (w 0x1eb423d80150f5a 0x2b8c20b8bb5002a 0x2c2658487ab16fe 0x2dc411181a50519)))) (q (q (q (w 0x16cc2d885630ac2 0x2ed61e6847a96ff 0xd342a047178e2e 0x2b8c21a87169773) (w 0x543d68b090d4e 0x543d68b09176a 0x2c26174841295c7 0xea45ddc2bb1519)) (q (w 0x33403283950732 0x25a420083ff012e 0xd543888ab70d0e 0xb3c3dd87830f5e) (w 0xea45da87a88753 0x105c49184370f56 0x1eb457187b108f2 0x104a1d4c7b9002a))) (q (q (w 0x2ef6548805b05fe 0x1ecc5dbc065176d 0x100c04b8511019a 0x1c4455b868712d2) (w 0xe943d487b505e2 0x1eac20b847b0e2e 0x543d68479086e 0x54587471795c6)) (q (w 0xcd404c8a96961f 0xbc45448b9d0806 0xe941e687a90f6a 0x1a1c4b4867b161e) (w 0x1ebc3888ab70e26 0x1d8c20b82cf0f06 0x11e421b87ab0896 0x543d683a9070a))))))))) (q (q (q (q (q (q (q (q (w 0x5638b87b715c6 0x9b204cc1c50401 0x9ec5a2426d88fe 0x22c436f828e8753) (w 0x1c5e2f586f28dbf 0x1d8c571c34d1579 0x2a14343842d0726 0x54a587c2b90e22)) (q (w 0x3320a9c6130c4a 0x2f063d48bbf8102 0xba45e1c5a709cd 0x29c33f84131736) (w 0x11ac3b18955161e 0x1e943d7842d084a 0x1c444cf84810f56 0xccc19c8ab70d8a))) (q (q (w 0x2f160538b8a961f 0x2a4c5becb7d0b61 0x2adc4a787bd130a 0x2f143b185c70cb2) (w 0x1eac5878a85074a 0x2e8c3d980150f7a 0x2043d44b0f8f6a 0x1afc06681290572)) (q (w 0x1e943d784250cca 0x2f1e199833f0672 0x1cc3d483b10e81 0x2f1c54280cd0102) (w 0x1ad43de80150b02 0x2c3c3dc4bc78e22 0x2f143b14b0f8f5a 0x33a5e4c0df178b)))) (q (q (q (w 0x2f245874bcb805e 0x16ea587c7ad0f56 0xba44e54bc98a0a 0x2c42088413069a) (w 0x1c4455b899f0d8a 0x1edc28887b30902 0x1eac3dc87b5067e 0x2f1a4e5c7ad161e)) (q (w 0x2edc0664b0f8162 0x37c3b180a71782 0x1a1c5878bb788e2 0x2e8c3d984810e22) (w 0xe942ce4b0f8f6a 0x2a145e6c209178f 0x2e4c2984bcf851e 0x16642d085b50412))) (q (q (w 0x2f4610482929727 0xe943db84d51725 0x5420b8a85067e 0x1a1c5db85c70cb2) (w 0x10ec5d187b30e22 0x1ee43d889cb161e 0xaba4e5c7ab0f5a 0xaba1e4c3d30792)) (q (w 0x2d12587c3e507ba 0x9841474b9383c6 0x2f56130829097a7 0xae41918bc31735) (w 0x7f408f4bc38252 0x47e1d084b70266 0x7f62bb82270b35 0x16fa25bc505155d))))) (q (q (q (q (w 0x9525ebc57704ee 0x272a5ecc25100b2 0x188c0a84bdb88f6 0x267c29e4bdd8bc6) (w 0x2f862408bdf8e22 0x286a5f1c34d14fd 0x1eac3d88be58946 0x272e4e5801517b6)) (q (w 0x16825edc1c3040d 0x4dc2d04be78456 0xa9415486a697d3 0x2fb64918ae097d7) (w 0xad401084f70cb9 0x129427684e7057a 0x2abc26787b30902 0x1a6435a86c51486))) (q (q (w 0x233c3888ab706a6 0x1e0c3d287af1512 0x1ed417887b9002a 0x2fbe25c89cb083a) (w 0x2b72557c4cf155d 0x13c43db8bf18a22 0x166415285550b5a 0xd5438187a90afa)) (q (w 0x1ec454488af069a 0x1ed43dc80150642 0x1ef45f789cb083a 0xa045a24bef8f5a) (w 0x2abc00a4bf384fe 0x53c2f44aaf8f5a 0x106455d86670f46 0x1e0c3d287af0836)))) (q (q (q (w 0x2fd627384ef09da 0x1ea45fa8b051511 0xac415c82bd056a 0x2abc3d98481094a) (w 0x1c4455b86b50d8a 0x272c3da82f10f72 0x2c1625c8bef0f5a 0x6dc3d0822d0711)) (q (w 0x1554104853f047e 0x2aec3d185990b42 0x120427384ed09de 0x267c3628ba30f66) (w 0x22bc3888ab70c9e 0x272c3da82f10f72 0x2c1400a8bef0f5a 0x2aee5d187ac8713))) (q (q (w 0x6bc12182570f45 0x5042cc85550a7e 0x1b1420184ed012e 0x1c4455b8699133e) (w 0x2aec3d98481119e 0x1ee400a8b050712 0xe264e587b505e2 0x2c0c54485350b59)) (q (w 0x1ee44578b370e06 0x13c41c489cb05e2 0x15f426787b50f6e 0xe245f580150f62) (w 0x2c643d445358f7a 0x291a2bec2b10572 0x1ad42be84a50972 0x14d43d984810e22)))))) (q (q (q (q (q (w 0x2fac00a87b50f72 0x2c0c54445358712 0x272c1c487b906aa 0x2e045f64b038f6a) (w 0x14d43d88b030f52 0x140a1c4c0150712 0x14840b081290cbe 0x139c27682d9061e)) (q (w 0x2adc35a86c5094a 0x1ecc240857d0e22 0xbc429a85a50712 0x542c087af0f6a) (w 0x1a0a1c4c7b91396 0x1ea41eb874101ca 0x9844814535971a 0x5420e85348afb))) (q (q (w 0x272c3d68389074a 0x39423945358f72 0x240e1aa8bb08cbf 0x22bc350865f0f59) (w 0x1ea432fc3d70e82 0x1ecc467868b1206 0x1ee44e583a51576 0x2fd2581c0150712)) (q (w 0x120417882bd056a 0xce40048bf4960b 0x2c0c582832b0956 0xbc424085350f7a) (w 0x19f435a86c50f6a 0x1ecc4678711156e 0x1ee44e587ad1576 0x1c5638a89028a6b)))) (q (q (q (w 0x233c34586990d85 0x1ea41aa87b505e2 0xe241d28535079e 0xe2600a87b91396) (w 0x2c5a29acaf30a99 0x5dc2df44b7896e 0x272e0b585308d87 0x1e8c20181c51149)) (q (w 0x1a8412c8261121a 0xec407284731142 0x1554104822d0e82 0x541c485990b42) (w 0x2fcc36848a5883a 0xc6c18b840c8da3 0x2c0e21e8af095e7 0x2c161b08af30791))) (q (q (w 0xc8416e8ba315b9 0x7141294b17873a 0x290c04b8bc0971b 0x1ed417888cf0d32) (w 0x2e7a5d1c7ad0716 0x1994010801b0d5a 0x290c19c8333152e 0x1a2c34c86c5173a)) (q (w 0xbc44678ab70cfa 0x1ea45c1834f0f6a 0x1e943d7841d1746 0x1eb41c485330f06) (w 0x2ea456a4b83874a 0x1eb400a83d70e82 0xe245c187ab074a 0xae45d9854a973b))))) (q (q (q (q (w 0x2a125cfc7b30912 0x233c34587ad176e 0x2e8c2128a029747 0x29dc15c83390666) (w 0x233c345833f0f6e 0x2e0c3d58b9d0f52 0x14cc3d287af0f7a 0x280e1d287ad0712)) (q (w 0x152c1a684b71511 0x1ec41e48abb0912 0x280c00a856b0f5a 0x2e7a25bc7b50712) (w 0x1a2c25b87a91576 0x542b583a5119e 0x2c0a25bc3891406 0x1c1a53bc3c9160a))) (q (q (w 0x122415c854b069a 0x29dc3d48abb0f66 0x280c2b584b70f56 0x541c487b1074a) (w 0x7ec56787a0896f 0x2bf426a8b848e0f 0x107425b80150642 0x1ef455d87a90f5a)) (q (w 0x1c7c09b8b949407 0x2ab43db83410a62 0x15542b785ad09de 0x280c55dc5990b42) (w 0x541c488af0e06 0x1eb43de841d096e 0x6c004865c9407 0xcac1a783390666)))) (q (q (q (w 0x10741788a891486 0xae446786990cfa 0xae425487b515fb 0x2abc38887b30d6a) (w 0x1e0c3d287af0972 0x166400a4aaf8f5a 0x6bc0f94b03896e 0x1ecc2448afd0aa6)) (q (w 0x229410487a10a22 0x13c41a687b70b42 0x16b43da82f11512 0x1c0c4838b030aaa) (w 0x1e943d788af0e22 0x12dc00a83890f06 0x280c55787ad083a 0xd8458b48a58f7a))) (q (q (w 0x154c0d787069407 0x13c43db85110912 0x155410485ad0f6a 0x19450185990b42) (w 0x1eb400a8361073e 0x22943d587bd096e 0x1c1e45787030712 0x17ac1358471051d)) (q (w 0x1d0411687a10212 0xec418281590cce 0xabc5a283ad074e 0xd341af81dd0726) (w 0x16742a5854d0412 0x1e0c3d287af0f62 0x1ef425b87ad002a 0xae41c488a50f56))))))) (q (q (q (q (q (q (w 0x14bc01580489407 0xcac1a0802f0e3e 0x16b41578b4509be 0x280c2aa856d0ade) (w 0x122415c84a50952 0x133c26b84d50f66 0x12e43da833f0f6e 0x1eb41c480150f62)) (q (w 0x22bc381864f0f7a 0x1ad4467868b0cfa 0x2aec38387a90e22 0x541c488af0e06) (w 0xae3de84b70f5a 0xa843408b8906b5 0x2ab43db833908d6 0x109421483130f52))) (q (q (w 0x233c015868b082e 0x1eb429987a50f5e 0x12dc45287ab0f7a 0x141c2de402b8712) (w 0xea60f183a88627 0x1ed4244869d1511 0x166455687b7099e 0xac1c484b70ad6)) (q (w 0x14145784707802a 0xd7c21d88a5855e 0xd7c38387aa86bf 0x133c26a84890a96) (w 0x16643d88aad0f6e 0xe2425b802b0ad6 0x5dc5c94707802a 0x1c1c20b8af10b7e)))) (q (q (q (w 0xac2b5813d0b3a 0xae00a8389096e 0xac25bca5d0709 0x2b9200ac0150712) (w 0x99c384402b838a 0x1c1e02080ce8713 0x2dd42004709812e 0x233c3458699072a)) (q (w 0x2ab63d48a0386aa 0x104557c08101a1 0x1a0c55dc0e30e3e 0x2ab41d283d70e82) (w 0x2bf61d280150f4e 0x1c7c581c0a70e0d 0x2c1606c80e30ec6 0x13a42ae8025140d))) (q (q (w 0xd1459b8b178b5a 0x1edc24084f1068e 0x1b1428b85130f66 0x2bf44578ab70e06) (w 0x543d387a50f5e 0x1eb43de87b50f72 0x2ab41d2865e95fb 0x2e9a32fc3a50f72)) (q (w 0x10ec1578aad85fa 0x2a121eec3e507ba 0xe9400a87a7160a 0x197c3d583dd0e82) (w 0x1eb400a87a70f62 0x20448043dd95fa 0x197e09288ba87cb 0xc1c0ae855d0abe))))) (q (q (q (q (w 0x13a42d68529068e 0x12042788b37094e 0x1ed43d987b70e0a 0x1ad436285170a26) (w 0x1c4455b86d90e06 0x1e0c3d287af115e 0x12e43dc80150f4e 0x2d5c3da4afd8f7a)) (q (w 0x22bc38185ad0a26 0x15543de80150f4e 0x17ba57ecafd0b32 0xa4a582c2a50aea) (w 0xf0c55d85278a4e 0xd4c30b869111f2 0x15542d0853d0412 0x17bc25c84bd060a))) (q (q (w 0xac416284a5055e 0x1edc2408b051632 0x145c28987b50f66 0x1c4432786b5133e) (w 0x1e943d787b1115e 0x1ee42c080150f4e 0xf743d68afd0716 0x255433782fa858b)) (q (w 0x12e415f84a485f7 0x14f42aa85990bba 0x74c2b445ef8902 0x255255dc53d0a86) (w 0x1ed43d982ef0bde 0xffc20080230a2e 0xe9c34c86b5133e 0x280c4678711075a)))) (q (q (q (w 0x1e9c3c187a50f5e 0x1ea43dc8355002a 0xb161ee87ad058a 0x2d822f7c0151669) (w 0x6942f54a038762 0x2cdc2788b1695fb 0x1c0c00a87a50f5e 0x1ed455b86c5115e)) (q (w 0xd8c1ce4b178f6e 0x1ad43d484a50562 0x27a42064b358e22 0xba429e834d073a) (w 0x14842cc84e70aaa 0x2c5c3de8b350972 0x144c3db8345068e 0x1c4455b899f0d8a))) (q (q (w 0x1ec43d487b50902 0x1ee43d580150f4e 0x10ec5bc82ae93d3 0x9643688290966b) (w 0x13bc32785bd0a4a 0x2c5e1838b16968b 0x1ecc2408b37068e 0x2a9a5abc7b70f6a)) (q (w 0x543d383310082 0x22bc5a24aa78562 0x1e84084869e968b 0x14f429f81af0402) (w 0x13645a285550b2a 0x139c15784f309ea 0x40c55382e905fa 0x12e425284a7056e)))))) (q (q (q (q (q (w 0x543d387af0f62 0x1c444cf86b50902 0x1a7e3dc8ab70d8a 0x824457864f0a4d) (w 0x1104252876301be 0x1c4435a8ba7154e 0x53c3688ada8ec7 0xafc1c685dd150a)) (q (w 0x2c040a087830f4a 0x13cc167813b12aa 0x139c27682af05ce 0x1d8c17482fd065a) (w 0x14f429f8351035e 0x1a7c2cc85a10aaa 0x1edc5ab87bd160a 0x1e943d787b10a26))) (q (q (w 0x1c444cf86b50902 0x27a43da8ab70d8a 0x543d387ab0f66 0x1eb416285ef0f72) (w 0x15542d1413b87ba 0xe4c00782c2858b 0x19ac16042e7872a 0x156425386170022)) (q (w 0x2c3425d8347068a 0x1e943d787b70d6e 0x1c4435a87b3002a 0x120400a87a70a26) (w 0xcb61c587bb0f66 0x120435b82b113d9 0x1d041d287b90f66 0x1e9c19685130782)))) (q (q (q (w 0xcb63dc87bb002a 0x13d4294815b09d1 0x129c332812701e6 0xd142ac855b0b22) (w 0x1edc58684bb068e 0x12043c187a50f5e 0x1ad445786f70db2 0x1ecc55b86c50e22)) (q (w 0xcb44ca8513071b 0x1ed43dd80150f4e 0x185c335432d8f72 0x1eb42f7832c87bb) (w 0xa94229413b8276 0x168e0d08afc865b 0x1a7e2618109094d 0x159235bc1cd0371))) (q (q (w 0x288a368c6650de2 0x1c0c2d687638aaa 0x13c428b8489115e 0x543d387bd0f6a) (w 0x152a4f4c7b70276 0x28524f6c48906ca 0x17bc4d74aa7862a 0x4ec3dd89e90ad6)) (q (w 0x15543458b9893d3 0x1045b78b0d119e 0x1ea4244834b0e3e 0x1e9c4f485ef11f2) (w 0x1edc09d87ad002a 0x1c5e38b85648e3f 0x23e60ed83750da1 0x2b6e1b28083073d))))) (q (q (q (q (w 0x23e62d988f90b59 0xf043a08365112d 0x27a41d28581132a 0x4ee09d87ad0e3e) (w 0xf9a38fc365073d 0x80a1f3c2a30552 0x144c09d49e980f2 0x164209dc0150f4e)) (q (w 0x13442cc48c39186 0x2c0633286f095fb 0x13b2582c2d90949 0xd9c55e4b45829e) (w 0x105c2168bc4957b 0x1ef409d841d0f56 0x14c5504b578f5a 0x442524b6180b6))) (q (q (w 0x139c5fa8521094e 0x12041c68abb07ea 0x26e436287b30b4a 0x1bc438886b5156e) (w 0x1ebc3db83470cca 0x1eb420d84190f4a 0x144c5ab87b50276 0x1e9c3d587b90bde)) (q (w 0x11ac3d64b79802a 0x2de45c2c13b1707 0x1014384888e96f3 0x233c32786990522) (w 0x1c2600a87a7115e 0xa42447c6f70b15 0x141458a4b8984b2 0x8c42d04b158552)))) (q (q (q (w 0x2e242e0423189a6 0xba427384ef0a4a 0x120420b834d081a 0x2e4e5808aba9713) (w 0xd1c5c4853d06f2 0x1b144dc8309071a 0x12044578ab70c9e 0x1ebc28987b50f6e)) (q (w 0x169409d87ad0f4a 0x543d38b7916ae 0x2e0c3dc85ef0f66 0x15ac387438d8276) (w 0x87c2f5470f8aaa 0x24441fc824696f3 0xd340d78ab70e12 0x152c2a682590f46))) (q (q (w 0xe3420b85bf14fa 0x12243d6813b16ae 0x2e1438743f98f6e 0x1432384c38d16ae) (w 0x1c241fc4a7d8552 0x543d385170a26 0x149c2c843f98f56 0x1c4445788a70c9e)) (q (w 0x122402c85528a4f 0x105c1b084110a2e 0x1e9c1fc838d0276 0x5dc1414709802a) (w 0x16fc5f9822f0752 0x2bc409e859d0e82 0xe944ca83b10ad6 0x2b1c3d143a98f52)))))))) (q (q (q (q (q (q (q (w 0x14344928097049a 0x153412c8177035e 0x543d385bb0b7e 0xea424485130e1e) (w 0xe341fc87090bde 0x1eb400a87a716ae 0x4ec237813b082e 0xd541ca413b8f5a)) (q (w 0xea605180ca871b 0x2c321fcc3550725 0x155c49d45ef8aae 0x1e8e0e482528e13) (w 0x9224cac8af1345 0x157432e49a38be2 0x14f41ca800f056e 0xf3c3d4835507f2))) (q (q (w 0x1e0c3d287af074a 0x1574168865e856f 0x129c29481db02ba 0x12e438285ad094a) (w 0xadc23a8a47082e 0x264c17b82ef09d2 0x1ad44cf86c5129e 0x2adc3898b370d16)) (q (w 0x1ee424088cf0e22 0x2fac3c187a50f5e 0x13c428b87b30276 0x1e9c28987b70f6a) (w 0x4ec25b87bd002a 0x2b3459b42b78f56 0x1edc240855700ee 0x1c444cf87ab0a26)))) (q (q (q (w 0xadc3dd8ab7129e 0x1e9c3da85170f66 0x2c32177c7bd002a 0x122428983a50ec6) (w 0x1eec00a87a70a2e 0x11ec17787b9056e 0x10d45d342b78276 0x17bc3dd42ef9436)) (q (w 0x4ec3d883a505de 0x120459b82e9056e 0x1ed428b87b30f72 0x543d385130f7a) (w 0x1a9c1678b16896f 0x12dc23a8417086a 0x4ec3dc8481166e 0x144c3da85170f66))) (q (q (w 0xfcc3de80150f4e 0xd9c58344b7856e 0x12245f587b107be 0xadc00a87a70a2e) (w 0x11ec09d84b7070a 0xf7c4b942b78276 0x4ec15b87b1096f 0x1ec44b982b68abb)) (q (w 0x6bc10045ef8276 0x86c2a187a10403 0xf843d4874106aa 0x40c10485ef079a) (w 0x120425d84a70b22 0x1ecc35a899f114e 0x1eec28b87110f6a 0x543d387b70aba))))) (q (q (q (q (w 0xe943d587b90276 0x157600a87a70a26 0x11ea2f7c5b50b31 0x288a2aec13b0aba) (w 0xe9428b84890e1e 0x157415b80150f4e 0x1e9c289813b08f6 0x4ec15b88e9002a)) (q (w 0x4ee2bb859c802b 0x5215bc5db0f59 0x11ea2aec7bd0b9e 0xadc3d884b7896e) (w 0x542ea87ba856f 0x562ae8015056e 0x16f215bc5f30491 0x7a42cd417582ea))) (q (q (w 0x157603f820483d3 0x2dc232fc07901a1 0x199a353c5630ac2 0x26c2004705868a) (w 0x1d8e1a087c28e1f 0x188e2f1862302a9 0x1f0a2bec41d0af9 0xddc0eb4783867e)) (q (w 0x2f409581650622 0xcfc3e44165817e 0xcfc3e941d78fa6 0xfc1a087208623) (w 0x1f5a1bbc7a111fe 0x9c43ec47af844a 0x1ed613385b28f67 0x2dc23dbc7830fa5)))) (q (q (q (w 0xa3a566c4c5098e 0x16c2586c21f04d6 0x2c5e135828f03b2 0x2cde0c881950bc5) (w 0x2d5e13088e717a9 0x2e0e2248445055d 0x2d425c2c30f0a05 0x8741474b89883e)) (q (w 0x6540794b9584b6 0x1f340804b998322 0x111c3d98764973b 0x88c2f547b38892) (w 0x2e8e23c87c8973f 0x33a460c3811181 0x243c1ff4ba9814a 0x151c481490f88e6))) (q (q (w 0x25ac1c945478572 0xa941f74bb1880a 0x2c045d043eb87d6 0x12409c82de87df) (w 0x12ec45442df808e 0xb9454e48a98336 0x1532172c04d027e 0x94254ec1c10ade)) (q (w 0x17345424b0182ae 0x266e04d899a9743 0x84c4a883d70e9d 0x2ede21d84109767) (w 0x19c24dec9bd0a79 0x276425546718c26 0x1a4c42a49d983ee 0x2f1604089669783)))))) (q (q (q (q (q (w 0xa4a473c8e70521 0x14c067493d927a 0x2fb627c85ae97d7 0x24c64988bc51359) (w 0xe8c1cf82db0595 0x1caa5f9c36317df 0xd842a94bf58686 0x2fe60ae89b097ef)) (q (w 0x8125fdc51b1261 0x84c49e411d823a 0x2ff628b89ac927b 0x1ec44b805b0195) (w 0x394394874d0082 0x16c1cf4bff81ce 0x210c03d891907ae 0x235410982150e9a))) (q (q (w 0x1bee37d8aae9233 0x2ffc394839b1549 0x1d32557c6fb01ce 0x1ec37d8bff81ca) (w 0x33402d83a28df7 0x26b448c8aaf0df6 0x2ff44ff883511aa 0x2fec0428a388df7)) (q (w 0x60248ccbfd11aa 0x190c1244a398296 0x246437d87c68c87 0x24660a5884c8df7) (w 0x2abe5fd87ad0492 0x40c08682070f91 0xa4432788ab030a 0x1dc40cc80db04be)))) (q (q (q (w 0x27f405180590e56 0x344066802f0082 0x17145fe89ff0102 0x11743d688d5135a) (w 0xa4237dcbfb0df6 0x1f2246ac25f01b6 0x2c450949ad9766 0x1f8a4ffc6fb13fb)) (q (w 0x60c0a082571232 0x384149864f1156 0x1cc02a874f0426 0x27fc3e485c5019a) (w 0x1043958199005e 0x13b248ccbfb0f5a 0x24640674bb388fe 0x43428b884a9233))) (q (q (w 0x27fc3e48bfb0f5a 0x52c0cd89c893ff 0x2abc426884f0c8a 0x97c5fd87ad0a26) (w 0x2cc05387e30ee2 0x24644ff86fb012e 0xcbc4f246459262 0x2f1440547ad8df6)) (q (w 0x191422f84610f5a 0x2c406744618df6 0x150a230c6fb08c2 0x41c4d84645869a) (w 0xc6c22946fb821e 0x9343d6c5bf0b7a 0x67439149198a9a 0x27260db85409263))))) (q (q (q (q (w 0xb024f2c98d10d1 0x15021eec29707ba 0x18c40c049ff9372 0x2fee0db81f2955f) (w 0x602592c19b1649 0x123c4d84bfd8c52 0x120437049b1853a 0xb8416e83a08dc3)) (q (w 0xfde1d283f69803 0x2f52601c5570b19 0x15c0694c058332 0x11042094c078162) (w 0x27441294c09814e 0x914081820093a3 0x80631885f30302 0x912605c10d1095))) (q (q (w 0x24f2606c1b104c6 0x384607c5c500d6 0x304e23d84609823 0x304c60ac6d707b5) (w 0xbc0684c1788c2 0x193c45581851833 0x1dbc06d82710522 0x24844228073182e)) (q (w 0x11842e28c110e9a 0x34260bc463126a 0x20f260dc04100e6 0x2ea45348c1d8296) (w 0x303c44d80d70ede 0x306c539806b0426 0x249c60b87290082 0x144c53c489b88c6)))) (q (q (q (w 0x226e493889b0336 0x29ba607c0510199 0x226c60bc10d0a2e 0x2894101489b924e) (w 0x14242e04a2580fe 0x226c51287c68a13 0x12dc230489b88c6 0x21042ab8844983f)) (q (w 0x22ac32788d49843 0x1ca401785c5030a 0x1dbc0578a690082 0x16410381030146) (w 0x1fc0688463019a 0x1043948199124e 0x118c493807f01a2 0x36c60e89c291ab))) (q (q (w 0x28c534876f04be 0x344066802f015e 0x3042534c1990b8a 0x29a40398a73182e) (w 0x24cc23189270332 0xb7c1984a6991aa 0x8dc50d8315063a 0x10460d847b08f2)) (q (w 0x24d42308a690e52 0x235444d8463124e 0xc5623c8460846f 0x16ba44dc1031439) (w 0xb6c16648d589e2 0x8dc28d8a70859b 0x120429f4237924e 0x29a61268412943b))))))) (q (q (q (q (q (q (w 0x1f74608c3430e45 0x18be3178186982f 0x1f224a2c10d1289 0xcfc4094c0b9816) (w 0x307619f88229837 0x3324fdc9fb0029 0x75c3e14c23814a 0x309e19f8870984b)) (q (w 0x166a614c42d08e5 0x17644424c2b826e 0x30be19f880a985b 0x66c2944c31905a) (w 0x95605982549867 0x9844fcc9f90b8d 0x5442f38626986b 0x40445c87e6986f))) (q (q (w 0x30ee05982569873 0x218261ec0b10c35 0x284261fc813067e 0x9c406d8423052a) (w 0x153433c88de852b 0x1cc05780d29883 0x311603c80cc9887 0x2f62502c8a71409)) (q (w 0x28042bd4c4784f6 0xc6c28a850c9403 0x23942df85bd02ae 0x1b0e36185ba91cb) (w 0x277a2bcca010af1 0x21406849df8682 0x3126326854c9403 0x2034625c33f107d)))) (q (q (q (w 0x1dfc1e0873c989b 0x210c1e0874c989f 0x314e60b87ec98a3 0x31563f1841f0ecd) (w 0x315e2f586af0909 0x316623d83cd12e5 0x316e23b83a50b21 0x2efa62ec6d71459)) (q (w 0xcfc39a4bbf815e 0x105453f82fe98bf 0x318e18b8a1898c3 0x21ea632ca091035) (w 0x155c39b4c678aae 0x14442444c698e76 0x31b602a825298d7 0x1f3a637c56b0b79))) (q (q (w 0xae43e74c718902 0x31d623d87c898e7 0xbce17982eb152d 0x33263bc31b0a19) (w 0x15545a64c7980aa 0x203c5fa884e969b 0xd061a0884e97eb 0x277e4ef8c5f0e49)) (q (w 0x276c6304c5f97ea 0xa8c152845898f7 0x16fa63fc47918fb 0x4d263bc5bd18ee) (w 0x4d62cd859d05c2 0x4ac0ea830d1585 0x14a42d785ad02c6 0xae40944ac38b96))))) (q (q (q (q (w 0x320e25d85289903 0x144426e4c858336 0x9dc2de44dd8a62 0x176c56a4c878aee) (w 0x3226234846115ab 0x100a645c0df1509 0x2b42084c8d85e2 0x26f64de84a4991f)) (q (w 0x15f2165c2cb1631 0x9222bec46908c2 0x22ac45b81830036 0x52c2744b198296) (w 0x18ce31985e29923 0x2452649c4d1055d 0x84c53a49158bb6 0x1c4a64ac0e50bb6))) (q (q (w 0x2a7a45fc481117e 0xedc3a24a9f8136 0xedc3a14c978fe2 0xedc3a74c998fae) (w 0xec44294c9b875e 0x1d2a64dcc9b0eba 0x289a64ec8230782 0x32744184a2780fe)) (q (w 0xec44054c9d9936 0x1b8c2d74c9f8e92 0xe7416e8adc8dc7 0x1d6c1d8885085bb) (w 0x328e19f87589943 0x263a652c3db08f5 0x10e423c498f80fe 0x32a62248ca4994f)))) (q (q (q (w 0x1f14655c3cd1181 0x1f3419084671492 0xe2c11b4cad88c2 0x143e24d850e846f) (w 0x2f52494c92908c1 0x17243244bd58b9e 0x28462e58a108c93 0x240a1c6c4630719)) (q (w 0x1724586490388ca 0x26c607889b0961b 0x2b12642c5d11909 0x262c5834ac58bb6) (w 0xd6614d8358960f 0xbea368c4950da1 0x119438a42fb8532 0x30de0768c368e2b))) (q (q (w 0x31ea09ac98d0269 0x17444624c7b8162 0x2a0e2e48a82918b 0x2282485c5cb1215) (w 0x124c5b848a18b9e 0x2ec62318bb096e3 0x2c5a566c4911599 0x124c3534b178b9e)) (q (w 0x1bee07586fa8d4f 0xa52594c4911651 0x119c35c42958bb2 0x1af62e486bc8d73) (w 0xfe222fc45f1405 0x174403b43f988c6 0x118e22e8b8880ef 0x3012501c5cf16ad)))))) (q (q (q (q (q (w 0x17645924b578b9e 0x2a262328a88964b 0x2eb22a3c4670a8d 0x173c61a4b898b9e) (w 0xa560d38294975b 0x22a25b5c46716d5 0x97c38548a98bb2 0x30d63f38100980b)) (q (w 0x15fe33c857f0a99 0x22ea33cc4170821 0x12042534caf82d2 0x32ce35284729963) (w 0x103a65ac0110225 0x286c23d440f869a 0x32e615c84a8996f 0x32ee40f82b910ed))) (q (q (w 0x81a65ec0a31425 0x34a65fc07f038e 0xd0c39c4cc1972e 0x2a9c23c4cc3903a) (w 0x21dc25d888a998b 0x332601f80d0998f 0x221a54cca990995 0x21f2665c8730976)) (q (w 0x16fa666c86f0976 0x21a40804ccf8506 0x2e5e03f8b9699a3 0x334e41a838d1045) (w 0x34266ac2f109d9 0x4640ff4cd780fe 0x336e029825299b3 0x310266ec07d0405)))) (q (q (q (w 0x141c2e04c41838a 0x15fc08d848899bf 0x14c2670c1c50132 0x112450c4ce38972) (w 0xac098809899cb 0x21942ab886c99cf 0x33ae0808ce990d2 0x402676c343103d)) (q (w 0x6f40804cef892e 0x33b6676873a837b 0x33c644285571101 0x192a679c15d17b9) (w 0x155c3eb464b8c2a 0x326664c87c499eb 0x163267bc48115d1 0xd842a54cf98976))) (q (q (w 0x2b6056841299f7 0x199a353c3470d4d 0x15e42de4cfd8b46 0xe8c16d8a148af3) (w 0xcd43334a15873e 0x34061db838c99ff 0x31dc2bc8a7d0af5 0x93c02982028af7)) (q (w 0x20c101424f8386 0x19e61a6867894fb 0x80c102811b0379 0x172455f8648837b) (w 0x10045a685b09a07 0x22bc34c8703169b 0x6dc0fa4d05919e 0x6dc371853e9a0f))))) (q (q (q (w 0x94a371c5cf04c2 0x66c36d4d0984ee 0x1b6e25d84f104e2 0x1d0428987590eae) (w 0x145c28d873d0eaa 0x292c5398a190892 0x342e2e484170ea6 0x146c3ac86db0e81)) (q (w 0x105c3aa85c90a26 0x1d2c23387490eae 0x145c6098a1b0eba 0x10d43a984390e7a) (w 0x1b6e23084370ebe 0x1d4c36d8a2f08c1 0x29cc51e84608db7 0x342c23d4a2f8db6))) (q (q (w 0x118436d8a2f0eba 0x342e5da8922945f 0x1b6c5398a2f0ebe 0x304a36dc4610ea6) (w 0x1d4c52584351432 0x1d24233874b08c2 0x24b414646db8db6 0x28be597854e925b)) (w 0x18a60c186290519 0x1f0a525c8130201 0x686c815021a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231586822),(10,11677712430),(21,73450729886136926427529384),(59,114852565094406983399596124),(76,1094477526137757862),(86,990912328102273181),(121,14905419600110310195234),(137,10846928735012546469894),(138,10847144907794660253702),(139,10847144912192706764806),(142,1040432681274695830),(143,574474002033400409435051335854),(148,7302553858654636807934968194465862),(154,9187577558973266985127),(157,1139547609419415733),(158,136905573990569),(168,10994520702001000833034),(169,2150183021712667094620374800023562),(170,10994736881380184383498),(178,25942769225122153478127861994331950864809295323162),(186,1139544858761240749),(203,13577348635934796931113),(220,34458075451054643992690728),(221,1378164162030895155),(222,69823878640316744065187990),(235,1080987068085690422),(239,851282596168302748),(244,1121523863249158325),(254,1139547610493149365),(256,1072111691360620170398830813226),(280,1121523315305160857),(283,14630510679),(284,11806492698715896414225),(295,846779546632380586),(298,120409141239978),(310,133602609111139),(330,37783101309053011734274065),(336,14794739153262386675778),(347,1950091627960025114),(352,12027664488512367419398),(353,12027736546106405347334),(354,1121523865061097589),(357,1035946675981107400),(358,126458401571015),(366,8597218685024632193230),(367,896299898462388364),(370,1049435480402305164),(371,6937391252185562137352696987500616),(375,9187505493132153921738),(377,2028466291749516073564784185065478),(380,12175256455500821782538),(381,262473514573395310948597170186),(385,115154907121677145612156960),(388,1630361895557636173),(392,1080963972637253686),(393,1139544862318100653),(394,1802335),(406,8265136760399987286172),(416,1080987063388069905),(427,1522266157846528083),(428,34458075595187426402336840),(429,6937420966373282454330931436748870),(430,1139544311555875029),(431,626472924476876542457144828104),(443,819733753772818478),(447,1040450275608510665),(450,1094498417932353582),(452,63145348290971402350547985950191345693),(454,12618090910408166268950),(468,10537320590),(473,122408203798455938494070850),(484,1121521666105204940),(485,1026940026482163865),(490,1139544311555596466),(493,1026944424662892697),(494,247614002861602096447494873094),(498,1761437),(499,1117015867454570701),(501,1117015867454570648),(503,4192714342501109059612010883309064809450373186),(507,118207567044679),(508,12618090910408166268998),(519,990912328102002771),(536,2515266406971510306941989988876316),(541,1139536064883155144),(550,1139536064882999453),(554,1135030266232520860),(555,133605831188693),(557,9298167940976341516444),(559,12618009843415447429145),(560,1835103),(561,3579078226248215167005),(577,194620672491619),(578,194621209362531),(579,194621209395299),(580,1884387),(581,1982691),(593,15101288653),(603,139104932888801),(612,7627077366491404415415201427030088),(613,13282196222757367775272),(614,13282196226605859799080),(621,1080992019110232232),(622,9150670557825929183400),(640,2515288693821595256373964144181282),(641,13429788193594314162220),(644,1139531665762648237),(645,4722929496601049923644),(646,131957301805228),(647,138554371711148),(659,38690090848692412147499040),(666,75264598406563314047271062),(675,284757342233196325944452268046),(686,12349530278),(690,13724918087124272185396),(691,13724936101522781667380),(692,13724936103172250435636),(697,122105972343534686665277474),(700,9335169527061367193780),(701,76473708765688919074701484),(702,37782510941183409924735008),(703,9298276039463032750258),(721,15089945614031377539106),(739,28992077918),(750,1751936541212622854),(751,14698127502),(752,1769950939722104838),(753,14315123789751604543522),(754,282280554242613596177798856738),(755,1823994135250550790),(756,1842008533760032774),(757,15089887040847405711394),(758,20106865613482366968483541731550371862),(759,9335174027911947329752),(760,2842939),(761,3547451),(762,21270183513565901537836806884918157372),(763,3186959),(765,3318031),(766,3186967),(767,3318039),(768,3186971),(770,3318043),(772,3514653),(773,3547421),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,14499591248083033849922),(780,3187043),(781,1261721),(782,3186983),(785,2150183023526277184971203076702218),(788,38687840089184949303066638),(791,4722789847075960176654),(792,3547439),(793,11326751249810657181730),(794,963869287847886934),(795,1914089222441615402),(797,113813011087505),(799,3547447),(800,1860019635412615194),(801,1364623676401860634),(802,1666447868322136114),(804,14020088512500852293692),(805,11695686131284848214050),(806,1859759),(810,3023169),(812,3547457),(813,3187015),(814,247613398103517356855681695750),(815,12282175630),(816,14647165200672710262850),(817,3318091),(818,14942313105852063088706),(819,15052993570294320398402),(820,3318099),(823,3187019),(824,12212194965348715659298),(825,1441220604195176496),(828,120406858768467),(829,3481935),(830,3514703),(831,3187027),(833,563003285842886688),(835,3449175),(837,3514711),(838,1544761063621574670),(841,13356005721448725102666),(842,5534599734548390174802),(844,3514715),(846,134156727894099),(847,13208413748962376736809),(850,3514721),(851,2535600817311215543854183844479010),(853,11585118278274758623261),(856,3383655),(858,3449191),(859,34458075464566542386429992),(860,2170475350252355925755882562535503),(862,37783396497502685851615326),(865,139104597278893),(866,3416427),(868,3481963),(872,297140974714950986839901093940),(875,15101173917),(877,121506236194840),(878,309521583996834513706558095408),(879,6490997537324055928356931486810144),(880,11621966739224950030378),(881,37783212025555599678201911),(882,3039535),(883,3039595),(885,287236849347507371761057022026),(890,1950129011422593056),(892,3121529),(893,255045873673483133110347685898),(894,8486326530506415726742),(895,8486331036855090684078),(896,134156728017106),(898,123314603015266128867426370),(899,13892796561),(900,37783396492985339107278880),(901,576512433376854048),(902,3383667),(903,104575551798932480008347677),(904,28186771550),(905,28455207006),(906,38689869442725882091987023),(907,2434178864865468816020628893401122),(911,133605160050838),(945,927841585306451985),(961,927841586380546102),(977,133603280773274),(982,76473561110659443088392348),(983,1116992766971658265),(985,8302030241399103266870),(986,114852675792881974466011165),(987,1080977172481187894),(1094,1094495120471548102),(1095,15200693644017212915800),(1096,1117005965339533409),(1097,1117024664017289336),(1098,196819561537603),(1099,118761685926041),(1100,196819561537571),(1101,100615380688935),(1102,9150621011627119288416),(1103,9150621011629736509529),(1104,4612208486565724749856),(1105,9150666047626010296409),(1106,626472924476876542457211945160),(1107,3449209),(1108,36574175471422334782791712),(1109,3383599),(1110,13872496542763753201752),(1111,27717009502),(1112,4722911482202540408888),(1113,23690477662),(1114,1697914241036337190),(1115,3383611),(1116,1532057),(1117,2028448957264014187371642338213922),(1118,3481959),(1119,38689869460746878073749542),(1120,8412728729038447386824),(1121,4722911475605470642232),(1122,4464634545523806421080),(1123,100615380738099),(1124,11142297321521979711530),(1125,11806492730052581908512),(1126,8855419025868775497821),(1127,28723642462),(1128,1080949679992578107),(1129,100617260548135),(1130,114852675792886373922201660),(1131,11142315338119512449038),(1132,118209782169742),(1133,1396182408629731366),(1134,11806492700365767835677),(1135,1135043461982617785),(1136,37783101092860987563130918),(1137,102816283074587),(1138,139104597016747),(1139,38687840102695747849551898),(1140,16980386011),(1141,1139547611231568050),(1142,15101141145),(1143,2596457949339663019897467078934560),(1144,16711950489),(1145,1121530463808848073),(1146,14429659278),(1147,14429667481),(1148,4237315833064303522959802078134545244209348674),(1149,84672663699510),(1150,13892968602),(1151,819733752497750062),(1152,1286294),(1153,103367400792108542938767439),(1154,9187577554574884929689),(1155,3449143),(1156,11843386224800560807996),(1157,309519165923780305768411299869),(1158,3383643),(1159,2596388618048186549767876863672352),(1160,3416379),(1161,123157785616442),(1162,16913268865),(1163,123159933100122),(1164,42041784876348427154792627861454028955),(1165,3121499),(1166,1135026967227105375),(1167,16980385997),(1168,139103523578009),(1169,1139536065151606984),(1170,1139531116141191322),(1171,119861130412127),(1172,1139528363737342043),(1173,3481903),(1174,38687840089184949303033870),(1175,139103590367388),(1176,6862837375892594237487),(1177,981902378725531702),(1178,125908712865887),(1179,117658146824271),(1180,3383607),(1181,4464634531777025081376),(1182,38687655585709916623675414),(1183,1414228693312036890),(1184,16980418780),(1185,6604510890821127954454),(1186,38689426680315922522431502),(1187,1117010367546572857),(1188,1040432131183337622),(1189,9335079442422691348680),(1190,9150593984536427307062),(1191,3416445),(1192,1117015865104793657),(1193,113811198787734),(1194,14315123807345938333762),(1195,16980418748),(1196,1135006073687965820),(1197,1139547611231617208),(1198,133606032556210),(1199,16309330098),(1200,120411020517526),(1201,1139547611231699122),(1202,38687840053155601924227086),(1203,1794198),(1204,3416411),(1205,2842967),(1206,9335174030110500782264),(1207,136353804197974),(1208,1139547611231748312),(1209,139103523578056),(1210,9187528005075795230806),(1211,16644833409),(1212,8486484121853924925523),(1213,8929260079443331440723),(1214,138548934582331),(1215,563001633689305117),(1216,1035930179346415677),(1217,1089973374874959933),(1218,1135002774078464046),(1219,13208413754460270542886),(1220,1008869545362612320),(1221,16309330130),(1222,16711983288),(1223,12550865079),(1224,102816686727321),(1225,3481969),(1226,38690090848697360352739384),(1227,3383659),(1228,11585037196439035699226),(1229,94905289007702009469853725),(1230,8486484158686758821927),(1231,3449203),(1232,14056981996249688064074),(1233,1562782060006162458),(1234,138554371571884),(1235,102816753819802),(1236,316950433453554850310979813432),(1237,284754923200821343185275166746),(1238,8265118744350733107257),(1239,16376553702),(1240,3652689537967054733318),(1241,264949393987766175309473579014),(1242,837748151007264784),(1243,13872496542762679066649),(1244,3416435),(1245,11142315338119445266446),(1246,35063091988392191936053318),(1247,119308287082633),(1248,136346555850807),(1249,38687840053155602192662542),(1250,828762946816860199),(1251,14020628948305098670140),(1252,13651113095329265180727),(1253,1085497268139040939),(1254,136349642858551),(1255,9150422825756194070571),(1256,1139513522008735898),(1257,120960977617083),(1258,11142297321521912561678),(1259,13208332681418425950255),(1260,31133455732197912253612054),(1261,1728666),(1262,11806492734450561318944),(1263,131955220938849),(1264,139102986403957),(1265,14698496154),(1266,15369437304),(1267,1117027414004408500),(1268,101167352135833),(1269,139104060407989),(1270,134156727926999),(1271,11585073225236054728730),(1272,13355929156954310008879),(1273,2974007),(1274,139102986403949),(1275,35063092006408789468790858),(1276,4722789854223926706218),(1277,93698170950993854387904562),(1278,1794231),(1279,1878064824006098994),(1280,14429905038),(1281,4611951757196500664346),(1282,15533261962349013303352),(1283,2028463814962558657141726528421898),(1284,9298086821201158496334),(1285,139103322202328),(1286,131953073455153),(1287,131951059410991),(1288,14020088508102268911676),(1289,1499290),(1290,8412710711340798935190),(1291,126456253759655),(1292,1026944424662982860),(1293,1121521666642092236),(1294,13651113095330943262770),(1295,1116994424494465176),(1296,1026944424931451080),(1297,16376553698),(1298,1507511),(1299,1499302),(1300,113643749955257344492765209),(1301,930969599781064652067789275161),(1302,125359426822348),(1303,1099011912291991726),(1304,833265998702715032),(1305,136904768684149),(1306,136903694032953),(1307,1035928531555958934),(1308,11142315338119512449062),(1309,15436538030),(1310,16711950551),(1311,125908712800351),(1312,16616688732438838669006218255830958086),(1313,12765709902292852490266),(1314,1117012568180719711),(1315,9298280542513307254996),(1316,981897980679020598),(1317,927840490828922958),(1318,134156726853683),(1319,1080983767000760399),(1320,1094477526070509718),(1321,626470203840285505689719734444),(1322,1269902),(1323,125908444364895),(1324,1094477526070542490),(1325,132506990739505),(1326,16711950537),(1327,139104060383445),(1328,125359426855112),(1329,963865987433357361),(1330,963883581632667694),(1331,1080981572138434655),(1332,8117553791813956362419),(1333,8043744272225300602907),(1334,95667175931953),(1335,1035947775424774239),(1336,981902378188660782),(1337,981902376712265752),(1338,576512433108418592),(1339,76473745663674071132086487),(1340,1080983771698561119),(1341,1139544861244612796),(1342,118209849516210),(1343,120410617782426),(1344,1094498968359362743),(1345,4612231017210527285304),(1346,4722803383716721393696),(1347,4722789871818260496410),(1348,4722848418613416312911),(1349,563003285842837578),(1350,247615514018881117783834509318),(1351,1121520016703504534),(1352,990912328639299788),(1353,1441220603993653277),(1354,7505387856700126030729720984199195),(1355,2028466291749516060052333485178886),(1356,2434149150677748454006948261855266),(1357,134702725243050),(1358,1121529913046163637),(1359,38689094629935189449990173),(1360,1040449725517127830),(1361,1163291),(1362,13892763793),(1363,1026942225639629000),(1364,13577380165530571079721),(1365,1099011914909311159),(1366,120960977592525),(1367,1950085030084952102),(1368,123314123386402266375880770),(1369,871548477747684348347361263641),(1370,221199),(1371,27918336094),(1372,38690238350587407785787421),(1373,921139219441970303187357958226),(1374,133605428519069),(1375,25569525854),(1376,4722929496601989464156),(1377,34714767393885933500583382057903757640672481845282),(1378,1441205211099496473),(1379,4722789854223926706202),(1380,4722789853673566847002),(1381,1950127361886519325),(1382,2535600816102142132265419658395682),(1383,4722789852024635015190),(1384,38690090763120168722120729),(1385,8486335540454718029974),(1386,436900847076179993),(1387,1121530462130856089),(1388,126457998663854),(1389,133605160050871),(1390,8486475169637500305608),(1391,8486470663288825380953),(1392,136904298954967),(1393,120960977182803),(1394,8486331036855090659496),(1395,623996742240588306150480822446),(1396,13208413754460270772294),(1397,116010826260658),(1398,1121529913046130869),(1399,1121530463808970968),(1400,1139547611231781084),(1401,130306826453197),(1402,576512433376919584),(1403,1843289),(1404,1843293),(1405,14020628948305098539068),(1406,1121530463137759433),(1407,76473524203656097062863002),(1408,846779546229653676),(1409,120410416062609),(1410,1612345298024734790),(1411,9298276039463033012434),(1412,120960977158219),(1413,1121530461929537689),(1414,1441220608355901472),(1415,1121521666105114777),(1416,69521536631065378811396296),(1417,76473561182720885954093260),(1418,9335169527061703000269),(1419,14020966716625668972576),(1420,124825538748690652589318155),(1421,12765845008632473411666),(1422,1843413),(1423,9335151509363786260680),(1424,1040450275608510671),(1425,1228827),(1426,11806425144171730042905),(1427,122407429021691294494851138),(1428,2454431560583041301546289728946210),(1429,1094477526070575258),(1430,102816284000410),(1431,14161502382),(1432,940873120095320660024565923891),(1433,9335169527061367455961),(1434,76473745632148873740386504),(1435,14315123789751940145186),(1436,1139544862251253964),(1437,103366643826845),(1438,123617277192007761833295906),(1439,316950432973840415854866948125),(1440,1139544860908806301),(1441,2028456387322359838346025126608906),(1442,13355924648406880313355),(1443,282280554205729115779860144172),(1444,133597307232307),(1445,32040297801471359153422342),(1446,517286691759710441107412338424200550645786),(1447,134156726722611),(1448,29319919527920163071852573),(1449,145657470096019569166547312004427082432546),(1450,16308961463),(1451,11806479189566281744401),(1452,12175256455500821782571),(1453,13355929156955920785479),(1454,133603213525146),(1455,133605092802710),(1456,127008023109787),(1457,13318999627365622546498),(1458,14698561741),(1459,1625835751646248966),(1460,2271889873848535090615370251567138),(1461,284758853980834210783664201807),(1462,1855553418979311648),(1463,1163287),(1464,2535581007851665260734022372622370),(1465,1261591),(1466,221207),(1467,37783396497488938667343897),(1468,123617129618052972596756514),(1469,136903694680181),(1470,940909693458729988909940834361),(1471,4237577170420660731499775367793933014593404962),(1472,127008090284233),(1473,1026944424931295389),(1474,1639378441600868396),(1475,13466573562360965169186),(1476,563001634427633696),(1477,14765744282),(1478,1094478076094898330),(1479,10066550799),(1480,118761685459027),(1481,503638508511097500995821946896978467684418),(1482,11806492700365566509081),(1483,12349530267),(1484,14905419600110645796898),(1485,916177787583101432530488442964),(1486,819754099772031030),(1487,123617129618052973133660194),(1488,4612122919274464084000),(1489,120958493655094),(1490,222108463186019),(1491,14765744330),(1492,12550643854),(1493,777500098112323837167787278395),(1494,563001634427650090),(1495,132506721845357),(1496,27506309415048039130251290),(1497,1630427866859126826),(1498,15101255881),(1499,9335079442422691332250),(1500,1666447868389384242),(1501,2028466291749552967052931604471842),(1502,120960977584332),(1503,1761467),(1504,896344759033901351275193958474),(1505,1247046469598402444111371694857565554346160134192789567782743683227720),(1506,1794263),(1507,136905573728345),(1508,1139544862318362829),(1509,1261583),(1510,136905572950073),(1511,6490987641057296454916116553629728),(1512,1441253594174455840),(1513,11806492736649853075488),(1514,1441220604195110944),(1515,1139547609687875765),(1516,12617998506),(1517,102816619479190),(1518,2028384577127457100133599765872650),(1519,4722888963654916227154),(1520,38689906390266022139248722),(1521,120410281820243),(1522,1121521666642108633),(1523,1121523865061089449),(1524,1121523865061040297),(1525,1237134),(1526,114852675792886373519163437),(1527,1035946125889749142),(1528,8892303539259110441160),(1529,1035948325248549014),(1530,1080987069696835680),(1531,1094498968963571890),(1532,2028404386888390116774549011906566),(1533,11437499272096421175334),(1534,1445681871819456550),(1535,981868288160776225),(1536,128107534688406),(1537,113643749973274493660758072),(1538,4722789853673432547357),(1539,14698569870),(1540,139102919409821),(1541,8486511180284925698087),(1542,11585118260682304167978),(1543,1228949),(1544,837748703112060986),(1545,1769567),(1546,1026944424662507673),(1547,927843787484307514),(1548,1228815),(1549,125907906732129),(1550,1008923971859169359),(1551,139104932888671),(1552,9298249004114326233178),(1553,12550643862),(1554,1080987069697146934),(1555,1080990361252012111),(1556,871548477895258300936769241117),(1557,1121530463204548777),(1558,138554572284028),(1559,963883577539043414),(1560,1080981572138311766),(1561,13577380161132188991535),(1562,837768498281513018),(1563,19949416053143706691256326),(1564,810742502202220602),(1565,120409074057386),(1566,1794201),(1567,131956764950625),(1568,76171477315281164759933111),(1569,12550611086),(1570,12282183833),(1571,139100771688618),(1572,134156727500975),(1573,1080983763846643791),(1574,1080983771161567322),(1575,9150287705671201398812),(1576,9150566928848098377817),(1577,1080977172750008378),(1578,8264979100320718872634),(1579,282281160255261575416230772770),(1580,139103523578071),(1581,113647329069470606607319096),(1582,125359426822301),(1583,131956429406352),(1584,120410617790618),(1585,8744783635362990448843),(1586,9298248997517256466510),(1587,1089939837421527146),(1588,9298248963432396005392),(1589,1974499),(1590,103366643630231),(1591,1139547611231781052),(1592,8486321992267675230262),(1593,8486321976872633163830),(1594,118759470399542),(1595,1139544862250991788),(1596,1466522),(1597,1794254),(1598,1135028616763613340),(1599,1135030815786868892),(1600,59822521210098784730603259450071048264),(1601,111225898316026438285582384),(1602,13577348635934797389871),(1603,1139547610761617589),(1604,53332488683545),(1605,4722803383716721393693),(1606,104576031423286146071388186),(1607,990912328639144093),(1608,13355929156955920621615),(1609,9187528014429429596364),(1610,436900844592824345),(1611,9150422813659485626426),(1612,9150548930945954291766),(1613,1117015863091470423),(1614,1117015867252736089),(1615,7896134288640320413774),(1616,8929233021562488823895),(1617,1080947479962837016),(1618,125359426732185),(1619,15101288605),(1620,1026944424930943129),(1621,8412728729038447386839),(1622,8154438261760695328822),(1623,18112759891526742782501747786997104674),(1624,13208386729564038815782),(1625,129662016957052695708631072),(1626,10847005300604660940839),(1627,136904500322508),(1628,13208337187767973437478),(1629,9298194954321929101383),(1630,1499293),(1631,16308953254),(1632,101167351906446),(1633,1117005966950203505),(1634,1026944424662884552),(1635,9298276032309361516649),(1636,11745280145),(1637,9150675058121249792105),(1638,1117019159009247337),(1639,76473561092627450245251228),(1640,1116991675178483832),(1641,846818694760842776950768074774),(1642,13355924648408021327914),(1643,1499278),(1644,6789226075725204103318),(1645,103366643826839),(1646,968375087236792473),(1647,1139543211641372845),(1648,623996742166607659678502912169),(1649,132506990280809),(1650,8412728729038313152669),(1651,73450729886136926427553966),(1652,1135043461781430389),(1653,76171477310752275358351477),(1654,1135020365459718257),(1655,124806650757288),(1656,9298249016208954138736),(1657,2028392006581302911773276692037642),(1658,9150404784419448447030),(1659,108203325485551235583762502),(1660,113643749955257346237980728),(1661,1099011914909573335),(1662,2292159898610742275262896285294626),(1663,123314603015258981706301506),(1664,103367622207080622914215958),(1665,4612231017210527318076),(1666,4929066279031579845472555744329754),(1667,11437499272096421175318),(1668,1139513522210095258),(1669,1139536065151606999),(1670,8486430115490425069607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2519408,get4 s2519408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2519408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120464886e70a7d 0x602687c1b70dcf 0x166a372c53f0dca 0xbc441a4d118ad6) (w 0x165c23d4d13901e 0x32444f981f29a2b 0x27ce0db8481021a 0x1334185837116c5)) (q (w 0x150c29f82d5025a 0x60425384ab09da 0x24ac240814b13e6 0x26e431e86c9117a) (w 0x4340db81f30c72 0x1efc0a587d08c73 0x174c1e08a848c7b 0x11843f1874513e7))) (q (q (w 0x21444f9875a96c7 0x36438c49f388c2 0x21240804d1781ba 0x346e42c81009a33) (w 0x21d2557caaf0b8d 0x104268ec7d7021a 0x29fe1b08a7f142a 0x1c4a68fc44b08e9)) (q (w 0x745fc4d218b96 0xa325fcc1850302 0x15545264d2397fa 0x1ad42c688db094e) (w 0xf52526c8a7120e 0xe0c46f4d258382 0x349e0cd829091bf 0x2f1a4e4c3551391)))) (q (q (q (w 0x12642cc4bc78aaa 0x4344374d29893a 0x34ae0c288d70fa2 0xa32696c67310fd) (w 0x2422697c673185a 0x220a484c6730b9e 0xf6a698c5d90baa 0xf44413876d0892)) (q (w 0x29d610a8a749a67 0x55a69ac1c50a9d 0x3ec50f4d378c9a 0x268e4d18402943f) (w 0x199269cc6591589 0x8945624d3b884a 0x11b623685b09a7b 0x33259ec26b1679))) (q (q (w 0x34fe0528c6d98da 0x16ba6a0c5a30de5 0x10943334d438a4a 0x35042b24d458852) (w 0x2cf42d74d4183b2 0x34ee2148d3a9a8f 0x315e2ab856318ad 0x35126a4c4c50ccd)) (q (w 0x251c1474d4b868e 0x60c00481169a9b 0xfc5d441178302 0x3600681149a9f) (w 0x232c12e825b173d 0x17aa08ac19b0522 0x1c1a107c219041e 0xcfc5034b9f814a))))) (q (q (q (q (w 0xd1c20e8429084a 0xa44328894f1422 0x14a42c285ae940f 0x3546051861a8b0b) (w 0x354e2f1861d022d 0x2a1408b83791159 0x178c31883b90c3a 0x45412e85c70cce)) (q (w 0x88c10f82910296 0xfc06741159196 0x2ba465a84a6822f 0x168c3824cb58976) (w 0x355636484e88e0b 0x16724f4c9e90e95 0x35546904d5787c6 0xadc2e34d5989e2))) (q (q (w 0x11f61f1847c856f 0x254a6adc6d71949 0x91c0328d5d812e 0x6dc49c88b71a0e) (w 0x35866a8876c9abf 0x1c9c07080db0e96 0x155446a4d63807e 0x1454624894f105a)) (q (w 0x9842e7828f0ca2 0x34246ac82b0fbe 0x359e6b18d6597d6 0x23c423048d591aa) (w 0x13c42d78703115e 0x3124416882b0aaa 0x251c109874b0a2a 0x9842e787c511aa)))) (q (q (q (w 0x1cc1d448d58fbe 0x318424086448753 0x91c49380971056 0x22dc38688af1abe) (w 0x9842e7828f0c9e 0x20a43e2882f036e 0x16741f18c1c8c8b 0x13c424086e30aaa)) (q (w 0x146c416880b1056 0x251c109874b0a2a 0x1f1441786450412 0x2b1a322c8290fbe) (w 0x202c0678097126e 0x173c322851b1ac6 0x1f1441781b704c2 0x191646a85190fbe))) (q (q (w 0x100a371c927115d 0x208a46ac5b309c6 0x25a45a64c1d88f2 0x14544164b4d929e) (w 0x35ae21a8aac9ad3 0x202a6b6caf91421 0x35b44154d6f8686 0x191402c8c789adb)) (q (w 0x9fc14086348c8b 0x19642b58d4c9ae3 0x176c23085c70b7e 0x146c6174d4d9046) (w 0x35ce2258478985f 0x15a26bac41f0e1d 0x18742f14d7786e2 0x120428c88289af3)))))) (q (q (q (q (q (w 0x77e0bb81de9af7 0x10445dcc5551771 0x15ac6244d7d94f6 0x208449485c69aff) (w 0x36063228833187a 0x19641478d7f128d 0x6bc32288331b02 0x1f7c3e281b7105e)) (q (w 0x11e423088ae9b03 0x1d2c109828f0c9e 0x186a6c0c7c51b02 0x20844948ac7012e) (w 0x20cc3ef8d83987a 0x91a6c2cd810c8a 0x1f7c0fa80651646 0x193c49c88b70f8a))) (q (q (w 0x36143a58213051e 0x30726c0c7c51b02 0x359c6c04d858bb6 0x2745644d679b0a) (w 0x28c02780c69b03 0x13e6b382591202 0x29aa60ec0df1839 0x171a5c5c0971716)) (q (w 0x77c5784d6788c2 0x316c6b341df9afe 0xa3c3298659114e 0x77c41889470976) (w 0x14644148515105a 0x1db412f86451066 0x2b1a0efc7df009e 0x1d2c5c582131356)))) (q (q (q (w 0x77c41781b71b06 0x97c32288330f8a 0x77e3ef804f0eda 0x24ec1d284751a99) (w 0x15542b58831128e 0x97c32288330b7e 0x77c3ef804f0eda 0x249c04b8d7c9357)) (q (w 0x22bc6af89ef08c2 0xa3c32788b70e1a 0x360c3a5470d836e 0x20bc0db870d0426) (w 0x20cc3e281df1356 0x13c3b6825f0c8a 0x15ac2df41df8fbe 0x26ae2ec8d688e1b))) (q (q (w 0x1db44d58c1d03bd 0x6dc563404f809e 0xfc5f58cc883bf 0x307661788229717) (w 0x30be28a8c2f1059 0x20cc2258c5b9046 0x30126a6c04f0c8a 0x146c4168927034e)) (q (w 0x2e2c39380db0a2a 0x35343b68c5b086e 0x13c32288330fbe 0x193c45b89ee809f) (w 0x13e4d5804e8c8b 0x20b24d5c5d119f1 0x353641489ef8a22 0x271a6afc19b1711))))) (q (q (q (q (w 0x28c38349c789de 0x37c073876d0e4e 0x12ac0a584869acf 0x1c4003800f030e) (w 0x6c459b86190bfa 0x4340f981f717f6 0x360e28888289afb 0x177401c85131015)) (q (w 0x66c59b801b105a 0x6046068249030e 0x20943fb882b0296 0x18c408682610f1a) (w 0x173c41485c70be6 0x171c32c8bce9b0b 0x12ac16a84cc979f 0x66c6a64d87894e))) (q (q (w 0x27ba6a6c8331712 0x35346b3880b067e 0x35364198d85093e 0x208a4f7c19b13dd) (w 0x1f143ef84611a9a 0x19ca6a6c04f0f52 0x13dc5944bfd97fa 0x6c42b085910b66)) (q (w 0x2eb445886f70e06 0x13de13085cf115e 0x14c402681790a1d 0x5e646082e105c6) (w 0xe9427b8513124e 0x1c9c23c847b082e 0x2ff40c781990322 0x1fdc08688e1105a)))) (q (q (q (w 0x52c419878d104e 0x121464844f79056 0x179c2f186ad09f2 0x91460681b70bba) (w 0x41445b89971632 0x19cc5fe864f0216 0x27bc470c14b04c2 0x251c41584f71052)) (q (w 0x1e3441287f71062 0x20cc6a687a90f8a 0x16c227bc7df009e 0x604315894f16f6) (w 0x84c478874a96f7 0x11dc20b8b7a9acf 0x824109874b07c6 0x2dee13085cf17fa))) (q (q (w 0xc6c18e82e50a61 0x11ec23c8a1b07c6 0x66c0cc882d0e4e 0x2382172c827031e) (w 0xb945bd810d1ace 0x353427b882b0296 0x1f143c688250fee 0x1f7c419804f0f52)) (q (w 0x86408281f289ef 0x23860a5882a8433 0x9b6648826d0b5d 0x29025bdc92b030d) (w 0x50c0a4810b020a 0x30c628b8c3097fb 0x27e26a6c41d0b61 0x10d465b49f98296))))))) (q (q (q (q (q (q (w 0x112465b4d6788f2 0x1db46c4c4791b0b 0x363657c86489b17 0x1ad469e8d7d0519) (w 0x1c4432c86310c7e 0x20c44a385db0b8e 0x208c230878d104a 0x2b146be4d8f8f8a)) (q (w 0x27e26c8c5db051a 0x11fc4b1882b035e 0x15ac2cd84b9094e 0x1f1438886b5021a) (w 0x36564fc882a9b27 0x8246c9882f036e 0x18c431f86b51b22 0x20942e387110cb2))) (q (q (w 0x208c2ed84610f1a 0x1ea43ef8d8f0f8a 0x61a6c7c4f7009e 0x17fc038800711c2) (w 0x6540c881b101e6 0x34f414688db03ee 0x171c32c86310c7e 0x1f143ef878d104a)) (q (w 0x176c230804f0f52 0x13b44154d919046 0x2cdc0118619090a 0x91412481b11482) (w 0x1964146819102fa 0x2adc2e389110d8a 0x1e3441287f70a66 0x208c2ed84610fbe)))) (q (q (q (w 0x1ea43e281050216 0x5f41464d93809e 0x244432c82451b2f 0x20bc0db8ab70b8e) (w 0x1f143ef8d911b26 0x176c230804f0f52 0x363c41889471046 0x36664f781809b23)) (q (w 0x171c318882b0296 0x7b46ca4d9b9052 0x176c6cd87c51b26 0x13c3d484611046) (w 0x35dc2a14d938fbe 0x1bcc2418d778a7e 0x36562f185eb0c32 0x7ca6cdc2110416))) (q (q (w 0x9140a18d9b1b2e 0x24444dc86590c7e 0x6dc4fc8ab70b8e 0x1e344128d93105e) (w 0x13c3d487c50fbe 0x176c23084f70b4a 0x363c6c885811046 0x2b541bc85669b1f)) (q (w 0x1bcc6be83c1136e 0x8fc0c081950bd6 0x229c35a88db17f6 0x171c38886310c7e) (w 0x96c12e85db021a 0x236c11f8d98936f 0x140c0cd88d69afb 0x13b4274830b003e))))) (q (q (q (q (w 0x1fdc11f8a411056 0x97441285eb0daa 0x179a6c8c25b0f1a 0x52c2768ac90046) (w 0x18642428d911056 0x42c08280f30bc6 0x1b14318863f1afa 0x176c2998ab70b8e)) (q (w 0x26dc414825b04ba 0x208c6c78831128e 0x1ea427b85a508c2 0x1e343ef87c5009e) (w 0x36026bec7f7104a 0x15641ab85e70292 0x2adc4dc853f0a86 0x2e1427543578cd2))) (q (q (w 0x179c0728023164a 0x120c0a58ac900e2 0x17fc30c86d506ae 0x42c07985e30bd6) (w 0x196431f8bfb0432 0x2adc2e38acf0d8a 0x26dc6be882f036e 0x1f143c688250fee)) (q (w 0x13dc2d2804f0f52 0x97441185db08c2 0x20c43ef8d8f04b6 0x15ac4d74071928e) (w 0x1c2f34219893e 0x3cc0c081850292 0x2fec0fc8211050a 0x18fc10c882f036e)))) (q (q (q (w 0x1fdc08685c70c62 0x176c230878d104a 0x86612d825d1046 0x32440728cb30d95) (w 0xe94587882b0e96 0x1344511859908fe 0x13bc20b844d089e 0x209c2b58c6f0e1a)) (q (w 0x20a441185db08c2 0xa1451c8d9a86af 0x17fe0db825d03e6 0x13ac334c44113e9) (w 0x179c04e80231042 0x35dc241814b1592 0x178c2f586190de6 0x17fc085810501e6))) (q (q (w 0x1b144dc86310c7e 0x20bc0db8ab70b8e 0x20943fb821906ae 0x176c23085a50f1a) (w 0x96c12e82591046 0x1c42c0825f0eda 0x1ea43e287df1b1e 0x3242038c4f7009e)) (q (w 0x156c29f421989ea 0xd5e35680f30906 0x132a241c1430301 0xb8c49144cb85b2) (w 0xbc23d84790096 0x2dd40fb45ff904e 0x18b448889070492 0x1c9c2ff89d50c56)))))) (q (q (q (q (q (w 0x52c691818f0332 0x17fe08685d51056 0x26be12f8d730ed9 0x27bc69145ff8bfe) (w 0x20a42ea882b0296 0x1c441889470bfe 0x1f1402787a909ee 0xca417c49b78fbe)) (q (w 0x324427684fb07f6 0x17a43568675090a 0x22bc1248a410bce 0x193c45b89971632) (w 0x27bc0db828d0c52 0x42c0828bfd1056 0x1e3441287f7136e 0x251c2ff88290baa))) (q (q (w 0x1ea427b80711062 0xca63ef87c5009e 0x22dc32789ef0519 0xca4415814b048a) (w 0x251c2ff88290baa 0x1ea427b80711062 0x26bc3ef87c5009e 0x13e03884f70fbe)) (q (w 0x12da194c8e9124d 0x1c427b83fb904e 0x28c3b6404f809e 0xa3c3a580df11f6) (w 0x7ac457864f1a7a 0x98441185db08c2 0x20cc418804f0fbe 0x1db405388fa80e3)))) (q (q (q (w 0x13de20e842d1042 0x1c41048b55009d 0x20bc27b8d0289f7 0x1c4112874b09f6) (w 0x118402781eb1062 0x1f7c41982611046 0x89c115863480e3 0x185c34883c289ef)) (q (w 0x2c6450384ea8787 0x193c4cb814b09e2 0x176c130819b0522 0x166c4e3853089f7) (w 0x135c0e38ae48bff 0x912314c04f0bfe 0x6ac31a46758296 0xd43938691835a))) (q (q (w 0x2e22356c18f1386 0x16545d749b788c2 0x9140d7854d04da 0x194445b8997129e) (w 0x984104828f0c9e 0x17fa136c7df0296 0x9140d78ae509ae 0x193c32888b7129e)) (q (w 0x271e04b8a128bff 0x18a24eac6b70489 0xa3c4ea88b70e06 0x6540c8826d0bfe) (w 0x20ac0a586ad136e 0x31ac57687a91016 0x209428a85130a22 0x98441185db03d6))))) (q (q (q (q (w 0x14cc03887df1066 0x8b45aa426d809e 0x9b42ffc0e50e96 0x9b602780711046) (w 0x18a61368c1d1059 0x18a43d484fb1055 0x20cc41188250fee 0x17fc136882d0fbe)) (q (w 0x9b602780711046 0x17fe2ed8afb179d 0x361c16a8d3b0d7d 0x18a624088bf094e) (w 0x176c45787030bfd 0x8c37d45ff84c2 0x1ad412484ed0c52 0x17cc0ca81910d8a))) (q (q (w 0x2e2455b8711036a 0x17fc0a589f90b8e 0x1444414882b0902 0x118441287f7105a) (w 0x160413088230bb6 0x357c62d87a9105e 0x11843ef8c5b0f52 0x9b613680711066)) (q (w 0x1184563809711f5 0x208c3ef82610bb6 0x1e410181af03d6 0x3943a5804f045a) (w 0x208c419807104da 0x9b6240854280e3 0x17fe11f8b8509d1 0x344438682e10899)))) (q (q (q (w 0xb842ce462992b6 0x136e0fe857709b6 0xa3a0dfc1bf07a9 0xdd42b346ad93aa) (w 0x140a4dbc58d0b22 0xd1c08a49ef970e 0x15c41574115868a 0x11342e085bf0a0a)) (q (w 0x209c12c825f0eda 0x13c0f588fa93eb 0x28e60cd870a940f 0x22bc32786f70229) (w 0x13da08ac19b0bb6 0x209c2b586290626 0xc2c08389ee95cb 0x24ac64884ed0302))) (q (q (w 0x120455b87130d8a 0x96c3b68ae5105e 0x1c2c12c825d04be 0x1694027878d104a) (w 0x2bb63ef814b0a3e 0x2bee18586d50a05 0x1bea58cc6f31aed 0x13b446b8181003e)) (q (w 0x2adc38986c51256 0x20943fb882f0902 0x15ac5114b878296 0x97412d8b87175f) (w 0x66c41484890e16 0x235a5c3c82b105a 0x1db25e7c6311832 0x306606f8bfd997a)))))))) (q (q (q (q (q (q (q (w 0x120455b86c509d9 0x30be61787a8983b 0x30742f58afb1921 0x1b1435681b50902) (w 0x6540c8864f1222 0x27e438588af156e 0x20943fb8829022a 0x176c02781eb0f1a)) (q (w 0x4563ef814b1062 0x4542888a391059 0x13a08ac5db185e 0x97c57dc76d197a) (w 0x14446184c2f8fbe 0x169461781149863 0x45623088231056 0x1c4c081832516f5))) (q (q (w 0x3444417855d183a 0x13c6b8822b09ae 0x256a192c7df0296 0xa3c2398209074a) (w 0x2bc4352864f082e 0x9142838647116e 0x258c0df81af0506 0x361a0dfc2590bb6)) (q (w 0x1bec5bdc5eb0d82 0x1c4417a81b50d6a 0x20bc2408c1d13f2 0x144c4058325037e) (w 0x66c0ca8191105a 0x1fdc41484890e16 0x176c027878d104a 0x1ea40a581150b02)))) (q (q (q (w 0x1c441587df18b6 0x30c412c84611046 0x19a464841bf9046 0x2adc17886c51042) (w 0x2b944178481183a 0xc963ef814b009e 0xc4c29584f71a21 0x324227bc56b18de)) (q (w 0xbb436281b513de 0x120460e8ab713f2 0x1db412f84f7105e 0x202c0ca8191064a) (w 0x2e1c28f851315da 0x13c3c688251052 0x20ac3ef814b0b4a 0x316c3d481bf1862))) (q (q (w 0x208c2ed8461022a 0x13c4118c1900e2 0x332208ac47900e3 0x357c41641bf80f2) (w 0x2f5432a8c84864b 0x1ada27bc19b09e2 0x19a61248247028e 0x27a235bc9c7009d)) (q (w 0x91c1048225035e 0x175402787df051e 0x27a617889f0938f 0x19024f8c1190ab9) (w 0xa44017864f1546 0x19060a585c51386 0x1ea2572c6551905 0xc9628d8513064a))))) (q (q (q (q (w 0x193c2f986b7138d 0x173c19286e30b8e 0xc9641887df04c2 0x20b4415819b0c81) (w 0x146c28986b78f52 0x1f7c1308325124e 0x307420b8b08864b 0x1ab41248d03012e)) (q (w 0x6540c8864f0be6 0x2e2445785c70296 0x14443d488291056 0x13c0f588250a2a) (w 0x20c43ef82610b9e 0x22bc3818d6c938f 0x173c03889c7105a 0x271e19287df04c2))) (q (q (w 0x173c5018ab51385 0x5e423d49c384c2 0x270c0c78a6308f2 0x14543d4882b0296) (w 0x20aa0bcc833104e 0x145c3d4882909ee 0x2b945ea44f78a36 0x24dc0674a038b9e)) (q (w 0x280c0d38727007e 0x1464414882b09e2 0x13de3ef84f71016 0x1ea40cd88e11385) (w 0x271c0bc882d09ee 0x1c43ef8831064a 0xb944e141799066 0x14543d4882b0296)))) (q (q (q (w 0x13c459f8d8a864b 0x146c405882b05e2 0xc9441685cf104e 0x13dc6af87a889ef) (w 0x1c44108325105a 0x359c0bc87df1066 0x13de0bc8071104e 0x249c192851b0d6d)) (q (w 0x209c6b3432584c2 0x20cc0bc84f7064a 0x2bea0bcc0710fbe 0x20c42ea87df180a) (w 0xc960bc807107f6 0x32d453584810cd1 0x1d2c2f1861d1ab6 0x20941478225043e))) (q (q (w 0x13c0f5878d104e 0xc940d081a500e2 0x1c4435a85c70be6 0x27821fdc5d50fbe) (w 0xa143b6858d0896 0x1bdc1fd825904be 0x1b8c41584bb0c9e 0x146428d882d1052)) (q (w 0x5e4038817b0a2a 0x20c42ea83250fbe 0x11ec17089f487f7 0x1204298882f0d5a) (w 0x1b144f484ed09de 0xbc42e38ab70be6 0x22bc40588290c9e 0x20ac28985110296)))))) (q (q (q (q (q (w 0x66c0ca8191105a 0x20c42ea83fb0f52 0x1c402781eb104a 0x63c3ef882102f2) (w 0x149427343fb864a 0xbc46bd8ab70d8a 0x202c41585d9105e 0x193428d882d175e)) (q (w 0x1ea227bc8210a2a 0xc941fd84f705ca 0x1c4474817900e2 0x144c19442e582f2) (w 0x20ac4d78640864b 0x23a4493851b0f52 0x1f7c038817905ca 0x1ea428d832887f7))) (q (q (w 0xfec192882d0336 0x5e6038817905ca 0xb960a5864311ad 0x24b2192cd3308f5) (w 0x14442ea882d0336 0x8b40818a171062 0x97c5cb8a270412 0xbc6b187a9064a)) (q (w 0x1f7c03c88fb01a2 0x1c40bc804f03d6 0x1d2c06b8bfc80e3 0x5e4027811500e2) (w 0x1df42ab878080e3 0x5e610a8764822b 0xc96445841d1085 0x2e64332830f0b65)))) (q (q (q (w 0xa6c1cc43298416 0x68c14943fb852e 0x9ce325827289ef 0x21e230ec33f1101) (w 0x190e40b8641867e 0x8e2325c2b913ad 0xfa2334c8af0c9e 0x16742cd838105c2)) (q (w 0x142e20e850a8d5b 0x1d0a35bc33f103d 0x1672371c9cd0f5e 0x1702117c577045e) (w 0x113415787af8a0a 0x195632a852891c3 0x23ee0d581ad0201 0x1c8249bc8650201))) (q (q (w 0xa3c0cc8739042a 0xcfc44149af8522 0x271e1788a429387 0x27863bd82711109) (w 0x199a4fac6651731 0x2002501c42b084e 0x29ae14d87f91512 0x2e62572c5db1045)) (q (w 0xdc2ee4aed964e 0x6bc5634afb8072 0x2e1e1408cde9613 0x2ff6406809b0ed5) (w 0x306624a84910b15 0x2de65018b79051d 0xa4c08182090409 0xc1c2014c2f830a))))) (q (q (q (q (w 0x30c620d8ab712d2 0x3512064c0270191 0xa040644c5b967a 0x273e4e7887c8193) (w 0x1b42659c3391a89 0x66c53a46d185b2 0x7642d74cb58baa 0x28e62ec8a3899bf)) (q (w 0x27a4a1c0651285 0x1de2002c0050c06 0x39c38d409f85e2 0xcfc3f6460381be) (w 0x8541d785909a47 0xae42554d338bb6 0x205c27888189ac7 0x35c6009804c9adb))) (q (q (w 0x1dfa6bdc2750c69 0x85440e417982f2 0x8546684d7d8f86 0x348c3ee4d81973a) (w 0xa0413f8c349b17 0x301606f8c048503 0x33526c7c4410b81 0x37c3b54d918296)) (q (w 0x6dc1aa85429b27 0x30162ed8c049b2f 0x1e6442f88031175 0x366e04e85e69b33) (w 0x32c26cec4d71a21 0x33e443e4d9f821a 0x1fc26d0c86f10f2 0x368e3f487ed19f2)))) (q (q (q (w 0x36963f8814b10f9 0x222c3bf899b1085 0x21e26d3c7f110fa 0x1fb26d4c7ed0296) (w 0x1c0c50849319262 0x36b607287589b57 0x20726d7c8610201 0xcfc6d8c7490782)) (q (w 0x20e40804db39146 0x36de1e087f09b6b 0x4026dcc2270275 0x38c38d4dbb8e5e) (w 0x222a071cd170e7a 0x1d1268bc75f0782 0x10b440f4db79b6e 0x36cc2394dbd8ed6))) (q (q (w 0x22ce4598db388d2 0x36fe3a480d90ed5 0x37063ac80d90ef5 0x16ca6dfcdbf067e) (w 0x20526e1c81f1ada 0xde41f74c27984e 0x23141a3830d114e 0xfbe54287110976)) (q (w 0xfc225ac4b50745 0x2a0c4404dc58552 0x22b43bb4dc7910a 0x52c43f4dc9822a) (w 0x22444414dcb8fe6 0x37366e388829123 0x31da6e7c2c90741 0xb6c1f8417582ea))))))) (q (q (q (q (q (q (w 0x1f826e8c39f0746 0xd2c3974c5598aa 0x486090855c9ba7 0x2b02633c4f118cd) (w 0x1dd40804dd589e2 0x104c22d84149baf 0x1d641d8882c88b7 0x376e508883e9bb3)) (q (w 0x37763a283b10fbd 0x1fc26efc5571189 0xd440e4de196c6 0x9f41404de38e72) (w 0x35d622e8d748503 0x232a66dc05519b5 0x174464148cb8bb2 0x2c4e2218b129907))) (q (q (w 0x2f7254cc4911531 0x3b46794bdd81da 0x315e0788c5699e7 0x27ba517c1c9145d) (w 0x3bc52049ef8926 0x142e2e6850a9483 0x2dfa670c0f719c1 0x17346a64b7f8bb2)) (q (w 0x32362328c8c9a9b 0x315a2b8c5711625 0x9844844b13892a 0x29d62ea8a749213) (w 0xca222ec45d0a15 0x319445643298b9e 0x284a285c819102a 0x40c0ff4c578166)))) (q (q (q (w 0x379e5e588d69bcb 0x21326f4c09b0ef1 0x63c6714deb89e2 0x14ee29d84ec9bdb) (w 0x52c6d4819d0e65 0x11ec58e83ec9bdf 0x325e64b87de9be3 0x331a6f9c09b0f01)) (q (w 0x32926fac8c31506 0x20ea6fbc479086a 0x37e61cb838d0572 0x20ea1fdc3fb0fed) (w 0x1f8a6fdc7770136 0x332a3efc7df075e 0x1d526fac8c31bea 0x37326fec829076e))) (q (q (w 0xebc4194dcd9bea 0xfbc43b4df590aa 0x380601f85de9bff 0x46253801107b9) (w 0x1cca1eec3430e61 0x381640b8e038686 0x33ac2c684bb1a35 0x4c40904ceb9b5e)) (q (w 0x157c45d41318aba 0x1ed42d7830906f2 0x313c3b847b584ce 0x91c5a7870e989f) (w 0x2b0a5a7c8b7121a 0x237c2a84e0796e2 0x2b6c0e383a30966 0x12ce0428365144e))))) (q (q (q (q (w 0x28921bfc37f055d 0x115c58344b38966 0x33441d78d188aa3 0xebc42748df8c6a) (w 0x1fc2704c883105a 0x40c4c347df8fbe 0x226c2554e0b8562 0xe841a682b10a86)) (q (w 0x824512489b873e 0x383e04d8c8c9c1b 0x29f225ac4b5144d 0x120444d4e118386) (w 0x1fa46ef87ee9137 0x300a709c7f30fda 0x228c37b875b0976 0x22bc1e0889f1a2e))) (q (q (w 0xe0c6e84c039b9a 0x2b6c0e380830a9e 0x20c4b04adb86ca 0x374611288a892c3) (w 0x1d6a70ac0af1425 0x1d643af87551bbe 0x11a464e8dcd044a 0x254c01f89de9bbf)) (q (w 0x155c4564e1781a6 0x1d643af87550eb6 0x300c45782250dee 0x38660728744915b) (w 0x15fc04c81891535 0x7143268c491882 0x71437e8a508133 0x6240298b2a8313)))) (q (q (q (w 0x1f7237ecddf0132 0x1f82528c33f0a36 0x37fa595c6831abe 0x1bdc60c8b2b1012) (w 0x158c5944b2b915e 0x230c0c8830d084a 0x8945c48ad51162 0x221443887ed0eb2)) (q (w 0x310600a87991006 0xd9c624c4890aa5 0x546208b2b038e 0x32746ef86fd0a66) (w 0x98469e4b2b88d2 0x1f7440f87491883 0x193c69ec33f0a36 0x2cae59586fd115e))) (q (q (w 0x22143f68c410eb1 0x22bc3278b2b1883 0xfc07146fd8dfa 0x28ec03f8cbd01a2) (w 0x11a445646fd8dfa 0x2cae0418a36915b 0x1d443ab84f11585 0x345c45188951132)) (q (w 0x161c1e083b9113e 0x1b6438186b50b12 0x22bc3888c03115a 0x264595458788d2) (w 0x161e37e8587038a 0x22bc3278d3d1881 0x2f6a2c3c5871476 0x22ea37ec991142e)))))) (q (q (q (q (q (w 0x1d437e48a39012 0x146c28546fd8b0e 0x1bf4457833f0dee 0x371c104898e8a17) (w 0x1e7c451450b8a16 0x21cc67e8c828dfb 0x319c1a2879b100a 0xef41dc84950aae)) (q (w 0x22b627886bc9147 0x22ee414882b0976 0x22b666588ad10f5 0x36842d18d4500ed) (w 0x6bc66e82090526 0x1504078829d091e 0xe7c1a688ad0a7a 0x2c3445188bb00fa))) (q (q (w 0x193c1de83af074a 0x22bc38186f70db2 0x226a451cab71372 0x22246fa887f00fa) (w 0xe9423488a310ee 0x1c4435a8ab71372 0xd345f0489b88e2 0x382403e839f10f2)) (q (w 0x226c4388cf11102 0x161c234850b074a 0x26403c81888a17 0x3722285c5870a16) (w 0x25c622489b997a 0x1e1c5b848ad8492 0x5a437e82610fb6 0x87c29483450926)))) (q (q (q (w 0x232c51c85890446 0xee445786d90c9e 0x350a37ec19b077a 0x21cc1308b890aae) (w 0x97438548bb90ee 0x199433380f30b46 0x225444c88c506f2 0xd1c60c88bb0976)) (q (w 0x1ad4111821f068a 0x373454286f70e06 0x226a45dc8af0e22 0x22bc45d86f701be) (w 0x22b244dc50b1c26 0x162c2d78b2902c2 0x17cc10f8429084a 0x373468186f70e06))) (q (q (w 0x200c3cc88af0b8e 0x9844408cf110e2 0x142c709889b110a 0x17410341618b0e) (w 0x9842ab846c9137 0x21dc3f488731146 0x1c4438186b5130e 0x40c1d082b1115e)) (q (w 0x1f41d2839f1136 0x5842c383af00e2 0x22fc43c446d8a16 0x40c23688711102) (w 0xe7c1d082b11136 0xe941d7807100fa 0x586285858702c2 0x226446286a71905))))) (q (q (q (q (w 0x22bc36c84bb112a 0x197a236c7110d6a 0x207c39d86a78082 0x2654111833f08da) (w 0x17ac3fa8d4488db 0x30644ea80ed0a36 0x6940d08b0d051e 0x193c37b85f3068e)) (q (w 0x171c19f8a851712 0x98429981eb115e 0xa2c23648a394a2 0x1cc2236c0e7132a) (w 0x11b6073846d037e 0x228c404886b1bfd 0x5842998a3b08da 0x20fa236c5870a16))) (q (q (w 0x1a0c20b877b157a 0x1cd2451ca851572 0x228c0dfc0e7037e 0x161c23688851476) (w 0x33244ef446d82c2 0x5423886fc9147 0x2f4237ec50b08da 0x40c33382050b46)) (q (w 0x12944c38345091e 0x2c3425d88951132 0x98420e8a10915b 0x22ee3f4883b10de) (w 0x1ad445d84711159 0x22bc388864f0e06 0xe8415883bd0772 0xebc038807d074a)))) (q (q (q (w 0x22b428d86b6915b 0x1f41cf83610dfa 0x11b41d283af00e2 0x1bf62c3850b02c2) (w 0x160c2d984df0949 0x1c4422e87030d6a 0x107443c8a8b115e 0x21c43f6883f04c2)) (q (w 0xd8415886fd110a 0x1f41cf83a1069a 0x11b41d283af00e2 0x5862c3850b02c2) (w 0x94a236c27d1a7d 0x70c4e844df8386 0x28e2285c0af02c2 0x124c65745879302))) (q (q (w 0x225444c8223043e 0x1ad44658c85068a 0x1c4451c864f0db2 0x231237ec4bb115e) (w 0x124c1dc83ef0ab2 0xd1c64288950dfa 0x22bc38886d90d6a 0xe7c03846fd8976)) (q (w 0x232a456c3a5075e 0x10641a386650ae6 0x30c4327825d04b6 0x1e544578a39150a) (w 0x1bf43f488570ffe 0x161a2b9c5a5002a 0x22b42b9883b0156 0x169437e805300b6))))))))) (q (q (q (q (q (q (q (q (w 0x5842858a13012e 0x271412340ab802a 0x18c42f989b5030a 0x171c1048287067e) (w 0xbc073819b132a 0x15cc05187768ae7 0x14c06f809701a2 0x284c055801508e2)) (q (w 0x28c46640ab8a16 0x15ce4568a850162 0x142c509805300b6 0x32f43bd450b8156) (w 0x2ae055850b01be 0x320a285c51b1029 0x168c2f5870b02d2 0x88c10f83790cce))) (q (q (w 0x225444c8995118a 0x1c4435a86d90976 0xd1c45786f71832 0x33622c3ca85068a) (w 0x9ec14781010412 0x137c03a8d0904b2 0x1bf63a588270386 0x96414782091c21)) (q (w 0xebc1e086fd09be 0x1bf6457864f0b0e 0x193c0d0834716f1 0x22ee457870b150a) (w 0x227c414822919b9 0x1ddc09188bb075e 0x96413e827b0202 0x21640e184df1a12)))) (q (q (q (w 0x1bf43ca87ff10ae 0x382c44d422988d2 0x1c404188ad0742 0x1ad42c383a5075e) (w 0xcfc28544df8e22 0x58411484df89be 0x2ac26f80af0156 0x8a6220841082c3)) (q (w 0x38c04989bf0121 0x7fc0688119007e 0x1640298051197a 0x284c1d789950412) (w 0x2fba028c0ab02c2 0x1fc068805b0086 0x32f43bb409380e2 0x3854049805101be))) (q (q (w 0x14605581611426 0x24e055807f1c2d 0x14c02d80af0ae5 0x36b2049c0510126) (w 0x2ac0288093037e 0xdb40e68cfc80a3 0x2a146188ac7068e 0x301404d8d75051e)) (q (w 0x22bc327825f083e 0xa3a049c8cf0d32 0xd9c2a940ab99be 0x28c3bf40e3838e) (w 0x219c403879d0126 0x284c44188430fe2 0x284c05880511c2a 0x37c65e877e8233))))) (q (q (q (q (w 0x206a028c0510232 0x3c42a141198572 0xd5413641bf81de 0xe5c08c8872839b) (w 0x88c27b4119871a 0x71c56c855283ff 0x2b642898bee84db 0x193c36f44df8106)) (q (w 0x17457544f7915e 0x15ce17888148a17 0x16428a8ad3172d 0x161e509805100a6) (w 0x1b7e02c805b0aa5 0x1bf607380e50e31 0x379244fc48119a9 0x6d437d48ad8412))) (q (q (w 0x263e3618cce9177 0x1c224c8c1af0ce9 0x261438449b584e2 0x20524c2c7b90f7a) (w 0x20624dfc83b08ca 0x30824e2c83f08ca 0x19d24e8cc6508ca 0x15c4c549df92fa)) (q (w 0x15c5834a179432 0x154a528c3cf078e 0x31da545c1c706ca 0x2af649180fd0506) (w 0x29ea36ec19b0db9 0x2ccc07d817713ce 0x10dc599850d086e 0x2e9a286c4611ad6)))) (q (q (q (w 0x2145f94317862e 0x3440218a3a93cf 0x16c5094a7b80fe 0x29ec493808517de) (w 0x9c449d4a7b93fa 0x2114232881e9587 0x2bae28b8a7a95a7 0x207c1128d6d1211)) (q (w 0x1c4233881d0fba 0x1464532819b18ae 0x10dc20b8a6714f6 0x23b436d892708c2) (w 0x10d452b8433055e 0xc542308aeb124e 0x10d421982af14ba 0x295c4938461062a))) (q (q (w 0x10ce53d851115d6 0x122c233c08316bd 0xd8e1b189d28917 0x2976332814501e5) (w 0x214066805b0969 0x1dba219ca7b0866 0xaba232c76b08ca 0x12d61e783cd10d2)) (q (w 0x1eec1388d1d12c9 0x10cc2e2888b0efe 0x33ac37c807692cb 0x21b4432886910ba) (w 0x3fc07c80fd10c2 0x26a62e289a88df3 0x21cc3bb89b510ed 0x2b4c4e88ac2936b)))))) (q (q (q (q (q (w 0x6bc08688da93a3 0x31ac2a68385137e 0x155449c85150a22 0x9c4549893b0c9e) (w 0x10cc524846115a6 0x35c384438588ca 0x22043ac888513c2 0x26fe0598c6c8e13)) (q (w 0x2742524c0db0e31 0x2ddc3b349d181ae 0x29963c081150e7a 0x299e2198cad0f85) (w 0x1dd413880d71275 0xe94460886d19d2 0x29ee2308439086e 0x29ec1b0898b1181))) (q (q (w 0x12d41e886db0436 0x10d623083c7086a 0x29ee2e28a6b0fe9 0x2b0e5668a110f2d) (w 0x29ec56183851389 0x24ec2b1856113a2 0x105c328894f0b66 0x194c453859104e2)) (q (w 0x112423280d71526 0x28fc4918ad31432 0x291410d85c5074a 0x11841e886db086a) (w 0x236a18ac31514ce 0xc5460943858366 0x11965058460862b 0x298249dc07b1991)))) (q (q (q (w 0xc54493846114ae 0x27161bd8a90862b 0x1c6a4e8c3b70e91 0x2c1a51fc0d701c2) (w 0x295e2448a4586ca 0xc542308b1d0a2e 0x93450b80cc94cf 0x153455e8c7708f6)) (q (w 0x125c24e80fd0a26 0x111c225892301fe 0x11e418a846114ce 0xa54420424d88c2) (w 0x155c6348cf110f6 0x12ec4d44115822a 0x27843bc877709e2 0x45608a88a104e2))) (q (q (w 0xa5631d804105bd 0xc7414a8a3f0229 0x45636d841708b2 0x21dc3de80d71151) (w 0x1b8c08a8781110a 0x2e0c28d86db0866 0xf4428b8513154e 0x11ec58e8479074a)) (q (w 0x456126831508c2 0x1ce406a819d1215 0x146c3bf82950f76 0x1b6c5c1831d1106) (w 0xf4450c8513154e 0x222c43e847b08f2 0xc5423081151086 0x86c28986f8822b))))) (q (q (q (q (w 0x11e41e884170db6 0x21a43e6851708f6 0x10cc23085c5022a 0x118208ac24d062a) (w 0x164208ac11512e6 0x1ec410d810d116a 0xe941e8851b0db6 0x120425d847b08f2)) (q (w 0x145c289885910c2 0x21a43e6885d10ca 0x11842e2824d022a 0x1c7a08ac3150866) (w 0x292439e419d8102 0x1cd40708758849b 0x26146e8870885bf 0x11e22e2ca65136a))) (q (q (w 0x304c08a84611182 0x1f3421a84788c77 0x10cc2308c130c76 0x251c36e4115822a) (w 0x145c53c8a6f1056 0xc5428d8a710a26 0x20c42198c13074a 0x294a21ac115046e)) (q (w 0xe0c2df827b0a26 0x248c49483ed0552 0x20840278435123a 0x10cc2308237126a) (w 0xc566098115062a 0xe0e18a8a6108c1 0xe0c1568c3d07d9 0x45608a8c13062a)))) (q (q (q (w 0x118408a8bb5124d 0xe0e5fe8248862b 0x10d608a8bb508c1 0x19431dc0af0199) (w 0x20ac538819b0bda 0x20c45398a7914de 0x23b421a8933009e 0xc5428985170a36)) (q (w 0x4542198461046e 0x12c0b9802c862b 0x31ec18a402d808e 0x284221ac51702e7) (w 0x143423245ed84e2 0x1436289817288cb 0x2c1c204840713c5 0x118423c8489086e))) (q (q (w 0x10d418a8115054a 0x33c2058330880f 0xb6c23c8173062a 0xb6e08a846108f6) (w 0x105459785c512c9 0xcbc5368a3f0162 0x1b8c16d802f0082 0x11e41d284390db6)) (q (w 0x118428b851b08f6 0x5cc19083150866 0xc5216dc4070a1a 0x101c286817308ca) (w 0x5cc47682da82e7 0x263208ac461022a 0x5ce07f80f90466 0x1fac3f685ed0fe5))))))) (q (q (q (q (q (q (w 0x242c53c42db8ece 0x2084493851314c6 0xa5439380d5046e 0x24743b6851b063a) (w 0x307c6c28aa71436 0x8dc49389351056 0x11e436d83df079e 0x454230847b07c6)) (q (w 0x10cc0b98a2081ab 0x11ec1f183df08f2 0x35606a811508c2 0x2d2a08ac861055d) (w 0x28fc1264237853a 0x1d1406b8766849b 0xc5606a88ae852b 0x21fc40f8c8d1089))) (q (q (w 0x101e6f98844865f 0x193c19785cf051d 0x92432388b70d32 0x10266ed883c865f) (w 0x102e2e485cb1105 0x2352219c33f1109 0x193c328890d129e 0x8945fe832f17a6)) (q (w 0x173c40e87491706 0xf3c1e883cd04c2 0x205c40f8813101a 0xcbe06a8417101e) (w 0x1daa21ac0d51711 0xf345c1874901ae 0x1186407881307a2 0x11963a680d70edd)))) (q (q (q (w 0x35404d82671345 0x904508450d85e2 0x1a6438184eb191a 0x348446788af0d92) (w 0xbc406a84f10b96 0x191e07287568b8b 0x217c1b884f90e2d 0x35342d9812b0f32)) (q (w 0x98458b8bd31422 0x196417883ff0afa 0x253c350890d0d52 0x15f606a84730d46) (w 0x36b2351c2610811 0x1ec48046db867e 0xcfc3f146dd9c32 0x3545848d048df3))) (q (q (w 0x1c5e49f8b4c8e13 0x1c7e15182a508a1 0x19d42768b4907fd 0x243445b82f10296) (w 0x2a223d8c0d5132e 0x38439547bb869a 0x18ba37ec6fd0e9e 0x1c5a317c0d5021a)) (q (w 0x1c5e3278651116e 0x370a3dec4d717cd 0x98438448a184c2 0xdfe4c5837e9153) (w 0x20d22fac0d50be9 0x26c38448b5989a 0x1904426470984ce 0x23064e18852916f))))) (q (q (q (q (w 0x1c5a485c33f1069 0x324c2cc471781aa 0x247622284491a52 0x21e43bd8da90a19) (w 0x1ec4381450d847a 0x1542a949279422 0x3232499c39f1253 0x21fa48dca111236)) (q (w 0x146408f49359512 0x1184197411f8b42 0x1c5c2788de8865f 0x66c3718d2f1212) (w 0x1444259850d04c2 0xf4420b8519002a 0x11a419783cf0b9e 0x1a8a197c0d5033a))) (q (q (w 0x2a4c328894f0a22 0x1d343b7822501ae 0xf3c20b832f1086 0x2182197c19d07a2) (w 0x98442e85f50a22 0x20e4409898b069a 0x173c20b832f19ca 0xf3c52b432f833a)) (q (w 0xcbe197819d0702 0x262c1a68a8910b9 0x2c8c45444619026 0xfc420b807b122a) (w 0x674197871f0702 0x20d42888c4a8967 0x12ce19784b3101a 0x1d2445080e50605)))) (q (q (q (w 0xc0e06a8915101e 0x328a286cdeb109d 0x253c2d9850d15aa 0x2132328c0d5156e) (w 0x36b2351c84f124e 0x14cc2be87b11b56 0x1a8e13086a30c82 0x2a8a38bcc4b1069)) (q (w 0x213448d88a1807e 0x15f2454c84f17ea 0x5445486410db6 0xc0c38b82610d46) (w 0x12cc2c083d70a22 0x6741d28533082e 0x12ce06a832f122a 0x12cc0ce838114ad))) (q (q (w 0x15342f989908afb 0x14542aa86a9002a 0x98407288ef08e6 0x1d2440b83030d47) (w 0xc0e06a8915101e 0x6bc1ff85f10ce9 0x15542a5854d069a 0xbc43d887030b62)) (q (w 0x1b6e06a884d04c2 0x155434ec69d1511 0x35456a845d0eae 0x5424486db04c2) (w 0x122418189150a2a 0x98432846db81aa 0x1b6c1eb83a5082e 0x12cc2448303122a)))))) (q (q (q (q (q (w 0xe94197857d07ae 0x1c5a328c417033a 0x1d3441a883d0d46 0xe9420b83030ca2) (w 0x15f41eb832f122a 0x3542598489033a 0xcbe6b884dc8607 0x2d3a259c2f10d25)) (q (w 0xa3c3278653140a 0x25f42ea822501ae 0x101c3c08845082e 0x3394445875f01aa) (w 0x6741d283cf07a2 0x2c1a2bec30310da 0x194643f84890f76 0x215440f85110865))) (q (q (w 0x2454422881f0ca2 0xc0c0ce8381082e 0x2b543af44338afa 0xe9420b843307ae) (w 0x6742be830310aa 0x1c3c3bc430381aa 0x2adc4b480d51512 0x175440e443381aa)) (q (w 0x19462ea88428afb 0x213443e8ab30ead 0x3544678a890d4a 0x1b6e56a87488d47) (w 0x2b52351c4170d45 0x35441a874d18a2 0x191e323884c8f77 0x105c3dd86a31512)))) (q (q (q (w 0x383c3b846a392ee 0x26c12f89a29153 0x21343b88d130296 0x37c41a48ef81aa) (w 0x35d43b549098ede 0xcb248dc80f101a 0x37c3b7432d8546 0x24fe0cd828c924f)) (q (w 0x248a4b2cd29096d 0x14445f74985879a 0x2a146c98433069a 0x544778977074a) (w 0xfc403d84170a2a 0x24bc4c28381065a 0x3540ce8303047a 0x20d4645876e8867))) (q (q (w 0x24bc4c289770866 0x6741d2823d082e 0x2eca219c0d50606 0x155400a854b0296) (w 0x22c43628515069a 0x344c4078ab71512 0x1d3c11280d5109a 0x105c42488530796)) (q (w 0x25dc227819d074a 0x264618184330896 0x28524d4cc890e91 0x13b41a6847f1252) (w 0x52c4d482f11512 0xe9454283cb0c8e 0x35455b86c5082e 0x25dc2308515002a))))) (q (q (q (q (w 0x112c22780d5082e 0x10cc0ce83031322 0x20e41e587ba9253 0x10cc225844f1252) (w 0x10ce0ce8303082e 0x25a442688a9101d 0x105c2308ab7130a 0x24bc4c247bb81aa)) (q (w 0xc0c3dd819c9153 0xcfc06f877a8f77 0x24a606a8a851b26 0x1de443c819b08c5) (w 0x105c49487ba925f 0x6742198d31074a 0x1f408e81608f77 0xa3c10482150f8e))) (q (q (w 0x66c35480150cb2 0x37c12f8b5108e6 0x210c41a876f107e 0x22a419683f10f76) (w 0xe94181823d082e 0x10cc698819d0702 0x2b3c3e4407d81aa 0x153c0328085035e)) (q (w 0x22c41a68555142a 0x203c42484171512 0x1d3c11280d5109a 0xe9442483cb10a6) (w 0x112c2198d31033a 0x476181807d089e 0x2a146d6833f0db5 0x1b6e06a8d31074a)))) (q (q (q (w 0x47436d8c3f0795 0x113c219819d082e 0x112c45a830300fa 0x1f6181843300fa) (w 0x5412381af1afd 0x268c34d814b0be6 0x1dc4689809b191a 0x3541e7880f109a)) (q (w 0x15ac28889ec823b 0xe0a219c07d0606 0x1aa435085f30f62 0x36fc23943838296) (w 0x24ba36dc0d50bb6 0x27c48d43838706 0x152c1a6870f07fe 0xe0c00a85190912))) (q (q (w 0x10cc36d86a1121a 0x96408e83d7074a 0xf3c2b583810f5a 0x105c181819d00fa) (w 0x8245aa409f81aa 0x196456282130f8e 0x36448b84730d52 0x20d420b83a50ede)) (q (w 0x15ac1c087ad04b2 0xf5c3a683cf0606 0x27c06a819d00fa 0xffc69c869a813f) (w 0xd3410482f104b2 0x263442e875312ae 0x212441c88131316 0xc0c20b809f089a)))))))) (q (q (q (q (q (q (w 0x1f41e983d7079e 0x1c2a03ec0d5033a 0x1754445409f81aa 0x714573411d8b9e) (w 0x11ec22a43039556 0x29441a686948707 0xe042888489160e 0x47422a84170706)) (q (w 0x11fc259438381aa 0x1c0c1a68997160e 0x1fb413882db0bea 0x1f743f587f30ece) (w 0x1b8c57a42db823a 0x2efc16d443381aa 0xb6e1c1841700fa 0x370a04cc0990605))) (q (q (w 0x2b721c1c0d5157e 0x115c1e3839d095e 0x115463e82db06fa 0x171c10a8aca85b7) (w 0x1a6e1e8847a8d2b 0x1f1a36dc37d1621 0x122436d80990d2a 0x211408e8c7d0a22)) (q (w 0x1dbc421807d0fc2 0x26606a845505b6 0x26406b869b0e99 0x26616d876f08aa) (w 0x105c04c8abf0811 0x21143b78271023a 0x154204cc0d505b6 0x211216dc39d095e)))) (q (q (q (w 0x84c3e944098b9e 0x9c46938a930eb2 0x115451e80988aa3 0x203c6d889a88133) (w 0x2a241d28b9088ab 0x1f743f58de1150a 0x2cb234ac0d50fc6 0x1b743f146db8392)) (q (w 0x1c2e672847a8dbb 0x105c08e809908c2 0x23dc35184548f63 0x25c351c34d082e) (w 0x1ec455b89690802 0x105c08e8b07069a 0x354288848908ae 0x22a61d2819c8f77))) (q (q (w 0x1b743f180d51742 0x1f451e87f3082e 0x213236ec7bb0132 0x15412b47bb9512) (w 0x33413c8157116b 0x1b7428a80a518da 0x6bc4fd46dd8132 0x2b742a98907135a)) (q (w 0x1f243dd834d0e22 0x246e06a84891096 0x18ca29ac0570a69 0x16c40dd84c302d2) (w 0x15540e5858d1582 0x236c0d7854d0afe 0x4344a786f7120e 0x2adc4578711042a))))) (q (q (q (q (w 0x14543d583030f8e 0x115c29984171086 0x1f84422878f106e 0x6ee06a84091076) (w 0xefc1dd8b1713e9 0x1d345ff8c9515aa 0x3543c788370ff2 0x15fe05288f68607)) (q (w 0x22bc4a7864f0606 0xc0e06a87e1156e 0x9e42ca89cb04a1 0x14d43de8db50056) (w 0x1f1c0e28a811556 0xc6c28a87ab0606 0x28f42288835060a 0x1f8420481bb153a))) (q (q (w 0x122422b86dd108a 0x26403e84170a22 0x16b45548b128377 0x264c36487030966) (w 0xffc1378697121a 0x35427882f10bea 0x1124672837e8607 0xd3437c8451888a)) (q (w 0x1fcc3f687f10606 0x105c3f387dd0fd6 0x2c6a29ac11d093e 0x96455b825312d2) (w 0x2dfa1c1c0d50706 0x253c327840111c6 0x21e455b88af12d2 0x20043cb885b10fa)))) (q (q (q (w 0xb3c1c189351512 0x105c24b85491706 0xe0e06a834d023a 0x2174430830310d1) (w 0x125c1c184508607 0x1146409870a8707 0x114449a83030e15 0xd3408e849f082e)) (q (w 0xc0e2228383160e 0x30413c815704ad 0x146416d85491676 0x1f404c81bb0a6a) (w 0xe042bf83f085b7 0x14d4181871f05b6 0xb6e03e80990376 0xb6e16d84571489))) (q (q (w 0x2e0c26882c7023d 0x24741bf8d290a8a 0x47e2228449079e 0xc0e3ee86f90fd9) (w 0x2152054c0a90f45 0x2efc181437f8a1a 0x1f40dd8099023e 0x55c5ae411f85b6)) (q (w 0x242c41c870a85b7 0x47c1c1c80d107e 0x1f8a08fc1bb0132 0x1f743f6833f0e16) (w 0x30435143f18fce 0x6ec58383f10152 0x115c3d8807d0132 0x2641c1811f0912)))))) (q (q (q (q (q (w 0xd9449940a98376 0x3062448303079e 0x2945d4818b16b9 0x2a403e80c10a3a) (w 0x26604c81bb023e 0x2d8a054c5cf1859 0x2932060c7e31c32 0x4343e9411f842a)) (q (w 0x1f9c68541bb90e2 0x1a521c1c07d0132 0xfc648987e301be 0x1d9c22783cb112d) (w 0x2a24060834d07e2 0x1fac3f384170fe2 0x1a72060c9130fba 0x34e21f8c7eb0912))) (q (q (w 0x1d1435482590426 0xe041eb84730f5a 0x1d9c06f8417074a 0x348a222c0d50fc6) (w 0x1f8c3df844515de 0x2bf2222c56b1226 0x1114227844d0792 0x244c060856b07e2)) (q (w 0x1f843f38099082e 0x30603e83830fba 0x20e443485d508c1 0xfc606a87108707) (w 0x26420b83831a15 0x111606a8a748707 0x32d403d88a30f4d 0x207440c84551b26)))) (q (q (q (w 0x225a224c0d5101e 0x1a844948db3074a 0xd3465a88af109e 0x22dc06a89771512) (w 0x114428c801488a3 0x332228c0d5082e 0x323404b8aff1286 0x2a241a68ab712d2)) (q (w 0x213222ac0d5082e 0x114422a877901be 0x230438b8977042a 0x30420b84490132) (w 0xc42228c5110706 0x115e3e483118a22 0x11461c184510f86 0x1c440c78ce3023d))) (q (q (w 0x20546868d9314ea 0x25dc407881d0f86 0xd3456f446181aa 0x143606a8a89150a) (w 0xe401b83b90cb9 0x1a940c284c108e6 0x194c32b88ab023e 0x85408682930c9e)) (q (w 0x4fc026453581aa 0x66429884dd0e66 0xc1420b8535031e 0x1e5c00a831d0636) (w 0x21bc43e80d510b6 0x2fba09fc4170a1a 0x11541a689cd00f6 0x1de222ac4171512))))) (q (q (w 0x4fc22a854581be 0x4fe4bb84171236 0x137407a80af05b5 0x20d406f8535031e) (w 0x1e3c3b788431076 0xc14060813f106e 0x145400a846114d6 0xd74229831b065a)) (q (w 0x25dc20b80990912 0x4fe06a84510706 0x1f243e880df0a19 0x118409f87c70eca) (w 0xcb44bb8515002a 0xd74229831b082e 0xe0c04c84510912 0x13f81aa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19949415999091713996046342),(6,10847144907794660253719),(8,487301631484064890391735115939970007236679),(10,11677712430),(21,73450729886136926427529384),(22,918820095622496392),(39,117660227911766),(40,74962256289190917616443486),(56,14362820694),(59,114852565094406983399596124),(62,8966113035201688485947),(73,174243349237442104375855337083061368258589),(76,9298253509369731408078),(79,70372771102752),(84,16913399937),(85,940931148645387671458032295968),(86,990912328102273181),(96,73450397984372232077918390),(100,9335043388333347782801),(106,95),(113,133605831172279),(121,14905419600110310195234),(137,10846928735012546469894),(138,1080980472493310064),(139,11745312913),(140,6937183316948720518830955654995990),(142,16913465473),(143,1042418960044743255793500348454),(144,1035929081647317160),(148,7302553858654636807934968194465862),(152,1035929081647341742),(154,9187577558973266985127),(157,1139547609419415733),(158,136905573990569),(159,5030639293410642034517436783837340),(168,10994520702001000833034),(169,2150183021712667094620374800023562),(170,10994736881380184383498),(176,41210936217144999611353542500813619232),(178,25942769225122153478127861994331950864809295323162),(185,136904567079064),(186,1139544862250991793),(188,1116992773615460380),(196,8966153550553756844182),(203,13577348635934796931113),(206,16309223639),(220,34458075451054643992690728),(221,8855473083357954695207),(222,69823878640316744065187990),(223,203417369329699),(230,111829881547431942942285874),(235,1080987068085690422),(239,38689869402176441069002778),(244,1121523863249158325),(254,1139547610493149365),(255,11806492734449621663761),(256,1072111691360620170398830813226),(263,123617129618052973334986786),(268,109411956121223638827786285),(276,1139531116342124698),(279,1139547609419391129),(280,1121523315305160857),(283,3911169165216524091398),(284,11806492698715896414225),(294,85772108693537),(295,846779546632380586),(298,120409141239978),(310,1094501168456327342),(313,2515266397298923014271456770277404),(320,1139514620849135674),(330,837755302798901281),(336,14794739153262386675778),(347,4722789854223926640666),(352,12027664488512367419398),(353,12027736546106405347334),(354,1121523865061097589),(357,1035946675981107400),(358,126458401571015),(366,8597218685024632193230),(367,1080947483117223969),(370,32340979549718945017839630),(371,6937391252185562137352696987500616),(375,9187505493132153921738),(377,2028466291749516073564784185065478),(380,12175256455500821782538),(381,262473514573395310948597170186),(385,1080987069697179706),(388,1630361895557636173),(392,1040431575990919222),(393,1139544862318100653),(394,3383424),(395,130306893635789),(402,9298276025712023183453),(404,34712057819312087065511462699179299030122759577634),(406,1008927827197239452),(407,614091105973944417241416212620),(416,1080987063388069905),(427,549957784193497929607120731413282958934050),(428,34458075595187426402336840),(429,6937420966373282454330931436748870),(430,1139544311555875029),(431,626472924476876542457144828104),(433,120960977658043),(443,819733753772818478),(447,1135039062525976672),(449,74962366947158258498592974),(450,11437526324480443850790),(452,63145348290971402350547985950191345693),(454,12618090910408166268950),(468,10537345166),(473,122408203798455938494070850),(481,2434136767347830231678982132613144),(484,1121521666105204940),(485,1026940026482163865),(490,1139544311555596466),(493,1026944424662892697),(494,1035907086716551247),(498,1761437),(499,1117015867454570701),(501,1117015867454570648),(503,1427416492866838577283415079489927483971092512),(504,3440768),(507,118207567044679),(508,12618090910408166268998),(509,1540348726613663766),(515,9298140883638609731611),(516,138553095888986),(517,136355549028477),(519,990912328102002771),(536,2515266406971510306941989988876316),(537,9150404799263593168928),(538,68723436552224),(541,1139536064883155144),(546,66524144861216),(548,5030631860632250173869090109243447),(550,1139536064882999453),(552,5030639290388327485480863847071900),(554,23112760263492200626341218554629382688899246710839),(555,1040454671439355958),(557,76170591763467142023053466),(558,563013731606028348),(559,12618009843415447429145),(561,3579078226248215167005),(562,981870490875019297),(563,133605092802743),(566,16980074653),(574,136904298954905),(577,11142099159290017587238),(578,194621209362531),(579,194621209395299),(580,1884387),(581,124808999780535),(593,15101288653),(601,109412398870107956041179215),(602,8302012232500166361208),(603,139104932888801),(612,7627077366491404415415201427030088),(613,1621361843598311464),(614,13282196226605859799080),(621,626472924366146514227314466984),(622,9150670557825929183400),(623,1085493968463388846),(635,626464155521392693811075285024),(637,2535581007247792759327057645002784),(640,2515288693821595256373964144181282),(641,13429788193594314162220),(644,1139531665762648237),(645,14161477815),(646,313095504748321699057921455894720135421984),(647,138554371711148),(659,38690090848692412147499040),(669,109412029908191688335450154),(674,85769021300769),(675,284757342233196325944452268046),(680,6490965339399124697388582078513181),(686,12349530278),(690,13724918087124272185396),(691,13724936101522781667380),(692,13724936103172250435636),(696,9335147007962980720844),(697,8486430074260350001227),(700,9335169527061367193780),(701,76473708765688919074701484),(702,136353267327054),(703,118210050629785),(706,63145794043468081231188187460934246448),(707,9150620989088137486430),(721,15089945614031377539106),(738,37783101309053563839307835),(739,28992077918),(750,1751936541212622854),(751,14698127502),(752,1769950939722104838),(753,14315123789751604543522),(754,282280554242613596177798856738),(755,1823994135250550790),(756,1842008533760032774),(757,15089887040847405711394),(758,14020088508102268911645),(759,9335174027911947329752),(760,2842939),(761,3547451),(763,3186959),(765,3318031),(766,3186967),(767,60487216347533177735584826015986638892),(768,3186971),(769,85771571437601),(770,3318043),(772,3514653),(773,3547421),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,14499591248083033849922),(780,3187043),(781,1261721),(782,1090003058870198351),(785,2150183023526277184971203076702218),(788,76473745663674069051441309),(791,4722830383870988599310),(792,3547439),(794,963869287847886934),(795,1914089222441615402),(796,163354646046384696539016463816118745096239),(797,1532054),(798,837769589873303595),(799,3547447),(800,131948509667407),(801,131955220627553),(802,11843327642267988451354),(803,123155503726625),(804,14020088512500852293692),(805,108202661326189092844003375),(806,1859759),(808,136354072633434),(810,11843386218203491139632),(812,3547457),(813,3187015),(814,247613398103517356855681695750),(815,12282175630),(816,14647165200672710262850),(817,3318091),(818,14942313105852063088706),(819,15052993570294320398402),(820,4722789852024097996817),(823,3187019),(824,12212194965348715659298),(825,1441220604195176496),(826,11585037196439035723823),(828,120406858768467),(829,3481935),(830,3514703),(831,3187027),(833,563003285842886688),(835,3449175),(837,3514711),(838,1544761063621574670),(840,8892294512816187121750),(841,13356005721448725102666),(844,3514715),(845,15101255833),(847,13208413748962376736809),(850,3514721),(851,113811735650449),(853,11585118278274758623261),(854,75264635291046463315312792),(856,3383655),(858,3449191),(859,1135020364117450849),(860,2170475350252355925755882562535503),(862,37783396497502685851615326),(865,139104597278893),(866,3416427),(868,3481963),(872,297140974715045566830390820916),(875,15101173917),(877,133603213557914),(879,16309305499),(880,11621966739224950030378),(881,136351656902713),(882,287236849347309189185243791398),(883,287236849716500806075570077743),(885,287236849347507371761057022026),(890,1950129011422593056),(893,255045873673483133110347685898),(894,123155504037921),(895,8486331036855090684078),(896,134156728017106),(898,2292159902540046336915620455915554),(899,13892796561),(900,73446966471072129072193565),(902,1139547611231649980),(903,104575551798932480008347677),(905,28455207006),(906,38689869442725882091987023),(907,1080987070501699663),(945,927841585306451985),(961,927841586380546102),(977,133603280773274),(982,76473561110659443088392348),(983,1139543211641512124),(985,8302030241399103266870),(986,19084608424911073897227272737965378333444705984738815713230877),(987,1080977172481187894),(989,67704568697298251298783311),(990,1121528812863414441),(1007,9150593984536695742522),(1094,1094495120471548102),(1095,15200693644017212915800),(1096,1117024662808625249),(1097,1117024664017289336),(1098,196819561537603),(1099,118761685926041),(1100,196819561537571),(1101,116010759012502),(1102,9150621011627119288416),(1103,109412029908202684592807978),(1104,11745239067),(1106,626472924476876542457211945160),(1107,3449209),(1108,16309215321),(1110,824256598410469415),(1112,4722911482202540408888),(1113,5030631855189759344536765025976352),(1114,102815746965655),(1116,1532057),(1117,19109741775205299105091099539819257866),(1118,3481959),(1119,38689869460746878073749542),(1121,4722911475605470642232),(1122,4464634545523806421080),(1123,100615380738099),(1124,11142297321521979711530),(1125,1441214006924009504),(1126,8855419025868775497821),(1127,28723642462),(1128,1080949679992578107),(1129,100617260548135),(1130,517286689427102108695301729244003095109658),(1131,11142315338119512449038),(1132,118209782169742),(1133,1396182408629731366),(1134,11806492700365767835677),(1135,74961665921321318558793817),(1136,76473450448206100000374941),(1138,139104597016747),(1139,38687840102695747849551898),(1140,16980386011),(1141,1139547611231568050),(1142,15101141145),(1143,4543799555340538127464588053536815),(1144,16711950489),(1145,1121530463808848073),(1146,14429659278),(1148,4237315833064303522959802078134545244209348674),(1149,1085492866602901649),(1150,13892968602),(1151,819733752497750062),(1152,1286294),(1153,103367400792108542938767439),(1154,9187577554574884929689),(1155,3449143),(1156,1008926173768138785),(1159,2596388618048186549767876863672352),(1160,3416379),(1161,123157785616442),(1162,16913268865),(1163,123159933100122),(1164,42041784876348427154792627861454028955),(1167,16980385997),(1168,139103523578009),(1169,1139536065151606984),(1170,1139531116141191322),(1171,981870487184031777),(1172,72543149938068035941924952),(1173,3481903),(1174,38687840089184949303033870),(1176,8855274904080005603375),(1177,1094498968762245330),(1179,1089970077414260850),(1180,3383607),(1181,118209245290641),(1182,38687655585709916623675414),(1183,11806492730052850417711),(1184,16980418780),(1186,38689426680315922522431502),(1187,1117010367546572857),(1188,1040432131183337622),(1189,9335079442422691348680),(1190,9150593984536427307062),(1191,3416445),(1192,1117015865104793657),(1193,113811198787734),(1194,14315123807345938333762),(1195,16980418748),(1196,1135006073687965820),(1197,1139547611231617208),(1198,133606032556210),(1199,16309330098),(1200,120411020517559),(1201,1139547611231699122),(1202,139104932864216),(1203,1794198),(1204,3416411),(1205,2842967),(1206,9335174030110500782264),(1207,136353804197974),(1208,1139547611231748312),(1209,139103523578056),(1210,9187528005075795230806),(1211,16644833409),(1212,8486484121853924925523),(1213,8929260079443331440723),(1214,138548934582331),(1215,563001633689305117),(1216,1035930179346415677),(1217,1089973374874959933),(1218,9335079445721964552407),(1219,13208413754460270542886),(1220,1008869545362612320),(1222,16711983288),(1223,9335151500564874297500),(1225,3481969),(1226,38690090848697360352739384),(1228,11585037196439035699226),(1229,94905289007702009469853725),(1230,8486484158686758821927),(1231,3449203),(1232,14056981996249688064074),(1234,138554371571884),(1235,102816753819802),(1237,13872496542763753201720),(1238,8265118744350733107257),(1239,792356585258722914493660520480),(1240,3652689537967054733318),(1241,264949393987766175309473579014),(1243,7627107077052457967525339045756980),(1244,3416435),(1245,11142315338119445266446),(1246,35063091988392191936053318),(1247,14698381499),(1248,136346555850807),(1250,8117553800061904339148),(1251,104576695564622343550132250),(1252,111829918476942290041921591),(1255,1116994973847191595),(1256,7600743172038122463310),(1257,120960977617083),(1258,52174511276858908223245567086349860904),(1259,13208332681418425950255),(1260,31133455732197912253612054),(1261,1728666),(1262,11806492734450561318944),(1263,94909974701381909530165295),(1264,1135039057962598461),(1266,15369437304),(1267,1035948325248549047),(1268,109411771653779054783848495),(1269,139104060407989),(1271,307042983687456028022492430370),(1272,101167352111273),(1273,73148276912643758413807648),(1275,35063092006408789468790858),(1276,38689574254271261716135983),(1277,93698170950993854387904562),(1278,1794231),(1279,1878064824006098994),(1280,14429905038),(1281,123314123386407213708361757),(1283,963872585174687830),(1284,9298086821201158496334),(1285,139103322202328),(1286,131953073455153),(1287,131951059410991),(1288,14020088508102268911676),(1289,1499290),(1292,1026944424662982860),(1293,1121521666642092236),(1294,13651113095330943262770),(1295,136351858401432),(1296,1026944424931451080),(1297,16376553698),(1298,1507511),(1299,1499302),(1300,113643749955257344492765209),(1301,930969599781064652067789275161),(1302,125359426822348),(1303,134156727574702),(1304,833265998702715032),(1305,136904768684149),(1306,136903694032953),(1307,1035928531555958934),(1308,508958438966288416),(1309,15436538030),(1310,16711950551),(1312,2028404386284037923462673126735878),(1313,12765709902292852490266),(1315,9298280542513307254996),(1317,927840490828922958),(1319,1080983767000760399),(1322,1269902),(1324,1094477526070542490),(1325,132506990739505),(1326,145657470096019569166547280476480911769634),(1327,139104060383445),(1328,125359426855112),(1332,8117553791813956362419),(1333,981855093685608515),(1339,76473745663674071132086487),(1342,118209849516210),(1343,8966144560948835467414),(1344,1094498968359362743),(1345,4612231017210527285304),(1346,4722803383716721393696),(1347,4722789871818260496410),(1348,4722848418613416312911),(1349,133605831139511),(1350,247615514018881117783834509318),(1351,1121520016703504534),(1352,990912328639299788),(1353,1441220603993653277),(1354,7505387856700126030729720984199195),(1355,2028466291749516060052333485178886),(1356,297137347494716228791800496162),(1357,134702725243050),(1358,1121529913046163637),(1359,38689094629935189449990173),(1360,1040449725517127830),(1362,13892763793),(1365,1099011914909311159),(1366,120960977592525),(1367,4722789847626051567654),(1368,123314123386402266375880770),(1370,221199),(1371,27918336094),(1372,38690238350587407785787421),(1373,921139219441970303187357958226),(1376,4722929496601989464156),(1378,1441205211099496473),(1379,4722789854223926706202),(1380,4722789853673566847002),(1382,2535600816102142132265419658395682),(1383,4722789852024635015190),(1384,38690090763120168722120729),(1387,1121530462130856089),(1388,126457998663854),(1389,9150679558429120848024),(1391,8486470663288825380953),(1392,136904298954967),(1393,120960977182803),(1394,123159664664662),(1396,13208413754460270772294),(1398,16617317549040808312412351615981707298),(1399,1121530463808970968),(1400,1139547611231781084),(1401,130306826453197),(1403,1843289),(1404,1843293),(1405,14351922710003631538191),(1408,846779546229653676),(1409,120410416062609),(1410,1612345298024734790),(1413,1121530461929537689),(1414,1441220608355901472),(1415,1121521666105114777),(1417,37783396502000237560561704),(1418,9335169527061703000269),(1419,14020966716625668972576),(1420,1010270902270517682980094640178),(1422,1843413),(1423,9335151509363786260680),(1424,1040450275608510671),(1425,1228827),(1426,11806425144171730042905),(1427,122407429021691294494851138),(1428,2454431560583041301546289728946210),(1430,102816284000410),(1431,14161502382),(1432,940873120095320660024565923891),(1433,9335169527061367455961),(1434,76473745632148873740386504),(1435,14315123789751940145186),(1436,1139544862251253964),(1437,103366643826845),(1438,15089999657227509891106),(1439,316950432973840415854866948125),(1440,1139544860908806301),(1441,2028456387322359838346025126608906),(1442,13355924648406880313355),(1443,282280554205729115779860144172),(1449,145657470096019569166547312004427082432546),(1450,16308961463),(1451,11806479189566281744401),(1452,12175256455500821782571),(1453,13355929156955920785479),(1456,127008023109787),(1458,14698561741),(1459,1625835751646248966),(1460,2271889873848535090615370251567138),(1461,284758853980834210783664201807),(1462,1855553418979311648),(1463,1163287),(1464,2535581007851665260734022372622370),(1465,1261591),(1466,221207),(1469,487304290122605574901487157182466651111458),(1470,940909693458729988909940834361),(1471,517282369375258677201055587897399556145186),(1472,127008090284233),(1473,1026944424931295389),(1474,1639378441600868396),(1475,1139543211641249949),(1477,1433745),(1478,1094478076094898330),(1479,10066550799),(1481,503638508511097500995821946896978467684418),(1482,11806492700365566509081),(1484,14905419600110645796898),(1485,916177787583101432530488442964),(1486,819754099772031030),(1487,113812004118673),(1488,4612122919274464084000),(1489,120958493655094),(1490,222108463186019),(1491,14765744330),(1492,12550643854),(1493,777500098112323837167787278395),(1494,563001634427650090),(1495,139104933011682),(1496,27506309415048039130251290),(1499,9335079442422691332250),(1500,1666466566462398514),(1501,2028466291749552967052931604471842),(1502,120960977584332),(1503,1761467),(1504,896344759033901351275193958474),(1505,1247046469598402444111371694857565554346160134192789567782743683227720),(1506,1794263),(1507,136901546647641),(1508,1139544862318362829),(1509,1261583),(1510,136905572950073),(1511,15975555966604409176111),(1513,11806492736649853075488),(1514,1441220604195110944),(1515,1139547609687875765),(1516,12617998506),(1518,247605539200129040543652315146),(1519,4722888963654916227154),(1521,120410281820243),(1522,1121521666642108633),(1523,1121523865061089449),(1524,1121523865061040297),(1525,1237134),(1526,114852675792886373519163437),(1527,1035946125889749142),(1528,8892303539259110441160),(1531,1094498968963571890),(1532,411077715929231053555777641852316439298054),(1533,11437499272096421175334),(1534,8043708243427744768027),(1536,128107534688406),(1538,436900844861259805),(1539,14698569870),(1540,139102919409821),(1541,8486511180284925698087),(1542,11585118260682304167978),(1543,1228949),(1544,837748703112060986),(1546,1026944424662507673),(1547,927843787484307514),(1548,1693423836756484184),(1549,125907906732129),(1550,38689869460746878073782314),(1553,12550643862),(1554,1080987069697146934),(1555,1080990368231374945),(1556,871548477895258300936769241117),(1557,1121530463204548777),(1559,6491118844266153752427700827717646),(1560,4722803383716654194714),(1561,13577380161132188991535),(1562,837768498281513018),(1563,19949416053143706691256326),(1564,810742502202220602),(1565,120409074057386),(1566,1794201),(1569,12550611086),(1570,12282183833),(1571,139100771688618),(1572,133606099534002),(1575,9150593952648576835612),(1577,1080977172750008378),(1578,8265123232005697019962),(1580,139103523578071),(1581,2535548817784198423396314847182882),(1582,125359426822301),(1583,131956429406352),(1584,120410617790618),(1585,8744783635362990448843),(1586,9298248997517256466510),(1589,1974499),(1591,1139547611231781052),(1592,8486321992267675230262),(1593,8486321976872633163830),(1594,118759470399542),(1595,1139544862250991788),(1596,1466522),(1597,1794254),(1599,1135030815786868892),(1600,59822521210098784730603259450071048264),(1601,13577348635934797389872),(1602,13577348635934797389871),(1603,1139547610761617589),(1604,53332488683545),(1606,12765628834750780792858),(1607,990912328639144093),(1608,13355929156955920621615),(1610,436900844592824345),(1611,9150548933144977547322),(1612,9150548930945954291766),(1613,1117015863091470423),(1614,1117015867252736089),(1615,7896134288640320413774),(1616,8929233021562488823895),(1618,125359426732185),(1619,15101288605),(1620,1026944424930943129),(1621,8412728729038447386839),(1624,13208386729564038815782),(1625,123315045737123898500702274),(1626,4464621024276342235168),(1627,136904500322508),(1628,13208337187767973437478),(1629,9298194954321929101383),(1630,1499293),(1631,16308953254),(1632,101167351906446),(1633,1117005966950203505),(1634,1026944424662884552),(1635,9298276032309361516649),(1636,11745280145),(1638,1117019159009247337),(1640,1116991675178483832),(1641,846818694760842776950768074774),(1642,13355924648408021327914),(1643,1499278),(1645,12617998487),(1648,76171477315259724081848489),(1649,132506990280809),(1650,8412728729038313152669),(1651,73450729886136926427553966),(1654,1135020365459718257),(1655,124806650757288),(1657,247606446115881703097323814922),(1658,9150404784419448447030),(1659,108203325485551235583762502),(1660,113643749955257346237980728),(1661,1099011914909573335),(1663,123314603015258981706301506),(1664,103367622207080622914215958),(1665,4612231017210527318076),(1667,11437499272096421175318),(1671,287236849716500806075570118703),(1672,1139547611231748280),(1673,8265123242997524987979),(1674,136905641173177),(1676,1008905284121591904),(1677,1035926881885814886),(1678,9150620988537844391975),(1679,139103322177693),(1680,233104854622302),(1682,1139544311555645621),(1683,11806492730052850343968),(1684,16711983320),(1685,91282385702865980080119822),(1686,11807051172558286553136),(1688,16644964481),(1689,13872496536165609562167),(1690,1099011913835569335),(1691,15235121323),(1693,122408351372412926619615298),(1695,12617998493),(1696,2434178864865948503441732438204450),(1698,123315045737123898500644930),(1699,8296446401013628528566847202983970),(1700,1010195646232350740450671951938),(1701,123315045795672343192510530),(1703,102816082534545),(1704,1286297),(1705,411078048925814595148352666896638757109794),(1706,1914089222441812010),(1707,1121530462734844057),(1708,4612194984015730294826),(1709,125359426347161),(1710,113811198754843),(1711,4612194976866287083552),(1712,117658012532764),(1713,13208332681419566997542),(1714,142),(1715,136904500322523),(1716,117659489140822),(1718,1080977168656080974),(1719,963883577538953233),(1721,16980385949),(1722,12765583798204147130397),(1723,921139219441970303187357696050),(1724,10884029392041627942946),(1725,64684505060910222651138134),(1726,1117005969499996217),(1728,9150404814659709632569),(1729,132505513279574),(1731,891425031574052344718489354278),(1732,136904500322461),(1733,1080977172749623354),(1734,14020538874663015440444),(1735,1139540462795194525),(1736,109411734719758510718410799),(1737,927827291655487521),(1738,4125806661722910743014263376384913609589063714),(1739,111829881506892948957519927),(1740,594245071879327059109264850984),(1741,122407096840672632358789126),(1742,9335174031211085889705),(1743,108203104088588605979025455),(1745,7626800101776549144912080545464376),(1746,1116994970222714923),(1747,777502516148421481818412220463),(1748,1080966172666880043),(1750,1080947480969617441),(1751,1080962878159519856),(1754,981883686357368922),(1755,9150422813660022513722),(1756,1139547609419407541),(1757,810742502202146832),(1758,9298086840441269624910),(1760,8855139800492855271457),(1762,9150593986187239162008),(1765,1135009369000632363),(1767,1040450275608486038),(1768,36574175471422334178689049),(1769,125903745982561),(1770,38690238436166247341867100),(1771,810742502202245148),(1772,8855401009271242760281),(1774,7896044216647773003834),(1777,9150512881256066572303),(1779,11142527033691016134703),(1782,132506989699121),(1783,72542412014223955658661931),(1784,1117016417008943256),(1787,125359426855065),(1788,6937153602757642903437406078885910),(1789,8486484144393913065499),(1790,8486466127797655748697),(1792,120408268578961),(1793,79172421369935),(1794,113259362263146),(1795,2329668603827925542803029412029136331589442111276283396130),(1796,9150666047630171045977),(1798,1499193),(1804,837753100084658209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2519408 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265216dc4490f85 0x213c3dd834d15be 0x25dc429884b12a2 0x1434320444981aa) (w 0x118638b89770892 0x105c22a85450891 0xcb4230890912ee 0x114409f82db0132)) (q (w 0x75c20b80c10706 0xe0c20b813f05b6 0xb6e6c9880e827f 0xcb63bd80df109d) (w 0x30409f846d0131 0x112606a88b2827f 0x2592228c0d5150d 0x24644ed4455879e))) (q (q (w 0x1464244835d0a96 0x4fc22a856b0182 0x3042b58a2f0132 0x258a1aec099027e) (w 0x166426884890392 0x15ac13e89570792 0x9f44ab844d089e 0x264060813f06ba)) (q (w 0x122c2578bee8183 0x2b6c1b280751516 0x349a03ac0c10706 0x1fb435482590cb2) (w 0xe0428884730f5a 0x146400a819d074a 0x26403a856b082e 0x1f8c3b380df1226)))) (q (q (q (w 0x243a09fc0d500fa 0x12242a5834d1152 0x105c3b380df027e 0x1f843f582f10ad6) (w 0x115448987e30fba 0x35403e809900ea 0x12240fd8962827f 0x256c2cc84d11802)) (q (w 0x4fc227844d0792 0x26403a856b0182 0x34d203ec07d0fce 0x1d403e856b06ca) (w 0x207203ac0990182 0x3541c9407d98ca 0x30606a84728133 0x100209fc0d50805))) (q (q (w 0x3541ff41fb81aa 0xe0e06a839686bb 0xe521c9c0d50731 0x354202439581aa) (w 0xcae06a832a872f 0x2a121ccc0d512fd 0x35454143ff81aa 0x100e06a8ace8803)) (q (w 0x22c2202c0d515a1 0x35435e444d81aa 0x118606a85c688ab 0x233a239c0d5156d) (w 0x354389448b81aa 0x143606a86ea895f 0xd6a29ac0d51591 0x3541c4435b81aa))))) (q (q (q (q (w 0x152606a8b3e8713 0xb9a00ac0d50029 0x3544fd42e781aa 0x17d606a8bac8b8f) (w 0x1c3a319c0d5153d 0x35445f464181aa 0x195e06a8bde8ca7 0x231234ac0d51929)) (q (w 0x354560469781aa 0x1a8e06a8d028d3b 0x3482354c0d5158d 0x3546ac46bd81aa) (w 0x1bae06a88d48dbb 0x357a37cc0d513f1 0x35460e470b81aa 0x1c4606a8ba08e1f))) (q (q (w 0x2512389c0d5155d 0x354618471781aa 0xade06a82b68e3f 0x32d23d3c0d51809) (w 0x35451c47ab81aa 0x77e06a81de8f63 0x26521f7c0d507dd 0x3546ea47bb81aa)) (q (w 0x228e06a8df8906f 0x230a454c0d51851 0x35455c48ab81aa 0xfee06a83fa915f) (w 0x19a22c3c0d50b0d 0x35408c466981aa 0x14606a80508233 0x149a0b0c0d502c1)))) (q (q (q (w 0x354049452781aa 0x35606a84f68127 0x222227bc097072d 0x22c643285cf096e) (w 0xe0a452c9411149 0x173c41948b38d16 0x22fe2e787d8916f 0x21da460c5cf0ebd)) (q (w 0x173c43648c38b9e 0x4343468382918b 0x2f8c04c468d80d6 0xb943438097080e) (w 0x1fcc0c1897d0c5a 0x2292172c87f1b96 0x207a452c56b11e6 0x28c429848cf8b9e))) (q (q (w 0xb9467388be91ab 0x63c00a88c30d1a 0x23ec39d42e58b9e 0x23142e782e5006a) (w 0x233c15c8015074a 0x164c2cb85311186 0x31ac28a8a230ade 0xc6c28888b70a26)) (q (w 0xf8c50d8b831182 0x11e4458847b07be 0x288a172ca3d118a 0xb942b7c56b18d6) (w 0x17c4320468d9162 0x8246ab45f18492 0xeec1df86668c83 0x230628c8014917f)))))) (q (q (q (q (q (w 0x1df2461c159126d 0x602471c88904e2 0x2cf405548f3824e 0x2fba055cd450bd6) (w 0x4bc54c48f795b2 0x23ce4798d529213 0x242e32c8631185d 0x3cc105825b0519)) (q (w 0x42c0a181490bce 0x18c40c28183020a 0x24043be490d8cb2 0x3943ad807301be) (w 0x246623c8850921f 0xc54381491b921e 0x248a497c5b3123b 0x243c428886511da))) (q (q (w 0x19643818b7e926b 0x173c1308461062a 0x36c654877c9287 0x1cdc487885110ca) (w 0x61445687d4928b 0x1964318890d051a 0x1ee43f7819b08c2 0x33240578059005e)) (q (w 0x218c03980d1019a 0x9c42e7879b100a 0x22244a28d510efa 0x28943ea48ad926a) (w 0x221c104821512cb 0x243c428847b07c6 0x262e18a864e92ff 0xa32009c01309b9)))) (q (q (q (w 0xcbc0c784dd9316 0x9c418d831d12fe 0x11ec3be83e307b6 0x22b444088ed1ab6) (w 0x24d444485cf128a 0x246c487885110ca 0x3845c58736865f 0x2692456c32f0eb6)) (q (w 0xb840268531004e 0x11ec2258b8305c6 0x66c440802788f2 0x21940c788ad0f72) (w 0x1cdc48788510dae 0x1d6c06b877d01c2 0x1b5c01348ad865e 0x243c6b98850804f))) (q (q (w 0xcbc3ad80d70efa 0x96469f87ee9237 0x221c112828d0ce6 0x173c18a864f1b12) (w 0x1df4432891b1112 0x2144197875b01ae 0x14d2197c8ad121e 0x175406a48ad8296)) (q (w 0x243e1388d2681ab 0x95a48dc0b30825 0x80a49ac1c300a6 0xd5422849458456) (w 0x26461aa839692ff 0x2a235cc4810d71 0x2ad42a349958a26 0x102417883551762))))) (q (q (q (q (w 0xbbc43b8cbb10fe 0x2a417288c50a22 0x4741e788b7074a 0x2a64ca88cf122a) (w 0x231405483df1989 0x2a62e78915023a 0x2a6054847b1229 0x213a08ec5db1a31)) (q (w 0x11ec172c5db0bb2 0x1f22204c51305df 0x212c42688510c72 0x151e2ed88470ff6) (w 0x3fc07c80fd0239 0x23162ed884c916f 0x321c2de827b0239 0x175444348cf8152))) (q (q (w 0x265623d8976922b 0xd5412f809b0be1 0x17c62ed88510ee2 0x212a4cbc4d7119d) (w 0x176c42849a38bb6 0x268c27484811353 0x26d648988c50296 0x1fb24e1c5db0f91)) (q (w 0xf7c17249cb836e 0x102428989cd9a62 0x27b62ea887c93c7 0x4724fac5d519a1) (w 0x27e62a3822b044e 0x12da08ac5d90229 0xf6408a89fb8556 0x144c69882e5022b)))) (q (q (q (w 0xf664f184090152 0xf2422785db11dd 0x22dc4bb83d90152 0x203a204c417122e) (w 0x211a477c3d90bb6 0xa6c5b349e38bb6 0x4a401b800901d6 0x1ad446b81810132)) (q (w 0x1b3436386310d0e 0x25dc2c0814b136a 0x8f44f182e50a3e 0xae446289a90902) (w 0x26a24dac8ef1346 0x2a448b8b6b175e 0x2b944778977074a 0x28562da8bbc940b))) (q (q (w 0x2a44b1805d0a95 0x8244fc854b92ee 0x147c4bb85810b36 0x145400a8c6b0a22) (w 0x2f622cdc91305ca 0x28545de85b911ca 0x28542cd80a907b2 0xb941ec80a90a0e)) (q (w 0x25dc61588ce8b73 0x3d40ab8254919f 0x95207ac2e50a2a 0x16dc07a811d02d6) (w 0x2a464388cf177a 0x3d62dc897707b2 0x31bc12ac1710b35 0x3d448989b50ad6))))))) (q (q (q (q (q (q (w 0x28142dc8531031e 0xb3c17083d315ca 0x25dc1d280a90546 0x231428889a318d6) (w 0x3d61728515002a 0x16ec361852b0b35 0x22dc17280a90876 0xf242048bc88b37)) (q (w 0x25dc054859b140a 0x14444d18c6b116e 0xb9428a8015118a 0x1bfc4e1459b9226) (w 0x343c3738531035e 0x165c15789a90a0a 0x15542ba856b0b26 0x25dc05489130b36))) (q (q (w 0x231428889a3116e 0x3d41728515002a 0xe415a865c8b37 0x6040c284ab029a) (w 0x1b1c1a986310d6a 0xbc427389f70d9a 0x2cc59642b58902 0x176c3fd82b5122e)) (q (w 0x23144f188ef01de 0x268c086818f060a 0xb9428a80150a22 0x12ac19384e6856b) (w 0x18c445e86c9030a 0xad429f86ed0dd2 0x23bc37f89c3021a 0x268c2408515002a)))) (q (q (q (w 0x63c17288c50a22 0x10ec53485c0856b 0x139c17482f1122e 0x6bc29f86e90d92) (w 0x14142408531056a 0x164c2cb82af1352 0x2a42aa85750ad6 0x268c47788b712ee)) (q (w 0x3d417288c50a22 0x14b446742b58b36 0x14c22dbc2e50a5e 0x16e61728977132e) (w 0xabc50283811389 0x16dc2dc85050792 0x2a407a859b056a 0x31ac45b897707b2))) (q (q (w 0xb9446285111346 0x2b945d785f081eb 0x244c48b814b0812 0xabc20b844f087a) (w 0x164c17085bb0b72 0x31ac45b89770a62 0xb9428a8015118a 0x2a407a84ef14be)) (q (w 0x16dc12a85bc856b 0x956172852f0152 0xe0608681b70dc9 0x52c1c081311385) (w 0x12040c780151226 0x1caa098c9a31352 0x60c1c0c0350bb6 0x23ec29f86ed0c62))))) (q (q (q (q (w 0x23bc45b82e5035e 0xf4c4a54409831e 0xba448b834d15ca 0x13b466a853d0c96) (w 0x18b436289b90d6a 0x270c08681810c56 0x23bc45b84090dfe 0x15540c78515002a)) (q (w 0x26a424085970aee 0x13bc15a82550ad6 0x268c4bb80a901ea 0xf4e17288c50a22) (w 0x14fc0d9830f13dd 0x26a4240851f0b4a 0x540a280ed1346 0x311c08e81231386))) (q (q (w 0x165c09883d30282 0x145446285550ad6 0x9542bb82e50a22 0x25dc07a84ef056a) (w 0xe040c244098152 0x6b420486ed0c62 0x270c623810d023a 0x63c00a89a311de)) (q (w 0x15dc2b585970262 0x9542aa80a912ee 0x231415a80f509de 0x50417285110a2a) (w 0xe04477413187a6 0x8140428ae48703 0x61419581030572 0x1ba4318867b0702)))) (q (q (q (w 0x6bc47d853f0dda 0xf4c27181310dfe 0x15ac2cb89a90902 0x63c12a85550aee) (w 0x5407a84ef056a 0x144428a89a3118a 0x22dc17289770152 0x52c46240f591de)) (q (w 0x4c648982590492 0x95607a8a1b13d9 0x21d215ac8b11229 0xb9607a85d51436) (w 0x17543ae806b0fad 0xf4e21b8bbc8703 0x25a4599841706b9 0x2dac1aa868509de))) (q (q (w 0xf4c32882f11206 0x2a450c82e512de 0xf642be80f5074a 0x3f44fa42e593da) (w 0x2c52204c0ff01f2 0x144417244e3888e 0xad4054840909c6 0x3d450d82e581ea)) (q (w 0xd744b5890289c7 0x105c178835510b2 0x209c42e88390a22 0xf4c27188131282) (w 0xad41d283d90152 0x27ec07a82e5079e 0xad607a82e50152 0x3d2172c5d510e9)))))) (q (q (q (q (q (w 0x2ad464644e388f2 0x1a1433d89690656 0x15f415c82f10d12 0x9b41c0452f87b2) (w 0xae428a852f0706 0x25bc288848905ca 0x26141f0865104aa 0x105c4918437088e)) (q (w 0x1a342be840909c6 0xf6405482b50a66 0x34c212ac0f5074a 0x3d412a89cd022a) (w 0x176440c40f58152 0x3d4177411587b2 0x9b607a847a84ab 0x276215ac5b511a9))) (q (q (w 0x268c1098481021a 0x176c3a789c3118a 0xbbe16e859885cb 0x3d44ca438195de) (w 0x11d42ca82b487c3 0x2a42bb80f512da 0x10261368ae4856b 0x545f88b8105c9)) (q (w 0x1941ce82b10a2a 0x225c1ec8381056a 0xad607a839f010a 0x9541aa83e10812) (w 0x15ac38042e5869a 0xe76054868d1352 0x9541a682e507c2 0x25dc505865085cb)))) (q (q (q (w 0x4c21f0c0f50152 0x22942e089a90dc2 0x268c15485050296 0xf642888a91118a) (w 0x25c20682e901ea 0x5448980a90822 0x1052204c9d30a2a 0x10f41ec82ff0162)) (q (w 0x245c204c0a90812 0xd3417283e104da 0x102412a426d84aa 0x12044fb42e592ee) (w 0x14442cc89a30aaa 0x25c44d488c509de 0x2a4174897701ea 0x25dc07a859887c3))) (q (q (w 0x270c68780148813 0x1ef448985151346 0x16d408e891b0a22 0xf8420485550aee) (w 0x25dc07a89711352 0x2a4462850709de 0xf8613682550a56 0x129c27680231175)) (q (w 0x22f43648131048a 0xa5c37686e90be6 0x544de853d0296 0x145424081591226) (w 0x231408e825904f6 0x27ac2e089a90aaa 0x10ec1af89a31792 0x135426b84cf166a))))) (q (q (q (q (w 0x278c45b89770972 0x2b642a341318152 0x14542d080150412 0x25c42c0851f0a22) (w 0xd7e054897701ea 0xb941f081311226 0x2cba098c25504da 0x4c412a82e50a2a)) (q (w 0xd7c59689128263 0x95402d805d0a2a 0xb2e165836885cb 0x2a457885bb0aea) (w 0x135409880f507b2 0x25dc12a82e5099e 0xdf42b782ca86bf 0xb9426a84cf06be))) (q (q (w 0x95407a83d90152 0x366a165c13112ee 0x226444a8397057a 0x1ad434c86f1094a) (w 0x27dc36386cb0ad2 0x152c4d4848109ce 0xdf40e58bd71226 0x268c244836b0aea)) (q (w 0x135c26782af023a 0x2a42d284b909aa 0x25dc2c088b704aa 0x27da172c8c505e2) (w 0x26a417884811466 0x2a44bb80f512e2 0xd7c28889a286bf 0x141c28288c505ca)))) (q (q (q (w 0x95405482cb09de 0xb2e098891704da 0x26f2172c51104a9 0x47415c817119c6) (w 0x16ec4f58ae50aaa 0x9b405482b50b82 0xb944d188c50902 0x9544bb82cb073a)) (q (w 0x135c5f48530823b 0x9544bb80f5023a 0x1ae425c8598823b 0xad42868ae50aaa) (w 0xbc4240811d082e 0x245c13680f5118a 0xb2c1ce82e51346 0x47612a813112ee))) (q (q (w 0x129415c838115c9 0x12e42aa86c70d6a 0x12041af89f709ce 0x47427788c505e2) (w 0xb2c1ce82e51346 0xf644bb8131122e 0x476136825501ea 0x472098c01b0bb9)) (q (w 0x14c208ec0f508f6 0x16406941718bde 0x11603f8045146e 0x3d408e847511dd) (w 0x47428a811484ab 0x1f740b58c4684db 0x4dc2bb86391496 0x544b685990412)))))))) (q (q (q (q (q (q (q (w 0x1fd440887c304da 0x13540b885d90baa 0x1a3412a88171246 0x204c07a88ef0afa) (w 0x47440a80a9022a 0x6a4022413787b2 0x1ef40fe8a4b0356 0x248c26a8171026e)) (q (w 0x15f412a881311de 0x3d408e811507b2 0x47408a85110152 0x2a618a8b6c808b) (w 0x34ac3f487170f7d 0x4561aa81fa81eb 0xe4a08ec43b0b7d 0x23743b8413786aa))) (q (q (w 0x26620b5c0450fc6 0x108c38441718136 0x6ae34583928353 0x16ba0fec63f08c1) (w 0x9ec2844255923a 0xad60cd80a884db 0x27a165c9ff08e5 0x1bd423042e5808a)) (q (w 0x208c013876c86bf 0x9e41380e501ae 0xda63a588b900e1 0x9d469f4027804e) (w 0x9e03880270d22 0x208c07288b90e95 0xda606b836884eb 0x1372013c0270eda)))) (q (q (q (w 0x66c66d86e304b2 0x11ec3d4807f1436 0x353c6ad8c230dae 0x114013882d104e) (w 0x9e1b4876d00e2 0x9d21b4c637095d 0x208a013c071004e 0x9d6013872701ce)) (q (w 0x36c3a58d5b0ed9 0x9c393827501c2 0x22e45034027904e 0x9d4052807084eb) (w 0xdf620e80c084eb 0x31213cc2791af5 0x1a9424540c580c2 0x7a60f181e8873b))) (q (q (w 0x13c4419827b18dd 0x195414943d989de 0x18d425c820907b2 0x9c09e85990b3a) (w 0x102613a874a87c3 0x31dc50d80fb07c1 0x209c386856b088e 0x321c31a440d905a)) (q (w 0x13bc27883d91066 0x16841f1874a87b3 0x12ba20ac2090426 0x14640ab44dd8d92) (w 0x13c0e080fb04a2 0x55c25681e882af 0x9520abc04f153a 0x1ea20e0c4f10b96))))) (q (q (q (q (w 0x9c12c85190f62 0x13c413780aa83d3 0x20cc1d283ff068e 0x105468885a11046) (w 0x2a432c87030412 0x20ac3d88461062a 0x1fdc3c688250336 0x23042698123004e)) (q (w 0x202a055c7c5008a 0x1b0426541238a2e 0x264c10885eb0a52 0x1ec425780a904d6) (w 0x2c3c35642558336 0x12b62b5882712b6 0x12b41f08b0f0465 0x1c34637840d0636))) (q (q (w 0xf6412a88330ad6 0x1ea4022819b1056 0x9c3c68825009e 0x127c28f88270f8a) (w 0x18d40ac81e90b02 0x2ae28c81570156 0xd7a091c33f0245 0x1eac3d4415784b2)) (q (w 0x20c43e280270a32 0x22f425740ab8156 0x1d2c5b7893c83d3 0x956587895a8467) (w 0x66c0138c430465 0x434027802f008a 0x1c5a119c7a90f8a 0x1ea43e280450336)))) (q (q (q (w 0x11438b42338466 0x20c44a3840087b3 0x15443b643e1905e 0xe941f08d8907c6) (w 0x1ea4413802708f6 0x2ac28f84610cb2 0x2ae02282331052 0x20cc3d584b71061)) (q (w 0x209c3e280270156 0x48c41440ab8f52 0x2ae05588230466 0x48e3b682130811) (w 0x1f1401383990152 0xe662ec82b48467 0x7f60d781fd03e5 0x35ba1f0c0450629))) (q (q (w 0x2aa204c0ab0a36 0x2ae20487271716 0x102613b8a9b0b79 0x361a206c12d16d1) (w 0x2ac6b444ad83da 0x134e10d844c8997 0x48a119c18f0465 0x9c148829304e2)) (q (w 0x7a46cf41238f8a 0xc5a0f4c82f1056 0x2f6218bc9a50a1e 0xbc4410831702ee) (w 0x13bc27484e70282 0x1204289880b009e 0x20bc28888291056 0x2ac41684af0d92)))))) (q (q (q (q (q (w 0x14c40c78122862f 0x7a425c8833062e 0x1f143d485111052 0x2ac41683150c9e) (w 0x102434841238996 0x60401a81410e4e 0x202c0c7852d0e2e 0x1444414810d0a26)) (q (w 0x14c42778b5a862f 0x202c0278123062e 0x20ac32984810a26 0x7a425c882f021a) (w 0x1f143d485111052 0x12bc36484610c62 0x11426580ab105a 0x7a617883688247))) (q (q (w 0x251a18bc94706bd 0x2ac41682091b3a 0x7f458043698246 0x55c022804f0f8a) (w 0x3494086863506d2 0x1ea42888c6b1052 0x20b43e280270996 0x11402781230156)) (q (w 0x7f636f825282af 0x1bdc1498ded0b19 0x6bc0f989390c9e 0x31ac414810d03fa) (w 0x1ea441889470a22 0xc4c28a8c6f0aaa 0x9c0ab827b0a0e 0x48c055882d0f8a)))) (q (q (q (w 0xc5a0abc045009e 0x20b4022802709ae 0x262c54941fd8156 0xc5e4198045004e) (w 0xe941f188a91045 0x251c109859d0e96 0x20cc02287c5004e 0x7f413c876d02ae)) (q (w 0x1a8431f81f30412 0x43418a8461035e 0x31ac41487a90a9a 0x48c3e285110a2a) (w 0x13c055882d008a 0x177c41041fd84b2 0x208c216841d0eda 0x105c317802f08f2))) (q (q (w 0x16bc2d884a709c2 0xc542578703117a 0x1444414882b021a 0x20cc02287c504f3) (w 0x12e4055882d02ae 0x7f60fe855504b2 0x7f41b4c5150029 0xc5a0fec0ab105a)) (q (w 0x94c052876d02ae 0x1db218bc1fd009e 0xc543278a931846 0xc5c0d7840300ca) (w 0x20cc02287c5004e 0xc5e4a3804f02ae 0x48c02781c90a99 0x9e614282788813))))) (q (q (q (q (w 0x9e414882711ac1 0x12e401382130e96 0x55c41980450f8a 0x1db213cc0ab105a) (w 0x7cc54981af1676 0x18fc204855504f2 0x122418a84610c9e 0x1143e28027021a)) (q (w 0x7f402781571066 0xc5c4ba882d099e 0x2ac41683690156 0x20cc022823283fb) (w 0x22a43b6423382ae 0x208c3a583a504ea 0x82420a82130b42 0x18fc46d81f31062))) (q (q (w 0x9c18a84610d42 0x7f40ab8833008a 0x9e60d787c5021a 0x2cea18bc04508c1) (w 0x1d2c109828f04b2 0x13c022802704ea 0x1c42027c6590f8a 0x8244a385a1074a)) (q (w 0x13c3b6842d1526 0x7f40ab8833004e 0x1a72027c3170cb2 0x13bc2a6855515f2) (w 0x20cc022853118d6 0x8cc13c804f1046 0x20b4091815703fa 0x2ac4168d830156)))) (q (q (q (w 0x13c28a87a8809f 0xe5a027c0ab105a 0x24c2055c35505e2 0x48e0c281871bde) (w 0x199a0abc30705f1 0x2cca0fec3a7075a 0xcec67f4233930a 0x26c12f82b684eb)) (q (w 0x102612f82e484f3 0x22cc245441581b6 0x69c21a44cb8572 0x1386130892e899f) (w 0x262271c5570d39 0x43c2554509952e 0x9ec6d74487890e 0x1374276427784ee))) (q (q (w 0x143610a87f089bb 0x602287c1b70a69 0x139c400452b8336 0x1592296c299053a) (w 0x98427085af06f2 0x1c4a297c3150e06 0x151e3f7887b0296 0x2d605a8b2f18c1)) (q (w 0x1cea2a5c27d1675 0x15460c78199009a 0x205c40a81cd1015 0x212a2b4c80d1036) (w 0x19e41ca45779312 0x15f61f8868707fe 0x9b209bc2b9026d 0x287441e426d888e))))))) (q (q (q (q (q (q (w 0x11424545939082 0x213c1bf8c328b37 0x376442745b5808a 0x15041aa85928b6f) (w 0x164e451880c8a83 0x22122dcca0d013d 0xdb417d45bf8336 0x17be16c890885f7)) (q (w 0x17c609989a70201 0xec4315c06b0705 0x10c52a88fc8c5b 0xb361cd82cc8c6f) (w 0x336a164c2c908cd 0x25721cdc93502da 0x29640b685f119de 0x5b60f18133038a))) (q (q (w 0x15c1cd8d371501 0x5b45c6439b926a 0x5b60e28203040e 0x1b7c32684b10311) (w 0x7141cd820702da 0x62621e8aac82db 0x4721cdcb2f13a5 0x30208ec2a50aea)) (q (w 0x66c6d442a5875e 0xf1e1e384b488cf 0x2c52258c2a90ae1 0x173c5e944b5887a) (w 0x15d62ec8d268ae3 0x4721bec5cd06f9 0x174c2c3411d855a 0x174e2ec890e8b0f)))) (q (q (q (w 0x7fa2f8c5c91455 0x3b40a941ff8baa 0x1036248840c82a7 0x22ba2e5c5cb106d) (w 0x175c0b045cd8b9a 0x149e2ed852682c3 0x47a2ebc0451251 0x37c049411f8baa)) (q (w 0xca614283288127 0x34428b82cd08f5 0xa42166c0410662 0x16042c345d5808a) (w 0x18e62e887ba8b0f 0x1382271c5c909c5 0x89c26d44e18b9e 0x20e04188f689b7))) (q (q (w 0x24a0b0c58102c1 0x146c00a40938bb6 0x19460c8840c8b9f 0x2fb2161c4a10585) (w 0x318c209426584ca 0x922119c4370466 0x40c2ae44139b96 0x26e42a0897a8cab)) (q (w 0x38643f145418596 0x1d1411287f08cf3 0x1a261e48be68d0b 0x220a286c50d0f7d) (w 0x2bc2346c7d3042a 0x15c20bbc70d02ee 0x107440f4691842a 0x1d9c13887f28d3b))))) (q (q (q (q (w 0x1a7440646ad92fa 0x1ae6594840c8d3b 0xa4a361c2b90131 0x3cc2d186cd8442) (w 0xf0e1e186650cce 0x31fc1668cc508f5 0x1f3c03587548dc3 0x1caa372c6c3072a)) (q (w 0x180e301877101b6 0x1b9e02d805911d5 0x1f4c3e78c830fad 0x1bb665980c08dd3) (w 0x914010815b02a5 0x82453e4153848e 0x59616b81648deb 0x71c1b282c91891))) (q (q (w 0x1bfe1168d568593 0x1c063e889dd10f9 0x33da384c0450151 0x1dd449147178572) (w 0x134449147278896 0x4f62b5813c8edb 0x205a3c6c25f0ed5 0x66420a47a98296)) (q (w 0x1f160a582b68f77 0x1a32405c2130e99 0x15d6022828f0aea 0x21c2411c67b095d) (w 0x220441f8879039a 0x5bc6234825905a 0x11ec07e8a1a82df 0x9ec07d816f0af2)))) (q (q (q (w 0x1c5c41d40fb84da 0x5be421883d1042 0x129207dc16d01f5 0x248442940118022) (w 0x21a406b80df0eba 0x57c0e88b4684db 0x2fc05e828f0522 0x132a05ec60b0cb2)) (q (w 0x120c2f140bf80d6 0x57e1058211166e 0x7460a480370c5d 0x9ee183830f09cd) (w 0xa460978127094d 0x4f469481e30201 0x19ca09ec70d12b6 0x1be4389864f03da))) (q (q (w 0x78e130814b062a 0x1d3a033c0671361 0x1dc2241c73d01be 0x129e24180e501ae) (w 0x15e63f584810fd1 0x2322305cc710fa1 0x1ad432548218296 0xcac31783f109ca)) (q (w 0x4f2411c2b91046 0xaf432e413d82ee 0xb441a98cd50042 0x1204646832b04f6) (w 0x1b2433d82f11512 0x5de2458699095e 0xc2c0b4867105f1 0x89431c43538926)))))) (q (q (q (q (q (w 0x21342bb8bc08cbb 0x15042394671909e 0x1cc40e687328a83 0x20a650680a8904f) (w 0x3222415cdd10e9d 0x1c2c42a48318762 0x2212419c7e3109e 0x1a2c1ca48378bea)) (q (w 0x22960d38414912f 0x11ec23c831d07b5 0x10d429284e09153 0x22c634c813e915f) (w 0x158422683730b59 0x193c1468b3d0cce 0x14a426283150e06 0x16ba1b9c3150db2))) (q (q (w 0x381a2b0c28d0a46 0x162610f82230b12 0x351a2d6c52109c5 0x4bc3b087730a42) (w 0x1dcc2c584c51a8a 0x1c0c37b85570ed2 0x22ce23585d1062a 0x22cc23584010efd)) (q (w 0xd5a235c7710efe 0x33e42638acd039e 0x13fc2ab85d10b1a 0x267c27e86650b12) (w 0x1a8c27186d90e06 0x1d843b9831507e2 0x155c2e585d10ed2 0xee41de83150dee)))) (q (q (q (w 0x11ac3b8877f0ba2 0xc542d6888e86af 0x155c2e8846b06ae 0x172c3bc43578efe) (w 0xd5a235c77f0aae 0x1cca1abc46b15f2 0x35d43bc446b834e 0x13fe379852e89fb)) (q (w 0x13a42fa85a30a6e 0x1af436484f1181a 0x9840e084610be6 0x13fe2d184fe8a5f) (w 0x14bc29b86d10a51 0x264c60684e90bea 0x11842f986bd0d92 0xc3413081c106f2))) (q (q (w 0x2d4a297c4f109c2 0x844186852f05b2 0x1af44c986730a52 0x7041bc84610cb2) (w 0x14be27884e104c2 0x5413a851b1039 0x1e74297819b0b46 0x147c2058867100e)) (q (w 0x138413081c106f2 0x14de3f8887d09e2 0x6c40fa8b750d51 0x118431f85370416) (w 0x1fc4130851f0816 0x25c08b87388817 0x1cc3ae4537939e 0x162604f80cd01c2))))) (q (q (q (q (w 0x16240d385151105 0x25c4e780450a6e 0x2202120c7f10482 0xad43dc45378a2a) (w 0x162611280e5008a 0x1ae21cec0450739 0x76c0b1837905b2 0xd7c054844d1156)) (q (w 0x1e6c1ce80c1061a 0x8940728045100a 0x1ae21cec5890782 0x58c1bc82d90666) (w 0x2a422688ab03b6 0x20143cd835f13e6 0x8940728469008a 0x1d6a2c4c75b0782))) (q (q (w 0x2584417439d873a 0x1a541d28ca10faa 0x1143dc819b07fe 0x16b63ad80e508d2) (w 0x13e45cc86cd0bd5 0x20143cd88f9162e 0x1ae602287b910c6 0x4ec2f584d71185)) (q (w 0x824110821d0b42 0xd8a35ec8630f36 0x2e64134877d0882 0x222435e835f0152) (w 0x22fc332887b0d72 0xefc4a7864f0666 0x11cc18a83a50776 0x1e6c289881b07fe)))) (q (q (q (w 0x1143dc8863100a 0x2204443875b01ca 0x20ba366c39d0b5a 0x1b363ad86cd1062) (w 0x1ae414986bd1111 0x1e6c45f86651732 0x1143dc8863100a 0xeec1d2888701ca)) (q (w 0xc3c27546b9877e 0x21ec0a586b9060e 0x1b244a7864f172a 0xffc2578473062a) (w 0x16b444086cd0fde 0x1d6c07280450f72 0x82432a4307873a 0x1a5414985470faa))) (q (q (w 0x114230865901ca 0xa144ea439d8f72 0x9643d788888a8f 0x16b6022835f0ae2) (w 0x6542d682130a8d 0x17cc32c88630322 0x21ec0a5804508c2 0x8f41ce45478f72)) (q (w 0x1ae62898bbc8b5b 0x151e07285ad0a8e 0x105c2a3839b0fdd 0x93a183c75b060e) (w 0x40c389824f8282 0x1ee412c819b0aba 0x8243ea839d008a 0x66c15a87b10d2a))))))))) (q (q (q (q (q (q (q (q (w 0x1143dc83071102 0x7a2183c75b01ca 0x144c0f9881b02fa 0x6440ca8273039e) (w 0x118431f869506be 0x9f42e084ef10f6 0x105c431879b047a 0x1074444841f0efa)) (q (w 0x1ee410982b51102 0x2bb21cdc04501ca 0x39434a835f04b6 0x144c440439d8426) (w 0x84c2d6c2b50a8f 0x206c02286bd8f72 0x106c1cd87ef073a 0x218c402879b0832))) (q (q (w 0xe6e02280e50f72 0x17ac08681cf03e5 0x654288866710e6 0xefc48383330322) (w 0xfc434a835f0776 0x218c402879b07fe 0x1ee410982b51102 0xe76022875b01ca)) (q (w 0x206c02280e50d79 0x1d6c420839b073a 0x1954295439b860e 0x199c2f5839d82ba) (w 0x106420d892b068e 0x12bc1048221043a 0x220415a87b107fe 0x218c402879b0a26)))) (q (q (q (w 0x210407280450f72 0xd141ce83c28d7b 0x82410e892b0c9e 0xad43d884af062a) (w 0x1ee443188050f36 0xefc1dd80e5008a 0x1af465085470782 0x1f54183875b08d2)) (q (w 0x2cf445f439d8736 0xc4a1bec0e506fa 0x222428385310b2a 0x63c0ca825906fa) (w 0x8ac1498ac5126e 0x20143cd8209044e 0x1a9407287b910c6 0x11418a864f0916))) (q (q (w 0x32841df8358844f 0x21ec0608a890776 0x24dc28385c1082e 0x1a94199846910c6) (w 0x206c02280e50916 0x1d6c1838841073a 0x13340be8cb88627 0x1a2435d81e9105e)) (q (w 0x14c43d7861709de 0x105c20c833910e6 0xe9443d83ff0a22 0x218c40284d70f7a) (w 0xccc1f886b510ca 0x63c443851f008a 0x9ca1acc7b9032a 0xffc43d841f13d2))))) (q (q (q (q (w 0x72c6dc89ef074a 0x1e6c12c83590626 0x221c25786c910c6 0x394199851f0b12) (w 0x1f541ce881b008a 0x1d6c18388410736 0x1ee40ca81911112 0xffc20c8b268397)) (q (w 0x8745cc85eb117e 0x6440ca81cb051e 0x193c43188050f36 0x3943dc8333062a) (w 0x206c18388410eb6 0x6020e5c045073a 0xc4e3dc815d0caa 0x22fc1ff84191561))) (q (q (w 0xc4c04f43598666 0x12bc49587b90322 0x2cf40e54313808a 0x17ac10e8293158a) (w 0xd6418a864f0f36 0x89c189880510c6 0x221c42080450666 0xe7440d851f0b12)) (q (w 0x394183839b0faa 0x88405441cb8eb6 0x72c30e4221832a 0x1ee41ce881b0442) (w 0x72e3ad80e5008a 0x52c4ea8d891305 0x17cc43288630fde 0xc4c022822108c2)))) (q (q (q (w 0x89444382130faa 0xcbc10487b910f6 0x89e3ad81cb10a2 0x27c0c08259049d) (w 0x1142308631065e 0x89c2ae81030f72 0x1d6c10987d50412 0x22042888a3a813f)) (q (w 0x84c3ea809f0336 0x20ba04fc75b0f72 0x33403284cb0102 0xe946468873012e) (w 0x11e423d84170a22 0xcbc04f82b51102 0x1ee443d848b0d32 0x6060e58851008a))) (q (q (w 0x1ee4022832f0b59 0x8241098964844f 0x21040c0881b044e 0x10e44c141818eb6) (w 0xd7c12c8479137e 0x21441978181013e 0x354404fc0450396 0x72e61e809e8303)) (q (w 0x22e43be81710fdd 0x21ec23081810be6 0x1ee4420809f008a 0x22e44c141718396) (w 0x27e0b8809f0302 0x14da0b8c30f0a01 0x146c04f881b067e 0x14c45a4181813e)))))) (q (q (q (q (q (w 0x72c0c58bea8397 0x86c0fb41cb813e 0x93e28c809e844f 0x80a15ac3b70c55) (w 0x72c6644307845a 0x69c39b8d731306 0x2a62ec809f0152 0x2cf40e081d906bd)) (q (w 0x145404f41cb8b46 0x4ec26c8936861f 0xb64206413b8b42 0x248c5c188e28627) (w 0xdf60c0885110ca 0x17b205fc0bf1035 0x1143be83150e06 0x105c4918b831112))) (q (q (w 0x21ec0c0885110ca 0x214423c830f1102 0x146c05f439b8302 0x11ec51683a5105e) (w 0x1d6c1278873013e 0x60442882a3194a 0x2fe022839b10ca 0xf6c443865d0eb5)) (q (w 0x60442888651436 0x93e1d2824f10e6 0xe6e11289210eb5 0x26c13c80bd048d) (w 0xcbc43187ef1306 0x2fc02284610be6 0x2a41af40bd8efa 0x1140c08851065e)))) (q (q (q (w 0x2144432839a8153 0x4ec443432f8302 0x22040548209065e 0x210405e80fb061e) (w 0x105c491844b086e 0x604428886508ea 0x93a054c0bf0faa 0x2a40c08851123e)) (q (w 0x246204fc09f0a6e 0x284443d40a98302 0xc54151870306fa 0x105c1878881049e) (w 0x27c44480450152 0x27e0c0885108f6 0x1b3a054ca0f11ad 0x59c29185030bba))) (q (q (w 0x61c389801f0016 0x22f423086311962 0x120426e830b095e 0x2ec05c8648817b) (w 0x146c0cd80148173 0x2c7c27780bb8a52 0x1a5c18a85550db2 0x12ec2e883cd074a)) (q (w 0x1d4c3a485130eb2 0x2fe3aa83cf0eba 0x2ea09dc5130e91 0x4ec3ac84bb09e2) (w 0x1d7c2e483150db2 0x1d543ab8749017e 0x1d2428b83cf0eba 0x2fe03a84788177))))) (q (q (q (q (w 0x162c210820f1a91 0x51458985cb089a 0x65c37b84b303d2 0x1b2418a86d909e2) (w 0x1d7a09dc5d1095e 0x1d4c4b9418192e6 0x1d4c530420f879a 0xcec52e424f879a)) (q (w 0x7a410f82230842 0x13c42e8840109c6 0x5b60b6809e83d3 0x1d3409d874303d2) (w 0x1d64107875f049e 0x1cfc28c85110e82 0x1d741d287510e8e 0x1d4c50c8305079e))) (q (q (w 0x4ee24f87570176 0x1d620f4c3611755 0xc3e0e0824f8a22 0x15542ab81e9013d) (w 0x1d141e7875d061e 0x17cc1e687531442 0x7a63ab813b08c2 0x7a413386d70e79)) (q (w 0x1d4c09d87451432 0x8cc1b08bb683d3 0x2302119c3cd079e 0x317439e430f8f8a) (w 0x1d5c187825f065f 0x8cc04b813b0e8a 0x7a63a981e90ebe 0x1d740f485d1049d)))) (q (q (q (w 0x99c35141e9879e 0x13c42a4832e8467 0x1d7c2e485110eb2 0x7a43a682f1041e) (w 0x1d743a9813b0e8a 0x4ee05d8757079e 0x2fa0f4c5570381 0xc3e2aa80bf99f6)) (q (w 0x2ec19083a50d2e 0x1d541e7875d0912 0x602197c7590276 0xf341d286970aae) (w 0xf3c3ae87590ea6 0x4ec3aa832f013e 0xcbe4918b148303 0x2ca4130836f0b61))) (q (q (w 0x162c132853f036a 0x195c37b8703133e 0x17242ab831507e2 0x27c240832f0ebe) (w 0xc143a987470e7e 0xda2197c75d0eaa 0x85413089d50296 0x162c09785c904ca)) (q (w 0xcbc2998751089a 0xf343a98a190302 0x1bdc23085f3074a 0x1d142e483150e06) (w 0xf3c3ae813b0eae 0x1224190875f061e 0x4ec0c08745065e 0x1d4c50c87570176))))))) (q (q (q (q (q (q (w 0x25cc1d283cf079a 0xaa132c753079a 0x6bc37a402b99c2 0xac04f84810a7e) (w 0xfc4226899f0412 0x1d7c2e487570eaa 0x1132015c5150eba 0x1d7c2e4802b0dc6)) (q (w 0x60409d83a50eba 0xae1e7820f04ca 0x15542ab80bf013d 0x1224107875f0056) (w 0x1d7405d83210276 0x1c62015c47b079e 0x1bc455d40bb8332 0x4f43b68970817f))) (q (q (w 0x6060d387188277 0x15c2107c0450865 0x12ca132c26116fa 0x114239430f8902) (w 0x26c6468969065f 0x11e420b844b0e7a 0x1d2447487570e9a 0xe6e23884ca86fb)) (q (w 0xe7615b82890e25 0xeee20c841b12a9 0xcac178848705e5 0xccc4aa861915f6) (w 0xd5425788bd0672 0xe6a179c2b9069e 0x176c01f80d100ca 0xbca1cdc6fd0e9e)))) (q (q (q (w 0xe6c3a0859b0cfa 0x176c3a887470e7e 0xf943a542f38e9e 0x93a179c48305e6) (w 0xbcc3aa874f067e 0x1a2c2388394849f 0x3343a580650916 0x93c05185db07ca)) (q (w 0x2082127c74f0906 0x1d5c3a087550336 0x144c28d85170eb2 0x18c438380a50cf2) (w 0x176c127874908c2 0x1d3c2418cbd0e86 0x2c0c3a6424f8dfa 0xbce37e8483049e))) (q (q (w 0x6dc5fd817d0489 0x1d341798c7a8737 0x2fdc04f424f849e 0x1d6403587d285e7) (w 0x15ec0f08c76877f 0xedc42141e19602 0xe0c1c983550e9a 0x292c66a8db48783)) (q (w 0xf6e2a9809e8787 0x27a210ca410489 0xab422c443391d6 0x118637084790556) (w 0x139c54485a70cad 0x11417884af0d92 0xaf4582866088e3 0x13740a88c370c4a))))) (q (q (q (q (w 0x1141f886b505e2 0x11443818b3082a3 0xaf602283150d52 0x87c1118b710b09) (w 0x199c2d18045051a 0x11ce022893e862b 0x195a241cccd10f1 0x121e02283550aae)) (q (w 0x4ac0db820b02a5 0xd861b0809e82a7 0x27a245c54d013d 0x72404f44b38a9e) (w 0xa4e02282928393 0x302146c0450519 0x15ac04f40c1808a 0x135e022858e899b))) (q (q (w 0x162a26cc0450b21 0x1142c644e3808a 0xd9e1b3809e8a03 0x16ca1b2c365013d) (w 0x1142944507808a 0x14de02285ae8a53 0x27a2a3c0450b61 0x15b404f41c5838a)) (q (w 0x71e0e3809e8a93 0x291a147c045051d 0x1141ff454d8a66 0x100e022840287ff) (w 0x10122a7caf1013d 0x12c404f4405808a 0x1136022844c8963 0xfc2264c0450991)))) (q (q (q (w 0x11425743f1808a 0x154e0228a88895f 0x14d22b5cb55013d 0x1141c44535808a) (w 0x15b602288f88713 0x27a2bdc88d013d 0x288c04f458994ee 0x163602287148b17)) (q (w 0x18ca2c7c0451729 0x1143294591808a 0x169e3d1809e8b2b 0x27a2d6c0450cad) (w 0x2aac04f45af92c6 0x16ce637809e8b63 0x28a21eac3d5013d 0x11449645c9808a))) (q (q (w 0x176602286a88ba3 0x1baa2edca7f013d 0x11437c4617808a 0x1896386809e8c3b) (w 0x26da314c629013d 0x114387462b808a 0x194e02287128c67 0x306232ac04514d5)) (q (w 0x11411c4657808a 0x1976022871e8473 0x368a15bc045056d 0x1140ef4661808a) (w 0xfbe02283ee83bf 0x22aa344c0450f69 0x1143344697808a 0x46629981188cd3)))))) (q (q (q (q (q (w 0x27a028c04500a1 0x14cc25a40e381c6 0x1aa636f809e896b 0x18ba03ac075013d) (w 0x24cc04f462f808a 0x47e08f809e8d77 0x27a228c04508a1 0x1140d4419d833a)) (q (w 0x1b6c04f41a9813e 0x1f6299807c8d7b 0x242a366c04512fd 0x11448646cf808a) (w 0x3d602280f48da3 0x27a36dcbaf013d 0x15bc04f46df92e2 0x95612a809e8adf))) (q (q (w 0x2372287c0450a1d 0x1144d746e1808a 0x132e02284ca8dd7 0xa9226ec04509b9) (w 0x1142be42a5808a 0x15a629985688afb 0x27a165c0450595 0x14cc41246f592be)) (q (w 0x1b9e373809e8df3 0x16e2224c0450891 0x11413c45b9808a 0xd7e022835e84f3) (w 0x134a386c0451159 0x11437644d3808a 0xb26164809e8ddb 0x742380c0450e01)))) (q (q (q (w 0x11411041d1808a 0x1c3e02287c48443 0x5da389c0451051 0x1144114177808a) (w 0x14be022852e8e2b 0x150629980450a81 0x15821acc04506b1 0x4f404f4561808a)) (q (w 0xdce0228372827b 0x13fa0f1c04503c5 0x32fc04f44ff808a 0x1cde02288e68e3f) (w 0x2f20e5c0450395 0x1142c240bd808a 0x27e09d809e8b0b 0xe7209dc04504c9))) (q (q (w 0x14cc0f04045808a 0x99646887ec83c3 0x63603f818d0409 0x213a102c25f06bd) (w 0x1cac38481a70a2a 0x63411686fd0412 0x19c20c6ccd7007e 0x84c1af439d9a26)) (q (w 0x99c30b82488a67 0x317a124c09b0846 0x6dc20146179276 0x12bc2408d548e7b) (w 0x1d2e31883168e83 0x1fa23a6c3e10c9d 0xb2a3a8c7eb0b2a 0x17cc0da867503b6))))) (q (q (q (q (w 0x12ec65841db862e 0x17be2f785288eb7 0x136a3b6c5a31631 0x367c3df40f781ee) (w 0x1c1226dc7eb0fd2 0x31541ff4705868e 0x84c39e477d8fc6 0x1c323cdc7590fa6)) (q (w 0x155422647a3836e 0x1b8c20047af8966 0x1b323dac7d70fb2 0x3642e647b98136) (w 0x1b8c1e887c88f7b 0x1d941d284010b9a 0x145c3e147c58fae 0x1f4a3f7c33f0fab))) (q (q (w 0x1fbe3f788058a22 0x9e43e984b50f8d 0x206e3df825f0f62 0x1d0410e819113dd) (w 0x1f3c1af87a70442 0x97c3c2851f0a22 0x37c3e883050f7e 0x1e0a411c0150c7a)) (q (w 0x1cdc3e38097124a 0x208c3e9819b08c6 0x37c40d83d70e86 0x1efc3b2825f074a) (w 0x545df863d0fb2 0x1cde48f87c888c7 0x1f4a231c7d908c6 0x109c3e38705096a)))) (q (q (q (w 0x1e9c1ff821f083e 0x1e143e587d706be 0x1efc12f83a50f82 0x1f4a40dc76501be) (w 0x1e9c10e87050a2a 0x1f043c287cb06be 0x1efc21380df04be 0x206c1eb87430eca)) (q (w 0xe9406f83ff177e 0x1f6423187370eca 0x1b8c06f835e88c7 0x28641e483cb0f92) (w 0x1efc3b2825f0f9a 0x37c2e643cb977e 0x118c3b283a50e6f 0x35c3e2481b8796))) (q (q (w 0x1f241e783d10056 0x1d941e584631036 0x118e1518dc48797 0x1ae2119c42d0465) (w 0x105c23483cb07ce 0x1ae63b2841f0f8e 0x14443e7860b1901 0x13c3e583f10d6a)) (q (w 0x1f0c2c087d30796 0x1f0c19c86650d7e 0x10ac3e087cb0a26 0x1d943e986b9084e) (w 0x10ae12c82e4884f 0x139c27785250b82 0x145c5d3860b05d2 0x1f0c25786c90fa2)))))))) (q (q (q (q (q (q (w 0x1f1c20b8427067e 0x1d0a213c765083e 0x109c06c86b9987a 0x3663b2841f0f8e) (w 0xe9406c80df07fd 0x2be43dc40d98eca 0x109c31d87be884f 0x166c345838d00ca)) (q (w 0x1f243e3804f074a 0x23a43b283cb01b2 0x2f9206cc0d90f92 0x1a2c1c687c70f9a) (w 0xf2c02783a50b36 0x1f243de86b8884f 0xe941c687c7084e 0x1f642cd868b0eca))) (q (q (w 0x109e1e5804f01b2 0x1d941d287370f91 0x2c8c366463b8fb2 0x128c3e384230d73) (w 0x109c032863b1436 0x3643ec87650f9a 0x3632213c3cb009e 0xf84381876504e2)) (q (w 0x3643ec84270fae 0x13bc29887d28947 0x9644df87c68c77 0x2e435186cd0f7e) (w 0xe942e6842d0466 0x1f641f087030eca 0x1f5c1e5804f01b2 0x128c3e440b9884e)))) (q (q (q (w 0x1f3460a40b98172 0xfc2119c0b901b3 0x109e1c683cb8d0e 0x11e42258d890f69) (w 0x2e41d287cd0466 0x18f419184ec8467 0x182c25c8015094a 0x14c43e785150fa2)) (q (w 0x1ad419f87d30a22 0x1f2425786c907e2 0x35c3b243238466 0x1d0c07287c90896) (w 0x37c49087c88947 0x1cde25185318f9a 0x1d923dac0730195 0x128e25187371aa2))) (q (q (w 0x14c66a885310ec9 0x1d0c25180e51745 0x6a43df44a38a62 0xa320d4c7d90eca) (w 0xf84026864f031e 0x8243e6808f1152 0x1d0c3ec827108f6 0x36c39084a301ae)) (q (w 0x1363b280df0f92 0x23406680af0351 0x37dc3e3847b0466 0x1d0c3e680df0f92) (w 0x236251876501ae 0x1d0c0398c0f0121 0x234026876501ae 0x33a046cd51009b))))) (q (q (q (q (w 0x96469f408f8146 0x1f64339828d0f7e 0x141a048c04d0946 0x63c1448b7f0c76) (w 0x1e143e586e30122 0x23425187d90f82 0xf8432787030fae 0x2e0c16782e107be)) (q (w 0x1343e68479082e 0x3943e4404d88f6 0x1360468743009a 0x4fa046c23308f5) (w 0x1a4546832b171e 0xae4265834f00ca 0x1d0c3c287cb0dca 0x166c34c868b0cfa))) (q (q (w 0x171440240698f9e 0xc0416687c300d2 0x1f643e8804f1932 0xb3c21c87c70896) (w 0x1b5c23c84171be2 0x1f346ad8c5d1b12 0x146404b86bc8123 0x13c64c8069191a)) (q (w 0x1f1c3e8859b0d32 0x105c6f882cf0872 0x356c62e8d8908f2 0x11ec11980910f7e) (w 0xc0416640698f9a 0x11e421c80690f86 0x96437540698dae 0xf8421385a70c9e)))) (q (q (q (w 0x29447f80cd00ca 0x246190804d1752 0x193c02686e30ae1 0x35cc3ec40a587c2) (w 0x1a404887bf014a 0x1f1a048cc99009e 0x1f3462e8091194e 0x1444639804e8123)) (q (w 0xd0c23c87d319ca 0xbc42cd867d0656 0x1c843e687c70fa2 0x329c04887c300d2) (w 0x1a4017808e80d3 0x1f346c4847b01b2 0x23e0978c5a80d3 0x12ba048c2410489))) (q (q (w 0x9b43bf40a5917a 0x4fe22382ae81b3 0x1f8a0d4c7270b85 0x21d2120c76701be) (w 0x1f72136c7f11042 0x1912170c76b040a 0x1fac04d86e104be 0x35da180c83d0ef2)) (q (w 0x17ac37786c1095a 0x128e10582110c2a 0x5aa256c19516f5 0x26c421450792a2) (w 0x65414645318efe 0x9444d982590422 0x17160a081af0366 0x360fa800d03e5)))))) (q (q (q (q (q (w 0x334a31dc3af0c71 0x2eec407464581ca 0x7ec1ae80970e0e 0x1e4434586990726) (w 0xd5437e859b108e 0xec41da83ab106a 0x105c2208027049e 0xf2c32241fb8896)) (q (w 0x112c220824f03f6 0x203c2a9864683f7 0x20d41aa86fd154a 0x93c0fd806501ca) (w 0x112c20b8441004e 0xe4e144839a83f7 0x7ea322ccbd0099 0x2a343a441fb87ca))) (q (q (w 0x12442ac835d0e7e 0x113434c806d00d6 0xd542cd84270d2e 0x37c4167802d0082) (w 0xb623d83a50b02 0xd763a980d70ee9 0x1b8c06c82e30059 0x934253847b196e)) (q (w 0xb60f5802706ba 0xb4026807f0d71 0x119423d8a19004e 0x10dc223835d1246) (w 0xb60fd8417094e 0x7ee6dd80db1bad 0x3e409fc8ed027d 0x180c221802d03f6)))) (q (q (q (w 0x7ec07f813e83f7 0x7ee3018443005a 0xb40fd80fd027d 0x1dfa09fc6030886) (w 0x176a0fdc73901b6 0xbce17986a900aa 0x2c420844438f9a 0x32ac0eb444786c2)) (q (w 0x31ac3e187cd088e 0x145c24441d78886 0x75e22181d70ab3 0x110c1b08b210911) (w 0xc443e146b983ae 0xb1c51087c90d72 0x75c2bd84430912 0x1f3a0ebc4470f9a))) (q (q (w 0x18f428b84f10e82 0x2b43ec87a10fa2 0x2b617e80b9087e 0xbe2163c5130fa5) (w 0x182c3a084e7029e 0x323c3df85170f9e 0xfcc05c82af06f6 0x105c3e687d109e2)) (q (w 0x2554337832f0d8a 0xffc1868425068e 0x1f2419083a5009a 0xbe63e087cb0466) (w 0x182c3a08b5909cd 0x19bc27887d10f9e 0x145c28989550fa6 0x1f0c3e087cb059e))))) (q (q (q (q (w 0xbe416342fd8fa2 0x1b1418687c305fa 0x1f1c1ff8425065e 0xe9411987c90d06) (w 0x2b8c37242f9809a 0xbe419f87d30a22 0x105c05c86830f8e 0x1f241d2804d07fe)) (q (w 0x13c1f886870466 0xbe63e68b0f0792 0x1b9448183510861 0x14443e087cb0f9e) (w 0xe9419f83390fa6 0x8cc3e480b9016e 0xf240278b0f061a 0xbe43ea82fd8f9a))) (q (q (w 0x1f241ff83f10d0e 0xc4602683a50466 0xd461a883790b59 0x10c43328355017d) (w 0x1f2c1a3860b06a2 0xc3405c80b70f82 0x1f241d2804d07fe 0x16041f8899f0466)) (q (w 0xbe43e683c9009e 0xbf43e182c70622 0xe9402683ff05f2 0xfc434382330f92) (w 0x132462d81e8817f 0xb6409786650d7e 0x109467a840109c6 0xe943e087850f96)))) (q (q (q (w 0x1f5c18682330f92 0x8cc3f787c8825f 0xbf6119845685f3 0x2e2037c5fd00dd) (w 0xf941f543119aa2 0x8cc05c80bf0622 0xdee23680b8817f 0x3c168806f12a9)) (q (w 0xffc21383f90832 0x1f3a037c3f10d0e 0x18f4174863305fa 0x6245d387c30fa2) (w 0x21c1bd806f0f8e 0x1f2c1d2804f07d2 0x8cc3e4804d0f82 0x1e8418282a90546))) (q (w 0x2fc05c87d9089e 0x14f417c860a80df 0x1f2c218837906de 0x2e418280b70f82) (w 0x1f241ff83f3017e 0x267c02683a50466 0x8787e2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,19949415999091713996046342),(6,767611684168065468537604784168),(8,59485062437019639940397353020015870024),(9,614091105973944417241416212617),(10,1425454),(19,14362001441),(21,123709487775768),(22,1139532211961094177),(34,2176927492972508094490),(38,12214255649),(39,14362787926),(40,1117024664419754081),(51,245128752427184559622486941706),(52,123707273224246),(55,65592121740307978431389750),(56,14362820694),(58,995415378846400626),(59,114852565094406983399596124),(62,9298276019114752237646),(65,1035946125621125294),(67,66196695330552246881026102),(70,123707272880182),(71,20771317334765021679136902686701985826),(72,777501304934764180010028122139),(73,279804675603064522010156875805),(76,1540279456911474758),(79,76473745609630876006285426),(82,359),(84,91282754466637057448337422),(85,104576326629737570555781146),(86,41875124252256596237297684231201103926),(90,120410349199534),(92,977381185167450166),(93,684626311486234648),(94,168799163856272483142405535100312119197730),(95,977393281540186166),(96,1585320401323098144),(98,990878240020308108),(100,9335043388333347782801),(106,9335043359741414146080),(108,1139547055636545569),(113,124259512279154),(121,14905419600110310195234),(122,91282385720947998554710030),(123,9335174029561080242357),(125,1139534413333717165),(137,10846928735012546469894),(138,12765664863547799822362),(139,11745312913),(140,846820507706404471567714803734),(142,1139547609620979900),(143,127243907139973097386860582),(144,1035929081647317160),(145,91282754655808581957632014),(148,7302553858654636807934968194465862),(151,62478746376793739427595566900417634358),(152,14351864145614947344390),(154,9187577558973266985127),(155,103367400792108542871592982),(157,940931153109909574209830871072),(158,1139547609688113266),(159,9335047882586253582369),(168,9774940824157369249809953751065190916739628892170),(169,52174531574135881641439197620817240110),(170,10994736881380184383498),(171,1486237360290619402),(175,7870322672225898957079418149060642),(176,72544035503376916722491424),(178,3166841946426044110890936057734487742502641690),(181,96722330548270654896406560),(182,12550856818),(183,7261716725888061932480330596040783),(184,307042076882518938999410982946),(185,136904567079064),(186,1139544862250991793),(187,19109822912281631034617071769791774734),(188,1116992773615460380),(192,684626315781218328),(198,1121519464799920224),(203,13577348635934796931113),(206,14497276018),(212,76473561164706486102229020),(213,1932092074401251350),(220,34458075451054643992690728),(221,8855473083357954695207),(222,69823878640316744065187990),(223,203417369329699),(224,563013732679901244),(226,102816619585650),(227,12282388594),(228,12550824050),(229,8295815047059457006195102043095072),(230,111829881547431942942285874),(232,3800385095994014294027),(235,986406528108871734),(237,4243233067197262110767),(239,517946946456313882),(240,626472622134502461034334617715),(241,4612167936026800947247),(244,4612231017211802509372),(253,1116978479159509025),(254,123314123386405015691821122),(255,1441218403963764753),(256,1072111691360620170398830813226),(258,32439351377949),(263,1116992773347049504),(268,109411956121223638827786285),(272,25841274978329),(275,11437526291493953937430),(276,1139531116342124698),(279,1139547609419391129),(280,1121523315305160857),(281,1013429225384730678),(283,3911169165216524091398),(284,1441182670238515217),(288,1008908581581832225),(292,940939013525403961419945697309),(294,85772108693537),(295,123155503128600),(298,76473745596106880232661106),(306,1080966175620202557),(310,6125901788082387373775800200724527),(313,2515266397298923014271456770277404),(314,15053052125886106165314),(315,9335133469124001595504),(316,50031738830877),(317,199018786078797),(320,1139514620849135674),(326,175925887434800),(327,175925887434784),(328,1612345298024603689),(329,175925618933792),(330,837755302798901281),(336,14794739153262386675778),(338,12987052816778924843040),(346,12618117929805699014681),(347,32989308600346),(350,37783175028475312430604314),(352,12027664488512367419398),(353,98531328466168114862940166),(354,1121523865061097589),(355,113811668205622),(356,118211393020018),(357,63779392602162),(358,123708951314577),(365,1008919576698273825),(366,8597218685024632193230),(367,1080947483117223969),(368,7600896313666168094752),(370,4026925088),(371,846849518089030855946956030024),(375,75264635318065312367788238),(377,1026944974553014386),(380,1040450823148953654),(381,2150183032896596138257680794451978),(384,539798077934940003345044529184),(385,1080987069697179706),(387,1121496924475826326),(388,1630361895557636173),(391,896306371617738378730550288463),(392,977381184966123574),(393,33853797224860848480419874),(394,284383376665048475588053373827342429686508730634895394),(395,432),(401,584373289631422130701990486070),(402,9298276025712023183453),(404,4237311745521495003114192224007398627341623330),(405,1504245711217672206),(406,1080987066341130273),(407,416),(416,1080987063388069905),(424,517967839459205205),(425,2211005499581924213504224828604426),(427,9150287690829002579996),(428,1010189298781438891347935494169),(429,846853145309220565352855535686),(430,125904551608353),(431,4026990624),(432,120410953375858),(433,120960977658043),(434,14430134386),(435,14698569842),(436,1974318),(441,170161290326085189071339066576386625175586),(443,819733753772818478),(446,9335065924473090170904),(447,1135039062525976672),(448,75264635367604908268863694),(449,1540279456911376406),(450,11437526324480443850790),(452,940939013525403965817992208413),(454,12618090910408166268950),(457,6369444173129775730842979851952161),(458,1540279456911474710),(459,1558295504352788506),(460,62126165450784),(461,6369444173129812637842476311650351),(462,60152678570768303826577720312196849760),(468,10537345166),(473,122408203798455938494070850),(477,117269494288334069109948482),(479,8855256894083166822423),(480,846825948315481241548315213846),(481,7342772080645354432000200985559082),(483,1013429227600052344),(484,1121521666105204940),(485,343),(489,1139534415481389260),(490,1139534962686836850),(492,463901001410535438),(493,124258908258418),(494,1035907086716551247),(496,413),(498,1761437),(499,1117015867454570701),(503,20605488388512722794080815482061471776),(504,420),(507,118207567044679),(509,188030850195478),(511,53332488683552),(512,563016481593032760),(513,30790016974870),(514,544983387359035417),(515,9298140883638609731611),(516,32438814507037),(517,9150422798818159239223),(518,277330306866150144393750085666),(519,990912328102002771),(521,777502513860601809037712285722),(522,32438814482449),(528,427411269541433626037819477481425268195334),(531,517963990832963606),(533,12683968544),(537,1139547609016713330),(538,68723436552224),(541,1139536064883155144),(546,66524144861216),(548,74962256181087482048905248),(550,66528238829624),(552,50583642456090),(554,4612231017761558331496),(557,76170591763467142023053466),(558,563013731606028348),(559,12618009843415447429145),(560,9298172442926432616593),(561,1117015867454496920),(562,981870490875019297),(563,1080966168439021611),(565,79172421369905),(568,37783175096033157212422223),(569,1441214007192518703),(574,136904298954905),(577,1117024664419123305),(578,194621209362531),(579,4612231017210795745367),(580,1884387),(581,134155586650226),(593,33801217365467661710479232388333880489371964375074),(595,123155772538913),(598,3991996744684384869592982791661288652735299618),(599,424),(600,1139542662221308018),(601,134154512908402),(602,9335169526510470668403),(603,139104932888801),(613,463919145969901590),(614,139104933027954),(615,563012079787966481),(617,544999332492271641),(619,1693419988130136120),(620,1693419987324829752),(621,886434588225968631786351575087),(622,58830449360938),(623,1085493968463388846),(624,68726725247035),(625,1693419988130267224),(635,1558330689328922698),(637,2535581007247792759327057645002784),(638,104577839258251313914986555),(639,20771621605576233810990787261303758882),(640,1693419988130267192),(641,13429788193594314162220),(643,792356586808438597562869219360),(644,465522895143708307142464802077541291606022),(645,14161477815),(646,1116994974383554617),(647,517946396431958042),(659,4464621025927824343072),(660,1657386792527921200),(661,1360149213027319846),(662,24294293571),(663,170161124172583240076407416432733221945378),(664,9150566931048664883227),(665,32989040082969),(666,32438948806682),(667,1711436585663037500),(669,109412029908191688335450154),(672,8486484122404553154610),(674,85769021300769),(675,1711436585662906428),(676,136905641074802),(677,139100771729565),(678,9298280537014675341427),(679,1139547610761887858),(680,9297789591872558473263),(681,481935743771099215),(684,1859791),(686,12349530278),(688,940931148534666677370927677496),(690,13724918087124272185396),(691,13724936101522781667380),(692,916145150349553544317935140914),(693,12349530226),(694,517249969341432039186687935647780430217282),(695,139104932995186),(696,1441220604195176480),(697,8486430074260350001227),(698,96723216235194864068059168),(699,1035951067315855456),(700,1035930176594927674),(702,66194370657973198062354454),(703,118210050629785),(706,7708226811039945284971416212938800),(707,126456119107681),(708,76473745596115128784969842),(709,16376414322),(710,4243215057748501389391),(711,1441184319908610073),(712,414381198463688733),(713,6937153602761000305435512970862614),(714,517972787932479526),(717,428),(721,15089945614031377539106),(723,103366643630194),(726,63779392733266),(727,1139547610090455154),(728,1099002566443196530),(729,1139547610761625714),(730,111230473644546096538320943),(731,8855446079355061403737),(732,1080959577744703520),(735,1135039055814598703),(738,435592502695944759455578502444938909016070),(739,11437765008663691845682),(740,13872496542762007986201),(741,563013732679901276),(742,563003285641101341),(743,1695790),(744,2213861516815712436238),(745,11806479219253095694365),(746,175925887369248),(747,8855364982672240377944),(748,32989308665882),(749,8412701704137785655410),(750,1751936541212622854),(751,14698127502),(752,1769950939722104838),(753,14315123789751604543522),(754,282280554242613596177798856738),(755,1823994135250550790),(756,1842008533760032774),(757,15089887040847405711394),(758,14020088508102268911645),(759,61146921975065661993044060364001869858),(760,113643639274792352479641625),(761,3547451),(762,68723436568618),(763,3186959),(765,3318031),(767,60487216347533177735584826015986638892),(768,3186971),(769,123155772473377),(770,3318043),(772,3514653),(773,1035927977571672118),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,8855446079908441612441),(780,3187043),(781,1261721),(782,481918149437308975),(785,2150183023526277184971203076702218),(786,1139547609687883890),(788,76473745596098084139671666),(789,931043344219167655751412285492),(790,12618009843414642122777),(791,463901001343385614),(792,3547439),(793,517972787932512298),(794,963869287847886934),(795,1695919),(796,544997684231733304),(797,4464621029226963460152),(798,837769589873303595),(799,3547447),(800,1121530462734590009),(801,131955220627553),(802,10536534049),(803,123155503726625),(804,14020088512500852293692),(805,108202661326189092844003375),(806,1859759),(808,277330306866150144393750110242),(809,26391433527334),(810,119852942090307),(811,206716307021912),(812,3547457),(813,3187015),(814,53332421484570),(815,12282175630),(816,931005871798895159290219675704),(817,3318091),(818,14942313105852063088706),(819,15052993570294320398402),(820,30789479956497),(824,896344759624724147112873033802),(825,1441220604195176496),(826,11585037196439035723823),(828,1008908581313396769),(829,3481935),(830,3514703),(831,3187027),(833,563003285842886688),(834,1116994972370288697),(835,3449175),(836,2329664114094884505091516547099688827202001722914122252317),(837,3514711),(838,1117024661197946937),(840,11806479223651947700256),(841,13356005721448725102666),(842,53330005327897),(843,66527433523256),(844,3514715),(845,15101255833),(846,9298140911124588765262),(847,13208413748962376736809),(849,563016481593065532),(850,3514721),(851,113811735650449),(852,15167873138),(853,11585118278274758623261),(854,138550948626493),(856,3383655),(858,3449191),(859,1135020364117450849),(861,1017932277471658098),(862,102816015401074),(865,12618036865563303231567),(866,3416427),(868,3481963),(870,517964540790104090),(871,130872972157180921396854798),(872,8782530966338483356790589680271374),(877,139104932872306),(878,563012083009732650),(879,1139547610493419634),(880,1441184320109936669),(881,136351656902713),(883,139104932290674),(884,911198831170329072692273528880),(886,8276094665860160089353458796740640),(890,15369388146),(892,916148173106842457456457416754),(893,255045873673483133110347685898),(894,123155504037921),(895,1121530462734835865),(896,11807033199944372977696),(898,279804675603032996812295643170),(899,13892796561),(900,3758489632),(901,563012079788089376),(902,481917599077490714),(903,481918149437284378),(904,563003285909995552),(905,1080959577744670752),(906,32342566095827116572925966),(907,886401642377635721902182555727),(911,12282282098),(926,517946396499173398),(928,517973337956999210),(933,303),(934,321),(936,8486340006663701348390),(941,108203325485551235583762470),(945,927841585306451985),(950,503638508511097504924904710654718487437346),(958,67707889516590669651984416),(961,927841586380546102),(966,927827290380279867),(973,72542264476330953554747414),(977,4243233054552609906714),(979,53330273763357),(980,927784408151613483),(981,544997681010171936),(982,76473561110659443088392348),(983,7748434218219788238904),(984,62126433886240),(985,8302030241399103266870),(986,10336018574),(987,1080977172481187894),(989,32438747373585),(1007,9150593984536695742522),(1026,127005807738934),(1029,981868287690743863),(1040,91277847448039477437923375),(1043,916145147618989501822013947920),(1045,4543636121564092401994488598618144),(1049,76171182081785596146475040),(1051,9298239938636793921578),(1096,1117024662808625249),(1097,1117024664017289336),(1098,196819561537603),(1099,1932092624492707862),(1100,196819561537571),(1101,116010759012502),(1102,9150621011627119288416),(1103,109412029908202684592807978),(1104,11745239067),(1105,846820508149126327687409426454),(1106,62126366629905),(1107,3449209),(1111,563012082002780192),(1112,1932094823784333338),(1116,1532057),(1118,3481959),(1119,123314123386405014953541657),(1120,1892398),(1123,100615380738099),(1124,11142297321521979711530),(1125,1441214006924009504),(1126,8855419025868775497821),(1129,100617260548135),(1131,11142315338119512449038),(1132,118209782169742),(1133,1396182408629731366),(1135,74961665921321318558793817),(1136,76473450448206100000374941),(1140,16980386011),(1142,15101141145),(1144,16711950489),(1145,411078048925822023393198867443441444667426),(1146,14429659278),(1152,1286294),(1154,9187577554574884929689),(1155,3449143),(1160,3416379),(1168,139103523578009),(1169,1139536065151606984),(1171,981870487184031777),(1173,3481903),(1181,118209245290641),(1184,16980418780),(1185,2535600816101810032318700660940834),(1186,1121496924475957398),(1188,1040432131183337622),(1189,9335079442422691348680),(1190,9150593984536427307062),(1191,3416445),(1192,1117015865104793657),(1193,113811198787734),(1194,14315123807345938333762),(1195,16980418748),(1196,1135006073687965820),(1200,120411020517559),(1203,1794198),(1204,3416411),(1212,8486484121853924925523),(1216,1035930179346415677),(1219,13208413754460270542886),(1222,16711983288),(1223,9335151500564874297500),(1224,12765664862997775466522),(1225,3481969),(1229,94905289007702009469853725),(1230,8486484158686758821927),(1231,3449203),(1232,14056981996249688064074),(1237,13872496542763753201720),(1238,8265118744350733107257),(1240,3652689537967054733318),(1241,264949393987766175309473579014),(1244,3416435),(1245,11142315338119445266446),(1247,14698381499),(1248,136346555850807),(1251,104576695564622343550132250),(1252,111829918476942290041921591),(1253,8855274888140710928435),(1256,7600743172038122463310),(1257,120960977617083),(1258,52174511276858908223245567086349860904),(1259,13208332681418425950255),(1261,1728666),(1263,94909974701381909530165295),(1264,1135039057962598461),(1266,15369437304),(1267,1035948325248549047),(1268,109411771653779054783848495),(1271,307042983687456028022492430370),(1272,101167352111273),(1278,1794231),(1280,14429905038),(1281,123314123386407213708361757),(1284,9298086821201158496334),(1285,139103322202328),(1287,131951059410991),(1288,14020088508102268911676),(1289,1499290),(1292,1026944424662982860),(1294,13651113095330943262770),(1295,136351858401432),(1298,1507511),(1299,1499302),(1306,136903694032953),(1307,1035928531555958934),(1309,15436538030),(1310,16711950551),(1312,2028404386284037923462673126735878),(1313,12765709902292852490266),(1317,927840490828922958),(1319,1080983767000760399),(1325,132506990739505),(1350,247615514018881117783834509318),(1351,1121520016703504534),(1353,1441220603993653277),(1354,7505387856700126030729720984199195),(1360,1040449725517127830),(1362,13892763793),(1370,221199),(1387,1121530462130856089),(1392,136904298954967),(1396,13208413754460270772294),(1401,130306826453197),(1403,1843289),(1404,1843293),(1405,14351922710003631538191),(1413,1121530461929537689),(1414,1441220608355901472),(1415,1121521666105114777),(1417,37783396502000237560561704),(1422,1843413),(1424,1040450275608510671),(1425,1228827),(1426,11806425144171730042905),(1428,2454431560583041301546289728946210),(1430,102816284000410),(1435,14315123789751940145186),(1436,1139544862251253964),(1438,15089999657227509891106),(1440,1139544860908806301),(1441,2028456387322359838346025126608906),(1442,13355924648406880313355),(1451,11806479189566281744401),(1456,127008023109787),(1458,14698561741),(1463,1163287),(1465,1261591),(1466,221207),(1469,487304290122605574901487157182466651111458),(1474,1639378441600868396),(1475,1139543211641249949),(1481,503638508511097500995821946896978467684418),(1484,14905419600110645796898),(1485,916177787583101432530488442964),(1486,819754099772031030),(1487,113812004118673),(1490,222108463186019),(1491,14765744330),(1492,12550643854),(1499,9335079442422691332250),(1500,1666466566462398514),(1502,120960977584332),(1503,1761467),(1505,1247046469598402444111371694857565554346160134192789567782743683227720),(1506,1794263),(1507,136901546647641),(1508,1139544862318362829),(1509,1261583),(1510,136905572950073),(1511,15975555966604409176111),(1514,1441220604195110944),(1518,247605539200129040543652315146),(1527,1035946125889749142),(1532,411077715929231053555777641852316439298054),(1533,11437499272096421175334),(1534,8043708243427744768027),(1539,14698569870),(1540,139102919409821),(1541,8486511180284925698087),(1542,11585118260682304167978),(1544,837748703112060986),(1547,927843787484307514),(1549,125907906732129),(1553,12550643862),(1554,1080987069697146934),(1555,1080990368231374945),(1562,837768498281513018),(1564,810742502202220602),(1565,120409074057386),(1566,1794201),(1570,12282183833),(1575,9150593952648576835612),(1577,1080977172750008378),(1580,139103523578071),(1581,2535548817784198423396314847182882),(1583,131956429406352),(1584,120410617790618),(1589,1974499),(1594,118759470399542),(1596,1466522),(1599,1135030815786868892),(1601,13577348635934797389872),(1602,13577348635934797389871),(1606,12765628834750780792858),(1607,990912328639144093),(1608,13355929156955920621615),(1611,9150548933144977547322),(1613,1117015863091470423),(1614,1117015867252736089),(1615,7896134288640320413774),(1619,15101288605),(1624,13208386729564038815782),(1630,1499293),(1632,101167351906446),(1633,1117005966950203505),(1635,9298276032309361516649),(1636,11745280145),(1642,13355924648408021327914),(1643,1499278),(1650,8412728729038313152669),(1654,1135020365459718257),(1657,247606446115881703097323814922),(1658,9150404784419448447030),(1664,103367622207080622914215958),(1667,11437499272096421175318),(1674,136905641173177),(1677,1035926881885814886),(1678,9150620988537844391975),(1679,139103322177693),(1684,16711983320),(1686,11807051172558286553136),(1689,13872496536165609562167),(1693,122408351372412926619615298),(1696,2434178864865948503441732438204450),(1698,123315045737123898500644930),(1701,123315045795672343192510530),(1704,1286297),(1709,125359426347161),(1710,113811198754843),(1713,13208332681419566997542),(1714,142),(1715,136904500322523),(1718,1080977168656080974),(1721,16980385949),(1723,921139219441970303187357696050),(1724,10884029392041627942946),(1726,1117005969499996217),(1728,9150404814659709632569),(1732,136904500322461),(1733,1080977172749623354),(1735,1139540462795194525),(1736,109411734719758510718410799),(1738,4125806661722910743014263376384913609589063714),(1739,111829881506892948957519927),(1740,594245071879327059109264850984),(1741,122407096840672632358789126),(1746,1116994970222714923),(1747,777502516148421481818412220463),(1748,1080966172666880043),(1750,1080947480969617441),(1755,9150422813660022513722),(1757,810742502202146832),(1758,9298086840441269624910),(1760,8855139800492855271457),(1765,1135009369000632363),(1767,1040450275608486038),(1769,125903745982561),(1774,7896044216647773003834),(1777,9150512881256066572303),(1779,11142527033691016134703),(1784,1117016417008943256),(1787,125359426855065),(1789,8486484144393913065499),(1790,8486466127797655748697),(1792,120408268578961),(1793,79172421369935),(1794,113259362263146),(1796,9150666047630171045977),(1798,1499193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2519408 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce43e985130f85 0x8cc3e48087068e 0x8cc1888462810f 0xfd45c94189817e) (w 0x13741a48419133e 0x1f2c30583ff07e2 0xbf63e8804d0f82 0x18f417e85170ec5)) (q (w 0xbf62c083050f42 0x9fc5ce81ad0645 0x1f4c5c385050b82 0x113c11987c9067e) (w 0x13720d6c0bf0172 0x1f4431e82f90c16 0x1d0213fc7a105d2 0x1f3c27787d10c7a))) (q (q (w 0x1f0c13f8517063e 0xbf43908029035a 0x21c3e38189074a 0x1e843ec80b9089e) (w 0x21e11987c9017e 0x1b142d683f509cd 0xd8c3e383ff065e 0x1f442778555009a)) (q (w 0xcfc3e185170c16 0xaa447087d31682 0x8cc3e487cd0546 0x9f42e0806f074a) (w 0x1f6405c844f010e 0x1204097406f817e 0xb6415086811736 0x1f2c3eb88a709c6)))) (q (q (q (w 0xfc44cf87c1060a 0x1a0c67a83ff084a 0xe2c02683a50f92 0x1f4411980bf07ce) (w 0x2b43c1408780de 0x1a0c3e385a5017e 0x1f241d2804d00de 0x201430540ad8466)) (q (w 0x2f0c3e7412f815a 0x21c2c087d1100a 0x1b141f8899f0d6a 0x34ec35f812f065e) (w 0x1f0c19c82a10d02 0x1f2c34180ad058e 0x1341d283ff084a 0xc1403782330f92))) (q (q (w 0x2e2037c7c1017e 0xddc1d4408787ca 0x1f2405c808707d2 0x2fc15482a30466) (w 0xfc2037c06f02f6 0x9746ca4087933e 0x2e664f880e815b 0xa3a05fc32510a5)) (q (w 0x6ac2cd412f842a 0x6ae3a6828c8313 0x77c36685a90595 0xcba0d6c1b706aa) (w 0x20e2119ca11129e 0x10dc4a0427f884e 0xaa627887408543 0x146c20b85531025))))) (q (q (q (q (w 0x204a163c85d1282 0xb1c4ac84710a36 0x18d468d848106aa 0x3fc5df851910ba) (w 0x16c441c80fd01f2 0x9fa163c497093a 0x15341d28a3700ca 0x73424381af10d2)) (q (w 0x12641568d1b0902 0xfc44cf883912b2 0x3e407f80fd0c6a 0x9fe24b849d0b62) (w 0x145c4098af90aa5 0x20e41aa82c704fe 0x3e407f80fd0c6a 0x217424b849d0b62))) (q (q (w 0xbf6706847285f3 0xaac43483c70a99 0x9c43518499055a 0x21461187750846) (w 0x3fc07c895905f2 0x12742d8883901fa 0x144426f42f9892e 0xc5c32c82fd10c2)) (q (w 0x16f412c82c7002a 0xb1e17c849b093a 0xd7c104822513c9 0x25c6228753005a) (w 0x96416386350d9a 0xbe44a085bd082e 0x126c24e84970b62 0x20e407e80ff01f2)))) (q (q (q (w 0xd7c65e835c858f 0x2634104849d0dfe 0x97c0d4886c85f3 0x1274153825904c2) (w 0x1f9c17c81a98936 0x125c2c542f9858e 0x112c1414311893a 0x127407f85bd1282)) (q (w 0x216218fc49b01fa 0x218424083238a22 0xc7c4ac81e9090e 0xc4431a81a91072) (w 0x21a407f80f901fa 0xbe616387e705f2 0x217218fc20908e5 0x1d3417e42f985f2))) (q (q (w 0x105465e877485fb 0x54664872f034e 0xc9604281a905fa 0x296a1b1c2090355) (w 0x6aa1bbc49b0932 0xc9443083771c1a 0xb1c17c87e70352 0x66c1bb8860858f)) (q (w 0x8244c68d8085f3 0xc9607e80f901fe 0x5ce0b983e31a51 0x6a40ef8b751a0d) (w 0x1f3418b863f064a 0x30e43a9437b858e 0x3f407c80ff0be2 0x45c00a43a9847a)))))) (q (q (q (q (q (w 0x4fc1f3c097078f 0x6ac1af86cd05f2 0x250412c8281082e 0x8f41d4886d12ae) (w 0x21a41f888a7064a 0x18d418882c702e6 0x20e407c80ff01fa 0x156c0ad89b08753)) (q (w 0x274092824500da 0x341c4e48d970356 0x6a40ef8bfb036e 0x18d418883a90fce) (w 0x3fc07c83251072 0xc5c2f9863f01fa 0x5cc43483f1133e 0x1f9a1d4c2c70f9a))) (q (q (w 0xdee1d48bbf06f6 0xfa661180550de9 0xfae00a80a3022d 0x1f9c0d481ab05f2) (w 0xdec163832507d2 0x1ec00b809487d3 0x5e07c82a707a2 0x1c241bb81a710c1)) (q (w 0x1cbc00b875301c2 0x3e411a832507d2 0xea4163817301fe 0x9644ab886c802f) (w 0x1964192835f1526 0x5c3ba82c7062e 0xd741e8819c812b 0xea41bd8017012a)))) (q (q (q (w 0x25621c8c8e802f 0x105c21c85ed0ee9 0xaac28d885d177a 0xa844ac832f129e) (w 0x218407f80fd01f2 0x1f9a0b9c0170a2a 0x6ac12c81a9137e 0x5417c8017064a)) (q (w 0x27f400b417382e6 0x144c05a401782e6 0x25c46c40b58a2a 0x204c0bb8c8d005e) (w 0x1e4c246827f0a26 0x2d441c841d0ffa 0x3e44ac80171092 0x25a428a80ff01fa))) (q (q (w 0x5ce42e849f065e 0x3c28985c50785 0x7dc42e84810b2a 0x5cc3e6810d03e6) (w 0x3f407c87fd091a 0x145400a80b501fe 0xcbc36283f1120e 0x2d619183e10c9e)) (q (w 0x26346c081730645 0x3f407c80b50412 0x8244f240b581fe 0xfc448381f311b6) (w 0x542888d1b021a 0x3f407f80f90a2a 0x1bd42d881af0f9a 0x2d624e8497016a))))) (q (q (q (q (w 0x48607c83630241 0x5ce37a81af0be9 0x9840f181210f99 0x5ca090c0150fce) (w 0x2820b9c7e70296 0x2e6422d8605016e 0xba401182f10786 0x137436281b5012e)) (q (w 0x1204197861d0e1e 0x204c0a5812102e6 0x1444289885d1a36 0x1f9c1308515002a) (w 0x12341558959016a 0x3f407f80f90f26 0x1b141e140b5802e 0xa0c2408441065e))) (q (q (w 0x144c4ab89411a36 0x3f407c80ff0a22 0x31143a94121816a 0x6dc04b80e50f9a) (w 0x212430e870f05ca 0x4820b9c015002e 0x8f400a885d0296 0x127424b858b0a2a)) (q (w 0x126452d82e48243 0x1dd406f82590936 0x4843f3895704fa 0x2d600b8849016a) (w 0x48610a83af0a4d 0x39c3ba8e011b75 0x3f407f80f901be 0x21220bbc0171092)))) (q (q (q (w 0x2d443080171836 0x66c0b9885c8353 0x1f9c05a8861002a 0x8d64ab82590622) (w 0x8d413ec51b1835 0x2d443080171092 0x12340e58d4a846b 0x5c42487fd0f26)) (q (w 0x217405a8861034a 0x21843f388af17aa 0x3e411a8959016a 0xaf20e5c0ff01fa) (w 0x177c41c841d1142 0x8d44ac8261007e 0x39c6dd80df0eea 0x1f9c1f0864f0396))) (q (q (w 0x3f407c80171092 0x66c0b941cb81fe 0x218442e81cb002a 0x8d44ac8261016a) (w 0x1f9c07e80ff01f2 0x15fc3ba41738622 0x212407280df0ea6 0x21820e5c173002e)) (q (w 0x5c42480b504fa 0x21a40b08d80846b 0xe94409859f0a2e 0x126424e83ff067e) (w 0xe6410480171092 0x72c07e80ff01f2 0x2d44308235002a 0x14a41a3808e82c3))))))) (q (q (q (q (q (q (w 0x1ff43c9848d0b56 0x1ec40cd80171092 0xf8436c81cb0732 0x2d44308235002a) (w 0x170c436408f82c2 0x9640b08417011e 0x72c11a80150f62 0x2d4430849b093a)) (q (w 0xb940ec8704811f 0x1ff43c9848d06be 0x3e44ac842510c2 0x5c42480ff01fa) (w 0x5dc20b8941016a 0x2d4430885d0382 0x25044ac841d1072 0x3fc07e80f9082e))) (q (q (w 0x1d4a0b0c0171092 0x543d880e51aa2 0x1dd405a886102c2 0x105c4a08959085a) (w 0x212407f80fd01f2 0x9644df4161802e 0x256420e883902c2 0x5c42484171282)) (q (w 0x3e407f80fd02e6 0xe9469488de82c3 0x5c07e80f901fe 0x5c42483ff011e) (w 0x30f43a9408f82c2 0x5c424808f01ca 0x9c4119885c811f 0x1dd4229894112b2)))) (q (q (q (w 0x3fc07c82ad0556 0x2d4430801701fa 0x374a047c08f02c2 0x5cc0d4808f173e) (w 0x5c42480b510c2 0x1fb2047c921002f 0x5c15740b58732 0x3f600b892281f3)) (q (w 0x286207fc0170875 0x5c1e44161802e 0x5de00b858882e7 0x2c3a0d4c017096d) (w 0x5c4a541cb802e 0x9c600b8bb6846b 0x176a0dec0170379 0x5c314427d802e))) (q (q (w 0xa0e00b8d8884ff 0x402150c0171ab5 0x5c6724101802e 0x95600b8254854f) (w 0x37da155c01711c1 0x5c6b342ad802e 0xaf600b8c58855f 0xbca04fc017013d)) (q (w 0x1ac1134017802e 0xb941bc8d40844f 0xb1e0e0823306be 0x6bc1ca834d0865) (w 0x1ac2cd84030d16 0xbe6036838285e7 0xa6c14e85570b59 0x540a584dc8623))))) (q (q (q (q (w 0xc8e3ed829d0532 0xc9659080571b9d 0x9842b8815317a9 0xa6c14b818882a7) (w 0xe5a1b1c7f706bb 0xdde14d82991aba 0x4341bdc0a50955 0xf0e14e82970753)) (q (w 0x1ffc28a83a90f49 0xea614e82970a22 0x1d1a1e4c15d0c45 0x105c32a40898112) (w 0x1fec404847911d2 0x12bc364833f0d26 0xf0c3ff85170fea 0xea4401829d0532))) (q (q (w 0x20021e1c7a51002 0x1941bb43e98646 0xa5c2cd81890d32 0x148429643778536) (w 0x12bc35a86c9094a 0x1ffc14e829707e2 0x1fea1d4c3a91006 0x150a1fcc33f1416)) (q (w 0x108e0d78087810e 0xea61e185190751 0x25841b08b6502c1 0x17b21e1c3a90f82) (w 0x14443b488031342 0x105c21b84391012 0x10c6400829d0532 0xa6c14b83cb0131)))) (q (q (q (w 0x10c423a83a50867 0x1d1a1e1c3c30fee 0xe9426c808f044a 0x202428d87f507f2) (w 0x1ac436286f70d26 0xa5c57484bb0d66 0x1454401829d0532 0x153c277852c87f3)) (q (w 0xa643498809086e 0xea218c801053a 0x12fc08986210bf6 0xa7414b84a50956) (w 0xd0c1d480030002 0x1b2c35a867d0656 0x146c3fa84310d8e 0xa5c40083f9100e))) (q (q (w 0x1454401817b0532 0x12ba000c3c30ffe 0x50461d40038cf6 0xa6419181c509ba) (w 0x41d487c1053a 0x19418340019002 0xebc0c48747100e 0xa6c14b84330762)) (q (w 0xee1d487c1038a 0x5b61d4816d0f81 0x1fd4400851b0645 0x43fd816d067e) (w 0x2c413e41c59006 0xf0e1d487c1010a 0x1454400803b0645 0x1fdc0e280010ff6)))))) (q (q (q (q (q (w 0x2f240b940018786 0x4ea01dc4cd027a 0xddc1f44173874a 0x1fdc00087f902da) (w 0xea43e082c90fea 0x28043e041c58fea 0x13dc06943778752 0x624197806512d2)) (q (w 0xa6414b83770fee 0xdde00087f90536 0xe5c04d8cbd0ed1 0xcac33b89690536) (w 0xa5c0e28377005e 0x1f6c00087f90532 0x61d487c102da 0xea43e080851201))) (q (q (w 0x5b421987f682db 0x1e42118306838b 0xebc1d888070e8e 0x1f0414d829d038a) (w 0x40b687f70752 0xa74043416d8ff6 0x6bc043c0010536 0x1d1c03c8307038b)) (q (w 0x10cc1d783b1100e 0xdea183c3a90f82 0x200a1bbc29d052e 0x25243d283990a22) (w 0x82408183770ffe 0x2140e28203040e 0x1da406f83070fee 0x1fec1d487c102da)))) (q (q (q (w 0xe001832a82db 0xd8a0e2c299052e 0xbc0688065010a 0x7161d487c1038a) (w 0x2641d2847b02d9 0xa5c14d859b0d16 0x1a5c0e986508533 0x21c2d687090732)) (q (w 0xf444038747044a 0x1fdc19283a5079e 0xa740e287f50532 0x414f829b0f12) (w 0x5b20e2c49f02da 0x28f44034299857a 0x414c88090622 0x96418f429982da))) (q (q (w 0x1940f081bd1006 0xd7432c80fb0a22 0x202440083170646 0x1f040b685810622) (w 0x1e9414c87f70752 0x1bfc04440fb8002 0xd7434585550132 0x3ec403859b0b5a)) (q (w 0x5b414d829d052e 0x1fdc0e283a90f82 0x22600087a50532 0x1ad4255808511a5) (w 0xa5c04383f1035e 0x1f0404487ff053a 0x166440340fb8752 0x22541d285830972))))) (q (q (q (q (w 0x1a2c2aa86b50132 0xa5c2cd85ad07e2 0x1ffc000829b053a 0x22607d87f70112) (w 0x160c04c82bd0fed 0x1a2c35a8809112a 0x166c2d683f10622 0x5b414d829d052e)) (q (w 0x3ee40387ff0002 0x3ea0dec5190111 0xfea044c0890a32 0x81c2cc8065079e) (w 0x12ac44a81030972 0x1a2c0d785550d6a 0x166c04385ad07e2 0xa7414b81bd0ffe))) (q (q (w 0x2240b680010536 0x2f32000c3a90f82 0x1d401d40878aaa 0x22600087048077) (w 0x59c0cd819513dd 0x5b606b86e081f7 0x1fb20dec0e10471 0x22143e988830d22)) (q (w 0xf843278574838b 0x20646be839883c3 0x11e43d980f8852f 0xdac605829991da) (w 0x1f2c2f58275067e 0x49c68e815d088a 0x24ac0c2818301d6 0x66c0f081d5095e)))) (q (q (q (w 0x41cc86e3052e 0x1f241b58298824f 0xcd419f833b0cca 0x1f5c0b4822301e6) (w 0x264c3c287cb0dd2 0x1b8c0ea819b095e 0x2ea40bc42998002 0x222c38585d30fe2)) (q (w 0x1eac44986e3011e 0xe64093802f0532 0xa5c0f083e10c9e 0x5e60008afa824f) (w 0x50411f82510fd9 0x73c59b8179030e 0x1a340f98445035e 0x1e643e981bb1106))) (q (q (w 0x241c14b812710be 0x964257892b07e2 0xb4c271412783c2 0x1a3a0a0c4c1094a) (w 0xf1419583970262 0x1e52098c001151a 0x94607580f11ac6 0xd7a14bc0011685)) (q (w 0x5ec51b429984ca 0xa3c09589d48537 0xa7632c85f30baa 0x9f6058808104f9) (w 0x133444282610a8d 0x2c420884170aaa 0x31e4259429f86ce 0xd9c197894f053e)))))))) (q (q (q (q (q (q (q (w 0x1eba14fc7ed0162 0x30f43ac83b706ce 0x1d6410d8883105a 0x220c0668c3d00aa) (w 0x1f4c14f827d0162 0xa7e70483fe84fb 0x2cb213ec9fd04f9 0x7241ed84890a32)) (q (w 0x9f6058836704fa 0x235a183c05512cd 0x22e403143118e96 0x17c0f383870186) (w 0x14cc3ac405f93a6 0x17c03f80730fa6 0x17e05889bf04b2 0x35c42780950ef5))) (q (q (w 0x17c45c87591b5a 0x17e18380b113b6 0x220a031c48110f1 0xa2c1c940958506) (w 0x334032879a8187 0x1fb44fe8c3d0162 0x59202fc27d00be 0xa620f3c7a70c0e)) (q (w 0x80c10480af0146 0x36a4022420380b2 0x36c39a8cc9002a 0x1fb410381030406) (w 0x2bc05180590ef6 0x116039861b012e 0x105c4668479109d 0x80e30d80a300be)))) (q (q (q (w 0x166c34c8c8d10f1 0x17c04b883f1032 0xada103c2030c36 0x1fb413380971b52) (w 0x23c442827d802a 0x1dec05782070c6e 0x1cd2103c61b0146 0x213c3bd80dd154a)) (q (w 0x52c1a482fa81bb 0x114432e83ff004a 0x10c00a85910c5e 0x2a9447a8735005e) (w 0x20fc438832110be 0x17c05787ed012e 0x37442782030ef6 0x2d8403980a3040e))) (q (q (w 0x1143e9882d0c36 0x213c373829e8087 0x18dc13e88850d9a 0x20fc06e80430716) (w 0x17c057809700e6 0x80c30d80a30ef6 0x79c14c4043840e 0x99419685d707c2)) (q (w 0x80c103884f0086 0x2bc05187ed0ef6 0x217c3cc861b012e 0x370406040438002) (w 0x84c0de4045919a 0x213c0d4888481bb 0xf943bd80450d56 0x7e4045821b1106))))) (q (q (q (q (w 0x5428b81bb17f6 0x1a840db80430eb2 0xc5c2f9863f07c2 0x146c02f883f0fa6) (w 0x18dc28b8a3a8117 0x524033408b8116 0x18bc0fc84ab0286 0xbc0dd8217041a)) (q (w 0x254c06980150b8e 0x10c3ac81af00b2 0x1f4c1d182b110e2 0x12bc45e83170c7e) (w 0x22c1b28aa10592 0x213c1f2804480cf 0x15542698883151e 0x10c3ac80670966))) (q (q (w 0x1a843e9819d074a 0x22c1b282c907c2 0x64c520404580be 0x48c41080310066) (w 0x85c552873510f2 0x217c0dd81f703f2 0x1ac0f58871047a 0x10c3ac85cf0002)) (q (w 0xc5c31f8631105a 0x231c2ec4031808a 0x99404d816d0067 0xf84327823d0ef6) (w 0xc43e98cbd008b 0x17c41f80430eb2 0x19e109816c8063 0x173a018c5170061)))) (q (q (q (w 0x1d64383873501ba 0xf8432780530086 0xc6018807f0fa6 0x290c15b81690a05) (w 0x2a3404e89e90da6 0xa5c43c8da90cca 0xccc1a782b30576 0x1e64427845f0c5a)) (q (w 0x206411e875910be 0x1b242cd86990d16 0x22e000882d095e 0x34042e485550965) (w 0x22c14188830436 0x45c02b8055002a 0x28c0188759019a 0x166c34583e10dee))) (q (q (w 0x20b41df805f107e 0x22e0f5804307ca 0x53c30c848519a9 0x21e419b829712aa) (w 0xe5426582b3069e 0x217c3cc838d0706 0x1b242cd868b1032 0x276000883f095e)) (q (w 0xd0404e83b70129 0x20b41df808b0e6a 0x17c021875907ca 0xc60f580311032) (w 0x22e2d783d50475 0xc60188cbd0fa5 0x10c3ac807f0089 0x11602f883f0062)))))) (q (q (q (q (q (w 0x1d641f0864f00cd 0x1f4c018877b0086 0x2efc3f64031808a 0x152c46640458062) (w 0x36b434183ff110a 0x17c41f81c3012b 0x16dc42780310fda 0x25204ec043008a)) (q (w 0x2741df84270392 0x213c022882d0b6e 0x1fb4021805f107e 0x43411340458062) (w 0x1fc4a28882812b 0x14cc1af87d3044a 0x1d64129825904ee 0xc43f680af0086))) (q (q (w 0x14cc50987d2813b 0x10c3ac809d13c2 0x31e401887ed015e 0x35c01887ed015e) (w 0x2763bd80430eb2 0x19441f8af7084d 0x2746118081105a 0x17c01887ed008a)) (q (w 0xb7c08b86bc808b 0x1142d382590a66 0x274611807f0fa6 0x1d6401887ed015e) (w 0x44d940318086 0x11600083b28087 0x17a2040c0010bcd 0x4332409d8002)))) (q (q (q (w 0x45e000895481bb 0x17720a7c0010ccd 0x42f041938002 0x6f6000856c833b) (w 0x2ca20e1c0010df5 0x469d41c98002 0x80e0008bf883cf 0x13ea103c0011a89)) (q (w 0x4520420d8002 0x8ee0008a02842f 0x366a11ec0010651 0x400242538002) (w 0x9de00083ee800b 0x24a13ec0010d11 0x445f40938002 0xa7e0008942852f))) (q (q (w 0x7f215dc0010da1 0x413a41fd8002 0x596000816484eb 0x14ba164c0010dd9) (w 0x41ac42df8002 0xc1e000837285f7 0x54205ec0010179 0x462d41518002)) (q (w 0xc8e0008420863f 0xc52192c0010775 0x18fc0fb40018002 0x1f4c00a81bb062e) (w 0xc5611987d88377 0x1f443f5869110f9 0xd84208432990fe 0x18e41fb8986865b))))) (q (q (q (q (w 0x66401a8182866f 0x2960528cb08683 0x100c2cd8539112d 0xd2610d806b09a6) (w 0x85426b853903e9 0xd3e2b8873a83eb 0x2d121acc02d08f1 0x67430f42f585ea)) (q (w 0x64c2f141138226 0x1fb41b1c25b06bb 0x91a1b2c79910be 0x128a1b3c2450042) (w 0x120412e88bd133e 0xb9425783f10e12 0x217c43c8445086a 0xa1c122436b8f32))) (q (q (w 0xc5c48385f31a0e 0x1d021b9c1b707e2 0xae400140bd817a 0xdde4e587d28007) (w 0x3521bdc5a3029d 0x7742594387882e 0x1d423c41dd83ca 0x79610d863880eb)) (q (w 0xadc0a18149042d 0x52618b85f3048e 0x86e3c083570ef5 0x194a123c06503ed) (w 0x79c07943579816 0x213418887e2871b 0xcac17885448623 0xe8c158859b0cfa)))) (q (q (q (w 0x180c017804105b6 0x249c02d84a700f6 0x1ab40ef42db978a 0x1ec16d80d08727) (w 0x1c3c42642db894e 0xb6c3b8825f012e 0x180c66480150482 0x1ec06684a700f6)) (q (w 0x6203dc3e5094e 0x6602380490272 0x11e33c80a30189 0xf9423d83d10499) (w 0x1a8c3c0404980f6 0xa9c35680d70efe 0xf3c15e8479082e 0x1a6c015847b00ea))) (q (q (w 0x58418c801880eb 0x104166847b079a 0x1ec5e2869b00ea 0x66c0f140198092) (w 0x1d6205888a8093 0x1ee0ef82870e79 0x62062c5610a01 0x35443bc4019977e)) (q (w 0x11a432380df0273 0x7f4168838282c3 0x1652103c429040e 0x1372153c0090016) (w 0x3fa010c0210046 0x8e09e86df09a2 0xffa07fc2610a65 0x974479413d870e))))))) (q (q (q (q (q (q (w 0xb462208770859b 0xe5216dc33301b9 0x229c483868703ea 0xbce10982f283eb) (w 0xce41ad867f022d 0xffc343830d084a 0x1ac265411787e2 0xd6e21385928633)) (q (w 0xcbc4dc83770df1 0xf84327815286ef 0x1c2c0a9c32f1222 0x1f2c13b87d68707) (w 0x98416343878f9e 0xea642a884d0747 0xec63c88847109e 0x137438489c10fa1))) (q (q (w 0xede27f82de8767 0xeee19f82a51039 0x45e3e187cb022d 0xa72006cd790019) (w 0x52c18b829d8322 0x6121dfc261086a 0x219a0c2c18708ce 0x8940b643c38cae)) (q (w 0x1f8c4e387ea878b 0x143420087f2879b 0xa7421a43d18fe2 0x149c3f143d5862e) (w 0x1d921f4c7f10a1a 0xdbc13a4205840a 0x17ac14b82c884eb 0x1a8a14bc333043a)))) (q (q (q (w 0x1fcc3b386ad085a 0xfde040862687df 0x321fcc4450fe1 0xfee12e825b034a) (w 0xeee15283bb1105 0x4ba205c1fd0591 0x14ec38643fb87f6 0x9c411a809705d2)) (q (w 0x1a5a11ac34d0296 0x14ac3cc4271881a 0x1c2c40f441181d6 0xc1c14385848843) (w 0x13c40cd8197066a 0x1fc43f587ed0fe6 0x1c0c36c87e50fba 0x98414e442387c2))) (q (q (w 0x217c4428da9086a 0x1d214ec3170fda 0x2132212c68d042a 0x2072213c83d09fa) (w 0x161c04b88430156 0xb6c07940ab9426 0x82419b42db84d2 0x2fbc44d850b0206)) (q (w 0x8543d583fa866f 0x1e543e781b7088a 0xf84327887110ae 0x13a21fdc3f1120e) (w 0x35da214c14709f2 0x17ac36a86f30bfe 0xfc44cf825b04ba 0x51c0b384e88863))))) (q (q (q (q (w 0x4b409280a482cf 0x12041af87090862 0x320c0b48170814b 0x4b610f8223050a) (w 0x2e141dc80dd0da5 0x5a61ff827b05ae 0x4b63d8812d0731 0xb420b8c489002d)) (q (w 0x1bcc3154223886e 0xe9406a42d18bd6 0x1254249853681ab 0x1c41d786c28867) (w 0x1104114832d069a 0x21d409b88428453 0x87c2b180c4865b 0x10ee150875e818b))) (q (q (w 0x1d1421fc08f0fe5 0x8440d282928887 0x260408e82aa8527 0x4ec435411d84b2) (w 0x193c1ff83a503fa 0x27c2155c3e10e06 0x5dc1c0422b8456 0x1e320bbc361099a)) (q (w 0x1ec4104825904fe 0x59c25143618732 0x12921c0c481014a 0x54c43f4447946a) (w 0x17d443b415390b6 0xe061c0836a88a3 0xd3459c8af30b75 0x114e29f85430aaa)))) (q (q (q (w 0x3c43cb86dd0f3d 0x152458540f181da 0x116e4e8881c88af 0xc4646b81610621) (w 0x21321a4c3490e89 0x1b743ec416182c2 0x182c3e887d30c7a 0x6d4131861c88bf)) (q (w 0x2f615480bc84c7 0x6cc05e82bf0085 0x136c0fc8751097e 0x1fa43c387e5021a) (w 0x1ad448387eb0f7e 0x4dc3ee40bd87e2 0x118e1e587e90fc2 0x1fb43a281e50fe1))) (q (q (w 0x6742fc41e58fd2 0x119e003819d807a 0x8de03682371b2d 0x11b66cb82531749) (w 0x92a238cc3d1939 0x17cc0da81db07fa 0xbdc0e181b5862e 0x182c3a084ed09ea)) (q (w 0x1f3c19786c50f96 0x92e30b844883b7 0x106c20c83470021 0x206440e84810976) (w 0x1ad440a8811101a 0x282450e401187e2 0x151a1fec815103a 0x10b413385cd178e)))))) (q (q (q (q (q (w 0x1ca2133c3e10e06 0x106639d871b0492 0xad411384a10d2d 0xad657b8638844f) (w 0x79220dc0fd08f1 0x6dc22941e5992e 0x222c1c48842885b 0xd243f843898fe2)) (q (w 0xfc00a4349992e 0x62e0c58014807f 0x52224c17b0a39 0x332400a44538c9a) (w 0x12360bd8a3a890f 0x20a249c17b1659 0x24ec00a408382f6 0x12660bd85b8892f))) (q (q (w 0x5224dc17b0e25 0x5ec0dd418d831a 0x6ee125801482f7 0x9a00ac22b0029) (w 0x135407c40278032 0x8ae00f846681f3 0x1fb20f2c08f03c9 0x92e3f187e90c76)) (q (w 0x1c8a24ec03f18bd 0x36dc3d584a1892e 0x18e4013804f0696 0x1fb43f487e30496) (w 0x92e0f5850d0fe2 0x6940d0825b05a1 0xf84222835f0dee 0x12ce44e82d1842a)))) (q (q (q (w 0x126c0bd804116dd 0x5ee10a81eb0f56 0x19ac2b3837105cd 0xb9e30a86110dde) (w 0x11cc3ca825d04b6 0xebc31d84c5098e 0x211c25944b78922 0xcfc25b44b38f22)) (q (w 0x13261f287de896f 0x90c065802f0c5d 0x6440d540cb812e 0x158c46d85e504de) (w 0x1004226863f0986 0x1fa408683170d2e 0x90e10a87870fca 0x1b40a4c0cb0291))) (q (q (w 0x43446d81f700ca 0x6ac0ca83170c7e 0x1e54189426f842a 0x12442b1819104de) (w 0xebc34b844d0356 0x180a189c261042a 0x6540a444019aa2 0x6ac0f9806500da)) (q (w 0x52618b863f03ee 0x35668f844b01a9 0x1d1464b83190fb9 0x89a18cc0270032) (w 0xc5c31f874908b6 0x1982113c59b0d16 0x1dfa225c7f30aae 0xf8432786e11ae6))))) (q (q (q (q (w 0x134e6b980d889a3 0x16842ce8bb905b9 0x3b4036820285bb 0x80e08688c903f2) (w 0x741e444df847e 0x1e1c3f483d91192 0x80c3ca8d948793 0x7541e481b704ba)) (q (w 0x66c3d882930732 0x18fc31883e10c9e 0x80e1f8899f062e 0xf2624a848f0a7d) (w 0x3b40ae83f702a9 0x2fec0fb801d000e 0x7608683d91192 0x2fec12d81051b29))) (q (q (w 0x1fa43ca81b704ba 0x5560cd8473003a 0x760cd801d08e5 0x64a1fbc3cf05b9) (w 0x4341ec81f9000e 0x3b40a18d950bc6 0x8441058367048a 0xf240cd8155050e)) (q (w 0x12e41624007836e 0xac41a684a90596 0x7e403283a1073e 0xfc435a83170c7e) (w 0xb16027814387ae 0x21dc101875f021a 0xe643858b250412 0xf84327858103d6)))) (q (q (q (w 0x6dc1f8899f0792 0x39c1f587228597 0x64a1cfc7e30482 0x7e403683a186ce) (w 0x149427f43d782be 0xa0c478829487d7 0x10740b98682891f 0x5ce1f087030c9e)) (q (w 0x23240ea821109bd 0x18fc31882e50e12 0x3e42d0441d862e 0x17aa07cc1cb08ae) (w 0x163c5fd825d0212 0x193c17d82130a66 0xf2418b863f07c2 0x4260db83f1133e))) (q (q (w 0xccc036809d0815 0x1fa432587dc813b 0x102e356853285f7 0x1c221a7c669069d) (w 0x3ac0064495834e 0x2fec12e825b024a 0xc5c31f835f0e12 0x6dc1f8899f0792)) (q (w 0x121c02983c6801b 0x1cea092c24d00a7 0xaea254c78101b6 0x1764287828902fe) (w 0xf2407580cd012e 0x18fc4cf806517f6 0x6dc18b83f10806 0x17cc1cd86728577))))))))) (q (q (q (q (q (q (q (q (w 0xe6e13086590c7e 0x137e036810b03f1 0x38240c8825b04e1 0xe64222835f0f32) (w 0xb6434b4271842a 0x8541cc82711c12 0xeb41d3823c84e3 0x1a0c21a835f0e06)) (q (w 0x8ba11ec26107c2 0xf9414c422f8396 0xe9e0cd852885b3 0x2b21d6c4211031) (w 0xe643d882930416 0x108614186ac815b 0x157c21483470719 0x173c181438d915e))) (q (q (w 0x10a6321884c8607 0x6ee0dd83bb009d 0xeee1f8899f0859 0x141a216c3fb10e9) (w 0xeec20b84410376 0x7ac214842d0902 0x173c1f086a10c9e 0x76468344e38606)) (q (w 0x1bc40278d77071e 0xb5c1d280dd05de 0x155420b83ff04f6 0x14fc1dd834d06e2) (w 0xc5c31f81eb0a86 0x6dc1e4832f0d8a 0x16042d283f1133e 0x7642408c2683b3)))) (q (q (q (w 0x1024105876c83b3 0xeec220822302d6 0x7643c8884f0aee 0x193c27185810852) (w 0x267c0db83c907c2 0xc0c2e785a507e2 0x4440d0836283b3 0x2fec384835f01d6)) (q (w 0x6dc1e483170c7e 0x193c14983f1133e 0xcfc008422387c2 0x4409088908023) (w 0xce40b38d988023 0xdac40c869f0ab6 0x6ec18480111106 0x1b1435a83e10d42))) (q (q (w 0x14fc2a18371065e 0x267c0f5842d0902 0x88a008c1b707e2 0x213c40781bb85ea) (w 0x10b4240801112a2 0xcbc36281eb0852 0x24c09c87568023 0x205c437883d0212)) (q (w 0xf24426879710f2 0x4261f8899f036e 0x203404983e50ed5 0x267c1e485690f16) (w 0x24e0db833f07e2 0x1ad43cc838110e1 0x6dc1e4832f0d8a 0xbba09cc3f1133e))))) (q (q (q (q (w 0xd342aa8223135a 0x150c29f82f5009e 0x203c41a8577039a 0x42409c80931096) (w 0x173c0ec80110b02 0xfc44cf81eb0b4a 0xc0c0db832f0d8a 0x25c05383928023)) (q (w 0xba420b840e8127 0xe3440f41098a86 0x1b14240853f067e 0x267c0db83c9065e) (w 0xf84327829307e2 0x7660a980f1184e 0xdc46cc82d70591 0x14fc10582110bd6))) (q (q (w 0x15c40b383330a86 0x22141b588190902 0x193c0ec879910e2 0xcbc36283e10d42) (w 0x54c1f8899f0792 0xc0c00881b70b9e 0x19c408484e083b3 0x7641bf88550aee)) (q (w 0x1b141f8899f0126 0x4418181b7065e 0x54c0ec839c8213 0xc0c00881090b9e) (w 0x1ea008c32f0d8a 0x344067809700ca 0xe7c2e7849d019f 0x34647480118022)))) (q (q (q (w 0x2f72084c26b19e5 0xd7c172820b0342 0xaa434980250212 0x1fb414980d10fe6) (w 0x1f943f485790fd6 0xcbc36283e10c9e 0x18e03188708213 0x19e3ab80670ef1)) (q (w 0x76643b84cf0e61 0x7ac1fe84250375 0x267c240832f0d8a 0x88a0ddc1b707e2) (w 0x207c3af82f50426 0x9ee240832f0d8a 0x9ec07f81810869 0xf1c0a981d9187a))) (q (q (w 0x42406885cf0126 0x3fc61e87588303 0x4240688181110a 0x149421585c281a3) (w 0x5440108c8d082e 0x150c29f83710aaa 0xfc44cf859b0d32 0x139c27984f509de)) (q (w 0x42619786c505e2 0x846468275072d 0x4240d98bdd0bd6 0x227c17884e709ea) (w 0x166c34c85cf0fba 0x1f943c3832f0d8a 0x1f843f585790fd2 0x193c3f6829301a2)))))) (q (q (q (q (q (w 0x69c172410987c2 0xc3c2e787dc82a3 0x1fb43f081090fe6 0xcbc36287e90fd6) (w 0xf3c177410981a2 0x27046b983008303 0x347c104830084eb 0x3f213dc3cf05ba)) (q (w 0xdd40988477059e 0x1634035806d074a 0xae409b83551392 0x9d42c0827b009e) (w 0x1e5c40b886f107a 0x1a64345867d03d6 0x6dc1e484690b36 0xb02035c3f1133e))) (q (q (w 0x88c08882d305ea 0x8543ad8ae90c72 0x185432d86ef1aee 0xcbc36286b50bc6) (w 0xf8432782930792 0x6dc1f8899f0902 0x1e2a098c25d04b6 0x9d6076878f113e)) (q (w 0x193c097809103bd 0x6dc18b85f307c2 0x7340b785688123 0x9d404881310716) (w 0x267c35a81eb085a 0x6dc19786c507e2 0x202c25c89048123 0xae411184a50412)))) (q (q (q (w 0x13c2b481cd05ea 0x14fc1a685550302 0x1ad40f584810a86 0xcbc36283f1133e) (w 0x105c2a94131836e 0x13c1f1847712f2 0x82410983f70eaa 0x4c400688151076)) (q (w 0x267c0f5806b0122 0x173c2d281b707e2 0x3600880d10212 0x236c17a811106c9) (w 0x18c0b3869f025e 0x21e41b588190272 0x193c2d2800d10e2 0x1ad418b863f07c2))) (q (q (w 0x6dc19786c507e2 0x10b2006c5cf0212 0x6b2035c1eb0376 0x21dc41d81d907ce) (w 0x1ac51e8131009e 0x173c0a9801103d6 0x1ae084800d01a2 0x1ac1bb8a3d0389)) (q (w 0x193c0f580d1001a 0xd22006c01107c2 0x9c00c848f011e 0x7340f8875080d7) (w 0x1f8423187dd0572 0x209a048c7e90fd6 0x33c01f8a4f0686 0x2440db80d18ad2))))) (q (q (q (q (w 0x7ac47483770b9e 0x6400883f1133e 0x112a048c00d004e 0x7ac24787f10a1a) (w 0x3400883e10dee 0x24c5b940118122 0x18fc0f584251a0e 0x4260488011062e)) (q (w 0x82c70282df19d9 0xc468380f10516 0x24c1e380cd00ca 0xc5c31f81090b02) (w 0x267c2e781b70792 0x34048801107e2 0x24406883768123 0x9c00881b70b9e))) (q (q (w 0x267c0f5800d0032 0xa9c021400d87e2 0x12fc10581850a56 0x1fac3f680b5021a) (w 0x7ac3f287e909b6 0xfc435a83170c62 0x8241624011801a 0x5543ab8203021a)) (q (w 0x193c0f5887910de 0x6dc1e4863f07c2 0xfc40068011133e 0x21f42c083170c62) (w 0x193c43c87ab164a 0x2fea048c00d07c2 0x18740868821050a 0x363c4ce4093836e)))) (q (q (q (w 0x3cc08584ef04a6 0xe64149852b0bde 0x21c41fd89810336 0x96412d825d0126) (w 0x52c3d1861d0822 0x440db83c90122 0xf8436c864f03d6 0x267c18b863f0c62)) (q (w 0x462d2800d07e2 0x10c2a181d30b59 0x12fc036852b0722 0x1fb405e810d13ae) (w 0x1fa42bc84db0fd6 0xc5c31881eb0fca 0x341f8899f0d6a 0x1c10a801c8123))) (q (q (w 0xf84327887910de 0xc5c2f9863f0c62 0x169400683f1133e 0x1e00880270122) (w 0x763d18b7506e5 0x24400380bd8296 0x1e0068011004e 0xc9c01783310fb9)) (q (w 0x1a4c0c282b105d2 0x1fb43f9810d13ae 0x18c43f485790fd6 0x1b141f886b5062e) (w 0x46003800d065e 0x7ac43c82cb0651 0x1c00683e10c9e 0x24c22840918022))))))) (q (q (q (q (q (q (w 0x9a068c1b70296 0xe6c130810d07ae 0x1e5c43f886f0122 0x440db83c901a2) (w 0x17cc4cf800d000e 0xc5c1f886310c7e 0x1caa006c8c1000f 0x100437e4011890e)) (q (w 0x139411b4091807e 0x143c03d8991004a 0x6fc6cb859b0d32 0xfc44cf802706aa) (w 0x1ee04880ce804b 0x3b420840cf873e 0x42628b8d8a81db 0x143408488f10fc5))) (q (q (w 0xf8432787ed1196 0x7ac3f68b250e8a 0x341f0864f000e 0x21e40cd87008223) (w 0x18c40cd8de68263 0xf941384139862e 0x25c09c877b1106 0x78412f81310f46)) (q (w 0xf84327849f03d6 0x193c05688788273 0x267c0db83c907c2 0xc5c31880ed07e2) (w 0x42c00d8192815b 0xa4c29588d70bc6 0xf241f0864f0336 0x18c407683f1133e)))) (q (q (q (w 0x96c3d1814b062e 0x54e0db861d04ba 0x4e42c080ad0062 0x1dea09cc5a5093e) (w 0x97c0a981559ae6 0x7ac0f0813102a7 0x18720b3c3e10c9e 0x59c2c080ad02a6)) (q (w 0x1c24f85a50272 0x2b608881b7001a 0xf2443c838310fd 0x4e61f8899f036e) (w 0x54e19f8517103d 0x17d444280071066 0x2b409c81b70296 0x11f20b3c00d0222))) (q (q (w 0x59c212875f0872 0x3cc0858253108a 0xa4c4658b250a56 0x17d412d825d110a) (w 0x52c3d1861d13be 0xf2405680ed0272 0x193c0f58111036e 0xc5c2f9863107c2)) (q (w 0x2b600683f1133e 0x1862208061018d 0x60c275833f0455 0x1b4139804309ea) (w 0x135c0fa84c70ab6 0x14343ef8d3308e6 0x193c1f881eb0fe2 0xc5c31883e10dee))))) (q (q (q (q (w 0x1fac3f2832f0d8a 0x11a063c7e30336 0xa6120844f0052 0x264428b82f10fb9) (w 0x1fac04b80a70fc2 0x154c28b87dc808f 0x3243f0841706aa 0x8c41408c3500c2)) (q (w 0x11c014822f0396 0x37c0738723018e 0x1a643f186790482 0x169401380190b36) (w 0x1c3f6806b0fd6 0xc5c31880ed015a 0x4141ae4029801a 0x6c295825b04ba))) (q (q (w 0x52c3d1861d008f 0xf2431881610622 0x6dc26f83f1133e 0x66c01383170c7e) (w 0x20f4236802480c3 0x9601383f1133e 0x1e8c30e804711ad 0x18447480250296)) (q (w 0x267c1e486310336 0x18fc0db84df07e2 0x72012c027062e 0xa401288791b52) (w 0x18c4003849f01da 0x76056800d062e 0x1e00381090fc5 0x1dc0cb830d060d)))) (q (q (q (w 0x1c24787f10a1a 0x1fb43f9819b09e2 0x1b640f587e50fd6 0x7405683e10e06) (w 0x3418b863101da 0x1840a58836800f 0x3b400e80ad02c2 0x6dc00683170c62)) (q (w 0x23c43ab4025800e 0x34b421282130053 0x741f0864f03d6 0x2b405e8025000e) (w 0x1c061800d000e 0xc5c31f85f3015a 0x12846db4007801a 0x1f8c1f4834b0fbe))) (q (q (w 0x7600386da801b 0x1fb4006802588a6 0xad43f4404783d6 0x7ac3f8850d1182) (w 0x13c179874480c3 0x27c1d283cf07c6 0x184035c01d0912 0x11c3f6800703d6)) (q (w 0xffc1ba8564808f 0xd1c18f40618b96 0x9ac59e86f300c2 0x1f8c0068581058e) (w 0x1aa2006c7e50f0e 0x69c39183c708a6 0xb1a030c7f1088a 0x3403085810842)))))) (q (q (q (q (q (w 0x7ac1f0864f0526 0x1fcc3f28787000e 0x363f587ed008e 0x1fb4006819b07f1) (w 0x115c21e87ac808f 0x1d1413f82550c4a 0x1ec434a820904b2 0x13343f1819b0732)) (q (w 0x343f68007008e 0xc7c0de8710808f 0xd1c1a282110e06 0x1eac1cc87b107c2) (w 0x1f8c02387f309e2 0x1fac3f28787000e 0x1fc2023c00d0fda 0x1c0f587ab00d6))) (q (q (w 0x186023800d0fda 0x1eac3f884210f61 0x1fb4006804700c2 0x7421f8318801b) (w 0x23042e784890fd2 0x11e006839f0b4a 0x320c19a856306f5 0x1fc428689ab0676)) (q (w 0x1bdc36c87e50f0e 0x6241b6848f07c2 0x1c8c24380650996 0x173c3ee82b90686) (w 0x13c41cf81eb0fd2 0x11c3f587ed0fe6 0x11e460800d004e 0x8cc143846703ed)))) (q (q (q (w 0x372c0a6833f08de 0x92c1ec8653003a 0x1e1c24487e9021a 0x39c3f680470336) (w 0x1fac3f183170c7e 0x1863f18109001a 0x18400c801d03c9 0x1fc2035c489001a)) (q (w 0x13c436c8c85091e 0x1fa403587f307c2 0x1fb4023800d0fd6 0x35cc14a406b80c2) (w 0x340308077811e 0x123c28b8422815b 0x11c030806b015a 0xb42006c787001a))) (q (q (w 0xb4443e40478976 0x18642d87970906 0x1cc4396871d008d 0x9da035c445034e) (w 0x1ddc3b88c4f0ee6 0x1b84035849707ca 0x224c1f0864f042a 0x16940f5804f0b9e)) (q (w 0x12ca035c007001a 0x1ac2e788930242 0x1ae00385a5001a 0x1ac0f5868d05b1) (w 0xc341bc81c8815b 0x38241528d33089a 0x58c12d80ad009e 0x220c3468445025e))))) (q (q (q (q (w 0x1ac3cc8871109e 0x1a84327800d03d6 0x9b2035c3e10dee 0x1c3d580610336) (w 0xc5c31885a5001a 0x5ec093406180d6 0x7ac03580611106 0x1ae0488d6480c3)) (q (w 0x12dc226409180c2 0x9b469983af042a 0x1c0f5819b06ae 0xf8437b864f0b4a) (w 0x166c34583170c62 0x34048814b004e 0x2082056c06102c2 0x21c4441826f0512))) (q (q (w 0x58404880ad10be 0xc5c3188061004e 0x2464608061801a 0xecc010825306a5) (w 0x42c0f684850e1a 0x14ac2f780f30d5e 0x82c12e85eb067e 0xa4c43388531b4a)) (q (w 0x1eac1cc87b10262 0x1b6431880ed0336 0x2441f083170c9e 0x127c006800703d6) (w 0xb6413840ad80c2 0x2b4441868d1182 0x18424f800d03d6 0x184c2428218815b)))) (q (q (q (w 0x2f6306860f0c32 0xf0c22684c505cd 0xf8437b83af1a66 0x30e10a859b0d16) (w 0x7c022850906a5 0x13b426282c309e6 0x1bcc242862b1922 0x17ac07986af0cda)) (q (w 0x1a2c37b80c3108e 0x235c19786c50b36 0x14ac08581050336 0x96c18b86310296) (w 0x193c10a847304ba 0x1014074404587c2 0xcfc42380bd042e 0x9740228343006e))) (q (q (w 0x414085825f04b6 0x66c295847311ae 0x127c2d280ed042a 0x18c41f0864f004e) (w 0x52c19786c5062e 0x335442140bd82c2 0xba400f8c09007a 0x1abc2fb848509da)) (q (w 0x96c12e85eb0bc6 0x19d2061c79d10ce 0x42c061847303da 0x14ac07388d7020a) (w 0x2f406c88530336 0x17cc36280910296 0xc5c197864f0c62 0x18424f800d07c2)))))))) (q (q (q (q (q (w 0x1860568161000e 0x10341a682b30131 0x19d40d781b10f5e 0x1a5c01382890322) (w 0x178a048c3170be6 0x18401840ad82f2 0x7205ec02500c3 0x1dc2061c0610ab2)) (q (w 0x96412f833f04fe 0xe643d883610412 0x105c1d285d6818f 0xba42a780231812) (w 0x335426e84ef107e 0x213c6d488191922 0xcbc36280c710f2 0x11fc003800d0186))) (q (q (w 0x2f4030801d0912 0xa340f686528047 0x19d407781b101f6 0x13bc18585b304b2) (w 0x193c2f986c51922 0xf8418b832f09ba 0x2f401181610296 0x1694030801d08fe)) (q (w 0xb42011c00d000e 0x1d42b8886b198e 0x7140788007084a 0x340f583e10c9e) (w 0x2f6460802300c3 0x193c0e284250731 0x7ac05e80c387c2 0x1ae03580bd8046)))) (q (q (q (w 0x18ec0cd81e310ed 0xc4c44140c980ea 0x109400680c9110a 0x22742da40c983d6) (w 0x58401380c9109e 0x1ac1f086d9017a 0xcfc02240c98046 0x9c03a819b03c6)) (q (w 0x127c18b863101da 0x8c0b0806b0192 0x11605e8007001a 0x8404082d505f1) (w 0x1c3c5cc8b13081a 0x34cc26b8191032a 0x38240f18261181a 0x11442f88851106))) (q (q (w 0x1a2c0a580270032 0x10942f986f70b36 0x32424f80ed03d6 0x3405e816107c2) (w 0x1ac01183170c62 0x213c0248854808b 0x58403580450093 0x116011800d017a)) (q (w 0x8c44285cf0d6d 0x160407883ea80d7 0xf843818433086a 0xd7c105803104c2) (w 0x9840228023000e 0x1c1d8800d00d6 0x1142c08023001a 0x21fc410887680d7))))) (q (q (q (q (w 0xada040c19b0e16 0x36a4130862f156a 0x18c40408871110a 0x1ac011800d062e) (w 0x6c12981568103 0x7b4242853509da 0x14ac33186190216 0x372c46b80f30bc6)) (q (w 0x974108887f10d6 0x18c4362833f04b6 0x3c43d883990e16 0x340038317065e) (w 0x66c040849f0046 0x2f2c0c3401b80d6 0xd7c31881ed012e 0x98418b85f50e1e))) (q (q (w 0x6c44288791b52 0x20cc0358023001a 0x1e0200dc02300d6 0x11bc119406b9aa2) (w 0x1ac040c03104c2 0x58407280df049e 0x69c032801080d7 0x82c0d886730806)) (q (w 0x213c1bf8855076e 0x193c0358791108e 0x21da008c16107c2 0x22142df882102a6) (w 0x4418b863102c2 0x3401180450b02 0x7da035c01b000e 0x20403540bd8216)))) (q (q (w 0x12400d800d02c2 0x160400d81610022 0x340038023008a 0x11a00dc08f0023) (w 0xa644c087730ec2 0xd7c37084d101aa 0xf84327801b0dc6 0x1c2d2800d1182)) (q (w 0x6e012801103d6 0x8e00d88c100c1 0x1d5c3ac873f0745 0x1c0c13080ff0866) (w 0x2587c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,34714767659307675242682296609783011436340995063842),(1,463918595677175822),(2,2139975450332613394438),(3,131953878523959),(6,131953878057015),(8,131956429242423),(9,614091105973944417241416212617),(10,136901479964718),(11,124259512541298),(12,1761313),(13,9335133467465874784288),(14,9335174029560811831351),(16,58830448975883),(17,9150666026728779268128),(18,594257162650354400919013482528),(19,704545),(20,136904298020888),(21,123709487775768),(22,1139532211961094177),(24,1966192),(25,6752183903911110189082),(29,76473745654661374050680946),(31,9731956782),(33,32342455257719094366240774),(38,12214255649),(39,14362787926),(40,1117024664419754081),(41,1187886),(47,16107921520),(49,1080990362124550243),(51,11806618852285980565559),(52,123707273224246),(55,119309226369078),(56,14362820694),(58,9298276008119837270071),(59,1139534413265584161),(61,8264659291418311114785),(62,9298276019114752237646),(65,1035946125621125167),(67,136897050124345),(68,34155844189823362929139746),(69,76472896852210410891444338),(70,123707272880182),(71,16980385945),(72,2096544453268420035703410779077137356662918955336959541281),(73,767614102499549753682281553967),(74,93696215596118192817561625),(76,1540279456911474758),(78,479138343840596642896785385315806090551306),(79,9335174024612942643314),(82,4036603680928788265304912242890043921801691168),(84,91282754466637057448337422),(85,57494141424797629246681498348306571351),(86,247611886060686520946245517327),(90,8855274856800871374880),(92,8265105228602035347534),(93,684626311486234648),(94,11437233557518778810375),(95,9298276029017134923869),(96,1585320401323098144),(97,623996742055922690528515579936),(98,940948080690412007721328410677),(99,5132066191570883207085640345051168),(101,45338518530570396226674715),(103,8264979077778179997729),(104,6288294769086558857078016349495343),(106,9335065897532974891040),(108,1139547055636545569),(110,1824012830304206920),(113,124259512279154),(118,166042362306595),(120,16912359459),(121,14905419600110310195234),(122,91282385720947998554710030),(123,9335174029561080242357),(124,9187564028380088311922),(125,37480722140563735369343010),(126,139103322218696),(127,562982392705581081),(128,12081004712),(137,16322195845417702990626822),(138,12765664863547799822362),(139,280422912815340880835117043783107663544352),(140,846820507706404471567714803734),(142,5132066196709703857089150549016637),(143,127243907139973097386860582),(145,91282754655808581957632014),(146,85772107890721),(148,7302553858654636807934968194465862),(150,61147003124512628533347503398608715808),(151,1441218405239021600),(154,9187577558973266985127),(155,103367400792108542871592982),(157,940931153109909574209830871072),(158,9334597490184164933664),(159,9335047882586253582369),(160,113652235457531251960594505),(161,5050852361142391573011155040747558),(164,2089335803480329581371744435167270),(167,1837523629186318408),(168,62126433763345),(170,1139542662220480540),(175,7870322672225898957079418149060642),(176,15033253921),(178,386577386038335460941741772061737450971162),(180,4036603681094880910121575425590015564813008928),(181,96722330548270654896406560),(182,1441184320109912089),(184,126458535796850),(185,9187041551993199353888),(186,1139544862250991793),(187,76473745654661923806494834),(188,1751943688910815247),(194,11142914386688873906190),(197,11476787246),(198,1121519464799273006),(201,213857293385734),(206,2877845206683120386054),(212,16980582625),(213,4026990640),(218,284758551158957378383563317290),(220,34458075451054643992690728),(224,563013732679901244),(225,31133529438104465258635274),(227,12282388594),(232,3800385095994014294027),(235,986406528108871734),(236,76170812786576019994140704),(237,313090019836924404433357042998722777399335),(238,115461137539186),(239,517946946456313882),(240,9150666024530091565088),(241,4612167936026800947247),(243,14942425704640249831496),(244,4612231017211802509372),(253,1116978479159509025),(254,15052993577442018517068),(255,1441218403963764753),(256,1072111691360620170398830813226),(258,6715317436811498143776),(259,1010262439826583786834803482646),(262,309519165923802827065821356064),(263,1116992773347049504),(267,247605841542286926641138581510),(269,9298276037809067155484),(272,25841274978329),(275,5030547658945445563152518718357559),(276,465548319225518780332727592218782421753935),(281,563012083009683516),(282,7342858740377850935391221648416815),(284,1441182670238515217),(285,15052993577442286829597),(286,170157800778038083207811537841859349200928),(288,1008908581581832225),(289,569508637734118009074925101103),(291,1396198901371297830),(292,940939013525403961419945697309),(294,85772108693537),(296,1612415116274950179),(297,14942272559708702466054),(305,4612203991212367454255),(306,1080966175620202557),(307,75262421235833074935398429),(310,6125901788082387373775800200724527),(311,299612623036657764125637009455),(313,2515266397298923014271456770277404),(316,50031738830877),(318,284382826427598206187929266003379983757773406944378909),(321,16711950493),(327,175925887434784),(328,1612345298024603689),(330,837755302798901281),(331,479138343840596640478122039811007288967193),(332,8855274910680699306016),(333,1035928531555762223),(334,623994322211710803653389836320),(335,309521583996802982460778831906),(336,15100780697),(338,12987052816778924843040),(341,8275847115328892718368993036427296),(342,15101288601),(343,16711950555),(347,32989308600346),(349,4243016880121228681249),(350,16980386007),(356,1010265462141132823407404638240),(358,3367551376800415157656411500290138221190660130),(365,16617317549040808164815876629517844509),(368,7600896313666168094752),(370,4026925088),(381,7261672152791911627048988138987567),(382,100612897734703),(394,76169041759530056222736438),(395,432),(401,52174227224088951577941800193437548550),(402,14315123814493904920648),(404,96723363845178457974456352),(405,1504245711217672206),(406,6937198172229634782358807857717270),(407,416),(411,7261672155512732973785459335241831),(416,1360130521329647633),(423,96723363376734269283360800),(424,517967839459205205),(428,1139534410984349729),(429,846820508149536170096974290966),(431,4026990624),(435,1414163272303001611),(436,1974318),(445,279804675123381625397363220514),(446,9335065924473090170904),(450,11437526324480443850790),(451,41210733274188887150868609200074178592),(452,63145348291008883589319002928257589277),(458,1540279456911474710),(459,1558295504352788506),(460,62126165450784),(461,130870832177248432049020975),(463,1008908575005065249),(464,117579620783049393429561350),(467,1657386792527921199),(468,41875225424116135954409742892001411104),(470,76171182000661426742878240),(479,309519468155257709832058560544),(480,846825948315481241548315213846),(481,206724829847640),(482,1441218405171699737),(483,10335952942),(484,203417369485362),(485,343),(486,856722213894133364870433161242),(488,76171477058551791911370810),(489,1139534415481389260),(490,2535583481010775235092725908193312),(493,124258908258418),(494,1035907086716551247),(496,413),(498,1761437),(503,76169189527145128001282106),(504,420),(511,53332488683552),(515,9298140883638609731611),(516,32438814507037),(517,9297996768445903142937),(521,777502513860601809037712285722),(522,32438814482449),(524,63145348291008882482235112238170464272),(525,16980385992),(526,255045874448277913801855459360),(530,76171477301748375308673079),(531,104580348519880933279154235),(536,4036603680928788265304912132200573380002644002),(537,208915598712892),(538,68723436552224),(541,1135030811692597272),(545,1013412179061719064),(546,66524144861216),(547,108208048306892169431007289),(548,131956832059439),(550,66528238829624),(554,4612231017761558331496),(557,9150512885652033036366),(558,563013731606028348),(559,623994323835348579800001724463),(560,9298172442926432616593),(562,981870490875019297),(565,79172421369905),(568,1117015867588788313),(569,1441214007192518703),(578,194621209362531),(579,10067517486),(580,1884387),(581,134155586650226),(582,15436537903),(583,1121520014756102177),(585,102816283836463),(586,62126165327889),(587,118207768829998),(588,1080943079433035808),(589,1080943079164600352),(590,1080987069696827438),(593,33801217365467661710479232388333880489371964375074),(595,123155772538913),(596,1134992877669023777),(598,3991996744684384869592982791661288652735299618),(599,424),(600,1139542662221308018),(602,9335169526510470668403),(612,9150593969141586796602),(614,139104933027954),(615,563012079787966481),(617,1139547060267057185),(620,1693419987324829752),(621,886434588225968631786351575087),(622,58830449360938),(623,11437373169107428827143),(645,14161477815),(646,1116994974383554617),(647,517946396431958042),(661,1360149213027319846),(664,9150566931048664883227),(672,8486484122404553154610),(675,1711436585662906428),(680,9297789591872558473263),(681,481935743771099215),(686,12349530278),(693,12349530226),(695,139104932995186),(696,1441220604195176480),(697,8486430074260350001227),(699,1035951067315855456),(700,1035930176594927674),(702,66194370657973198062354454),(707,126456119107681),(709,16376414322),(711,1441184319908610073),(717,428),(743,1695790),(744,2213861516815712436238),(746,175925887369248),(748,32989308665882),(751,14698127502),(753,14315123789751604543522),(754,282280554242613596177798856738),(757,15089887040847405711394),(761,3547451),(762,68723436568618),(765,3318031),(768,3186971),(769,123155772473377),(772,3514653),(773,1035927977571672118),(780,3187043),(782,481918149437308975),(791,463901001343385614),(792,3547439),(793,517972787932512298),(798,837769589873303595),(799,3547447),(800,1121530462734590009),(802,10536534049),(804,14020088512500852293692),(809,26391433527334),(812,3547457),(815,12282175630),(825,1441220604195176496),(829,3481935),(834,1116994972370288697),(837,3514711),(840,11806479223651947700256),(844,3514715),(846,9298140911124588765262),(849,563016481593065532),(850,3514721),(851,113811735650449),(852,15167873138),(854,138550948626493),(858,3449191),(861,1017932277471658098),(866,3416427),(868,3481963),(870,517964540790104090),(871,130872972157180921396854798),(877,139104932872306),(880,1441184320109936669),(881,136351656902713),(900,3758489632),(901,563012079788089376),(902,481917599077490714),(903,481918149437284378),(906,32342566095827116572925966),(907,886401642377635721902182555727),(911,12282282098),(928,517973337956999210),(936,8486340006663701348390),(941,108203325485551235583762470),(958,67707889516590669651984416),(966,927827290380279867),(979,53330273763357),(980,927784408151613483),(984,62126433886240),(986,10336018574),(987,1080977172481187894),(989,32438747373585),(1007,9150593984536695742522),(1040,91277847448039477437923375),(1045,4543636121564092401994488598618144),(1049,76171182081785596146475040),(1100,196819561537571),(1102,9150621011627119288416),(1103,109412029908202684592807978),(1105,846820508149126327687409426454),(1106,62126366629905),(1111,563012082002780192),(1112,1932094823784333338),(1118,3481959),(1120,1892398),(1124,11142297321521979711530),(1131,11142315338119512449038),(1132,118209782169742),(1133,1396182408629731366),(1140,16980386011),(1144,16711950489),(1173,3481903),(1190,9150593984536427307062),(1212,8486484121853924925523),(1216,1035930179346415677),(1223,9335151500564874297500),(1224,12765664862997775466522),(1229,94905289007702009469853725),(1231,3449203),(1245,11142315338119445266446),(1267,1035948325248549047),(1278,1794231),(1287,131951059410991),(1289,1499290),(1295,136351858401432),(1298,1507511),(1299,1499302),(1310,16711950551),(1317,927840490828922958),(1354,7505387856700126030729720984199195),(1387,1121530462130856089),(1392,136904298954967),(1396,13208413754460270772294),(1403,1843289),(1414,1441220608355901472),(1422,1843413),(1425,1228827),(1435,14315123789751940145186),(1451,11806479189566281744401),(1463,1163287),(1465,1261591),(1469,487304290122605574901487157182466651111458),(1484,14905419600110645796898),(1491,14765744330),(1503,1761467),(1511,15975555966604409176111),(1527,1035946125889749142),(1533,11437499272096421175334),(1534,8043708243427744768027),(1539,14698569870),(1540,139102919409821),(1541,8486511180284925698087),(1542,11585118260682304167978),(1544,837748703112060986),(1547,927843787484307514),(1554,1080987069697146934),(1566,1794201),(1570,12282183833),(1577,1080977172750008378),(1583,131956429406352),(1584,120410617790618),(1589,1974499),(1594,118759470399542),(1599,1135030815786868892),(1608,13355929156955920621615),(1611,9150548933144977547322),(1613,1117015863091470423),(1614,1117015867252736089),(1619,15101288605),(1630,1499293),(1632,101167351906446),(1633,1117005966950203505),(1643,1499278),(1667,11437499272096421175318),(1674,136905641173177),(1678,9150620988537844391975),(1686,11807051172558286553136),(1689,13872496536165609562167),(1704,1286297),(1718,1080977168656080974),(1721,16980385949),(1733,1080977172749623354),(1736,109411734719758510718410799),(1746,1116994970222714923),(1747,777502516148421481818412220463),(1748,1080966172666880043),(1758,9298086840441269624910),(1765,1135009369000632363),(1774,7896044216647773003834),(1777,9150512881256066572303),(1784,1117016417008943256),(1789,8486484144393913065499),(1790,8486466127797655748697),(1793,79172421369935),(1794,113259362263146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2519408 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x943af82830815 0x44012c00d11e2 0x1c01185810036 0x1b8c1cc81548037) (w 0x7ac0f0825f011e 0x30c00d8011001a 0x106a00dc01b03d6 0x74244809f07be)) (q (w 0x7600d8011000e 0x8e43c870b10fd 0x4400385810049 0x49200dc01d0036) (w 0x1de200ec08f1ae6 0x932012c73301b6 0x42022c08f1ae6 0x121a023c01b003a))) (q (q (w 0x34b4235804980e6 0x2030c3e10c9e 0x1c9438d833b085e 0x6ac2198379034e) (w 0x12a411981c1018a 0x1242e78d510d5a 0x3c40f5842500c2 0x1b643278075001a)) (q (w 0x6c1f087030dee 0x3843af4001808e 0x105c14f40498e76 0x10cc6f88479059e) (w 0x4029804904c2 0x3407880190022 0x6c1f0870300ea 0x34b2000c031008e)))) (q (q (q (w 0x3544254406188d6 0x1842aa864080d7 0x1ac13082330a8e 0x193c1f18477082e) (w 0xa0c12640618e06 0x44006805300c2 0x11c00d83e10002 0x5d402540018062)) (q (w 0x113412c802f0aaa 0xe9423982e311ae 0x1b8c1f680d900ce 0x7ac0478d7308f6) (w 0x18c41f0864f0032 0x114258819b062e 0x6c0088007001a 0x11600881a90002))) (q (q (w 0x11e3ac80d70ef5 0x44022808f1ae6 0x7c0c940458036 0x178c357848509ba) (w 0x14ac00481050bd6 0x21ac6e5882111ae 0x19cc696825b04ba 0x34003819b08e6)) (q (w 0x18c407683e10c9e 0x260008045062e 0x8410b806d0179 0x65459b8619090a) (w 0x17d4137870f0322 0x220c13081e3181a 0x217c44288791b52 0x1c0f584250012))))) (q (q (q (q (w 0x3b42f9863f001a 0x9c02283170c62 0x19a003c0010036 0xa0c478875f03c6) (w 0x2410983e10c9e 0x114008800d0336 0x20fa004c0070002 0x35c4cd8759055a)) (q (w 0x221443c82830ef6 0xc5c2f980070012 0x4400d8001008a 0x4fc23c4001801a) (w 0x261b48000800f 0x1fa4139810d0709 0x143a006c7870fca 0x2fec032817d1646))) (q (q (w 0xd7c2d2800d1a0e 0x64418b863f042a 0x2dc0048445032a 0x1d02006c0010a22) (w 0x3c11d804302d2 0x1d440d985eb0982 0x1fac2bc876709b6 0x7dc46d87870fca)) (q (w 0x7ac4c0810d17f6 0x8541af80010a3e 0xfc435a83170c7e 0x6540c8832f0d8a) (w 0xb6c3b3400f888a 0x3a008c7870fca 0x1694006816b0a22 0x41f0864f042a)))) (q (q (q (w 0x132409e400d8012 0x144c000400f8fc6 0x1161d7813c8037 0x2cdc029c1791375) (w 0x2134605880f00c3 0x13c0228791108e 0x11140f5801b07ca 0x3c12d83170c62)) (q (w 0x144410a835f0012 0x73c030400f8002 0x1244008842701de 0x47c170834d11b6) (w 0x6c0b886bb021a 0xd7c1f884891302 0x18fc318859b0d32 0x11140ca8191062e))) (q (q (w 0xef41dc83a50012 0x5ac022804f027a 0x8541f0864f001e 0x4288800d03d6) (w 0x2cdc12d8322801b 0x20740bc81d10072 0x21d43ce88670a26 0x34744dd81950322)) (q (w 0x1fc4007c1eb04da 0x18c40048da510fa 0x400683170be6 0x2cdc0f68052801b) (w 0xc5c31882e50c3a 0x144400640118416 0x144c17d400d8002 0x415d80458af2)))))) (q (q (q (q (q (w 0x6443294053804e 0x74c03685e50086 0x113426188db03ee 0x1fa43ef8d33021a) (w 0x8543c387e50fc6 0xc5c31f83e10dee 0x9bc04888148087 0xf8437b80270786)) (q (w 0x187407782150356 0x211c137884a80c3 0x5840138061075e 0x205408280ac80e7) (w 0x235c329879510ae 0xa2412e825b1042 0x52c18b863100e6 0x20844c0407382c2))) (q (q (w 0x144c03940758512 0x1a2c35a80530086 0x428f859b07e2 0x340b080270032) (w 0x2021c2150012 0x3a021c0430a22 0x418b85f30c62 0x10c2888da50fe2)) (q (w 0x24000800d02c2 0x25415e804e801b 0x16940f587e90886 0x85a007c00d0012) (w 0x13c1138039006e 0x23c289862f11b6 0x1dcc0a5810d057a 0x1b8406a87791302)))) (q (q (q (w 0x193c10a835f001e 0x64418b863f07c2 0x7ac0068445032a 0x428880090002) (w 0x12c17180fc8087 0x1ce4017847908f6 0x34740c781991376 0xc5c31887f104da)) (q (w 0x7ac006800910fa 0x10e00080430a22 0x3e18b863f001d 0x32a025c08f00cd) (w 0x1c3c6fd810d048e 0x35cc02580750c3a 0x10c4748009001e 0x18c41f0864f042a))) (q (q (w 0x144400683170c7e 0x3402184d30002 0x6540d98272801b 0xd7c38481f302c6) (w 0x2322007c3170c7e 0x12b2021c1450322 0xd7c384800f04d2 0x428f85790946)) (q (w 0x1f943c385810b4a 0xfc44cf86b5021a 0x3418b86310086 0x122436d87eb0fd2) (w 0x5dc01d400f801a 0x24288800e8077 0xa8c17f400f8002 0x20ec08e8c090a26))))) (q (q (q (q (w 0x5f45cc850f04a6 0x434085877704b6 0x1b841af870901d6 0x18fc1f0864f17f6) (w 0x267c0db83c9062e 0x3c000800907e2 0xa141b3404b801a 0x13c036841d0326)) (q (w 0x1e5c3ab815f0286 0x7ac086809303f2 0xc5c2f9863f0c62 0xfc44cf81b70792) (w 0x1ed2036c2130412 0x25c14288d7005e 0x21bc3aa870d0c3a 0x6dc025821300da))) (q (q (w 0x3400783170c62 0x3424486db0012 0x128a007c0010a22 0x15e43f480530086) (w 0x147c3c387e5073e 0x5842c085a50002 0x267c35a83170c62 0x12e007800d07e2)) (q (w 0xfc435a805300f5 0x1ea029c04b001e 0x6dc02982870c3a 0x12e00781610096) (w 0x12c03b82bb0039 0x740254053801e 0x5fc07a401d801e 0x25c5b981f9003a)))) (q (q (q (w 0xa2c14381df048a 0x17cc03b81b700a6 0x7ac18b86310c7e 0x122436d800f0096) (w 0x360008511001a 0x1f8c3ef83e507dd 0x340f587f107a2 0x7ac194800901a2)) (q (w 0x18fc31883e10c9e 0x12b2007c00d062e 0x193c147870904d6 0x761f886b507c2) (w 0x74105821116f5 0x1fa43f9810d0086 0x1e1c3f287eb0af2 0xc5c31880010a3e))) (q (q (w 0x7600683f10d6a 0x12e437806d0735 0x2400e80d110fe 0x18c431f800f0b02) (w 0xe7a007c00d062e 0x3c0138001008a 0x3a029c3f10d6a 0x18fc02980d1019e)) (q (w 0x58400683170c62 0x1ac024400f801e 0x14e57b82428093 0x3400787f3003a) (w 0x12c194400f8012 0x7ac00780d110fe 0x18fc31883e10c9e 0x3e004800d062e))))))) (q (q (q (q (q (q (w 0xfc435a80450001 0x7600780270012 0x98408683a102bd 0x1e5c43f886f0736) (w 0x6dc1e484df01a2 0x240078027003a 0x18c431f85f3133e 0x3e006831707e2)) (q (w 0x4bc3ef83e50d59 0x343f987f10486 0x9ac0ca85e4803b 0x193c147870903e6) (w 0x11618b863f07c2 0x155400b845d0fc1 0xe940fe859d009e 0x7ac28987dd0592))) (q (q (w 0x8442f586a10912 0x1d1407c83050416 0x10c02282090426 0x4343f583170c62) (w 0x1e1c3f287f30fd2 0x1f8c00e8001001e 0x341f0864f0012 0x7f41f2804e8097)) (q (w 0x1ab428987dd0592 0x7407c83050096 0x193c00081eb0fc6 0x1d1410483e10d42) (w 0x82c10885eb0426 0x1f943f9810d008a 0x18c40048043001e 0x1fac3f4800d062e)))) (q (q (q (w 0x23c4286401d8f0e 0x1141098745003a 0x1fcc004810d0086 0x1e1c3f287eb0fd2) (w 0xc5c318800f03d6 0x924421401d801a 0x1d7415082ad0efe 0x11600681eb0652)) (q (w 0x4bc01785df0d59 0x52c43b888b0c5e 0x341f0864f0652 0x12e0f58009003a) (w 0x7bc04b84710af9 0x15c42fa870f10a6 0x13c02582610d22 0x52c0078489002e))) (q (q (w 0x341f0864f0652 0x12e004801d03d6 0x8540178b6f03ed 0x21dc445810d0c5e) (w 0xca40a583170c7e 0x7ac00683e10c9e 0x13a035c009003a 0x2fc42183e5047a)) (q (w 0x1a44429879d1b4e 0x12c03582610866 0xf84381864f03d6 0x7400683170be6) (w 0x57c0f9404b8012 0x74401c8179042e 0x431f8513103e 0x10c086886b0f3e))))) (q (q (q (q (w 0x7443f8821032a 0x21dc31783170c62 0x10e004800d1b96 0x74404e82070555) (w 0x21bc40b85eb0666 0x1a2c3508797109a 0x1c0c13084330b36 0x82c21a81950322)) (q (w 0x1ae1f0864f0ae2 0x203c2aa82070a8d 0x7bc2f580110916 0x1ac30e80ef035e) (w 0x7ac00b804f0a26 0x42cd868b0912 0x984219800f0096 0x10d40ca81910e06))) (q (q (w 0x10c2b8820b0012 0x7400683e10c9e 0x21340b9883c802f 0x203c0b9880c80d7) (w 0x1ac30e80ef0022 0x10cc2b880170a26 0x4025804304c2 0x741f087030c9e)) (q (w 0x5e440f40178012 0x4bc12d8513166e 0x21dc44588210c5e 0x12e0a5879f10d6) (w 0x12c34880ff0089 0x193c00081eb0652 0x17cc31883e10e06 0x342cd8699062e)))) (q (q (q (w 0x11600b8009003a 0xa0c20c846117f9 0x1c3c30e80ef0022 0x15c45ab82af0052) (w 0x10c130843301fe 0x740048017008a 0x17cc1f087030c9e 0x342cd8699062e)) (q (w 0x9c08681488023 0x1f8400283cc802f 0xdc01c802f0bbe 0x37c00d87dd0e2a) (w 0x1fa43f987e30482 0x166c34c8787073e 0x440b08027001a 0xa241458148800b))) (q (q (w 0x21ac43b8821021a 0x15cc050401b804e 0x37c289802109ba 0x1864300884b090a) (w 0xa2c0778b37002e 0x78c2fa8c0d0e1e 0x52c00d82610866 0x40b080050012)) (q (w 0x18c41f08703001e 0x4400683170be6 0x1fcc02987f0800b 0x760048005001a) (w 0x21fc43e826104dd 0x10cc0a4402190b6 0x6c41082610516 0x86013810d0042)))))) (q (q (q (q (q (w 0x9842898af700c1 0x84437887710ea 0x18c41f087030a3e 0x742cd868b062e) (w 0x44007800d0002 0x19a007c009000a 0x5a00ec28311e2 0x78c2198dfb0516)) (q (w 0x123c00e801b0e1e 0x193c14182af0d5a 0xc5c31883e10e06 0x14004800f001a) (w 0x600085110022 0x166c34c8a951321 0xcbc36283f1133e 0x11ac21a400586aa))) (q (q (w 0x1a1424a400990fe 0x1dba006c7ed0e46 0x1c2c096400f878a 0x213c423884b0023) (w 0x3b41f086d90fc6 0xa6a00bc3170c62 0x6e04288d900b2 0xee400f8633070d)) (q (w 0xd1c1a5814f007a 0x235c27985fb0f92 0xe9c2f580f3011e 0x1f6437186d90c62) (w 0x43c083825b04ba 0x194c1f083170976 0x784385819b0732 0x18f43eb87cf0fa2)))) (q (q (q (w 0x1e143e5804d0fa6 0x173c19080010f7e 0x21e4008886e803b 0xf8436c885b0fd6) (w 0x4618b863101da 0x1fa200fccd70039 0x235c0a687e50386 0x126400881d502ba)) (q (w 0x283c0c18da50936 0x7c01780410246 0x462e783170c62 0xa6c04b81af0e19) (w 0x104054402181a6 0x32744154029805e 0x1b3a01bc84f1096 0x32f4012403980f2))) (q (q (w 0x1d9a012ccd70082 0xa439180db197a 0x18c4012801f0082 0x173c00e8011062e) (w 0x26c0b280c08023 0x97c3d386e1083e 0x193c2cd86a50c12 0x6640c1401d87c2)) (q (w 0x4200fcda50e72 0x96c16640118a26 0xc5c3d883990c62 0x213c0a5803d8336) (w 0x44238791109a 0x180c35384a68083 0x4628b80108087 0x1a43b2825f0f61))))) (q (q (q (q (w 0x1334244858a808b 0x21fa029c5170097 0x9841ea405980d6 0x2c1a5819c80c3) (w 0x14ac0c284ab029a 0x18c4190855d0206 0x173c1f886b5062e 0x2d410487eb0af2)) (q (w 0x1efc3f687e90fc6 0x2e2e780010f0e 0x76c1748c090f8d 0x102432984dd0eca) (w 0x117c31e87d10336 0x173c00087d30c16 0x1ae03f8cc080cf 0x40c0c2806d805e))) (q (q (w 0x17c1cc82090aba 0x173c18b863100ce 0x150400d807080bf 0x6142aa823f005e) (w 0x157408181350a56 0x19c1cc87b10412 0x442e783170c62 0x3ec100401b80be)) (q (w 0xc2c0da82090862 0x1d0426e80a50522 0x20fc6d4887900c6 0x17c00d885f10e2) (w 0x18c435a86c501da 0x160418b83f1065e 0x4400580670b9e 0x1fc01040638b4a)))) (q (q (q (w 0xc5c31880230052 0x18c00580670b9e 0x8636d87d88017 0x1f243e987d1041a) (w 0x173c00087bf0f96 0x8e244800b0022 0x15aa031c6db0021 0xa741cc80738412)) (q (w 0x18c03ac5cf0002 0x2e00584890046 0xe64367820900d9 0x2e28b800a8047) (w 0xc5a020c0410fc5 0x8e0cd807f0046 0x1efa005c5130015 0x1fb2031c00100ce))) (q (q (w 0x18e03185cf0046 0x36a414182790ef5 0x173c00d805f107e 0x6e00880630016) (w 0x43df80450fa5 0x2e00585cf008b 0x2c008805300e9 0x4046400b8036)) (q (w 0x145c289800a8037 0x10e65e80428017 0x18c4012802919ad 0x134021848f062e) (w 0x173c008800b0002 0x4612400b8a26 0x230402840118016 0x43db40118022)))))))) (q (q (q (q (q (q (q (w 0x177c6de40258016 0x207c457803f0d3a 0x2c19f8d8b18be 0x16c24e88d88053) (w 0x94042800b17de 0x1e4243403f9182 0x1c2414880f28087 0x163c1a8808901ba)) (q (w 0x10c05c874907fe 0xa407b8a4b02b2 0x120462f8347068a 0x205c3c58811102a) (w 0x9446080150fba 0xfc435a83e10c9e 0x44005803f00e2 0x212a008c031067e))) (q (q (w 0x43e4800b066e 0x214c1f886b51182 0x43e48085031a 0x1d3c11284d8802b) (w 0x227439580431936 0x230401fc8530686 0x1bdc40780010f92 0x213c00a807107c2)) (q (w 0x1f240c680110016 0x1f72008c0010022 0x9200ac00b0f52 0x32f43c6405380a2) (w 0x443d8800b0fba 0x960188025067e 0x1dc40008cbd0f91 0x1f8c42787b104be)))) (q (q (q (w 0x14a008c011004a 0x12c01440259182 0x964608011004a 0x2c3ee80c70759) (w 0x94029833f0022 0x400a803c8053 0x2c408878b0fba 0x94014833f093e)) (q (w 0xf143a740258062 0x1c465e84970ee2 0x1bdc1a1803f0e56 0x214c18b83e10cb2) (w 0x203c3f180010f92 0x12c1d440298016 0x16043c888470fc6 0x9442780110052))) (q (q (w 0x5c5e78316807b 0x213c01e819b0fc6 0xda00bc02510a6 0x214c00b808500f2) (w 0xf401280010f92 0x2c0638832802f 0x9442787e30022 0x2304008c017007a)) (q (w 0x127c0128040802f 0x6c008c0170022 0x9600589e6802f 0x1dfa01bc00b18a5) (w 0x35b422a403d882a 0x12ec38b807d103e 0x222a01fc4af117a 0x2401f8739099e))))) (q (q (q (q (w 0x4401b88e903b2 0x5c01280710016 0xfe03f8486806f 0x1c6a01bc017006e) (w 0x34384816d034e 0x32f41048c450056 0x2fbc243850b00b6 0x196400b8011010a)) (q (w 0x305a006c00b062e 0xafc089402b8016 0x1d6c0028ae905ee 0x205c40681ff0902) (w 0x196400580010e4a 0x22f425d8899062e 0x1c5c7014005895e 0x330c25788bd000a))) (q (q (w 0x1d52002c4870016 0xb9411289811aa2 0x21d439881a70e12 0x16243802b000a) (w 0x106406845b0231 0xae41968dfd1145 0x19403c83c10082 0x1a2c0068071000a)) (q (w 0x5c00580370b36 0x4ec3ec40058062 0x193c3818417086e 0x943df83e115c2) (w 0x440028001079e 0x2c41e38c10801b 0x111a00bc00b0fba 0x1d9415c86e10c16)))) (q (q (q (w 0x4034806f0f86 0x196425788bd0016 0x23a440f4037862e 0x2c39281a7086a) (w 0xbc2cb806a8083 0x2e9c174800308ea 0x1c407b8437131e 0x148c13e4003994e)) (q (w 0x1cb438d873b097a 0x6940d081a7094a 0x1ab400482e50902 0x94415c8ca70006) (w 0x5c01b803f0082 0x1b2445e80710022 0x341f08703095e 0x26041724003800a))) (q (q (w 0x1cc4653800d834e 0x400187cf007e 0x1e340a840038022 0x1b8200bc00b0e4a) (w 0x1c6c12f809b0066 0x193c1a180338e52 0xde015801707c2 0x4dc3b788a50e51)) (q (w 0x32f400b803700ca 0xfc51e80710056 0x142cd868b0036 0xca00bc0030022) (w 0x21465e8487001a 0x19643f480010f9e 0xbac1bd400d862e 0x163c1d583b505ca)))))) (q (q (q (q (q (w 0x1d544c08395072e 0x10c1418065012e 0x43e78487078e 0x205442b87950fd2) (w 0x1a2c18b86590016 0x25e41ee859b0d32 0x2c40a800d00e2 0x4400180171076)) (q (w 0xc52001c031000a 0x1f4412f8417086e 0x1efc034876508f2 0x38a002c0110002) (w 0xc400180050912 0x26c20b88b0800b 0x1d9423c859b05e2 0x1a43e187c70fa2))) (q (q (w 0x2c00880010f7e 0x1a1426c400d800a 0x121c0218085192e 0x1fc43f4802b0976) (w 0x17540d38418802f 0x17cc32c86ad0012 0x1a641f08703062e 0x311404540098b36)) (q (w 0x1c7c0e386a90266 0x122401f80090ad6 0xf8437b8017197a 0x2600680050006) (w 0x87c2ec81470371 0x1754095809b04f2 0x1fb441f888310f2 0x9943bd829910be)))) (q (q (q (w 0x19640008cbd0012 0xc002800d062e 0x261418010800b 0x12c356807306bd) (w 0x1400680030012 0x1600880450007 0x12004c0450021 0x20a001c003091a)) (q (w 0x230400140058016 0xc01180090007 0x123401440038062 0x4001804d00a2) (w 0xc01f804c8013 0x894696400d8002 0x32008c87d0eae 0x1a006c00b0892))) (q (q (w 0x28c0fd40079ae6 0x5e6228e0503d2 0x98400b8cbd0499 0x2c01580070092) (w 0x1e0008003009a 0x32f412686a91889 0x40268489000e 0x1e00680090006)) (q (w 0xbc257892b0309 0xc000804d0cbe 0x23042538a270206 0xc0268007197a) (w 0x1ab40d540098002 0x5e512808f0412 0x4410d814b04f1 0x5c14a846506b2))))) (q (q (q (q (w 0x32f41f0864f0336 0x1c00489fd1182 0x460008003009a 0x66c2e88103144d) (w 0x23c01782090d5a 0x230465e865f144a 0xc02680070012 0x46c08040098002)) (q (w 0x284c02d8a1f03ba 0x440048a25144e 0x4001804d000e 0x8b451240078062) (w 0x2465e84a68013 0x2302008c001009a 0x1ab4000804d05fa 0x3400882830352))) (q (q (w 0x1341418009008e 0xc00380110002 0x1c14180108013 0x24478824d0006) (w 0xe00180070022 0x98432481e71731 0x8ea003c435161a 0xcf409440098bd6)) (q (w 0x64414b400d8902 0xa00bc4350ae2 0xda400140238a22 0xae10f80fa8053) (w 0x30243b286e10f4e 0x227c18582e90f8e 0x1f4431e8c9109da 0xce400387d90c16)))) (q (q (q (w 0x12bc32787030d92 0x1f0c3e787d707c2 0x1efc3c287cb0f92 0x5a003c00b0002) (w 0x20743ae888b0442 0x161c3f888670f3a 0x1de41e287568063 0x3ec2ea40338fd6)) (q (w 0x163c276843105da 0x369424087410442 0x207443a875d10fa 0x161c3f888670f3a) (w 0x193c001851f0b4a 0x2c25786c907c2 0x1a9461e8031187a 0x2c1f0864f0b36))) (q (q (w 0x5ac01584088063 0x1f8c2d28c090ee2 0xdbc06e402b8f22 0x151c29e81411732) (w 0x98c2ab843504c2 0xba4176802b10aa 0x2134648814b09da 0x203c429884b0aee)) (q (w 0x193c3f188470f22 0x22f41f087030dee 0xfc44cf84af0d92 0x1eec3bc402b8016) (w 0x1eec3b540378e66 0x378c00f403f8e4a 0xc4015401f8016 0x21f2015c029000e))))))) (q (q (q (q (q (q (w 0x1403885870156 0x1c005859b0d32 0x15dc6c8884c800b 0x1b243f1880f106a) (w 0xac002800b095e 0x1600185110052 0x545fe878d056d 0xd542a940078016)) (q (w 0xaf404780710066 0x1fca00ac479082e 0x1f8400a86ad0c92 0x11e420b800b0fba) (w 0xdf400a800e8057 0xda4005808f000e 0xf8432787030056 0x4c3af40078006))) (q (q (w 0x19242a88225031e 0xc6c18e835f05ca 0x1c22c8c7f0d5a 0x1c0c58e841706d2) (w 0x11e44fe83e1197a 0x4001847b00de 0xaf40384007800a 0x14c43bf81150712)) (q (w 0x32f400387f11086 0x166c38185f30d32 0x27f420b83e1062e 0x11e4000847b00de) (w 0x1b8c1024007800a 0x3e00087bf00d2 0x1400184b507a5 0x89405d40138016)))) (q (q (q (w 0x4c356835f05ca 0xab40148ca7000e 0x3443e4013800a 0x17ac03882b90d82) (w 0x67c10e802510ea 0xd7c46088bd0346 0x219c28f84af082a 0x1ce4005881d0f3a)) (q (w 0x1dfc12f875d000e 0xc156800f194e 0x3600987f1000a 0x3465381990079) (w 0x1c00987f10e72 0x1a1411c400d800a 0x193c1a7400f8e46 0x2d5c38c401387c2))) (q (q (w 0x193c00982250876 0xa840078d7307c2 0x141f0864f000e 0x66401c40138052) (w 0x1f74391800f006a 0x9e438d400f8016 0xc5c31883410e52 0x540a58036802b)) (q (w 0x193c009800f007e 0x1c00583e1062e 0x14006801b0052 0xc5c318801e800b) (w 0x160148005000e 0x582003c0010c8a 0xbc51381031376 0x402684a70cbe))))) (q (q (q (q (w 0x90401483170c62 0x2112006c007000a 0x105c35686cd0d46 0x311404b8479011e) (w 0x140268027055a 0x3e00680070002 0xb46f889fd18fd 0x4026801908f2)) (q (w 0x340038005001e 0x1d741568388801f 0x35c38186990be6 0x1dfc1f0859b062e) (w 0x1c006800f01b2 0x1a2c1ad4005800a 0x3ec17240078b36 0x324421884ed0616))) (q (q (w 0x5c30587d10c7a 0x35443a182210b1e 0x12bc32786a10d92 0x442c0851f07c2) (w 0x1f243e587850f7e 0x1f0c00180050506 0x144401480010016 0x14f2006ccbd0006)) (q (w 0x1f6430587d1046a 0x1684133855509aa 0xc00e87c70b3a 0x1b2403787cb0f0a) (w 0x8241f8899f095e 0x343b2825f06be 0xa402680050f7e 0x40378c750002)))) (q (q (q (w 0xc2888029091a 0x29c1e58228800b 0x14000800b0f86 0xfd40bc832a801b) (w 0xae41528099064a 0xce41f28071129a 0x166c350867b0d16 0x1e143e383e1095e)) (q (w 0x1f5c00587c30f96 0x45a007c0010f92 0x1c44a687d90572 0x3c1f981d7001a) (w 0xa400587c3000a 0x3600087d70f92 0x6540c8821f0011 0x97c3d3835f07fe))) (q (q (w 0x1e140eb894d0672 0xa400587c30f96 0x343b287d70f92 0x2600280010f7e) (w 0x1e143df801d0f8d 0x1d9400480010f96 0x2600087c9001a 0x1d9412f82ad041d)) (q (w 0x1efc3e7800900d2 0x87c0dc400d8002 0xd7c2ec815b0256 0x1f1c13c809b05ca) (w 0x1a43b2825f001a 0x1f2c3eb87cf0012 0x2600280010f7e 0x8c004848d0051)))))) (q (q (q (q (w 0x1ab420384128013 0xa4288848c801b 0xc0008009009a 0x31ac03080208013) (w 0x1343e587bf0c7a 0x1400483690002 0x31ac071400f8006 0x4e002800f0006)) (q (w 0x117200accbd001d 0x1df43f9835f010e 0x2400887e30fc2 0x5e00a86ad0026) (w 0xec2668ad71bb9 0x1f8c3be8017074a 0x3c00a80130022 0x1400580030012))) (q (q (w 0x24002856e8017 0x10cc1df40178006 0x5c356800d00b2 0xc5c38185f30016) (w 0x400a802907c2 0x4c0048011000a 0x289468a858a8003 0x4002800f0912)) (q (w 0x600185110012 0x412b805d18c1 0x1605980008007 0x2004c0af0001) (w 0x124c000400b977e 0xc0c58c068003 0xe00285cf18c2 0x173c1b483c718bd)))) (q (w 0x2bdc00340058012 0x15c1ed8065009e 0x1400580cd00aa 0x2424480030b9e) (w 0xe46080091426 0xc06680550001 0x12 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h73 h79 h80 h95 h96 h111 h117 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2519408 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4093 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3441⟩,⟨⟨(R u79 (R u73 Z551 73) 79),Z4162,(R u79 (R u73 Z551 73) 79),(R u79 (R u73 Z551 73) 79)⟩,Z1546,Z2499,Z3703⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R (R Z1903 u69 69) u97 97) u117 117),Z2778,Z3868⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3071,Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1411 32),Z2335,Z3505⟩,⟨(R (R Z640 u9 9) u15 15),(R u34 (R Z1729 u2 2) 34),Z2604,Z3758⟩,⟨(R (R Z966 u67 67) u81 81),Z1958,(R u40 Z2871 40),Z3901⟩,⟨(R u32 Z1197 32),(R (R Z2221 u111 111) u123 123),(R (R Z3122 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4130,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1455,Z2365,Z3589⟩,⟨Z707,Z1768,Z2655,Z3800⟩,⟨Z1023,(R u40 Z2020 40),(R (R Z2935 u59 59) u61 61),Z3922⟩,⟨Z1268,Z2242,(R (R Z3227 u125 125) u128 128),Z4036⟩⟩,⟨⟨⟨(R u73 Z486 73),Z4146,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u32 Z1504 32),(R u63 Z2390 63),Z3635⟩,⟨(R u32 Z794 32),(R u98 Z1839 98),Z2707,Z3830⟩,⟨(R u18 Z1083 18),Z2102,Z2977,Z3941⟩,⟨(R u82 Z1323 82),Z2267,Z3319,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4101,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1394,Z2309,Z3456⟩,⟨⟨Z572,Z4166,Z572,Z572⟩,(R u32 Z1620 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3721⟩,⟨Z926,(R u34 Z1910 34),Z2799,Z3879⟩,⟨(R u119 Z1168 119),(R u98 Z2163 98),Z3091,Z3989⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,Z1428,Z2343,Z3536⟩,⟨(R u73 Z650 73),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3764⟩,⟨(R u18 Z974 18),Z1973,(R Z2881 u55 55),Z3908⟩,⟨Z1212,Z2226,Z3196,Z4023⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z4134,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R (R Z1471 u31 31) u61 61),Z2370,Z3596⟩,⟨(R Z721 u80 80),Z1789,Z2670,Z3806⟩,⟨Z1037,(R u40 Z2029 40),Z2958,Z3928⟩,⟨(R u73 Z1280 73),Z2252,(R u63 Z3265 63),Z4041⟩⟩,⟨⟨⟨Z521,Z4150,Z521,Z521⟩,(R u32 Z1512 32),Z2435,Z3642⟩,⟨(R Z799 u15 15),Z1852,(R (R Z2722 u55 55) u61 61),Z3839⟩,⟨(R u18 Z1094 18),(R Z2111 u97 97),Z2991,Z3947⟩,⟨(R u82 Z1332 82),Z2271,Z3327,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4106,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1399 32),(R (R Z2325 u111 111) u125 125),Z3488⟩,⟨(R Z612 u80 80),(R u32 (R Z1630 u31 31) 32),(R u34 (R u18 Z2557 18) 34),Z3726⟩,⟨Z937,(R u40 (R u34 Z1918 34) 40),(R u127 (R u119 Z2837 119) 127),Z3883⟩,⟨(R u32 Z1184 32),Z2185,(R Z3096 u59 59),Z3999⟩⟩,⟨⟨⟨Z303,Z4122,Z303,Z303⟩,Z1440,Z2354,Z3543⟩,⟨(R u79 (R u73 Z657 73) 79),Z1746,(R u119 Z2633 119),Z3784⟩,⟨(R u82 Z997 82),(R (R Z2006 u104 104) u111 111),(R (R Z2911 u104 104) u128 128),Z3912⟩,⟨Z1236,Z2230,(R Z3200 u61 61),Z4027⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4138,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R (R Z1495 u95 95) u125 125),Z2376,Z3615⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u40 (R u34 Z1800 34) 40),Z2681,Z3813⟩,⟨Z1044,Z2067,(R Z2962 u123 123),Z3932⟩,⟨(R u18 Z1296 18),Z2256,(R u63 Z3269 63),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R (R Z534 u9 9) u15 15),Z4154,(R (R Z534 u9 9) u15 15),(R (R Z534 u9 9) u15 15)⟩,(R u32 Z1516 32),(R u40 Z2453 40),Z3665⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2755,Z3848⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z2997,Z3952⟩,⟨Z1355,Z2275,Z3337,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4110,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1403,Z2330,Z3495⟩,⟨Z627,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3739⟩,⟨Z948,(R u98 Z1938 98),(R u127 (R u119 Z2850 119) 127),Z3895⟩,⟨(R u32 Z1190 32),(R Z2196 u59 59),(R (R Z3118 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨Z319,Z4126,Z319,Z319⟩,(R Z1445 u96 96),Z2359,Z3574⟩,⟨Z674,Z1763,Z2647,Z3791⟩,⟨(R u82 Z1008 82),(R u40 Z2016 40),Z2922,Z3916⟩,⟨(R Z1259 u9 9),Z2235,Z3223,Z4031⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),Z4142,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1500,Z2380,Z3619⟩,⟨Z790,(R u40 (R u34 Z1811 34) 40),Z2693,Z3826⟩,⟨Z1076,(R Z2088 u9 9),Z2968,Z3936⟩,⟨(R u18 Z1303 18),Z2261,(R u63 (R u32 Z3273 32) 63),Z4049⟩⟩,⟨⟨⟨(R u79 Z544 79),(R Z4158 u117 117),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1534,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3683⟩,⟨(R u82 Z909 82),Z1874,Z2762,Z3859⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),Z3013,(R Z3956 u117 117)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2285,Z3384,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4095,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3445⟩,⟨⟨(R u73 Z554 73),Z4163,(R u73 Z554 73),(R u73 Z554 73)⟩,(R Z1547 u96 96),Z2511,Z3704⟩,⟨Z917,(R (R (R Z1904 u69 69) u97 97) u117 117),Z2779,Z3873⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3085,Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4115,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1412 32),Z2339,Z3517⟩,⟨(R u79 (R u73 Z645 73) 79),(R u98 Z1735 98),Z2610,Z3759⟩,⟨Z970,(R u40 Z1959 40),Z2872,Z3902⟩,⟨(R u32 Z1199 32),(R (R Z2222 u111 111) u123 123),(R Z3123 u128 128),Z4018⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4131,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1464,Z2367,Z3591⟩,⟨Z716,Z1769,Z2656,Z3801⟩,⟨Z1025,(R u40 Z2021 40),(R (R Z2938 u59 59) u61 61),Z3923⟩,⟨(R u73 Z1273 73),Z2247,(R Z3229 u128 128),Z4038⟩⟩,⟨⟨⟨(R Z511 u66 66),Z4147,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1507,(R u63 Z2394 63),Z3637⟩,⟨Z795,(R u98 Z1840 98),Z2710,Z3833⟩,⟨(R u18 Z1087 18),(R u73 Z2103 73),Z2978,Z3943⟩,⟨(R u82 Z1325 82),Z2268,Z3321,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4103,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1395 32),Z2311,Z3458⟩,⟨⟨Z575,Z4167,Z575,Z575⟩,(R u32 Z1623 32),(R (R (R Z2539 u81 81) u97 97) u117 117),Z3722⟩,⟨Z934,(R u34 Z1911 34),(R Z2800 u117 117),Z3880⟩,⟨(R u119 Z1171 119),Z2170,(R Z3092 u59 59),Z3993⟩⟩,⟨⟨⟨Z289,(R Z4119 u117 117),Z289,Z289⟩,Z1429,Z2344,Z3538⟩,⟨(R u73 Z651 73),(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),(R u119 Z2886 119),Z3909⟩,⟨Z1224,Z2227,Z3197,Z4024⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),Z4135,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R (R Z1473 u31 31) u61 61),Z2371,Z3602⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z1795 u67 67) u97 97),Z2671,Z3808⟩,⟨Z1038,(R u40 Z2031 40),(R (R Z2959 u123 123) u125 125),Z3929⟩,⟨Z1288,Z2253,(R u63 Z3266 63),Z4042⟩⟩,⟨⟨⟨Z522,Z4151,Z522,Z522⟩,(R u32 Z1513 32),(R u40 Z2446 40),Z3644⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R (R Z2724 u55 55) u61 61),Z3840⟩,⟨(R u82 Z1103 82),Z2117,Z2992,Z3949⟩,⟨Z1341,Z2272,Z3328,(R Z4060 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4107,Z184,Z184⟩,(R u32 Z1400 32),(R (R Z2326 u111 111) u125 125),Z3489⟩,⟨(R Z614 u80 80),(R u32 (R Z1631 u31 31) 32),(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨Z938,(R u34 Z1922 34),(R u127 (R u119 Z2840 119) 127),Z3884⟩,⟨Z1185,(R Z2191 u59 59),Z3111,Z4002⟩⟩,⟨⟨⟨Z306,Z4123,Z306,Z306⟩,(R Z1441 u96 96),Z2356,Z3553⟩,⟨(R u79 Z660 79),Z1751,Z2636,Z3786⟩,⟨(R u82 Z998 82),(R u40 Z2013 40),Z2912,(R Z3913 u117 117)⟩,⟨Z1239,Z2231,(R Z3201 u61 61),Z4028⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4139,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R (R Z1496 u95 95) u125 125),Z2377,Z3616⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1801 34),Z2682,Z3816⟩,⟨Z1046,Z2070,(R (R Z2964 u123 123) u125 125),Z3933⟩,⟨(R u18 Z1297 18),Z2257,(R u63 Z3270 63),Z4046⟩⟩,⟨⟨⟨(R u79 (R u73 Z539 73) 79),Z4155,(R u79 (R u73 Z539 73) 79),(R u79 (R u73 Z539 73) 79)⟩,Z1525,Z2458,Z3668⟩,⟨(R u18 (R Z900 u2 2) 18),Z1867,Z2756,Z3849⟩,⟨(R u82 Z1114 82),(R u34 Z2128 34),Z2998,Z3953⟩,⟨(R (R Z1363 u31 31) u59 59),Z2276,Z3339,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1404,Z2331,Z3496⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3741⟩,⟨Z952,(R u98 Z1948 98),(R u127 (R u119 Z2852 119) 127),Z3896⟩,⟨(R u32 Z1191 32),Z2205,(R (R Z3119 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4127,(R Z321 u15 15),(R Z321 u15 15)⟩,(R Z1446 u96 96),Z2361,Z3575⟩,⟨Z675,Z1764,Z2652,Z3794⟩,⟨(R u82 Z1010 82),(R u40 Z2017 40),Z2932,Z3917⟩,⟨(R Z1260 u9 9),Z2236,(R (R Z3224 u125 125) u128 128),Z4032⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R Z4143 u117 117),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u32 Z1501 32),Z2381,Z3620⟩,⟨(R u32 Z791 32),(R u98 Z1827 98),Z2696,Z3827⟩,⟨(R u18 Z1077 18),(R Z2089 u9 9),Z2969,Z3937⟩,⟨(R u18 Z1306 18),Z2262,(R u63 (R u32 Z3274 32) 63),Z4051⟩⟩,⟨⟨⟨(R u79 Z545 79),(R Z4159 u117 117),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1535,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3684⟩,⟨(R u82 Z910 82),Z1875,Z2763,Z3860⟩,⟨Z1129,(R u98 Z2145 98),Z3015,Z3957⟩,⟨Z1370,Z2291,Z3388,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4097,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3447⟩,⟨⟨(R u79 Z557 79),Z4164,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1617 32),Z2512,Z3718⟩,⟨Z922,Z1905,Z2793,Z3874⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3086,Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1413 32),Z2341,Z3521⟩,⟨(R u79 Z647 79),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R u18 Z971 18),(R u40 Z1962 40),(R u40 Z2875 40),Z3906⟩,⟨(R u32 Z1200 32),Z2223,Z3177,Z4020⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4132,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R Z1469 u31 31) u61 61),Z2368,Z3594⟩,⟨(R Z719 u80 80),Z1777,Z2664,Z3803⟩,⟨Z1027,(R u40 Z2025 40),Z2946,Z3924⟩,⟨Z1274,Z2249,(R u63 Z3235 63),Z4039⟩⟩,⟨⟨⟨Z512,Z4148,Z512,Z512⟩,Z1509,(R u63 Z2396 63),Z3639⟩,⟨(R u32 Z796 32),(R u98 Z1841 98),Z2719,Z3835⟩,⟨(R u18 Z1088 18),(R u73 Z2106 73),Z2989,Z3944⟩,⟨(R u82 Z1329 82),Z2269,Z3324,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1397,(R (R Z2323 u111 111) u125 125),Z3469⟩,⟨Z600,(R u32 (R Z1628 u31 31) 32),Z2541,Z3724⟩,⟨Z935,(R u40 (R u34 Z1916 34) 40),(R Z2802 u117 117),Z3881⟩,⟨(R u119 Z1174 119),Z2172,(R Z3093 u59 59),Z3995⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4120,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1430,Z2345,Z3539⟩,⟨Z654,(R u98 Z1742 98),(R u119 Z2621 119),Z3773⟩,⟨(R u18 Z983 18),(R u119 Z1996 119),(R u119 Z2889 119),Z3910⟩,⟨Z1227,Z2228,(R Z3198 u61 61),Z4025⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R Z4136 u117 117),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1479,Z2374,Z3613⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z1796 u67 67) u97 97),Z2673,Z3809⟩,⟨Z1039,Z2064,(R (R Z2960 u123 123) u125 125),Z3930⟩,⟨(R u18 Z1290 18),Z2254,(R u63 Z3267 63),Z4043⟩⟩,⟨⟨⟨Z532,Z4152,Z532,Z532⟩,(R u32 Z1514 32),Z2448,Z3651⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),Z2994,Z3950⟩,⟨Z1343,Z2273,Z3333,Z4061⟩⟩⟩,⟨⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3491⟩,⟨(R Z616 u80 80),(R u32 Z1632 32),(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨Z940,(R u98 Z1936 98),(R u127 (R u119 Z2841 119) 127),Z3885⟩,⟨(R u32 Z1187 32),(R Z2193 u59 59),Z3112,Z4005⟩⟩,⟨⟨⟨Z310,Z4124,Z310,Z310⟩,(R Z1442 u96 96),Z2357,Z3559⟩,⟨(R u73 Z663 73),Z1752,(R u119 Z2639 119),Z3787⟩,⟨(R u82 Z1000 82),(R u40 Z2014 40),Z2920,Z3914⟩,⟨Z1242,Z2232,Z3220,(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4140,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R (R Z1497 u95 95) u125 125),Z2378,Z3617⟩,⟨Z788,(R u34 Z1802 34),Z2690,Z3817⟩,⟨Z1048,Z2076,Z2965,Z3934⟩,⟨(R u18 Z1299 18),Z2258,(R u63 (R u32 Z3271 32) 63),Z4047⟩⟩,⟨⟨⟨(R u73 Z541 73),Z4156,(R u73 Z541 73),(R u73 Z541 73)⟩,Z1532,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3670⟩,⟨(R u82 Z906 82),Z1868,Z2757,Z3854⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),Z3003,Z3954⟩,⟨(R (R Z1364 u31 31) u59 59),Z2281,Z3341,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1406 32),Z2332,Z3498⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3745⟩,⟨Z961,(R u98 Z1949 98),(R u119 (R Z2855 u117 117) 119),Z3898⟩,⟨Z1192,(R (R Z2217 u111 111) u123 123),(R (R Z3120 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R Z322 u15 15),(R Z4128 u117 117),(R Z322 u15 15),(R Z322 u15 15)⟩,Z1447,Z2363,Z3577⟩,⟨Z694,Z1765,Z2653,Z3795⟩,⟨(R u82 Z1011 82),(R u40 Z2018 40),(R (R Z2933 u59 59) u61 61),Z3918⟩,⟨Z1262,Z2240,(R (R Z3225 u125 125) u128 128),Z4033⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4144 u117 117),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u32 Z1502 32),(R u63 Z2385 63),Z3632⟩,⟨Z792,(R u98 Z1828 98),Z2697,Z3828⟩,⟨(R u18 Z1081 18),Z2093,Z2971,Z3938⟩,⟨(R u82 Z1316 82),Z2265,Z3317,Z4053⟩⟩,⟨⟨⟨Z548,(R Z4160 u117 117),Z548,Z548⟩,Z1536,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3686⟩,⟨(R u82 Z912 82),Z1880,Z2767,Z3861⟩,⟨Z1130,(R u98 Z2148 98),Z3016,Z3958⟩,⟨Z1375,Z2294,Z3422,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4099,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3451⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,(R u32 Z1618 32),Z2513,Z3719⟩,⟨Z924,(R u40 (R u34 Z1906 34) 40),Z2794,Z3875⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3087,Z3985⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,Z1424,Z2342,Z3524⟩,⟨(R u79 Z648 79),(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u18 Z972 18),Z1971,(R u40 Z2878 40),Z3907⟩,⟨(R u32 Z1202 32),Z2224,Z3194,Z4022⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),Z4133,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R Z1470 u31 31) u61 61),Z2369,Z3595⟩,⟨(R Z720 u80 80),Z1780,Z2665,Z3805⟩,⟨Z1032,(R u40 Z2028 40),Z2948,Z3926⟩,⟨(R u73 Z1277 73),Z2250,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4040⟩⟩,⟨⟨⟨Z520,Z4149,Z520,Z520⟩,Z1510,(R u63 Z2399 63),Z3641⟩,⟨(R u32 Z797 32),(R Z1850 u104 104),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u18 Z1089 18),(R u73 Z2109 73),Z2990,Z3945⟩,⟨(R u82 Z1331 82),Z2270,Z3325,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1398,(R Z2324 u111 111),Z3471⟩,⟨Z611,(R u32 (R Z1629 u31 31) 32),(R u34 (R u18 Z2551 18) 34),Z3725⟩,⟨Z936,(R u40 (R u34 Z1917 34) 40),(R Z2804 u117 117),Z3882⟩,⟨Z1182,Z2174,(R Z3094 u59 59),Z3997⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,Z1436,Z2349,Z3540⟩,⟨(R u79 (R u73 Z656 73) 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2632 119),Z3774⟩,⟨(R u18 Z985 18),(R u119 Z2000 119),(R u119 Z2892 119),Z3911⟩,⟨Z1235,Z2229,(R Z3199 u61 61),Z4026⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4137,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R Z1494 u95 95),Z2375,Z3614⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1799,Z2678,Z3810⟩,⟨Z1043,Z2065,(R (R Z2961 u123 123) u125 125),Z3931⟩,⟨(R u18 Z1293 18),Z2255,(R u63 (R u32 Z3268 32) 63),Z4044⟩⟩,⟨⟨⟨(R (R Z533 u9 9) u15 15),(R Z4153 u117 117),(R (R Z533 u9 9) u15 15),(R (R Z533 u9 9) u15 15)⟩,(R u32 Z1515 32),(R u40 Z2450 40),Z3661⟩,⟨(R u18 (R u1 Z838 1) 18),Z1860,Z2753,Z3847⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z2995,Z3951⟩,⟨Z1344,Z2274,Z3335,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4109 u117 117),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1402,Z2329,Z3493⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3738⟩,⟨Z941,(R u98 Z1937 98),(R u127 (R u119 Z2849 119) 127),Z3886⟩,⟨Z1189,(R Z2195 u59 59),Z3113,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z316,Z4125,Z316,Z316⟩,(R Z1443 u96 96),Z2358,Z3572⟩,⟨Z671,Z1754,(R Z2644 u123 123),Z3789⟩,⟨(R u82 Z1007 82),(R u40 Z2015 40),Z2921,Z3915⟩,⟨Z1248,Z2233,Z3222,Z4030⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4141,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R (R Z1499 u95 95) u125 125),Z2379,Z3618⟩,⟨(R u32 Z789 32),(R u40 (R u34 Z1810 34) 40),Z2691,Z3823⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R Z2086 u9 9),Z2966,(R Z3935 u117 117)⟩,⟨(R u18 Z1302 18),Z2259,(R u63 Z3272 63),Z4048⟩⟩,⟨⟨⟨(R u73 Z542 73),Z4157,(R u73 Z542 73),(R u73 Z542 73)⟩,Z1533,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3682⟩,⟨(R u82 Z907 82),Z1872,Z2761,Z3858⟩,⟨(R u82 Z1120 82),(R u34 Z2132 34),Z3004,Z3955⟩,⟨(R (R Z1366 u31 31) u59 59),Z2283,Z3382,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1407 32),Z2333,Z3500⟩,⟨(R (R Z639 u9 9) u15 15),(R u34 Z1714 34),Z2594,Z3756⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1955 u104 104),Z2859,Z3900⟩,⟨(R u32 Z1196 32),(R (R Z2219 u111 111) u123 123),(R Z3121 u123 123),Z4015⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4129,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1452,Z2364,Z3579⟩,⟨Z695,Z1766,Z2654,Z3799⟩,⟨(R u82 Z1012 82),(R u40 Z2019 40),(R (R Z2934 u59 59) u61 61),Z3920⟩,⟨Z1265,Z2241,(R (R Z3226 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨(R u73 Z455 73),Z4145,(R u73 Z455 73),(R u73 Z455 73)⟩,(R u32 Z1503 32),(R u63 Z2388 63),Z3633⟩,⟨(R u32 Z793 32),(R u98 Z1829 98),Z2706,Z3829⟩,⟨(R u18 Z1082 18),Z2096,Z2972,Z3939⟩,⟨(R u82 Z1319 82),Z2266,Z3318,Z4054⟩⟩,⟨⟨⟨(R u79 (R u73 Z550 73) 79),(R Z4161 u117 117),(R u79 (R u73 Z550 73) 79),(R u79 (R u73 Z550 73) 79)⟩,Z1545,Z2488,Z3697⟩,⟨(R u82 Z914 82),(R (R (R Z1901 u69 69) u97 97) u117 117),Z2768,Z3866⟩,⟨Z1141,(R u98 Z2151 98),Z3017,Z3959⟩,⟨(R Z1388 u95 95),(R Z2297 u61 61),Z3428,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
