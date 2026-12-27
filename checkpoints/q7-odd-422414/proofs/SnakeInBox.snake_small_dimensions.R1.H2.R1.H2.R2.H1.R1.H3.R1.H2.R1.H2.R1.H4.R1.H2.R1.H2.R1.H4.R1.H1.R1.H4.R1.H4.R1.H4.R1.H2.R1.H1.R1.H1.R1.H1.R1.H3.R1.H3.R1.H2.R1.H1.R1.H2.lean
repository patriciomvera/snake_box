import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030849709) (lf 12765570287955625001034) (lf 3440987)) (node (lf 3422740499) (lf 4094124077) (lf 106994141352965631956762658) (lf 95667175669776)) (node (lf 121508719730843) (lf 98530627489893313900199942) (lf 16175136944) (lf 15033720928)) (node (lf 15637749897) (lf 6510206993) (lf 3547567) (lf 1597542))) (node (node (lf 11208302727) (lf 102816485367955) (lf 53332555816989) (lf 3457383)) (node (lf 117108525703317) (lf 139100905971869) (lf 62129454243881) (lf 10939990040)) (node (lf 6509830173) (lf 15638012041) (lf 16980549813) (lf 13087653934)) (node (lf 837765199746654370) (lf 120410819158163) (lf 3162411) (lf 138552290541646))) (node (node (lf 5033287691) (lf 31339772796967) (lf 139103053766813) (lf 3309933)) (node (lf 119309428007063) (lf 11806492702015303909424) (lf 129758144315562) (lf 10469269532)) (node (lf 1417379) (lf 1053955576194228418) (lf 14020102025498824900668) (lf 704566)) (node (lf 12685025453) (lf 14832803989) (lf 3506491) (lf 14630666330))) (node (node (lf 13892722831) (lf 33539064487979) (lf 6376054863) (lf 3449251)) (node (lf 10537361555) (lf 1745091) (lf 139104396091565) (lf 138548935098396)) (node (lf 56628540137479) (lf 5302214727) (lf 8658067553) (lf 15369453626)) (node (lf 792729753094504590) (lf 53332287348761) (lf 3342663) (lf 1876082)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 121510733439131) (lf 3244381)) (node (lf 10134659219) (lf 68723570860061) (lf 860261) (lf 113259361976336)) (node (lf 990895282651873428) (lf 113263053914246) (lf 64329148424243) (lf 1335398)) (node (lf 58827831877675) (lf 7584096329) (lf 3162391) (lf 933955))) (node (node (lf 13355835527) (lf 7852171315) (lf 68725987057741) (lf 3228009)) (node (lf 47832447000599) (lf 1135011022027194524) (lf 16175145161) (lf 13087473688)) (node (lf 6509830161) (lf 58829979623499) (lf 1908953) (lf 123156980039726)) (node (lf 1417261) (lf 5973385299) (lf 3408175) (lf 1876054))) (node (node (lf 15944059559947) (lf 11437260579666835947542) (lf 123709890863261) (lf 3457393)) (node (lf 972861642219094152) (lf 1597507) (lf 62129722712141) (lf 102265050841116)) (node (lf 1876137) (lf 7315497035) (lf 139104664527037) (lf 1876022)) (node (lf 15906218125) (lf 52232641470535) (lf 3375425) (lf 15033221216))) (node (node (lf 113811198697607) (lf 11584834534455804051482) (lf 6510321697) (lf 3391869)) (node (lf 120409073885339) (lf 1745101) (lf 9298226494919463764140) (lf 1335350)) (node (lf 1384489) (lf 12322848423038629232654) (lf 1056865) (lf 12483182650)) (node (lf 1450033) (lf 12691792317210304249880) (lf 3490127) (lf 933990)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 990912328639266970) (lf 3490145)) (node (lf 12013723795) (lf 8389107757) (lf 1908965) (lf 15369109520)) (node (lf 1261718) (lf 729161) (lf 1666395641519685682) (lf 16107462768)) (node (lf 58827831861259) (lf 63227757764691) (lf 3490077) (lf 119860592590926))) (node (node (lf 7305658333200028598407) (lf 7852236853) (lf 123709890978005) (lf 3359083)) (node (lf 10256777027746147745798) (lf 4228341815) (lf 59930564976683) (lf 123155503644696)) (node (lf 417827) (lf 58829979607051) (lf 134155989614776) (lf 128654538260526)) (node (lf 4094042157) (lf 5973385237) (lf 3359031) (lf 933974))) (node (node (lf 1171471) (lf 3825655861) (lf 8265136760400524181660) (lf 3424627)) (node (lf 972878684850651272) (lf 811075) (lf 110016382146554406048989228) (lf 119857237147676)) (node (lf 1026919682631073954) (lf 7315628109) (lf 139104597278908) (lf 933942)) (node (lf 26941189349391) (lf 12617996333166656897094) (lf 3522881) (lf 138553498501216))) (node (node (lf 82208726765350394861289480) (lf 846779546229620890) (lf 15101296856) (lf 3408255)) (node (lf 120409073868947) (lf 1630279) (lf 62129722695729) (lf 1335363)) (node (lf 7046832169) (lf 13893189774) (lf 3227907) (lf 704579)) (node (lf 7583703087) (lf 15101272265) (lf 3408215) (lf 138554169589866)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 1810525) (lf 3342691)) (node (lf 14161436819) (lf 139100906021045) (lf 1612345848116297766) (lf 9664610320)) (node (lf 2214830105) (lf 15638012103) (lf 68727329415221) (lf 16912769148)) (node (lf 102816082665643) (lf 50033618214931) (lf 3260709) (lf 13825261646))) (node (node (lf 756688309946753158) (lf 12685090997) (lf 139103053766869) (lf 3506539)) (node (lf 1253401) (lf 4094107681) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 1466531) (lf 129206509478091) (lf 68727329366077) (lf 12482723894)) (node (lf 11879686315) (lf 16443416787) (lf 3522871) (lf 15369715802))) (node (node (lf 9961593089371192508422) (lf 3825541145) (lf 6510338135) (lf 3277173)) (node (lf 50031738707987) (lf 1859779) (lf 132507057873069) (lf 10469818396)) (node (lf 56628540153895) (lf 14832738445) (lf 1056831) (lf 12482953274)) (node (lf 11142112670088899641358) (lf 1777753) (lf 3227973) (lf 15705350250))) (node (node (lf 96766755192968) (lf 846779546229620890) (lf 15101296856) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 132507057856689) (lf 1335382)) (node (lf 15637749927) (lf 7583948877) (lf 3416479) (lf 15033983072)) (node (lf 3288670225) (lf 1008925627771322520) (lf 3178841) (lf 3288670225))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 12765570287955625000986) (lf 3473755)) (node (lf 5570224147) (lf 4094124061) (lf 106994141370980030466244642) (lf 9664118800)) (node (lf 121508719730837) (lf 113812943986823) (lf 132506990739632) (lf 1335397)) (node (lf 1400875) (lf 7583948817) (lf 3383707) (lf 15705071722))) (node (node (lf 13355786375) (lf 98968060313746) (lf 68725718605853) (lf 3506535)) (node (lf 954862087519273109) (lf 139100905906333) (lf 57731273269289) (lf 95667712540696)) (node (lf 2214797329) (lf 1044953874296258696) (lf 1135041811574325428) (lf 113261375242286)) (node (lf 1053937981860438178) (lf 981901281160872082) (lf 3244331) (lf 14630469718))) (node (node (lf 2885902347) (lf 31339772698647) (lf 139103322218709) (lf 3342701)) (node (lf 119309428007061) (lf 11806492702015303909408) (lf 129207784521898) (lf 10940022812)) (node (lf 1482915) (lf 1053962173263995074) (lf 14020102025498824769596) (lf 14630469686)) (node (lf 15906250925) (lf 9003002018649834406036) (lf 3522875) (lf 138553095848026))) (node (node (lf 113811198713999) (lf 33539064422427) (lf 1843297) (lf 3187075)) (node (lf 12550643867) (lf 1679561) (lf 132507057627309) (lf 11677319203)) (node (lf 88859811084653856798556166) (lf 5302214671) (lf 1056893) (lf 12483084346)) (node (lf 96768768688270) (lf 53332287332377) (lf 3162443) (lf 16913309820)))) (node (node (node (lf 1597587) (lf 797232803100295312) (lf 121510733373595) (lf 3318163)) (node (lf 10403094675) (lf 4094074909) (lf 893029) (lf 9664380944)) (node (lf 10403111055) (lf 1646665) (lf 63228563054643) (lf 15704342563)) (node (lf 32438747488267) (lf 6510157841) (lf 3162395) (lf 1597554))) (node (node (lf 11208417415) (lf 4094107701) (lf 53332555702301) (lf 3260777)) (node (lf 47832446984211) (lf 516155) (lf 16175145129) (lf 113259898847256)) (node (lf 1335331) (lf 58829979639883) (lf 1908921) (lf 11677769774)) (node (lf 3288703019) (lf 6241820755) (lf 3440943) (lf 835670))) (node (node (lf 24740957921293) (lf 11437260579666835849238) (lf 139103322218653) (lf 3482023)) (node (lf 972878684850667668) (lf 581699) (lf 62129722712109) (lf 13087506460)) (node (lf 1482925) (lf 761933) (lf 139104127525053) (lf 835638)) (node (lf 8707709976289488486540) (lf 52232641470487) (lf 3408193) (lf 128657893703776))) (node (node (lf 13892968591) (lf 11584834534455803985946) (lf 8657838169) (lf 3416479)) (node (lf 12550627475) (lf 1876173) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 3288670247) (lf 113813078204559) (lf 3162371) (lf 138550948364346)) (node (lf 3288719405) (lf 15101272277) (lf 3162451) (lf 16912449638)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 120960977617050) (lf 3514795)) (node (lf 14161207443) (lf 8389107741) (lf 1941733) (lf 9664512016)) (node (lf 1261710) (lf 860233) (lf 1666395090623021106) (lf 933923)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 3178789) (lf 123159127523406))) (node (node (lf 84122371432583) (lf 12416622771) (lf 123709890977997) (lf 3391851)) (node (lf 10268893331) (lf 4228341807) (lf 1630362445917470794) (lf 10201374744)) (node (lf 811043) (lf 99739700883462732043010058) (lf 2072701) (lf 131953073193006)) (node (lf 3288702989) (lf 7852499029) (lf 3408183) (lf 16912449622))) (node (node (lf 43433863553039) (lf 3825655849) (lf 9298154428528259072156) (lf 3473779)) (node (lf 1269787) (lf 1630403) (lf 110016824881924623227781164) (lf 123155772080156)) (node (lf 1368103) (lf 14832738507) (lf 139104060407996) (lf 16912449590)) (node (lf 25841409253391) (lf 12617996333166656897046) (lf 3547567) (lf 835685))) (node (node (lf 79724123619464) (lf 103366643826858) (lf 15101296856) (lf 3441023)) (node (lf 981886983818403986) (lf 47834058006599) (lf 7584194609) (lf 1597603)) (node (lf 7046897705) (lf 13893157006) (lf 3293443) (lf 1597526)) (node (lf 62125695688721) (lf 123709622395033) (lf 3424599) (lf 16107061360)))) (node (node (node (lf 4765048839) (lf 63225878470707) (lf 53332555817045) (lf 3359079)) (node (lf 7748434236364146507923) (lf 103916399599773) (lf 1612345848116068390) (lf 138548129792016)) (node (lf 53328528777241) (lf 13490512009) (lf 13724904574675183108148) (lf 11677384750)) (node (lf 129204361732267) (lf 63227757748243) (lf 3309861) (lf 128656685744206))) (node (node (lf 900812294652502150) (lf 12685058197) (lf 121510733455517) (lf 3539307)) (node (lf 31337759301653) (lf 4094042145) (lf 130307900137643) (lf 131951596797976)) (node (lf 1859747) (lf 129207314784459) (lf 68727329235005) (lf 548918)) (node (lf 12684992683) (lf 14832836821) (lf 3359035) (lf 14630568026))) (node (node (lf 9731956871) (lf 12416622745) (lf 6510338127) (lf 3309941)) (node (lf 50031738707979) (lf 11953940565911115726914) (lf 139104127639757) (lf 128653330300956)) (node (lf 30239724199943) (lf 15906480269) (lf 778303) (lf 119859250413626)) (node (lf 11142112669538808283150) (lf 53332287348821) (lf 3260741) (lf 16107044965))) (node (node (lf 96766755176584) (lf 102816283967642) (lf 1859683) (lf 83572547584016)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 16175169768) (lf 14630469667)) (node (lf 12416589993) (lf 6510207049) (lf 3449251) (lf 1597541)) (node (lf 7583703081) (lf 1794139) (lf 3211609) (lf 7583703081))))) (node (node (node (node (lf 1335431) (lf 132503030849681) (lf 12765570287955624935450) (lf 3490139)) (node (lf 5570256915) (lf 8389107771) (lf 125359560868002) (lf 102264245534736)) (node (lf 846763051944411276) (lf 113263121064130) (lf 64329148555347) (lf 1876131)) (node (lf 32438747504683) (lf 7584096333) (lf 3211535) (lf 16107044931))) (node (node (lf 10134610055) (lf 1482805) (lf 68725987057749) (lf 3539303)) (node (lf 1237015) (lf 851282596235411612) (lf 13282128667113555558440) (lf 10200989720)) (node (lf 53328528744465) (lf 1663051) (lf 2007273) (lf 11677646894)) (node (lf 1053944578930204834) (lf 116562394103954) (lf 3309867) (lf 15033172054))) (node (node (lf 5033385995) (lf 30239992635415) (lf 123709890928797) (lf 3285391)) (node (lf 119309428007049) (lf 11806492702015303843872) (lf 1941613) (lf 95667980976156)) (node (lf 1417385) (lf 1679437) (lf 14020102025498287898684) (lf 15033172022)) (node (lf 12684992653) (lf 48934106587207) (lf 3277117) (lf 15033213024))) (node (node (lf 11745222791) (lf 32439015923739) (lf 6510321753) (lf 3219847)) (node (lf 14698127515) (lf 1745097) (lf 139104127393965) (lf 11678277678)) (node (lf 95668787273890) (lf 43435743043599) (lf 8657969249) (lf 128655343566906)) (node (lf 96768768655502) (lf 53332287234073) (lf 3408207) (lf 15704342630)))) (node (node (node (lf 106663500726406) (lf 1080961229026328744) (lf 120410684874907) (lf 3375457)) (node (lf 14161191059) (lf 8389107765) (lf 958565) (lf 119856431841296)) (node (lf 10335993998) (lf 598087) (lf 1666395641519816786) (lf 15704809578)) (node (lf 58827831894059) (lf 7584096273) (lf 3244315) (lf 16913031292))) (node (node (lf 13355901063) (lf 3825639445) (lf 68725987057693) (lf 3309929)) (node (lf 47832446984199) (lf 516151) (lf 132506789159081) (lf 10201251864)) (node (lf 319523) (lf 50033081278475) (lf 16443580633) (lf 15369355310)) (node (lf 4094009387) (lf 7852433491) (lf 3457327) (lf 15704342614))) (node (node (lf 112710479126669) (lf 11437260579116744491030) (lf 139103053717661) (lf 3359091)) (node (lf 7969822186296669536392) (lf 614467) (lf 68726792478797) (lf 113260167282716)) (node (lf 1876141) (lf 893005) (lf 139104597410012) (lf 15704342582)) (node (lf 1433647) (lf 47834326425623) (lf 3473729) (lf 131956428636256))) (node (node (lf 927837190414786694) (lf 11584834533905444192282) (lf 6510288929) (lf 3359103)) (node (lf 14698111123) (lf 1876181) (lf 1974385) (lf 12483584058)) (node (lf 7046766631) (lf 13893189830) (lf 3187075) (lf 13825065027)) (node (lf 3288719401) (lf 123709622493337) (lf 3277139) (lf 131957099724906)))) (node (node (node (lf 4764852231) (lf 63225878454323) (lf 120960977551514) (lf 3162467)) (node (lf 12013756563) (lf 95509714816837451367415836) (lf 2007269) (lf 128652524994576)) (node (lf 1228942) (lf 7047159881) (lf 2007157) (lf 1335410)) (node (lf 90068884478223274941366282) (lf 63227623530515) (lf 3195173) (lf 13825253454))) (node (node (lf 110511187370119) (lf 12685058227) (lf 139103322218715) (lf 3441003)) (node (lf 10268893319) (lf 4228309039) (lf 1630362445917470762) (lf 15369175064)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 70926889558077) (lf 11677876270)) (node (lf 7315267629) (lf 14564368595) (lf 3424567) (lf 123159932829786))) (node (node (lf 43433863536651) (lf 3825655833) (lf 9298167940976408625308) (lf 3506547)) (node (lf 32437539397651) (lf 1663171) (lf 139104396091627) (lf 10469810204)) (node (lf 30239724216359) (lf 15906480331) (lf 1139544861982818492) (lf 13087752250)) (node (lf 11142112670088899674150) (lf 12617996333166656798742) (lf 3178821) (lf 1876070))) (node (node (lf 792713258540826760) (lf 103366643826842) (lf 1843420) (lf 3473791)) (node (lf 1286173) (lf 56630151028807) (lf 7584161841) (lf 13825761358)) (node (lf 11879653543) (lf 113813011087502) (lf 3326211) (lf 14631329882)) (node (lf 3288702993) (lf 15101272217) (lf 3473751) (lf 138554572243056)))) (node (node (node (lf 9597689991) (lf 63225610002451) (lf 53332555817037) (lf 3408231)) (node (lf 86321931657363) (lf 139100906021037) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 2214830097) (lf 15638143177) (lf 13724936101521842143284) (lf 102266258800686)) (node (lf 129205167038635) (lf 63228026183699) (lf 3326245) (lf 131955220676686))) (node (node (lf 1812062219) (lf 16443220149) (lf 139103053766861) (lf 3178861)) (node (lf 31337759301641) (lf 3825606689) (lf 129758144512202) (lf 10201481240)) (node (lf 10773348927599370633250) (lf 129207314800843) (lf 68726792364093) (lf 1597494)) (node (lf 11611234445) (lf 16443449557) (lf 3391803) (lf 128657491050586))) (node (node (lf 113809185431687) (lf 12416524441) (lf 6376087639) (lf 3342709)) (node (lf 10404224881745549475850) (lf 1646787) (lf 139104127639725) (lf 131951865233436)) (node (lf 56628540203047) (lf 1062970472097464460) (lf 210015311609918) (lf 123157785346106)) (node (lf 97318524510351) (lf 48934106603545) (lf 3293509) (lf 16108003440))) (node (node (lf 1204243) (lf 1548349) (lf 63229100089443) (lf 85771570872336)) (node (lf 86322065875085) (lf 56630151012359) (lf 132506990739632) (lf 14631067738)) (node (lf 11879653513) (lf 7583948873) (lf 3482023) (lf 1876163)) (node (lf 7583703057) (lf 51133398278171) (lf 3359067) (lf 7583703057))))) (node (node (node (node (lf 1597575) (lf 132503030833297) (lf 12765570287405265141786) (lf 3539291)) (node (lf 5570453523) (lf 68723570860085) (lf 827491) (lf 13087408144)) (node (lf 990878240020267148) (lf 109964519030918) (lf 64329148555315) (lf 835619)) (node (lf 58827026571307) (lf 6510190609) (lf 3375377) (lf 16107724912))) (node (node (lf 11208351879) (lf 3825639475) (lf 53332555767837) (lf 3211625)) (node (lf 47830433718291) (lf 1135011022429913260) (lf 13282160193960214593576) (lf 102264782405656)) (node (lf 6509830169) (lf 50033081294923) (lf 2007257) (lf 119858445107246)) (node (lf 1053944579064422562) (lf 1744981) (lf 3359023) (lf 827478))) (node (node (lf 5033517067) (lf 11437260579666835947558) (lf 139103322218701) (lf 3375473)) (node (lf 828746454143238280) (lf 11806492702015035408416) (lf 68727060930667) (lf 10469425180)) (node (lf 1482921) (lf 630859) (lf 139104664527069) (lf 827446)) (node (lf 15906349229) (lf 48934106587159) (lf 3350935) (lf 15369764960))) (node (node (lf 13892706439) (lf 11584834534455804051498) (lf 53332555800609) (lf 3375485)) (node (lf 102814874558611) (lf 1876169) (lf 8855504637150434525356) (lf 442403)) (node (lf 92370185240710) (lf 52232104501263) (lf 1056881) (lf 131953878499386)) (node (lf 96218677297294) (lf 12691760790363645214744) (lf 3457359) (lf 16107044966)))) (node (node (node (lf 1105927) (lf 1466419) (lf 120960977617098) (lf 3408225)) (node (lf 10403111059) (lf 4094009373) (lf 1876195) (lf 123154966773776)) (node (lf 10335993998) (lf 7047028807) (lf 1666395641519816754) (lf 16107044899)) (node (lf 58827026554891) (lf 1728595) (lf 3375389) (lf 13825130574))) (node (node (lf 13356032135) (lf 7852204085) (lf 105181121517887267174711324) (lf 3342697)) (node (lf 10256632912558071889926) (lf 516143) (lf 1925227) (lf 119856968712216)) (node (lf 352291) (lf 58829174300683) (lf 16443580601) (lf 11677777966)) (node (lf 7315234859) (lf 7852466261) (lf 3522863) (lf 16107044950))) (node (node (lf 112161730035853) (lf 1515577) (lf 139103053652125) (lf 3391859)) (node (lf 972878684850667656) (lf 680003) (lf 68726792478765) (lf 10469687324)) (node (lf 1876149) (lf 630797) (lf 139104597409980) (lf 16107044918)) (node (lf 26941189349415) (lf 52232641372183) (lf 3506497) (lf 15033319520))) (node (node (lf 2214731791) (lf 103916399583387) (lf 106390194929471084095537184) (lf 3383707)) (node (lf 14698373275) (lf 1026937276964864194) (lf 7584194665) (lf 1597475)) (node (lf 3825606697) (lf 113813011087502) (lf 3195139) (lf 13826023502)) (node (lf 3288719377) (lf 14564368537) (lf 3359063) (lf 15704408170)))) (node (node (node (lf 2617434119) (lf 63225475784723) (lf 120410617757850) (lf 3309923)) (node (lf 14161240211) (lf 103916399665309) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 10335993998) (lf 14564270279) (lf 68727329415253) (lf 16912449571)) (node (lf 90068884532266470469812234) (lf 63228026216531) (lf 3227941) (lf 15369617486))) (node (node (lf 110511187435657) (lf 16443154611) (lf 123709890977949) (lf 3457387)) (node (lf 83573018345606) (lf 4094107697) (lf 1630362445917274154) (lf 10201382936)) (node (lf 1400995) (lf 120410416455883) (lf 68727329366109) (lf 138550143057966)) (node (lf 7315365933) (lf 14832804051) (lf 3473719) (lf 14630559834))) (node (node (lf 43433863536647) (lf 3825639449) (lf 6510338139) (lf 3195253)) (node (lf 50031738724379) (lf 1728707) (lf 132507057873101) (lf 15369207836)) (node (lf 56628003282983) (lf 15906611405) (lf 1056863) (lf 113262180548666)) (node (lf 11142112670088899674126) (lf 12617996332616565440534) (lf 3195205) (lf 15704342629))) (node (node (lf 96766755192972) (lf 103366643761306) (lf 1843416) (lf 3506559)) (node (lf 85835946946058649289785356) (lf 56630687899719) (lf 13577380161132188991536) (lf 704547)) (node (lf 12416524455) (lf 6510207053) (lf 3350935) (lf 15033172035)) (node (lf 7583703085) (lf 14564270233) (lf 3490135) (lf 16912449650)))) (node (node (node (lf 10134560903) (lf 63225878437907) (lf 68725987057755) (lf 3424615)) (node (lf 99516339658901) (lf 139100906021021) (lf 1908841) (lf 10200834072)) (node (lf 53328528777233) (lf 14564270217) (lf 16980549845) (lf 11677491246)) (node (lf 129205167055019) (lf 102157552558725185994768402) (lf 3162407) (lf 13825359950))) (node (node (lf 2885804043) (lf 9002857885867424759956) (lf 121510733389981) (lf 3244397)) (node (lf 119307280507017) (lf 11806195463340117327904) (lf 129758144512170) (lf 138548666662936)) (node (lf 1384611) (lf 981897982156300482) (lf 14020102025498824900700) (lf 13825065014)) (node (lf 15906218155) (lf 16443482325) (lf 3473723) (lf 131956025983066))) (node (node (lf 11745239183) (lf 1531963) (lf 6376087631) (lf 3252619)) (node (lf 10404368996933625331722) (lf 1679555) (lf 139104396091597) (lf 10469916700)) (node (lf 56628003266567) (lf 1695823) (lf 8658067569) (lf 12483076154)) (node (lf 96768768688294) (lf 53332287348809) (lf 3342661) (lf 933989))) (node (node (lf 1812127763) (lf 4094124085) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 121506572230797) (lf 56630687883271) (lf 16175169712) (lf 15033172003)) (node (lf 15637815465) (lf 7584096335) (lf 3514795) (lf 835651)) (node (lf 97318524526737) (lf 50033349713947) (lf 3391835) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe60fe81f10d01 0x172230dc66f0c35 0x18c1b847fb8cde 0x17462c085d08ffb) (w 0x1c6a3ffc66f0b4d 0x1572400c2af055a 0x19b2401c5830cda 0x20162ae860d0cde)) (q (w 0x166a2ddc66f0b75 0x201e09e85dd0c16 0x15f4310480985b6 0x169a406c49d1017) (w 0xcf420745a78ff6 0xb5416c84bc901f 0x204e178836c9023 0x79a40ac33906e1))) (q (q (w 0x5740ea4817833e 0x206e0f882c69033 0x20763df84210db9 0xdd240fc6770ab9) (w 0x23c089482185e2 0x452412c1151047 0xab439c4827816a 0x11643d148298556)) (q (w 0x11743da482b88ae 0x75a415c82b0f4a 0xa14160482d831a 0x6ec0df854e905f) (w 0x20ce2dd85c89063 0x11d241ac4d509f5 0x135425e4837886a 0x20ee1f984769073)))) (q (q (q (w 0x1e3a41ec3f508ed 0x2106089883f80d6 0x32421c06b0225 0x1cfa422c7730df2) (w 0x32423c71b00d6 0x32374c73d0dd2 0xb12424c7190f1a 0x184c308484b8556)) (q (w 0x179e32585e68c23 0x17a2426c3f50a61 0x15ec2da45e98c26 0x16d633785fc8af7) (w 0x15fc2e0484f8c1a 0x16f633585bc8aff 0x1d722bfc57f0c09 0x158c3e845c18ad2))) (q (q (w 0x214e2b487b490a3 0x1bf63ba86fd0019 0x215638087790019 0x1bb63aa86ed0019) (w 0x19cc2ae485781c2 0x216622384748ce7 0x11dc1f983ed05de 0x111c22182ee90b7)) (q (w 0x1c9c035879090bb 0x117c23087a290bf 0x1ea43b9885a90c3 0x16b2432c45d10c7) (w 0x17340ec88678afa 0x215422c88448b9b 0x116c23087a490d3 0x1e4c035872890d7))))) (q (q (q (q (w 0x1e3c035872490db 0x1d0a436c86d08b2 0x1ee2437c74108ba 0x32438c7a908ba) (w 0x3b400647058e0a 0x1dcc37c87a310e7 0x103a43ac45f08c2 0x16c243bc2d505ae)) (q (w 0x92c2e485b18cde 0x124c24a854c90f3 0x17ce33085f290f7 0x19d22f7c66f0bdd) (w 0x16b62ae85ad0c96 0x16042d7487d83b2 0x21fe21e82ee8b5f 0x45a440c66b0cd1))) (q (q (w 0x1be40a8488380d6 0x175416d48858f52 0x1f8c38c8150910f 0x4f42bb859c8e33) (w 0xb6c11688068aef 0x16760498412845b 0x3ac403c0b30221 0x222e07781169113)) (q (w 0x223607780eb0df9 0x223e15782ad108d 0x1d12448c0eb0019 0x16f42d94893855a) (w 0x225e0768110912b 0x17c42ffc66b0bfd 0x226e42e84749133 0x11d244ec80b0be9)))) (q (q (q (w 0x227e035837106a6 0xbba450c2d3060d 0x11d41b682d506a6 0x22961cb87ba9147) (w 0x229e14282830dc1 0x157416287fb0cd9 0x1b623fdc2930cdb 0x1da2454c7630506)) (q (w 0x1cda455c6df0506 0x32456c6c50526 0x32457c6e50e42 0x1f2a37ac76f0dea) (w 0x184c33b48b188fa 0x22ce18e85008cef 0x1ed2324c57d0c91 0x22d636987d10846))) (q (q (w 0x9aa318c66f0c61 0x1d7245bc289031a 0x22e6107821b04ea 0x194245dc1ef058d) (w 0x19bc32648bd8cc2 0x19be26284fe8c9b 0x82a45fc4c509f9 0xb541b648c182f6)) (q (w 0x24408848c385a6 0x1d0c0ae87ba918b 0x23260758110918f 0x13a2465c4ff0fe5) (w 0xb41b948cd8926 0x8cc11c8274919f 0x234e052811491a3 0x2356161883304d1)))))) (q (q (q (q (q (w 0x188428983c90939 0x16dc2bc857d0c9e 0x6ec0d143c98b66 0x3bc2bec27504f6) (w 0x15f2310c7011056 0x15aa380c0671122 0x42c988918cc6 0x61c0c788d7827a)) (q (w 0x1d5c030868491b3 0x2376335864e91b7 0x83c10d86210eb9 0x1d6403587008c43) (w 0x116c37c87730f1e 0x11643a0445b88b2 0x21b40e686208e03 0x18863e7874510d6))) (q (q (w 0x1876327866b0c39 0xf2c1e78513093a 0xf2c1e4824c8797 0xf2e01281108793) (w 0x21e7c4ab0a01 0x44a2b5c56d0ad6 0xbc1b9456d81ca 0x3b42ce81168c9f)) (q (w 0x237e0dc81a48b3b 0x16a2470c02b0229 0x193c0f348e38cd6 0x79c46f81e48c9f) (w 0x4d409b81e691bf 0x59246fc8df11cb 0x3bc2094165826a 0x156c10d826c91cf)))) (q (q (q (w 0x23ae0ae81da91d3 0x1ab22c0c5810b85 0x29408845c384aa 0x23be049811091db) (w 0xdc2478c06b06e1 0x57424e48f380ce 0x4ec247848491eb 0x23e619e837091ef)) (q (w 0x1e3a47dc8ef082d 0xcf447ec79308b2 0x1e7247fc86b1056 0x135425f4901871a) (w 0x241628a850e9207 0x2352483c5150a99 0x23562ad85570506 0x242628a827d0aa1))) (q (q (w 0x2352485c4d50a99 0x1c043a248d58436 0x24361c6868a8e03 0x103c43fc43910fd) (w 0x23f643588fc921f 0x21a2475c55b11d5 0xdd447e4911805a 0x44c08a80ed1222)) (q (w 0x23ea489c82b11fe 0x19c43488fb81da 0x244c41588ff11fa 0x1434262890690d3) (w 0x244e325863691ff 0x245625c85bf8b7e 0x245e2a9823d0a99 0x24660dd81c103c5))))) (q (q (q (q (w 0x59a48dc17503c5 0x78c0f381750056 0x247e10d8268923b 0x16fe25b85bf04d5) (w 0x16cc490c66b0c65 0x24961b888fc9247 0x20ac2ce89110229 0x44a488c8fd06e6)) (q (w 0x20ac49289110816 0x249623e84b89223 0x249e3d5847d0f61 0x12cc32886610c69) (w 0x160413346518a1a 0x3447d882a9253 0x1dcc47e86f900ce 0x238c31948fb9222))) (q (q (w 0x634462845a91c7 0x1eb43d2886b10da 0x19c00680ed10d2 0x1dcc48888fd0df2) (w 0x249c3d6445b9056 0x23ac3a046f990d2 0x12e431985790b52 0x23ec192845b0df2)) (q (w 0x21a43d680510f56 0x116e488886b10da 0x9ea2bcc0ed100d 0x1314259463381de) (w 0x20ae1c687f28df3 0x105a435c1e90a01 0x442475c2d505ae 0x198c2f548fb81a6)))) (q (q (q (w 0xf2247ec5d50bd7 0x57431087cf08fa 0x1184488886d0ab6 0x21a422d84590f96) (w 0x188624f84968793 0x1c022f1c6630bc5 0x116c22c87c90792 0x116621a84708793)) (q (w 0x116e033806b115d 0x15f2380c067104d 0x1a5a2bec27b026e 0x7c4413c73303de) (w 0x1fe44134869839a 0x209e26385448ff3 0x21b61da83b708e1 0x187a488c40d022d))) (q (q (w 0x10cc177461f8cc2 0x24ae1dd82ee8cc3 0xbba496c3f105dd 0x10c4330492f862e) (w 0x225644a82488863 0xf2247fc8ff0965 0x244c25b493188ee 0xdd603583749267)) (q (w 0x24d637e845d1089 0x1a8635486a10019 0x156c474821b1129 0x160c3338544912b) (w 0x444885d48b07 0x4fc00645d585b6 0x1a341c187be827f 0x1e4422e878e9123))))))) (q (q (q (q (q (q (w 0x23c08a48e990c2 0x1ea42308796926f 0x24ee1f884769273 0x1dba49ec3bd0a99) (w 0x1b3a49fc77308c2 0x1eea4a0c7a301ae 0x1efa4a1c7ab08ba 0x2da4a2c7af08ba)) (q (w 0xcf41b649478126 0x105c1a984129293 0x2016402846e9297 0x10044a6c5ff0ce1) (w 0x158420f894f8aba 0xcb42ea495188ae 0x71c2a64953864e 0x255e1a0840e92ab))) (q (q (w 0x25662b182930585 0x144a274c35709d1 0x17f2132c4b904ca 0x12ca2c1c4010b06) (w 0xc6c01d45fd898e 0xfb4177431b8046 0xfac49643ed87e6 0x18dc325860287e7)) (q (w 0x192e25c84010c6f 0x24b611b823d04e5 0x1ec03b801d0075 0x257620f840492b7) (w 0x11ba48dc91b03cd 0x12f2427c403109e 0x1cca4afc33909b6 0xdec16d496186fe)))) (q (q (q (w 0x19dc2fb49638bbe 0x19c42ae46778aba 0x259621688048ce3 0x1cdc4b3c29f0d89) (w 0x19c24b4c41f0842 0x19a629f86690cd6 0xb6a335c41f1009 0x184c2fb45df8bbe)) (q (w 0x25b62c0867892d7 0x11da4b7c55d04da 0x174c2dc497187b2 0x157412486790b73) (w 0x1c8437288728ba7 0x21ce09388048dcb 0x4524b9c28904d1 0x9cc38e4975805a))) (q (q (w 0x25e6030868092ef 0xc1e1b688f3060d 0x25de13e828512ed 0x13022ecc5d905b5) (w 0xc1a4bdc183064a 0x10cc207497d8672 0x177416d497f8676 0x19d633a855c8bbb)) (q (w 0x125c24e816d094d 0x25e609489789303 0x13ea47ec8fd05b5 0x18124c1c497093e) (w 0x25b42ae46058c26 0x13ec311862092db 0x12f22fbc5f70c26 0x25b41344621867e))))) (q (q (q (q (w 0x25b606984028c47 0x25362ae894d0805 0x261623a83bb08ed 0xb1a4c3c49f09f9) (w 0xb6447b498984aa 0xe8e16b83a291ef 0xc22291c4950a45 0xb4c182430985a6)) (q (w 0x88e09c8222860b 0x6920d0c1370341 0x4dc0d141a5826e 0xcfe16a833e8347) (w 0x59a1d2c2d70749 0x4dc0d34167826a 0xd0e16a8342834f 0xd02273c49309cd))) (q (q (w 0x124c275434185aa 0x121609d848489d7 0xcd20cac12f0329 0xb341994335859a) (w 0x65e09781968667 0x129a252c4890949 0x123428e44a78912 0x146e246851a8a3b)) (q (w 0x1342269c48b09a5 0xb3c1cf44d18916 0x64e0978192873f 0xc020b1c12d02c5) (w 0x4cc24043018596 0x11fe099847e8903 0x2572241c1330905 0xaac417495d88ae)))) (q (q (q (w 0x2396472891c905f 0x254a46cc12f11b1 0x115c335491d859a 0x213e22b884e8cd7) (w 0x1fea451c2e31145 0x15cc00047fb8ac6 0x15d62ba80008ae7 0x22b7c56f0001)) (q (w 0x164c09e40018ae2 0x164e2ca813c8ae3 0x4f22cac5970279 0x166c09e45978b32) (w 0x16662eb82da827b 0x157216dc5db05b5 0x184c2c8455d8cf2 0x166e33186148b23))) (q (q (w 0x162a2c4c6630b11 0x198c2cf458b8cc6 0x168633185a08b3f 0x15ba2ebc6650cad) (w 0x19942c9456f8cca 0x166633285988b27 0x22edc65f0c51 0x197c2ca40018cbe)) (q (w 0x176632f85d88b2b 0x165a309c6450c55 0x191416d45978c8a 0x15ce305857285b7) (w 0x15d22eec60b0bb9 0x4d400645758b8e 0x50e0a1800c826b 0x3209dc13b0019)))))) (q (q (q (q (q (w 0x4dc006412b8256 0x4e609c800c826f 0x320a0c1410019 0x1c0c00645c78de2) (w 0x1856384800c8c17 0x32314c7150019 0x1b0c006462b8e22 0x195e386800c8c8b)) (q (w 0x542006c67f0019 0x240a84005800a 0x54637981508013 0x11fa240c2d10901) (w 0xb44241447f85a2 0x120624384808907 0x120a23fc48708fd 0x1df43824483890e))) (q (q (w 0x121616c84848cbf 0x4aa09dc2d90275 0xb242e3412b8dde 0x182e3bd860a8b8f) (w 0x18520a8c77d02a1 0x1e2c31446158f02 0x18ae3c3862a8c53 0x195a322c6cb0c89)) (q (w 0x1a1c00646578f06 0x198e2b1882e801b 0x19aa159c2b3116d 0xbac45146658ac2) (w 0x19e644e84968cd7 0x4e233fc6170905 0x112423a46c3800a 0x1bce20c84748de3)))) (q (q (q (w 0x253a381c2830585 0xd5c27f47058656 0x1c3604b857c8e13 0xc1a388c8030b91) (w 0x26141774715866e 0x11d23bec7210e5a 0x34c089482f8866 0x228e1a1836c913b)) (q (w 0x13ec28081c31199 0x17f44898674916f 0x139a466c7310e66 0x15da4a7c551038e) (w 0xbcc2ea49538522 0x1c44163498b85f6 0x2400288ae931b 0x264600180f2931f))) (q (q (w 0xcca4c9c1891011 0x17441614995808e 0x266605283d6932f 0x22040f4866f0a89) (w 0x266e45686710ff6 0x15424cec343060d 0x6fc27543b98772 0xf4a4cfc4bd0986)) (q (w 0x9c09a49a18152 0xbce179891c9347 0x18b24d2c5150a19 0x15d431749a78bba) (w 0x13442ee86409353 0x26b648985f49357 0xbe423e83d10966 0x4524d7c3970656))))) (q (q (q (q (w 0x23cc45749b180b6 0x34c47649b3881a 0x253e4a7854c936b 0x147c2a649b78a3e) (w 0x267e19e899e9373 0x12f211ec23d0aa5 0x1cb44c749bb86a6 0x10644b48552931f)) (q (w 0xf441b0840092d3 0x19cc33885f30bfe 0x113c17749bd872e 0x144087444d889a) (w 0x13fc0e08552937f 0x270e2bb86429383 0x101a49ec3bb1279 0x49c161426584ca))) (q (q (w 0x150c0db84d0938b 0x18fc26841b78a7e 0x271e18c84fa89a3 0x104a4e4c3550681) (w 0x24c45749cb81ca 0x44c209811100b6 0x1764304842e939b 0x1434043839e885f)) (q (w 0xcec25e40878a1e 0x176c31f439f89ae 0x18262bb862e8bb7 0x6de2ee8641036d) (w 0x22ba320c8fd010d 0xa740d148fd8166 0x8d411149cf84f6 0x20d24e8c27b04ee)))) (q (q (q (w 0x172416349d3863a 0x105404b83a493ab 0x10cc19d897f13af 0x1c44425497f85d2) (w 0xbe41e849d9850a 0x1c3604c870c93b7 0xbe41ea49dd874a 0x22fe24f88be93bf)) (q (w 0x25c4f0c3410829 0x18824f1c957074a 0x277a310c4d511ee 0xe3c4e549df814a) (w 0x10b41e886c51397 0xbe433988050be6 0x4441c7899893cb 0x86c4b949998826))) (q (q (w 0x3bc072871d0d8a 0x16f438d899901a6 0xbe433986710be6 0x266639b87350e5e) (w 0x1b924f3c24f0585 0x294088811500b6 0x18b44c0850507ae 0xe042ee81b70d02)) (q (w 0x22041ed83df06ee 0x19c440285f30c3e 0x13b439782f90ce6 0x2584257871f0e56) (w 0x10fc21d82ee93d3 0x29423683d48877 0x48436280e50222 0x1cbc17c86730be6)))))))) (q (q (q (q (q (q (q (w 0x1cd439b841913d2 0x6524ccc7291332 0x1c920cac5950b46 0x7a416249999332) (w 0x154c13e84ff13d3 0x15742e8896109aa 0x4844b381a093d7 0x13542a984bf0376)) (q (w 0x25864f588f712c2 0x1ccc4b3c4a91069 0x26644b0887f06fe 0x1c9c394872d0e42) (w 0x266629b84b292c3 0x17ac20a8087064a 0x1b1444389e501ca 0x1cac216842508ca))) (q (q (w 0x22f423e87270e3e 0xdec33889210ce6 0x3944e645eb86ee 0x1b144cd8736939b) (w 0xe0434085eb139a 0x14322f5c7370e4e 0x10541c783251332 0x10b436280e50826)) (q (w 0xdfc2f587329337 0x1c922f5c7310e5e 0x18b44c089e585f2 0x1c7c39584250bba) (w 0x27ae1bb837f06f6 0x2cc39283e10d45 0x4440898025115e 0x187c39b89eb100a)))) (q (q (q (w 0x17ac39a49eb8ce6 0x1b122f5c9610e52 0xe043408121139a 0x17ae39487270bd6) (w 0x255c4f6c4df0a99 0x144c287838f0a2a 0xe3c19288fe93df 0x1c6a47fc413082a)) (q (w 0x3bc38e89f18436 0x22f449089ef11fe 0x1cbc23e86730ce2 0xd7c390837f0e66) (w 0x17ac39387350e62 0x25ca2f5c9610e52 0x39438e86c513e2 0x1cdc4f580d301de))) (q (q (w 0x4424b9c6710b7a 0x1b14072872513be 0x25cc4efc46d0242 0x1cbc23e86730be6) (w 0x93c16349738e62 0x151c0f4853113d7 0x1ccc25484fb0a02 0x1064402837f07b2)) (q (w 0x17cc4ef855d0ba2 0x25cc43f872f0ce6 0x1cb439089610bd6 0x17ae39387290e6a) (w 0xbba4b0c4d709f5 0xfbc17749738952 0x275c20749df87ee 0x27be14282c293af))))) (q (q (q (q (w 0x21a4f8c2851095 0x260417c83611332 0x148414c85509333 0x9dc04a822293e7) (w 0x11dc2f549f584e6 0x15c42d0819293ef 0x19cc45e850c93f3 0x27f641783f293f7)) (q (w 0x27dc39387210e5a 0x23b41eb45eb8bd6 0x100c069872f05f2 0xe5c40f896b0c0a) (w 0x1cdc39a85eb083e 0x14024fbc7250e52 0x13644c789ff82f6 0xa8c2a94a0189f6))) (q (q (w 0x11941e84a0389ba 0x1ca4392839705f2 0x1cd42f5881f12d6 0x127c41a4a058e5e) (w 0x5c1bf849b0e66 0xf7c1ed807f123a 0x26f4201840107ae 0x1b8c395839705f2)) (q (w 0x187c40f860512d6 0x1c9439a85eb0ce6 0x1ca44fb872f140a 0x27de20c8470937b) (w 0x281617282e90ef9 0x11c4088841912d9 0x25ac30283d7014a 0xe5c39782f9103e)))) (q (q (q (w 0x1c944de87350bd6 0x6441ce857492db 0x25a42ef871d04ca 0x1c7c395841d0836) (w 0x12cc26284b90dc6 0x13144f2898284cb 0x233430f89210966 0x1cbc23e86730ce2)) (q (w 0x1cc419587350e6e 0x134a4c1c5eb12da 0x13bc0d789810bb6 0x12cc25c8313069a) (w 0x19c430f8921092e 0x1cbc23e89e50ce6 0x1cc419589830a66 0x1cd42f5872b12da))) (q (q (w 0x108450186c48bb7 0xe5c4ed496d8832 0x207c4b587251307 0x1cd42f583d90e5e) (w 0x19dc4c145db8bb6 0x26f610385028bd7 0x276e1ab8355081d 0x204a4f2c4e10a9d)) (q (w 0x25441e88a03864a 0x1840894a07872e 0xf4450184009413 0x100a501c5ef0b6a) (w 0x25ac30283d3136a 0x207c4b58a069417 0x283626b82ee940f 0x1a04507c0e51411)))))) (q (q (q (q (q (w 0x49608d81250d8a 0xf642ed8a070e45 0x1c541774a078e4a 0x49435183f707de) (w 0x1c8c3968721100a 0xc1a508c3d90bb6 0x203a509c36d062e 0x28443934a15876a)) (q (w 0x1cd43948737140e 0xe5c505881e940f 0xf6439a87251417 0x285e19b89d69423) (w 0xfdc1f7887f05de 0x1c8c092880487df 0xfbc35183d90bb6 0x1cb43908a110e4e))) (q (q (w 0x281c39485db0e46 0xe3c3728416824b 0xfde0df81a087df 0xcd2372c05d115d) (w 0xd1c19ac8870bc6 0x144c114851c940f 0x1145034a118a1a 0x100420183df07b6)) (q (w 0x2682501c5b51406 0x14441049a187c2 0x26de4db82ee9043 0xbba503c2e9142d) (w 0xb1a4dcc87f1372 0x93c40185c909ea 0x1141c28334942f 0xf7c1ed84010806)))) (q (q (q (w 0x1ccc3388a0b0bfe 0xe5c2ed871f0e56 0x93c28a85309433 0x172433382c70a7e) (w 0x131428081e91406 0x1c8418384bd0952 0x176c391871f0e56 0xb12501c4af0e4a)) (q (w 0x13fc0db81e90a72 0x6de27684c5069a 0x228401680230199 0x263c110845a9437) (w 0x1c7425d84d912ee 0x8843724977850a 0x6744c7820b047e 0xdcc4bb84bf09fe))) (q (q (w 0x12ac17780a11436 0x1c8429585250952 0x9f419c872d090a 0x2802050c2850e3a) (w 0x28428a853104b6 0x6dc2c1853f115a 0x11bc35183df07b6 0x17cc30786671342)) (q (w 0x18042ff85b50ba2 0x280c19284010c0e 0x176c391871f0e56 0xe5c38d872d090a) (w 0x1cdc39284af1432 0x1c0447e81148143 0x6de09389790d46 0x153c0d08299131d))))) (q (q (q (q (w 0x12fc29284ab1062 0x6dc05084d5106a 0x12142ed87231432 0x28625787250e5a) (w 0x15ac17f80ad07ad 0x8741948331110e 0xf7c1ed85130802 0x282c2f988bd0bfe)) (q (w 0x1cc423e86730ce2 0x1c7c39583970142 0x1c9438d872f0dc6 0x280429185308143) (w 0x152c4cf8455052e 0x3c420b809904ea 0xc6445789d70342 0xdb447982e305ca))) (q (q (w 0x12f40df8721060e 0x176c391833d0986 0x284393872d090a 0x6de3948735024a) (w 0x285c1f789a50a61 0x1c8c4798673117a 0x1964508423f8bb6 0xf6c24b82db078a)) (q (w 0x125a194c46f09de 0xbc418c8979047e 0x1c84183836d06e2 0x187c39785db0e46) (w 0x11044e6423f8ce6 0x4a409086810d8a 0x13244dc830b0652 0x23342598737098a)))) (q (q (q (w 0x1ccc11f8325066e 0x1c7c395872d0e42 0x11f439285db0e46 0x248433988bd0c3e) (w 0x1cbc401860d0ce2 0x27aa11fc7350e62 0x7a436285310242 0x140445b84410a8e)) (q (w 0xb9425489c713ae 0x1c84183836d05c6 0x1464109850e8653 0x1cdc26685dd027a) (w 0x26e40ac82f7074e 0x12a424c849705de 0x13140d784fb093e 0xc9419b84b30972))) (q (q (w 0x1cb4390823f0652 0x1c8c371871f0e56 0x187c23e87250bb6 0x19c44908673117a) (w 0x1cc4397855d0ba2 0x28439381b70e6a 0x1cd439481250e36 0x4961dd8a148143)) (q (w 0x10540d7c0971365 0x15da0dbc33d101e 0x125a11fc1f703f6 0x146a194c4ef05e2) (w 0xdca1f7c5dd0cb6 0xd4c495445580a2 0x8c41d783ee890b 0x13ea266c5450a7e))))))) (q (q (q (q (q (q (w 0x12a445b452386aa 0xb8c4be452b85de 0x274c49e82ee8a7f 0x148c45b458389aa) (w 0x181e26a84fe8b6b 0xcdc24b849f116d 0x183e1b9837105e2 0x6da351c313092d)) (q (w 0x176c39180a10832 0x1b961d08412836f 0x266a456c1910971 0x11f4338892111ba) (w 0x39420a833d0e62 0x1c9c20c842d0d8a 0x1c8c39480a1083e 0x1cdc39a872f0bb6))) (q (q (w 0x22de03083728d8b 0x25a4466c1a1097d 0x22da47ec4d512da 0xf44340892b85e2) (w 0x1ccc40f896b071a 0x176c39188f711fa 0xe5c39480a10d8a 0x1a0639387350e4a)) (q (w 0x177c13283310ae9 0x144c00c82f70102 0x248446e83d307a2 0x207c338896b0c0a) (w 0x1a04398872f08fa 0x1b14371871f0e56 0x1ca4050841b083a 0x1c9c39a8725072e)))) (q (q (q (w 0x996050872908ca 0x3b422d41b7836e 0x13bc27d873288b7 0x13141788497093e) (w 0x187c22d84b306e6 0x11f433886731242 0x104c40783250e62 0x1c8c0508419081e)) (q (w 0x1cd439782650bb6 0x23740d788fe88b7 0x1cc423e86711242 0x28420c845b036e) (w 0x176c39182650d8a 0xdca050c7350e5e 0xe5c1e941af8606 0x996070810e836f))) (q (q (w 0x28222dc39707a1 0xfcc23b44ef88ea 0x13bc362c4490d03 0x13be390872d0142) (w 0x1b8e200889907ad 0xbc4392867708b5 0x11d41ec84530cd6 0x1c8c0508a0508ee)) (q (w 0x13be27787270bb6 0xfca2bfc57f04d5 0x1c8439680a10866 0x11dc050847509de) (w 0x2a412544ef8142 0x19ae22984748bb7 0x1cb444d84ef0e69 0x2841f880a10e42))))) (q (q (q (q (w 0x19de1f8889a89df 0xb8c18b89d31145 0x28427784768e47 0x13be2b487288143) (w 0x1c9e39b85630141 0x1c8433bc67708ed 0x1c9c05084ef0e5a 0x13be2c0826a8143)) (q (w 0x1c86177835709f5 0x1c9e17783b512ad 0x13ea395c0990749 0x1cb626f854d0a5a) (w 0x452397c1c30a9d 0x35c201473180c2 0x1cde1c0873e8e67 0x203e2b885a1032d))) (q (q (w 0x1cfa44dc38d0d05 0xec411648fd86fe 0x3e40b781b3069e 0x38437440f981f6) (w 0x6ce1bf874e81f7 0x17c116c3810d05 0x9ea1a7c71b108e 0x1c4433143b1833e)) (q (w 0x25a614485448e23 0x1d3a4b6c8fd0e9d 0x1d0244dc7451136 0x25de05986a507c2) (w 0xdfc34182050e9d 0x7b42b849798702 0x1114177497d83d6 0xd3426944458892)))) (q (q (q (w 0x9fc12b82c2931f 0x7ac0f6813c9337 0x269607784169343 0x26ce13b823504f5) (w 0x1ba24e6c8e51115 0x274e00287490012 0x45a4f5c19f04ed 0x79a500c0ed0166)) (q (w 0x1542501c91b02ce 0x11d43a24a05846a 0x19861dd86609417 0x285620a8097081d) (w 0xfca50bc1a503bd 0x38c089496192c2 0x286e03583729433 0xd0250ec0ef0221))) (q (q (w 0x9ec4a58417033e 0x19437480910126 0x287408980ef00d6 0x2876400882901de) (w 0x11f44c189ad0971 0xcac1ec87510e96 0x1d3450d873f135b 0xb40f38183033e)) (q (w 0x44c04786e90056 0x1d0c40088290ab6 0x1d3250fca1d0e82 0x9ec0c1819f135a) (w 0x194374810b0122 0x20a42ad8a1f108e 0x28743a18801055e 0x2324374410b8e82)))))) (q (q (q (q (q (w 0x42c400882900ca 0x101c44c83d09053 0x42c41481149193 0x20a607586e88217) (w 0x130c25f8355067d 0x1ac3278a02935b 0x274e3a489d28c9f 0xdc41b98353125d)) (q (w 0x604190895a925f 0x5e40b3432180f6 0x256e0d1827282f3 0x25613b809504e5) (w 0x1d2a50ec1c109fd 0x117c1b4874105f2 0x1d3402888470656 0x287e0a981e6908f))) (q (q (w 0x4e2510c87f0825 0x75a511c091004a 0x17f43e84a258b5e 0x28a611a82a8944f) (w 0x4e243cc879058d 0x5140d24a2b8122 0x28b646f8a0302ce 0x235a517c3830d1d)) (q (w 0x4d40f34a31835a 0xb541ba4a33826e 0x95443c437585a6 0x28d609386ae90f3) (w 0x28de141811d1095 0xfde26183f70979 0xdba51cc8e3096d 0x144a51dc2d305aa)))) (q (q (q (w 0x55c46b4a3d871e 0x86c2884a3f82be 0x16862d085709483 0x1442521c49f0931) (w 0x16bc0ea4a4591ba 0x292610d8246948f 0x7524c4c1f11311 0x121c46b45a78b4e)) (q (w 0x86c1334a4b85a2 0x124c27d87dc949b 0x16c41234a4f8922 0x71c2754a518b92) (w 0x3360be80cc94a7 0x29560f782850589 0x295e0768093022d 0x296607284410829))) (q (q (w 0xe924e7c9cf04e9 0x5743e44a5b876e 0x10e41dc8a2094bb 0x99a1dcc8eb05ca) (w 0xa1e1588211050e 0x156c2ab80a910f1 0x2d437e42b18246 0x1bc41f64a5f8166)) (q (w 0x24c63ba83c91262 0x1ffc0ec80510229 0x47414982c50b92 0x1f0c52f89310da2) (w 0x155c15886af10b6 0x1dd443883c90ab6 0x297c08a42b188ba 0x233c37e455780c2))))) (q (q (q (q (w 0x23a4498c113011e 0xac434680610e62 0xc6a158c45d11d2 0x140403c83730302) (w 0x1a344a280610aae 0xac40f481ef03e2 0x4420c0c45d11d2 0x13942a9408b8116)) (q (w 0x6040ae89428563 0x11d41e4418190de 0x13fc4598a0c8637 0x155e1a9834289cb) (w 0x2282398c47d0f79 0xc5c45043198632 0x217c498811490df 0x23a40c0886108ba))) (q (q (w 0x12402588d68303 0x12e23e850e8093 0x130a42fc4a909f5 0x76a430c4bf06aa) (w 0x57443e45ad8b5a 0x235e52e874490fb 0x1e92498c2930da5 0x38c088494386fe)) (q (w 0x28361bf87e6928b 0x12fa52ec42d08dd 0x159c3fa4a6189b2 0x1f9c17c836894c7) (w 0xdfc3c74a658f3a 0x12fc529827694cf 0x24a42ae4a5390c2 0x1692534c2851253)))) (q (q (q (w 0x18a2535c1930ae6 0x452536c7e1000a 0x29c605a8a6f80ca 0x77a539c37f0c55) (w 0x1a124d1c1e31346 0x1bd253ac7570702 0x154c3a94a778706 0x1d5a53cc4190846)) (q (w 0x2544d14a7b86fe 0xe8a53ec1991347 0x45a1d1c409076e 0x50a204c0b301d6) (w 0x8e41394a7f80ca 0x5ec0bb81de9503 0x66c26e84be82ef 0x2a0e03281168337))) (q (q (w 0x24660cc891904ed 0x2a1605a80b30dd1 0x2402119c2331501 0x108437049018702) (w 0x3ac42a4a81883e 0xe0c3154a878eba 0x2a2e1bf86cc9513 0x2a363c8837f0f7d)) (q (w 0x32547c4d509f9 0x1a5a548c06500be 0x252c1a04a9386fe 0xab43a6494b882e) (w 0x19415686e8952b 0x2a661c08892952f 0x45a54dc0ef04ed 0xe043464a9d9456))))))))) (q (q (q (q (q (q (q (q (w 0xad43a24a9f8f22 0xdfc3554aa18e52 0x1b4421687c29547 0xad43924a819502) (w 0x288c13a4aa58e82 0x11f43a54a238226 0x2aa623b8744954f 0x139a555c0530d05)) (q (w 0x88413844e786ae 0x2ab6515811084e3 0x44a557c0eb0225 0x26b2558c801152e) (w 0xab44e94ab3833e 0x2ade15686c6956b 0x1cfc4bc84771125 0xb41b981e50216))) (q (q (w 0x200441481150056 0x2ac44008a97055a 0x25e601588168217 0x28be3c98a2f0f99) (w 0x1a2254bc3810f99 0x240651789011526 0x1d4a517c2ad0e85 0xab43414a93855a)) (q (w 0x2abe557810a9563 0x524362c6c508e9 0xa6c14b8ab51532 0x42c075800b04ea) (w 0x2abc02f8ab1111e 0x23bc4a5429b9002 0x2ae615687509533 0x5241c086771125)))) (q (q (q (w 0x9d414e8299156a 0x223c08580eb0016 0x2004557805f1562 0x150c2828ab89563) (w 0x248444084010972 0x14162ad85590bfe 0x14142f282ad108d 0x2a64517832b0846)) (q (w 0x9f40c1819f152a 0x3ac0e6827504f6 0x2abc447806b0216 0x2a4c14d8ab71002) (w 0x42c07588c51562 0xa6e54088b48217 0x1542282c3810f35 0xb02273c54f09ce))) (q (q (w 0xac0f2455b94a2 0x5ec27e45e5804a 0x22d617c8980908f 0x23160a281a502ed) (w 0x8f626a823d1215 0x153a517c4a90a05 0x144a528c5210532 0x68c1194a81917a)) (q (w 0x2a561e289809527 0x153a557c2030a01 0xcac2024ab189aa 0x2aee0748412956f) (w 0x16ec0eb803d04d5 0x12d23ffc18d0ffe 0x15a44284abd831a 0x15a412a898c90a3))))) (q (q (q (q (w 0x203433a498d824e 0xe5c371480d88fa 0x125c30e8512957f 0x1aac1f0878e8c3b) (w 0x1f2c1f086b89583 0x1af41f087ce9587 0x2b1e1f68476958b 0xb8c564c34306e1)) (q (w 0x4d41ba86f49597 0x2b365158274826b 0x11d2567c2ad0e81 0x11245634ad1886e) (w 0x25e04b83a295a7 0x59a1d1c49309d1 0xb5424244e9805e 0x219643283c8890b))) (q (q (w 0x1b0a4f8c56313e1 0x157c41346c38012 0x6de22e81b6904f 0x260a4d8c0b51361) (w 0xaac4cd498388be 0x292e0998a4a9337 0x255a4e2c5691389 0x12341f7495790ee)) (q (w 0xcd6166833487df 0x29522f5c45f0bd5 0xeec4974a55855e 0x29ae0978a6a925f) (w 0xee24c4c2ad1311 0x3b454c43b985da 0x1c5617187149533 0x2322310c2dd0c41)))) (q (q (q (w 0x117437148c988ba 0x276615589d88dc7 0x29a243cc2ad10f1 0x4b451f4a698556) (w 0x2636156898c947f 0x21ca43bc87713c5 0xcfc25e48738ad2 0x1b0e0a886c293c7)) (q (w 0x295222dc45d08b5 0x159c4c44a558ac6 0x1c1622f87049313 0x2762310c2e30c41) (w 0x158c53449d98ac6 0x117622e8abe94d3 0x19b24d7c461135d 0x102c1a14abf8506))) (q (q (w 0x2b5e20c841295ab 0x5e256cc47d0931 0xe043664adb805e 0x6fc0d24add8cfa) (w 0x10461c7841095bf 0x126a56fcadf03bd 0x124c27e4ae185f2 0xbe43f54ae38922)) (q (w 0x2b7c27f4ae58f42 0x2ba656588a095cf 0x452575c48508e9 0x18242524aed80be) (w 0x2bbe03381ae894b 0x13aa578c069119d 0x29fa275c4bf10c2 0x245194af39532)))))) (q (q (q (q (q (w 0x1ed40db87a495eb 0xcac25c4af78f9e 0x2bee27084fe95f3 0x13a1d1c3a309fd) (w 0x18c03a404f86b6 0x2bf6047827486b7 0x143257fc4e10aa5 0xe0c3cf4b01872e)) (q (w 0xe0c3d04b038d32 0x6b44fc4b058d36 0x2c260978047160f 0xdb22e2c5970b89) (w 0xdc2509ca1305a6 0x3a420a4b0b83ba 0x2c3e10281e2961b 0x177a588c23f0bbd))) (q (q (w 0x70c25f437986f2 0xc9420b4b1389d6 0x2b5e1c78ad6962b 0xcf44a482d3060d) (w 0x2c6610d8248962f 0x1a9a58dc29904e9 0x23c258ec2ab0216 0x17341604b1f864a)) (q (w 0x25564aa85508b9b 0x2c860048005026d 0x1e5c00480050de9 0x1e640ae873e9647) (w 0x63451c882c964b 0x12cc47181d89473 0x1d8c23e82b502ba 0x28e2593c7690e72)))) (q (q (q (w 0x2c9e5938a398556 0x127412683cd0a25 0x124424984fa9653 0xaac0c685be9657) (w 0x2cb64d384a68b7f 0x2cbe3c9832b0f69 0x57455e8923048d 0x248e10d82b508fa)) (q (w 0x129c1a483ad134d 0x144c287830f02e2 0x75424c849d0972 0x219c23e818d1246) (w 0x23742db89131016 0x57410d82470b66 0x60c0ef45b3856a 0x6343a645b782a6))) (q (q (w 0x108437e49a78e72 0x2152598c64510aa 0x2922599c009000a 0x6940f14a498556) (w 0x1f1c5994b35804e 0x2400286149667 0x245364b378faa 0x291e523855c94db)) (q (w 0x2ce6155855f0ce9 0x7640ea803f1461 0x188e15586229463 0x93259dc1f10589) (w 0xaac03f8b3d8432 0x2d062908850967f 0x1542520c3971481 0x1ecc3d186cf0882))))) (q (q (q (q (w 0x1d340ae87e49687 0x1c425a2c1d9105a 0x5f410647118ac6 0x2c8a5a3c07700e6) (w 0x1d5a12ec25b04ba 0x2c3a5a4c2ab0216 0x15fc2024b0f80be 0x2d2e21285dc8aff)) (q (w 0x21124a9c28d12a5 0x288c0884b4d94e2 0x12da5a7c0e31447 0xfc0cb4b518306) (w 0x10a421285de96a7 0x7545a981d896ab 0x10a62148b4a96a7 0x9d25a5c05f1431))) (q (q (w 0x5c0b14b578442 0x2d66070880682c7 0x44a5adc38f0a19 0x244c25a4b5d80be) (w 0x2d86032884496bf 0x2ce2268c59509a1 0x12d22cac4c716be 0x15725b1c9130cde)) (q (w 0x80444244ef89de 0xfd423c4b658406 0x1bc63788ac688f3 0x2945b3c0d31105) (w 0x16c42dd8b1904d2 0x21025b4c21b0556 0x2c7c4ae484181a6 0x2c7e03588f892bb)))) (q (q (q (w 0x4743568b590d9d 0x19434588450246 0x7a42f24b6b80be 0x237c015884496db) (w 0x2dbe08a8113011e 0x1512132c0b304c9 0x12fc1f984c513ee 0x27de3b987a912fe)) (q (w 0x28f64a5847d1479 0x34c0c189f70f5a 0x9a413383c911d2 0x19344018b691102) (w 0xb0c2e485cb0b76 0x86c14285630556 0x23dc3d587410f62 0x45405989348b97))) (q (q (w 0x1ac42086230e02 0x60c4d6484186be 0x24d64748a691103 0x210614285631082) (w 0x27de03285791089 0x27640c181e903c5 0x21d40894b6994d2 0x1e3c4fb8b6914e2)) (q (w 0x210647b8841163e 0x21d603587011459 0xda42b882fd0ad5 0x36406d818900a2) (w 0x188c5348b690bce 0x1e3c474832b0cea 0x1e9c3b887a310ea 0xa142b182ab0dee))))))) (q (q (q (q (q (q (w 0x21d63d687ab0eb2 0x210443a89f716dd 0x94412987b10436 0x1d642e582550d5a) (w 0xfd44a145cb8e82 0x225453885c29083 0x23c0c18623108a 0x44c05288e501a6)) (q (w 0x1d0410d8b6b022a 0x1d6414285630eb2 0x21122e1c7b10b96 0x10122e5c08f0bca) (w 0x1ab2258c5450962 0x44c0478123169a 0x1e9243acb6b022a 0x152c27f489588ea))) (q (q (w 0x250e013817891cb 0xfca4fbc44b08e9 0x10843994a2d89be 0x2da6155866c8e67) (w 0x15c25b5c3ad0a39 0x12a4280459f8b3e 0x2dc62bc8b4c96df 0x1d045b9c21b0f61)) (q (w 0x2cc4224b758eb2 0x15ac0078b778222 0x94c12881ab0ae2 0x36c06c82c304ce) (w 0x188c2e8858101a6 0x1e8c432855d0cda 0x1bdc3d3877116e2 0x1ecc3a087590556)))) (q (q (q (w 0x9a2432cb750b86 0x92405282ab11f6 0x16ec3a087590556 0x95416185c90b62) (w 0xaac5ba88650d5a 0x2252432c7410eb2 0x9945a64b718ad2 0x219443a868b00be)) (q (w 0x49c44a487596e2 0x219443a8b4d8d5a 0x384422486596e2 0x2dd65388b7710eb) (w 0x44408a80e116c1 0x2c645bcc0a516c3 0xb1c2e485b10f62 0x9545b882ab03d2))) (q (q (w 0x172c0894b718d5a 0x2de42e945cb822a 0x86c12a82ab0792 0x384044810896f3) (w 0x172c032884516c2 0x9f43a08b7516e2 0x2d32044c75910ca 0x2da2044c08916ea)) (q (w 0x22436788658506 0xc6e18d81e90eb2 0x1e9248fc2ab123d 0x11e618d856908f2) (w 0x11e444ac1211129 0x250223cc0890d9e 0x247c23e80d311fe 0x18c42dd87ab0f62))))) (q (q (q (q (w 0x193611e87ad0c9a 0x2212516ca2d08e1 0x1ebc10082030c9a 0x193636782830ace) (w 0x44c2098025128d 0x251e06989410222 0x170c3d9864d0635 0x1d0412a82bf0b92)) (q (w 0x11e435681190556 0x1d6404486cf0506 0x1ac2e542bf83d2 0x188c42d83c88637) (w 0x1ea45388b7701a6 0x235431144798ee6 0x11e4356894704aa 0x1ecc3a087b10436))) (q (q (w 0x22436782830b86 0x28b427f44798eb2 0x15a42b387a50f5e 0x170c3d987730f52) (w 0x225423c42bf857e 0x22604486cf057e 0x3ca15fc21b0c45 0x2bb40898479811e)) (q (w 0x2242e187b3086a 0xc6c3c745cb80be 0x2de43d8431b86fe 0x1d642258b750d5a) (w 0x2242e187b30e82 0x1ec40c18a4c8c9b 0x1ac50d84e903ce 0x80c34583810f1e)))) (q (q (q (w 0x16ec1558741040a 0x1e94090884b0b92 0x1d6432686cf0506 0x102c079489583d2) (w 0xdc408a8113011e 0xdfc345878f00be 0x1e9444a87af071a 0x1ec244ac64d0112)) (q (w 0x23562e485bb123e 0x172c4a0868b146e 0x1d040f48895086a 0xa0c04485c30f66) (w 0x22563ac864d0d9e 0x2b7c2808b3502f1 0x1ebc27f84d509c2 0x170c3d987a50636))) (q (q (w 0x23544254179912a 0xa0c5b787af03fa 0x250434586cf023a 0x5e442e84350b96) (w 0x1dcc3d4864d112a 0x170c3d987410eb2 0x24ec42e41798112 0x1ea40bc85690f4a)) (q (w 0x2242e187b30ee6 0x5e60f889d88113 0x1a2c50489b110e9 0x49c09486cf0d5a) (w 0xcf41fb431b8242 0x12740c684828b87 0x2c4008801903b6 0x8644be859b0b12)))))) (q (q (q (q (q (w 0x91c1258a490422 0x22822e5c2ab02ba 0x1ab425483731362 0x1a2c12a850100c2) (w 0x276452a82c303d2 0x158c2ae85d1050a 0x7c43d7464d8556 0xc6e18d89d90c9a)) (q (w 0x6424d837b094d 0x247c1268b3f0162 0x162431787b10436 0x94412a897d0aee) (w 0x276416181ed03d6 0x57414286f70f4e 0x15742c085b90ba2 0xaac2b186730c3e))) (q (q (w 0x86406c86228163 0x15c42b6856b0f46 0x62c0c2805100ae 0x7540ec825304a2) (w 0x1bdc3d387710e22 0x15742d7815d050a 0x172a326c2ab0ac6 0x49c367864d057a)) (q (w 0x16bc37b87a70242 0x19cc30f855d0b72 0x2c2326c2ab0ac6 0x1e3c32689d903e2) (w 0x129a058c7ab0636 0xc6e24c849d061e 0x16e410c8b3f0c45 0x1eca326c2ab0aba)))) (q (q (q (w 0x1d641e487a50162 0x2c604487250e82 0x1ebc4c284e508ed 0x1dcc3d481e903e2) (w 0xaac2d3866289cb 0x22cc1ab82ee90eb 0x120455e489589fe 0x15cc2b88617099e)) (q (w 0xa1c10d82190ad6 0x16ec31887ff04ce 0x21d42e4815b02aa 0x63414282ab0cc6) (w 0x128c1b383008903 0x17842418499093a 0x15cc2ba85710c2e 0x186c12580110ad6))) (q (q (w 0x86c10882190b62 0x17342e4818b030a 0x1c4433188750ab6 0x57414285630556) (w 0x16f45b982668423 0x86615581d50b52 0xc0612a883d0d59 0x1bdc3d387710422)) (q (w 0x1eac27284af0f66 0xa1410c42118e82 0xd6419085028433 0x11d41f983f506ae) (w 0x7bc3d7868b08ee 0x1dcc3d481e903e2 0x57418084808643 0x1eb40c683210432))))) (q (q (q (q (w 0x1e9c3b880b10422 0x22439287410dee 0x24a2058c7590f66 0x1a02108c2ab031a) (w 0xc0623a82198866 0x172a190c6c50d9d 0x15a415582c1138a 0x127c54787ae86cf)) (q (w 0x76424d81e903e2 0x4f42b980110032 0x9343d6818b030a 0x1ec410d821104ce) (w 0x187c1b3825304a2 0x16f42e885af0b72 0x19c42ae86730c9a 0xaac37b87a70ee2))) (q (q (w 0x5743d285690792 0x22439287590e82 0x73c16043678162 0x143c5b585128903) (w 0x166c32e847f0907 0x944251c5710aee 0x120412344e584a6 0x16e4133818509ca)) (q (w 0x15742de88dd0ba2 0x1ec410d82110ce2 0x1d6415586f70f4e 0x14cc04487250e82) (w 0x1e942b483c90162 0xecc427436786ce 0x145428e8b43075e 0x442b980830a22)))) (q (q (q (w 0x76432e818b04c6 0xadc09e857703aa 0x292412682530572 0x16bc2dc87b10436) (w 0x574338855d11ba 0xaac37b87a70ee2 0x1e942b483c90a66 0xa0c13f828104fa)) (q (w 0x1d043ac83670f56 0x22605880890e4a 0x22521b3c18503a9 0x1ea433b44818776) (w 0x22604480b10ee6 0xf9a058c4ab1109 0x13021f3c5990bf6 0x25ca272c1b90386))) (q (q (w 0x138e27f850109c6 0x22122adc18d04cd 0x144a2bac209040e 0x263c25a459b88fa) (w 0x68448145b184c2 0x16ee0bf88348343 0x120a2e5c9c309a5 0x22dc34545cd8cba)) (q (w 0x17ee4d888448bc3 0x11f433889210971 0x15dc317831a8c2f 0x1886310885c8c37) (w 0xaa219ac0450669 0x18c613a827b0376 0xb1a326c9870f99 0xa520fcc25303f2)))))))) (q (q (q (q (q (q (q (w 0xa4c36642958b8a 0x1e6c1bf87ec8b8b 0x1d6617c88f48e23 0x1a623ffc209079d) (w 0x22ea427c79f0702 0x1f3243ac8030b92 0x95433d48958abe 0x7fc0f148bb8d06)) (q (w 0xdfc3d041ff8332 0x7c433648d58fea 0x24ee0a88b209253 0x113417784df0aa5) (w 0x57417c880c9283 0x25ce3f08a6c928f 0x27224c3c4ab09f5 0xabc457498f8976))) (q (q (w 0x1a6c20f868c915f 0x27162b5863c9387 0x2bfa4e4c5690f49 0x35c3664a2d8546) (w 0xd1c2024a378f22 0x107620e86710bfe 0x1f72526c0fd00e5 0xd1c19a4a5595c6)) (q (w 0x29b61bd8b54866b 0x15021f7c31307dd 0x159c4944a8f845e 0x42c680dc9253) (w 0x484094867c8003 0x16361bf876681bb 0x254256fc15d15c1 0xbe424e4ae1872e)))) (q (q (q (w 0x2c86005861495ff 0x2d459fc05b0219 0x16362c687569687 0x154a55fc121157d) (w 0x4843664b4d8882 0x86c1cb851296c3 0x2afe2b48abe96d3 0x1c3c3ed87851011)) (q (w 0xa9c0e281069013 0x2bee0e08afa820f 0x2dae06c80db0ae5 0x24ea2eac3910ba9) (w 0x2dce0bf8b718372 0x1fd25bac15d15b1 0x1fb25bbc5650ac2 0x23325bcc767031a))) (q (q (w 0x49c35d48cd8926 0x2df617c87e696f7 0x1ada5bfc3810d21 0x46c36e4b8187c2) (w 0x28343cc4b838d76 0x9d41dc872a941b 0xee607484411576 0xe141c483e30bbd)) (q (w 0x1cbe39784e68e57 0x1eba5c2c4c70cd1 0x1eb25c3c6bb07c2 0xd4c56a4b899586) (w 0x13e0e4804e95ab 0x9aa0e4c2ab04d1 0xaac13642698556 0x99e155826684d7))))) (q (q (q (q (w 0x1cca136c2ab1059 0xb7c38a445788ae 0x14fe16f853e8e2b 0x206a399c09115f9) (w 0xab40fc481b8ace 0x129624484a483f3 0x2c1a416c12f13f1 0x122c4d549f9825e)) (q (w 0x15fe155857e9357 0x21f2268c48b09a1 0x122c2e5487d856a 0x172e155896e8917) (w 0x138a4b7c2ab1689 0xaac27744e3829a 0x1186230894689df 0x183a1dcc29f0771))) (q (q (w 0xaac58c460f91f2 0x206e157881a928f 0x156a22fc45f156d 0x2b8c240455b8556) (w 0x138e10384e28903 0x2782230c2b508c1 0x252c1d283b705d2 0x1a34210867c876f)) (q (w 0x2ade0df893a93c3 0x1b6a571c1b90345 0x131c3e54afd81ae 0x2c6606b86e0960f) (w 0x2d163ad84230d91 0xf540db82f90f75 0x2e360e384ea9717 0x2e3e36c80d70f75)))) (q (q (q (w 0x2e463cd83830d29 0x1d72544ca890de9 0x4dc2754a7b94f6 0x2e560948a909727) (w 0xdca5cbc1270d4d 0xdd45194ae995d2 0x2e6e03081169733 0x19125a7c29f169d)) (q (w 0xb125cec0eb01c6 0x3ac31545a78b4e 0x2e862208412973f 0xe241d482271621) (w 0xb0c402841d0c46 0x108455f80d708ae 0x181440185c90506 0xb0a113c2ab103e))) (q (q (w 0xabc43a4457951e 0x4c4099851290eb 0x166e1cb859a951f 0x2afe48181bb0341) (w 0x2812588c139139d 0x8e41524237846e 0x4a4093867a940b 0x2e960908b9c9747)) (q (w 0xdca57cc47d15f1 0xe6c2ea4ba780c6 0x20ce41982688bab 0x2336247814d1199) (w 0xc8a5ccc06b1731 0x6341344ba98072 0x1b9607686e49757 0x19ea5d6c19f0415)))))) (q (q (q (q (q (w 0x10c423a4baf823a 0x24e649c893f1763 0x24fe08c81230cf9 0xdc25d9c06b1405) (w 0x1a725dac11315aa 0x5045c94baf975e 0x5f401c4b938276 0x209a01cc5010646)) (q (w 0xacc39c417d8526 0x2eb2159c74d0d8e 0x12fc27d817f0372 0x2cac295482789fe) (w 0x1ebc0be87b28a57 0xc1a5d6c6cf0f5a 0x23a44388773090a 0x11dc23a83f10302))) (q (q (w 0xfc449c41818792 0x1cca438c3c908ee 0x131c0888b270552 0x197c348877d03e6) (w 0x53c0a687d90fc6 0x1ac3ee83250816 0x10c4028806700c2 0x230c5da852b060e)) (q (w 0x10d4219843710e2 0xfc423a89850302 0x21c20f9c3c908ee 0xfc40f98181162e) (w 0xbba0c0c3c908ee 0x278a0f9c7dd0f0e 0x24fc5d743c989aa 0x1a9c08c86c88863)))) (q (q (q (w 0x197e0c088028867 0x1fc43d0845f0f85 0x1df658c87c28d23 0x1a52346c1290d19) (w 0xaac4f748038252 0x235646a87d090e3 0x1b42474c18113b1 0x1ae249cc6af0232)) (q (w 0xdfc3ae493f824e 0x200e40187ca93b3 0x2e8c35881230d1d 0x6040ae85ac93df) (w 0xd4c27287088b5b 0x1c2658387cc89cb 0x17f2583c0530019 0x24fc3e54b178656))) (q (q (w 0x2c662a384fa927f 0x19b25d1c1f10581 0x17143d0466d8302 0x2cee1578b3a8b8b) (w 0x1a0a5d7c5630f85 0x9e25dac69302ba 0x27643b342798306 0x1c243e849d98eae)) (q (w 0x298e2b18a628e13 0xb0c0f4827d1345 0x1f9c0ae874e976f 0x2ddc44a87d09773) (w 0x19ce0c08672912b 0x1e4a5bbcbb7058d 0x6044a64b6196c2 0xf460c083d0929b))))) (q (q (q (q (w 0x1012237c18108dd 0x60420144058302 0x10060c084008807 0xf5a1eac18107a9) (w 0x6041e943d78302 0x101e0c0840687a7 0x1fea1b4c18106d1 0x60440247fb8302)) (q (w 0x174e0c085d2900b 0x19c22aec1810ab9 0x60440f46718302 0x19d60c08674903f) (w 0x2822e5c1810b95 0x60432540a18302 0x29960c08a648c97 0x2032534c18114d1))) (q (q (w 0x6044fd480d8302 0x21ce0c0887293f7 0x21924c6c1811319 0x60433448658302) (w 0x188e0c086228cd3 0x2ce22bfc1810afd 0x6042ca4b398302 0x12c60c084b08b2b)) (q (w 0x5e2108c1810421 0x60430b41798302 0x291e0c08a468c2f 0x107243ec18110f9) (w 0x604277441d8302 0x24a60c0892889df 0x2e1215fc181057d 0x6045c54b858302)))) (q (q (q (w 0x29760c08a5c9717 0x21d24b2c18112c9 0x60411348758302 0xfcc29485228303) (w 0x148e29484fa844f 0x11dc23a83f306ae 0xf525dbc78b0fc2 0x158c3d94bbb92d6)) (q (w 0x1fac33c83d0977b 0x158c3f1467995ca 0x2efe2b1878c8fc7 0x15fa5e0c8f10415) (w 0xc245d4457f81ae 0xa400e83228613 0x9e0138166803b 0x78a014c9610a61))) (q (q (w 0x72a4a1c1df1286 0x213c3e741cb8332 0xf8c1f285de92c3 0xf96240847687c7) (w 0x2ea63fb82930dbd 0x2d542bb895308ad 0x12960b984a488af 0x2d5608880e10c51)) (q (w 0x9fc1604bc39362 0x62c2b9813d04a2 0x75c0aa815b030a 0xab42e885af03b2) (w 0x3fe07f8072978b 0x1b7c0948bc30d31 0x2f1e09386bd0242 0x2f2605980b50c51))))))) (q (q (q (q (q (q (w 0x2f1e09386bd178e 0x1e7a00fc01f00f1 0x197c3334bcb86da 0x2f0a5e7c545179b) (w 0x20f43e74bc39792 0x11d25e9cbc717a3 0x1f8436243e587ca 0x1b7c5e387cf0f16)) (q (w 0x2f1e5e986bd0232 0x24a25e9c4db0981 0xc7c01d4929855e 0xc7e0c685ca8077) (w 0x28762a98a1d0549 0x2f4a5eac2931675 0xc5c4a44bd38672 0xb0c0b5895297af))) (q (q (w 0x3bc20a4bd9858e 0x7160e2807a97b7 0x2f7607880931295 0x294a5efc2f11435) (w 0x2532529c4bf09b2 0xe5c2034be1872e 0x7160e081c497c7 0x2f9604489f31109)) (q (w 0x298c3f18bbf044d 0x2efc1f8830710a2 0x12f43f84be790a2 0x23dc24f867908fa) (w 0x2ebc27d83970fd6 0xf645db866106ae 0x2efc1f98bbd07e2 0x2f9c4288a630fc6)))) (q (q (q (w 0x198423a88508cc3 0x19e64ee88e68cc3 0x19824e2c9c509a5 0x21443f183f115d6) (w 0x295c1d246618ac6 0x214433084768fc7 0xcfe1a9833e8cc3 0x59c01084e90645)) (q (w 0x27760028af490a3 0xd6a03ac04f00e9 0x15a4599435b840a 0x2bae14186d294c7) (w 0x2bd62b485670f99 0x8e4599cafb14c5 0x1f3c2d98744975f 0x1f143bb87c90f96))) (q (q (w 0x1dde05085b38ad2 0x298a5decafb0415 0x2efe0a78149029a 0x298a5f3c5690ef1) (w 0x1984528854f053a 0xd0c58581a297d3 0x19842238b0b8372 0xb8c1a9830697d7)) (q (w 0x2fae5f58be71616 0x13ec5f6c52513d9 0x11c45858af509be 0x1f225f7cbeb0cc2) (w 0x12a44ce4bf18ad2 0x1404461899d89be 0x159c3f94bf389fe 0x20c447881a297eb))))) (q (q (q (q (w 0xe5c3df4bf78cc2 0x26a25fcc5670f5e 0x12744c083d7002e 0x1954198880b12d6) (w 0x11f4286864b0ca6 0x1f6c3df87ed0fce 0x159c3d7870f0f0a 0x2fd45fb851517f2)) (q (w 0xc1c09b830b00fa 0x228c1a182f111e6 0x111c20c81831186 0x2fbc5f98af508e2) (w 0x11dc57a40178cc2 0x217c29f82ee8c97 0x15fc41385c08a7f 0x214c47b84bd064a))) (q (q (w 0x113442e827d0da6 0x147c485854f0832 0x15a442f81830a7e 0x198432584d51022) (w 0x5e3258b2b002e 0x27d22bfc5690f95 0x16cc2e088278466 0x12ac4ff4bef849e)) (q (w 0x13fc4ce850093ff 0x19824cec8c30c0e 0x14bc2a74baf975e 0x79a297c99d09f2) (w 0x82c45184e900d6 0x20d427d84e109be 0x267400b8baf0a5e 0x2eca274c9ff0cc2)))) (q (q (q (w 0x135410588a30606 0x111c42e885f09c2 0x5c4ff84e908e2 0x19844ce88c31656) (w 0x14be2b487ce89d3 0x6345f884b508fa 0x1d12451c5c10afe 0x7540ae8bb38ad2)) (q (w 0x634451863b0b5e 0x15fc5f882030142 0x27d423885c114c6 0x14c429085470a92) (w 0x131427084d509f2 0x2fce33081e90ab2 0x19842a989171665 0xd0c1a984711667))) (q (q (w 0xc1c47b84ab1206 0x13a45f9885f09f6 0x5c33088c3133a 0x86c3b340178c96) (w 0x198422c8af489d3 0x23143bb4bf3802e 0x1dde12785590b82 0x231625589ff0a61)) (q (w 0x50c5fbc0670225 0x8ec1e183a1081a 0x255418388c514c6 0x2f9c172851f0aa2) (w 0x198400b8bf308b2 0x2d0412d8530881b 0x298c4ff80cc92ab 0x1f8a066c50112aa)))))) (q (q (q (q (q (w 0x24c066803906d6 0x104c1d2808d0006 0xbbc42f84e10952 0x103459589d7066e) (w 0x198400b845917ce 0x740d7408d97e6 0x50c09f8a62803b 0x138404680ed003a)) (q (w 0xcdc177885f0952 0x2f9c595840d13ae 0x198400b8bf308b2 0x23145e08500811b) (w 0x12a442f84e10a8e 0x11645f3808d10fe 0x2fcc5958661002e 0xdac46888de819b))) (q (q (w 0x96c01c80cd0816 0x14c453188510416 0x1354280801d118a 0x217c25484e10a8e) (w 0x11645f3808d10fe 0x198400b8bf31656 0x761f88af4802f 0x154201cc8370cc1)) (q (w 0x23600b86610a4e 0x1ac5118b270141 0x14426281e90ab2 0xdcc4a4857f064a) (w 0x234205831705ba 0x7445984fb0072 0x2eba046c017063a 0x19e459340cd93fe)))) (q (q (q (w 0x2342a5806b0142 0x156419280390afe 0x13ec26288b303d2 0x741b98051063a) (w 0xc5c4a4866105ca 0x741b68723002e 0xe600b8661062e 0x19c035813f0415)) (q (w 0x21fc1b985010dca 0xbbc330893d09c2 0x2cac19b82d50072 0x23600b8529002e) (w 0x6942df81e70141 0x15fc2ac88e70b82 0xdac1f5886f005e 0x288413e80d3011a))) (q (q (w 0xed42a884c509c2 0x21fc17783bd127a 0x198401c80171656 0xcf419b82d5064a) (w 0x10d443d83f2811b 0xb5419b808d15ea 0x275a046c661002e 0x2bd412dc43507d6)) (q (w 0xb760468661002e 0x243c50a83b50749 0x5c12d8be710fe 0x2cac04686610072) (w 0x230c183408d85ba 0x7ca16ec03904b7 0x241c28641f38ace 0x29c00c89c4863b))))) (q (q (q (q (w 0x10041a88187031e 0x12cc25c81b708b6 0x1954489896b0c0a 0x15520c7c3970ca6) (w 0x13ec29684ab177a 0x5c33084df133a 0xfac57a4351811a 0x198419c858303e6)) (q (w 0xb7416a8039002e 0x23240168b668673 0xf6450d82f110de 0xef6297839706d7) (w 0xb7416a8227002d 0x2840c7831c844f 0x1fb43c2870f0a66 0xe5c23e836b072e))) (q (q (w 0x1f9c35d87ed17ea 0xd5411387af0f7e 0x1564242833907e6 0x23401c83d90cc2) (w 0x159c16e82d5064a 0x159c527801707ea 0xd0c1de8350831f 0x272442984850672)) (q (w 0x5c0c78af5177e 0xb74192808d0072 0x1ef42ad8afc802f 0x16fc1ad80a08073) (w 0x1314207804f064a 0x18c10281e0811b 0x234050803b0042 0x131420980d30b7e)))) (q (q (q (w 0xe3c49583d08043 0x841a1403b87b2 0x12cc31a85f30076 0x272450981a5064a) (w 0x2f9c43d855913be 0x27cc2e084df098a 0x14bc23e82a104fa 0x15445f884d50afe)) (q (w 0x2ccc2708a631682 0x5c57a87ff0cc2 0x8c1b9402188ea 0xe840a1805d00ea) (w 0x13e4177899d0786 0x8ec01085310952 0x2d042a880cd0542 0x2ccc27084df14c6))) (q (q (w 0x11d457a8be70ffe 0x86330887b002e 0x14c405081a317dd 0x20d42a58547040a) (w 0x12a442f84e30a02 0x19842ac887f0872 0x13b45f38bbf002e 0x2fbc298403b95ea)) (q (w 0x13542a584f917d6 0x156410280a109da 0x26741038a631682 0x5c3ff86610076) (w 0x6841a1407595ea 0x2944183835311ee 0x814531807510be 0x198401d899d040e)))))))))) (q (q (q (q (q (w 0x2bd43ff8be70042 0x9c42e0403b802e 0x1740d181431472 0xdcc192840b00a2) (w 0x15fc18b872306da 0x137c26a854b05de 0x7a45df8661098a 0x1ffc1dd84e314c6)) (q (w 0xec24082050142 0x2bd400b802117ce 0x2bd401d85230ab2 0x21743918476802f) (w 0x5c21a8b2b1186 0x11da01dc6610042 0x111c01d81f3003a 0x198401080170886))) (q (q (w 0x861a18a12802f 0x1e4a01dc60508bd 0x17da02ec0170ad2 0xbe44d78983098a) (w 0xecc328407588fa 0x18d445e83fd1422 0x15a43e2408d8966 0xf6403a89c8819b)) (q (w 0x214c297805d15ea 0x21fc3968726831f 0x9b43ac8aaa83c3 0x18ec31a85af0c3e) (w 0x82410180a11146 0x97c02e8af50ab2 0x15fc5f8852f08fa 0xe6c4d4422783d2)))) (q (q (q (w 0x154009812d059e 0x9b40ea83d11302 0x18d42d785f30c3e 0x15640c688a30c76) (w 0x97c0668af509da 0xbe42bf852f08fa 0x452138c05d17e2 0x164a150c0a515e6)) (q (w 0x4b40b686270312 0x125c24e8981096a 0xf542fa880b1226 0x89c53182250542) (w 0x33457a84ed17ce 0xbe42bf852f08fa 0x28400b805d17e2 0xc2c0f489c904e2))) (q (q (w 0x1314270855907b2 0x63c0f088b310be 0x2bd400b86610afe 0x5b65f88be7177e) (w 0x19840b685291069 0x14b45f4416d95ea 0x135441a818f930e 0x13ea113caf50cc2)) (q (w 0x14ba0c7caf5031e 0x1741ec8853135e 0x68c54d42719392 0x9cc107848285bb) (w 0x12d431381830bae 0x202c48988dd1302 0xa841ea85f50be2 0x5c299822505ba))))) (w 0x2bd42768be707b2 0x1744e482f9019a 0x14bc23e86610616 0x2a18afe)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(2,1026919682631073927),(4,1026919682631073939),(6,80274013601808),(11,1695873),(14,131955959603329),(15,792716557277053063),(16,1053962174136443084),(19,11275657359),(20,604187585622912030675014533304),(28,52176945458194211648724393209652174875),(29,15827788350986566361114),(36,16616688715103144019930474951534026758),(37,13651113095330943262770),(39,15906078861),(46,15033442382),(58,596721859500934365659299242063),(67,916177787583101432530488442964),(68,1523798),(69,10067550355),(70,61811617107548294877971291647435685915),(74,103366643761299),(75,14832787611),(80,11677450286),(88,1085495615381930070),(102,15033442405),(110,85771571437601),(124,25942769225122153478127861994331950864809295323162),(125,86322065752118),(127,8154168030943002083464),(131,623988277693617491513252724884),(133,1531967),(146,1058466323519676623),(149,9798991907),(154,788221753809748046),(155,106664104706182),(156,106664641577094),(157,15234908294),(158,14905419600110310195234),(159,106663970488454),(160,106664238923910),(161,106664775794822),(168,107214464712872),(177,10847144907794660253719),(178,11678318759),(179,11275657350),(182,123159865991227),(187,101716571013289),(188,563012079788089376),(190,14020088508102268911645),(192,21269940092461194271025220169612132381),(199,1062972671925903489),(201,10994520702001000833034),(202,2150183021712667094620374800023562),(203,10994736881380184383498),(205,1139539913509036205),(208,76473450479738993033724076),(209,128654538801323),(210,128655344107691),(211,128655344124075),(215,113812943519879),(217,131947905540150),(219,12618090910408166268950),(226,103915459846280),(228,1414163272303001626),(229,71333560175304735186067596),(240,5132046387553381319712203460903106),(249,1080980472493310081),(252,11806492698165737947153),(255,842269349196734606),(264,4722848401019082522671),(268,1026944424931451074),(273,12081062034),(275,1058469072298532993),(278,79171347406902),(281,102816753819818),(283,139102986346675),(286,1139543212648267957),(287,15089945614031377539106),(301,13893189832),(302,927843239607869518),(306,86321931640974),(307,1414163272303001642),(308,1414163272302936090),(309,1414162721943142426),(310,11142315338119512449038),(312,67707889656187416036073575),(316,846779546229489707),(323,11585118260682304167978),(330,2515266397298923014271456770277404),(333,1135030266030686301),(336,2609492117620862233627728860914119736464080999),(344,1139531665762648237),(345,777497073694557694128294322202),(351,4722884429816101527578),(365,14794739153262386675778),(377,16617195862012337906097615151594356742),(384,125359426855106),(386,13826064583),(387,113813011103938),(388,574469467823639511791242969222),(396,15637995654),(397,108816532138533191453835302),(399,4722848400468722704410),(400,1026944423118422044),(404,13208765035231608365154),(409,12175256455500821782538),(410,32040223946947669726396443),(415,121510666289355),(416,128656686547147),(417,128657491853515),(423,78621591388206),(435,91276187042908412123127846),(436,1504245711217672206),(442,13893132463),(444,123314603015258981706301506),(463,1085496717980950733),(465,9298244509317503254700),(466,14228807826),(472,1058448728716075162),(475,1053962723153625234),(476,139102919286941),(484,76473450479738995181469900),(485,10335936647),(487,16174678185),(488,1540279456911474758),(489,1540279456911474710),(490,1540279456911376406),(491,1540278906820018198),(497,123314123386405014953541657),(498,132506252230832),(499,247614909629780805311978291224),(502,8412728726838417309849),(503,35365286554300854601007156),(505,1026944424662892738),(507,1058470170803519662),(512,1558296054712647754),(513,1558296054712647706),(514,1558296054712582170),(515,1558295504352788506),(516,102814606057614),(520,990912328102002771),(526,4722803382066447106074),(532,122408351372412926619615298),(535,2515266406971510306941989988876316),(536,85772108693537),(537,837755302798901281),(541,8412710713539151020189),(546,8412728729037172129949),(550,9335079443521531822237),(554,13893156879),(555,2329632686237818402079537309984024668240970954764127060000),(557,12618090910408166268998),(558,34760011924705551143452694),(559,12765628834750780792858),(560,316947410622438421332469669935),(567,12987084341976316444704),(572,981886983818403991),(575,194620672491619),(576,1085489020795371696),(577,112443752373284640605503538),(578,1026942225639629000),(581,307042983687456028022492430370),(593,503638508409663170661393010583121042931746),(594,31738066224965565326655522),(595,1621357445551554600),(600,63145347830456800377835441619514777626),(614,517250467903342506548398626695164291776578),(616,277331515939561726010775109666),(617,13429788193594314162220),(625,1085484071449370769),(626,1085496717645291693),(627,9335151511563211866284),(628,8855274888140710928435),(629,9298240006267967209642),(631,576493741612023834),(642,1053955569616691217),(653,1675403390463148084),(654,1675407238955171892),(661,9298244509316899504322),(663,15033442418),(671,72846488553455469670817986),(683,128657693294795),(685,11585037196439035723823),(686,28992077886),(693,14351864145614343323654),(694,14698127502),(695,14499438098204019736582),(696,14315123789751604543522),(697,14942159955973048975366),(698,1085466478122246230),(699,15089887040847405711394),(700,14698094739),(701,3449143),(702,1053945129088696474),(703,128657893892202),(704,3547451),(705,76473450479740094625972418),(708,3186967),(709,3186971),(710,1080977172749623354),(712,3514653),(714,4612194984015730008106),(715,14794739135668052885538),(716,14499591248083033849922),(717,111829881547431942942285874),(718,120960977100942),(719,10884029392041627942946),(720,11031603344631304355874),(723,316931390621086864594985861152),(726,38689426536200734379425806),(727,3547439),(728,60487216347533177735584826015986638892),(729,70730425169826757141266479),(730,1135039612953886923),(731,96768767647783),(732,3547447),(733,1139543212647915689),(734,3416379),(736,123157785616442),(737,8670987648569691291822),(738,1135020366264647741),(739,9798991939),(741,576493191252230170),(742,123324084749816303177859122),(744,3547457),(745,4722645736836559159318),(746,19109680895795185690677187267669344262),(748,14647165200672710262850),(749,93694961032856553415557145),(750,14942313105852063088706),(751,15052993570294320398402),(752,113812741734416),(753,3187019),(754,96768768532615),(755,3481935),(756,3514703),(757,316947410474810426097557692478),(759,3383639),(761,3449175),(765,84122438606934),(766,13356005721448725102666),(767,3416411),(770,3514715),(771,139104396075184),(772,13318999609771288756258),(773,9798991973),(775,886441239347285044121161228386),(776,3514721),(777,3285353),(778,9798991974),(779,38689869460746876731506730),(781,59485224696296469153607600217912557602),(782,34760454700612563551961138),(783,3449191),(784,5132046387855612801639658347413698),(785,576493741612089370),(788,9798991986),(789,131951194325104),(792,9298001285247925452954),(793,120409074057386),(795,2974043),(800,503637179181652529255754080857739783372866),(802,85771705958428),(804,3481969),(805,16107896961),(806,8707872105871979651168),(807,13892968618),(811,128652659441770),(815,27717009470),(816,2064513),(817,1441220604195176496),(818,4612122917624927993888),(820,4722929496601989447742),(821,9298172442926768554140),(822,576494841190809632),(823,16174678125),(824,27918336062),(825,28186771518),(826,28455206974),(827,139103523578050),(831,222109000089699),(832,125359426732226),(838,981863890114265121),(840,856730678146176996341057290266),(848,83572682702872),(849,1612345298024734790),(865,1026919683100868776),(866,125359426650269),(881,27808651550416138681237526),(882,120960977641619),(884,9798991926),(886,102264380375098),(888,1026944423119003801),(889,1843293),(890,113259496652878),(892,1630433364417462346),(894,119856566419546),(896,13892788359),(897,96718788214908819870056477),(898,38689574245281106435366974),(900,9298240005718076661856),(902,1053958323832209555),(904,1080992567254663265),(906,14698537165),(908,1135006073687965820),(912,72846340947973834312057026),(917,123314603015266129202921497),(918,1139543211641610445),(919,9335151511563211866289),(920,8634058074443668545626),(921,103366643605651),(923,113256207663121),(940,108202661326189092844003375),(955,70730425426572075458371696),(958,9298140883638609731611),(1020,131953073455153),(1021,562984041503260701),(1022,113813010899089),(1024,1425471),(1025,1053965467771551777),(1026,4722803382616941117472),(1027,10336018579),(1028,594245071879327059109264850984),(1029,3481959),(1030,38689869460746876463071270),(1031,2150183023526277184971203076702218),(1032,15839617219),(1033,13893189703),(1034,129206509478030),(1035,1058448728514674830),(1036,91277699689437103546294314),(1037,1441214006924009504),(1038,8855419025868775497821),(1039,28723642430),(1040,113813010046991),(1041,10134642830),(1042,1204366),(1043,103366643884202),(1044,102814740168758),(1045,131949046538257),(1046,247605539200129040543652315146),(1047,15101288653),(1048,139104596893867),(1049,1445688469694529562),(1050,139104396075240),(1051,16980386011),(1052,1139543212648317130),(1053,15101141145),(1054,1843353),(1055,96216864702542),(1056,977365239362928719),(1057,13892968602),(1058,9798991958),(1059,1085497268139139241),(1060,138548264091772),(1061,11806492700915725107232),(1062,1099005867528224921),(1063,113259362271329),(1064,1044953874296012967),(1065,123159933100122),(1066,123155101302880),(1067,837755852756664378),(1068,16980385997),(1069,1139536065151385753),(1070,9335079445721964413122),(1071,16175169737),(1072,129207784546474),(1073,139103321661526),(1074,576493191117930525),(1075,3481903),(1076,131951059410991),(1077,16175136817),(1078,15101239507),(1080,11806492736649853075488),(1081,436899747295903769),(1082,576491541783379985),(1083,8634067138824843673804),(1084,38687655585709916623675414),(1085,16980418780),(1086,4722830383871055749134),(1087,9335079443522806939842),(1088,1058470171877425195),(1089,113811198787734),(1090,98967590600790),(1091,14315123807345938333762),(1092,12550611091),(1093,120409073827982),(1094,102814740168794),(1095,9597206591),(1096,1080983767000760399),(1097,15033172031),(1098,138554573062273),(1099,14698070163),(1100,2842967),(1101,131956428898358),(1102,1163291),(1103,123708951339183),(1104,13423403142),(1106,981847947531182163),(1107,138548934582331),(1108,102265051201597),(1109,102265051299901),(1110,13355924648406880313355),(1111,95667310608447),(1112,8634085096041432768608),(1113,132505715417264),(1114,7302553856236453113800483941245000),(1115,13893157009),(1116,67706782567808519551508531),(1117,83572547854352),(1118,3449203),(1119,132502963200105),(1120,833263249520951440),(1121,1695939),(1122,134156593594537),(1123,119852807610407),(1125,129754184171632),(1126,129207985717422),(1127,113809588076679),(1128,102816753819802),(1129,1163287),(1130,1135039062526771324),(1131,123151745146919),(1132,2170465435547780508135207559380998),(1133,837748151007264784),(1134,3416435),(1135,1053944579131490446),(1136,11208343687),(1137,2973999),(1138,1139543211708489904),(1139,120960977617083),(1140,68723436552224),(1141,14698438810),(1142,1261591),(1143,14161232019),(1144,13893189807),(1145,13893189767),(1146,13208332681418425950255),(1147,227),(1148,129207314800782),(1149,1228827),(1150,113257281757238),(1151,7505387898412236316570225952514146),(1152,131956429406352),(1153,1139543212648317098),(1154,1666466560019808306),(1156,139102985822269),(1157,1139544862318485724),(1158,79172421296214),(1159,76472970792326687528386754),(1160,986404330495197326),(1161,3481963),(1162,1418692713071067178),(1163,139104060407989),(1164,842269349196808334),(1165,96218677321870),(1166,2028466290842674116885172300431366),(1167,11585073225236054728730),(1168,3416427),(1169,284758853980834193189330411567),(1170,13355960682153647882282),(1171,7181459542),(1172,62126433886240),(1173,13892722759),(1174,134702725243050),(1175,8412710712440109154446),(1176,1008892086827352125),(1177,1914089222441615402),(1178,71032730812578757584838706),(1179,10403078286),(1180,981870490875019297),(1181,1026919682631098536),(1182,139104060383445),(1183,1053965468308422689),(1184,626470506071704371203474423965),(1185,128104917229738),(1186,12550643862),(1187,11437499272096421175318),(1189,1053962723422486682),(1190,4722780864068645797914),(1191,9335151511563212128460),(1192,4612122917624525439038),(1193,15089999657227509891106),(1195,8634067138824709456076),(1196,11806479191216153165853),(1197,8633923006042299809964),(1198,104579721136910600143331354),(1199,1139539913509298381),(1200,123159127916658),(1201,123314123386402266375880770),(1202,38690238350584107506073629),(1203,139104396075209),(1204,114852675792881974466011165),(1205,3514711),(1206,131955220553782),(1207,11142887295272188502030),(1208,1843289),(1209,98967590600818),(1210,13355827335),(1211,680124364347875382),(1212,8670811983991209574535),(1213,129758143275051),(1214,14315123789751940145186),(1215,129207717552333),(1216,891425031278863905493223014470),(1217,103367400792108542938767439),(1218,1843413),(1219,16175169705),(1220,11806425144171730042905),(1221,16617114724944771795730637837180223498),(1222,53330005327897),(1223,130305953980587),(1224,981886983818403975),(1225,145657470096019569166547312004427082432546),(1226,12175256455500821782571),(1227,15975456862673662574624),(1228,152227352245898735853438920788771769869130442695315312653034446920),(1229,11806492700365566509081),(1230,1139543211507310768),(1231,76171182131347190535807180),(1232,14905419600110645796898),(1233,7158183480145401471146),(1234,120410617757883),(1235,1053944571010342955),(1237,277331515939597768003812868140),(1238,1058470171877425322),(1239,284758853980834210783664201807),(1240,10268844167),(1241,102816485294234),(1242,221207),(1243,626470204061682465020520759490),(1244,76473265980769211464089794),(1245,1062978719844114637),(1246,1085497268139040913),(1247,10335993871),(1248,1139543212715376813),(1249,9298140877039728304144),(1251,132506990485703),(1252,15033442390),(1253,120960977182803),(1254,986391134476779662),(1255,9335106446426121814170),(1256,102815746965650),(1257,98967590600758),(1258,15200693611577592905760),(1259,120960977633482),(1260,1080987069697179706),(1261,130306826453197),(1262,68915929865478614002499726),(1263,1026940025743884441),(1264,8043483056850581823504),(1265,8707921672962785788108),(1266,1139544862318100653),(1267,11806749443478081994784),(1268,11806713414681063030816),(1269,1058449279075868826),(1270,1139544862318362829),(1271,123155504037921),(1272,1441220604195110944),(1273,139102986395829),(1274,103366643843242),(1275,16980385949),(1276,247606446115881703097323814922),(1277,4722888963654916128830),(1278,1026944424797216962),(1280,120406792102030),(1281,96218677100678),(1282,851282596570955932),(1283,120960977592525),(1284,13892796561),(1285,14764736566),(1286,131955220594785),(1287,120410416062609),(1288,112443752373284640605765714),(1289,14564319434),(1290,120960977551507),(1291,8633913992795529773222),(1292,12550643854),(1293,13893157039),(1294,76473450484239294126260380),(1295,96218677100583),(1298,15975159617400802197518),(1299,896344759033901351275193958474),(1300,1135011021960085660),(1301,106664641618054),(1302,1139543211641249949),(1303,132506990485680),(1304,27586958531725566733702461551460960173513735553030),(1305,873794544776364166),(1306,981868288160776225),(1307,8043708243427744768027),(1309,13893132430),(1310,7505070975485792990906023131537458),(1311,2089335797133173826439968242941962),(1312,111829918476942290041921591),(1313,1612416766616289318),(1314,1878064824006098994),(1315,4722645732437975711782),(1316,11437499272096421175334),(1317,29922832695026112912244742),(1318,5792975779010389852296),(1320,139104060137653),(1321,76170997623352613229904026),(1322,15369371760),(1323,120410684416142),(1324,139102919409821),(1325,14832787602),(1326,106390195055573522660458525),(1327,119857036320858),(1328,1085496717980573866),(1329,1008905284121591937),(1330,100954161302780018401296398),(1331,113257281757270),(1332,68723436568618),(1333,163425616307353245215308726278),(1334,123315045737123898500702274),(1335,11745280135),(1336,11745304711),(1337,1080944183911129167),(1338,927843787484176442),(1339,927821796580663313),(1340,8707709930654252056605),(1341,1008919578711826490),(1342,7158183480145401471149),(1343,873797845257437327),(1344,1896078671618916402),(1345,96217603424391),(1346,10268893238),(1347,1008891537675518010),(1348,1080977170065571857),(1349,927827292729384988),(1350,1080983771161567322),(1351,203417369329699),(1352,96217066496016),(1353,8633918501343362138284),(1354,59822521190289023908253565546727628872),(1355,1080987063388069905),(1356,128657558978707),(1358,873796744336490630),(1359,981897978128900186),(1360,123156980039743),(1361,927825093706129432),(1362,11677646911),(1363,63229100056630),(1364,14496301110),(1366,106664641642630),(1367,132506721837225),(1368,1139544862318485692),(1369,8670987648019868377263),(1370,98967590600767),(1371,1067478468093370536),(1372,933951),(1373,990912328639144093),(1374,13355929156955920621615),(1375,76473450479738993235148974),(1376,927825092632322126),(1377,8634085116382599127127),(1378,1008889887065841751),(1379,1026944423790395545),(1380,1053962173465329806),(1381,1053962173465305230),(1382,7158183480143924879494),(1383,704575),(1384,15101288605),(1385,8412728729036769173657),(1386,128657693171867),(1387,120406858768467),(1388,13208386729564038815782),(1389,15637995687),(1390,927827294809759772),(1391,108202698242195238399959087),(1392,37783175050993312379519038),(1393,128654740144299),(1394,1135020364117237831),(1395,8892384588107202551974),(1396,1053962173464821894),(1397,1008892084880908347),(1398,11745280145),(1399,13893181575),(1400,113811198763143),(1402,16107962497),(1403,12618581872587074895894),(1404,109412029908202684592807978),(1405,139104395698349),(1407,13208332681419566997542),(1408,13651113095330339184727),(1409,113259362271345),(1410,1135020365459718257),(1411,5387097861542111469583),(1412,247610677466957843638193053736),(1413,8634058125027982057643),(1414,990912328102273181),(1415,132502896590993),(1416,626468389197028844303149056134),(1417,9298240006267967250602),(1418,120410617364555),(1419,109412398870107956041179215),(1420,1139545412074275037),(1421,1139513522210095258),(1422,10201063448),(1423,129207314800815),(1424,13087326310),(1425,927840490828922958),(1426,113254932537383),(1428,503677392283632035385616142014243649503270),(1429,1974501),(1430,277330306792417224490123542568),(1431,8265123242997524987979),(1432,8265123215512351850589),(1433,8892393616200130953345),(1434,70729023428980979902242951),(1435,98967590600806),(1436,233104854622267),(1437,11806492730052850343968),(1438,93694038682141518159069203),(1439,84672462856327),(1441,84672664182919),(1442,8043618171438351753274),(1443,8855220876283479179404),(1444,13825065023),(1445,102816082534545),(1446,1139540462795194525),(1447,139101241565341),(1448,1630397080600928330),(1449,6126025544605040431963892701560870),(1450,86321730207858),(1451,846779546430816403),(1452,10537345171),(1453,1666447868389384290),(1454,11745312913),(1455,1914089222441812010),(1456,1008919576698273825),(1457,15680817926927519858730),(1458,1085466478122491990),(1460,111829881506892948957519927),(1461,122407096840672632358789126),(1462,96217401974833),(1463,16174882992),(1464,1026919682966642856),(1465,1049464069583937707),(1466,108203104088588605979025455),(1467,6490851450427516456301803090673696),(1468,8855491099955487432747),(1469,1080947480969617441),(1470,1080925489059192903),(1471,125903745851471),(1472,684603224963620951),(1473,8855139800492855271457),(1474,38690238436166247341850686),(1475,1080947480969617497),(1476,1053965468308422745),(1477,103371200875429273300230166),(1478,76171182140359338062487722),(1479,981870487519322139),(1480,1053955572166959210),(1481,9298240006265819512966),(1482,788210208736026657),(1483,837753100084658209),(1484,113811198722182),(1485,113809789468817),(1486,102814740168732),(1487,1080966725309087856),(1488,1139531116342124698),(1489,96718788444594050402025519),(1490,842258351462817825),(1491,113812742463633),(1492,138548935016509),(1493,11585037196439035699226),(1494,114857251103395485110206550),(1496,1026944424797077698),(1497,15033442358),(1498,79167991635984),(1499,16175079538),(1500,131948911910951),(1501,1932092624492609558),(1503,15369764993),(1505,86321931624562),(1506,589390329183402363656569190938310137233422),(1507,933921),(1508,10268893298),(1509,111063962894414),(1510,25569525822),(1511,4722929492202868949052),(1512,10268590176),(1513,1139539912234213546),(1514,96718788498665282604367901),(1515,1058466323519627465),(1516,67963271972527425215291175320879906848),(1517,120960977551547),(1518,8634062628076712550547),(1519,13892968519),(1520,38689869393186286123597850),(1521,12765664862997775466522),(1522,1139531663547891798),(1523,15033983105),(1526,1139543212514050253),(1527,579423645168265418999574954031),(1528,15033442406),(1531,13892796551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298c4fa82030345 0x5c43b854b0542 0x2bd426f84e1098a 0x78445982e50cc2) (w 0x15fc0c784c504e2 0x2fc40b685c1044e 0x2efc57a80170cc2 0x1e0c1f9416d97ce)) (q (w 0x1dbc1f9418f82da 0x5b20f0c16d002e 0x10d443b4227930a 0x1dd403a8b2084e3) (w 0xfcc0c780070ee6 0x5b45db83d903c2 0x100444c898280eb 0x106419583970faa))) (q (q (w 0x21ec3d487d90f72 0x198413880750f2e 0x2edc11383d9002e 0x111c396407582da) (w 0x1d60b6866100ea 0x1244296885d1215 0x1d426a88351022 0x1d60b683f10cc2)) (q (w 0x740f988590cc1 0x760b6807507d6 0x1d600b85670f39 0x11da0b6c01d0c95) (w 0x11dc4e4418f803a 0x11c20f0c397003a 0x14ba0f9c5251632 0x5b40f08227976e)))) (q (q (q (w 0x198448b8a1c83c3 0x137c26a895684e3 0x239c07282710543 0x9c633080170826) (w 0x2efc138885f10fd 0x63c330885317ce 0xb760b6838f03c2 0x10f418ec0170681)) (q (w 0x21440f343398cc2 0x16cc53180a114fe 0x3bc2e08777034a 0x93c19c841701da) (w 0x138426a85470a62 0x9c443f84a905ba 0x63c5df8be710a6 0x19842ac838f03c2))) (q (q (w 0x63e0b684ed003a 0x298c4288a7f11bd 0x14c45f787770142 0x13842a58547034a) (w 0x12a45f384ed0ab2 0x21fc42f8661003a 0x5b45f38bbf04e2 0x78607780ed0cc2)) (q (w 0x78426a88f70979 0x786330816d082e 0x2efc138896710fd 0xce4330816d17ce) (w 0x7860b6827103c2 0x198426a84df0639 0x1544502853084e3 0xbbc43f851f17b6))))) (q (q (q (q (w 0x29645f38bbf003a 0x25c47742dd8cc2 0x135400b8877074a 0x138426f82dd05ca) (w 0x187204bc2710cc2 0x27242e082f90436 0x14bc4f9847d1766 0x12ac43f8a6317e2)) (q (w 0x15fc04b849f0952 0x63c0b684e109aa 0x7843308be7177e 0x26e443f8bec812f) (w 0x19845f38bbf0952 0x25e0b6809709f6 0x15320f0c4fb02d9 0x7860f086610a4a))) (q (q (w 0xbe430983111301 0x2344e48659135e 0x187c30284070802 0x11f425986350c72) (w 0x3340b684ed0a66 0x236330852f0656 0xf241a989871665 0x33600b8661097a)) (q (w 0x144c23582450e89 0x17cc45e845b093a 0x180417c86e31016 0x106420089c90c06) (w 0x15fc195847d03c2 0x2fc4429818f019a 0x5b404b822711ee 0x1354046857e819b)))) (q (q (q (w 0x214c5f880cd098a 0x63c0b68661012e 0x25e01e856a811b 0x23600e84770119) (w 0x1882066c8110f05 0x2c006416d886a 0x234238805c831f 0x18dc20141e1803a)) (q (w 0x23440c180d3096a 0xc2403288df03ce 0x1e3c428825d072e 0x2c8c26285470a62) (w 0x814101820110be 0x140421a87910832 0x1e6423e885d0952 0x1dbc0f0816d0f36))) (q (q (w 0x2edc3308797003a 0x23403a801700ba 0x2c8c5498756844f 0x1384127817b1246) (w 0x7cc42f8531098a 0x89c050879b0952 0x12a428085590e7e 0x2edc0f0816d10ba)) (q (w 0x1e5c00e805d0ede 0x2343cc866100ea 0x197c4ea4017802e 0x1d8c43e8738803b) (w 0xe5c201405d92de 0x23643f855080eb 0xc6401689911105 0x294455f81dd06e6)))))) (q (q (q (q (q (w 0x2bec1a189031276 0x15342a78353089a 0x12ac29284f9060e 0x267447b8b2b0952) (w 0x254433805c82db 0x14c409f86750a92 0x18405088c10416 0x144447806b00ce)) (q (w 0xf5a0bdc1e9002e 0x5ec56441e1872e 0x13ec27084df1616 0x5b64ce816d106a) (w 0x242ce85471189 0x57440641f39656 0x18a430a86570dd2 0xbbc28f88c4844f))) (q (q (w 0x1659581af000a 0x28cc45782270141 0xdcc17881f3000a 0x1626a8715002e) (w 0x1ba400681ef10f9 0x14020d7c0170c2a 0x6bc00484ab02f6 0x19c03080a10346)) (q (w 0x14028888f00d6 0x1626a816d1656 0x6be177887f0dc9 0x23440d2817b0225) (w 0x6bc25485010a62 0x1c54595814301da 0x1429084d502da 0xb448883c282f7)))) (q (q (q (w 0x21fc04683730476 0x2bbc479806705de 0x2cac002852102f6 0x26e2002c16d0e2a) (w 0x1384002417b90be 0x2cac0b6871502f6 0x1c0c36940059186 0x14c20b6c0170eba)) (q (w 0x2820bdc4ab108e 0x48c43a41af9002 0x89e06b8baa83e7 0x154a138c20114f9) (w 0x138448184e50376 0xc26150854c85bb 0x2d84298828313cd 0x10d422084a90d9a))) (q (q (w 0xe5c3c8830910fe 0x144c28a838f0f1e 0x1e5c3b7821b0a1e 0x197c2e48673117a) (w 0x5c002873f055a 0x93c1e385d2863b 0x1e4c5b08531100a 0x106443f84350952)) (q (w 0xe5c3c883b90612 0x1e5c3b7838f0a12 0x1e7c00b873f055a 0xc2628a80050f1e) (w 0x14c4127886b0039 0x21fc21a84a916c2 0xab43cb876f002e 0x23fa19cc0050e7e))))) (q (q (q (q (w 0x22f41dc833901de 0x5c33889210ce6 0xc743ab873f055a 0x1aaa1a8c0050f3e) (w 0x93c12e82c30232 0x2c8c36684ab0a62 0x27cc13e829d053e 0x5ec591425d8aa2)) (q (w 0x9d458d854b053a 0x97420c8be101a6 0x144c10783510f22 0x19cc45e85150612) (w 0x1cfc156865f0b92 0x1e7c18e8757002e 0x13ea0bdc0050f1e 0xd442928b190542))) (q (q (w 0x27ec1c783970f22 0x1cfc156878f02f6 0x11f4002879f002e 0x5ee00287990f3e) (w 0x242c19f84410671 0x5ec3cd84d5097a 0x217c177425d800a 0xa863cb876f06a6)) (q (w 0x154c0dd89871645 0x974290851f0542 0x1e6c26a8903097a 0x5ee47b800502f6) (w 0x125a12ec19f16ed 0x25ac1eb42a185ee 0xc265e6854085ef 0x72158c29d0561)))) (q (q (q (w 0x2914338431d83e2 0xd4600b866c8673 0x10121adc9970ab9 0x2d2c367436b864a) (w 0x26c444488448773 0xf0e3568089077b 0x1e9409383bd0d59 0xf0e08c83c2877b)) (q (w 0x1b3c3d487730d89 0x24cc33a43c38786 0x2241e183bc87d7 0x1a2c09487a4877b) (w 0x1bc436743c3877a 0xf0c091811d0d5a 0x1ea43b983bd0d16 0x44405a8844877b))) (q (q (w 0x2221e1c0891112 0x11ba1e1c3c301c6 0xf0c35643fd883e 0x103648986748807) (w 0xc26263855f0611 0x9e0f1802703bd 0x10e635688d310f1 0x7c42b28051077a)) (q (w 0x102620485fa8887 0x1d040ae8443121a 0x110e04480510e4a 0xef43d982931251) (w 0x9540f944598d9e 0x286422c885b0d5a 0x1443d487730d16 0x102421c41f3802e))))))) (q (q (q (q (q (q (w 0x5c0f881f3077a 0x22402884430f4a 0x7ce392874102ba 0x1d0400b81f110f9) (w 0x21f20f9c1f30e4a 0x7cc3d54439802e 0x1b3c12a840283e7 0xef4201c7fb003a)) (q (w 0x26411144438e82 0x11ae4c686ac88b3 0x273218ec5670639 0x197a272c089033e) (w 0x14365678509802e 0x9a291c8f709d5 0x52c0a289f50382 0x13b4291c19f0a46))) (q (q (w 0x290a297c08903e6 0x151e29887ab124e 0xc4c21486c50f49 0xa4427b86cf027a) (w 0x2e142a082b70526 0x19cc30f85470a2a 0x1e9c29787ad098e 0x1ea43b887730dee)) (q (w 0x94c1278acf002e 0x199c323874104a2 0x2c32148c7b30a1a 0x1e8c3678419066e) (w 0x1e3c1fe8a5d08de 0xfd44ef88410f4a 0x2243d9829107b2 0x5c3d483bd0ee6)))) (q (q (q (w 0x18343a082550d5a 0x1a427242918a1a 0x28541728845136e 0x13b43d4877313ae) (w 0x19021feca0703e6 0x19cc1858515117a 0x1eb44db894f124e 0x1e9c50383fd067a)) (q (w 0x13b43d487710ee6 0x299c3d18acf002e 0x106421384210856 0x203219ec7b10522) (w 0xdcc3d687ab05e2 0x249c4fd43fd91f2 0x246c2288be489cb 0x13943d6819f17a6))) (q (q (w 0xebc1d481ff07fa 0x1a2c1f38063074e 0x11bc3c78389070a 0x1e9419e837f071a) (w 0x7cc1de87710f4e 0x1d0412a8acf002e 0xa443d8850d0c1a 0xa4443186cf0112)) (q (w 0xf0c3a082550d5a 0x7fe3a082550d5a 0x15ec12580a515d9 0xb1c0fe868b0ce6) (w 0x2b3c0ff83bd0b92 0x197c3a081f3002e 0x2eb20ffcacf002e 0x1dcc42d82918de6))))) (q (q (q (q (w 0x10b45d6433d8f52 0x120a1fec6cf0f66 0x14cc3d887ab08fa 0xf0c19e87a507fa) (w 0x90411f86ad0cba 0xb0c162825504a2 0xef437b87a704fa 0x12bc0ff84ed0e82)) (q (w 0x19cc45e86670b92 0x12a228c017159e 0x51427387ab0a2a 0x6a42cb44e5895e) (w 0x120c28a865909ce 0x72286c5330a1e 0x2214272824109e6 0x27d40c18199096a))) (q (q (w 0x7cc2768741077a 0x22f433a891303fe 0x5c0448acf0ce6 0x148427344e58f62) (w 0x249c27244e78296 0x139627684af09ce 0x1392297c72b10e5 0xe2422b44e588a2)) (q (w 0x2f640fd81f70a5e 0xf0c3568255131a 0x13943d983fd098e 0xef43b886f70f4e) (w 0x5c0ff84ed0e82 0x199c2e484af159e 0x9544ac83b887fb 0x2243a083bd0d5a)))) (q (q (q (w 0xa421dccacf03e6 0x12bc1dc84ed0786 0xff43d286670b92 0xa4c19042918f66) (w 0xa4434581fd058a 0x1ea41de87730f66 0x1e942e48acf002e 0x249c286429187fa)) (q (w 0xb1c12882410f62 0x1bdc3d381fd03f2 0x7fc2768741077a 0x19cc45e85c9095e) (w 0xa442288017159e 0x1ab41e1833c83f3 0xc86276874104aa 0x44c047801f016d))) (q (q (w 0x7a40f9805f15da 0x1a2c190801d10c6 0xff43d2829103f2 0x12bc5678017077a) (w 0x2b3c00b865f0cce 0x2de13e8350803f 0x2b3c1de89f313ea 0x2240cf81df03d2)) (q (w 0x7c3d681ff02a6 0x23dc58941f983e6 0x54c0cf81df09da 0x7cc0ff801f0f5a) (w 0x1a455942918112 0x27ac04a840b108a 0x67c25f84c30a96 0xa440fc88f7102e)))))) (q (q (q (q (q (w 0x7fc0a9808903e6 0x240a00fc01f0f5a 0x2c427e4069833e 0x66425a84c514a2) (w 0x277c29840958306 0x15240f9c6ad0163 0x5dc27e825509be 0x268c013894316ee)) (q (w 0x1d041de8773012a 0x197c2e480890f52 0x5c56786751226 0x7ca04ac01f0f5e) (w 0x93c12a84df09f2 0x2d94163852114a2 0x197c2e4809503d2 0x1dcc04487ab08fa))) (q (q (w 0x1eb43d48741077a 0x7c3d78acf002e 0x1ebc04487b100d2 0x277c2354069803e) (w 0x13e401485310f4a 0x218425f8233125a 0x2d940f487a90ee6 0x256120831a8053)) (q (w 0x94c4a9850f0c5e 0x74336880b117a 0x1eb423e86750ce6 0x1eac1de86f70f4e) (w 0x5dc0cf802882ef 0x9a0bbc7af03d2 0x7ce00f87af079e 0x4f42b9832f107d)))) (q (q (q (w 0x564267821d03ca 0x12d4287801b02a6 0x22f424b82250932 0x127c442880b1226) (w 0x11f430b86750ce6 0x6643d68501079e 0x5dc0f98183033e 0x1bdc3d38017159e)) (q (w 0x2243d887410ee2 0x1a43d9801f0f5e 0x2d8c33a401b8f56 0x60c0cf87ad08fa) (w 0x7c3d7808903e6 0x5de56780170f56 0x19b448985390969 0x67c3d6847d0cea))) (q (q (w 0x7ce3d583bd0306 0x14e42598b090969 0x74336891304a6 0xa43d6847d0cea) (w 0x2b3c0bb81e903e6 0x1eac00d8519002e 0xef43d380690f66 0x1ebc044825f0e82)) (q (w 0x23dc0e687b1003e 0x153c29088848037 0xa6400f87af09aa 0x110a014c089110a) (w 0xa2034c50103d2 0x181c41a819d02fe 0x7c3d780891206 0xcc018402991ee))))) (q (q (q (q (w 0x93412a80a50d5a 0x1f410e8845048e 0x7b40f5868b1496 0x14402a805700a6) (w 0x59411281d50932 0x22140ae85ad060a 0x127c25587ab0952 0x1ec400f87af0e82)) (q (w 0x202c2ae85b90b5e 0x1c943c78aa50cea 0x60c0ce80690036 0x1ecc00f87af0112) (w 0xc600d8aa50052 0x1a600d8aa50885 0x151428382b7048d 0x26842ee834b0cd2))) (q (q (w 0x15742dc865f0cce 0x12641d382f50886 0x57417782250936 0x12ac3d584a9110a) (w 0x1dcc37b87a7093e 0x1ebc3d487410ee2 0x19d440587b1003e 0x1ecc00d8725154a)) (q (w 0x14040f4840282cb 0x1ecc3a083bd02ca 0x1e3c00d8aa50052 0x218400f87af14c2) (w 0x23dc01884bf098a 0xd5c27c80b08053 0xc64f9852114a2 0x1a2c029887d0f55)))) (q (q (q (w 0x95435680310aea 0x1dcc0f4801d049e 0xc63d787a9077a 0x2c624f8b750f55) (w 0x1d0404480310a02 0x1eb43d8801f0f5e 0x2a9401486751016 0xc600d87250f1e)) (q (w 0x1c943d880b10e81 0x6c55286751016 0x14040f480688163 0xc43d980b100d3) (w 0x7c3d780290f5a 0x7c03487ae8053 0x277c35640318f66 0x137c00e8255000a))) (q (q (w 0x1d041de87730062 0xd7c00d8aa50f52 0x14040f484fb0052 0x1012002c01f0f5e) (w 0x115443e401f81a6 0x1782018c7250e82 0x126c178803103de 0x127c01486751016)) (q (w 0x1eac3a0815d000a 0x5c00d8aa50e4a 0x6e19583ea800b 0x1d341cb832b080d) (w 0x1ce2014c7430e7e 0xc1a018c2ab0216 0x60c26040698aae 0xf6c1ef85de8163)))))))) (q (q (q (q (q (q (q (w 0x5de1be837882cb 0x4520bfc0171009 0x7e603581f395e2 0x7fe06b828309dd) (w 0x7e4119c8250dd1 0x20cc42541f980d6 0x34c36387390506 0x207c53c803a8523)) (q (w 0x1d343a1801b098a 0xa4440b80ef04de 0x7e439f80170232 0x1a94089803101a6) (w 0x60c2f281e9016a 0x1b1c119802b03ce 0xa0c1a8402b822a 0x1a0c36381e9023a))) (q (q (w 0x1ba4075873900be 0xee015803100ca 0x1cf41c183e50e9d 0x1a0c0fc803b0e7e) (w 0x207a015c02b00be 0x207a01dc2f91776 0x8ce4b581e7802e 0x25c41ea42918062)) (q (w 0x143a582f90522 0x7e439f8111014a 0x1d241f9402b8056 0x7f447442918e7a) (w 0x1124148847685eb 0x19ca015c4750056 0x8140d94291802e 0x45404786e90bca)))) (q (q (q (w 0x7e439f805f16ba 0x1cfc116802b0e8a 0xae015874503f2 0x2f3a0d9c0fb0221) (w 0xc5c24241f9850a 0x72182c37106e6 0xc1423b431b83d2 0x1fc421186da860b)) (q (w 0xcf620684b88643 0x4fe0a0813f0419 0x1932106c41903f1 0x187c4898b750bfa) (w 0x224c39486730cea 0x1f2423e8745004e 0x51414e80170fa2 0x7043e587cf064a))) (q (q (w 0x156a0e3c1bb038e 0x86c394818d122a 0x1f2423e8745004e 0x7040dd81c70eba) (w 0xc943e5814504fa 0x13f444a41c78f9e 0x2a845ba833d093e 0x12e431a861f0e52)) (q (w 0x14d4287437988fa 0xaac10d833d04ce 0x1f441bc81cb0eba 0x18d445e863b0b02) (w 0x143a0e5c47d0972 0x154c28a8ad51172 0x22f43a281cb1062 0x6fc0de84b90c6a))))) (q (q (q (q (w 0x11f40e383250306 0x72e3e587cf0f92 0x6341bcc0170679 0x27d43948aa10eba) (w 0x11f40a2814b004e 0x1f3c19281cb0f92 0x2820e5c1c70f96 0x12cc0c687090402)) (q (w 0x19c449087cb067a 0x2374482437d8556 0x5c1be86710e5e 0x1f2423e83250402) (w 0x1d7410d82ab0f96 0x71c0dc814b13ea 0xdf63e781cb0e8a 0x63425c88e31031))) (q (q (w 0x11f4155837d0e52 0x1d144fa87c90eba 0x71c0e581e90372 0x1f2c0a583250f9e) (w 0x72e0a589f4838f 0x23742bd861f1651 0x20640ae85a90b56 0x1d143e487a50436)) (q (w 0x1f2c0e5875d031a 0x1f3c0dc81c103d2 0xe9e23e87c886fb 0x1ca4550837d0f9e) (w 0x6e40e5437d8f96 0x1c2410641cb8382 0xe3c2a7840f0fa2 0x143c28987b50a2a)))) (q (q (q (w 0x1d143d2821b16d2 0xaac33883a711ba 0x5c3e781cb0eba 0x7040e1837d0402) (w 0x29a20e1c1c70f96 0x19c20e5c18d0436 0x143c46e820d802e 0x60c534437d8a2a)) (q (w 0x1f440e580a1004e 0x1d1410d82ab0a9e 0x2af4490820c8397 0x13140df80270e52) (w 0x86c23e837d0396 0xaac0a287450f92 0x8420e5c7cb0386 0x86c3948211802e))) (q (q (w 0x9f40dd8745004e 0x70c3e581450396 0x203441087928397 0x2a840ae84610b5a) (w 0xdf60c181990e52 0x118440688130f25 0x9c3948aa102ba 0x1f243d2801706fa)) (q (w 0x72c3ae81450e8a 0x1f3c3e581c70386 0x71e10d85ca8387 0x207a0e5c1f103a9) (w 0x160c0bd41d58abe 0xe9e26b853e86fb 0x7e42a083b30a35 0xee632f8667050a)))))) (q (q (q (q (q (w 0x240c0d081b90c0d 0x3c4386894a8373 0xf0e2dd860681e3 0x67c0f18175102d) (w 0x78e1ec853082eb 0x143a1f2c2010d85 0x166c3c743eb917a 0x1e443cf879b0f32)) (q (w 0x100e45887c887fb 0x17cc4028ad707a5 0xbe40f0440d8ce6 0xac622382b083c3) (w 0x207a025c04b0db5 0x1f32207c017055e 0x2e2c3c84443970e 0x1146149867c8893))) (q (q (w 0x1dba22ac19f097d 0xc4c25244579186 0xf8405483d488d7 0x1ac49b884287ab) (w 0x12140f986ec890b 0x14020f9c2ab00d6 0x42c0f944a595b6 0x42c38e41f39692)) (q (w 0x1c6c15582b503e6 0x2aba085c1f3055e 0xa744b941f38956 0xb9428f808c8983) (w 0x13963998116811b 0x2de227cc493156d 0x674530450d83e2 0x14be2b188708a37)))) (q (q (q (w 0x206229ac5671675 0xbb40464539856a 0xbb62b38bd4811b 0x72a29fc2ab0e05) (w 0x5444ee41cb855e 0x656097819482a3 0x25920fcc2ab03f1 0xabc2d345418ac2)) (q (w 0x152616785d48a8f 0xb120c0c1210301 0xb840464557802e 0xad615a85ac811b) (w 0x294a0fcc56303f1 0x15a40c04559833e 0x157e05a8a828303 0xf4a2b1c0e50221))) (q (q (w 0x122424c4565814a 0x12b625685028933 0x13ea281cb970eb9 0x218426b84ff16e6) (w 0x41e083810889f7 0xf222bac4e11381 0xa4c3b544fb89f6 0xf922bfc8a70d92)) (q (w 0xbe41e843e58406 0x105452d841687a3 0x12f427c84c2882b 0x3ac01781348b27) (w 0x2df43ce402f902e 0x16761dd8720826b 0xf4c3a580a90d6d 0x47434745a787a2))))) (q (q (q (q (w 0x3222d4c0dd0da6 0x1fe433645ab8066 0x16ce536846e8b5b 0x99c02181ab0329) (w 0xc4407c41958392 0x6ae05285d281f3 0x21722ddc2830db5 0x16fe22586d70d96)) (q (w 0x29022e0c2830d99 0x23742de891f1212 0x17561a584008b97 0x1f9a2ebc2550d5d) (w 0x1fcc3df87ed0b36 0x108454f45df8f5e 0xea2f0c80515ba 0xb5426145f18152))) (q (q (w 0x130e0cf82d985b2 0x94c4be83670ae1 0x15415a436784a2 0x2ac59e45f58316) (w 0xd1c1a684b28bef 0xd3617483a6868f 0x19a21d3cb6f05dd 0x48435845618ac2)) (q (w 0x46436945fb8d3a 0x1d9423e87628c03 0x184e553874c8c07 0xbba30ec18d0a71) (w 0x1572092c12517ae 0x2cc09b4621802e 0x2bb45878a710c6b 0x18e62f483688c6f)))) (q (q (q (w 0x18ee26a89bb0791 0x8663ea87810431 0xf2e07283cb0ad9 0x1f343e58403144d) (w 0x1f7c58087a68adb 0x190624684870f6e 0x192e349859b0d29 0x72326c025119d)) (q (w 0x71415346518ff2 0x1f340bc87d0838b 0xd419142a78eba 0xd641f640358606) (w 0x7e2181c47708ea 0x12fa191c8e909e6 0x2e043e44359971a 0x2004156802a87db))) (q (q (w 0x2d44c8810c8ca7 0x19741dc410d80ca 0x12d4534823f0a0e 0x2ce448984c7050e) (w 0xa14184855d0b02 0xfbc27b43b98556 0x12d453483b90a0e 0x2ce44898649050e)) (q (w 0xc241d9855d0b02 0x7e41a582ab050a 0xc4c4c94287898e 0x13dc129834b050e) (w 0x174459c86490cc6 0xa1418483b30aba 0xa1e26381f90556 0x2ae44028ac50f61))))))) (q (q (q (q (q (q (w 0x1572155c7cf002e 0x26c431443099572 0x20f435e43b99112 0x141e2bc862887df) (w 0x141a324c83b1761 0x5742ed46558e02 0x1ec43a887e904aa 0x1cd455c83090b72)) (q (w 0x258a2edc6bd002e 0xddc1f188050836 0x7b412c801c8cc3 0x19e62e883088cd3) (w 0x2d5233ec83d0bb5 0x2f0c2ed468b9792 0x176c4d885068d9f 0x38c5e481108a0f))) (q (q (w 0xa1414987690dbe 0x19e416246e38bb6 0x2f1c55c86e3058b 0x7bc1624679802e) (w 0x2ae436782c58d32 0x1b8c5e380170e6a 0xb1628382c48dcb 0x2f1c00b87351572)) (q (w 0x164407c46f78dc6 0x10b440f854106b6 0xee43b480d701f3 0x1f0433c81ef0d32) (w 0x1b8c37286df0dee 0x2ae43ef87890e26 0x2f1c3e780170e6a 0x1da22c8c5db0cfa)))) (q (q (q (w 0x16041dc86df044e 0x1a643f783090d9e 0x5c0f481ef0c0e 0x1f042c887f70bb6) (w 0x1cd45e389290fe6 0x2f1c00b8ab90cda 0x5c39a8ab9058a 0xc545964227978e)) (q (w 0x195442742c582e6 0x176c33e87cf0a0e 0x75c5e489be8a0f 0x176c55c82770306) (w 0xc242d7822704fa 0xdaa32ac735002e 0x18a436f88f30842 0x195406980eb01c6))) (q (q (w 0x18143e0867d0f9e 0x2ae400b8507103e 0x1c04132862886d7 0x1da4455826d00a2) (w 0x1fbc11385db06d6 0x1cd400b83090b5e 0x1b3c1dc88aa8613 0x25821b5c2270bb6)) (q (w 0xc221dcc36b0cfa 0x1cd41b5869903de 0x149455843098772 0x1a64184882b106a) (w 0x1fdc113827d06d6 0x89e33e87cf0b22 0x1fcc34c838d17a1 0xc245e48aec8613))))) (q (q (q (q (w 0x95400e4309844e 0x17943a881e906d7 0x5c08a808f0c52 0x89c55c805f16ba) (w 0xdac3a843b9978e 0x1fcc0fe85671572 0x1af41dc8bc70d32 0x29c434543098612)) (q (w 0x3ac1d8436b844e 0x89c3c586291456 0x141e03289788773 0x9ea1dcc2270772) (w 0x18a4047878b1456 0x131458188ca8a4b 0x1e7c3f78ab90036 0x60c0478b5d002e))) (q (q (w 0x18a41dc8bdd0f82 0x208c292822703ba 0x1ac411401b8c52 0x6e00d8629044e) (w 0x89c12a8b6d0039 0x1af43a880171572 0x6e00d8bc71792 0x23e0f284a506e5)) (q (w 0x13021dcc05f109d 0x2ae44f444a58532 0xdae1b586bc8983 0x1e2c12e852f0ed1) (w 0x9765e382271572 0x133426385230fdd 0x1f7c3c487f3070a 0x27c43b48667044e)))) (q (q (q (w 0x5c32f85c90fee 0x11941888bc71572 0x25cc04f80ca8a47 0x148c0f982ab04e2) (w 0x9f423182270f16 0xa4c36f801d049e 0x27c43b4801b0cda 0x5c32f85c90fee)) (q (w 0x11941ec8bc71572 0x9dc5a887ee8037 0x2c34074832513d6 0x20143e084190a7a) (w 0x1b7c3b4801b0cca 0x89c3fb829313e2 0x19d4489865f0b92 0x5c55c866d04fa))) (q (q (w 0x7cc184401b978e 0x27e11389f312e6 0x27c2a981bf13e9 0x6c336827d13e6) (w 0x2ae45e388050832 0x26341b5409f802e 0x27c45580cb8ea2 0x2f1c00b8ab90cda)) (q (w 0xe140bd87f2813f 0x5943d840e986ee 0x1b7c147857701d2 0x1c4c3a882530196) (w 0x19b411587df0f12 0x2f1c55c8017003a 0x6e00d809f07b2 0x2f2a04fc5010fe5)))))) (q (q (q (q (q (w 0x32e19282f106c2 0xe343cf8ba70d31 0xee2074c22706fe 0x794252808d133a) (w 0x32c24d815315ce 0x9c1778183096e 0x131426f87ef0fd2 0x13fc30385010952)) (q (w 0x89c3c587e103e6 0x19d448986730c3e 0x32e0f48ab9002e 0x7940a9849b0fd1) (w 0x1e7c34c82f100c6 0xdfc1c680e981d2 0x187c11380cb0fe6 0x7a455c80170ce6))) (q (q (w 0x127c27a809e8197 0x27e00d81e90196 0x4f421484cd1009 0x1a640fa838b070e) (w 0x79427c8063044a 0x1c4c0a9816b03be 0x199c5e387df0f12 0x1fdc55c80170cbe)) (q (w 0x13fc26281f3013e 0x27e00d81e9044e 0x187c04f8bdf0935 0x1fa455c80170ce6) (w 0x7a41138501093e 0xbe43d8409f8036 0x32e04f879f0fd2 0x126c0a9805f03c9)))) (q (q (q (w 0x127c04f884f0196 0x19cc30f85010fd2 0x6c0f48ab9002e 0x13d4074409f844e) (w 0x27c3f9837f071a 0x187c113801b03d2 0x6e55c80170ce6 0x6c3e7825507dd)) (q (w 0x21742228ba8813f 0x6c3e7878b0fc2 0x3a62f8879e8197 0x11d424080cb0981) (w 0x1f3c5e3878b08ee 0x197c2e480170036 0x5f2065cab9002e 0x5c36f865f0cce))) (q (q (w 0x106442e84450fee 0x1f3c55c878b0fc2 0x32c3f987ef0036 0x32e00d87cf08ea) (w 0xc5c3d88a1b01d1 0x89c55c847707b2 0xb8c56386bd0fd2 0x1f843c5801b0f9e)) (q (w 0xc2200dc0170196 0x9740f487f70c0e 0x197c2e4809f003a 0x6c5e38ab9002e) (w 0xe54289401b8ea2 0x18fc2b585d9042e 0x13c4269848b0c7a 0x10400a81b502e2))))) (q (q (q (q (w 0x2b640ed8a47061e 0x19d4405855d0b5e 0xcf41a4867111ba 0x196c508409f88fa) (w 0x3a60fe867a8197 0x99a0bec47d162d 0x16e42c08a490b6e 0x38409b41df8436)) (q (w 0x1ab41cb801a842f 0x25ac23683d2844b 0x44435680a5103e 0x1ab2113c569163a) (w 0x25ac23381150aca 0x2c742b4881f129a 0x34c07086a100b6 0x1ac42fd8225044e))) (q (q (w 0x283c357422593de 0x89e4f785fb044a 0x86c52481cf04cd 0x11b401d86b684bb) (w 0x29435586ad163a 0x39408882270ad2 0x89435785fb0d62 0x1aec054874e844f)) (q (w 0xe344f0846e84e3 0x1ac40548af68557 0xc5e41e86a68613 0x6a1b0c3cd0009) (w 0x7341fb436b8a16 0xe2e20c85ca870f 0xe561ec81b70009 0x168c17e86a30bb1)))) (q (q (q (w 0xcac19e819314d6 0x64e00b86730c3e 0x89a17ec3630809 0x11a40fc433d8152) (w 0xee600b8ba286c7 0x5bc10d82510329 0x65658386f482df 0x2c920d5c0170355)) (q (w 0xb1a1f7cbb500a6 0x5c16042c7802e 0x101600b846e8583 0x13da232c0170a89) (w 0x5c2a14467802e 0xb0e00b82c288d3 0x19d2236c0170ba5 0x5c382446f802e))) (q (q (w 0x126e00b85ea8903 0x2032252c0171335 0x5c4fd44b7802e 0x133600b88648983) (w 0x12c2269c0170c45 0x5c30b44b1802e 0x13d600b8a4689bf 0x13ba20ec0170839)) (q (w 0x5c23044ef802e 0xafe00b82be88c3 0x21d227bc01712d1 0x5c2a344f9802e) (w 0xad600b82b48a17 0x2f82291c0171299 0x5c00e4525802e 0x14f600b8bc4803b))))))))) (q (q (q (q (q (q (q (q (w 0x71a02ec01700b9 0x5c29f41c7802e 0xee00b803a8a7f 0xce2206c0170819) (w 0x5c2f04339802e 0x151600b85ac8a87 0xd6a0ffc01703fd 0x5c18f435b802e)) (q (w 0x151e00b85b2863f 0xc6a2aec0170be9 0x5c334431b802e 0x159e00b86508acb) (w 0x1982143c017050d 0x5c07c4569802e 0x27e00b809e81f3 0x16a200bc0170555))) (q (q (w 0x454088806101c2 0x1646597856c8557 0x9a22d1c25506b5 0x35c21182890962) (w 0xa2610d846c84d3 0x12c6237847d16bd 0x16b63b284b70ec5 0x8542ad82310671)) (q (w 0x119a2adc6210b02 0x8fc2e6446b88d6 0x1d8c5ba8738847f 0x49c11245b38eca) (w 0x16de32c8482844b 0x1aec3a782550511 0x173610d831e8b97 0x26c40d9ca850365)))) (q (q (q (w 0x176606b85248ba7 0x15022edc11b0a81 0x184c37c45e18242 0x275c177832510be) (w 0x1d34503873d0e92 0xc9430984b28bcb 0xed449e890f098a 0x11bc48985e505ca)) (q (w 0x1d2450381250e9a 0x22d22f2c0310e7a 0xa4430f874b0c26 0x1cfc00280310e8e) (w 0x17c639685828bd7 0xdec2ee862d0bd5 0x1cec3a385e50e7e 0x1d3c2f884270856))) (q (q (w 0x106436384210e86 0x154a213c7490e7a 0x12cc26284f3016e 0xb944eb8613064a) (w 0x13b439e8749136e 0x11bc489874d140e 0xdfc39f8a07024a 0xc439e8749084e)) (q (w 0x1b1c21087430832 0x26c42bc86e8816f 0x47e08f86a50d06 0x10843a180b70236) (w 0x10f44eb40b78d8e 0x5fa08dc2e90676 0x1b1c1ec80b70242 0x1bcc2ec40b78062))))) (q (q (q (q (w 0x46442d86a4884f 0x216a215c73d0e92 0x2dc3a2873d0e92 0x184c28a84c0887b) (w 0xf0e22383c313da 0x10423584df0e99 0x15cc26284db0306 0x4f4038855313ea)) (q (w 0x2f413e828f0092 0x7f400e835104ae 0x274c0b483c30e9e 0xfcc22382b113e6) (w 0x1d2439d86e70e8e 0x191c2c383970e7a 0x116c00c842b0a12 0x29c36380b70e8a))) (q (q (w 0x25ac0db843d0d4a 0xf643a1803103ce 0x12407b4041800a 0x14fc25282590176) (w 0x10439c828301ae 0x172439d86e70e8e 0x6421585090b1e 0x1b1c05b874508b6)) (q (w 0x6dc21e86a5014e 0x1d0c01881e712d6 0x20a2020c00507b2 0x1ce408a811100b6) (w 0x2940208683084e 0xf640f3896b036e 0x2dc3a28743000a 0x1d1441b86c70062)))) (q (q (q (w 0x1cf44fe4041816e 0x25ac0db87430e92 0x141ec803103ce 0x176c08f85408093) (w 0x6dc3a180490e8a 0x79c4b586c707b2 0xc400280410ea6 0xf642f087448093)) (q (w 0x1492038c7530d8e 0x20bc3a1842311f6 0x124052807107e6 0x1d4c363873d0e92) (w 0x10601880050082 0x1b12024c233036d 0x104038c73d0e92 0x112c08c86c6814f))) (q (q (w 0x2de35281270e8a 0x1d24090885b0e89 0x2f605b80bb8e7a 0x1b1c22581290e89) (w 0x16c07f40f7817a 0x2a1408740ff9686 0xdc07f81b2823f 0x1a0c3a4873d089a)) (q (w 0x2dc05e86c701ee 0x174c05d86c6816f 0x2dc0938a0a8177 0x282a05dc0bb0d4a) (w 0x1a0c05b80bd8252 0x2c427740b78176 0x2c63a987390566 0x1ec2e481e90581)))))) (q (q (q (q (q (w 0xc406283030a12 0x11dc127873d0e92 0x46435287530526 0x1d1408e8683016e) (w 0x1d1203dc6c70242 0x2ee3638121130a 0x1c6c06988290161 0x188457681110b02)) (q (w 0x11dc1a98357017e 0xc401980bb08a6 0x1d1432484750526 0x474341873d0242) (w 0x1b1c08c86a50e92 0x31a058c0b70ea6 0x16c54286e90116 0x47434181190d4a))) (q (q (w 0x1ee058807b0d8e 0x2c403d830300e5 0x4743a286a50d06 0x1d2436381210232) (w 0x2a14063407b8e7a 0x22c07e811e8117 0x1ba2058c07b00e6 0x22c04e80bb80b6)) (q (w 0x712045c07b0162 0x251407081050472 0x1ec05b80c30182 0x2ec03940b18116) (w 0x26c437440b18162 0x42411a809a817f 0xed405f80e1020e 0x251406180b70776)))) (q (q (q (w 0xbba05fc07b0182 0x7a43a780bf1166 0x14242e482c10772 0x251438d8739050a) (w 0x1d24058804d15da 0x2dc3a980310e7a 0x22c060824f00f6 0x3f45a186e88117)) (q (w 0x22c54280c9013a 0x27405d807300f6 0x1ec0458a850192 0x2ec07d880680e7) (w 0x22e039803300f6 0xcc03d80fb0225 0x1a0a039c08b00e6 0x1ba2045c073017a))) (q (q (w 0x1cdc03d8b590e02 0x1ec0458ad30e8a 0x1cc34187490e7a 0x11d41f8844480e7) (w 0x11dc03d873d0e92 0x1ec093874480f7 0x11ba039c0730d4a 0x28bc43f407b9016)) (q (w 0x27940e084e1029a 0xafc06984168117 0x22c16b82d50eaa 0x6c4f2827d053a) (w 0x189c54a80868117 0xea416d85990bda 0x22f448984c1068e 0x11f40bf83110c3e))))) (q (q (q (q (w 0x1e04090829108de 0x1dec06686cb0ef2 0x217a043c4ed0592 0x14c21c40b189c2) (w 0x2de0f48201035e 0x145404380b110fd 0x106422084350116 0xab4270814d07f6)) (q (w 0x13fa043c5750036 0x2ee2d4808b840e 0x1d7205ec11d031d 0xe205fc6c90242) (w 0x86c15f8abf0422 0x160405f801b11ee 0x16a458781af0c42 0xa8c13e82ad010e))) (q (q (w 0x1aa201cc29d0376 0x20f433b86cb0232 0x53415180390183 0x2ee27080ba8073) (w 0x1de4094808b031d 0x26f2045c4e1000e 0x113451640c38952 0x30e270814d0186)) (q (w 0x145419c83970009 0x4a4342821b0a9e 0x1a345a784e10036 0xab401c808b0186) (w 0x1f2201cc0870176 0x277c0bd8a2f016e 0x27bc516844f089a 0x22c06180390d1e)))) (q (q (q (w 0xe6270814d0176 0x53401c89f70181 0xa4410d83ea8073 0x3343c0875508fa) (w 0x154a045c2ad09c2 0x2ee15184e10896 0x11f4069827906f1 0x22c111832b08be)) (q (w 0x2c3ba80cd0f02 0x153c28a80b1089a 0x5340a5820d0bfe 0xa8c270801b055a) (w 0x5ec5168419010e 0x2c60bf87788117 0xa440bf85f30611 0xf6405889df000a))) (q (q (w 0x28b420c844f0116 0x21c0a682ad0176 0xa0c15f408b8072 0x18bc04a84828163) (w 0x94c2cb85770cb2 0xc6c27f409584a2 0x13b43af86eb012a 0xe427081a90a66)) (q (w 0xab414888bd0c3e 0x3060f6861a8177 0x66401340c582ba 0x126406240c7828a) (w 0xc6c06381af02ba 0x187c0d484ed003a 0x1262062c2ad0522 0x84c06280950482))))))) (q (q (q (q (q (q (w 0x153c28a850f0262 0x14cc27680bb053a 0x187c01c84e10352 0x2ee1568291117a) (w 0xf24066835f06f9 0x13840a684af05ba 0x14b442f859c818b 0x13840a680c982f6)) (q (w 0x2dc34a40cd8f06 0x1e0c27084ff09c6 0x154c2a7851f019a 0x2ec23e8603053a) (w 0x21c47b80c509c2 0x120445287aa816f 0x153c20c80c90f76 0x1f943c0829d0aa6))) (q (q (w 0x53406280b70ec6 0x23dc04382ad09c2 0x2e3c05886d8816f 0x240c39880948163) (w 0x35c09781830f6e 0xa0c29f891f04ce 0xe40d4853309da 0x16042e8821b11ee)) (q (w 0xa4445e861f0c42 0x22c05b80b1055a 0x11f436d40bb810e 0x1454062804a8193) (w 0x252025c4e10a9e 0x6ec1ad89030192 0x1b0436a804b04fa 0x187c45e80b10176)))) (q (q (q (w 0x23dc05b821b0522 0xe40d4853309da 0x6c04382ad0116 0x9240b182468073) (w 0x89c09386008097 0x23cc50a86e8810f 0x22e19b8041087e 0x269c29b8b5b1575)) (q (w 0x284c19284df0966 0x83420c88bd1242 0x1d2c309817f0522 0x1d1402083d900e6) (w 0x22c092874d014e 0xcca058c7490e7a 0x184c25884b30322 0xed455d87390e96))) (q (q (w 0x131c1fd804105de 0x1d2439e81250e9a 0x178c10689210832 0xd2c2128389110e) (w 0x42c1ec807302fe 0x1d1c053874506be 0x265425940b78e76 0x42c3a586130962)) (q (w 0x1d3c2f184c70e9a 0xb94185852b110e 0x14cc39e873b0e8e 0x1ac30740bb8e9a) (w 0x2c438d874b0c26 0x49405d80b70e9e 0xa4430f834b0e7e 0x1cf43a4820d1242))))) (q (q (q (q (w 0x1d0c0bf84250a66 0xf6405387450cca 0x272c2d340b780e6 0x1043328743016e) (w 0xf64039817f0832 0xa442f980a70e8a 0x1cf43a489df000a 0x260c1c8842e816f)) (q (w 0x1cec3a3874b0b4e 0x10407a83d906f6 0x277c1a580a70e8a 0x2ee3a4873d000a) (w 0x4943a1892b08b5 0x1cfc39e8749000a 0xa442f980b70176 0xf64053874502fe))) (q (q (w 0xfec01040c580e6 0xe441d984c08043 0x17741cb80ca8193 0x31430980c9085e) (w 0x1d1c1c4838d0d06 0xd2c02080f50e76 0x1d141ec807302fe 0x1414888bd014e)) (q (w 0xc4c15040c5816e 0x8430980c9085e 0x1d2c062874f0b06 0x2dc3a980bb0e7e) (w 0x1cf439d8747000a 0xd2c02080f50e92 0x1d141ec807302fe 0xa4430f85f3014e)))) (q (q (q (w 0x1cf45a740218062 0x8c428e40318082 0x87c06c851109a6 0x221c32d8589015e) (w 0x106c00c830d0bba 0x5fc024839708b6 0x6614888bd0be6 0x269c19284df0e95)) (q (w 0x1d0c08d89d70e9a 0xabc01887390032 0xf6400283f90172 0x1d14039873b0e8e) (w 0xd1417482e3014e 0x1043a9844f0e36 0x22c47e40198042 0x6433287430042))) (q (q (w 0x29c3a283d900e6 0x11ec1cf86128063 0x1d1433287430042 0x1cc1ec8019014e) (w 0x1d2a045c0310e9e 0x22f430f874d1332 0x22c10689210522 0xb6c2f684290c5a)) (q (w 0xc4058873f06f6 0x1d1c33287430e36 0x1cc1ec817f084a 0xd1400c80a70e8a) (w 0xd72045c73b0042 0x134045833b09ae 0x2c439f83810d06 0x1d0c20c80310e9e)))))) (q (q (q (q (q (w 0x1cc1ec866502fe 0x8405387450082 0x6640080190e36 0xd3c54280fb022d) (w 0x1d1402083f914e2 0x8417482e3014e 0x71a00cc019039a 0x287c123402181b6)) (q (w 0x247c0e382b90306 0x8342de82910af6 0x2e5442a40318436 0x2a44a3404180ca) (w 0x2152026c7450eba 0x33a045c00d0252 0x2b043c940a78066 0x2c617b81e6815f))) (q (q (w 0xce205bc4851731 0xe5c15f85250a76 0xab43a440b98436 0x31602487b88177) (w 0x96a065c43510f5 0x131c23e84b3064a 0x2cac4cf87dd0fb2 0x83401d89210f2e)) (q (w 0x2a406280cb0e32 0x11dc1ec83f50d6a 0x2cdc00287490176 0xb9c247814f0036) (w 0x2ee175814d0292 0x123c4f188431199 0x210a062c49305d6 0x5340a782a50202)))) (q (q (q (w 0x21ec24984950a9e 0x1e5c5ae8b7e8197 0x40405d87c70196 0x153c0a6814f054a) (w 0x32e43d8493092a 0x9b40f481f114a9 0x32c050811300a2 0x3143ec86210b5e)) (q (w 0x1d8415281010882 0x12542a7814d029e 0x78a062c87b0926 0x12441ad817f049e) (w 0x48443d841904fa 0x12542a7829f0dae 0x31405d87c70926 0x32e26384b0818b))) (q (q (w 0x1e5c4cf8ae10f71 0x123c2c9832506fe 0x1c6405d87c705d6 0x5340a4814f018a) (w 0x96c3cb40cd8fba 0x11f42fe832506fe 0xb9c3ee80cd0fb2 0x2cdc38c80bb0f8e)) (q (w 0x3141068921110a 0x2cac0a68149029e 0x5240a78ab50036 0x179c23740bb829a) (w 0x33621b8aba818b 0x2a02067c31d0ecd 0x1bb423e82910436 0x235a06bc6570c2a))))) (q (q (q (q (w 0x289207bcbb5071a 0x3f627a862107de 0x3fe174833b13ad 0x216a080c0bb05dd) (w 0x2ec42e41058176 0x2605d8008820f 0x10ea084c0bb1371 0x2ec33b410b8176)) (q (w 0x47e05d89de8237 0x1b0a092c0bb125d 0x2ec36241318176 0x53605d86f08293) (w 0x5420a7c0bb1275 0x2ec5b841518176 0x64605d837c82c7 0x25020ccc0bb074d))) (q (q (w 0x2ec2ce41b78176 0x70605d83e48377 0x13ea0e2c0bb0699 0x2ec18241e38176) (w 0x8c605d8300840f 0x27c205dc0bb0d01 0x8ce142852f02de 0x121408a864d0b8d)) (q (w 0xb2c058423580d6 0xda211cc771059e 0xb3408a8051018a 0x1db411c80a50596) (w 0x1ec24e40c5846a 0xb2c062871f02ba 0x1ee156877f05a2 0x1cea062c1ad101d)))) (q (q (q (w 0x21b41d2407b80f6 0x8e614b8b56846b 0x54211bc2370445 0x67c0ba89191366) (w 0x5d6205855282a3 0x9263bc81290d0d 0x6d40f881ed0915 0x96e08c853e84b3)) (q (w 0x9e60bf84211519 0x1ec02b80550ad5 0x15a42b28576852f 0x8f214ec07b055e) (w 0x25c2fc423d8c76 0x24741f48369080e 0x2bfc383409780f6 0x1eaa14fc12d0266))) (q (q (w 0x194c0f342a187da 0xa9632986208547 0x262a0f1c23d03c5 0x194c4a8423d80f6) (w 0xabe3298508855b 0x225a158c65308d9 0xace001800b1456 0x194c25b824507ad)) (q (w 0x836329820c8593 0xb2e07682b304e9 0xf0408188890145 0x26e473809b0476) (w 0x1aec051c6530b45 0x9f404d80b30e9e 0x1b7204dc0ed0596 0x2dec08c87cd019a)))))))) (q (q (q (q (q (q (w 0x23bc04d88890d76 0x40204dc2b301da 0x42c20980ff0742 0x2942e540cd8016) (w 0x1d9c2bc80ed0222 0x26e329801b0136 0x92c19383db0589 0x2ee45328adf0076)) (q (w 0x17a43ce87db0fce 0x15ec237880b03ce 0x194c03d874f0522 0x207423a87cc8077) (w 0x201c070809b0832 0x1ebc2ec801a81db 0xc5cf87670f7e 0x201c07086dd0136))) (q (q (w 0x5fa076c65301da 0x194c29240ff8ca6 0x20745c184048207 0x93410d801a8217) (w 0x5fe32980a91772 0x1aec0bf84850141 0x18842dc87af01da 0x96a0bfc74f0ca6)) (q (w 0x110c08541e784aa 0xec3e6410b8f9a 0x2840a487af04e2 0x2c0898b5d00a2) (w 0x26c3df80e102fe 0x2a5a01dc65301da 0x2c01d86970292 0x79a01dc17f0f3a)))) (q (q (q (w 0x3b435d85090b92 0x194c3a7803b0dba 0x9c4024801a8077 0x26c3df87af0886) (w 0x1d3a050c65301da 0x1aec13a827d0146 0xec3b380eb01da 0x3ac0058003155a)) (q (w 0x1aec08c803b0ece 0x122076c6dd01da 0x1ebc05287bf12e2 0x1d9c05080ed128a) (w 0x6c329809b0076 0x26e10384748077 0x75a050c65303b1 0x194c0ed40ed8ca6))) (q (q (w 0x75e32982c682ff 0xb020ecc6530aad 0x194c12541db8ca6 0x81e32982c283cf) (w 0x93211dc653048d 0x1ec46c42478ca6 0x93632989588497 0xa4212dc6530cc9)) (q (w 0x194c23742718ca6 0xace32984808523 0x1772160c07b0ae5 0x1ec2b542c380f6) (w 0xb2e03d856e858f 0x28fa166c6530935 0x194c25b42cf80f6 0xb6e32984c085a3))))) (q (q (q (q (w 0x26aa16ec65316a5 0x1ec21442e780f6 0x194c03d8a3085d3 0xbbe329835085d7) (w 0x13d217bc65309bd 0x194c20e43018ca6 0xc1603d8b6a8607 0x1502000c07b0001)) (q (w 0x1ec0c0430d8ca6 0xc4e32985228303 0x7218dc07b07c5 0x1ec29e401d8ca6) (w 0x5b6329816c864f 0x592199c07b07cd 0x1ec0bb416580f6 0xcde329837882ef))) (q (q (w 0x10320eac65303a9 0x194c2a143398ca6 0xd1632985448677 0x17da1a5c65306b5) (w 0x1ec2a3434d8ca6 0xd463298366869f 0xc721abc6530ac9 0x194c2b3431d8ca6)) (q (w 0xd76329856086b7 0x15a2143c07b050d 0xb121b3c07b0ca6 0x194c07c42c580f6) (w 0x194c04f40f980f6 0x194c0c9409f80f6 0x194c0d5407b80f6 0x6ae32983b88327)))) (q (q (q (w 0x32a07ec65301f9 0x194c06b40cb8ca6 0x2c632980b081af 0x122144c6530511) (w 0x194c01840498ca6 0xde632984b08063 0x156a1bec6530b59 0x194c02543918ca6)) (q (w 0x2e632980b88097 0x33a064c6530191 0x194c13c40cf8ca6 0x896231822484f3) (w 0x285a162c4890589 0x66c2ac43a7966a 0xbe01781508337 0xc7a184c3090f49))) (q (q (w 0x98c076421f843e 0x5140b343a983b2 0xece4b582a2828b 0x3b21dac8df035d) (w 0xa42029c1ef00a6 0x22b21dccad91016 0x10c0e4432f865e 0x22f404a41c984ce)) (q (w 0x7423e82811016 0x23a4177829104e2 0xeee38787db0fda 0x18441e98ad70809) (w 0xf062e485cf0bde 0x1a221e1c2c70ae1 0x2e621e4c05f00d6 0x1c0405b43d391c2)))))) (q (q (q (q (q (w 0x3405982aa87c7 0xae4133400d8e02 0xa942bd8581128e 0x69a155c21b04e2) (w 0x27c1bc41a787ee 0x13c427e8786813f 0xee40df8301093e 0x195c0d18ae306f2)) (q (w 0x1ba40ae81370306 0xa720dfc1af0c2a 0x119428c81b1044a 0x182c095841f06ba) (w 0x89635082af0cce 0xb7c1708a190cd5 0xa7616a82d7134a 0x89420488d303c1))) (q (q (w 0x269437e829d10aa 0x14451d86f5032a 0xa8c15a830112d6 0x57416b88391092) (w 0x4ec25e84c5035e 0x7c4180422585aa 0x18ac0d7815d035e 0x60c37481bf044a)) (q (w 0x4dc16a81a70c2a 0x60c15a41bf8276 0x8960d786150dd2 0x89402880770329) (w 0x6bc0d18ae3037a 0xe641eb41bd86be 0x269416086fd0156 0xb5c095805500ae)))) (q (q (q (w 0x13c03b422585aa 0x7a402881951432 0x18942d7853902fe 0x89433f407782ba) (w 0x12bc42282f90eb2 0xd7c0de84bd00ee 0x4ec16a81a70dd2 0x4dc30a81af037e)) (q (w 0x1ba44b582b50306 0xa8c0c18615035e 0x65641c8a7280ef 0x1de09b807708ad) (w 0x24720d3c457026d 0x51446f41bd87b6 0x22740e34145834a 0x1e0c0cf86ed0dd2))) (q (q (w 0x6c148891315f2 0x14430a81a70306 0x69609b80770dfa 0x3e614980f905dd) (w 0x394322828309dd 0x1bb40c188eb01a6 0x6fe16a82d7134a 0x4da0d2c137034a)) (q (w 0x18e415141bf837e 0xcac422822585f2 0x195c0d281a70c2a 0x1bf403b81370986) (w 0x4ec0ca4293837e 0xe04343419585aa 0xa1427780d316ba 0x2be43c181951092))))) (w 0x1bb414889130036 0x18540d381830526 0x4dc03b81bf0dfa 0xef)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17530678889124769464139782),(2,86),(4,98967590600851),(6,8265073674267048288272),(11,871575679870109442291643645984),(12,14563565622),(13,114),(14,3758489632),(15,1558330689396105290),(16,4243160996958571937803),(19,96768768688296),(20,856725237389638826925274611738),(21,1433654),(23,8670866033785418399822),(24,52895744001403356337938458),(26,8560262141533687586951),(28,139104395567159),(29,16107331696),(32,1008902533597487137),(36,517963990832963606),(37,767611684168065468537604784168),(38,767590531065540951830738436121),(39,15906078861),(41,1360130521329647633),(46,11142887365091176865806),(52,8634071641874379636930),(56,15100780598),(57,442401),(58,12765664863547799822362),(59,94018043166817),(61,9774940824157369249809953751065154881345405730826),(67,123155772538913),(68,1523798),(69,1008886590544592929),(70,139102919499964),(71,1085481321462358158),(74,4126125166682962754164105734556009662746296354),(75,2121223766165842655979432094595885617087930002585692553222),(77,15101190286),(79,20605366676720917908702815054700265506),(80,1360113478899384334),(81,32989040082969),(83,7969822186296669511815),(87,1008919576429928526),(88,47834259308566),(91,13892968582),(92,37783175023969513712836634),(93,15101165762),(94,878281101167304733),(95,1008908581581832225),(96,487302960712060675306353483506986502111266),(97,9335137975471468421265),(98,2150183024433192946639856491315210),(99,102816149790893),(100,517967839459205205),(101,4612203994514123972650),(102,8670956112923583529107),(103,8855274856800871374880),(107,70729023293850447266857015),(110,85771571437601),(116,684626315781218328),(118,1360113478899417102),(120,8634062628076712738963),(123,1008885488951877671),(124,37782621648639761320222746),(125,86322065752118),(126,927820691297132586),(127,53332488683552),(128,116561924391106),(129,517964540790104090),(130,139103321997465),(131,1139534415615557826),(132,9335115471219307643074),(133,106394327572168921727565936),(134,8043618181885793083527),(141,16980385986),(143,119310703411353),(146,995414828553617550),(149,9798991907),(152,98968060395688),(154,1080977167783485511),(155,106664104706182),(156,106664641577094),(157,15234908294),(158,14905419600110310195234),(159,8855310951026751848582),(160,106664238923910),(161,106664775794822),(162,8633913992245505278086),(164,15101083805),(166,123708078530713),(167,98967590625448),(168,1058448728514576526),(177,98967926169768),(178,15052993577442018517068),(179,11275657350),(182,96722330548270654896406560),(183,52174531574135881641439197620817240110),(186,9335115471219240435867),(187,1837530777085706319),(188,563012079788089376),(189,139104395919438),(190,896306371617738378730550288463),(191,1360112928808026126),(192,34155844189827211689476125),(199,107212048482320),(200,9335137998013537468494),(201,83016886444082),(203,10994736881380184383498),(204,1085484072120631472),(205,8670987630975357657242),(208,76473450479738993033724076),(209,128654538801323),(210,94018043166735),(211,94018043166798),(213,1441214007192518703),(215,1425454),(217,86321931534390),(219,76473450376141908490027165),(220,9335137998015013798062),(221,8892375600152152965314),(222,136129065503743931046655107892832507150342),(223,120408000053382),(224,1085466478256726191),(225,128657894252640),(226,1085496716705767618),(227,517946396431958042),(228,1414163272303001611),(229,1360149213027319846),(234,28723617905),(235,175925618933792),(236,175925887369248),(237,175925887434800),(239,1072109273214080734491128037431),(240,103367400792108542871592982),(241,9335137998015014060238),(243,1396146674501730326),(249,16174669993),(252,68726725247035),(255,50031738830877),(259,175925887434784),(262,416),(264,481918149437308975),(267,873792346491412614),(268,123709890977894),(271,4243233054552072863763),(273,12081062034),(274,463918595677175822),(275,123155503128600),(278,79171347406902),(280,15101288642),(281,53175488817531951890484527190117826592),(282,15101223058),(283,139102986330258),(284,842272646657949843),(285,1396146674501828646),(286,2028456387322359838346022978994186),(287,61479310108603576808765418594160222242),(291,1396146124410372118),(292,123158389719073),(293,264949393471234821048244518918),(294,1441220603993653277),(300,37480722140563735369343010),(301,563003285842886688),(302,6369444173129812637842476311650351),(306,86321931640974),(307,1414163272303001642),(308,940939013525403961419945697309),(309,1414162721943142426),(310,11142315338119512449038),(312,420),(316,72543592885088743304986653),(323,2535581007247792588184224021217314),(324,517946396499173398),(328,424),(329,102815814008966),(330,2515266397298923014271456770277404),(331,14351922699557398528015),(333,1135030266030686301),(335,196818420490275),(336,123155503693913),(337,428),(338,432),(339,76171182081785596146475040),(341,4243016879570600337430),(342,563003285842837578),(343,413),(344,30790016974870),(345,481935743771099215),(346,463901001343385614),(351,517946946456313882),(352,1823976541990764550),(353,1824012830304206920),(354,4132543599405718667321),(355,1751918947952836614),(356,6936868843000473018281953585455155),(357,1769933346462318598),(358,4243215057748501389391),(359,255045873156951779398740230154),(360,517972787932479526),(364,15772180650),(365,63779392733266),(366,747805852612901954708832616486),(371,33853944816845430664527916),(372,14942425704640249831496),(373,411077715827796721407849408258558233034758),(374,11806479219253095694365),(375,4026925088),(377,16617195862012337906097615151594356742),(378,563012079787966481),(379,517972787932512298),(382,12765561280205808680975),(384,26391433527334),(385,53332421484570),(386,14942272559708702466054),(387,113813011103938),(388,103371422700264104410153015),(390,563003285641101341),(393,50583642456090),(395,123707540848664),(396,15637995654),(397,15052993577442018426905),(398,62126165450784),(399,481917599077490714),(400,9298212941231439978587),(401,563012082002780192),(403,8782530964222715566986650928168974),(404,13208765035231608365154),(407,13355924648407215857675),(409,30226429398166602210934808),(410,32040223946947669726396443),(411,58830449360938),(412,66194370657973198062354454),(413,65894057930196371574030368),(414,8264825939997686505495),(415,121510666289355),(416,128656686547147),(417,128657491853515),(418,1080959577744703520),(419,199018786078797),(421,4026990624),(422,11437373171306787553299),(423,1010265462141132823407404638240),(424,7870322672225898957079418149060642),(427,25841274978329),(428,9298240006267967348906),(429,1080959577744670752),(432,5570617367),(433,563009333559255073),(435,123314123386406114666217497),(436,1504245711217672206),(437,6644457523),(442,13893132463),(444,517973337956999210),(446,8633913959253377761318),(451,1058470170803519535),(453,8458391237142673787398800298926106),(456,4243233067197262110767),(458,1540350377290588182),(463,1085496717980950733),(465,9298244509317503254700),(466,14228807826),(467,8633913992795529773191),(468,792372901218956279758641651726),(472,1058448728716075162),(473,343),(474,1053944578527313966),(475,1053962723153625234),(476,517972787999858726),(477,4868357695575536308212293714706464),(478,704545),(480,794823699591872109683300106262),(481,247603725516224686323537100806),(484,96216864636944),(485,14698127495),(487,16174678185),(488,12618036865563303231567),(489,932341341341499534),(490,12618009843414642122777),(491,1540278906820018198),(497,13892968601),(502,1008889886260535383),(510,13651644576718465384498),(512,1558296054712647754),(513,1053965465825337440),(515,1558295504352788506),(519,3506223),(520,990912328102002771),(522,120410080493714),(536,85772108693537),(537,837755302798901281),(540,463901001410535438),(548,846816880928945627130434871318),(552,702640715096104976),(554,1062978719843836079),(555,1597518),(556,14161445043),(558,34760011924705551143452694),(559,12765628834750780792858),(560,34760565381070958293868591),(563,1657386792527921200),(564,1711436585662906428),(565,7464206541237453734074509424951330),(572,981886983818403991),(575,194620672491619),(577,112443752373284640605503538),(578,13892968595),(593,503638508409663170661393010583121042931746),(594,1441184319908610073),(595,1621357445551554600),(598,1085497266058690729),(614,32438814507037),(616,277331515939561726010775109666),(617,32989308665882),(626,846779544618819726),(627,1139542662825083061),(628,8855274888140710928435),(629,9298240006267967209642),(631,32989308600346),(635,14020088505352482938909),(636,30789479956497),(641,1008908581313396769),(642,1053955569616691217),(643,1058448728514551943),(645,2213825487468602114080),(646,8855491099951259574315),(653,1085496717980688557),(663,1441220604195176480),(666,1441214007192444960),(668,11142297321521979711530),(671,1441184320109936669),(676,2332724718724998253256490438705158),(686,3800385095994014294027),(687,96217603448967),(689,14698127510),(694,896344759624742161511382515786),(696,14315123789751604543522),(699,15089887040847405711394),(700,14698094739),(701,3449143),(702,1053945129088696474),(703,138550948626493),(704,3547451),(709,3186971),(710,1080977172749623354),(712,60152678570769512752397334941371555936),(714,4612194984015730008106),(715,14794739135668052885538),(717,111829881547431942942285874),(719,10884029392041627942946),(720,11031603344631304355874),(724,123155772473377),(725,7969682573058819367047),(727,3547439),(728,60487216347533177735584826015986638892),(729,108207494769468566795665455),(730,1135039612953886923),(731,120906233110587044828446770),(732,3547447),(733,1053928081825701947),(734,3416379),(735,1139534415615557660),(736,927827290380279867),(737,8670987648569691291822),(738,1135020366264647741),(742,4243233054552609906714),(744,3547457),(746,1558295504352813130),(747,981868287690743863),(751,13651671607113128214578),(756,3514703),(761,3449175),(766,13356005721448725102666),(769,1053944575104409658),(770,3514715),(771,139104396075184),(772,13318999609771288756258),(773,9798991973),(776,3514721),(777,128650578780214),(778,9798991974),(781,59485224696296469153607600217912557602),(782,91277847448039477437923375),(783,3449191),(789,131951194325104),(792,9298001285247925452954),(793,120409074057386),(794,873792346222944390),(795,1085474174569488529),(800,24832065637),(802,85771705958428),(805,916146356544809116451188654096),(807,13892968618),(811,128652659441770),(817,1441220604195176496),(823,16174678125),(838,981863890114265121),(840,856730678146176996341057290266),(886,102264380375098),(889,1843293),(890,113259496652878),(894,119856566419546),(896,13892788359),(900,9298240005718076661856),(904,1080992567254663265),(906,14698537165),(921,103366643605651),(940,108202661326189092844003375),(958,9298140883638609731611),(1022,113813010899089),(1025,1053965467771551777),(1028,594245071879327059109264850984),(1029,3481959),(1034,129206509478030),(1037,1441214006924009504),(1038,8855419025868775497821),(1043,103366643884202),(1044,102814740168758),(1046,247605539200129040543652315146),(1051,16980386011),(1052,1139543212648317130),(1053,15101141145),(1054,1843353),(1057,13892968602),(1058,9798991958),(1060,138548264091772),(1062,1099005867528224921),(1066,123155101302880),(1067,837755852756664378),(1071,16175169737),(1075,3481903),(1076,131951059410991),(1083,8634067138824843673804),(1088,1058470171877425195),(1089,113811198787734),(1092,12550611091),(1093,120409073827982),(1094,102814740168794),(1096,1080983767000760399),(1101,131956428898358),(1103,123708951339183),(1104,13423403142),(1106,981847947531182163),(1108,102265051201597),(1115,13893157009),(1117,83572547854352),(1118,3449203),(1119,132502963200105),(1123,119852807610407),(1130,1135039062526771324),(1131,123151745146919),(1133,837748151007264784),(1134,3416435),(1135,1053944579131490446),(1138,1139543211708489904),(1140,68723436552224),(1142,1261591),(1144,13893189807),(1145,13893189767),(1146,13208332681418425950255),(1147,227),(1152,131956429406352),(1153,1139543212648317098),(1161,3481963),(1167,11585073225236054728730),(1168,3416427),(1170,13355960682153647882282),(1172,62126433886240),(1173,13892722759),(1174,134702725243050),(1176,1008892086827352125),(1178,71032730812578757584838706),(1180,981870490875019297),(1183,1053965468308422689),(1185,128104917229738),(1187,11437499272096421175318),(1189,1053962723422486682),(1191,9335151511563212128460),(1197,8633923006042299809964),(1198,104579721136910600143331354),(1199,1139539913509298381),(1205,3514711),(1206,131955220553782),(1208,1843289),(1210,13355827335),(1211,680124364347875382),(1213,129758143275051),(1215,129207717552333),(1219,16175169705),(1220,11806425144171730042905),(1222,53330005327897),(1223,130305953980587),(1232,14905419600110645796898),(1234,120410617757883),(1235,1053944571010342955),(1238,1058470171877425322),(1240,10268844167),(1241,102816485294234),(1242,221207),(1249,9298140877039728304144),(1251,132506990485703),(1255,9335106446426121814170),(1256,102815746965650),(1260,1080987069697179706),(1261,130306826453197),(1269,1058449279075868826),(1270,1139544862318362829),(1271,123155504037921),(1274,103366643843242),(1275,16980385949),(1276,247606446115881703097323814922),(1280,120406792102030),(1281,96218677100678),(1284,13892796561),(1286,131955220594785),(1290,120960977551507),(1291,8633913992795529773222),(1293,13893157039),(1300,1135011021960085660),(1301,106664641618054),(1305,873794544776364166),(1306,981868288160776225),(1307,8043708243427744768027),(1310,7505070975485792990906023131537458),(1312,111829918476942290041921591),(1316,11437499272096421175334),(1318,5792975779010389852296),(1320,139104060137653),(1323,120410684416142),(1324,139102919409821),(1327,119857036320858),(1332,68723436568618),(1335,11745280135),(1336,11745304711),(1338,927843787484176442),(1339,927821796580663313),(1341,1008919578711826490),(1347,1008891537675518010),(1348,1080977170065571857),(1349,927827292729384988),(1350,1080983771161567322),(1351,203417369329699),(1352,96217066496016),(1356,128657558978707),(1358,873796744336490630),(1361,927825093706129432),(1364,14496301110),(1366,106664641642630),(1367,132506721837225),(1368,1139544862318485692),(1369,8670987648019868377263),(1374,13355929156955920621615),(1376,927825092632322126),(1377,8634085116382599127127),(1381,1053962173465305230),(1382,7158183480143924879494),(1384,15101288605),(1388,13208386729564038815782),(1391,108202698242195238399959087),(1394,1135020364117237831),(1396,1053962173464821894),(1397,1008892084880908347),(1398,11745280145),(1400,113811198763143),(1404,109412029908202684592807978),(1410,1135020365459718257),(1415,132502896590993),(1416,626468389197028844303149056134),(1418,120410617364555),(1421,1139513522210095258),(1423,129207314800815),(1426,113254932537383),(1431,8265123242997524987979),(1432,8265123215512351850589),(1439,84672462856327),(1441,84672664182919),(1442,8043618171438351753274),(1443,8855220876283479179404),(1446,1139540462795194525),(1447,139101241565341),(1452,10537345171),(1454,11745312913),(1463,16174882992),(1466,108203104088588605979025455),(1475,1080947480969617497),(1476,1053965468308422745),(1479,981870487519322139),(1480,1053955572166959210),(1481,9298240006265819512966),(1484,113811198722182),(1485,113809789468817),(1486,102814740168732),(1487,1080966725309087856),(1488,1139531116342124698),(1490,842258351462817825),(1498,79167991635984),(1500,131948911910951),(1521,12765664862997775466522),(1531,13892796551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe411283ff0161 0x34c08880a5108a 0x65630a828509de 0x19140ca89f70f19) (w 0x1de414986ed03fe 0x6940df86fd00ee 0x1de0c18137034e 0x1da0cac4e90e9d)) (q (w 0x16e412341a58016 0x91a0d3c8d7054a 0xba409e41bf82a6 0x1a6c09487d083ff) (w 0xa762bf82be8527 0x21a216fc0771359 0x6ba170c1e909fe 0xec31542e9961e))) (q (q (w 0xafc15c828886bb 0x81610281ae8513 0xc041d4803d059d 0xa942d782af0b92) (w 0x44405986568733 0xea407086568753 0x99a1d4c9b101c3 0x15c41a881850482)) (q (w 0x94415c8327052e 0x9062d782bd04a6 0x200c09083a90db5 0xab21d4c463127e) (w 0x541684335866a 0x11419b40158026 0xbe415040438086 0x1d641b5824687cb)))) (q (q (q (w 0xb343a5436b82ba 0x1b4a1f3c73f0e86 0xddc16143e98882 0x5460a881ae87d7) (w 0x17cc1f7c0490891 0xfc61f382710152 0x5ba0f9c1f3035d 0x39c11c416f856e)) (q (w 0x31e10080c681cf 0x83446e81950bbd 0xabc2e482328403 0x5fa119c20d0b7a) (w 0x12a11cc12f025a 0x1434050404b8b3e 0xeac0bb43f382fe 0x15dc18d834e82ef))) (q (q (w 0x169212bc37704ae 0x624133431b8582 0x4b40e5870e8757 0x1ed45978be287ef) (w 0x133c25a43f98f96 0x16c424143fb8312 0xa042bb86430cba 0x101613888bd04fe)) (q (w 0x6d60c481b50969 0x10140b8816b0771 0x102623e834b003a 0x1e0436c814d0d6d) (w 0xfa621a83e8881b 0xa8c302842105f9 0x1a9c082876a85fb 0x7ec0eb41058eaa))))) (q (q (q (q (w 0x2340db41d784a6 0x2520dbc27d1152 0x7ee23e8409036a 0x105e3eb82330fe1) (w 0xeea20dca690fd5 0x276c2a641fb83f6 0x144c28a838f129e 0x165438b441d8a1e)) (q (w 0x4ce09781330e16 0x1d4a1d4c3a90f95 0x1d343a789a70b2a 0xc9417b44258c26) (w 0x109e1bf8b2485ef 0x27a031c063011d 0xbfc12544298196 0x128410e82130852))) (q (q (w 0x5742d9824706fa 0x1ce43b186eb0ebe 0x9c430f857b0eca 0x1d6c0f0875685ff) (w 0xece1d984298ec6 0x4402c82cb0b09 0x237a01ec03d00fe 0x166035848507a6)) (q (w 0xb2e3ad895d0ed5 0xdb21e9c3970559 0x23d424f82f10b6a 0x10ae30185b30ec6) (w 0x8541c883ff04d5 0x87a10ac2a50b02 0x85409e82cf060a 0xde425c84cb0662)))) (q (q (q (w 0x248437387470c26 0x1d2c0af8157041a 0x57e1c08bb482af 0x1b7210ac1e901f9) (w 0x163454687f504d2 0x1604151860506fe 0x87e1578667054a 0x2c003807705b1)) (q (w 0x9a621684f680ef 0x144a135c8f1035d 0x2c5419b42cf88fe 0x9c445e8513071e) (w 0x1c00582de85b3 0xcc61c5810285bf 0x10721c5c0d30205 0x2a421443918436))) (q (q (w 0x29c45c943ff8d4e 0x2ea20ec579035e 0x67c0d7442d838a 0x19603281ae833f) (w 0x6ba036c1cd00d9 0x80c0d741e583ca 0x68e0e681a28407 0x6ba105c1cd0415)) (q (w 0x1ac0d7405f80be 0x7760ee81ae80d7 0x6ba217c7fd035d 0x286c0d744359406) (w 0x10ee51981ae886f 0x6ba21ec1cd139d 0x29c40d7437586ea 0x110e55981ae887f)))))) (q (q (q (q (q (w 0x6ba222ca91035d 0x2bc40d744479106 0x112e57681ae8893 0x2d1a1d3c3a7035d) (w 0x7340d0444d839a 0x113e0e685c28343 0x6e2229c1cd1621 0x7342be41b9839a)) (q (w 0x11964a181ae88b7 0x6ba236cb5d035d 0xec40d7446f93d6 0x66e0cd81ae8763) (w 0x256a23dc843035d 0xac0d7447f839a 0x115622a81ae8057 0x3c2013c027035d))) (q (q (w 0x73409f40f1839a 0x12062af81ae827f 0x6ba1a2c1cd0689 0xbc0d741c18382) (w 0x7360e6835a805f 0x6ba1adc64f035d 0x4340d744858c6e 0x122e28381ae821b)) (q (w 0x6ba0efc1df035d 0xc40d7408f811e 0x31e06381ae8063 0x6ba247cb99035d) (w 0x285c0d740418082 0x124e55781ae8923 0x6ba0a2c145035d 0x227c0d7449594de)))) (q (q (q (w 0xf8e1f181ae8933 0x6ba1e4c3c9035d 0x18c0d7449b963e 0x16602c81ae80c7) (w 0x6ba05bc0b7035d 0x1c0d241af8596 0x1e40118318834b 0xb2e5ac86148047)) (q (w 0x1bb218cc38b0221 0xeda24ec43f16b2 0xc1409e44a981ca 0x54c0f481e48963) (w 0xa942dc8a49003a 0x12f602f8900896f 0x27ba260c0410875 0x1302261c0b70e02))) (q (q (w 0x121421f80dd16b2 0xbba06ec127044e 0x2b416044c784fa 0x9061a682408583) (w 0x3740d282e90491 0x6965ac85a881bb 0x1de421f848510aa 0x79c052844a8493)) (q (w 0x7f40f2868502a6 0xa942dc801d03d2 0x9541f186a683cb 0x122174c06b03ca) (w 0x5941988305015a 0x126c2bb813d0bae 0x5bc17783850502 0x9441f186b30d3e))))) (q (q (q (q (w 0x75c17484b704aa 0x160415785c9041a 0x12bc00d8005054a 0xf8c35d404980d6) (w 0x1243b384b704aa 0x1ac2024c06b0036 0x1d7425b825507c6 0x12600d806b0092)) (q (w 0x12dc0fe837f0791 0x85c4d642e9803a 0x111210bc5630222 0x85c059843b14ee) (w 0x5bc1774217887e 0xa942c087950b82 0x23dc257821706fe 0x954551801b05d2))) (q (q (w 0x1aea174c01b05d2 0x4d431583d5087e 0x144ec82e90076 0x1ac209ac2a312d6) (w 0xba6026816d042e 0x1ac4177821715d5 0x1f34174825502de 0x12409a875d0f8a)) (q (w 0xa942e485b90b02 0x23dc03b84af055e 0x140a024c0050036 0xf8c06980a50512) (w 0x6c035847b022a 0x112c2d441358092 0x130401d80b3042e 0x9544a34217887e)))) (q (q (q (w 0x85c113833d0a06 0x1dc15285b9026a 0x124002801b11ee 0x4bc05682ea8093) (w 0x57429c8247069a 0x31210bc261026b 0x1d8c21c8539007e 0x1c1c25140c58dd6)) (q (w 0x31410d8281026a 0x24a40eb831d0456 0x16bc15785c903e2 0x9c445e82a50b72) (w 0x3c06d82c6826b 0x29241a683510662 0x1d9c5dc87bf0c56 0x190409a870f0076))) (q (q (w 0x12bc47b844f000a 0x16e42d7820d0a66 0x6c13888bd054a 0x121c287400f8092) (w 0x2b7c3ca40db891a 0x1409a84890fa6 0x986138861f0a66 0xd34174c0ad058d)) (q (w 0x91c1a8855d000a 0x2ee43ce81951492 0x1c3c3ed87e70ece 0xa942dc85af04c2) (w 0x124257800f0036 0x65c040831a801f 0xfc008812f035a 0x14e4524823b03ce))))))) (q (q (q (q (q (q (w 0x128a040c15d0872 0xa04524827f02aa 0x2043b187070436 0x4fa0aac1f10356) (w 0x13c03c80d1013a 0x4042268037006a 0x127c298851f001a 0x131426e846700de)) (q (w 0x14e40288183097e 0x1dc08f81f10872 0x614251400d92be 0x1c1c10d803584ce) (w 0x944113800d0ec6 0x93c12a82b904a6 0x172429984af02aa 0x16e42d782af0c8e))) (q (q (w 0x22f432082a50b02 0x23dc227800f04e2 0xf4193400d8092 0xd341238331057a) (w 0x6543df81291492 0x1f3438787671772 0x23dc2278641001a 0x22f415285b9041a)) (q (w 0x3c1de804904e2 0x6aa006c01b06be 0x15c201bc1f10102 0x61406d824705d2) (w 0x94453d821b069a 0xfc097803704a6 0x12bc0ae84390a72 0x94401a403d83e2)))) (q (q (q (w 0x86c0aa82b904a6 0xf43b187070fa6 0xd61de8533095e 0x1e7401ec2411491) (w 0x1c3c3ed87671772 0x16bc15785c9006a 0x22f415285810b72 0x3c1de804904e2)) (q (w 0x1a12006c01b001a 0x740f281fd00be 0xd612a8104801f 0x3603b811b0019) (w 0x24a40eb82510189 0x1d7c3b380cf03e2 0xa942d782af0b92 0x12609a8004807f))) (q (q (w 0xd341238011058d 0x128c2b8815d0872 0x724133812f030a 0x55415c825304a2) (w 0x86c06d83bd03e2 0x1a9c1f1858c8023 0x1d743b3800f04aa 0x9541f186be809f)) (q (w 0x1be03584b70466 0x22f406d800d095e 0x1e6027821b04e2 0x12dc0fe805f0d35) (w 0x8cc46a4081803a 0x9c445e80db00f2 0x13c10d800d095e 0x36c0bc8048809f))))) (q (q (q (q (w 0x1e610d8271117a 0x29404ec0d31735 0xa141238345057e 0x3403c87f51772) (w 0x16e4257803f0436 0x107c06f40c5854a 0x134403f81f904d2 0x7ac0f682510b16)) (q (w 0x91c1bb855d057e 0xa14474852f06a2 0x1c3c3f38bb90f3a 0x36c06280790fea) (w 0x199c2d785b9117a 0xa94138821b0b92 0x13c153803f055e 0x11b2027c00d095e))) (q (q (w 0x4a421f868510ae 0x3163ae8503017e 0x1ac23d80d30061 0x212402f82648063) (w 0x34621f82930dc2 0x44409ac0b30081 0xafc0c180d3086a 0x10fc068828514d2)) (q (w 0x86c0908127044e 0x44c09a89ee81a3 0x34c09ac46d0222 0x3443e88285057e) (w 0x346027800d018a 0x1bb408f80b5014d 0x9942c68755102a 0x1a14127843900a2)))) (q (q (q (w 0x1d9c094803703e2 0x1d743b18503017e 0xabc2e4804f095e 0x34415285b90b5e) (w 0x172400887f4814f 0x16042dc85af055e 0x4fe13888bd054a 0xb1c30c839b059d)) (q (w 0x5740ad85770ae2 0xac4123825304a2 0x4bc0c280d311da 0xa1453482bf0392) (w 0x29c10d80db027e 0x9c42dc8581117a 0x13c1de80d1054a 0xc5a027c00d095e))) (q (q (w 0x1d9c00780a784aa 0x20f435f400f809e 0x8cc3fa808104aa 0x86c13888bd01b6) (w 0x13c00684af001e 0x20624c80ba801f 0x1d5420e8ad10865 0x44420c838a81a3)) (q (w 0xffc05283f508e6 0x3440aac75b0766 0x1d9c0ea896b0102 0x13c00687550ed6) (w 0x202068c00f077a 0x1dc05d408186ea 0x78452f417992fe 0x11b447681110862)))))) (q (q (q (q (q (w 0xafc0698a37171e 0xa8c4b583bd0afe 0x2e44da81e0832b 0x1e043c6876f0eea) (w 0x25ac0bc81950292 0xef406880810546 0x3e027800d001e 0xd3405681c9058d)) (q (w 0x14bc040c351048e 0x1c3c5dc8005050a 0xabc2e480790fea 0xa942c085b90b5e) (w 0x22f401f821b01b6 0x3c00684af04e2 0x1d9c0538036807f 0x16bc15785c90ec6))) (q (q (w 0x231a01bc2a50b72 0xc141fa84730432 0x5740ad813d0d6e 0x91c12a825304a2) (w 0x61406988ed0562 0xa1453482bf025e 0xdc10d80db027e 0x9c42dc88bd007e)) (q (w 0x12bc027800f054a 0x25ea006c01b001a 0x20f4219400f898a 0xfe38a80ba806f) (w 0x64201bc149006d 0x13e03b835f12be 0xc94052845d0009 0x10dc135844705e2)))) (q (q (q (w 0x1d6c0d7841f01a6 0x1dac15186050936 0xcd2053c8f7009e 0x141cb810307b6) (w 0x1d6c20f825b0622 0x1d743b580a7089e 0x13c1af84af0ebe 0x1ba053c00d11ee)) (q (w 0x9c445e821b01b6 0xb1c0c5802080df 0xd44002834d015a 0x1f0c0ae8a49048e) (w 0x16e42d787170fd6 0x22f410d80db054a 0x2b4002402184e2 0x15c4123807f058e))) (q (q (w 0xafc0e4812f039e 0x29a40f581ed04a2 0x84474852f050a 0x86c06d806f089e) (w 0x12bc47b804f014e 0x16e415785c9001a 0x9c445e82a50b02 0x94c10b406f8036)) (q (w 0xbbc00e85390456 0x1fe15285b90b5e 0x18e261820500c5 0x1d743b583d30eb5) (w 0xc9446d8370814f 0xd7c3ae80a70252 0x27415f40bb877a 0x28d4346828514be))))) (q (q (q (q (w 0xab400781f8813b 0xef41cb821b14d2 0x2ec010809d083e 0x18c47b804f089e) (w 0x69a007c00d00de 0x3c14282bf136a 0x113c05d821b0042 0x1bc03188f7009e)) (q (w 0x10b2007c01b001a 0x34007835f08ae 0x9f42908ab0801f 0x181c133820302c6) (w 0x422027c9030306 0x1dc1cf84d510be 0x1be2258a7480c7 0x1bc05a80b30dd9))) (q (q (w 0xa8c4b583d50d4e 0x1d743b1875705f2 0x1e82037c005001e 0x9c445e80db0466) (w 0x121435f409d8436 0xe04572869b07aa 0x36c04e82330fa2 0x16044b588bd009e)) (q (w 0x12bc15282a304e2 0x86c002807711ee 0x1be007800d00de 0x292414081590aed) (w 0xd9c12a80a3094a 0xa942dc82af0b92 0x86c13888bd01b6 0x2ee21f82ca813b)))) (q (q (q (w 0x92411382550099 0xef415285b901ba 0x13600d800d00de 0xf4400e83db0589) (w 0xdec280854903d2 0xddc02b8055093e 0x1d8c3ab822515be 0x25ac27686eb0ebe)) (q (w 0x156138861f0546 0x29241a6829706a1 0x1c5c3f5815d044a 0xb0412340578f42) (w 0x62c0e789a1069a 0x29a44748251025e 0x86c06d80570a5e 0x16e42d782af0b92))) (q (q (w 0x1be13888bd054a 0xc9403780550eb9 0x6e40078005070e 0x156026800d11ee) (w 0x1bb41b4805104c9 0x3941c38b43064a 0x2fc3ab868505f2 0x2fe1de88f70ec6)) (q (w 0x60c25f84c506c5 0xe1c192805714d2 0x16bc05f821b01b6 0xa8c2f482a50b72) (w 0x4a41de8271117a 0x23dc0dc8127044e 0x154006800f009a 0x2ac000810280af)))))))) (q (q (q (q (q (q (q (w 0x10a420f832d015a 0x1d5c3ad876b014e 0x12c446340018dd6 0x91c129825102b6) (w 0xafc06988ed128e 0x29a4142812f030a 0x1904000821b0042 0xa942dc812100ae)) (q (w 0x9c445e82a312d6 0x23dc0dc8055077a 0x6006800f009a 0x1f143c988d70079) (w 0xef4000875d0dfe 0xa942c085b900aa 0x1d5a000c00f009a 0x6a01ec7630eb2))) (q (q (w 0x18c0f140018002 0x1563aa8230809b 0x2940a68b450631 0x1543ad842907fe) (w 0x1d54002804d0ed6 0x23dc000800f001a 0x15e151896b009b 0x5242bf877d057d)) (q (w 0x13c119878d0462 0x22f402b821b01b6 0x12bc15282710b02 0x13e00688f70002) (w 0x2d1404b851708d1 0x2ac0a683150afe 0xe5c16680a9015a 0x1543ad842907fe)))) (q (q (q (w 0x1dac0028adf05f2 0x1d7c3aa87630eae 0x6e400084630dd6 0xabc33388f7001a) (w 0xa8c302896b0bd2 0x3c02782710c3e 0x1bc192838680ab 0x23dc00681b9000a)) (q (w 0x6c007804f00aa 0x25ac0ca804c809f 0x23dc0bc81e30546 0x34000804f001e) (w 0x13416f8148809b 0x3c47b800102f2 0xa8c4b58154809b 0x86c49a802080ab))) (q (q (w 0x23dc0f1804d00aa 0x13c0bc83bd001e 0x600d800d0002 0x9fc0b5812d0095) (w 0xd2c00e8a490502 0x22f406d82a50b72 0x11b2006c21b04e2 0x11e4236400f81a6)) (q (w 0x2122010c4310896 0x1a6a025c43f16b2 0x76a026c6e1023a 0x13e2e881df03d2) (w 0x71c15d81d3064d 0x4b408880d309a6 0x2940558a4901b6 0x9c415885b9117a))))) (q (q (q (q (w 0x15610d83bd054a 0x16e42c0825d0cc5 0x91a02bc2850ba2 0xc5a031c0ad02b6) (w 0x1d5401b406f8146 0xfec1c481fe806f 0xde2053c3230a32 0xd6c0c183730652)) (q (w 0x9c430f89d900d6 0x1d9c3b286030ec6 0xb40a240bf8002 0xdcc0e380d3088e) (w 0x4035835b0306 0x37638887ca81a3 0x42613888bd0721 0x120c1e3822f128d))) (q (q (w 0xc44161865b000a 0xeb420c80ff068e 0x16e4289850f0212 0x36c1068921054a) (w 0x14cc13888bd0436 0x48423e8a0c8243 0x1334128823e8243 0x42422083e902da)) (q (w 0x48437f87cd0806 0x36c15785c901ba 0x413888bd0436 0x37605f80d10a66) (w 0x20c0fb827f0785 0x741a5812d02c2 0xa942dc8a49128e 0x9c445e821b01b6)))) (q (q (q (w 0x20e15785c903ae 0x1ae436d843f01c1 0x1f943de809d0302 0x1f2c38587ed0f36) (w 0x9c445e821b01b6 0x9c445e83fc81c3 0x1f9a084c21b06fe 0x248430f870f03f6)) (q (w 0x22f410d80db041a 0x166c002412184e2 0x48408487c90f6a 0x14cc06880dd01c2) (w 0x86c0008271117a 0x39414e40dd817e 0x2940df40e181a6 0x40358447076a))) (q (q (w 0xc9420c841081cb 0x29c3d041098a26 0x248423e850f06fe 0x22f410d80db041a) (w 0xabc2e481d704e2 0x29e20b8133141a 0xeb44048311069d 0x143c12882530aee)) (q (w 0x14bc0da83770a26 0x1fd41dd879d08fa 0x1724053870f0fce 0x83449082af0c1a) (w 0x105c13888bd01b6 0x38415285b901ca 0x2fc00080dd0436 0x15b408481f8814f)))))) (q (q (q (q (q (w 0x29c38487d10806 0x248413888bd01c2 0x2fc10d8001041a 0x34405f40a781ba) (w 0x27402586be81a3 0x1fac3d087c3043e 0xafa04ec001082e 0xa1419189c3001e)) (q (w 0x344099809d071a 0x2fc00080dd014e 0x164400080a70402 0x37405380d1082e) (w 0x41068921017e 0x34c0528288813b 0x12f4053c1150226 0x404e80c500b2))) (q (q (w 0x27e205fc837013b 0x7dc41640d1851a 0x3441a582ef04a2 0x1dac06585fd008e) (w 0x1d943b381d7017e 0x17243af87630c06 0x41068921055e 0x16e407080e481bb)) (q (w 0x2fc06e821b054a 0x1fac17a869281cb 0x11b420b8a3d0213 0x22f410d80e501c2) (w 0x37400080bf04e2 0xec11a894a827f 0x2fc07280e1027e 0x2fe04e800101ba)))) (q (q (q (w 0x155202cc00100b1 0x117c20c84f3098e 0xe7428a807b0086 0x1814289850f075a) (w 0x131413888bd0546 0xcac25984c90996 0x101a03dc20d1242 0x15dc021845f02ee)) (q (w 0x132c03d8213105a 0x1d5c57c832b0966 0x2484151860500b2 0x1d8c3af86eb041a) (w 0x2fc3ad87650c06 0xabc2e4876703ae 0x7f417740438002 0x1d5c21780d10d0a))) (q (q (w 0x17f40be8325008e 0x75c021876b0196 0x180c3b287670eb6 0xabc2e4875f0ec6) (w 0x2fc000820d1242 0x11cc18581068087 0x2b41ec83af012e 0x290416680a90156)) (q (w 0x1417c81e1072e 0x1e0c3cd87e50f7a 0x18144b585e90e16 0x86c06d84630546) (w 0x11e0008271117a 0x93c2eb849f1099 0xcbc17c8083092e 0x145400283fd0b36))))) (q (q (q (q (w 0x187c23e85130a1e 0x8344908271117a 0x1064159407b8436 0x141fa8473114a) (w 0x1e643dd82550d6e 0x164023807b001a 0x404e80bf0086 0x11c09087ec808f)) (q (w 0x11e02180010a66 0x1eec084800f0171 0x27403d80050fd6 0x11c05f8059082e) (w 0x2fc10080430002 0xc401b400f8002 0x166c122837c8063 0x1d6c1d9875705f2))) (q (q (w 0x10e00087630eca 0x11e44883830c95 0x1ee1fe80a700be 0x80401880430436) (w 0x413888bd106e 0xc600783bd013a 0xde00780370139 0x9445c882871609)) (q (w 0xd744a38133057a 0x11b40888065014a 0xa942dc80e1014e 0x22f402c821b01b6) (w 0x3c018803704e2 0x1ec10040318002 0xdc10d80590062 0x9c445e800f077a)))) (q (q (q (w 0x8742db400f8002 0x54018c24b0b2e 0x9441f981cb035a 0x33c0ae84a10a6a) (w 0x180c2d987650ece 0x1724375875f0ec6 0x187c15285af055e 0x3c0008271117a)) (q (w 0x36c02487ec806f 0x3c01b88bd0436 0x2922024c00104e2 0x8440ae861d056e) (w 0x2d34463407b8436 0x4f40ad84c5060a 0xc740eb81cb08d6 0x1ec3f388a903e2))) (q (q (w 0xfdc13e827f0502 0x1240c685cd0422 0x172401b821b01b6 0x16e42d782af0c8e) (w 0x3c13888bd054a 0x8a416d40378a66 0x72c1e6824b0a26 0x23d425080ad0156)) (q (w 0x1d943b382ff02ba 0x1d7c3b186030b66 0x22f430f82a50b5e 0x126007800104e2) (w 0xabc2e480110fd9 0xa942c085b90b5e 0x3c0008271117a 0xdc1de80490a66))))))) (q (q (q (q (q (q (w 0x17344da82aa8023 0xef40248011031a 0x1d5a008c00f006e 0xc941b2805106de) (w 0x23d42fe83f305e2 0x1d943b3876b02ba 0xa942d787630c06 0x83449082710c3e)) (q (w 0xde008800f0002 0x3c00080790fd9 0x1ec20d4049806e 0xef203cc21b031a) (w 0x15c142815d0102 0x1c2c3f887e50092 0xdc10d80db00f2 0x160445e800f0022))) (q (q (w 0xa9413885af0b72 0x6944f7400f8002 0x46053805f0082 0x4bc1fb4037818a) (w 0x2341d28ba08093 0x3e007801a8103 0x112c23680b301e5 0x1a5408e86da8107)) (q (w 0x1a6c09186be811b 0x12e025804c813b 0x8e2808023116d 0x1360a981e90921) (w 0x16fa047c1e9011d 0x20ec23a8107017a 0x20dc0108083021a 0x184011402193ee)))) (q (q (q (w 0xf449586848047 0x1d8c301812911ea 0xef402a875d0107 0x46408240b98002) (w 0x2f629989f70d92 0x5a405fc2130529 0xe9c0a981670476 0x740f481b10922)) (q (w 0xe429980010696 0x16e4007875f0dd6 0x95400d80cb854a 0x33e07a849d0d4e) (w 0xc3c068c609094d 0x59c1be8ad902d2 0x7a424883a702a6 0xd2c00e828f0516))) (q (q (w 0x1d7c375803909da 0x9c430f87630eca 0x37600780010036 0x121417781f50d09) (w 0x95404a86a7051e 0x22f400d860301ba 0x43b182710c3e 0x1d7c375853309da)) (q (w 0x33c364800f0eaa 0x6c40f680be819f 0x16e41a5801d0476 0x7ac29c40bf854a) (w 0xa2c06040e1830e 0x2541a5801d017e 0x14cc00784ed0c06 0x187c0ae875f0dd6))))) (q (q (q (q (w 0x16bc0708271117a 0x43b28763054a 0x33e067801b017f 0x252042c08501bd) (w 0x13400e40df8756 0x16e401c80011492 0x1412026c00f054a 0x1ae4242869507c6)) (q (w 0x3c00087830f96 0x101406f40e584aa 0x187c152858108fa 0x86c06d820d1242) (w 0x37e1298271117a 0xb1c3d580ad048d 0x354248857102a6 0x247c0e481e903ea))) (q (q (w 0x2ec36c88a9099a 0x1e0435b84850d26 0x14cc276800101be 0xa942c085b90072) (w 0x9c445e821b01b6 0x94c12a8251001e 0xd8412340bb809a 0x4b4547870705a2)) (q (w 0x86c02680e50176 0x9c445e82a50b72 0xd0206ac01b019e 0x6dc52c802305c6) (w 0x1e040e383050f76 0x9fc0f481cf1342 0x5740ad86930db2 0x14fc1a5801d025a)))) (q (q (q (w 0xabc2e48a4909f2 0x86c06d82a50b72 0x3c06a8271117a 0x722072c001019e) (w 0xd3403f82c7056e 0x1c2c1a88005015a 0x16bc0ae807b048e 0x36c15285810b72)) (q (w 0x1ee13888bd0436 0xc1405980810f75 0xc040288013021e 0xadc454813d04da) (w 0x844069827d0502 0x1c1c35b818d063e 0x954129807b0fca 0x86c06d80e504a2))) (q (q (w 0x22f415285af0002 0x6c06a80cf04e2 0x2fc06e80ca8027 0xd60098533006a) (w 0x27dc454404d809a 0x2924026815d0696 0xd415285b90026 0xbbc0a685ba809b)) (q (w 0xa942c0816f0d72 0x9c445e821b01b6 0xf34123407f84aa 0x4b4547870705a2) (w 0x4c002807f0176 0x9c445e82a50b72 0x401a821b009a 0x1bbc05d878280ff)))))) (q (q (q (q (q (w 0x1fe000803500fe 0x1f9420682830421 0x13412a807f00f6 0x4c00080350436) (w 0x38404a40138036 0x31430187630172 0x3c27686eb0ebe 0x16bc00083a90a66)) (q (w 0x9c445e861f054a 0x2e400840358026 0xd400982710c3e 0xae41088010809b) (w 0xea401a821b009a 0x82008c0130002 0x4c00880bd00aa 0x4c0108010806b))) (q (q (w 0x840e9805c8043 0x99c06988ed048e 0xd415e82b9057e 0x16e42c080bd0436) (w 0x4400082a50b5e 0x27b2008c01b0026 0xde2009c2e30376 0xf3c01381830cde)) (q (w 0x23a010c01d03d2 0x15fc53a82ef00d6 0x9543538485093a 0x1d943ae87630042) (w 0x3c00080110eaa 0x1c5c06f87ea8043 0x60c1e78026806b 0xd44748a6903d2)))) (q (q (q (w 0x3438b8408804f 0x248415785c90a5e 0x22f410d80db041a 0x86c20b802704e2) (w 0x3c2768021001b 0x302010c0010022 0x1724103801d051a 0x9e138861f055e)) (q (w 0x9c12882530c35 0x1d8c3b5815d01c2 0x1bac3af87650c06 0xa942d7800f09da) (w 0x400882710c3e 0x1f9403d8056804f 0x9e01380790fe2 0xa942d785b90042))) (q (q (w 0x312010c0010022 0x841de875d0106 0xd600082710c3e 0xd403c80370041) (w 0x4415285af0b72 0x8600080210752 0x1d540a4857f00dd 0x13b400680110042)) (q (w 0x3600780010022 0xef43aa82310085 0x9c445e800d00b2 0x12c04e40358042) (w 0x1e0c0a4808c806f 0x8c40a481948087 0x44006802100b2 0x474042404b806a))))) (q (q (q (q (w 0x1e040c780d703c2 0x162c025800b08ae 0x23b402181890ae2 0x4bc069825104a6) (w 0x29a415f81c9009e 0x19402f8037050a 0xd410d80db014e 0x1604010800d077a)) (q (w 0x22f4151896b054a 0x36000801104e2 0xa942dc85af004d 0x8600680010022) (w 0x3c301842b0079 0x400882710c3e 0x3e01083bd001a 0xd440e4834d058d))) (q (q (w 0x1f9402b828502ba 0x18c03c870b0fe2 0xef4007821b01b6 0x160445e800d0042) (w 0xa9413885af0b72 0x600d80010022 0xa0c494400d8056 0x642007c0710d8e)) (q (w 0x1ce2008c35f038a 0x3641cc40218002 0xe1c1928be304c6 0x181413f82810112) (w 0x1d0c0f882a305de 0x43a3874f0e96 0x23dc006844f0042 0xc9452c8742804f)))) (q (q (q (w 0xc0419b86c702ae 0x269c3a681f1099a 0x43a78613084a 0x6c0108027001a) (w 0x7bc01186828043 0x8e3a988e903d2 0xd7c0bd80190035 0x439c80230002)) (q (w 0x1d3a010c021001a 0x3e0008739001e 0x84011c00100e5 0x84000896c8043) (w 0x9c0008744804f 0x1bf40f086f4804f 0x9c007800c806b 0x7ac12b400f8046))) (q (q (w 0x8b2013c8e90a5e 0x8439f80fb08da 0xf841f340378002 0x1a9401083cb0112) (w 0x1d1401b8001087e 0x78435b40378002 0xfba01ec6ab0d5e 0xda021c2a312d6)) (q (w 0x40d940378292 0xd2412c82ee8097 0x269c55e84050972 0x1d4c0dc86130e9a) (w 0x1a941ab84a5004e 0x172430689130096 0x13b447b82af0522 0x1d1c37387390046))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc00781490e8a 0x12e01b80010042 0xcc2d58a4d1685 0x1d1411680b500b6) (w 0x8439f80190292 0x12a2019c04b0002 0x30c47b83f10342 0x183401386830ea6)) (q (w 0xabc1ab83810b92 0xcc352808907c2 0x1d1439f804b0006 0x439c86e70e8e) (w 0x3c0a480230042 0xf6c1734023806e 0xc341bb826907be 0x13b425781b90ea6))) (q (q (w 0x199c010873f001e 0xa0c17781eb055e 0x9e00080730e72 0x269c25a88bf092d) (w 0xbe401386130e9a 0x1cfc47b800f0e82 0xa44489880b0e96 0x1ce414182ef03d2)) (q (w 0x1b1c00080730042 0x2aa4000800d0046 0x1cf400d80010032 0x3612f80018002) (w 0x26cc13d84591295 0x884000400f8002 0x8e14c80008043 0x2013c19d0001)))) (q (q (q (w 0x3bc0004033833e 0x12e0718000806f 0x2026c0eb0001 0x9dc000404f84e6) (w 0x15e13a800080ab 0x202cc27b0001 0x2224000405d84de 0x18e446800080bf)) (q (w 0x2037c92d0001 0x222c00040719052 0x1ee21e800080f3 0x203fc00d150d) (w 0x294400040818886 0x21656680008107 0x2006c00d05b9 0x114c00040899636))) (q (q (w 0x23e5ce8000811b 0x204ac6310001 0x116c000409d973e 0x2e64138000814f) (w 0x205dc9f50001 0xec400040bd88de 0x3060cd8000817f 0x2061c47f0001)) (q (w 0x3c400040c588aa 0x33e39980008197 0x206ac9a50001 0x274400040d789ca) (w 0x36e28d800081b3 0x2017c02f0001 0x26cc00040dd8916 0x3865a7800081bf))))) (q (q (q (q (w 0x2071c6330001 0x31c00040e5974a 0x39e0738000818f 0x1b72000c1510001) (w 0x1f6c3e687f501f2 0x119424940eb8e1e 0x37c02c81c10012 0x1f42077c0c701b2)) (q (w 0xd5443b40f19262 0x12ac47284fd142a 0x15c04480090406 0x1d0c57c873e8013) (w 0x9e454540898e96 0x3d647b808081e7 0x1be298806f0175 0x10da07dc20f00ad))) (q (q (w 0xbe1af806b005e 0x2ba2082c4210205 0x41e035843712ea 0x154a020ca990081) (w 0x9ac034834306aa 0x117a034c06b1596 0x39403f41098842 0x41c06e80b681cb)) (q (w 0x1b3205bc06b022a 0xa8206ec791020a 0xce44898b89124a 0x280400d80050522) (w 0x126c21a848f0306 0x1ac1b88325014a 0x111c2248037088e 0x7cc2754105806e)))) (q (q (q (w 0x31420981310a96 0x37c47b84590182 0xdc01980bf017a 0x3c54c81368067) (w 0x2f60828033006e 0x2c419c83e51581 0xe3c05280c1800a 0x194240894b00f2)) (q (w 0xdc0828033017a 0x2f605186b080f3 0x215404280b304fa 0x21601b84470892) (w 0xb644a5838f0591 0xdc00784030306 0x1e4c17c87cb0e8a 0xa8c4b587c9000a))) (q (q (w 0x1d1404280330036 0xb4574400f80f2 0x1ac2238001086e 0x1ae1f083f0805b) (w 0x28ac01e863500b1 0xa8c4b58111014a 0x14007802d00d6 0xd601a861480f3)) (q (w 0xf203cc0790035 0x29400d808580d6 0x25ac0328481022e 0x1401682a300f2) (w 0xbdc1354079801e 0x1408187bb0f7a 0xa6c00d835b0306 0xbc1ad805d00d2)))))) (q (q (q (q (q (w 0x1e402580d3001e 0x18c5988074818b 0x416026804b01a6 0x43605280b50109) (w 0x4144b5810f892a 0x1e406282a30c0a 0x1e600d8005001e 0xbc1ad805d00d1)) (q (w 0xa6c0814069805a 0x1e43da800500d2 0x3c016804b01a6 0x32404b402d8036) (w 0x2b405480ab0622 0x2c415985e90c0a 0xb343e582a30806 0x1f143a280f5072e))) (q (q (w 0x1e4c17c87b50dfe 0xb400d80698f92 0x3e002800f00f2 0x11ec08980330081) (w 0x412016c00f006e 0x25ac3028135021e 0x2dc00280690546 0x3e007802d0036)) (q (w 0x11c2016c1051089 0x2243a640338746 0x1a64b880428083 0x111203cc27d01f5) (w 0x2a6403280899512 0x44a04bc0370226 0x22602f843f0112 0x405f80651559)))) (q (q (q (w 0xdc01780808003 0x3a2000c8f70002 0x25a017c1d90146 0xca040c00108f6) (w 0x240ee85010a52 0xedc04c8a570742 0x252c00780c701de 0x204004c47b0002)) (q (w 0x28c03c81928067 0x45c052803d04aa 0x60c09b804100ca 0xa8c4b5800501b2) (w 0x11ec01982911226 0xbc02040658002 0x16402b818304fa 0xa4448982a50ba2))) (q (q (w 0x83c02383fc805f 0x11b4032803b005e 0xcc0448271117a 0x6c002847b0002) (w 0x9f4051803c805f 0x25ac08b80d7014a 0x90c1dc40478546 0x127c01e86b70d72)) (q (w 0x9f428080a3040e 0x25ac02c805703ba 0x1e615285d10546 0x8409881c1079d) (w 0x194015804700f2 0x6c019847b000a 0xbc0638001107a 0x28c3554021801e))))) (q (q (q (q (w 0xdc083402b8b8a 0x18a017c0210002 0x11cc21f84190206 0x3a019c0d307ea) (w 0xcac19040478236 0x932032c10317c6 0x1943e186d10bae 0x174415186050056)) (q (w 0xcc023802b854a 0x34c00780050052 0xbc15186050096 0x6c0008021006e) (w 0x3c01f81068043 0x2404b402f8002 0x60178001006e 0x2605280690009))) (q (q (w 0xbc00781110036 0xe54239402f8002 0x40c2258419014a 0x1401989390862) (w 0xbc00d804b01a6 0xa8c4b58021001e 0x168400640018002 0x94411d400d835a)) (q (w 0x61c068400f8426 0x8621c82b502e2 0x240c26a8987029d 0x340e5402f81b6) (w 0x7c4494881b04a6 0xa4443380ec801b 0xfe1ac80ba8067 0xca023c36b07ad)))) (q (q (q (w 0x271c1b9806980a2 0xcfc1df81e90202 0x153c303840b06a6 0x20e40c1805d0aa6) (w 0x23dc000890309aa 0x20e402e817480f3 0x1760f1890309aa 0xc2040c09f05a1)) (q (w 0x540e8801d02e6 0x9c430f8b75117a 0x5740078081030e 0x8200ac2a50b72) (w 0x3c00a80a103e2 0xc3c15285b90b5e 0xb44138861f16ea 0x8c273400f82ba))) (q (q (w 0x8f417985d4802b 0x4dc06c401d85f6 0x444012806c8043 0x23400040238226) (w 0x3cc4c486b08063 0x1ea040c2a50ba2 0x2ea044c0030446 0x24a4019827d0306)) (q (w 0x28ac08b805103e2 0x4018803b00f6 0x1ac2018c0010112 0x2bc561869d0212) (w 0xc7404089890bae 0xa408289b10216 0x38401880d3006e 0xa8c30886050002))))))) (q (q (q (q (q (q (w 0x2a72014c2a50ba2 0x235a018c00100da 0x60c036c50b084e 0x28ac06780e304fa) (w 0xec088800103e2 0x7c403640818042 0x9541e0820680db 0x1f3435d874f170e)) (q (w 0x88c02b827d00da 0x2940c1898f0106 0x2cfc4d880d9082a 0x1400080810006) (w 0x42c46b81ca80af 0x60c59f89b1021a 0x25ac00080d90042 0xa942d782a30c22))) (q (q (w 0x35c0c1806880db 0x1a613e805580aa 0x1b401d81f10a6a 0x402b82a50ba2) (w 0xa202bc0e1000a 0x1a72014c005002a 0x2c94463806b05fa 0x16bc0e5803311ae)) (q (w 0x42c44081f1054a 0x181430881051362 0x15c06980370546 0x1400080e10052) (w 0x68a014c90111ee 0x29c06c82230296 0x7c4034892880af 0x16c089403b8076)))) (q (q (q (w 0x401d802080d3 0x1b623087ca8077 0x162040c0690075 0x21a407e81830062) (w 0x3f2018c0010102 0xc43480d90306 0xc600080810062 0x24a42e2837f01e1)) (q (w 0xc4069804b01d6 0x1d0a014c0290002 0x2fdc01d40318bae 0x2634199403b8052) (w 0xe2408180ff0726 0x2cc4189830303e2 0x1c4031809d0c16 0x13402580d300fe))) (q (q (w 0x2f8c0184071806e 0x42c18e88f3064a 0x184430280011362 0x32018c0050546) (w 0xa942d785d101ee 0xe140b28016801b 0x30c0d481c30aee 0x3425780150446)) (q (w 0xa942e8800503ae 0x9f413888bd0c82 0x226c0e683450456 0x1efa006c2a30c22) (w 0x563e6881d0206 0x13401480310019 0xa942d7804900e2 0xdc0258005002a))))) (q (q (q (q (w 0x36000803b01a6 0x40c3e182ed0da1 0x174400a800d0536 0xdc02582a5000a) (w 0x36000803b01a6 0x7c4019818301b1 0x94315811300a2 0x1f2200ac1110226)) (q (w 0x9540f3815d024e 0x16e400a805f044e 0x4440528073054a 0x41200ac00d0002) (w 0x21c15189b10c0a 0xef401b804b0b52 0x360068015002f 0x1a2434984610d29))) (q (q (w 0x5602080fd03de 0x2bc150804712ed 0x2940608339078a 0x16e4151896b000a) (w 0xa6138861f054a 0xa413e80bd0e89 0x8402f8111019e 0x6f420040298002)) (q (w 0xdec1668397083e 0x1adc35786bf015a 0x21434f86a50d56 0xa8c302896b00d6) (w 0x1f2405481e08063 0x1e4c3a287b50d62 0x25ac47b81e30062 0x118435c40338546)))) (q (q (q (w 0x69a01dc6a50d6e 0xec03587450152 0x1413888bd07fa 0x1d1403687c88083) (w 0x83c03d80310f26 0x22f432080330082 0x17c002802904e2 0x34000802100fa)) (q (w 0xf841b586a48053 0x30419c80af0542 0x187c15285b9000a 0x85427f403184e2) (w 0x401880a5167e 0x3420a84bb0306 0xc6014800301b2 0x51c01782230129))) (q (q (w 0x2d42b184ff0416 0x105425d80311362 0xc06c80270002 0x9e00688f70052) (w 0x1440bf815f1649 0x16bc0868117167e 0x9c15182a512d6 0x3640c18001000a)) (q (w 0x402b80290006 0x11a013c0290006 0x16e430f8117014a 0xa94138805112d6) (w 0x1f2417c82250546 0x1420a83250002 0xc01387450f26 0x784150402f8052)))))) (q (q (q (q (q (w 0x2cfc4d880a50612 0x25ac2d780530d1e 0x1ed415182a5000a 0x406c8183005e) (w 0x1d143c980290006 0x22dc45d4027804e 0x7bc0cc82e51142 0x9f41a581d903d2)) (q (w 0x9c00080b3019e 0xa615285d1001a 0x442017c4c700a9 0x9c01081c50052) (w 0x9e0138bf7001a 0xa60008a2b014d 0xa2018c091014d 0x15a014c111004e))) (q (q (w 0x401380290006 0x17422f86568007 0x3e415188490c0a 0x4ec598860b0256) (w 0x18c047807f0dea 0xdc026804b01a6 0xa607c86d0804f 0x40c3da86fb0f86)) (q (w 0x190403c80338536 0x340028271117a 0xc01b804b01a6 0x1a7c23e800e8083) (w 0x3e35986b90d6e 0x1b1c3a181090e99 0x2682023c7450e7e 0xd2c0ec825107d6)))) (q (q (q (w 0x1eea024c2a50ba2 0x127c20c8adf0206 0x30c05c806f046e 0xf7c1ed804904fa) (w 0xec4d8833b07b2 0x187c06e806b053e 0x1904023803904e2 0x540c18271117a)) (q (w 0x374035803b1362 0x834490800507f2 0xa200ac2a30c0a 0x5414d869100ca) (w 0x19041fc80dd053e 0x181430f88bd000a 0x9c02082a304e2 0x12c069800d0002))) (q (q (w 0x560018037009a 0x9e01b804d0059 0x47c13e80a3001d 0x149c09280130aa2) (w 0x1e40bd85290032 0x19c1af80010a66 0x22f401386410066 0x1415182710c0a)) (q (w 0xdc02580d3001a 0x12b2001c0150006 0x82406a80cd0976 0xfc415a83ec801f) (w 0x89c073814f001e 0x1cc02f8093010e 0x28ac02c8183026e 0x447b80db0046))))) (q (q (q (q (w 0x9402883bd001a 0x3600181110226 0x2ba007c0cb076d 0xd402f82a108c2) (w 0x9405283bd00e6 0x3c02181110226 0x341d482a312d6 0xef40008111014a)) (q (w 0x3600180170006 0x16a44f78b590115 0x444089802500c2 0x21c4d880e4801f) (w 0x34007804b0b52 0x3611880038006 0x100405880450039 0x2c941ee83970206))) (q (q (w 0x1bcc02188c7007a 0x22f411c817f0c82 0x9c44b586050b5e 0x1403e82a3054a) (w 0x14402c8183014a 0x408881131456 0x36010800d0006 0x23dc07e81e310d1)) (q (w 0x4e434802e801f 0x12fc01f84d91451 0x5606f80590176 0x282400080110025) (w 0x2dbc25d83068023 0x443481e905c2 0x4447b8015005e 0x340108a090002)))) (q (q (q (w 0x1a6a006c0030292 0x4627c834b08a2 0x4e000800d00ad 0x4c00080310221) (w 0x7bc45d400d801a 0x2008c0fd0022 0x2fdc00680690046 0x2d4010400d801a)) (q (w 0x34009c05f0222 0x1adc08c86d8801b 0x1440008149056a 0x1640c180730026) (w 0x44c01280031456 0x13a006c00d0222 0x50409b81430552 0x34026804b0272))) (q (q (w 0x16c00481148027 0x3401b811b0026 0x46c00140098006 0x23dc440800e802b) (w 0x26b40c18010801f 0x400788f70862 0x24006804b006e 0x1b3421187a08013)) (q (w 0xef449c806500ea 0x140158018801f 0x103c302800f08ee 0x46c025803701a6) (w 0x2400680030002 0x26a000c003107a 0x54000801300ce 0x1c000c01b0006)))))))) (q (q (q (w 0x1e16b80008007 0x2004c2d30001 0xb54000400b8016 0x3e03b8000801b) (w 0xcac00282250f01 0x1e0c3b780d50eea 0x340008007001e 0x12c598845e800b)) (q (w 0x14028811301a6 0xa8c30280d50eea 0xc3b7800f0f06 0x3400380010016) (w 0x44c20c801e8007 0xc002805108ea 0x1dd419582a30c0a 0x3c3c1876f01aa))) (q (w 0xdb400680070002 0x9001a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h32 h40 h55 h59 h60 h61 h69 h79 h80 h95 h96 h111 h123 h124 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1212,(R Z2297 u61 61),Z3737⟩,⟨(R u1 Z420 1),(R u32 Z1502 32),Z2512,Z3900⟩,⟨Z707,Z1768,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4000⟩,⟨(R u82 Z1012 82),(R u40 Z2020 40),Z3339,(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),Z1267,Z2333,Z3789⟩,⟨Z498,Z1545,Z2654,Z3921⟩,⟨(R u32 Z793 32),(R u98 Z1841 98),(R u124 Z3004 124),Z4021⟩,⟨(R Z1070 u69 69),Z2097,Z3517,Z4113⟩⟩,⟨⟨(R u1 Z207 1),Z1343,Z2365,Z3816⟩,⟨Z601,(R u32 Z1628 32),(R (R Z2750 u119 119) u125 125),Z3941⟩,⟨(R u82 Z902 82),(R Z1901 u69 69),(R Z3199 u61 61),(R (R Z4039 u91 91) u107 107)⟩,⟨(R u82 Z1113 82),(R u98 Z2161 98),Z3595,(R Z4130 u121 121)⟩⟩,⟨⟨(R u79 Z335 79),Z1452,(R u63 Z2399 63),Z3861⟩,⟨(R u79 Z645 79),(R u98 Z1732 98),Z2794,Z3960⟩,⟨Z937,(R u40 Z1959 40),(R u63 Z3267 63),Z4058⟩,⟨(R Z1178 u119 119),Z2230,Z3651,(R Z4148 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2309,Z3745⟩,⟨(R u65 Z434 65),Z1510,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨(R Z720 u80 80),(R (R Z1798 u107 107) u115 115),Z2922,(R Z4006 u115 115)⟩,⟨Z1032,(R u40 Z2028 40),Z3422,(R Z4097 u121 121)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),Z2343,Z3795⟩,⟨Z522,(R Z1552 u96 96),(R u124 Z2690 124),Z3927⟩,⟨(R u32 Z797 32),Z1860,(R u124 (R u123 Z3105 123) 124),Z4025⟩,⟨Z1076,(R u34 Z2119 34),Z3538,(R Z4117 u107 107)⟩⟩,⟨⟨Z249,(R Z1364 u59 59),Z2370,Z3829⟩,⟨(R Z613 u80 80),Z1659,Z2756,Z3945⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),Z3221,(R Z4043 u91 91)⟩,⟨(R u82 Z1121 82),Z2181,Z3614,(R Z4135 u115 115)⟩⟩,⟨⟨Z345,(R Z1470 u61 61),(R u40 Z2450 40),Z3874⟩,⟨Z654,(R u98 Z1739 98),Z2804,(R Z3984 u91 91)⟩,⟨Z970,(R Z1984 u55 55),(R u63 (R u32 Z3274 32) 63),(R Z4062 u121 121)⟩,⟨Z1182,(R Z2249 u60 60),Z3686,(R (R Z4155 u115 115) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,(R Z2324 u111 111),Z3762⟩,⟨(R u65 Z446 65),(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 (R u34 Z1810 34) 40),(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨Z1043,Z2067,Z3456,Z4104⟩⟩,⟨⟨Z139,(R u18 Z1306 18),Z2356,Z3801⟩,⟨(R Z534 u15 15),(R u63 Z1566 63),Z2710,Z3931⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,(R (R u124 Z3123 124) u128 128),Z4029⟩,⟨(R u18 Z1087 18),(R u34 Z2132 34),Z3572,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨Z300,(R u32 Z1395 32),Z2377,Z3837⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1669 1) 34),Z2776,Z3951⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R (R Z3226 u125 125) u128 128),(R (R Z4047 u91 91) u121 121)⟩,⟨Z1132,(R Z2191 u59 59),Z3619,Z4140⟩⟩,⟨⟨Z374,(R Z1494 u95 95),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3882⟩,⟨Z663,Z1746,Z2872,Z3991⟩,⟨(R u18 Z983 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3321,(R Z4081 u107 107)⟩,⟨(R u32 Z1191 32),(R u124 Z2266 124),Z3718,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,Z2329,Z3774⟩,⟨(R u65 Z452 65),Z1533,(R (R Z2616 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),Z2972,Z4016⟩,⟨Z1051,Z2077,Z3493,(R Z4108 u115 115)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1325 82),Z2361,Z3808⟩,⟨Z565,(R u32 Z1618 32),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,Z3195,(R Z4034 u91 91)⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3579,Z4126⟩⟩,⟨⟨(R Z322 u15 15),(R u32 Z1411 32),(R u63 Z2388 63),Z3847⟩,⟨Z637,(R u98 (R u65 Z1695 65) 98),Z2783,(R Z3955 u115 115)⟩,⟨Z926,(R u98 Z1949 98),(R u63 Z3236 63),(R Z4054 u107 107)⟩,⟨(R Z1154 u55 55),Z2223,Z3635,Z4144⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z1498 u125 125),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3886⟩,⟨Z694,Z1763,Z2898,(R Z3996 u107 107)⟩,⟨(R u82 Z1000 82),(R u40 Z2014 40),Z3331,Z4086⟩,⟨(R u32 Z1199 32),(R Z2271 u107 107),Z3725,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,(R Z2299 u61 61),Z3738⟩,⟨(R u1 Z421 1),(R u32 Z1503 32),Z2513,(R Z3901 u91 91)⟩,⟨Z716,Z1779,(R (R Z2911 u104 104) u128 128),Z4003⟩,⟨Z1023,(R u40 Z2021 40),Z3341,Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1285 u91 91) u121 121),Z2339,Z3791⟩,⟨(R Z511 u66 66),Z1546,Z2657,Z3922⟩,⟨(R u32 Z794 32),(R Z1850 u104 104),(R Z3016 u121 121),Z4022⟩,⟨(R Z1072 u69 69),(R Z2112 u107 107),Z3521,(R Z4114 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1349,Z2367,Z3817⟩,⟨Z607,(R u32 Z1629 32),(R (R Z2752 u119 119) u125 125),Z3942⟩,⟨(R u82 Z903 82),(R Z1903 u69 69),(R Z3200 u61 61),(R Z4040 u91 91)⟩,⟨(R u82 Z1115 82),Z2166,Z3596,Z4132⟩⟩,⟨⟨Z336,Z1455,Z2435,Z3866⟩,⟨(R u79 Z647 79),(R u98 Z1735 98),Z2795,Z3981⟩,⟨Z940,(R u40 Z1962 40),(R u63 (R u32 Z3268 32) 63),(R Z4059 u115 115)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2236,Z3661,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1229 u96 96),Z2311,Z3756⟩,⟨(R u65 Z437 65),(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),(R Z3907 u107 107)⟩,⟨(R u79 Z761 79),Z1799,Z2932,Z4007⟩,⟨Z1037,(R u40 Z2029 40),Z3441,(R Z4098 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),Z2344,Z3797⟩,⟨Z528,(R u63 (R u32 Z1557 32) 63),(R u124 Z2691 124),Z3928⟩,⟨Z830,Z1866,(R u124 (R u123 Z3106 123) 124),Z4026⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3539,(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨Z261,(R Z1366 u59 59),Z2371,Z3830⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1663 1) 34),Z2757,Z3948⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1916 34) 40),Z3223,(R (R Z4044 u91 91) u115 115)⟩,⟨Z1126,Z2183,Z3615,Z4136⟩⟩,⟨⟨(R u79 Z346 79),(R Z1471 u61 61),(R u40 Z2452 40),Z3875⟩,⟨(R u79 Z656 79),(R u98 Z1740 98),Z2805,Z3985⟩,⟨(R u18 Z971 18),Z1997,Z3317,Z4064⟩,⟨(R u32 Z1184 32),(R u124 Z2261 124),Z3697,(R Z4157 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨(R u65 Z447 65),(R u32 Z1516 32),(R u98 (R u82 Z2586 82) 98),(R Z3912 u115 115)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u40 (R u34 Z1811 34) 40),(R (R Z2938 u59 59) u61 61),(R Z4011 u121 121)⟩,⟨Z1044,Z2070,Z3488,Z4105⟩⟩,⟨⟨Z172,(R u82 Z1316 82),Z2357,Z3803⟩,⟨(R u79 Z539 79),(R u63 Z1568 63),(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z3177,Z4030⟩,⟨(R u18 Z1088 18),(R u34 Z2134 34),Z3574,(R Z4123 u107 107)⟩⟩,⟨⟨Z310,(R u32 Z1399 32),Z2380,Z3839⟩,⟨Z618,(R u98 (R u65 Z1689 65) 98),Z2779,Z3952⟩,⟨Z917,(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),(R Z4049 u91 91)⟩,⟨Z1141,(R Z2193 u59 59),Z3620,(R Z4141 u115 115)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z1495 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3883⟩,⟨(R Z669 u69 69),Z1751,(R u40 Z2875 40),Z3992⟩,⟨(R u18 Z985 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3325,(R Z4082 u107 107)⟩,⟨Z1192,Z2267,Z3719,(R Z4162 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1248,Z2330,Z3784⟩,⟨Z455,Z1534,(R (R Z2619 u55 55) u59 59),Z3917⟩,⟨Z790,(R u98 Z1829 98),(R Z2989 u60 60),(R Z4017 u91 91)⟩,⟨Z1053,Z2080,Z3495,Z4109⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1331 82),Z2362,Z3809⟩,⟨Z568,(R u32 Z1620 32),Z2736,Z3936⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z3196,(R Z4036 u91 91)⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3589,(R Z4127 u115 115)⟩⟩,⟨⟨(R u79 Z331 79),(R u124 Z1436 124),(R u63 Z2390 63),Z3848⟩,⟨Z638,(R u34 (R Z1729 u2 2) 34),Z2787,Z3956⟩,⟨Z934,(R u98 Z1950 98),(R u63 Z3246 63),Z4055⟩,⟨(R Z1155 u55 55),Z2224,Z3637,Z4145⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z1499 u95 95) u125 125),Z2488,Z3895⟩,⟨Z695,Z1764,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3997⟩,⟨(R u82 Z1007 82),(R u40 Z2016 40),Z3333,Z4089⟩,⟨(R u32 Z1200 32),Z2276,Z3726,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1218,(R Z2300 u61 61),Z3739⟩,⟨(R u1 Z424 1),(R u32 Z1504 32),(R (R Z2538 u115 115) u121 121),Z3902⟩,⟨(R Z718 u80 80),(R (R Z1793 u107 107) u115 115),Z2920,Z4004⟩,⟨Z1025,(R u40 Z2025 40),Z3384,Z4095⟩⟩,⟨⟨(R u65 Z125 65),Z1288,Z2341,Z3792⟩,⟨Z512,(R Z1547 u96 96),(R Z2671 u60 60),(R Z3923 u91 91)⟩,⟨Z795,Z1852,(R u124 (R u123 Z3099 123) 124),(R Z4023 u107 107)⟩,⟨(R Z1074 u69 69),(R (R Z2114 u107 107) u121 121),Z3524,(R Z4115 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1355,Z2368,Z3823⟩,⟨Z611,(R u32 Z1630 32),Z2753,Z3943⟩,⟨(R u82 Z906 82),Z1905,(R Z3201 u61 61),(R Z4041 u91 91)⟩,⟨(R u82 Z1119 82),Z2172,Z3602,Z4133⟩⟩,⟨⟨(R u79 Z343 79),Z1464,(R u40 Z2446 40),Z3868⟩,⟨(R u79 Z648 79),(R u98 Z1736 98),Z2799,Z3982⟩,⟨(R (R Z965 u91 91) u115 115),Z1971,(R u63 Z3272 63),Z4060⟩,⟨(R (R Z1180 u95 95) u119 119),Z2241,Z3682,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1230 u96 96),Z2320,Z3758⟩,⟨(R u65 Z441 65),(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 (R u34 Z1800 34) 40),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨Z1038,(R u40 Z2031 40),Z3445,Z4102⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1302 18),Z2345,Z3799⟩,⟨Z532,(R u63 (R u32 Z1560 32) 63),Z2692,(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,(R u124 Z3111 124),Z4027⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3540,(R Z4119 u107 107)⟩⟩,⟨⟨Z288,(R Z1367 u59 59),Z2374,Z3833⟩,⟨Z615,(R u34 (R u1 Z1666 1) 34),Z2761,Z3949⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3224 u125 125) u128 128),(R Z4045 u91 91)⟩,⟨Z1129,Z2185,Z3617,Z4137⟩⟩,⟨⟨(R Z349 u69 69),(R Z1473 u61 61),(R u40 Z2453 40),Z3880⟩,⟨(R u79 Z657 79),(R u98 Z1742 98),Z2859,Z3986⟩,⟨(R u18 Z974 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3318,Z4079⟩,⟨(R u32 Z1187 32),Z2262,Z3703,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1242,(R (R Z2326 u111 111) u125 125),Z3765⟩,⟨(R u65 Z449 65),Z1525,(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1813 34),Z2965,(R Z4012 u121 121)⟩,⟨Z1046,Z2074,Z3489,Z4106⟩⟩,⟨⟨Z176,(R u82 Z1319 82),Z2358,Z3805⟩,⟨(R u79 Z543 79),(R u63 Z1571 63),(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z3190,(R Z4031 u121 121)⟩,⟨(R u18 Z1089 18),(R u98 Z2145 98),Z3575,Z4124⟩⟩,⟨⟨Z316,(R u32 Z1400 32),Z2381,Z3840⟩,⟨Z624,(R u98 (R u65 Z1692 65) 98),Z2781,Z3953⟩,⟨Z922,(R u98 Z1937 98),(R Z3229 u128 128),Z4052⟩,⟨(R Z1151 u55 55),(R Z2195 u59 59),Z3632,(R Z4142 u115 115)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1496 u95 95) u125 125),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3884⟩,⟨Z671,Z1752,(R u40 Z2878 40),Z3994⟩,⟨(R u82 Z997 82),(R (R Z2010 u111 111) u119 119),Z3327,Z4084⟩,⟨(R u32 Z1196 32),(R u124 Z2268 124),Z3721,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1251,Z2331,Z3786⟩,⟨Z486,Z1535,(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),(R Z2991 u60 60),Z4018⟩,⟨Z1058,Z2083,Z3496,Z4110⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1332 82),Z2363,Z3810⟩,⟨Z573,(R u32 Z1623 32),(R (R Z2747 u119 119) u125 125),(R Z3937 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1892,Z3197,(R Z4037 u91 91)⟩,⟨(R u82 Z1108 82),(R u98 Z2157 98),Z3591,Z4128⟩⟩,⟨⟨Z333,(R u124 Z1440 124),(R u63 Z2394 63),Z3849⟩,⟨(R Z639 u15 15),(R u98 Z1730 98),Z2788,Z3957⟩,⟨Z935,(R Z1955 u104 104),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4056⟩,⟨Z1158,Z2227,Z3639,Z4146⟩⟩,⟨⟨Z406,Z1500,Z2499,Z3896⟩,⟨Z702,Z1765,(R (R Z2907 u119 119) u128 128),Z3998⟩,⟨(R u82 Z1008 82),(R u40 Z2017 40),Z3335,Z4090⟩,⟨(R u32 Z1202 32),Z2283,Z3733,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1224,(R Z2302 u61 61),Z3741⟩,⟨(R u1 Z426 1),Z1507,(R u34 (R u18 Z2551 18) 34),Z3905⟩,⟨(R Z719 u80 80),(R (R Z1796 u107 107) u115 115),Z2921,(R Z4005 u115 115)⟩,⟨Z1027,(R u40 Z2026 40),Z3392,Z4096⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1290 18),Z2342,Z3794⟩,⟨Z516,(R Z1548 u96 96),(R Z2673 u60 60),Z3924⟩,⟨(R u32 Z796 32),Z1854,(R u124 (R u123 Z3100 123) 124),Z4024⟩,⟨(R Z1075 u69 69),Z2117,Z3536,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1363 u59 59),Z2369,Z3826⟩,⟨(R Z612 u80 80),(R u32 Z1631 32),Z2755,(R Z3944 u91 91)⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1906 34) 40),Z3220,(R Z4042 u91 91)⟩,⟨(R u82 Z1120 82),Z2174,Z3613,Z4134⟩⟩,⟨⟨(R u79 Z344 79),(R Z1469 u61 61),Z2448,Z3873⟩,⟨Z650,(R u98 Z1737 98),Z2802,(R Z3983 u91 91)⟩,⟨(R (R Z967 u91 91) u115 115),Z1976,(R u63 (R u32 Z3273 32) 63),Z4061⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2247 u60 60),Z3684,(R Z4154 u115 115)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R (R Z2323 u111 111) u125 125),Z3759⟩,⟨(R u65 Z443 65),(R u32 Z1514 32),(R u98 (R u82 Z2577 82) 98),Z3909⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨Z1039,Z2064,Z3451,(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),Z2354,Z3800⟩,⟨(R Z533 u15 15),(R u63 (R u32 Z1562 32) 63),Z2700,Z3930⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,(R u124 Z3112 124),(R Z4028 u115 115)⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3543,(R Z4120 u107 107)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1394,Z2375,Z3835⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1668 1) 34),Z2762,(R Z3950 u107 107)⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1918 34) 40),(R (R Z3225 u125 125) u128 128),(R Z4046 u91 91)⟩,⟨Z1130,Z2188,Z3618,(R Z4138 u121 121)⟩⟩,⟨⟨(R u40 Z362 40),Z1481,Z2458,Z3881⟩,⟨(R u79 Z660 79),(R u98 (R Z1745 u66 66) 98),(R u40 Z2871 40),Z3990⟩,⟨(R u18 Z981 18),(R (R Z2006 u104 104) u111 111),Z3319,Z4080⟩,⟨(R u32 Z1190 32),(R u124 Z2265 124),Z3716,(R Z4159 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1245,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨(R u65 Z450 65),Z1532,(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1827 98),Z2971,Z4015⟩,⟨Z1048,Z2076,Z3491,Z4107⟩⟩,⟨⟨Z185,(R u82 Z1323 82),Z2359,Z3806⟩,⟨(R (R Z562 u91 91) u107 107),(R u32 Z1617 32),(R (R Z2724 u55 55) u61 61),(R Z3934 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,Z3194,Z4033⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3577,Z4125⟩⟩,⟨⟨Z319,(R u32 Z1406 32),(R u63 Z2385 63),Z3843⟩,⟨Z628,(R u98 (R u65 Z1694 65) 98),Z2782,Z3954⟩,⟨Z924,(R u98 Z1948 98),(R u63 Z3235 63),Z4053⟩,⟨(R Z1153 u55 55),(R Z2196 u59 59),Z3633,Z4143⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z1497 u95 95) u125 125),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3885⟩,⟨Z692,Z1754,(R Z2881 u55 55),(R Z3995 u107 107)⟩,⟨(R u82 Z998 82),(R u40 Z2013 40),Z3328,Z4085⟩,⟨(R u32 Z1197 32),(R u124 Z2269 124),Z3722,(R Z4166 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1254,Z2332,Z3787⟩,⟨Z497,Z1536,Z2647,Z3920⟩,⟨Z792,(R u98 Z1840 98),(R u124 Z3003 124),Z4020⟩,⟨Z1064,Z2086,Z3498,(R Z4111 u121 121)⟩⟩,⟨⟨(R u1 Z206 1),Z1337,Z2364,Z3813⟩,⟨Z600,(R u32 Z1627 32),(R (R Z2748 u119 119) u125 125),Z3939⟩,⟨(R u82 Z901 82),(R Z1900 u69 69),(R Z3198 u61 61),(R Z4038 u91 91)⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3594,Z4129⟩⟩,⟨⟨(R u79 Z334 79),Z1447,(R u63 Z2396 63),Z3854⟩,⟨(R Z640 u15 15),(R u98 Z1731 98),Z2793,(R Z3958 u121 121)⟩,⟨Z936,Z1958,(R u63 Z3266 63),Z4057⟩,⟨(R (R Z1177 u95 95) u119 119),Z2228,Z3641,(R Z4147 u121 121)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1501 32),Z2511,Z3899⟩,⟨Z706,Z1766,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3999⟩,⟨(R u82 Z1009 82),(R u40 Z2019 40),Z3337,(R Z4091 u115 115)⟩,⟨Z1211,Z2294,Z3735,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
