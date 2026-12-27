import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2564744 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 128655343566906) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1080961229026295952) (lf 12617996333166656798742) (lf 3244315)) (node (node (lf 10182981059645284720658) (lf 16242311282) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 103366643826842) (lf 139103053766861) (lf 3359055)) (node (lf 1288081172555055118) (lf 5973352521) (lf 1044962122311188646) (lf 3416479)) (node (lf 32438747504683) (lf 1712209) (lf 133605831098546) (lf 95668115193886))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 133603213615283) (lf 5973401625) (lf 3211559)) (node (lf 12282175639) (lf 95509714816837451367415836) (lf 6510338079) (lf 3490139)) (node (lf 123155906789528) (lf 58829174317131) (lf 1630362445917470762) (lf 9664225296)) (node (lf 3288703019) (lf 132506252353681) (lf 206715971502168) (lf 12214255651))) (node (node (node (lf 43432789811215) (lf 123159932829786) (lf 43432789811215) (lf 43432789811215)) (lf 16443187381) (lf 51133398278171) (lf 3359031)) (node (lf 17044376608779) (lf 696397) (lf 1843421) (lf 3506535)) (node (lf 125356406571176) (lf 6241755211) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 1433647) (lf 133605092925651) (lf 16980484317) (lf 113261375242286))) (node (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 101717107875993) (lf 68725718605909) (lf 3440961)) (node (lf 119857371906203) (lf 12027736546106405347394) (lf 958565) (lf 3359091)) (node (lf 15503581351) (lf 44535523139655) (lf 16174948529) (lf 95667980976156)) (node (lf 1450033) (lf 7852433429) (lf 3350935) (lf 123157516910646)))) (node (node (node (node (lf 1237135) (lf 13825065027) (lf 1237135) (lf 1237135)) (lf 63225610018867) (lf 119311441649815) (lf 3408159)) (node (lf 30238247673875) (lf 1548349) (lf 123709890863261) (lf 3260753)) (node (lf 10671546511) (lf 7047028745) (lf 7047274569) (lf 3408255)) (node (lf 58827026554891) (lf 53331750395921) (lf 7852679221) (lf 113260301500446))) (node (node (node (lf 5033385995) (lf 16107814990) (lf 5033385995) (lf 5033385995)) (lf 133053390684339) (lf 6510288969) (lf 3326251)) (node (lf 14429708439) (lf 139100906021037) (lf 6376054863) (lf 3408225)) (node (lf 319523) (lf 50033081278475) (lf 130307900334283) (lf 123154966773776)) (node (lf 3288702989) (lf 50033618231379) (lf 2072701) (lf 14362001443))) (node (node (node (lf 43433863536651) (lf 128657491050586) (lf 43433863536651) (lf 43433863536651)) (lf 30239992635415) (lf 12765570287405265141786) (lf 3506487)) (node (lf 32437673615379) (lf 1745097) (lf 1859683) (lf 3309929)) (node (lf 56628540153895) (lf 7315628109) (lf 132507057873069) (lf 117657945423896)) (node (lf 1360113478899417126) (lf 133055269994707) (lf 2072817) (lf 11677769774))) (node (node (node (lf 7674638247921714299016) (lf 1966309) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33539064487963) (lf 53332555767837) (lf 3178821)) (node (lf 51131384569877) (lf 13893181639) (lf 2007269) (lf 3539315)) (node (lf 3288670217) (lf 52232104534031) (lf 64329148424243) (lf 113260167282716)) (node (lf 3288702993) (lf 14832836821) (lf 3514795) (lf 128655075131446)))) (node (node (node (node (lf 1630359) (lf 15435874371) (lf 1630359) (lf 1630359)) (lf 63225878470707) (lf 972895731106496662) (lf 3522847)) (node (lf 30238650327059) (lf 8389107771) (lf 9298167940976811344076) (lf 3293523)) (node (lf 15100797085) (lf 14564335817) (lf 132506789404841) (lf 3539327)) (node (lf 102816082665643) (lf 132505178595533) (lf 8389566517) (lf 10604027934))) (node (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (lf 4094074901) (lf 123709622509781) (lf 3457327)) (node (lf 1253401) (lf 2621500) (lf 53332555800657) (lf 3539297)) (node (lf 434217) (lf 129206509478091) (lf 129758144512202) (lf 128652524994576)) (node (lf 12684992683) (lf 63228026216531) (lf 68726792364093) (lf 15435874339))) (node (node (node (lf 13892722831) (lf 15033213024) (lf 13892722831) (lf 13892722831)) (lf 1396146124410372118) (lf 120960977617050) (lf 3440955)) (node (lf 50031738740763) (lf 1876181) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 100617059377319) (lf 15906480331) (lf 8855504637150434525356) (lf 15369175064)) (node (lf 97318524510375) (lf 5973385299) (lf 3162371) (lf 16107552814))) (node (node (node (lf 5570207763) (lf 16913309820) (lf 5570207763) (lf 5570207763)) (lf 1414163272302936090) (lf 105180088500219139439820828) (lf 3293509)) (node (lf 12684861595) (lf 127008023109831) (lf 1612345848116297798) (lf 3424633)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 10469810204)) (node (lf 132503030849709) (lf 1761367) (lf 3178765) (lf 12482797626)))) (node (node (node (node (lf 1188989886728896521) (lf 16912449603) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 92487031301390908245950482) (lf 53332287348821) (lf 3260709)) (node (lf 10256777044238889312274) (lf 8389107765) (lf 9298167940976408625308) (lf 3490135)) (node (lf 10537345169) (lf 15638012041) (lf 1080992018976014504) (lf 9663963152)) (node (lf 102266259734699) (lf 114912858284177) (lf 134706483601589) (lf 16107421726))) (node (node (node (lf 1171471) (lf 128657222615126) (lf 1171471) (lf 1171471)) (lf 12685058227) (lf 119311441666201) (lf 3162419)) (node (lf 14564139161) (lf 614467) (lf 1585320401457348688) (lf 3359079)) (node (lf 1876137) (lf 128656686547147) (lf 1941613) (lf 85772107743256)) (node (lf 15906250925) (lf 102157552558725185994768402) (lf 1711436585126035516) (lf 16912449571))) (node (node (node (lf 11745353871) (lf 16107962464) (lf 11745353871) (lf 11745353871)) (lf 828762948696850582) (lf 53332555817045) (lf 3277117)) (node (lf 120407194837147) (lf 56630151028807) (lf 133056612303075) (lf 3309933)) (node (lf 127005875314855) (lf 15906611405) (lf 16175177937) (lf 133051108442136)) (node (lf 792729753094504590) (lf 6241853525) (lf 3260675) (lf 12214362166))) (node (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 103916399648923) (lf 139103322218715) (lf 3342663)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 128108608413863) (lf 3187075)) (node (lf 15637881001) (lf 936862535504150670) (lf 134156727894226) (lf 16107405340)) (node (lf 132503030833297) (lf 47834326425623) (lf 3375385) (lf 123157785346106))))) (node (node (node (node (node (lf 1237129) (lf 16107651130) (lf 1237129) (lf 1237129)) (lf 1080961228892078224) (lf 12617996332616565440534) (lf 3490077)) (node (node (lf 10182981059645553156114) (lf 16913399932) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 103366643761306) (lf 121510733389981) (lf 3457359)) (node (lf 1288081172555022350) (lf 7047094345) (lf 127558852591782) (lf 3506557)) (node (lf 58827026571307) (lf 53331750412365) (lf 2007157) (lf 100066161770526))) (node (node (node (lf 2885804043) (lf 15369617486) (lf 2885804043) (lf 2885804043)) (lf 133603213631667) (lf 6510288981) (lf 3309863)) (node (lf 14429659287) (lf 103916399665309) (lf 6376087639) (lf 3244381)) (node (lf 123155906789520) (lf 58829979623499) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 4094009387) (lf 8855446076609906966728) (lf 25233883240) (lf 12482723875))) (node (node (node (lf 43433863553039) (lf 14630559834) (lf 43433863553039) (lf 43433863553039)) (lf 16443220149) (lf 12765570287955625001034) (lf 3408183)) (node (lf 32437673631771) (lf 827477) (lf 15101272273) (lf 3539303)) (node (lf 1368103) (lf 7315497035) (lf 13429788191944442740780) (lf 102264782405656)) (node (lf 26941189349415) (lf 133605361361107) (lf 16980484285) (lf 117659421818926))) (node (node (node (lf 26939175854093) (lf 15704342629) (lf 26939175854093) (lf 26939175854093)) (lf 101716906541208) (lf 68725718605901) (lf 3506497)) (node (lf 119859250954395) (lf 12027736550504451858498) (lf 1876195) (lf 3391859)) (node (lf 15503646887) (lf 44535523139599) (lf 1085497268139327664) (lf 100066027552796)) (node (lf 3288719405) (lf 14564368595) (lf 3416479) (lf 12214640694)))) (node (node (node (node (lf 1368207) (lf 14362001475) (lf 1368207) (lf 1368207)) (lf 63225878454323) (lf 118211661586583) (lf 3440927)) (node (lf 30238650343447) (lf 4094124085) (lf 139103322218653) (lf 3342673)) (node (lf 87421510402190) (lf 14027399367) (lf 7047274537) (lf 3441023)) (node (lf 90067113590792198824411146) (lf 53331750363153) (lf 68727329415253) (lf 117658348077086))) (node (node (node (lf 1155085) (lf 133054732320846) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 53332287234073) (lf 3359023)) (node (lf 118209782210711) (lf 139100906021021) (lf 6376054815) (lf 3440993)) (node (lf 352291) (lf 99740291179273090748661770) (lf 130307900334251) (lf 9664503824)) (node (lf 7315267629) (lf 63227757764691) (lf 68727329366109) (lf 14630469667))) (node (node (node (lf 43433863667727) (lf 16107913306) (lf 43433863667727) (lf 43433863667727)) (lf 170427993702438) (lf 121510733373595) (lf 3522871)) (node (lf 50029859659795) (lf 1876169) (lf 63229100089443) (lf 3342697)) (node (lf 56628540203047) (lf 100344827939109294114947084) (lf 139104127639757) (lf 119856968712216)) (node (lf 1360113478899417102) (lf 133055538430163) (lf 2072801) (lf 15369355310))) (node (node (node (lf 1543675923) (lf 16241279077) (lf 1543675923) (lf 1543675923)) (lf 33539064422427) (lf 68725987057741) (lf 3195205)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 1892455) (lf 3309941)) (node (lf 7046832169) (lf 52232104501263) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 3288670225) (lf 16443449557) (lf 3547567) (lf 16107618358)))) (node (node (node (node (lf 1630375) (lf 15704342595) (lf 1630375) (lf 1630375)) (lf 63225610002451) (lf 118761685827734) (lf 3178789)) (node (lf 47830836371475) (lf 68723570860085) (lf 8265136760400524181660) (lf 3342675)) (node (lf 10671562897) (lf 15638077641) (lf 1080992019110461640) (lf 83572547584016)) (node (lf 129204361732267) (lf 114912858316945) (lf 112434676543674628493180980) (lf 15369224222))) (node (node (node (lf 9887797121270329483274) (lf 14362124374) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7852236853) (lf 119311441764505) (lf 3522863)) (node (lf 1261056275853262868) (lf 21475328048) (lf 12986944728738600517712) (lf 3162467)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 129758144512170) (lf 16107307024)) (node (lf 11611234445) (lf 50033618214931) (lf 1711436585663037532) (lf 15704342563))) (node (node (node (lf 96217938927759) (lf 15369764960) (lf 96217938927759) (lf 96217938927759)) (lf 828762948696850582) (lf 120960977551514) (lf 3473723)) (node (lf 85231410240267290920763402) (lf 125358554317000) (lf 133606435250403) (lf 3457387)) (node (lf 11745435815) (lf 13758980237) (lf 9298226494919463764140) (lf 126454038577176)) (node (lf 97318524477583) (lf 6241820755) (lf 3187075) (lf 133052584837166))) (node (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 11584825526706189451290) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 14832345243) (lf 14430101703) (lf 1612345848116297766) (lf 3449251)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 134706483716307) (lf 15369207836)) (node (lf 97318524493969) (lf 48934106587159) (lf 3178773) (lf 113262180548666)))) (node (node (node (node (lf 10268844169) (lf 117661569302606) (lf 10268844169) (lf 10268844169)) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3309861)) (node (lf 10671562903) (lf 4094009373) (lf 6510338139) (lf 3539287)) (node (lf 15100780697) (lf 8560262142083443769480) (lf 1925227) (lf 95667175669776)) (node (lf 128654538801323) (lf 132506252353743) (lf 1103514964915290292) (lf 133051511095326))) (node (node (node (lf 17043571204107) (lf 16107880534) (lf 17043571204107) (lf 17043571204107)) (lf 12148170901) (lf 1008925627905638600) (lf 3277107)) (node (lf 7969822186296669536392) (lf 680003) (lf 1585320401457315920) (lf 3408231)) (node (lf 1482925) (lf 128657491853515) (lf 68726792478797) (lf 86871619387416)) (node (lf 12684992653) (lf 102158438002440724053245970) (lf 16980549869) (lf 100067235512366))) (node (node (node (lf 13892837519) (lf 133055940280416) (lf 13892837519) (lf 13892837519)) (lf 101167352037526) (lf 53332555817037) (lf 3350935)) (node (lf 120409073885339) (lf 56630687899719) (lf 827491) (lf 3342701)) (node (lf 15503532199) (lf 14832738445) (lf 16175177905) (lf 138548666662936)) (node (lf 96768768688270) (lf 7852466261) (lf 3285391) (lf 113261912113206))) (node (node (node (lf 5570256915) (lf 16108044394) (lf 5570256915) (lf 5570256915)) (lf 103916399583387) (lf 123709890977949) (lf 3244363)) (node (lf 1302559) (lf 5973286983) (lf 127008828350631) (lf 3219847)) (node (lf 15637749897) (lf 114363102478478) (lf 134156727894194) (lf 133051376877596)) (node (lf 132503030800529) (lf 52232641372183) (lf 3424537) (lf 12483076154))))) (node (node (node (node (node (lf 1368201) (lf 133053390143546) (lf 1368201) (lf 1368201)) (lf 1466419) (lf 119311441748167) (lf 3522845)) (node (node (lf 1237015) (lf 138554706460786) (lf 1237015) (lf 1237015)) (lf 846779546229620890) (lf 139103053766813) (lf 3490127)) (node (lf 10671579287) (lf 5436416009) (lf 127008761233574) (lf 3359103)) (node (lf 32438747488267) (lf 53331750412361) (lf 8389566579) (lf 102265185058846))) (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 102266796671155) (lf 53332287332377) (lf 3162411)) (node (lf 118209782161559) (lf 139100906021045) (lf 6376087631) (lf 3318163)) (node (lf 123155906756752) (lf 50032947060747) (lf 13355929156955920744490) (lf 117657408552976)) (node (lf 7315234859) (lf 8855446076609772716176) (lf 25233883224) (lf 548899))) (node (node (node (lf 25840603750411) (lf 15369715802) (lf 25840603750411) (lf 25840603750411)) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3424567)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 1843417) (lf 3178857)) (node (lf 30239724216359) (lf 6241787981) (lf 139104396091627) (lf 10201096216)) (node (lf 26941189349391) (lf 133605361377491) (lf 1139544861982818492) (lf 119858445107246))) (node (node (node (lf 44533509398543) (lf 15705350250) (lf 44533509398543) (lf 44533509398543)) (lf 1531963) (lf 68725718605853) (lf 3522881)) (node (lf 119859250970779) (lf 118211393167559) (lf 1908965) (lf 3424627)) (node (lf 1384489) (lf 44535523106831) (lf 1990771) (lf 102265050841116)) (node (lf 3288719401) (lf 14832804051) (lf 3449251) (lf 15369420854)))) (node (node (node (node (lf 1630351) (lf 14630469699) (lf 1630351) (lf 1630351)) (lf 63225475784723) (lf 118761685926086) (lf 3473695)) (node (lf 47830836387863) (lf 4094124077) (lf 139103053717661) (lf 3162451)) (node (lf 10671595673) (lf 14564270279) (lf 13282128667113555558440) (lf 3473791)) (node (lf 90068884478223274941366282) (lf 12396576851988690042896) (lf 68727329415221) (lf 119857371365406))) (node (node (node (lf 15944059559947) (lf 138552290541646) (lf 15944059559947) (lf 15944059559947)) (lf 4094074931) (lf 6510288921) (lf 3408175)) (node (lf 14429905047) (lf 1135011022027194524) (lf 6375989279) (lf 3490145)) (node (lf 417827) (lf 99740291233316286277107722) (lf 130307900137643) (lf 15369109520)) (node (lf 7315365933) (lf 63228026200147) (lf 68727329366077) (lf 15033172003))) (node (node (node (lf 10671497359) (lf 133055537627226) (lf 10671497359) (lf 10671497359)) (lf 170427993702422) (lf 120410684874907) (lf 3359035)) (node (lf 32437673615371) (lf 1745101) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 10847144907794660253730) (lf 14027432139) (lf 139104127639725) (lf 123155503644696)) (node (lf 1360113478899384334) (lf 133055538446547) (lf 1974497) (lf 126455514972206))) (node (node (node (lf 1812111379) (lf 16242221170) (lf 1812111379) (lf 1812111379)) (lf 1414163272303001642) (lf 53332555702301) (lf 3227973)) (node (lf 10478164998020038606860) (lf 14430052551) (lf 57731273482279) (lf 3252619)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 11215841098488869093392) (lf 16443482325) (lf 3383707) (lf 133053121708086)))) (node (node (node (node (lf 891803995751956616) (lf 1966147) (lf 891803995751956616) (lf 891803995751956616)) (lf 63225878437907) (lf 118211594469526) (lf 3195173)) (node (lf 47832446984211) (lf 68723570860061) (lf 9298167940976811344028) (lf 3359063)) (node (lf 15100797081) (lf 15638143177) (lf 1080992019110461608) (lf 85771570872336)) (node (lf 129205167038635) (lf 123709085573321) (lf 139104664576213) (lf 126454441230366))) (node (node (node (lf 95118293082253) (lf 15369683030) (lf 95118293082253) (lf 95118293082253)) (lf 7852171285) (lf 123709622509769) (lf 3211569)) (node (lf 1261056275853262856) (lf 2621488) (lf 12986944728738600517712) (lf 3309923)) (node (lf 1417385) (lf 129207314800843) (lf 129758144315562) (lf 133050571571216)) (node (lf 15906218155) (lf 63227757748243) (lf 1711436585663037500) (lf 1966115))) (node (node (node (lf 113810124972175) (lf 126458870415456) (lf 113810124972175) (lf 113810124972175)) (lf 101167352135846) (lf 120410617757850) (lf 3506491)) (node (lf 85232590957988797898440714) (lf 1630279) (lf 128658297356515) (lf 3178861)) (node (lf 127005338443943) (lf 14832771277) (lf 9298240007367613317292) (lf 128653061865496)) (node (lf 792729753094504590) (lf 7852433491) (lf 3195139) (lf 138550143057966))) (node (node (node (lf 3422740499) (lf 16108011622) (lf 3422740499) (lf 3422740499)) (lf 1414162721943142426) (lf 123709890978005) (lf 3162439)) (node (lf 121506572230797) (lf 15503843527) (lf 1612345848116068390) (lf 3506553)) (node (lf 15637815465) (lf 114912858300615) (lf 134706483585203) (lf 126454307012636)) (node (lf 132503030849705) (lf 52232775721031) (lf 3277077) (lf 117660227125306)))) (node (node (node (node (lf 11342585993) (lf 119860592590926) (lf 11342585993) (lf 11342585993)) (lf 102816619602099) (lf 6510288983) (lf 3326245)) (node (lf 100615985504407) (lf 8389107757) (lf 6510338135) (lf 3359067)) (node (lf 15100780689) (lf 1663051) (lf 58830516477995) (lf 100065222246416)) (node (lf 128655344107691) (lf 123709085573265) (lf 1135041811574325428) (lf 138549069316126))) (node (node (node (lf 25839664226315) (lf 133055269191766) (lf 25839664226315) (lf 25839664226315)) (lf 16443154611) (lf 1008925627771322520) (lf 3309875)) (node (lf 1269787) (lf 811075) (lf 1585320401323098192) (lf 3424615)) (node (lf 1876141) (lf 1679437) (lf 68726792478765) (lf 10200834072)) (node (lf 15906218125) (lf 102158438020455122562727954) (lf 16980549853) (lf 102266258800686))) (node (node (node (lf 13892968591) (lf 138553498501216) (lf 13892968591) (lf 13892968591)) (lf 100617260679318) (lf 68725987057755) (lf 3375425)) (node (lf 120409073901723) (lf 56630687948871) (lf 860261) (lf 3285391)) (node (lf 12282355879) (lf 15906480269) (lf 16175145169) (lf 86871887822876)) (node (lf 96768768655502) (lf 7852499029) (lf 3293443) (lf 117659958689846))) (node (node (node (lf 5570453523) (lf 133056611369066) (lf 5570453523) (lf 5570453523)) (lf 102816351084699) (lf 139103053766869) (lf 3342667)) (node (lf 17044242358287) (lf 7047028807) (lf 127558852821190) (lf 3375485)) (node (lf 8560118009301034123400) (lf 114363102445710) (lf 134156727763122) (lf 138548935098396)) (node (lf 797232803100295312) (lf 12617996333166656897094) (lf 3490073) (lf 15369453626))))) (node (node (node (node (node (lf 1630345) (lf 138550948364346) (lf 1630345) (lf 1630345)) (lf 32439284441139) (lf 119311441748119) (lf 3359007)) (node (lf 17044108140563) (lf 102816283967642) (lf 123709890928797) (lf 3539279)) (node (lf 10671579279) (lf 7047159881) (lf 1908841) (lf 3383707)) (node (lf 58827831894059) (lf 53331750412305) (lf 7852679253) (lf 10603749406))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 133053122248883) (lf 5973385241) (lf 3309867)) (node (lf 12282224791) (lf 103916399599773) (lf 6376087583) (lf 3375457)) (node (lf 123155772539024) (lf 58829979639883) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 4094042157) (lf 1728595) (lf 25233784920) (lf 13825064995))) (node (node (node (lf 43432789794827) (lf 126458467762266) (lf 43432789794827) (lf 43432789794827)) (lf 1499191) (lf 12765570287955624935450) (lf 3473719)) (node (lf 50031738724379) (lf 1679561) (lf 1843409) (lf 3211625)) (node (lf 56628003282983) (lf 7315529805) (lf 132507057873101) (lf 113259898847256)) (node (lf 26941189316623) (lf 119861130461395) (lf 3129438) (lf 123156980039726))) (node (node (node (lf 14027202705) (lf 1966181) (lf 14027202705) (lf 14027202705)) (lf 33539064487979) (lf 68725987057749) (lf 3547567)) (node (lf 1286173) (lf 127007486189767) (lf 1941733) (lf 3506547)) (node (lf 3288670247) (lf 52232104534087) (lf 64329148555315) (lf 10469531676)) (node (lf 3288719377) (lf 16443416787) (lf 3482023) (lf 126456051843126)))) (node (node (node (node (lf 1368215) (lf 15033172035) (lf 1368215) (lf 1368215)) (lf 32439284424723) (lf 118761685926038) (lf 3490079)) (node (lf 47832447000599) (lf 4094124061) (lf 139103053652125) (lf 3277139)) (node (lf 10671595665) (lf 15638012103) (lf 132506789404873) (lf 3506559)) (node (lf 90068884532266470469812234) (lf 123709085573325) (lf 8389566549) (lf 123155906297886))) (node (node (node (lf 42332338626571) (lf 119861129461846) (lf 42332338626571) (lf 42332338626571)) (lf 7852171315) (lf 5973286937) (lf 3440943)) (node (lf 963870386419859607) (lf 21475328048) (lf 1843297) (lf 3514795)) (node (lf 811043) (lf 120410416455883) (lf 129207851638955) (lf 126453501706256)) (node (lf 11879686315) (lf 63227623530515) (lf 68727329235005) (lf 1876003))) (node (node (node (lf 11745239183) (lf 138553095848026) (lf 11745239183) (lf 11745239183)) (lf 170427993604118) (lf 120960977617098) (lf 3391803)) (node (lf 50029859659787) (lf 1876173) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 10847144912192706764834) (lf 14832738507) (lf 9298240007368016167116) (lf 10201374744)) (node (lf 1360112928808026126) (lf 1744981) (lf 16913400032) (lf 128654538260526))) (node (node (node (lf 3422724115) (lf 16912449637) (lf 3422724115) (lf 3422724115)) (lf 1414163272303001626) (lf 68725987057693) (lf 3260741)) (node (lf 10478164998020038557708) (lf 15503794375) (lf 57731273252903) (lf 3375481)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 97318524526737) (lf 16443416725) (lf 3211529) (lf 138550679928886)))) (node (node (node (node (lf 22541666230281) (lf 16241279043) (lf 22541666230281) (lf 22541666230281)) (lf 92484965266054652776169490) (lf 1777753) (lf 3227941)) (node (lf 47832447049751) (lf 4094074909) (lf 9298167940976811278492) (lf 3424599)) (node (lf 15100797073) (lf 14564270217) (lf 1049465172316979368) (lf 86871082516496)) (node (lf 129205167055019) (lf 132505178595529) (lf 139104664576181) (lf 128653464518686))) (node (node (node (lf 112161730035853) (lf 126458199326806) (lf 112161730035853) (lf 112161730035853)) (lf 12416622771) (lf 123709622509721) (lf 3244337)) (node (lf 14563877013) (lf 581699) (lf 1585320401457348696) (lf 3342691)) (node (lf 1482921) (lf 119860593524939) (lf 129207784521898) (lf 138548129792016)) (node (lf 12685025453) (lf 63228026183699) (lf 1711436585662906428) (lf 16241279011))) (node (node (node (lf 113811198713999) (lf 128657893703776) (lf 113811198713999) (lf 113811198713999)) (lf 101167352135830) (lf 1810525) (lf 3522875)) (node (lf 102815008792731) (lf 47834058006599) (lf 133056343867619) (lf 3244397)) (node (lf 12282306727) (lf 15906513101) (lf 132507057856689) (lf 16107372568)) (node (lf 96768768688294) (lf 5704933397) (lf 3227907) (lf 102266795671606))) (node (node (node (lf 5570224147) (lf 133056342933606) (lf 5570224147) (lf 5570224147)) (lf 103916399648939) (lf 123709890977997) (lf 3211591)) (node (lf 14832607389) (lf 15503909063) (lf 1612345298024710182) (lf 3539321)) (node (lf 12416524425) (lf 114363102478534) (lf 133605898215603) (lf 128653330300956)) (node (lf 132503030849681) (lf 52232641470487) (lf 3211543) (lf 119859250413626)))) (node (node (node (node (lf 92919001391241) (lf 123159127523406) (lf 92919001391241) (lf 92919001391241)) (lf 133602945179827) (lf 53332287348761) (lf 3162407)) (node (lf 118208171548823) (lf 8389107741) (lf 6510338127) (lf 3391835)) (node (lf 15100747921) (lf 50033081294923) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 128655344124075) (lf 132505178595473) (lf 7852597337) (lf 11677319203))) (node (node (node (lf 25840603766799) (lf 138552827412566) (lf 25840603766799) (lf 25840603766799)) (lf 12685090997) (lf 1794139) (lf 3326259)) (node (lf 17044376608787) (lf 598083) (lf 15101305049) (lf 3457383)) (node (lf 1876149) (lf 5436448843) (lf 68726792233005) (lf 95667712540696)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 16980549821) (lf 11677491246))) (node (node (node (lf 113811198828687) (lf 15435874405) (lf 113811198828687) (lf 113811198828687)) (lf 101717107974297) (lf 53332555816989) (lf 3408193)) (node (lf 102265185861787) (lf 12027664488512367419458) (lf 893029) (lf 3482023)) (node (lf 127005875364007) (lf 1695823) (lf 16175145137) (lf 10469269532)) (node (lf 96218677297294) (lf 6241820693) (lf 3326211) (lf 119858981978166))) (node (node (node (lf 46732801187861) (lf 138554169589866) (lf 46732801187861) (lf 46732801187861)) (lf 103366643826858) (lf 121510733455517) (lf 3391821)) (node (lf 1288081172555055126) (lf 4899528713) (lf 127558852821158) (lf 3391869)) (node (lf 1400875) (lf 113813011087502) (lf 1099011914909499570) (lf 10603487262)) (node (lf 1080961229026328720) (lf 12617996333166656897046) (lf 3522841) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a443c3c50819 0xdf419888898622 0xc2c1bd488b86fe 0x28c209488d86fe) (w 0xcc416982e5111f 0x1ae638386b89123 0x1974303c7070c0d 0x18ba44ac0ff1127)) (q (w 0x10b43a948978de6 0x226e383865c9133 0x1d5a44ec8930565 0x3fa44fc859085a) (w 0x17ac33248a181a2 0x2152451c2b50ccb 0x17a433148999132 0xa02452c60f056a))) (q (q (w 0x1bcc37848a7817a 0x168c455c6611153 0x14c4448889e915b 0x105c179840d0ae6) (w 0x16ec2e585c909d2 0x3443fc48af8b2a 0x22ce188843c9163 0x14c41bb8573081a)) (q (w 0x22d62ca85bb0b96 0x216245bc4d309f9 0x22ee2e488b98b96 0xdf445ec0090825) (w 0x23061898315117f 0x1052461c5c910b1 0x10e416948c58146 0x14c41988891118f)))) (q (q (q (w 0x16ec27488c50ae6 0x1c1c31545738b2a 0x40c30386ee8b77 0x1d5c24d808b0b4a) (w 0x97442587eb0f32 0x101c01c805b0016 0x22462c184e91116 0x231637886f30d55)) (q (w 0x232e2d288c98976 0x12ea466c84b0936 0xe0446648cf8942 0x224420980030636) (w 0x22bc2e485830aea 0xb4c46083351176 0x22d427485950662 0x2444545738ae6))) (q (q (w 0x13a42b9840d082a 0x181c35345738b2a 0x224638785c69117 0x40c457c60f0bd2) (w 0x17b438285c6916b 0x1bba460c6ef1177 0x1c1c35348cd8e0e 0x234e44588ce91a3)) (q (w 0x171c35387070e09 0x193246bc4bb11ab 0x236e35388d98e0e 0x4cc33886a50c35) (w 0x23042d248dd858a 0x169445582b491bf 0x238e2f386be91c3 0x234c07f48e589ee))))) (q (q (q (q (w 0x15ce179857291a7 0x190244dc89b0c55 0xcd422748cd919a 0x17242b9883a91cf) (w 0x23a60b885188ae7 0xdf2475c3c5089d 0xd3444448ed8012 0x21ea478c37d11df)) (q (w 0x15ce2b988f38b92 0xe4c1ccc39905a5 0x107424e88ca91eb 0xcc41bd838110b2) (w 0x13a4174800d05a6 0x16542e585c90b06 0x18462f5861091ef 0xdfc1be83310731))) (q (q (w 0x65c0ef439980a2 0x238247dc15d11f3 0xdf402e87d103ce 0x23f41c088d691fb) (w 0x107424e85c90b06 0x23ee02e88fa91fb 0x172442c88f711f9 0x2f414148fd8b96)) (q (w 0x2406111827e91ff 0xe642e488fd0e65 0x1654479857311ee 0x117c3bc439989d2) (w 0x1b7c30645739096 0xb541bf48f38c62 0x23f6147877891ef 0x200a481c2d506f9)))) (q (q (q (w 0x50c12e49058b92 0x1274417490789ee 0x128c42049098936 0x402484c9091062) (w 0x23c41bf490b81a2 0x140c0bc825491e3 0x12843c6490d82b2 0x129c3c7490f8936)) (q (w 0x72a487c90f1082 0x107446b4911830e 0x140a489c7f50ff2 0xe741be491582c2) (w 0x18e637c8638922f 0x246609982190c26 0x15e248dc0ab0215 0x24761e0840f07d6))) (q (q (w 0x167248fc291055d 0xc4420949218482 0xe4416949238616 0x249e4798100924b) (w 0x404453c289114d 0x179c32e860d0562 0x18ae31586310bda 0x1972494c08b0205)) (q (w 0xac4136892b91b2 0x1bb4336492d8522 0x11c623882c50d46 0x2172497c15f09fd) (w 0x224c08149318b92 0x1c0435449338566 0x1abc35649358dfe 0x1a0a49cc663126f)))))) (q (q (q (q (q (w 0x1abc342493b8dbe 0x24f62f286448d0b 0x197a49fc88b0971 0x1a724a0c6ff0e02) (w 0x251635389438e0e 0x18244a3c7010c9d 0x252e1ca82d29293 0x252a4a6c2f106ed)) (q (w 0x1c2c2e3494b88ee 0x12041978452929f 0x231e21988c692a3 0x20c24a9c5e70c61) (w 0x168a4aac49f0952 0x12743e3495789ba 0xe3c16949598f86 0x1e24255881a92b7))) (q (q (w 0x12b4254878a92bb 0x126c422495d92ba 0x1c1c320495f90a6 0x22ae45585a492c3) (w 0x93c4b1c9610cb9 0x259e102826e92cb 0x183c12785e90c91 0x25ae379869692d3)) (q (w 0x25be200896d8c16 0x1bbc4b8c7070d29 0x25d649e860a92e7 0xacc4bbc8bb0cb9) (w 0x18c436f870c92f3 0x25ee0e686318b8e 0x972319c5eb0c65 0x1204169497d82be)))) (q (q (q (w 0x1f8420e87dc92ff 0x260e4b886a69303 0x183a4c2c7010dfd 0x193413745e98bd2) (w 0xacc307c65d0bda 0x261e02f81da8c9b 0x186410d85db0c75 0x262641a81408bb7)) (q (w 0x5024c5c6690589 0x178430e498d90e2 0x1a041b845e18266 0x12ac24e878e8c3b) (w 0x2646274857a931f 0x235425c499389c6 0x265e49c82b2932b 0x1fd24ccc0dd0215))) (q (q (w 0x18724cdc7f9093a 0x65c29a461d8bda 0x187630e86a6933b 0x190a4cfc05f0215) (w 0x81414049a1928e 0x269626985329347 0x1a024d3c49d0971 0x26a635386818e0e)) (q (w 0xdf24d5c7010d3d 0x24ec30649ad85ca 0x5542888502935f 0x191644b86449363) (w 0x77a44bc96f0205 0xec442349b382be 0xa44147877c936b 0x26e614f8978936f))))) (q (q (q (q (w 0x26ee3ff828f0ee9 0x26f63b0829f0fa9 0x1e2a4dfc8a50205 0x263e4c788310942) (w 0x270642a84a10f29 0x1e6c4e1c4cb0f2d 0x271e2658856938b 0x27164e284a110b6)) (q (w 0x27263c984a110a5 0x272e3b780c51081 0x273627184e90af1 0xe92387c6af0e1d) (w 0xdf41bf8311069a 0x274620e87c2939f 0x1dbc42e84651081 0xc6e287831a93a7))) (q (q (w 0x275627383570aa9 0x275e16482cd0749 0x1b324ecc5850b49 0xbd41be46cd8e0e) (w 0xa540c3827093b7 0x277e0f382b493bb 0x1b82372c6f30dc9 0x5cc0fe46e18e0e)) (q (w 0x27864a082b083fb 0xefc16949e38b6e 0x1b8c380864293cb 0x27a6179837e93cf) (w 0x169a4f5c8c50979 0xe041be49ed8dde 0x154e273855293df 0x27c611b823f0501)))) (q (q (q (w 0x66a4f9c60f0561 0xa044fac2870362 0x207c252884093ef 0x27ee37c85d093f3) (w 0x27f609980010c26 0x168a4ffc1830312 0x161c2d24a018a0e 0x281621685a49407)) (q (w 0x1b8a503c2890501 0x1b843774a098e02 0x28360c381ce9417 0x13dc37187010d75) (w 0xfde1fb83fb0ae2 0xaca1fdc5850f39 0xa44371c1cb1136 0x17440004a0f83ce))) (q (q (w 0x190412645d18ba6 0x174e37782050bda 0x15ba2f6c01106f9 0x26841284a118b0a) (w 0x93c46685a69427 0x285e0d7819c942b 0xac450cc92b04e1 0x216c24f882a9437)) (q (w 0x1f8424f87da943b 0x20b424f885c943f 0x288e06e84509443 0x27e424d849f1039) (w 0x28961cb82d293f3 0x73a513c21104e9 0x17ac32b4a298296 0x195e2c285b68bd7))))))) (q (q (q (q (q (q (w 0x2812515c3350a61 0x13da4f5c42d13d6 0x138c26b4a2d8296 0x179e2f3864689af) (w 0x15ba517c33506fd 0xa02518c24b13ce 0x127440d4a3381ee 0x242419a8a35903e)) (q (w 0x15142994a3792aa 0x127c25087889473 0x207c256878e9477 0x243c19a8a3b9476) (w 0x28fe14789f2947b 0x28fa520c19703b5 0x12843a64a438422 0x12843c14a458e76))) (q (q (w 0x11f44bf4a478fc2 0x28d2524c44f12ff 0x258c126495592aa 0x12843c04a358562) (w 0x12843cb4a4b8f8e 0x1b7c3694a4d90ae 0x289c29386530da7 0x6c40db81da949f)) (q (w 0x92c2f386be94a3 0x84413745e789ee 0x294e38086ce8d7f 0x9b252ac39706f9) (w 0x16c50f4a578bd6 0x1fcc24f87f894b3 0x297606e828694b7 0x209252fc14b0495)))) (q (q (q (w 0x1a32530c855093e 0x298e334868d8df2 0x252a532c5851059 0xcd422a494b88ea) (w 0x29a628385a694cf 0x1f44535c1e70e65 0x29be263837c94db 0x29c602d800f0215)) (q (w 0x13da539c2e50825 0x1b3c35e852706ce 0x18b431785e30bca 0xd9e2658187039e) (w 0x1af22f1c3c508a9 0xbc41bf45e58de6 0x1b3e23b84528c5b 0x113a53ac47705a5))) (q (q (w 0x4c20a4a7788ee 0xfa41694a79801e 0x2c009837894f7 0x29fe172837694fb) (w 0x103a540c0130825 0xd3c2284a83861a 0x2a1e09d8202950b 0xb4a527c4cb149d)) (q (w 0x1052544c431086a 0xfa42284a8b85e6 0x282c2d24a8d85a6 0x2a462628412951f) (w 0x15ba549c13504c5 0x2a562c285a51416 0x29d254bc3e505a5 0x10842d24a9988ea))))) (q (q (q (q (w 0x7fa54ec5851537 0x9320ffc201026a 0xdd420642019342 0xe561ca895a86eb) (w 0xdda4adc05f06fd 0x129442249a18736 0x8441004a9f9046 0x27ec3344201944e)) (q (w 0x15ea334c2c50002 0x88c12e49fb8992 0x2a8e11182869543 0x2a963e084a90f85) (w 0x2a9e41d84a91051 0x2aa63e184a30f89 0x2aae41d84a31095 0x215a26ac4e309a9))) (q (q (w 0x1f1a556c827093e 0x12da557c7c1093e 0xb3424b4997932e 0xf142074495892a) (w 0x12041998452892f 0x2ace463888e9563 0x114455ac3ed0af1 0xa3c3264ab78786)) (q (w 0x2aee19a83769573 0xad2541ca830829 0x1c7255ec24d12c6 0x176c0994abf807e) (w 0xd541ad80688bb7 0x7840ed8a6c86b7 0x2b0e32e82b09583 0x3fa542ca8508a9)))) (q (q (q (w 0x1602562c4ab011a 0x1c043044ac78446 0x2b2e2c288de9593 0x1c2246ac8d5096d) (w 0x171c2218acd9356 0x2b4624d845d159f 0x19a200bc0170169 0x2b0a18fc31f0652)) (q (w 0xc2c2814329853e 0x134c2bc4ac38626 0x2b5619c844e95a7 0x2b5e12689750205) (w 0x166a56cc29f0561 0xac22bac23d0aea 0x37414048ab9156 0x141c2c185a095b7))) (q (q (w 0x12ea56ec4fd0af2 0x1a7a56fc4011306 0x314223469f9592 0x222c25d4ac9864e) (w 0x2b8602083870202 0xcda571c0c301fd 0x1052572c2d3077e 0x11742234ae785e2)) (q (w 0x25164a284b695d3 0x196c33e4aeb888a 0xcae000832b0bbe 0xdf2576c54b0a61) (w 0x88c2bd4aef80aa 0x12ec4d4836c95e3 0x22be45780fe95e7 0x93257ac0411169)))))) (q (q (q (q (q (w 0x15143ea497592ea 0x25bc07f4af78fa2 0x144427f496f812e 0x2bee1c284ba95f3) (w 0x2bda57ec42d096d 0x2c0646a8aff88ba 0x1a62581c0d1115d 0x12da387c5c70e1e)) (q (w 0x2c1637f87010d52 0x2352583c7090b8d 0x98412d4b0988de 0x117446a4b0b82ae) (w 0x1bfc3808708961b 0x1c262d986ff8b8e 0x12da339c6730589 0x2bfe38386a715fe))) (q (q (w 0x1692587c1570281 0x160c46f4b118dde 0x15540ad8af89627 0x4c27f4af98282) (w 0x1f4258bc4fd162b 0x2c6e3e38b198b9a 0x12dc320c8d10c81 0x171a468c08b049a)) (q (w 0xa443de4b1d8e1a 0x2c062528b00963f 0x1c1438386a70971 0x1a6635786989643) (w 0x171c13a85eb0e21 0x192e333864a9647 0x2c962e3824d0e22 0x2c343e34b27811e)))) (q (q (q (w 0x2b42078a891653 0x103a595c2cd0f96 0x1f02596c40d0022 0x1e040548a8b1602) (w 0x1cfc59587bb11a2 0x2a243e3845d0866 0x15f410282cd0f96 0x105c24d8b2d07d6)) (q (w 0x1f2c5968a890f8e 0x2aa459448d1859a 0x2c643e288d10f8a 0xdec00683769603) (w 0x2c6c46889d09653 0xdfa468c7c51602 0x2a2c1798b018012 0x23464688af69657))) (q (q (w 0x1ab435787030b71 0x1f5429c89bd096e 0x1f0c4e887c7093a 0x11f41f487c7165a) (w 0x113c22b847f08ea 0x274458945b991a2 0xfac5968aa51636 0x16e429483350af2)) (q (w 0xe6c59445b991a2 0x4c008825a8e07 0xb4c2a387d091a3 0x16e63e585b915ef) (w 0x2c4e12a800f04ad 0xb741fe8aff0d29 0x27442ac8b290f82 0x151c16983c10f86))))) (q (q (q (q (w 0x16e41d387cb0fa2 0x2bfe3e3849b0f9a 0x1c1c35389d1096d 0x1f5422e84430d3a) (w 0xb4c1e087d10a8a 0x126c57f831d06a2 0x1f1c2dc83a70f96 0x2bfe04b80fe8d3b)) (q (w 0x1a743e283c315ed 0x1a7658c85b90f96 0x164c33886a50dd5 0x5cc12d4af7858a) (w 0x1aac4b583fe9637 0x2cc6008825c965f 0x13fa599c1990a6d 0x19b41624b3582b2))) (q (q (w 0x25164a284428cdb 0x141259bc2f50a09 0x2c1a474c4fd11d2 0x193e138864f0e02) (w 0xdf259cc2430501 0xbd42828b3b8016 0x2cca59fc4d3167b 0x14440a08221066e)) (q (w 0x2cfa599c4d3162e 0xf9c2bd8b330ab2 0x15242a382d30786 0x134c2dc87cb0fa2) (w 0x126c58645b98d3a 0x2cce06882748d3b 0x235259fc2d50821 0xcc45944b41882e)))) (q (q (q (w 0x2d1616983951687 0x111a53bc33314ed 0x19c41624b4781a2 0x2d26199844e8ce3) (w 0x16725a5c4a70b8d 0x2d362bc8581047a 0x16825a7c3331491 0x2d045964b51918a)) (q (w 0x126c46a4b538f8e 0x126c22e8b5313a2 0x2d563e885cd0f8e 0x2d545abc5c90fa9) (w 0x26a425c4b558fa2 0x26a61c3804106de 0x113c23b845716a5 0xb4c5aa87c50666))) (q (q (w 0x11dc5958aaf0f96 0x1f2c1698333089e 0xb125a9cb550f8a 0x2d661de8a6394c6) (w 0x1004284806b07ae 0x1a5427880eb07fa 0x199c38386c10c0a 0x1ab435886a70d5e)) (q (w 0x27443e084b705ba 0x2d4c3e18b29154a 0x1f543b087c7053e 0x115c241835508ee) (w 0x2a142278b4f017a 0xcf42b287c90f7e 0x1f1419985310992 0x16e43e582d316aa)))))))) (q (q (q (q (q (q (q (w 0x187425d406b8f9a 0x1a5635786a08c3b 0x1a8613e8b230f79 0x14d422a817f017a) (w 0x25c12646ad840a 0x2d3e2188b2c8d83 0x2c32552caaf154a 0x2d4e58c87c713a2)) (q (w 0x1f425aac8d50f8d 0x2d763ea8b5b8b92 0xcdc2984b5396a6 0x117435584b696bf) (w 0x2cb420b8b0c96c3 0x2d745a98b190f8e 0x14241c18b58961b 0xff4278836d00ee))) (q (q (w 0x1a5c35e86830802 0x1c2c38686f30dbe 0xc74341c5c705ba 0x15943e487bf0d5a) (w 0x1ab234bc7c5079e 0x274434b87c1066a 0x15f42648b190f8e 0x1f3403585b90af2)) (q (w 0x1a5e3e18b0d0f8a 0x15943e487bf0d05 0x1f3418e806b079e 0x5fc3504683961a) (w 0x13242c08533040a 0x2c643e389d10d06 0x114447380bd0f82 0x16e434b83ed089e)))) (q (q (q (w 0x1f0c58687c500d6 0x36c58f82b08d07 0x11bc38387610cba 0x11442e388d50e0a) (w 0x1f54596841707d2 0x2d3c3e387d10b92 0x1ac58687c50d06 0x239c23a87c68d07)) (q (w 0x1a5e3e18aa9093a 0x126c3e283351655 0x2a9434b8b190f8e 0x2d2a035c06b0d06) (w 0x1042341c45d1642 0x2b342224697810a 0x11d447346a18b8e 0x4d428c8b168d5b))) (q (q (w 0xcdc228827d0332 0xb341f688e905ea 0x1f2c2e685810af2 0x1af42e58b4c8d7b) (w 0x269426985310f96 0x168235ec5b900d6 0x2c5c4e886df8a0e 0x194414882728e0b)) (q (w 0x2cb438286f10de6 0x2adc05e827d0f7a 0x1604102858302fe 0x15e42ca87d507d6) (w 0x1c163e382cd066e 0x1bcc37882f515b9 0x1bc624d89d116c2 0x1bc4383c2f10819))))) (q (q (q (q (w 0x1f5438283350f8a 0x15e44d283eb0b2a 0x1ac2dc84d30a62 0x2d3235ec6bd0f8e) (w 0x1f2c35e87d10b92 0x402035c06b09a6 0x13a42cd46bd8082 0x1bc627489208b37)) (q (w 0x15422cec4e90b39 0x139428a455189ce 0x144e27285128a2b 0x155228cc4e50a31) (w 0x139c2a7455589ce 0x145e27285168a9f 0x6322bac4e90ae9 0x1374286418d8256))) (q (q (w 0x164e27085928a1b 0xcb2171c2b705c5 0x4ac0c7432d8572 0x86e096821a831f) (w 0x85a10cc12d0431 0x137c2a14217825a 0x150626f85408a87 0xee21dec2bb0779)) (q (w 0xaec1dd43b98576 0x62e095818a8777 0x5320a7c129029d 0xadc170414d8252) (w 0xb7e15b82de85c3 0x1332267c12f099d 0x4bc26844cd825e 0x1c16250892889a3)))) (q (q (q (w 0x2282385ca59148d 0x284585470d894e 0x248624d8ae89143 0xcaa48cc12d1231) (w 0x4ac4ff432b8572 0x27fe24e8ade9253 0x2bca18fc2b9063d 0x12b45704a59893e)) (q (w 0x234e25088d2954b 0x1a0a554c49b15d5 0x177400046838942 0x177e2ef80008bbb) (w 0x22eac5d50001 0x176400045d78bae 0x176630981328003 0x4ca309c6150265))) (q (q (w 0x186409946158c2e 0x4ce30d81328c2f 0xb1230cc66b0589 0x19fc1a542c58cde) (w 0x171e38885c68697 0x17ea1a5c7010695 0x1abc2fe45fb8de6 0x180e35786028bfb)) (q (w 0x18122ffc6670bfd 0x1be435946058cce 0x199e37c86748c37 0x189230fc6f90c3d) (w 0x1bec2ea46258df2 0x184e37d86128bab 0x175a30cc6fb0c31 0x1bb430a45d78dda)))))) (q (q (q (q (q (w 0x19ae376866c8c2b 0x2336c6dd0d11 0x1b7430b40018dba 0xb1636e82c48c2f) (w 0x1772337c6a50d21 0x1a9433845dd8d4a 0x18a632d86288ce3 0x177a31fc65b0c7d)) (q (w 0xaf426745df8cb6 0x133615e84cc899f 0x133a268c2bd09a1 0x136c26644cf89b6) (w 0x134626d84d0899b 0x15d226cc4e309b1 0x12ac57f457587ce 0x19d62738af88cb7))) (q (q (w 0x89233fc99b1225 0xbdc1e3468982c6 0x1a96005825c8d23 0x2b3a357c28f0561) (w 0x142c46e46b3864e 0x177431e46dd8a12 0x16944b983fe8ddb 0x1be61978b288de7)) (q (w 0x2ad237dc64b0499 0xf9c2c0470187ca 0x26bc08047118af6 0x4043c0491386e6) (w 0x26be19d837692e7 0x177a55ac0d70501 0x2b3e0818acd8126 0xad256ec29d0bc1)))) (q (q (q (w 0x5e428c4adf92ee 0x2ba62ef869295c3 0x27ea575c3a70af9 0x36c3de49fb840a) (w 0x2b6415887610522 0x2be617b841495e7 0x111c18fc3b7063d 0xac257fc4a5088a)) (q (w 0x23c3794b0b8cca 0x25de4bb82b08de7 0x1552586c085115d 0x2d2e29b8b21836a) (w 0x2142094b4f8a62 0x2d6604783fe96a7 0x2d862a086710db1 0x1b1c2864b63835a))) (q (q (w 0xcd42294b658c26 0x22ec32e8af296cf 0x2dae2268b2896d3 0x19e62ef867905c1) (w 0x2d3a5b6c0bd08a5 0x2f432d4b4f866a 0x2dc61d3840e96df 0x11125b9c29112f1)) (q (w 0x268a232c0c508ca 0x3420a49a3817a 0x2dde53183ba96eb 0xb4a5bcc09f081d) (w 0x110a5bdc48d091e 0x134c1d38531063a 0x178436d4b7d80d6 0x2dfe2c287088db7))))) (q (q (q (q (w 0x2bfa5c0c3a70819 0x44c3b08781018a 0x12e41c3871b0232 0x150257fc79f0f92) (w 0x143c27e45418dae 0x2bfc39f4b8385d6 0x1a542148423085a 0x2bfe46a8891126e)) (q (w 0x1f4457f845d16ad 0x32c34783ba95ff 0x2de422382c50f02 0x26541d389ab0706) (w 0x1f2419386b3160e 0x134c5c14b858f7e 0x2e2603d83ba970f 0x13c41b08ad11242))) (q (q (w 0x19c434786b509a2 0x167c25c8383058a 0x26ac4c289370b66 0x253c58388910bca) (w 0x27e04f84129717 0x1ad22dccb870b71 0x2e242214b8d8cde 0x2e2c3e64b899242)) (q (w 0x1efc3e485390b72 0x1cfc5c287cf0fa6 0x10a420e8423085a 0x78415a45b9882e) (w 0x13c428385631717 0x1f341c08b8f86c2 0x26ac49b8b7d0972 0x224456886650bca)))) (q (q (q (w 0xe9c2e3894f160e 0xbdc4474b7d80d6 0x1ad42688b7c9723 0xf04169833d0ce2) (w 0x1efc3e487cb00d6 0x1cfc5c287cf0fa6 0x10a420e8423085a 0x2e22035c5b9082e)) (q (w 0xe0c162868f171e 0x26ac49b84b90702 0x2c1c44886650bca 0x1f3426485c7129e) (w 0x1ac1638b8716be 0x1f245c287cf0b72 0x1f4c21f835f0f7e 0x108c20e8429082e))) (q (q (w 0x17243ea842d0e7e 0x235457f89d10fa2 0x16e62698b4c80d7 0x15e257fc4d30a61) (w 0x1cfa5bec5950782 0x11745ae4b858232 0xbac281406b80d6 0x2e262cb857a970f)) (q (w 0x1f2416285090b4d 0xdb25c7c8a90f7e 0x177a5c9c3450682 0x2e561b8836d004a) (w 0x2e5e2e48acb0fa9 0x2e4c5c7868f077a 0xff420083d300ee 0x253c448896b0d0a))))))) (q (q (q (q (q (q (w 0x27443e1806b05ba 0x4c42c988de971f 0x1b1c37585a70a1a 0x253c45486190ce2) (w 0x100403b83bc8263 0x2e54349459387fa 0xff42008077077a 0x1b1e1a883388c33)) (q (w 0xb5e1c282d70c31 0x199446f85af0561 0xb5c3e481310b8e 0x253c4b588910d0a) (w 0x12ea098c7bf0f3e 0x224449b8131068a 0x27443e1806b172e 0x119c5ab4131971e))) (q (q (w 0x1a8c23941318262 0x4c43e842d78cd6 0x15ac03e83b88263 0xccc29844738ada) (w 0x9419646198a8e 0x2e12351c37106da 0x3fc02385df010e 0x1f241c286730202)) (q (w 0x119c235879f0f7e 0x1c6c25d846f0ec2 0x2f406c8781154a 0x1d8422b83c508a2) (w 0x2b2c3e946eb88de 0x4c403587c50dd6 0x224449b85c70c22 0x2be2375c7d116ae)))) (q (q (q (w 0x2e443e6471b815a 0x2e1620b842d0e7e 0x132c35182d5111d 0x19ac33d84b1170a) (w 0x10a421187bf0f92 0x11ac20b842d0e7e 0x2244372868508e6 0x16144c5868d129e)) (q (w 0xfc43df87c908d6 0x1bac5ae84230852 0x2cb2447c06b0262 0x223c3e94b5d878a) (w 0x4c4375841716ba 0x2354098c06b0f8a 0x223e58285b68dd7 0x2c7a582c4171659))) (q (q (w 0x15bc1028b690502 0x1b942c28b05074e 0x26142db8289129e 0x1f4c2c287c5160e) (w 0x2c7e5318472960b 0x105c0988b5d1609 0x1bac03587c513a2 0x5f2035c7d116ae)) (q (w 0x8f42cd401f803e 0x141418784fe8263 0xa1c154819a8b37 0x2c1659784b68dd7) (w 0x12da597c0db0501 0xd3c5af4b5788de 0x104a5b4c4d315fe 0x8e41134b8585ee))))) (q (q (q (q (w 0xb4a5c7c2870506 0x8141264b9585da 0x22b645682b0972f 0x2e662cb82210af5) (w 0x1f1a5cdc6ff0b6d 0x259a035c06b0b9a 0x259e228857d017a 0x1f425cec2dd07f9)) (q (w 0x2145b8406b80d6 0x2e8618e8452973f 0x19ca5d1c33908a5 0x11fc1694ba588d6) (w 0xd645904ba78906 0x2e12590c5310a6e 0xbb42094ba98152 0x2eb62d5851e9757))) (q (q (w 0x114c1d3831d0ad6 0x11bc3b080d908a2 0x96c11b8228975f 0x29c0b18bb184ba) (w 0x2ed61f188ee9767 0x2e125dbc5470a61 0xd544444bb9815a 0xf24227488987d2)) (q (w 0x2ef614882b09777 0x9fa576c33315d9 0x1b942b54bbf844e 0xeb418f4bc1929e) (w 0x2f0e20b869c863f 0x2e725e2c291132d 0x105c5aa4b9d8762 0x1c3e3878b9c96ab)))) (q (q (q (w 0x2e76111819504fd 0x3fa5e3c2891615 0xd442274bc98116 0xd541694bcb86b2) (w 0x2db622b8b6c979b 0xa0a5e7c2230501 0xa641584bd181ba 0x2f561e3857897a7)) (q (w 0x17625ebc2231625 0x13f25ecc4d10c36 0xf8c4734bdb85e2 0xe402d897297bb) (w 0x2eee1978bba92e7 0x6625efc33105a5 0x59c46e4be1836a 0x7b4309863497c7))) (q (q (w 0x22fe17988be8c6b 0x239a5f2c3811329 0x2d625f3c3ed07ce 0xb345dd4b59883e) (w 0x4040608ace9777 0x2fae5d3845297d3 0x2352170c2e107f9 0xfa45ee4bed93a2)) (q (w 0x2fbe173837697bb 0x1cfa5f8c5750b89 0x105c21684130146 0x2ede1988bb68e7f) (w 0x114a5f9c3351651 0x2fd619a88e716d6 0x2f41fe897311ed 0xcd44738453074e)))))) (q (q (q (q (q (w 0x2fde1788b3a91ef 0x124a5fcc8c5096d 0x5242794bfb8592 0x25c0814bfd8a16) (w 0x300602d810a97ff 0x29ea601caa10f79 0xcc41bb4c05869e 0x28961c88a24980f)) (q (w 0x1ac253fc39714fd 0xb3421d4c099146 0x25c386443b858e 0x303617289ae9817) (w 0x1a9c25c8381117d 0x2fb403587c11176 0x2a5a5aac7c716aa 0x18ec10b4a97869e))) (q (q (w 0x303e0bf852697db 0x12ea608c2050af5 0xe044644c13883a 0xbc439f48c98b42) (w 0x305617a837e8e7f 0x1a9c308897111ed 0xe043e384bb0d62 0x1f045aa845717ea)) (q (w 0x1f0c4e888f780d6 0xe441cb82d3077e 0x115c3e58bf511ce 0x1f1c5aa845d0f8a) (w 0x23225fac06b0f82 0x14142838bf70b0a 0x298a464c2f117b6 0x16142d084730606)))) (q (q (q (w 0x1a9c3778a090976 0x1f3426588bb160e 0x119c3df87c91192 0x1f1c5aa845d08d6) (w 0x1f043e187cf0faa 0x10a458f48c980d6 0x132c5838a090b0a 0x1f0c464873f0f9a)) (q (w 0x11ac23387bf0f92 0x1f043e38b5508ba 0x1cfe3e787d500d6 0x168428382f509f9) (w 0x12ec1c08b3c9193 0x1f0446486f5126e 0x13643e3858500d6 0x1f4c3e887d517ea))) (q (q (w 0x1744181898a9193 0x4041fc802309e2 0xe9c22880bd115e 0x16ac2b6856b00fa) (w 0x2ca418e85270a3e 0x28242f284bb0702 0x253c35385e914a6 0x132c45d8891160e)) (q (w 0x1efc3e488c90f9a 0x11ac23384570f3e 0x1f1c5aa845d0f8a 0x1cfc3e7806b0f82) (w 0x1f443ea8bf509b2 0x1cfc1f889d10fa6 0x1f1c3e88bf509b2 0x28d21fcc7d50fa6))))) (q (q (q (q (w 0xe5c4d645ab8422 0x1f441df82d300b6 0x114c19784510f96 0x1d841fc878101b2) (w 0x1ac3e0845708de 0x2d543ea845d0f8a 0x28245d7473f8f8e 0x1f3c2658b0714a6)) (q (w 0x1d8406c8453066a 0x11743e2845708de 0x1ac3e087c716aa 0x1f344e888c88f9f) (w 0xfe43c0873f0f9e 0xfe63e387d50fa6 0x3643c08b0d1515 0x115c1e28451017a))) (q (q (w 0x1ac3e0846f0ec2 0x1f5422e87c507f2 0x140a39fc7c716aa 0x140a3e7c16305ea) (w 0xbd41cb850f1676 0x114419783c305a6 0x259a464c7cb08a6 0x251c58885830b5e)) (q (w 0x2dac4b986090c0e 0x36c3de80bd06fa 0xfe43e888c905ea 0x11743e2846f0ec2) (w 0x2d5422b87c70faa 0x2bca4b3c06b0f82 0xe0425d86b10cca 0xfe43e888c912ce)))) (q (q (q (w 0x11743e2806b0f82 0x2d5422b87c70faa 0x1eec0668c029193 0x2c3c08097159e) (w 0x19cc01c805b12e6 0x21416a82db06fa 0x1efc3e483ff07fa 0x8c59147c98f3e)) (q (w 0x1a3c3888001040a 0xba403b859305a6 0xdf407f810105aa 0x3644b987bd0f02) (w 0xe9c22880bd01b6 0xe04594832f0f92 0x1a9c2f486990976 0x23dc26a88bb1122))) (q (q (w 0x1efc3e588c90f9a 0x159423584670f3e 0x1f041fc873f0f86 0x1f14237876100d6) (w 0x115c3e387d508ba 0x1f1c39f89d116aa 0xfe61f183ca80d7 0x23a2035cb5b00d5)) (q (w 0x12ea39fc4fd062a 0x1a64373479f96a2 0x1ef61c088d28dcf 0xffa3e0c2e906f9) (w 0x231c04f47c78762 0x1f261d883fc813f 0x1aa3e5c5851155 0x23042d3406b9632))))))))) (q (q (q (q (q (q (q (q (w 0x23060458ad68f9b 0x223a464c64b049d 0x31c222488f88de 0x259e26988e891ef) (w 0x65c0ee816109a9 0x26b6054810a92e7 0x1fbc4e8c5c90fd5 0xe1c25c846f14c7)) (q (w 0x198c49b87db143e 0xbcc2094af38fc2 0x12f43ee8417161b 0x12744cb49a7934e) (w 0xdf417987dd1302 0x1fbc23789a70702 0x1c7457987eb0b92 0x24dc08a81130fc2))) (q (q (w 0x12da579c2b30cc6 0xbcc3ee8981093a 0x11bc4d3838106fa 0x17342e487e10fde) (w 0x198c49b87eb134f 0x1d8c23787ee9623 0x1c743f5810f0b92 0xa0c3eb4b1f870e)) (q (w 0x17243f74b3d8512 0xacc48f8b3c96a3 0x2d560bf81ca967b 0x1faa5adc4370825) (w 0x2d5459e4b6b8b9a 0x1f7a59ec6650c66 0x2d5622b845d08a6 0x1ac41b784b9063a)))) (q (q (q (w 0x1a1e3f08b3d0d0e 0x1d8a5d7c4a90b8d 0xacc3eb829f01ae 0x1a1c5d78665123e) (w 0xe1c0f38a630952 0x1eec38e8b6b0fc2 0x16c02c804d0fb6 0x2dac3f046878072)) (q (w 0x2fd61478978975f 0x265e14f846f132d 0x2fde0878b090ec5 0x2a46004800d1521) (w 0x2cf43588b550971 0x1a041b7831d14c6 0x1c2c01c84bb0d4e 0x1f740048413082e))) (q (q (w 0x1f6c1c3800d0d0e 0x79c5b587e100b6 0x1a1e083804d0e3a 0x105420b82d50c39) (w 0xa1a30ec49f081e 0x1643dd470b832e 0xa3c15946878d0e 0x37448f87d6967b)) (q (w 0x2f41d384450fbe 0x7d4122814096ab 0x9f40c8827b0b06 0x223c2e781df03ba) (w 0x2e405b8a790fae 0x1eec093891f053e 0x103c30e84170086 0x1a9c332894316aa))))) (q (q (q (q (w 0x1f8423784b90d62 0x1d8c03086870fca 0x2de5b589d10fde 0x174427b82d91315) (w 0x1bc2b38031005a 0x16dc2c580ed01d6 0x1f5c3f6829504e6 0x1ae44c280dd078a)) (q (w 0x1aa43ef86050bd6 0x12ec55486b10d4e 0x105c26287e108de 0x5841d384130fce) (w 0x5fc0a18a790026 0x79c3dd81db03ba 0x27443f780b703c2 0x1f8c3d087d90ec6))) (q (q (w 0x1a72018c687017a 0x9163f780b7885a 0x1f7c3a087eb0b92 0x44406c810d0fc2) (w 0xdf43ed40318062 0xdfc1c9833a84e7 0xe4e0bf81da85b3 0x1d8c3eb828f1615)) (q (w 0x12ea2b3c71d021e 0x2c443ed458b885a 0x10b425b82b1163e 0x1f8408987410b16) (w 0x1d8c3eb828f022e 0x1c743438105021e 0x159e06e85670d62 0x2a2c179844d06fd)))) (q (q (q (w 0x287c24e87dd0b17 0x41408b87e10ace 0x23c22b3c71d0d0e 0x2a2c179841307c6) (w 0x1fbc2168bf68c3b 0x1d043f58b0b8b92 0x2c2c3a04b118226 0x45c3f0849b0226)) (q (w 0x1fac2b3871d0fbe 0x127430e87dc8acf 0x12bc34387e5143e 0x1fac4d387da9617) (w 0x26024d3c4b9070e 0x1f941c387db0c3a 0xc43ed4b1f895e 0x159c34387e50c3a))) (q (q (w 0x159c3438b1f1302 0x2c7e0828b0b095e 0x7a40f5822f1231 0xa445e285b704de) (w 0x2aa41d983b114c6 0x2f43f180d70fae 0x261435885eb0ace 0x2c2c58f84b70d52)) (q (w 0x17cc0404919820a 0xea444782350ba2 0xb40758aa90766 0x12dc358860501da) (w 0x2c44e887ef053e 0x1f7448c8763024e 0x18405e87a10fb2 0x41458584af0ace)))))) (q (q (q (q (q (w 0xe1c018402d963e 0x1f94016861d0fb6 0x41458585670d0e 0xb422e8a62805b) (w 0x9c446d89a6805b 0x17240bf87ef08de 0x79c3dd87eb03b6 0x49c1478af303c2)) (q (w 0x37406c87d70ec6 0x414585802d0fbe 0x159c03080bd0d0e 0xd2a016cbaf095e) (w 0x118c192802f0a7e 0x17441628617077a 0x20c2f985f50d1a 0x8d41eb80710b0a))) (q (q (w 0x2cc1ff85a505fe 0x25c44548017016a 0x1a9c35486ab0bfe 0x127425d89ff0d62) (w 0xe1c1394017883e 0x17243f780170702 0x18409380e70fd6 0x2143f187a10fb2)) (q (w 0x1d0405487dd0022 0x1a1c016810b0136 0x12745884017895e 0x1c7408580a90fba) (w 0x2ebc343802d002e 0xb60878762802f 0x177a017c42d11a9 0x1762018c0c9019a)))) (q (q (q (w 0x247a038c1e303ca 0x1772075c2911432 0xb4a11ac0cb019e 0x150a139c489090e) (w 0xa2c15842ff868e 0x78c0f28132864b 0xa0c11c82868697 0xea62c2856a8473)) (q (w 0x15e21d9c0db0505 0x7721ebc3eb07c6 0x65c1414463809e 0x14fe26983d6890f) (w 0x29d22b3c01303bd 0x285c0ef460587d2 0x23444b468783ba 0x223e02f837c8d53))) (q (q (w 0xcea44bc97113d9 0xd4419b48db869a 0x2d2a48cc5370a66 0x28ea4d3caff09a6) (w 0x292a4f6c98f05e6 0x8040bf818703be 0x29e454580850012 0x243c51d844d017a)) (q (w 0x80651e8a4d131e 0x27aa4ffc5c90f31 0x1e741fd846f13de 0xbcc545800913fe) (w 0x8043c280db0eba 0xcbc4638a45089a 0x27244c7890f1476 0x21437d42018942))))) (q (q (q (q (w 0x160c5028a8b0dee 0x1e6c2c08579040a 0x28f427584d50402 0xcbc4638a45089a) (w 0x27244c7890f1476 0x174c2be42018942 0x136428383eb0b4e 0x24282850311e2)) (q (w 0x2b9c178808514f2 0x28f422682010f2a 0x243c51d898f1392 0x1e62100c4170942) (w 0x174e49182d30722 0xdfc5958009077e 0x263c4e4894d05e2 0x128437dc90f1476))) (q (q (w 0xefc2e98b2893d7 0x28ec48784a11516 0x174e3c789c9131e 0xde24f7c2950eb9) (w 0xdf250bc2f300a2 0x1142531c2f300a2 0x2b44c74a7592fe 0x10541008a4715e7)) (q (w 0x1052100c98f081a 0x23b651d898f11da 0x2c2e51d8b2b131d 0x2224585820108a1) (w 0x10343c7890f11da 0x263c17989c9131e 0xe5c1bb48ed9476 0x15ac20b8a8e9617)))) (q (q (q (w 0x28ec4c783fb117e 0xe9c51d89c9144a 0xf144e2879b077e 0x23b64c7890f11da) (w 0x1e622e9c0090ba5 0x29fc16948ed91da 0x27b455d835713aa 0x135c2988537036a)) (q (w 0x263c4e483c5077e 0x275651e890f1476 0x239c55d88890819 0x28f44ea8b2a93db) (w 0x13ac51d898f11da 0xbcc10048ed93fe 0x28ec4c7844f08a2 0x2447849d5921e))) (q (q (w 0x1c1c4ea847d1623 0xbc43c789c915ce 0x263c51d88ed0f2a 0x2e0c39f447d921e) (w 0x28f419784d905a6 0x23b43ca82f11392 0x263c1df83c51476 0x1e3c4f589d5921e)) (q (w 0x27ae23e88ed0f2a 0x1bee47686fb0f29 0x1364169800f0b35 0x104c37d8a3d065e) (w 0x11f41e283bf13d6 0x1e54178890f1392 0x11f64c78a3b11da 0x1bda37dc00f0825))))))) (q (q (q (q (q (q (w 0x2bcc2d08a471192 0x275457383fb010a 0x141c0a186fb082e 0x1e6c26c84fd0a0a) (w 0x263c476879505e2 0x11f651d8a3d08fa 0x80422883e91621 0x11f41e2888715ce)) (q (w 0xbc43c7890f1392 0x263c51d88ed0f2a 0xbc42e9837e8403 0x80447687951476) (w 0x50c50a4201931e 0x11f627e85050a0e 0x258428186ef14d1 0x15f4102824d14f2))) (q (q (w 0x27b41f5847d09b2 0x2bcc5238417010a 0x272448782f10e0e 0x2c4451d898f15ce) (w 0x2b9c4e482f10e0e 0x21622e9ca3b131e 0xdf40ee88ed8ac2 0x93c0a58a4b0012)) (q (w 0x291c04285d31382 0x128451d841515e6 0x24c24eac98f0402 0x169442c89eb8b0a) (w 0x128450ac9610dde 0x275258fc4170402 0x21458f824f0286 0x103420a8af3148e)))) (q (q (q (w 0x263c10084a110b6 0x27541eb8b1093ab 0x27b4206841509aa 0x243c51d898f1392) (w 0x28ec4c782f30ba6 0x2756505856a8ba7 0x23c24f6c1c30a41 0xefc51d89c900ba)) (q (w 0x174c4c78405121e 0x96c0db81fc9417 0x61c2b187f90506 0x147c293853902fe) (w 0x1b944f5856a83fb 0x271442d83a70da2 0xcbc1698b831382 0x21644e483bf1476))) (q (q (w 0xf1410084a109b2 0x28f44c7890f0ba6 0x22c50a824e8da3 0x1b440fe8a470296) (w 0xc5400589c1138a 0xb4c5318a451706 0x23bc52684d9118e 0xc7451e832f089a)) (q (w 0x101c20b83c510b6 0x21644788a0b1496 0x28ec4e4890f077e 0x263c20282010942) (w 0x29fc49241fd8ba6 0x101442c81fd06ee 0x8042508a3b1392 0x243c4c785d3077e))))) (q (q (q (q (w 0x1b46580841283fb 0xb4c51d839110b1 0x243c4c785d3077e 0x22fc10084a11392) (w 0x24960fe898f1476 0x28ec49282e50da1 0x2162368c1fd131e 0xefc19782d3072e)) (q (w 0x8042508a3b1392 0x1b444c7890f0ba6 0x263c51d81fd117e 0x8065428a8c83fb) (w 0x29e22e9c05903f9 0x42c06e8687089a 0x27e44aa83330152 0x5fc07546d183fa))) (q (q (w 0x28840ee81df03c2 0x2f44298a4914f2 0x25544fc80dd0ff2 0xaca487c5d303fa) (w 0x7840bf828f1432 0x2ae2492c1dd03be 0x24f4125498f83c2 0x76c0bf8a270ca2)) (q (w 0x287c328c211131e 0x24944e0c14302ba 0x1dbc48783c5143a 0x2f406e80d90ff2) (w 0x7f42e989f912aa 0x174c4aa86d1135a 0x174c4d646d183fa 0x2492487c1fd12aa)))) (q (q (q (w 0x3643fc876f14f2 0xefc48780bd01ba 0x255442986d105a6 0x1b460fe85d313f2) (w 0xc5c50e89c10029 0xbb420a8413078a 0x3643fc876f0152 0x27e44aa80bd01ba)) (q (w 0xc5e36881fd0ba6 0x8444c78393144d 0x255418b89ac8727 0xdf218bc5d303fa) (w 0x50c0ee801111da 0xac432e8961049e 0x1fe406e810b010a 0x1b460fe85d3062e))) (q (q (w 0x42c36880a7002d 0x7f43fc85d301ba 0x187405481fc8da3 0x174c42986d11212) (w 0x214c30e46d1862e 0x7f418b85d30152 0x5c0f08abc91db 0x81453880a703ba)) (q (w 0x3740858281010a 0x1b4414488ed1212 0x1fe418b85d303fa 0x23b64b282b48da3) (w 0x2f32487c3f90825 0x259622a845307ca 0x28dc34349c18616 0x2a4008800f12b6)))))) (q (q (q (q (q (w 0xc5c2e989c583fa 0x284a4e4c6d104ca 0x844265839307ee 0x15e411e82248727) (w 0xe4c42d83f78b02 0x215c26a8a791062 0x1f844ad8335089a 0x5840ae801310aa)) (q (w 0x3643b789250286 0x7f44e4810b017a 0x1b4413283170ba6 0x236e46d837c8727) (w 0x2ed420949c992b6 0x2a2c4ad89eb86fa 0x214c0fe8a0b85e6 0xe4c48483170ba6))) (q (q (w 0xc5c3688265138a 0xf142c043178ba6 0x15e411e85808727 0x8942c045d3878a) (w 0x2872368c3c50ba6 0x50c53c83c50ca2 0x3743f980bd124a 0x2a408580d90ed2)) (q (w 0x27e402c849d1036 0x194618b849f03fa 0x1fcc3b4815d1249 0x2f406e80d9020e) (w 0x27e418b849f03fa 0x246a509c651143e 0x194450f8a1300b2 0x127424f881b03fa)))) (q (q (q (w 0x57c12d4651862e 0x7742b0883a9427 0x2a4008800f06fa 0x17c18b849d0216) (w 0x20f250ac65103fa 0x4ec1128581149e 0x20e43ee817f033a 0x8442c0883c833b)) (q (w 0x6740ed898f040a 0xc7419a844d09aa 0x5843ee895b106e 0x1dac492815d0026) (w 0x2f418b849d1336 0x17c50a80dd01b2 0x256a0cec1fd0ca2 0x6741798a8b089a))) (q (q (w 0x17c50a80dd138a 0x282a0cec1fd0ca2 0x20bc492c05f0152 0x126c0ce8845093a) (w 0x6760fe8651062e 0xbcc54583e30825 0x19461cf8728862f 0x17724adc1e710b2)) (q (w 0xabc138834b030a 0x83c10386650bd6 0x52c27b85e70d86 0x14dc5f08530841f) (w 0x1b0e18a85028bcf 0x29824c7c2f10a09 0x132416a82f7041e 0x28741e286d1082a))))) (q (q (q (q (w 0x83e1478a1f1486 0x266c0c3828f1435 0x27160fe80bd01ba 0x27061bf89c106f5) (w 0x14da505c2eb05a5 0xe9c2b84a15866a 0x9741028a3e944f 0x28f62ac85349477)) (q (w 0x187251fc14713f9 0x257e0fe810512be 0x257a522c4cb0ad5 0x162e0fe81050b16) (w 0x162e2c5810b03f9 0x15ba093c0e7024d 0x18cc0e4495f9412 0x292e108824a948f))) (q (q (w 0x138c2728bdb10c1 0x18b44f58ae6949b 0x101447849eb85e2 0x226c0e44a4f87c6) (w 0xaf426d89fc9137 0x29fe178850294e3 0x162e0fe80a90b15 0x2a36411849f10a5)) (q (w 0x2ae618a830f0825 0x6745578247041d 0x1eb4428880f017a 0x3643b780dd0ff2) (w 0x7f42c589f90216 0x2bce089874c957b 0x13dc2938a530d75 0xd9c265836b06d2)))) (q (q (q (w 0x50c53c83c5143a 0xd9e0ce8aaf13f2 0xf1426b819d0bcd 0x1fe451d816314f2) (w 0x61c1b3436993f2 0x29842268369155a 0x287c51d816314f2 0x1fe440f876f157a)) (q (w 0x37405e819d155e 0x27e40fe810b01b2 0x127c41443678b16 0xdae2e4882c86d3) (w 0xac1c080690e45 0x3b425e81e100c6 0x180c49b81c9039e 0x2774329865512a6))) (q (q (w 0x1724510846f052a 0xda42f38aad030e 0x11341e2841709ae 0x58c0098a790df6) (w 0x2abc51d8143000a 0x3743f980bd033a 0x3641b3849f0ed2 0x7f42c589f90216)) (q (w 0x2abc10789f88057 0x1e9c4048821033a 0xac24f87690fe6 0x2f44fc80dd01b2) (w 0x162c1b381fd0216 0x2162015c1fd0152 0xa24158406386d2 0x18bc45489d881db)))))))) (q (q (q (q (q (q (q (w 0x104c50f84171452 0x5fc005800d04ba 0x41c01c8205050e 0x2874530819d155e) (w 0x4245ba83c51442 0x83e4fc802b03fa 0x3420984171529 0xf145108a1d074e)) (q (w 0xac0fe810916ea 0x28c2107c20f13f2 0x674557814b0422 0xda60058bb086cf) (w 0xda450f858506cd 0x2984510820f14b6 0x2dd41e28a1d074e 0x27e401581fd0212))) (q (q (w 0x83c2e48062841f 0x2c0068504841f 0x103c175820086cf 0x27542d04201882a) (w 0x140c20b84c90a0e 0x2c0068b8506ce 0xe9c1e28a1d0b0a 0x2a3408481070402)) (q (w 0x27e410785c91442 0x18e03181fd0056 0x83e16389231819 0x18a25ec1e7123d) (w 0xae0fe802b00b6 0x18e015819d12b1 0x162e06c848508a5 0xa02317c0110a09)))) (q (q (q (w 0x28dc4e046538dd6 0x37441a865592aa 0x1aee015890903fa 0x195601586551211) (w 0x49a375c0a70215 0x29c12d412780c2 0x248e1f283c8923f 0x21624acc0dd13e9)) (q (w 0x2756015883b093a 0x23b44eec14b10a9 0xdf42ae895b0a06 0x2754031800f0022) (w 0x42c042802b12aa 0x29c24e87e103fa 0x7f402d81fd0216 0xdea4fac02b12aa))) (q (q (w 0x25544ea8a37147a 0x44c39449f98056 0x1dbc4e28062943b 0x7f4015890901b2) (w 0x5fc4ad80ea943f 0x215c51b89f906f6 0x41c06e899b143e 0x127442e89f5017a)) (q (w 0x24242e4806303fa 0x27d64ea802b12aa 0xe7c07581e70e49 0x28dc4fc837b02fe) (w 0x17244fa883f00c6 0x41c05e895513aa 0x24240fe80dd1336 0x271441c49f98056))))) (q (q (q (q (w 0x7f406c876b13f2 0xac4fa890900c6 0xe7c2f6810a938b 0x81c2ec49f980aa) (w 0x14f43ee85d1028a 0x9b429186eb00f2 0x2364366831d0392 0xf432e89c10b76)) (q (w 0x283c25e80eb0072 0x61c4fc872503ce 0x202c3d488350522 0xf62e4883f1066) (w 0x93410289590501 0x1f7415a865d12c2 0x16c08586eb010a 0x16c35d44bd83ce))) (q (q (w 0x1c94031819d097a 0x24244ea89c513f2 0xac4fa81fd12aa 0x20e402d8654833b) (w 0x7f40ce899b007a 0x2754031890912aa 0x271401589f5106a 0xf61748a548057)) (q (w 0xaa031c05b13b5 0x1614427419d8b96 0xac2e68aaa83fb 0x195613e825c897b) (w 0x132c2b646bb83be 0x14cc1a88536906b 0x10c02587169213 0x1e2401f872292ab)))) (q (q (q (w 0x1a7440e495592aa 0x266e16e837092b3 0x22d24e2c631039d 0x52c4bd49d58096) (w 0x27764ee87e092f7 0x1dba4fac09707fd 0x283e42e89f9853e 0x1aa367c3330d9d)) (q (w 0x30c3bc4a1f94be 0x14ca510c8030f32 0x25c56b4a298a92 0x21d416e83729463) (w 0x2b643ae4a379052 0x28f652b85c69477 0x17743134a558522 0x2c0eb4a578316))) (q (q (w 0x297e0c88a5b83b6 0x502530c5cd0f31 0x28412e4a8d8f26 0x1c443784a9582ba) (w 0x2fe42d246f18af6 0x2ab617a80149557 0x13fa557c4d30a09 0x8fc13f4abd89a6)) (q (w 0x5cc0b781d69603 0x2c7e1548bbe9623 0x1a1a5a5c3e5078d 0x14ca5aac1df0326) (w 0x2414403454d8a9a 0x2efe02c810a976b 0x2f160c88a510505 0x752580c2371601)))))) (q (q (q (q (q (w 0x20a25e6c17302de 0x117c3be4be1870e 0x5740ef4bf788ba 0x300e216873897f3) (w 0x145a606c42d0e95 0x17344014c179572 0xdba60dc7f91833 0x1adc2674c1d8d02)) (q (w 0xc9c1b64c1f8bc2 0x29e4009890e9843 0x309616a83729847 0x309e22a8a850671) (w 0x972614c0a9177d 0x35c6144c2b82ba 0x30be22e8aa8985b 0x42a618c6e10add))) (q (q (w 0x213a619c0a9001a 0x2fde5fb876d08de 0x1cd261aca651055 0x1f6a61bc7370b0a) (w 0x132c3f34c3985ba 0x30f6152827e9877 0x2baa48cc1971231 0x2fdc4e94aeb8b06)) (q (w 0x30fe0b081dc93a7 0x54c2314c4186ce 0x2400781dc9887 0xece15583b2988b) (w 0x2f8a623c03903b5 0xac46a4be3867e 0xc9c2234c49895e 0x313606d84509897)))) (q (q (q (w 0x5e4627c3150a31 0x314e0c3852098a3 0x22da62ac45d0f19 0x92a62bc315061a) (w 0x14443cc4c598286 0x31760bc825a98b7 0x165c11285c90a32 0xb343488b4d17aa)) (q (w 0x440098793066e 0xbd417782f7162e 0x3e44f74bd589a6 0x2c8c4a380bd04da) (w 0x2a340d981b1160e 0x1654112879d18ba 0xf0c2bc859907de 0x2f5419982d30e02))) (q (q (w 0x4c0088b1712ba 0x1e4c3c282f705de 0x8140bf82f509a6 0x2a3462d8b1681f3) (w 0x134c07c8221032a 0xb4c19983c681f3 0x160438882f705de 0x3e6269879301f2)) (q (w 0x2c5c09a8a290a31 0x15e42cc85950cea 0xbbc16985330786 0x134c3c980f91212) (w 0x134c07c8909066e 0x152c5a640f985ea 0x89626982d3078e 0x155c11081dd0331))))) (q (q (q (q (w 0x2bfc0da89a70cea 0x1c4416683670a6e 0x15143cc43ef89a6 0x2c5c27c822507de) (w 0x2bfc269879305ee 0x165433a422581f2 0xb341e185790b32 0xb4c30c879887df)) (q (w 0x2bfc0da879307de 0x89426980f90a6e 0x25540f0806881f3 0x1e3a112c1cf0392) (w 0x108437943ef8b9a 0x3e617780f889f3 0x15162a3850f05a5 0x151428c82c7134d))) (q (q (w 0x5840cc45578b2e 0x155a33ac57b0442 0x14b454686750b32 0x14140b88793036a) (w 0x155e07c88b709a6 0x1e2411284a50c61 0xb4c5db834d06a6 0x1e343cc87930a1e)) (q (w 0xd9c0028281089a 0x50c45b87810332 0x90c2ab8aff02fe 0x165c3c98599169a) (w 0x141409d8675047a 0x14140b084d301f2 0x1672112c0f909a6 0x1a2411ec57b0e22)))) (q (q (q (w 0x89454685a9032a 0x22dc269850502e2 0x27fc3ce422581f2 0x11f2112c2250487) (w 0x1e3c39d841d011e 0x3c00285cd0176 0xf043c587830a0a 0x87c11b823b0af2)) (q (w 0x2a3429f87110b32 0x1e4c3cc8a290a8a 0x3e445b850502e2 0x1626982250a66) (w 0xdea05dc33506f5 0x2c7207cc39d00ae 0x1d0a112c4cb11ca 0x10843a0423b8842))) (q (q (w 0x155e18985188a8b 0x19d620e84210e99 0x19d4418842d0e91 0x1bce193887e8d13) (w 0x1e063a3841f1035 0x752472c22904a9 0x1e2a0eac17f0072 0xe844aa495d883a)) (q (w 0x143cd43a18736 0x1f1c373857093df 0x5c40ee46e78762 0x11444e94a8d82ea) (w 0x12c3ed4aff88ae 0x181621a8604976f 0x2d1a5eac3f10979 0x12ac4fa4b47894e))))))) (q (q (q (q (q (q (w 0x1f1e25187c693eb 0x2b22615c0ad1855 0x129c2324ac9894a 0x1af625686bc88cb) (w 0x2ffa485c4a71215 0x12844484bff8956 0x29c60978a7098b7 0x2dda5a6c9cd1699)) (q (w 0x12943874b778576 0x295e0958a568e1f 0x28fa62ec00916e9 0x137436e4a3f8252) (w 0x1aa625586a88dbb 0x2d62567c4ab159d 0x128c3e44b59893a 0x1ace25286b28f93))) (q (q (w 0x15424e4c05f1391 0x5745d84c5f836a 0x318e22b845098c3 0x2c5645b84d31629) (w 0x1cda632c4cb09e5 0x1da2633c82d070e 0x772634c715070e 0x2d7a635c0390286)) (q (w 0xb7443c4c6d89ce 0x2412d4c6f905a 0x13fc2cd851898e3 0x6660cc853298e7) (w 0x155263ac15d123d 0x20c263bc5331212 0x31e642d88410f8e 0x31ee41e8585107d)))) (q (q (q (w 0xda63ec3270a4d 0x29412b435d86ba 0x320611186f098ff 0x2a22641c3b10ad5) (w 0x161443844898912 0x321e0a08c8590da 0x502644c4e30281 0x16144404c8b843a)) (q (w 0x185c32c4c8d9106 0x323e07082828cb3 0x30522a2c5450fb9 0x65c52d4c1580ba) (w 0x324e1e285789923 0x2fe06080bf0bbd 0xa0a64ac0db08a5 0x76a64bcc8b054e))) (q (q (w 0x325c1434c9983ee 0xce01980ee992f 0x3c0ab8c8b04ad 0x2e962f08ba49937) (w 0x103c20a830d14f5 0x327617b850294f7 0x14ca638c00b18e1 0x115263bcc770372)) (q (w 0x57c12a4c9f863a 0x318e1d38c629943 0x95c12d81591915 0x1bfe37f86569947) (w 0x2bae2228aeb0b6d 0x224445d86950dfa 0x12dc49a8656994b 0x329e16e8788926b))))) (q (q (q (q (w 0x163cd80050f2d 0x3222654c2110499 0x2bc2655cb011622 0x17340154b399672) (w 0x22443428372995b 0x32c64118140995f 0x32ce412814b0fb5 0x210265ac0c30ed9)) (q (w 0x32d265bc81f064e 0x22c3a44cb581a2 0xbc3a14749812e 0x1d72017c02b0ff2) (w 0x1e22063c0c701a2 0x1d9265cc4a5094e 0x2343ee4cbb818a 0x1d4a3a4c7490e82))) (q (q (w 0x242a65ec14b0116 0x502479c1cb11e6 0x21840a04cbf90a6 0x23ce01f88f29983) (w 0x23ca523ca470b8d 0x29ec22848f3830e 0x221a661c3c5150a 0x221a187c30f062a)) (q (w 0x2d72185c30b0622 0x11442f1830f180a 0x12b4489430f878a 0x331604b824e9227) (w 0x92c279858313f5 0x22a449e85e50b46 0x15360ca854c93f7 0x331e141817f0391)))) (q (q (q (w 0x3326299855b18ed 0x207a665cc9b04b5 0x12c0814ccd8096 0x31e634c8c78999f) (w 0x33460f3803f137d 0x3262669c2230af9 0x4ec5494c9980a6 0x33560a981dc9527)) (q (w 0x1e2a66bc5cd1075 0xac45d4cd9807e 0x8ac5384cdb99ae 0x7940f18025047a) (w 0x7240e78075040a 0x1f740a5824f0496 0x1bc45894cdd8992 0x88c52a87f499bf))) (q (q (w 0x192c66e8cdf040a 0x335c01585c70c66 0x20f428e84c9107e 0x192c125451d8996) (w 0x335e2d6897694ab 0x19c4268834716fd 0x12e42ec81330c36 0x24dc2e3866517a6)) (q (w 0x2e9421484231122 0x108c2148bd316ff 0x20c43d488331016 0x171c332883f0b9a) (w 0x23525d2ccad0b92 0x33762e68831195a 0x186c2d0858509a1 0x237a66fc5d90dba)))))) (q (q (q (q (q (w 0x11ac2338cdf0b22 0x253c4548ba519ba 0x20cc40581e503c6 0x17344188cad0f52) (w 0x1fd25d2c5c9107e 0xa442c18c7b15e2 0x199445482b10b46 0x20fc65685c7129e)) (q (w 0x15ec63d4cdd8b92 0x92c2d182050b06 0x171c4a7864b1152 0x2f6266fccad0b92) (w 0x1fd25ecc5850b22 0x172441f82911922 0x338e656897699c3 0x7845d287c319c2))) (q (q (w 0x19c25d2c83b1072 0x33844bc4ce588ce 0x20e441d8ba5195a 0x65c5b987f499cf) (w 0x20e42648ce71992 0x20ec2e4883f195a 0x240463d4cc9974a 0xabc2d1817f0512)) (q (w 0x22a43ee87f50392 0x337c5b989530cca 0x32b458e85c7129e 0x51c28585c9107e) (w 0x1f0c5d2883b0992 0xa745bf41479992 0x171c33282b30532 0x32b43d488331016)))) (q (q (q (w 0x51c5d285c9107e 0x173441884290846 0xa6456e4b7f9076 0x13b406d8cc695bb) (w 0x2f6434e85a1105e 0xa24148829d0fea 0x2dfc4cb876b0566 0x253c4a986651152)) (q (w 0x1f0c0a38b1d0b8e 0x32b43d488331992 0x172441f85cd1062 0x31ea0a3cba51076) (w 0x1f725bfc58315e2 0x2f8c66f4ba58496 0x16bc3ee8523132a 0x3374211842919ae))) (q (q (w 0x20cc40585a70b46 0x1b4c2e688310f52 0x2f4c4a788a9163a 0x171c33282b1034e) (w 0x2f6665685c9107e 0x14e42d88be50ac5 0x11ac36e4be3995a 0x235c4ca842317cb)) (q (w 0xe1c594881a998f 0x148c18e8cc70702 0x185431b81ed17c6 0x5fc5ec85070a16) (w 0x2f4c15881a714b6 0x1ea4419880b0382 0x19940f08b1d0da6 0x172441f8cad0b8e))))) (q (q (w 0x7b641d85cd1062 0x2dfc3ee814b19bd 0x253c45485c90b46 0x8145d24637995a) (w 0x148c0bf827f1202 0xac41448be30a3a 0x1f0c31b850709da 0x20c45de87f503da)) (q (w 0x192c58e86d30b9a 0x171c33282b503c2 0x20ec65685c9107e 0x13240a384cb107a) (w 0x28f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(2,1040418382992457758),(11,12215115830),(15,70124486732194071539032209),(21,1835103),(22,819742553087066140),(23,1008908581313675322),(24,15089733922307694649371),(25,47193029763942231168648880212066566154),(30,132505044328590),(49,127007553347743),(53,11677712430),(56,14315123789751940145186),(79,8412683683694915084441),(91,68725987041305),(93,1058466322915647630),(95,15089733908563597959195),(99,711654509138894875),(117,562982392235900954),(118,2621629),(124,1013423729169260689),(147,123155503095825),(152,134706416484531),(153,14905419600110310195234),(163,117654657196118),(166,1324114368627277863),(167,1324114369164148775),(197,10994520702001000833034),(198,10994736874783114616842),(199,10994736881380184383498),(204,8707921672960638042284),(206,2072671),(234,792729752825061391),(254,1135026960717471834),(255,131953275027600),(256,69823878784448976383066262),(263,8634058129426230091926),(267,11289668611578937106450),(268,11289920813158069854226),(269,11289920815357093109778),(274,4243233078744483151910),(282,14942272563556993196059),(284,102816485294234),(285,837753099548024890),(286,1135040711928217778),(289,10604216350),(290,9297978721614216740889),(313,1026944424931295389),(354,14794739153262386675778),(363,2515266406971510306941989988876316),(364,70730204169238078947467406),(367,1468220762757857351),(368,6937391252185562137352696987500616),(369,1468229559387750471),(383,1639378441399312428),(389,1094495120404390089),(391,8966167083895043580058),(395,118211795869846),(397,72846304000435343800713352),(399,284756435538809092576119423010),(402,21475319861),(404,27649875997),(405,32039412254177977467813898),(406,12175328519691929477130),(421,14905419600110645796898),(429,8154384215269987958920),(430,130303671894157),(435,15503999119),(436,1089973376687194255),(437,132504976588878),(442,7969961829225159319755),(457,1094498968963571890),(458,1026944424327389391),(460,1139545412208287850),(464,8892344068353730928655),(468,1666400589322141778),(473,1139531114798727325),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(491,133605831155925),(503,132501755133982),(507,1094498968359354550),(508,133055538471123),(509,1134993975368638494),(541,123159866687693),(561,96768768655505),(562,12765709898993713274909),(568,2028478672963555933725056765018140),(569,916177787583101432530488442964),(574,8523413684427155759126),(579,1058449279075868826),(580,8412728729038313152669),(586,1135030266232520860),(587,1094495120471548054),(606,14631485535),(614,194620672491619),(615,194621209362531),(616,194621209395299),(618,15705358563),(619,16242229475),(620,16242262243),(636,4280068011299847987225),(646,1621353597059530792),(649,131957033582792),(650,131957033582760),(651,128108541313192),(652,131957033337000),(671,1094503917571219669),(672,1783485382936592428),(673,1639378441399271468),(674,963870386016690230),(678,1139539913509134509),(679,1135039063399416012),(680,1080994218401956012),(681,1135037413930401964),(682,1135039063399170220),(683,131957033410728),(691,109413152407694),(697,1080983767806124125),(698,16443400371),(709,1139531115805270173),(713,6937420966373282454330931436748870),(717,127008761258150),(718,138554908508340),(725,517946946456313878),(732,76171292811814382176207058),(733,3383599),(739,3539038),(744,1751936541212688394),(745,1094498968963571893),(746,1769950939722170378),(747,1787965338231652362),(748,14315123789751604543522),(749,2312442300355490579888528234397714),(750,1823994135250616330),(751,1842008533760098314),(752,15089887040847405711394),(753,1094495120404332698),(754,3449191),(755,1058470170803519662),(756,3514655),(757,3547451),(758,114363102060686),(765,3449113),(766,3514649),(767,3547417),(769,3514653),(770,8412728729038447386839),(771,3383583),(775,1445688469694595098),(776,3547423),(777,14499591230488700059682),(778,14647165183078376472610),(779,14794739135668052885538),(780,1085496717980950733),(781,3187043),(782,1026938926433222798),(783,3186983),(786,3186987),(788,3350827),(789,11179569179661149921294),(790,1040449725315760270),(791,127008760971415),(792,2482270),(793,3547439),(794,247603725700719154157431570448),(796,3186995),(799,3350835),(800,2892087),(802,2548015),(805,3547447),(806,270248416591085594),(807,423371354281426970),(808,8892339564757392293904),(809,9335106446426121814170),(810,6899906536318566621334),(811,1711436585595797564),(812,11695686131284848214050),(813,1288077325875011610),(818,3547457),(819,3187015),(820,247613398103517356855681761290),(821,14647165200672710262850),(822,3285329),(823,3318099),(824,14942313105852063088706),(825,15052993570294320398402),(826,123155503587415),(828,252563344724350999822212415498),(831,1008923976758067258),(832,3383631),(833,563003285842821151),(834,3514703),(835,1053944579131490446),(836,123159664853081),(838,3187027),(840,1040451374918820039),(842,3514715),(843,972895731106496535),(844,3514711),(846,68725987041368),(847,2842911),(848,423388948615282714),(849,6775141880085588885621298107613254),(850,100617260548239),(852,3247018808625449869326),(854,8670983144970466771151),(855,21475319837),(857,481935743771099215),(860,3383655),(861,56524034363536096271450254),(862,1288072926217846801),(863,11585073225236054728730),(864,1396163716932059167),(865,1040450824424702118),(867,130307833053387),(870,3383659),(871,1058469622188712090),(872,8966135553749580988598),(873,3481963),(877,13466573562360965169186),(878,259998541189180248672323338274),(879,206723823337560),(880,3383667),(881,270242369075757070),(882,3449203),(883,284755831186615783449415794710),(885,100615985512590),(886,1382641371768307722),(888,1135040711928258738),(889,9298212923638247186507),(892,120410483581133),(893,118761685827751),(895,563013181648896060),(896,133605831188693),(897,132506252337354),(898,10551974489564368805902),(899,1040450275608510671),(900,563013732344250460),(901,1058448728716075162),(902,1288079525166702614),(903,4243215057748501389391),(904,133605831123122),(909,127008023134391),(927,8855477612254001307846),(932,963870386016215063),(960,7896134288640320413774),(975,4280113052794485407824),(990,7711175920355039723542),(992,114363102470286),(995,12618090910408166268950),(996,12618090910408166268998),(997,68727194976316),(998,6980091992),(999,127558852665527),(1050,13651113095330943262770),(1091,1094495120471548102),(1092,125359158403281),(1093,2892063),(1094,113813011112078),(1095,936862535235526815),(1096,3506270),(1097,2629919),(1098,1445707159513022486),(1099,23019192408),(1100,1035951069798907993),(1101,1445681871819456550),(1102,19260735536),(1103,131956428963929),(1104,12282306713),(1105,3547184),(1106,2351152),(1107,102816283074587),(1108,3449209),(1109,7785349180),(1110,7785480252),(1111,51679127093270),(1112,8264979067335235330075),(1113,1008925627771396248),(1114,51679127060494),(1115,1094503917638443206),(1116,16980508768),(1117,3383390),(1118,118761685827727),(1119,118761685909711),(1120,3468235611326772355086),(1121,16980377696),(1122,3088737),(1123,1026940026482163865),(1124,238047958712342),(1125,522470889397878864),(1126,3088695),(1127,1585320401054597151),(1128,13356171447),(1129,3579064711049407315990),(1130,53332622934104),(1131,53332622901328),(1132,3383611),(1133,8634058125027915120782),(1134,2028448957264014187371642338213922),(1135,7785398360),(1136,7785349168),(1137,3481959),(1138,8929061902373466046630),(1139,1058466873409683663),(1140,8855477612254001168582),(1141,1094495670428688586),(1142,30239791300630),(1143,1026940026280878283),(1144,8412692695292820635790),(1145,32342123247851515010080785),(1146,1026937277300465809),(1147,104575551798932480008347677),(1148,1058448728514674830),(1149,1058459724436398255),(1150,131951864815675),(1151,103366643761179),(1152,1094478076094898346),(1153,114363101986887),(1154,16980066362),(1155,108205613165563492789141574),(1156,129207784546474),(1157,1288079525166702606),(1158,1040440377856114857),(1159,8929206034605851328662),(1160,11142315338119512449038),(1161,2914918868503522131982),(1162,127558852591791),(1163,1013423728900579470),(1164,8670987648019868377263),(1165,968374535870169230),(1166,1094498968695120022),(1167,101167352037535),(1168,12765709902292852490266),(1169,133055739773139),(1170,1026938926433427615),(1171,1364642366220353550),(1172,264949393987766175309473579026),(1173,2629947),(1174,68723436568618),(1175,1044962122311065775),(1176,132506184548448),(1177,3468258128225397555214),(1178,37783175050994961982619708),(1179,3514721),(1180,2892097),(1181,3481935),(1182,3449143),(1183,1292586425678266448),(1184,3121473),(1185,3383643),(1186,29319919527921814285729866),(1187,3416379),(1188,2580767),(1189,8412728729038447321295),(1190,1040449725382910154),(1191,3440734),(1192,1139531116141191322),(1193,3481903),(1194,927828394320977935),(1195,25233883237),(1196,8043708226386589843534),(1197,8265082711149895884847),(1198,963857188186169374),(1199,1878064824006098994),(1200,3383607),(1201,2629943),(1202,8412701700842472407194),(1203,73451099037217024275710150),(1204,157783609884694),(1205,3449175),(1206,2810143),(1207,28413003779752412666126362),(1208,3383639),(1209,8375664079363223412878),(1210,157783609982998),(1211,770108),(1212,6308724784),(1213,3800452647788931833870),(1214,1040432131183337622),(1215,1139536064883155144),(1216,1008923976489705526),(1217,2892119),(1218,3416445),(1219,932341891634380959),(1220,963869287847886934),(1221,14315123807345938333762),(1222,1135006073687965820),(1223,1040455773166624934),(1224,133606032556210),(1225,16309330098),(1226,53332622934096),(1227,4612122919274195320861),(1228,986391133402873998),(1229,100949106390486919353589774),(1230,1062978718233223343),(1231,932341340804694166),(1232,1085491219147604166),(1233,103366642786331),(1234,1094504467595583658),(1235,76171292834334579537576138),(1236,29319919527915216276021265),(1237,3416411),(1238,118208171557006),(1239,8634058125577939419334),(1240,1085494517078286505),(1241,1040432130981970062),(1242,8486484121853924925523),(1243,138548934582331),(1244,68725785362461),(1245,1035930179346415677),(1246,1135002774078464046),(1247,423364755332448270),(1248,8412701699742960402574),(1249,8633787858466026315806),(1250,423364206314962958),(1251,8634085096041432768608),(1252,8634058125027579388063),(1253,8265123215508995563547),(1254,16309330130),(1255,72543814295617704243101838),(1256,16980033590),(1257,1135030266030686301),(1258,423381798836494358),(1259,1080987070167130256),(1260,206716575572056),(1261,127007553347726),(1262,8486511180284925698087),(1263,21475221521),(1264,3121212),(1265,68727262117948),(1266,8412701704141611303112),(1267,3039543),(1268,118211393175694),(1269,8523422700980246069390),(1270,109411771653782901061181479),(1271,1058472916629209118),(1272,102816753819802),(1273,32989308665882),(1274,12617969311018801094687),(1275,1053945129088696474),(1276,1008892086827352125),(1277,15533252941954410799142),(1278,247607957051759260403119570954),(1279,16979836958),(1280,25234841716),(1281,206715904262229),(1282,206715971444761),(1283,102816283836477),(1284,3416435),(1285,8523422700980582056135),(1286,11142315338119445266446),(1287,1135030261869445181),(1288,1666400589322010674),(1289,1040432681274695830),(1290,1058470171944542378),(1291,968388282987135121),(1292,1445688469694529562),(1293,32989308600346),(1294,1008893737973841936),(1295,11437765008666241982514),(1296,1080966175754780699),(1297,990912328639144095),(1298,1085492868750647503),(1299,1666447868322136114),(1300,1085496717980573866),(1301,1062978719844098255),(1302,13208332681418425950255),(1303,1058466322848465038),(1304,3468379729264902397966),(1305,995398333932740762),(1306,32989040230422),(1307,827016490278240968495615000590),(1308,1139543212648317098),(1309,1441238752647159838),(1310,423371354281492522),(1311,2089335797133173826439968242941962),(1312,1058448728581857422),(1313,517946396431851546),(1314,13651113095330943262802),(1315,423364756406353958),(1316,9335079442422691348680),(1317,1396179110363324454),(1318,125908511481958),(1319,8412692696942356586638),(1320,103915594293390),(1321,3416427),(1322,238047958810662),(1323,19949416053143706691321866),(1324,3579064711052628934726),(1325,11812593834),(1326,986391134678106271),(1327,102816149790893),(1328,15100788766),(1329,118211460325521),(1330,1135020363647705166),(1331,1058466323049865370),(1332,25234841688),(1333,131951059410991),(1334,131953073455153),(1335,123708951281806),(1336,3652689537967054798858),(1337,972895730905194646),(1338,9335079442422691332250),(1339,1058469622188753101),(1340,14430126247),(1341,8412710711340798935190),(1342,114363102478503),(1343,1044962121573064870),(1344,118761685573782),(1345,118211594494102),(1346,120410617782426),(1347,1080963428250878096),(1348,1026944424662982860),(1349,118211594543254),(1350,128104850071694),(1351,24898338904),(1352,15101255823),(1353,12416557208),(1354,100617260753049),(1355,1026942225236975816),(1356,1026944424931451080),(1357,206715971362841),(1358,1693422187086274585),(1359,125908712800351),(1360,1094477526070509718),(1361,1094477526070542490),(1362,3579064710499651502097),(1363,131955758317663),(1364,3579082731499056414746),(1365,522470889397911640),(1366,8523328098446211137672),(1367,1094503917571063974),(1368,1139539913039519898),(1369,1026938926232289433),(1370,846779546229530781),(1371,1094498968963555482),(1372,128107534688406),(1373,1058466322915647686),(1374,1094503917638443174),(1375,6715263390866586460175),(1376,1080957378722119729),(1377,127007620407462),(1378,1288077324264357913),(1379,1094498968359362743),(1380,104576031414278396255133725),(1381,68727195025496),(1382,123615875086320927760375818),(1383,1012721393541574235948121702410),(1384,563003285842837578),(1385,1099011915513651410),(1386,8634067138824709456076),(1387,3468235611326772330510),(1388,21475860509),(1389,986391685037965471),(1390,15089999657227509891106),(1391,770096),(1392,131957033337017),(1393,10551960980964509982742),(1394,68916704768358342830153928),(1395,1040449725517127830),(1396,1526756559844163594),(1397,63145348115199028344674593087513133082),(1398,1139539913509396685),(1399,936862535235395729),(1400,1099011914909311159),(1401,1008893737436971032),(1402,423381797762678801),(1403,2515308503280075497729613917339700),(1404,127008023134358),(1405,12986944728738332008521),(1406,1585320401457348633),(1407,9298167934925336166493),(1408,102816753819818),(1409,423388396711567382),(1410,29319919527920164951179286),(1411,3407966),(1412,563003286044213277),(1413,1085481323207401670),(1414,118761685901462),(1415,1026921332435419303),(1416,101716571013289),(1417,12349530290),(1418,133606435258599),(1419,15571149026),(1420,15100919854),(1421,824256049930616982),(1422,3473502),(1423,76473487157030168680571050),(1424,9298240006267967611082),(1425,423370803921633306),(1426,51680737902614),(1427,423386197420032025),(1428,13960339658),(1429,118211594543306),(1430,14497276114),(1431,986391685037965469),(1432,109413689344166),(1433,11584965138294637936671),(1434,1044962122311065769),(1435,127008761307302),(1436,73450582312183786861117594),(1437,114363102445735),(1438,175925820260381),(1439,972895731106103367),(1440,119303521943644),(1441,129206576603341),(1442,8670996659067816632520),(1443,12765561280205473407007),(1444,1058466873409683661),(1445,121510666354899),(1446,1135040711928479954),(1447,76171182131347190535807180),(1448,132503365976118),(1449,118761685827607),(1450,837765749569536142),(1451,12987070831177568550941),(1452,12618009843415447429145),(1453,1013428126947156118),(1454,133605361385687),(1455,8707921672962785788108),(1456,269902968788159846498022473772),(1457,269902968788159846498022473789),(1458,259998239548003133278107533346),(1459,1058466873409659034),(1460,73450951463264434129682638),(1461,15100985398),(1462,120410079993883),(1463,1288114711418036255),(1464,118761685434451),(1465,68725785452592),(1466,118211594076303),(1467,282280555275775397087943393298),(1468,972895731106177177),(1469,1139536064882999453),(1470,1139544311555875029),(1472,118761685827667),(1473,1085494518957662409),(1474,127008090284182),(1475,1044962121573015718),(1476,1139544311555596466),(1477,2621617),(1478,2908499),(1479,1089973926376063130),(1480,127008090284185),(1481,12322848430735546228806),(1482,1026938926769209543),(1483,170436315242518),(1484,1139544311555645621),(1485,563013731404709948),(1486,8966176069101918019757),(1487,118761684885527),(1488,120960977158219),(1489,8634067138824441004186),(1491,1026942225773822109),(1492,127008090284191),(1493,118761685852310),(1494,109412398888122354550677578),(1495,12214599734),(1496,1089973376687325334),(1497,1089998115900416159),(1498,12483264570),(1499,7600878243190485016591),(1500,127008090284215),(1501,8929215044004330725581),(1502,21475860539),(1503,96217939001494),(1504,522480785271013458),(1505,119305401016411),(1506,842269349196808334),(1507,3547325),(1508,10551960978765486702617),(1509,130306826453197),(1510,833262149740863630),(1511,1094478076094898330),(1512,986391685037899935),(1513,21475860533),(1514,14630510679),(1515,133603213639863),(1517,1044962122311327951),(1518,1058466323519676623),(1519,8670996651920655474888),(1520,1080977166776803345),(1521,72846340713733870217601085),(1522,20771317342192661914903227531021090850),(1523,1103511116020621519),(1524,8296213658008971232580548327350286),(1525,8412701696994047139994),(1526,14757656497436332810258),(1527,1040445877025063113),(1528,9335115471769533120691),(1529,129207314809039),(1530,51681006321693),(1531,1135026963334570077),(1532,100617059385486),(1533,8265136760399987286172),(1534,1612345298024587305),(1535,1288077325875011598),(1536,113810125045910),(1537,702645111263797276),(1538,1026942225639629000),(1539,1058460275534569670),(1540,2891824),(1541,10551947485560669921311),(1542,981868288160776281),(1543,1630397080533745738),(1544,134156727894067),(1545,1585320401457307728),(1546,127007486197935),(1547,1049465171444301974),(1548,15101018170),(1549,12483035194),(1550,15237433987234829778958),(1551,282281160255261575416230772770),(1552,100949253964441708053258310),(1553,1089990971020861590),(1554,12323321309246175920142),(1555,1053962723422486682),(1556,118209245339802),(1557,118209782366383),(1558,968376735967207581),(1559,4612122917624928157722),(1560,1860050425496617010),(1561,118210855952538),(1562,1135040160829710414),(1563,1135040156668960784),(1564,7600878270131204579382),(1565,8486321992267675230262),(1566,1139513522210095274),(1567,127005405601934),(1568,127008761053359),(1569,96768768680081),(1570,11812593815),(1571,96768768688143),(1572,6510313560),(1573,104576031423286146071388186),(1574,990912328639144093),(1575,131957033476264),(1576,131957033476281),(1577,13355929156955920621615),(1578,8043492053604476100638),(1579,1094503917571219657),(1580,170435509936178),(1581,28723388447),(1582,14430126223),(1583,1080994218401956011),(1584,1089973376687399062),(1585,120406858768467),(1586,13208386729564038815782),(1587,9298086833846011830353),(1588,7600761199081552486428),(1589,96768767614991),(1590,8671001163217602461900),(1591,9298194954321929101383),(1592,12349530255),(1593,1080990919329906854),(1594,101167352111263),(1595,9298240006267967250602),(1596,1062225701984066208323351543830),(1597,1135040161366581334),(1598,13355924648408021327914),(1599,968375087236792473),(1600,9298253512116429856951),(1601,13651113095330339184727),(1602,138554707320949),(1603,9298248983227028275317),(1604,124806650757288),(1605,8412557571359201657000),(1606,138554707411061),(1607,8043627195683057156252),(1608,129205167063215),(1609,1099011914909573335),(1610,990912328102273181),(1611,68915671624569631903293594),(1612,1085463728873529489),(1613,8412557571909225906343),(1614,127558852731046),(1615,120410617364555),(1616,1040432681274720431),(1617,69823878640316744065187990),(1618,601692660903777071975251804186),(1619,7600770183740147687454),(1620,1396179110363324438),(1621,8375664084311025746090),(1622,1974367),(1623,423381800648753166),(1624,927840490828922958),(1625,8486430115490425069607),(1626,981870484633411611),(1627,8265123242997524987979),(1628,113260301639771),(1629,6862891406993494630427),(1630,69518842685763405895426071),(1631,1008905284121591904),(1632,1035926881885814886),(1633,8966144560948835467414),(1634,1396163716931960863),(1637,8412557571909225906326),(1638,8265069139324829949967),(1639,10551960991960700018710),(1640,423364205576634385),(1641,1099011913835569335),(1642,96768768680078),(1644,7895918079570966880271),(1645,27717714006),(1648,72846451565363140290592829),(1649,1974332),(1650,1002769214442806694868157005890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564744,get4 s2564744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63a0f6c15d03ad 0x119c339451d8046 0x160c608463788d6 0x72428e81cc96ff) (w 0x14762148afa8393 0x197257dc46b19c9 0x2f6615a8ba599b6 0x30462d184290a19)) (q (w 0x307a663cbd300e1 0x2cda60fc5850b22 0x2e941584cc982c2 0x20dc2648c40974b) (w 0x1b2c6084cd7828e 0x307c2f086ef11be 0x335c3e181e51176 0x20ec2e68cad1062))) (q (q (w 0xa6414e8bd903c2 0x51c3d48833174a 0x20fc2e4883a828f 0x2a346394147828e) (w 0x1d410d4c1189fe 0x31cc0068a8c99af 0x24be497815f0a0a 0x2d9a66dc07b16ed)) (q (w 0x11bc417876b01b6 0x1a8a5b3c45708ba 0x2d9c31b881b05f6 0x12ec25c845d08d6) (w 0x19f441c88331016 0x1a8e02889da8cfb 0x14824f0c9e10b69 0x177c31b4cdd8da6)))) (q (q (q (w 0x339602e868699bf 0x339e02e815d03b9 0x20fc3fa829119c5 0x1a22671c83b0b92) (w 0x32b45b388d50232 0xa7c3b585cd1062 0x1c9467185c9107e 0x78467087c303ce)) (q (w 0x2d9e41d8bd9174a 0x2bec338842311a9 0x2d9c40d851d0706 0x2c74353893b0cfa) (w 0x338c656880b1176 0x17841a585cd1062 0x20e467087c303ca 0xa744198bd903c2))) (q (q (w 0x20fc5d282990f52 0x2f8a33ec83b0b92 0x22ec37785ad1402 0x70c1254a01995a) (w 0x9fc3e187dd040a 0x14840bf8a5b1202 0x2c7432586d31402 0x2e94144867d0b8e)) (q (w 0x172441f8cad028e 0x20c46718bd903c2 0x4ca0a3c83b0b9a 0x1c2457d85a302d6) (w 0x22ec50084290dde 0x2e9414c829d11be 0x2f640f0814718f6 0x32b43d488331016))))) (q (q (q (q (w 0x172441f85cd1062 0x7d40f641479076 0x19f606685d083db 0x15023d4c3350e05) (w 0x12844bb45418c2a 0x151c19985348c2b 0x160438883c68a8f 0x26144d58aea8e23)) (q (w 0x1f7601c81dc8f87 0x762575c38f0df1 0x2ddc22241d982fe 0x2e962688bfc96cf) (w 0x174233ec0c90cf9 0x10a42594bd98122 0x2f8e22e85b68967 0x133251ec1871479))) (q (q (w 0x16242b64c7b8c36 0x338635a8133099a 0x1e2a671c0450bb9 0x61c1364ce98e92) (w 0x33b6265857099d7 0x2e2259ac1791669 0x1b6c2a14cef843e 0x2c1c52985268db7)) (q (w 0x12c4854cf18996 0x33d6671834a99e7 0x33de3bd85850ef9 0x86a67cc69d0fbd) (w 0x16bc2d24cfb8dda 0x33fe37782b119fb 0x8d40994d018cba 0x341620e84b69a07)))) (q (q (q (w 0x3562eb860101a9 0x772683c5dd0695 0xaec2014d0980ba 0x7740354d0b856e) (w 0x78401c8143038e 0x4b403c8cfa9a1b 0x30fe02e8c3e99f7 0x196a687c1eb0569)) (q (w 0xa824bac09712ea 0xfc49942a18cb2 0x24ce14f87688cb3 0x352688c2dd1459) (w 0x14143ba4d13808e 0x345e63389949a2b 0x196268cc05d03bd 0x31a4609465983ce))) (q (q (w 0x11bc6338c129a37 0x1cca609cd051a36 0x3cc1404be197c2 0x19744ef4d0581ee) (w 0x207268ec8bb1a37 0x12ec22e8d1f870e 0x11745cd4d21896e 0x6440f781da9737)) (q (w 0x2ede5db87829a47 0x1cea67cccf90fdd 0x34961f88749011e 0x333a514c1951451) (w 0x5440ee4d27811a 0xfcc222415183e6 0x2f7c2984d298d2a 0xcae1a0832a97bf)))))) (q (q (q (q (q (w 0x34ae0fc81fb0281 0x23544488d29115d 0x1a6422083fe9a53 0x110644888d5115e) (w 0x1c9a363c52d0d8d 0x1e72696c73708ba 0xa7c4414c5598aa 0xe1c3414d2f8ef2)) (q (w 0x11b423486728d07 0x11b6612841088d3 0xaec40686b31025 0x73c322824a984b) (w 0x34a60688d288c8b 0x242a472c15911c9 0x2dcc32785e9038a 0x193e06882911122))) (q (q (w 0x34c627084dd0b41 0x34ce41780970fbd 0x16cc2db834716c5 0x26ac19f84468b67) (w 0x2d8e22d8b07132a 0x28402881631559 0x34bc1584aad8036 0x34de56e86369a6b)) (q (w 0x1f5a69cc289037d 0x79c4794d3b81a2 0x2662fb809891e7 0x17de12f821f18fd) (w 0xd40ca8549037d 0x175c30080d2806b 0x58c26a40d380f6 0x12ce1c284b28c03)))) (q (q (q (w 0xc7e223831f0889 0x2b4269ec41d0b4d 0xb7427b4d3f8762 0x1eac40688dc9a83) (w 0x205446e4d439086 0x2f7a6a2c7b510ce 0x19a22a5c2d30a96 0x61c5994bdf8756)) (q (w 0x351e0d781409667 0x21ea6a4c14b18c9 0x1e726a5c803030e 0x1e126a6c8071216) (w 0xeea6a7c7f30096 0x2342204d518d1a 0x21a40a04441883e 0x355616e88749aa7))) (q (q (w 0x1c4a6abc42d0e8d 0x12e46ab8387085a 0x10b43ad4d59896e 0x357621687429ab7) (w 0x20b26afc08d15c5 0x319a6b0c76908de 0x358e25d84b708ba 0x35966ac845d1ab5)) (q (w 0x359e3ad841f107d 0x12da6b2cd651ac5 0x312a6b4c4af113e 0x179a6b5c1010d3e) (w 0x245504d6d866a 0x35c61eb8b4c9adf 0x34b44278c0d1a41 0x213a690cd591aca))))) (q (q (q (q (w 0x13ec20a4d4d9a9a 0x201c068884e89f7 0x35ce39f84129acb 0xfc39380d10e3d) (w 0x10f26bac10301fe 0x29346b94d77859a 0x61c43f4a4d85e2 0x155c1be4d73900e)) (q (w 0x35ee0078c729af3 0x2ec2526c4eb1499 0x4dc4724d7d8026 0x13f627284fc91cb) (w 0x307635383871839 0x10f26bfc2f10825 0x36062078415061a 0x32026c1c2f111e1))) (q (q (w 0x20d26c2cb9d09aa 0x20d6440887b191a 0x361e571870d0ed9 0x31a2493c9270395) (w 0x20ea6c4cc6708de 0x2f826c5c757083e 0x1daa6c6c38106fa 0x247a6c7c739083e)) (q (w 0x15dc280491f82c6 0x6f60de835c8a03 0x3492187c4e5061d 0x12a44cd435d848e) (w 0x30862528c209337 0x2ce2250c4a115c5 0x127c28e4ae3843a 0xd60fc80348a3b)))) (q (q (q (w 0x307a0fcc4df16c1 0x12ac5184b39825e 0x150626f85409463 0x25ba254c4a91a4d) (w 0x137c36d496f8956 0x275625689d48db7 0x2fa25b0c4a5195d 0x12746094be98956)) (q (w 0x127e24f84b2893b 0x312a01ac2a70069 0x138459c44b3894a 0x128e25186e69673) (w 0xc7a24dc49b1735 0xe1c1b7431f894a 0x2e6e41a88748dcf 0xf241f282cd1745))) (q (q (w 0x323454d4ba3984e 0x308a609c7571076 0x243a60fc0ab01ba 0x502487cc5d001a) (w 0x6bc0cd41b5836a 0x308e6538794835f 0x1bfa625c4210e25 0x329e42d885d13a6)) (q (w 0x32be41c84210ea9 0x1fe2692c15f18e5 0x2fb23fac7f5083a 0x357c3bc4bed8002) (w 0x20ec40187570f32 0x217420e883e9a4f 0x2d4e16a8b529abf 0x1dba6c8c4cb10fd))))))) (q (q (q (q (q (q (w 0x5c46bd4d939806 0x35ee5ed898f149a 0xa546cac0c304dd 0x3144280825c852b) (w 0x2dc620b8b708a03 0x4b43098621029d 0x136c26f8c528c43 0x69c11681670c42)) (q (w 0x24445998271039e 0x251c5298953030e 0x137e06886090c1a 0x18864c4841d197d) (w 0x32fe41d841d10b1 0x5026cbc5890db9 0x2ef44014d998322 0x44c5f04d9b9106))) (q (q (w 0x5fc14486e29b3b 0x367e11187108dc7 0xaca6d0c2890c29 0x115c582489b9136) (w 0x2c1622a8453074e 0x105c20e840f028d 0x369624284509b47 0x11126d3c1190ead)) (q (w 0x224434a88d516e2 0x8625b8c8af010a 0x4bc2b84da98516 0x17244424dab825a) (w 0x33b61d88cec9b5b 0x36be338834b0569 0x19745e98ad10646 0xcfc6d743239176)))) (q (q (q (w 0x11745e98ad1132a 0x10a421188bb0cba 0x36c608c87269b5f 0x1c9a6d9ca2506ed) (w 0xe042b14d1f9a3e 0x1e5c25987889b6b 0x36e62658c7c9b6f 0x2f7a6ddc7010921)) (q (w 0x45c01543b5876a 0x38c08880e497bf 0x81467540e58056 0x50c32e825d11b2) (w 0x226e0c3889b0566 0x36f619a89651575 0x32e43c684ad1039 0xac2e68aa69973))) (q (q (w 0x169c1fa84f4954f 0x177451f81330a16 0x22a413881850302 0x82c10a88d90d72) (w 0x2cf4326865d0cc2 0x2cf20c0c28f03ce 0x131c05d41859432 0x23f444d42158056)) (q (w 0x32b4560887b1006 0x67c58c810b01ba 0x3740888bdf042a 0x29c553805b0216) (w 0x5cc101419f8056 0x31d40ee8b550b9a 0x3740158bdf02ba 0x67c053805b0216))))) (q (q (q (q (w 0x604440419f954e 0x205443387790e66 0x6120c0c8030f6a 0x1ffc3ba89bb030e) (w 0x29b443d87d10302 0x61611f82528303 0x1e6210ac3351381 0x67c0a384ab195a)) (q (w 0x179c17a84d6833f 0x2cda1fac335145e 0x32045eb464d82c6 0x51c25587988d73) (w 0x226e111890c8957 0x16724ddc5cb169d 0x174c64984310b96 0x28660cf802b16ba))) (q (q (w 0x2b0601588691511 0x208a58cc15d19c9 0x2e5259bc793095a 0x2a245968413077e) (w 0x12b44144b3d8056 0x2a3c5cd44ad8f32 0x29f412e8205191a 0x2864560838f065e)) (q (w 0x105c015819d09aa 0x67c05682f30826 0x77c0b98d98951f 0x2a3c2564ce583ba) (w 0x130c2268378951f 0x2a2c02d84131236 0x67c056802b05e6 0x2ec406e891a8987)))) (q (q (q (w 0x36fe056815d00b2 0x42a6e0c4c50055 0x2a4601580dd1522 0x2a445d88dc11501) (w 0x28640cf80ad151e 0x26f43e54a1989aa 0x28624dec7d30faa 0x141250cc02b0b9a)) (q (w 0x1c6c17b83c509b2 0x28660cf8a1902c6 0xf1453b89cd1679 0x26ec59b4a8f8056) (w 0x2ca24ddc02b167a 0x12b4548c02b072a 0x26ec16782cd0666 0x2b450c8a8f09ae))) (q (q (w 0xa2415749bb833e 0x7340218c36966f 0x16ec4de88290b4a 0xad433088a90cba) (w 0x104c0a1841714da 0x37406c8d7d1762 0x21a459e86cf0b96 0x26ec5ef84c31b7e)) (q (w 0x2b450c8a8f0056 0x8a2261ccad033e 0x4dc09a82591946 0x8a6272851918a2) (w 0xbdc28184350b9a 0x2a3c26181631772 0xac0cf80ad1432 0x2e5225ec4bd033f)))))) (q (q (q (q (q (w 0x2a2459684130782 0x129c42544c38056 0x26f60cf89bb8f32 0x2a845498b89161d) (w 0x3945eb82230d72 0xbcc02d8b5b1236 0x12f4056819f0056 0x67c072891a9433)) (q (w 0x129441440e5897a 0x28640cf84a59096 0x2a2a50cc9bd09aa 0x392547c3170796) (w 0x2c3e25e80ad06d2 0x197437085cb1735 0x307c12e82b5040a 0x12f4056802b1236))) (q (q (w 0x26f45878bdf14da 0x9f45e68140961f 0x31d46158a93043a 0x246c08a80e5161e) (w 0x67c0158a19121e 0x28664de84bd015a 0x16c5478af101c9 0x26f450c84e9153e)) (q (w 0x12f4056819f09aa 0xb341988a90937b 0x12f405684c3094a 0x392261c9bd033e) (w 0x129c0cc879300b2 0x4f4273884515e2 0x67c26184e309d2 0x2a3c25240e5937a)))) (q (q (q (w 0x12f4056819f01ca 0x962072c02b0b9a 0x263c2bb850318a2 0x32e4280891e894f) (w 0xbdc0b180ad094e 0xac5dc84310796 0x12f4072871b033e 0xdda072c02b0b9a)) (q (w 0x131c015419f880a 0xdd61ba844e8797 0x12aa202c3a71489 0x13f439f44a78b9a) (w 0x130e1df8394897b 0x30c227ecb3511c9 0x169453b86ef074e 0x140601584171512))) (q (q (w 0x103c37083a71421 0x16ac15880850cba 0x161410882910a02 0xac2e684ac8a03) (w 0x16ae1978a88895b 0x113a39fc02b10d2 0x12b4656873f033e 0x67c45f84ac833f)) (q (w 0xe520cfc02b094e 0x2b041ba83bf10d2 0x12b40cf838f0736 0xe6c25543758056) (w 0xdd4256802b033e 0x67c65689ba833f 0xcc61988a88833f 0x67a1aec35d19d1))))) (q (q (q (q (w 0x2c820cfc02b0982 0xdd63808b4d152e 0x4446468d2f1155 0x23a21c7c02b033e) (w 0x11cc265887505ee 0x27841a4898b0d1a 0x219c43d8c8d0cae 0xfc44348881102a)) (q (w 0x1b844c284d9087e 0x2b6414f865d0cbe 0x12ae104824a894f 0x109c21784a71105) (w 0x67c08a8757071e 0x41422844278056 0x109c1e28497020b 0xac2e681110ef2))) (q (q (w 0x278a213cdc1033e 0x324c253c29f190a 0x138c27488710ee6 0x11dc23a847b05a6) (w 0x172c015842708ae 0x279422844278056 0x140440180dd0d9e 0x67c01588691102)) (q (w 0x67c082840e895b 0x67c2568016820b 0x109c01585cd01ca 0x3745218806895b) (w 0x1df416986cf017a 0x5c2568871110a 0xefc0cf811101ca 0x3704213802b020a)))) (q (q (q (w 0x4166e08105078a 0xb4c43884a70ee5 0x11dc23a847b16ba 0x3704015810508ae) (w 0x17342524105833a 0x2a9c082819d8056 0x92c0a58874820b 0x131445f44278fd6)) (q (w 0xdea23bc1050056 0x41e0cf8453020e 0xfda252c06309a9 0x3941e18ab701ba) (w 0x1a1c0c044a7833e 0x4c08580bd01ba 0x18c02d837d0022 0xcbc16984a5094e))) (q (q (w 0x44408b8107066a 0x2f540158a990b9a 0x67c0828477028e 0x41601585cd10d2) (w 0xac0a38435117d 0x6060ce8bd5020a 0xb1c59e80a9033d 0x41608281810596)) (q (w 0x444697419d954e 0x22aa21ac02b033e 0x108421a8a3516fe 0xac2e685cb011e) (w 0x3940cf8017028e 0x129408a81050eae 0x6042608107066a 0x67c0ce802b0b9a)))))))) (q (q (q (q (q (q (q (w 0x1d5c210838e81cb 0x394015819f022a 0x4142e585cd028e 0x109c3e8402b8056) (w 0x416505888681cb 0x3002015c3cb0055 0xd5c29841078152 0x67601589768303)) (q (w 0x1e5a0cfc00d1179 0xd5e3c687890d66 0x246a1c7c0410e6d 0xac25c43cb833e) (w 0xac25c885c884f 0x11de0688b70886b 0x2dda252c2910339 0x22c44a44a78196))) (q (q (w 0x31b2256c02b0562 0xac5b9450189c6 0xb1c16484908e7f 0x10c60e84b88fa3) (w 0x1aca44ac02b070e 0x43424a48bd874e 0x2174633843491cb 0x115c4488937021e)) (q (w 0xac25285cd092a 0xac0a589c4886b 0x134c1ac8dba91d3 0x24fc35e491f96d2) (w 0x2d1a49fc02b070e 0xa4430a49bb86c6 0x26ac4dd8d4c937b 0x171c58389950c22)))) (q (q (q (w 0xac3ce884f04ca 0x20b42e6885d08ae 0x21ea21ac4a5086a 0x19946cd49bb864e) (w 0x271601582650b8e 0x27121e5c0f30795 0x9946cd4435886a 0x4fc271823c93c3)) (q (w 0x282e0a4824e93cb 0x216250cc02b1329 0x23544204a359892 0x2916079891a9487) (w 0x21fc26a88bd1699 0x2a7e22b8c489523 0x10d2553c2ed1565 0xac45d4ab38b96))) (q (q (w 0x215c57e87549583 0xac44886b3126e 0x210460688d495fb 0x139458b4b0f8056) (w 0x172421a4b2189c6 0x2dce0868750967b 0x36c25bfc10d1ad1 0x26546068b95870e)) (q (w 0x2f36015845711aa 0x3fa5eac1f703b9 0x25da5efc02b12d2 0xac559876f051e) (w 0x10d424588c292ef 0x2df424948c392ee 0x25de5b484d306b2 0x23dc559c5c90ef1))))) (q (q (q (q (w 0x2cb41d38b071356 0x2fea606c02b08ae 0x17244254bfb858e 0x2dfa606c435181a) (w 0x115c44889370b92 0x10d460688c30056 0x1e64015847696ff 0x2f3440e44778b92)) (q (w 0x2dfc21a845708ee 0x2eaa21ac8c3181a 0x1bec2cd4477815a 0x2192461c4d305d6) (w 0x22f641189cd117a 0x2cf420b84571469 0x2d0221ac435097e 0xac25b44bf8056))) (q (q (w 0x25e60158978939b 0x1252499c9331059 0x2a0455044958982 0x1cbc0a5871c946b) (w 0x1fe41938894967b 0x1fcc400806b0e3e 0xfa421e4b418056 0x4345d48b7f8fa2)) (q (w 0x1fe25d5c4950b9a 0x1fcc3c2871f0d06 0x30361108d98979b 0x2e1260ecb910249) (w 0x30740fb8c1f988a 0x502618cbab0b9a 0x64411082f71362 0x3122628c2830502)))) (q (q (q (w 0x3072636c81f1aae 0x2bf260ecbab0b9a 0x4645968c6d074e 0x12542e68457183a) (w 0x46468e8726983b 0x30c40358c1d161e 0xac24a85cd08ae 0x10d46288bcc983b)) (q (w 0x46416780f301ee 0x17341f4849116fe 0x290c5d58c1d092a 0x30742e6841708ae) (w 0xac3184bcd8056 0x79c34e87288c63 0x18c4141817f0396 0x1ac20b84571682))) (q (q (w 0x1ac4aa8a430056 0x105c5bf8119179a 0x3dc21a8457183a 0x2eac24a85cd01e6) (w 0x26c44c646318056 0xa0417b81910442 0x22c4ea4a438506 0x225439b81190eb6)) (q (w 0xc9c3f78a430faa 0x21fc3ce885d179e 0x18c4416884f100e 0x3dc07985cd1756) (w 0x18c624a843508ae 0x110c259802101a5 0x1a9c340894306de 0xac19383870972)))))) (q (q (q (q (q (w 0x110e01589a881a7 0xe0c5bb80cb0965 0x1acc21184290d2a 0xac34e8c5b132a) (w 0x24ec042846c8973 0x1acc58e8af5074e 0x1e3c39483270082 0x11b6015881f10ae)) (q (w 0x108c214838911b9 0x265414c829d03d6 0x1c8c30a8adf0d3a 0x208440487a70f12) (w 0x34c38b47d58056 0x22563cb87870efe 0x1a0c398872b0971 0x12ca25cc7d5112a))) (q (q (w 0x7ac4d585911a06 0x2c1c20b88df03d2 0x1e3c394846d15be 0x203c3d6881f10ae) (w 0xac1f884b910a2 0xa0c606828088db 0x1a0e2118cda8973 0x345a3eac16108c5)) (q (w 0x35aa236c02b08da 0x2f4c68348958056 0x225432e807b019e 0x12c56f88bb0d66) (w 0x1eb440f88570f1e 0x22560158851101e 0xc8c03880cb1aa1 0x108c214829916e2)))) (q (q (q (w 0x1e2446a861515be 0x208440487a7104e 0x1ac44a856507e2 0xe9c59f43238056) (w 0xac19386b306e6 0x250e2118b76912b 0x22543d988631b5e 0x17a404281010196)) (q (w 0x105c18083831276 0x2c7444889d5184a 0x15941f888d5132a 0x2a8244ac02b0096) (w 0x20024d4c163015a 0x290e22b87f30d66 0x12e402c81f519a9 0x310a07bc0d701ee))) (q (q (w 0x12e423682211a56 0x185405e82890502 0x159440f878916e2 0x215a57ac02b01ce) (w 0x46457e4b3f8d66 0x2cfc073856508da 0xb3c52180f715ea 0x10d42e684950922)) (q (w 0x13543808b4d074e 0x31b207bc4570c62 0x20b2236c10d15fa 0x225454843238646) (w 0xe9c1ab8323167e 0xac03584d5169a 0x13545a683a708da 0x125422b80f70b9a))))) (q (q (q (q (w 0x3de31884d50e02 0x21045878b951329 0x207401584570b9a 0x173a07bc49501ee) (w 0x245207bc0f70982 0x10c399432385ee 0xac4dd837288db 0x1d5c0458cce8c63)) (q (w 0x225601587eb0f32 0xba4ddc0d71359 0x239621a845711ca 0x19cc30d8ba515b9) (w 0x23541c184231316 0x23943c28615132a 0x253c49b85e5093e 0x159422b87d71122))) (q (q (w 0x1fec3f987a30a36 0x1ffc3fc88070fe2 0xac21a80f7123e 0x290e02c8a4491cb) (w 0xad4268816709e5 0x262c339861b15ba 0xe0c14e84230dba 0x147430a88d517a6)) (q (w 0x24dc32e85e5132a 0x1e1444888bb129e 0x1fe43ff88e51486 0x159422b85cd123e) (w 0x1e8c07b851b092a 0x201c3f887fb0fe6 0x10d4401802b086a 0x22ec68d871e91cb)))) (q (q (q (w 0x1ac24a802b023a 0x290e01588e5086a 0xb5427b84c90bcd 0x2f0c5968413152e) (w 0x17943fc87d10ffa 0x1ffc0a5824f010a 0x290c48f894f127a 0x10d4403806b01ee)) (q (w 0x10d43eb802b11ca 0x13420b8d629523 0xf2e0158a450796 0xe0c21184a71b5d) (w 0x1e144ca88d516e2 0x1fec3d183f10796 0x224449b849f0fe2 0x1fcc22b806b100e))) (q (q (w 0x12542b28a910056 0x239452184350ff2 0xf941f48b2c8797 0x23960f08a5a894f) (w 0x290e1ac834f1339 0x130452184a70921 0x230a522c3cb01ee 0x134c59083750912)) (q (w 0x22c6d38a6a86eb 0x52c025824f12f6 0xac43a87eb0f32 0xac4a7893d1052) (w 0x17341ba806b0222 0xac24a80f7148a 0x122423b827286eb 0x12541ba822313ca))))))) (q (q (q (q (q (q (w 0x2f451942738796 0x2cb41d38577088a 0xac58389ab08ae 0x158c0f08ade86eb) (w 0x105c01587cd0a0e 0x814315437586ea 0x111602581cf0c8a 0xd641a783750a61)) (q (w 0x1254253849106aa 0xdd607b82730796 0xf2e0a58cbd0f29 0x9ce13983750b9d) (w 0xdd61f283ed19a5 0xf961118d050929 0xfb643a814b0fd5 0x4344dd843d033d))) (q (q (w 0x11143c64489894e 0x1f140bf814b0912 0xd641a78a430a6a 0x247c42384a70922) (w 0x3dc24a84c10fa2 0x1f7c21a87f7103a 0x1fdc1f2802b04e6 0x172c07bc273086a)) (q (w 0x10d448280f684e7 0xf9645e884486b3 0x333a21ac02b129d 0x2e5a222c02b12d2) (w 0x29ec2c0864b010a 0x115c35983a70b8e 0xac56f44898056 0x26ac0488b668923)))) (q (q (q (w 0x22bc5b183010846 0xac4ca88d5160e 0x20743b48789018a 0x3da24ac81f1042) (w 0x36744ca44c18b92 0x18ae015881f18da 0x31246b4841716f1 0xe9c45d88590d4e)) (q (w 0x115c43d802b0d66 0x9cc22b862b1096 0x2b243bc462b8982 0xac58389ab0f32) (w 0x18ac24a884b10f6 0x159422b83f10982 0x125607b89d104e6 0x12403a84230cd1))) (q (q (w 0x92c1278509096e 0x25844fd8937039a 0x197433086630b76 0x1306015814b056a) (w 0x18ae07b85cb12ed 0x127c14b84231a89 0x198435582b1096e 0x67c1ad44b78056)) (q (w 0x21425f8413000e 0x78c25b893d049e 0x13040f08a6b03ca 0x1de443a88590296) (w 0x115c43387b5102a 0xd6e3f58829067a 0xd6a25bc8e50569 0x124c521806b0b92))))) (q (q (q (q (w 0x3dc3158273094e 0xd6e0158359092a 0x21ec35984bf1701 0x122443d44959096) (w 0x1d5a244c4d51096 0x52c222808b154e 0x12fe3f588750f32 0xbac42c84951051)) (q (w 0x122c22b83e516f6 0x3dc2e485c116d2 0x1224414448b86b6 0x123c24583e50b92) (w 0xf9622b835b01ee 0xf943ef86b30fd1 0x13542bc83a71052 0x3dc2de85c908ae))) (q (q (w 0x15dc5ba43e58916 0x35c4dd82810212 0x26740358829097e 0x14045af833716f6) (w 0xaac247848b07ca 0x17042e4835b06b2 0x1a9a084c02b01ee 0xac350435b9582)) (q (w 0x110e193844287cb 0x122601589bf0f11 0x16f457889a909a9 0x122e08480f706b2) (w 0x123e21e80ad1469 0x50224ac2a91739 0x123c2fb8c7f04c2 0x9cc5fd8493059e)))) (q (q (q (w 0x3dc24a83750446 0x9ce08483590916 0x9cc15580f3179d 0x3ce07b810906b2) (w 0x27ca07bc02b1555 0x4260af825d040a 0x40a07fc02b01fd 0xac1fe41038056)) (q (w 0xb3e01584ba84e7 0x111a080c02b0201 0xac25a43598056 0xff6015840086eb) (w 0xffa200c02b0805 0xac22443ff8056 0xdbe015836e8807 0xdb21b8c02b06e1))) (q (q (w 0xac1b9436d8056 0x111e01588b486e7 0x26e2224c02b137d 0xac56b448b8056) (w 0x124e0158aca891f 0x2c9a25ac02b1649 0xac46f44bb8056 0x130601585c6897f)) (q (w 0x2242280c02b160d 0xac58e45bd8056 0x13e601584f88b83 0x164a2e3c02b1645) (w 0xac45745938056 0x19160158b928c57 0xb82035c02b00d5 0xac51b42e18056)))))) (q (q (q (q (q (w 0x1f1601588d68d43 0x265a3e8c02b143d 0xac47b48918056 0x8960158224915f) (w 0x1e7a45ac02b1781 0xac465479f8056 0x22f60158bc89177 0x1bfa384c02b0e11)) (q (w 0xac65246ff8056 0x232e0158a3c9187 0x33c23e1c02b0f85 0xac52348d58056) (w 0x237e0158d2891af 0x2c22472c02b12f5 0xac68648f78056 0x253e0158b62923f))) (q (q (w 0x19624b4c02b1a15 0xac66846598056 0x25ee0158d5892ef 0x193a4cac02b17e9) (w 0xac220464f8056 0x230601588c08883 0x329a493c02b124d 0xac37349978056)) (q (w 0x26760158d868dcf 0x35d24dcc02b1a4d 0xac5ab49bb8056 0x287e0158d20937f) (w 0x24d23e6c02b0f99 0xac68e49358056 0x28d60158b029467 0x2c1251bc02b199d)))) (q (q (q (w 0xac4a24a3d8056 0x25160048bf88057 0xff2521c6950b79 0xd743c14a458d32) (w 0x25b4200435d8e92 0x3fc3868cba8e93 0x2a4666c8724948f 0x40a54bc0410205)) (q (w 0xcbc4a64aab807e 0x243e004890e9593 0x1ac2565cb5306e1 0x10ac3394ad7978e) (w 0x2b45864425884a 0x2b7e02583708857 0x2bd61c1845b084d 0x402033c0670405))) (q (q (w 0x21c2ef4afd8186 0x2c1606d8c969607 0x181c583c6a7059d 0xf4c03d86689613) (w 0xf7c0368668961b 0x1444130801e87bf 0x17a407f401f82b2 0x2cc03680fe961f)) (q (w 0xddc415406d810e 0x2c7630884c086ef 0x1712590c6650981 0x7844bc41318262) (w 0x2c960c385c69647 0x3312593c28912f1 0x2aea59fc60b127a 0x2b72188c311061a))))) (q (q (q (q (w 0x2d0615a82b102ce 0xdfa5a9c97107fd 0x57412d4b5791b6 0x2d9e0af850496c7) (w 0x1f225b4c3b107c9 0xec42014b718d32 0x1a7e34f840296eb 0x1a25bbc11f0e65)) (q (w 0x9fc40141bd837a 0x2dee108880296f3 0x150a5bfc96d07fd 0x2f44894b818daa) (w 0x2e4e2278a75063a 0x2e56068869f1215 0x1dba5cbc03f0201 0x1fda5d2c7f90d5e))) (q (q (w 0x2ec24cec99d148e 0x1b9421a4a47814e 0x2f060cb84b69757 0xffa5e3c2db09e1) (w 0x16f25e4c421011a 0xaac13f4bcd8d32 0x2c3e587864897eb 0x13025fccbcd0801)) (q (w 0x25c3154bfb8c96 0x16f42f48100981b 0x1402612c04b183b 0x31445e495f92be) (w 0x314649d85c09863 0x277c636cbc100d5 0x1e2c548810098ff 0x329622e89cc992f)))) (q (q (q (w 0x1702653c0bd01fd 0x1d42ed4cad8da6 0x32ee11685da9973 0x31625b2c16b16c9) (w 0x117450c4c59840a 0xec41938402997b 0x333e3ef87db0fd2 0x1dc1e880250cd1)) (q (w 0x1a544a788af168e 0x18ac2de85e90202 0x286462483010186 0x106420d8672915f) (w 0x2d1e2378a188833 0xb74522ca450b79 0x69c11889fc99a3 0xad403680b302d2))) (q (q (w 0x1614384406d816a 0xdf41868c0482d3 0x37c228423186f6 0x2c440db8d528e13) (w 0x1af24fec23f03ae 0xad432e860711fe 0x20a40eb89fd03c2 0x1ccc02c879900ba)) (q (w 0x8740ae8ce5009e 0x1b6a47fc86916c6 0x16a42b682330686 0x132c15885210a4e) (w 0x199436981e9106a 0x170424888750dca 0xd9c0b284350982 0x64443d84d91916))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc47f817f032e 0x21a43da8ce5009e 0x2d8c10e82051102 0x354a41ac15d1542) (w 0x97247fc25f04c2 0xac241ac15d106a 0x17a432e806d80da 0x2b0431580210bfa)) (q (w 0x20543cc84470b7a 0x20ec21088670f6a 0x21405080ad0eae 0x149a41ac835014e) (w 0x34440149fd995a 0xd242a04c059096 0x336632d878e995b 0x2ef266dc2110b8d))) (q (q (w 0x204a4b1cca912c6 0x33a615c82bd0a3e 0x4ca678c9eb1079 0x2c744854d038516) (w 0x19f419280709a0b 0x2b0432e89110202 0x341e26086110c66 0x21b4042809719e1)) (q (w 0x92c13382b099e3 0x47c39a4d0b82ce 0x32562428c949a1b 0x1712446c3351119) (w 0x1214626813107ce 0x22c22443e78556 0x76c0b688f89a2f 0xaac55a41db832e)))) (q (q (q (w 0x346e44580fe956b 0x2db268ec04b06e5 0x87412b4b6d863a 0x139c2e24d2184be) (w 0x1d245ff4d2789d2 0x7c40a04d29812e 0x8740f681d71a5f 0x271e4e388549a8b)) (q (w 0x2506159894117c5 0xffa389c41f0e25 0x10d44b58c4918c6 0x35661a980369aa3) (w 0x358e03481b30335 0x19626b4caff1891 0x21e43ba872f053e 0x35ae6c588588cb3))) (q (q (w 0x20a26baca6d12f1 0x1e3a6c3c79913aa 0x361c0354d8b98aa 0x2f865f088589b0f) (w 0x1c526ccca6b0921 0x7842484d9d853e 0x36c60cb85329b5f 0x237a6ddc45d0885)) (q (w 0x3fc3cc48df88ba 0x27c40a04dbf8c22 0x23c1fe4dc182de 0x1bae02d86ea9b87) (w 0x2d161ca87c11689 0xdf26e2ca7d04b5 0x2cea6e3c37f069a 0x312c5484b3b8026))))) (q (q (q (q (w 0xa9c6c24a91807e 0x23dc64481630ed2 0x2f5c050825f04ba 0x20b411186b91142) (w 0x207c40d841d0b92 0xe9c13942a78b9a 0x2a8c2978a3c9897 0x1354220881d01b6)) (q (w 0x4405385030f12 0x55c0bc8aa1010a 0x30bc40e444197ae 0x334c05e80db074e) (w 0x1104131824113e2 0x23dc3b48bd70d72 0x206c20e82a70e8e 0x172441685cd103e))) (q (q (w 0xf1420b8958854f 0x9740098a790df6 0x173440f8223015a 0xa9e15385c9105a) (w 0x140c004855d13b5 0x11060b182f51542 0x256600980111541 0x2b5e1678ad71201)) (q (w 0xdf41bf83810a5e 0x28405680090d12 0x107456b4c2f92b2 0xdfc1c081470a5e) (w 0x9740058b3b0c3a 0x135411189e5185e 0x25642e486b90882 0x240432e8b3693cb)))) (q (q (q (w 0xdfc4ad852f1582 0x5740058b3b00d6 0x1ca256bc95909aa 0xe7c0358b379466) (w 0x2a84004837d11f2 0x13544ac89e515ae 0x172415386b90882 0x2b0c28c42a78b9a)) (q (w 0x2f3a220c90d0a06 0x15ec640844d0b7e 0x88c19d84d5158e 0xaac2e749e597ae) (w 0x14bc480828701c2 0x11044f28a2f0e22 0x241be8dc706fe 0x88c00780ad014e))) (q (q (w 0x12542e7444192b2 0x2f5c2978b011912 0x2b1e111825d02ae 0x2b1c2bd83991901) (w 0x371c1bf89e50a36 0x110412e800b02c6 0xe664ac8bd70446 0xe661cc895914dd)) (q (w 0x20a2220c00b1add 0xa9e15384410732 0x37041cccc891321 0x5bc1118aa30362) (w 0x95c12e8bcf047e 0x12045dd41b18446 0x9ee13d8a5a847f 0x317c2a8813b163d)))))) (q (q (q (q (q (w 0xbcc197837e8aa3 0x10744e6499180ba 0x2b1e20e82ce93cb 0x29d616483bf14e9) (w 0x2b5e034801b0241 0x6d258fc0510079 0xe640a041b589ce 0x2d4e5a9865c8733)) (q (w 0xe4c1e284fb09a9 0x2cbe1558b2e89f7 0x2a9a00fc1fb003d 0xb4453a41fb858e) (w 0x29d626e8b6485a3 0x153a548c0fb1521 0xaec586454f8aa2 0xed615d83b48aa3))) (q (q (w 0x7ea553c1291681 0xc5411441fb8596 0x34e22180d28453 0x40218ac43716b9) (w 0x110e01f81e7113a 0x1cda44ec65b028d 0x1046944b0d8232 0x17466a4b4185ba)) (q (w 0x2eee001817c96cb 0x3da5dfc09b177d 0xa946444bcf883a 0x1746bc42a58552) (w 0xbd448a8c3f02ea 0x30be0f18a748553 0x3312669c93913c9 0x7843ee4d29923e)))) (q (q (q (w 0x35be048821a8fbb 0xd9c1788d830df5 0xe3c3ce4d79931e 0x26e62f489b8871f) (w 0x1f146b38b471b1d 0x360e087872e9acf 0x36163e28d891891 0x1e343c780b70f39)) (q (w 0x22c3ef4d898e76 0x28143ad474b8e96 0x3443f94d8f90ba 0x2c6a6e0c789103a) (w 0x1bcc4274b1b82da 0x37261c38a188de7 0x402457c45f115d 0x33343c74b099612))) (q (q (w 0x372e22e882c999b 0x1e646e6c04b1051 0x1d9414f88069b9f 0x372c40e4dd1936e) (w 0x374e08c8d2c9b97 0x34ba6eac6dd14e9 0xb741394d2f83ea 0x114c49184549baf)) (q (w 0x14c40da853688ab 0x248e00988f8836b 0x9d414882111109 0x3554414427584e2) (w 0x1f9c04b87949aab 0x1f9c04787529bb3 0x37626edcdd707fe 0xffc13989f51872))))) (q (q (q (q (w 0x18da611c2731846 0x30e64e682cf070a 0x178404081a901dd 0x20616286730bea) (w 0x51a077c19b1201 0x6a620b841d16ba 0x11c26eccb390a41 0xc9c1b744718692)) (q (w 0x31406387649bbb 0x1da2063ccb50fee 0x1af438e4cb5851e 0x16f404b85e90fb6) (w 0x79c4ca4ddf8c56 0x378e0c38a1a9bc3 0x228a69dcd3b0fbd 0x1d5c08f8de594d6))) (q (q (w 0x108439d44a98952 0x6ec0d989009bcf 0x233c20d84689bd3 0x178c07948cf884e) (w 0x31a422f8d1e81e7 0x147a68fcc490f8a 0x31ca6f5c33f068e 0x10cc2074b35966a)) (q (w 0x24e46524ded8782 0x200426587fe9273 0x30ee61d87e89bdf 0x2d5a6f8c41d0f89) (w 0x17c0ef8df38026 0x2f7418882d29beb 0x37e618283de9bef 0xdca603c391180d)))) (q (q (q (w 0x189c0c74dfb8d0a 0x37fe1e28c5c9bfb 0xeb463e80270cd1 0xdcc6f582f9076e) (w 0x377435984cb0966 0x1704369893b064e 0x28621dbc5bd0d2a 0x315c1694669870a)) (q (w 0xe1c3e2453f8a7e 0x37c5d388e698af 0x377616482150786 0x15c2700c0d10805) (w 0xd7c1534bab9756 0x38166d781dc9c07 0x382602e8e0782ba 0x18ac08080451599))) (q (q (w 0xe0438a8717119e 0x2f406d80dd0e52 0x1cac22a87031652 0x1c0e39287190e42) (w 0xf3c29d8bd30db9 0x158c2e48a250e6e 0x70c29c84f30a0e 0x1c0c18e88d50a3e)) (q (w 0x1c6439a872f0996 0x79c0f1872d0e42 0x17a424881e114d6 0x130433285bd126e) (w 0x19342e086d311c6 0xa9c704806b09b2 0x79c45143cf86be 0x233e06e86ea8e5b))))))) (q (q (q (q (q (q (w 0x13041e7872d0e61 0x7221e7ce0900d6 0x189c3978297147e 0xbd46ba8a6b0536) (w 0x1c6438187150bba 0x114517872b0e42 0x4040498039007e 0x17a449b8633192e)) (q (w 0x9942de84c10c56 0x36c05e851b00d6 0x31c20e4c33508aa 0x2b0c517855d15c2) (w 0x2ca40b182f50f9e 0x122c1214703866a 0x72438b875d03ce 0xf3c19a845501b6))) (q (q (w 0xd7c1538e0900d6 0x195429b41c9919e 0x115426b80130022 0xa9c19a8703145e) (w 0x9ca121c05106be 0xe9c0a383cf997e 0x874131465585aa 0x97412d801b02ee)) (q (w 0x32fc3e24177802a 0x2b361c0870390b2 0xe041cf839d0e05 0x144003837c8e07) (w 0x6be0d78d6295c3 0x325e26086651a69 0x358e0e485cd023a 0xa240ee81af0505)))) (q (q (q (w 0x1c248819d03c2 0x36c028837d0026 0x6be0e487030486 0x12440f081bd0ac5) (w 0x2c7c09088a10a2e 0x13643268051119e 0x6f61af82a715c2 0x2b8643c829f0ee9)) (q (w 0xde61bc80111b89 0x358c0d781bd192d 0x33d20d7c2430e06 0x1de40498101052e) (w 0x219c3da87991076 0x1ac05e8dbf102a 0xdc0d98d190506 0x6740f0828915ae))) (q (q (w 0x1c0c02888cf0922 0x16f42f481af047e 0x6f61af82a70982 0x2cbc1d98c5f07cd) (w 0x6bc11f8243037a 0x6bc2e4835f054e 0x1c0c59d81af0b96 0x3d409841af8392)) (q (w 0xb246478283037e 0x5e46458519054a 0x24638852f04ba 0x58c4ed80631652) (w 0x13642e487cf09ca 0x3d61af82a70c9a 0xe940bc8c711b8d 0xbd40b18ac30aae))))) (q (q (q (q (w 0x14a407a41318f9e 0x172c0ff81311652 0x193426c88fb0b92 0x128a07ac35f054e) (w 0x220442580850842 0x24346518757040a 0x155c09a81791142 0x168a098c4e50aba)) (q (w 0x19943778c7f186e 0x7f20dec6e90dc2 0x6f42b8856d0762 0x277c20e8938837b) (w 0x213439a885b110a 0x17346cc41bd837a 0x97410281bd037f 0x3d409889db0012))) (q (q (w 0x136447d806b028e 0x1f3c32685070992 0xd7c153816305ea 0x28a464540f5835e) (w 0xba400486a5135e 0x145c2ae82c7007a 0xd7c15384d70a2a 0x3d40d7817909ca)) (q (w 0x21ac64188328263 0x6f627084db1086 0x144a0e4c41d04e5 0x23441be83130aba) (w 0x4c607a813118e2 0x31c44688a6f0b9d 0xe941658c8a83fb 0x2c4c0fe85cb0a9a)))) (q (q (q (w 0xd7c15380f509ae 0x6bc6e3833b06fa 0x7f663888d106fe 0x4e40ab8bbb1995) (w 0x4c40ff81fd026a 0x6bc6e3833b11f6 0x7f663888d106fe 0xc12a817d1915)) (q (w 0x21c2001cccb1936 0x21b442288531a7e 0x17242b08a290006 0xcec18e81fd0b9a) (w 0x23446e3837d06fe 0x3d426b81af18e2 0x51c098835f054e 0x321422e8bce8007))) (q (q (w 0x3d6422885310e2 0x33945ab821d1661 0x4c602e815d11f6 0x1cda0bec41d0d39) (w 0x28cc39341fd9466 0x1ac59b81fd02fa 0x17342e480f50262 0x80a07ac35f054e)) (q (w 0x4c40ee81910272 0x4c602e815d1a32 0x4c40ffcd9900d5 0x6bc0a3800301ea) (w 0xde40048dc48007 0x1ccc01f879881eb 0x16f43e28c788263 0x20dc5638854847f)))))) (q (q (q (q (q (w 0x9740bc8c8a8487 0xa0bcc4e504b6 0xf746cb42558e06 0x220440a87b5034e) (w 0x169c15884910b4a 0x2b0437784c10cca 0x21643e28c49068a 0x304a165c8750d12)) (q (w 0xb2c56086ef0b96 0x240c3e442cb9c06 0x8cc36e4313979a 0x1f3422d8459034e) (w 0x31240ce8491097e 0x1edc40b887710b6 0x16246a143138626 0xc0c1a281a703ca))) (q (q (w 0x124425f87cd07ba 0x210462487c5033a 0xc4c0a34379909a 0xc028868906f2) (w 0x95416585cd035e 0x272a12ace0300d6 0x216c3c78b750232 0x1f246528dac8597)) (q (w 0x1a5449b82cb083a 0xb5418e85bd0d32 0xe7c594839f06fa 0x6bc001811300a2) (w 0x210420e83788597 0x1ac0a381af0596 0x95408f82551c06 0x23fc07a42cb8006)))) (q (q (q (w 0x6cc14140f59ab2 0x36bc03480f50376 0x44c0d7811901c2 0xc028801b0596) (w 0xb2c08f8acd04aa 0x8fa07ac00304aa 0xe742ab86891136 0x1f3c0d78381073e)) (q (w 0x58c0bb8085155a 0xc07a82f500a2 0xc02880f513b6 0xe00180511c0e) (w 0x351c645825f04a5 0x5fc0f088d681eb 0x6be496888282ef 0x6ce5de88930e19))) (q (q (w 0x1d6c3ce8d651589 0x8fe01f87368377 0x34e212ac0090bd9 0xb2e15a82b103c2) (w 0x22aa189c0ad1515 0x7c40eb43798d12 0x1d721f3c15d0322 0x37440ce44a38cb6)) (q (w 0x145608987148a27 0x1d722f6c137150d 0xdc456f80430a2a 0x51c052841305aa) (w 0xdc620b841d1806 0x145614482831ba1 0x13fa374cb2d028d 0xd9c0ee87038abe))))) (q (q (q (q (w 0x274c5e7483382c2 0x21c62e6876f0b92 0x92c17c8aa70c6d 0xa041d3820504e6) (w 0x1df43b3877115fe 0x128a44dc76f083a 0x25c444d80bd01ba 0xa2433286110c96)) (q (w 0x22ac45d86f70dde 0x1ae43b18bcf0b4a 0x17343b7841d0b92 0x374445544a390e2) (w 0x1dbc20e85c90946 0x1cc66f44a38b9a 0x2794167802705f2 0x9bc136827307fe))) (q (q (w 0x198c46c8971126e 0x37445de841d0cba 0x1d9c3af87710eca 0x17343b785c90efa) (w 0x15e41d3857b040a 0x3452137c4a30b06 0x34f40a184ef05aa 0x25c4454824b04e6)) (q (w 0x107432e866112c2 0x29d237bc5cd0ede 0x9cc69e84ef05fa 0x192c4b888a90496) (w 0x273435886a70d56 0xac415a829d0b5e 0x9bc35c87630dee 0x15ec2bc8205074e)))) (q (q (q (w 0x107425185830b22 0x1dbc2e4877d0ebe 0xa42e8426f8b9a 0x274c554802b00e6) (w 0x24745a683c50eda 0x9340b380850bb2 0x1d9c3af87710496 0x9bc0a385cd0ede)) (q (w 0x1d8c3be829d0532 0x128e2e48dd10d72 0x24dc3778cfd1399 0x1df4251864912c2) (w 0x128e2e485cd0ede 0x19cc21a8aa713f5 0xb4c3ba833d0dba 0x28c0fd8ded170a))) (q (q (w 0x105c6c984290846 0x1d9c3af87710ee6 0x35c459644ef8ede 0x128c6048ca48def) (w 0xe9c2e6876f0efa 0x51c37b83c50eda 0x13ba251c5c904de 0xa467d44ef9642)) (q (w 0x13bc554802b0946 0x374414e86b90ec6 0x15943b389b70532 0x17344e983a70ede) (w 0x51c37b83c50eda 0x6742e4877d04de 0x128e007862e84df 0x13be1b381611821)))))))) (q (q (q (q (q (q (q (w 0x18be0b18b3504b5 0x1462137c26f0ef1 0x1de20bdc31902f6 0x144a18cc76f0b9a) (w 0x1de42e485199542 0x226e28387cc90e3 0x34a45ff48cf8a06 0x1994308864b056a)) (q (w 0x23ee2e4851291a3 0x1de42e481630a31 0x108c2d983708a33 0x13cc61c86370b3e) (w 0x17940f28add0a3a 0x67434289370dfa 0x16f456084350922 0x13243b3875f0ee2))) (q (q (w 0x9bc26a851b0efa 0x1d8428982a70286 0x14643ba887102ba 0x1de42e485cd0ede) (w 0x14661cf825486e3 0x25dc4ea87150ed2 0x36bc6224771810a 0x29c3ae87710ec2)) (q (w 0x1dda1b8c77906e2 0xc74297817f0a4a 0xa24366844f04fe 0x1bbc22b89d30b62) (w 0x13242d280f71156 0x1df42e6876f04de 0x15f42c187790b92 0x105c20e86e88a4b)))) (q (q (q (w 0x22ac2928dd08b63 0x17242be85830b62 0x1b363bc85cd0ede 0x27d2374c8fb0ef1) (w 0x2aa23b0c8d10d36 0x1dc63b7876d13a6 0xf143ae87610ed5 0x17242e6877101ba)) (q (w 0x2f43bc83710ec6 0x274c1f24761874e 0x10740a383c50eda 0x1b341d386e90ec2) (w 0x17242e6876f017a 0x281c28946cd8ef2 0x1b343bc85c9033a 0x368c2e48d688d9b))) (q (q (w 0x1dbc13786cd0aee 0x2ef2374c7790b9a 0x3743b28dd10c1e 0x25d43ae8c4913a6) (w 0x17243be86e9017a 0x368c10283710ec6 0x1dbc13786cd0aee 0x482307c7790b9a)) (q (w 0xccc28988c701ba 0x2bfc22782f709aa 0x17243b9845713a6 0x105420787790b9a) (w 0x1b342bb860f028e 0x15dc6d18c4904de 0x17343b7826f0d9a 0x3404624426f8ef2))))) (q (q (q (q (w 0x1dbc102824d12c2 0x1d8c2e4877d0b9a 0x9bc042877906e2 0x25c43328cfe86e3) (w 0x1d84292460f8d36 0x17241448dd10502 0x1daa292c3710ef2 0x274c30783c507fe)) (q (w 0x2142e4877d0b9a 0x160c2be83a704de 0xdc43bc85251156 0xac43318937139a) (w 0x1de42e6876f0a4a 0x300c051814686e3 0x1dbc1378371083a 0x5a2137c7790b9a))) (q (q (w 0x1bbc50085a317ca 0x2b0414e829903c2 0x1df467b819d0922 0x2e143ba87790b92) (w 0x300c21181470146 0x1dec3b3875f083a 0xc6618c841704de 0x1640ae86bb0215)) (q (w 0x2acc3be4371814e 0x28463045258926 0x9bc292877a8c1f 0x2a7439c426f8632) (w 0x2c007861c8633 0x1a041b64525931e 0x8dc6a346bb8d4e 0x1b3663a825d1636)))) (q (q (q (w 0x1b32374c21f0e21 0x17343fc46cd83a2 0x4bc63e87b28e73 0x31dc648475f8256) (w 0x10744df4761832e 0xf741818dd48ed7 0x12fc3e68233034e 0xb3c1a2819d0922)) (q (w 0x205c3db835b139a 0x36b21adc759085a 0x1724440477188ba 0x11641c286728eeb) (w 0x2bd42128c490f8a 0x12423d9c5bd126e 0x173442d487183ca 0xd6e440835b1157))) (q (q (w 0xd6c3e981e71a19 0xd6a481c4c11146 0x1dc201490d8232 0x16f434a80cb0c56) (w 0x24e620e883c923b 0x341c3bd8c4d1009 0x21f4000804517d2 0xef405d868f0d26)) (q (w 0x21ac40b87b7109a 0xf4c3b883a70fa6 0x17a41fe82730126 0x115c1be82d50d32) (w 0x16f449b885b139a 0xbcc41e47719206 0x22041cf837d0ee2 0x216c17989388ee3)))))) (q (q (q (q (q (w 0x1dc41cf890306fa 0xca3b8c0511102 0xd2c2f8807f052e 0x17742e8867308d2) (w 0xdbc17c8383017e 0x1cc0f1804b1a3a 0xf6c04040338182 0x36b45e9829f0b6e)) (q (w 0x312450c86690706 0xcc18e845308ae 0x24343bd80c5109a 0x4040f280bd00e6) (w 0x20ac02589d51146 0x1a144c2865d0ee2 0x2b0426086030bd2 0x205c3db85bd0a02))) (q (q (w 0x216c05887d310d6 0x2204030835b1206 0xcc51987348067 0x4343bd40338fa6) (w 0x1e6c089835a80ff 0xa7c03f40818066 0xce019879b06b6 0x20439a81e712f1)) (q (w 0x2212019c0330fa6 0x932019c0330eea 0x192c045862b04d2 0x2447c407f8982) (w 0x11c3764081801e 0x92c415822d0436 0x24401c891f19e2 0x205c3db862b0202)))) (q (q (q (w 0x2c6260864b0c22 0x2fe14a894915f9 0x25f2060c4211b85 0x2ef44024295846e) (w 0x19741adc0331782 0xf6e4408dad1582 0x6722f8cc410065 0x1edc0b2860395ba)) (q (w 0x297c645466990d6 0x1bb60528c61152a 0x5245de8d6f0495 0x1edc5e986031416) (w 0x197421a893d10d6 0x19a437687ed1582 0x18f43cd85f110ee 0x1d6457d8637021a))) (q (q (w 0x10742168429107a 0x1dd44428b470ef6 0x21ac40b83db09b2 0x28643e2803310da) (w 0xc0c53a43db9b5e 0xb541b083768be3 0x23721bbc31d0702 0x69c18084230466)) (q (w 0x22a415887cd0b46 0x19a6560865d086a 0x3122376c04f0065 0x4cc57d86710846) (w 0x343c0f4838b0712 0xe26560865d17a6 0x13d44d180b110ed 0x43c31a879b02d6))))) (q (q (q (q (w 0x1dec4028289034e 0x92c56c8bbd0562 0x7740a1815d0fda 0x179449e81c10dda) (w 0x2f4c01981e1086a 0xe2439a8ac10cba 0xf6c2488775110a 0x2c63db881710d6)) (q (w 0x148c080802314ad 0x93c04885ad1346 0x59c3cd85a30496 0x69c31a810f02d6) (w 0xac43bd88050512 0xd6c43e8ad9177a 0x70443588170f6e 0x10d449e88a90066))) (q (q (w 0x16f42f485c10da6 0x1cd4560865d17a6 0x1fb40ae846286b7 0x1cd4058837706b6) (w 0x21ac40b87b70712 0x12440f083db0066 0x2c2a019c775110a 0xcc45540b185ce)) (q (w 0x5d40b685028067 0xce019888082db 0x12d21adc1b71955 0xdde315819d04d2) (w 0x9fa1c5c2890b89 0x57c0eb8ca106b6 0xf6e2108a4486b7 0x19ac10683af0ae1)))) (q (q (q (w 0x1b6c36a86d70ba2 0x940d5816b0a86 0x31940e788d705fa 0x170447184c10c66) (w 0x27f41a185011412 0xe6c45f420d8996 0x10866288c20875f 0x2a5a231c5cd0ead)) (q (w 0xca291c0411596 0x116c4c5466b955e 0x1aec1ba46d788b2 0xe4e1c9803286eb) (w 0x1f6a35dc53f16b9 0x1faa376c71d0082 0x115239ac757011e 0x22c231475981ba))) (q (q (w 0x1dd62a985628ee3 0xca3bdc0c517bd 0x8f401945818b02 0x15ee2bd8032847b) (w 0x25e23cdc0bd1839 0x1fca3dbc80311fa 0x3094416881d0c9e 0x1fb62d6851e8fa7)) (q (w 0x2b4a402c5851169 0x12d240bc5b90b32 0x11b4414482b810a 0x20f64d2803288db) (w 0x3de61a8dcb01ed 0xca1e2c3c50065 0x884019421f843e 0x16662cc80328443))))))) (q (q (q (q (q (q (w 0xca2cbc5970065 0x15f401945798af2 0x15fe2bf80328afb 0x1362269c4d30065) (w 0x15dc01944d98aca 0x89e2b282268aef 0xca2cac5950065 0xf0c01943c18782)) (q (w 0xf262b283c88787 0xca1e6c5650799 0x178c01942238446 0x135e2b284d68bc7) (w 0xca426cab70065 0x2a84019485b969a 0x16e62dc803290d7 0xca436cb7d0065))) (q (q (w 0x1c040194877916e 0x21f644380328e03 0xca440c5651765 0x259c019488597ae) (w 0xf5e1eb8032910f 0xca368c6d10065 0x15945d845d38ba6 0x22de4d380329157)) (q (w 0xca1b4c56506d1 0x159461b46f18de2 0x23766408032917f 0xca481cb150065) (w 0x324c019490d96ba 0x24e62b28c8c923f 0xca4a4c565190d 0x2404019496795e2)))) (q (q (q (w 0x25e65c480329203 0xca1fbc3f70065 0x2b8c01948c39186 0x26965ce80329347) (w 0xca24bc4970065 0xc2c019430f861e 0x269e66180328617 0xca4d7cb990065)) (q (w 0x1c4401949b799de 0x1f0e3e180328e23 0x265a2fbc5f70065 0x2b4c01949978aca) (w 0x281e2b28d7c9397 0x243a543c5651735 0x1594547490f8aca 0x8a62b28228951f))) (q (q (w 0xca1fac56507e9 0x159427e46b98d72 0x26a64d4803289fb 0xca475c8eb0065) (w 0x125401944b98972 0x4160828032892b 0x291a4fdc9fb0065 0x2a8c0194a478aca)) (q (w 0x2a762b28ba2952b 0x153a550cabd0065 0xa9c019454f8aca 0xe661cc8032854f) (w 0x2e3a0d8c1b10065 0x15941fc4aa38aca 0x13ee27d803287f3 0xca220c4410065))))) (q (q (q (q (w 0x256401949939326 0x11562b2845492b3 0xca079c0f30065 0x159413a40ef81de) (w 0x6a60d4803284eb 0xca553cde90065 0x14fc01946e98dd2 0x6f62b281bc8a7f)) (q (w 0xca556c56518c1 0x15943074315862a 0x2abe6f680328c1f 0xca37bc6f70065) (w 0x37740194ab39b3e 0x2af66ff8032956f 0x1d6235dc6bb0065 0x205c01947598aca))) (q (q (w 0x3de2b280f68067 0x21022b2c8fd1005 0xe6240bcc4907ca 0x13540c8827d135e) (w 0x15ea1ccca4114b6 0x16fe13f82a50b7e 0x105c05e83a7102d 0x30a406e8a79098a)) (q (w 0x171240bc0130df6 0x15d469381410372 0x7442df82790442 0x205c22b89d30732) (w 0x1bec53c84c507f2 0x30b40b0801302a6 0x381402c8c2901ba 0x147418f415380b2)))) (q (q (q (w 0x9e61fc8a7883a3 0x309a18fcd5b10b9 0x84425a4399878a 0x17042658cdc8b7f) (w 0x2b1614885b4902f 0x257a52aca550981 0x17ac1058ceb0466 0x24dc0e84acb8982)) (q (w 0x35da0e8c5bd0d2a 0x124c3f74acd858e 0x16d2569c41713a2 0x11c62c2865708e2) (w 0x2dd23e3cbcd0f8d 0x33c0808adf804a 0x312417c86d70ba2 0x17a43e380930f8a))) (q (q (w 0xe8a571c5bd0d2a 0xb4c48684310b92 0x2bc6475830b069a 0x23aa57fc2050af9) (w 0x36d41b64b0b8666 0x2c4e0628c2486db 0x1b0a0a6c14d0495 0x2dfc081430d861a)) (q (w 0x1c7469580688d87 0x2c563f283870fd6 0xf5c1e285cb10b5 0x1fbc68d89be963f) (w 0x1d8c05e878313a2 0x21462684511446 0x1f8420b83c5082a 0x21f6368887d163e)))))) (q (q (q (w 0xf1438089d110b5 0xd4c58a8a588e03 0x23bc16987db0fc2 0x1c20b83d7163e) (w 0x2af448682ed05e6 0x23ac43e831d05aa 0xbb63f285d30e02 0x1f82380c4af0879)) (q (w 0x10540518701098a 0xb3419984d505ee 0x243447582ed058e 0x1ef44ed44c5878a) (w 0x114405e84d315aa 0x17244df87ee8e03 0x28dc30387eb0d4e 0xcd404087db0f76))) (q (q (w 0xbb4042870109aa 0x1d8c20b8abd11d6 0xf145118783189a 0x1f942628a890fc2) (w 0x2edc48942ed921a 0x1f6c56a88f90f76 0xbb420a8a8b05aa 0xc745118783098a)) (w 0x2af422880bd11d6 0x176c3c514f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(1,117661637238967),(2,1040418382992457758),(11,12215115830),(15,8892371075658583056529),(21,3579082731499056414794),(22,819742553087066140),(23,1008908581313675322),(24,15089733922307694649371),(25,76170997645893153838243954),(26,8892389092256384262289),(30,132505044328590),(49,127007553347743),(51,1080978821413699752),(53,1425454),(54,435608955238972847604703758254281460989962),(56,14315123789751940145186),(63,274752016553861145),(64,129205167054999),(76,14462634693044667080722),(79,8412683683694915084441),(88,1085494517682487497),(91,68725987041305),(93,1058466322915647630),(95,4611951758295274070030),(96,1540278906014588953),(99,8043618172539943247899),(105,17780392065163277217908578819422519313),(106,222849156487367541195838472202),(114,11438062316066543353906),(117,562982392235900954),(118,2621629),(119,70729097265501268822294642),(121,8154429267762761384050),(122,37886791143605540932545076570524688534),(123,76170370343942527038193742),(124,1013423729169260689),(127,157232243359766),(128,157232243359758),(129,157232243326990),(130,571997215002210520882378014834),(131,118211392823450),(132,69822218379288214724108314),(147,123155503095825),(152,1080950781651574799),(153,14905419600110310195234),(163,1753174),(166,93702598165046504173453352),(167,1324114369164148775),(168,824254950418817166),(169,118210050777247),(180,68727195140188),(182,127006882013353),(187,97318255058982),(188,8597025012095827361942),(189,16108036233),(190,68725987041367),(192,1058470171273437386),(194,6973693518111768363158),(197,10994520702001000833034),(198,10994736874783114616842),(199,10994736881380184383498),(204,8707921672960638042284),(206,60),(207,14497276047),(212,120404174446681),(215,1135039051452530730),(216,842273745968218226),(217,562999985160052758),(218,1058470170803470504),(221,708177872841491411419981119575),(222,1666451723256750181),(223,15100674095),(228,1540284404713799750),(232,284756435760210560454618267674),(234,792729752825061391),(236,792729752825872427),(237,1058448728514699406),(246,1085468127255675049),(252,32947139672586426409041964),(253,14430052505),(254,138548129792047),(255,16107552912),(256,69823878784448976383066262),(262,1382802750310584181911351040286974821047517218),(263,8634058129426230091926),(266,8670996655768945770638),(267,11289668611578937106450),(268,11289920813158069854226),(269,11289920815357093109778),(271,100617462112370),(272,102816485367922),(273,102816619585650),(274,517972787932479526),(275,100067639189619),(276,594281647309348227890413748339),(280,8412710712440176369806),(282,14942272563556993196059),(284,102816485294234),(285,837753099548024890),(286,1135031362992357490),(287,9297807599668830658575),(289,12987543778965483995216),(290,9297978721614216740889),(298,13960339607),(311,1277980),(313,1540279456911474758),(314,94909974516707936260407322),(316,981904030208155763),(317,851283145722814619),(330,8523229028602338467990),(336,2515266397298923014271456770277404),(338,1139535512979595432),(339,102816619053134),(340,131956899176623),(354,14794739153262386675778),(357,1441281634741862540),(359,193520556769360),(360,1139531116678127770),(363,2515266406971510306941989988876316),(364,70730204169238078947467406),(367,1468220762757857351),(368,846849518089030855946956030024),(369,1468229559387750471),(374,66499000721085625829048374),(383,1639378441399312428),(389,986406529921523826),(390,127008157278374),(391,1049459124130234482),(392,1058466323519627465),(393,118211594543287),(394,1013430327111262322),(395,118211795869846),(396,113644783112542010357768220),(397,72846304000435343800713352),(399,1135030261601239129),(401,127558852731055),(402,21475319861),(404,27649875997),(405,32039965665507388009103370),(406,12175328519691929477130),(408,71032804631086303169601739),(421,14905419600110645796898),(427,70730204155700334916419614),(428,1558296054712582170),(429,69823841746828046554751146),(430,963870386419859479),(435,15503999119),(436,837770146072354931),(437,132504976588878),(438,827016792731173939707174797382),(439,1504246261309063182),(440,102816619552927),(441,1504245711217672206),(442,29319845722925073020043334),(443,32439284260886),(444,1008923974476660796),(452,309515236545868612610791063569),(453,1139544861982818365),(455,9297870661063897899023),(457,1017933926738837618),(458,1026944424327389391),(460,8634062633025789968498),(464,8892344068353730928655),(468,1666400589322141778),(471,1085491219751690447),(473,1139531114798727325),(474,284756435391235138336973930506),(475,19109822912281631034617071769791774734),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(480,118211795902578),(481,120410819158130),(482,120410953375858),(484,117661972979827),(485,69519064483545852848431127),(486,119861130453107),(487,103372013023130145136459846),(491,124259378307186),(493,47833453633558),(495,2028471240184721324206693776793610),(498,50583642456090),(499,1085470326815842477),(502,1080990366620311591),(503,132501755133982),(506,71032472508611137922777203),(507,1017928976990388338),(508,119861331779699),(509,1134993975368638494),(510,1540279456911376406),(511,1540279456911474710),(512,1540278906820018198),(513,1558295504352788506),(514,13651540937845836177511),(524,123314123386405015691821122),(528,481935193277063238),(530,123314123386405014953541657),(531,193520556802128),(533,118761685901495),(538,420),(541,123159866687693),(544,102816619290738),(545,270241818246070289),(546,2914833287466688176150),(547,2080555022),(548,26390359621646),(554,986405979695562867),(561,15100739608),(562,12765709898993713274909),(564,123314123386407213708361757),(566,1080977169930641423),(568,517249969239985325220183163116841744171036),(569,916177787583101432530488442964),(571,118761685852343),(574,8523413684427155759126),(579,1058449279075868826),(580,7600770169993634693134),(581,8389001245),(583,247725469376626702),(584,48),(585,8389550168),(586,9335110950026084720754),(587,986407080079573106),(589,563013731606028348),(590,106394770212927811797917783),(591,1585320401323024457),(592,10551974491763392094230),(593,15503999127),(594,1024059),(595,14832820437),(596,1072142521072692277179434000415),(597,1396179110094872614),(598,270246216292581401),(601,12765628834750780792858),(602,3691397142),(603,21476270250),(604,68915708536074926610923634),(605,47832447205401),(606,1080990919330308294),(607,950360),(608,432),(609,68917073739273562312286415),(614,194620672491619),(615,194621209362531),(616,194621209395299),(617,129208120270962),(618,15705358563),(619,15436898419),(620,15705333875),(623,5821316506247402456388216608251918),(631,131956899332271),(636,522465391034163225),(637,70730241089731879131857010),(638,8523413677836462268531),(640,416),(646,1621353597059530792),(649,16912957596),(650,1135000575055970365),(651,128108541313192),(652,132505043918993),(654,193520556695625),(657,827030392408698227366784393233),(658,1040456873416515791),(671,8671010171516301705330),(672,32947139636544433371283490),(673,1639378441399271468),(674,963870386016690230),(675,1085496717511073962),(677,76473229087284912872612040),(678,1139539913509134509),(679,72544293987523164351414387),(680,247616118444883924500303011850),(681,1135037413930401964),(682,1135039063399170220),(683,131957033410728),(690,131953878859837),(691,109413152407694),(697,1080983767806124125),(698,16443400371),(699,124808731189362),(700,134155586912370),(701,134155586650226),(702,134154512908402),(703,1099002567986659442),(704,124258908258418),(709,1139531115805270173),(713,846853145309220565352855535686),(714,139104664330354),(715,139104664068210),(716,134704470073458),(717,127008761258150),(718,138554908508340),(725,68917073739274662092333259),(728,14093656153),(729,63140865388218089759925032312006836290),(732,76170997645893153972699250),(733,3383599),(734,428),(735,63225878470678),(736,424),(739,32438948806682),(744,1751936541212688394),(745,1017933926738862194),(746,1769950939722170378),(747,1787965338231652362),(748,14315123789751604543522),(749,2312442300355490579888528234397714),(750,1823994135250616330),(751,1842008533760098314),(752,15089887040847405711394),(753,986406529451376754),(754,3449191),(755,1058470170803519662),(756,3514655),(757,3547451),(758,131953543487632),(760,31738066265495212992593954),(763,968374537346556018),(765,3449113),(766,3514649),(767,3547417),(768,128658095661223),(769,1842040973782482978),(770,8412728729038447386839),(771,3383583),(775,837770147750158451),(776,3547423),(777,14499591230488700059682),(778,6510051359),(779,14794739135668052885538),(780,1085496717980950733),(781,3187043),(782,1026938926433222798),(783,3186983),(784,8265105214309727010905),(786,3186987),(788,3350827),(789,2080587798),(790,1040449725315760270),(791,1080990919330029718),(792,100954161428869262558674958),(793,3547439),(794,247603725700719154157431570448),(795,123315045737123898500644930),(796,3186995),(799,3350835),(800,2892087),(802,1504253408134668358),(805,3547447),(806,127008761307319),(807,562999985160183839),(808,8892339564757392293904),(809,9335106446426121814170),(810,12618653933487567560903),(811,1711436585595797564),(812,623991298790492225148673056790),(813,1288077325875011610),(818,3547457),(819,3187015),(820,2109618216107070640650051245113378),(821,1058472919313989746),(822,3285329),(823,3318099),(824,14942313105852063088706),(825,15052993570294320398402),(826,123155503587415),(828,252563344724350999822212415498),(830,14351864159359312584731),(831,1008923976758067258),(832,3383631),(833,2312442312143882537840047045541915),(834,3514703),(835,1053944579131490446),(836,123159664853081),(838,3187027),(840,1040451374918820039),(842,3514715),(843,972895731106496535),(844,3514711),(846,68725987041368),(847,1292583126337929242),(848,100954161410918086504693774),(849,127007553347729),(850,100617260548239),(852,3247018808625449869326),(854,8670983144970466771151),(855,21475319837),(857,481935743771099215),(860,1135031363462160498),(861,71032915325062643820626034),(862,1288072926217846801),(863,11585073225236054728730),(864,1396163716932059167),(865,3247018815222519611406),(867,130305953980587),(870,68915524023598193443070102),(871,1058469622188712090),(872,8338914727845095194738),(873,3481963),(875,117269494288334069109948482),(877,37480722140563735033741346),(878,259998541189180248672323338274),(879,206723823337560),(880,3383667),(881,851274341038809102),(882,3449203),(883,12322861933837510909966),(884,8338910223695510675570),(885,113811735699610),(886,7600878292668978028559),(888,1135031363327901810),(889,9298212975317508284491),(891,1135031365341429874),(892,120410483581133),(893,118761685827751),(895,68727195009084),(897,1085494518957351078),(898,10551974489564368805902),(899,1040450275608510671),(900,8117553796211801309340),(901,1058448728716075162),(902,1288079525166702614),(903,4243215057748501389391),(904,1017933376915914866),(905,5608458770086332391440),(909,127008023134391),(918,29058523153),(922,1080963976328306711),(924,132503634182202),(927,8389091376),(932,1292580927314640918),(933,8043600154838469697559),(940,8080637785668265959539),(943,1630431714076123171),(944,9298240006267967332527),(949,1585335794821423133),(952,1013393482733314071),(954,623994626214584615929455706284),(957,3357555140287445311510),(960,7896134288640320413774),(973,10402127886),(975,522474737889902672),(980,1085496717913841871),(985,123314123386406114666496025),(987,131953878859824),(992,114363102470286),(993,1032495794575179479632694444058),(994,6510280784),(995,517963990832963606),(996,12618090910408166268998),(997,68727194976316),(998,852056),(999,127558852665527),(1000,1396211548909133874),(1001,76170370343981556345069594),(1002,127005405601937),(1006,96218407903247),(1014,109412398888122354550521917),(1018,1008923976758140986),(1026,68727195058258),(1035,517973337956999210),(1045,10133889074),(1049,132506655146159),(1050,131953946189999),(1054,1062978720179241074),(1062,1017933926604423282),(1069,1135031365140103282),(1077,842273746773524594),(1078,1139534964968824946),(1080,385065),(1083,1058473471284658290),(1088,1040433780786192499),(1090,102816686727282),(1091,72544220187049265643176050),(1092,125359158403281),(1093,2892063),(1094,1058466322848489614),(1095,936862535235526815),(1096,563003285641232413),(1097,2629919),(1098,86447051359343370377486383),(1099,23019192408),(1100,1035951069798907993),(1101,1908824),(1102,1288147144863375386),(1103,131956428963929),(1104,12282306713),(1105,3547184),(1106,2351152),(1107,102816283074587),(1108,3449209),(1109,837770147146154099),(1110,7785480252),(1111,247617327665806401165731291165),(1112,8264979067335235330075),(1113,1008925627771396248),(1114,63779392733266),(1115,76171182131349938308202610),(1116,16980508768),(1117,63778184691792),(1118,1288059732078313497),(1119,1134986278787244048),(1120,247725469376651278),(1121,53801811172330366824841242),(1122,3088737),(1123,1026940026482163865),(1124,238047958712342),(1125,481918149437308975),(1126,3088695),(1127,127006881923160),(1128,238050106335263),(1129,3579064711049407315990),(1130,517972787932512298),(1131,26391433527334),(1132,3383611),(1133,8634058125027915120782),(1134,9298176929482153582706),(1135,4612122917624860860447),(1136,7785349168),(1137,3481959),(1138,463901001410535438),(1139,1058466873409683663),(1140,463901001343385614),(1141,990912328974811250),(1142,30239791300630),(1144,8412692695292820635790),(1145,3948013091778682150929),(1146,1026937277300465809),(1147,68725987016733),(1148,1058448728514674830),(1149,16174760092),(1150,131951864815675),(1151,1080965627676819609),(1152,846779546565165170),(1153,129208187412594),(1154,16980066362),(1155,108205613165563492789141574),(1156,129207784546474),(1157,1288079525166702606),(1158,120411020517490),(1159,119861197004915),(1160,11142315338119512449038),(1162,127558852591791),(1163,1013423728900579470),(1164,8670987648019868377263),(1165,968374535870169230),(1166,50032745373715),(1167,1099002568590942322),(1168,12765709902292852490266),(1169,1058455326389821582),(1170,1026938926433427615),(1171,1771099123350428139534),(1172,264949393987766175309473579026),(1173,2629947),(1174,68723436568618),(1175,1080990919330029743),(1176,132506184548448),(1177,1135020366264647741),(1178,4612203985717024194620),(1179,3514721),(1180,138554572185715),(1181,3481935),(1182,3449143),(1183,3579082724898160984081),(1184,4612208489316584226864),(1185,2312442312143882537840047045541906),(1186,100617059385495),(1187,3416379),(1188,9297969755651815940211),(1189,8412728729038447321295),(1190,1040449725382910154),(1191,53332421484570),(1192,1139531116141191322),(1193,3481903),(1194,927828394320977935),(1195,25233883237),(1196,109413957820530),(1197,8265082711149895884847),(1198,963857188186169374),(1199,63779392602162),(1200,3383607),(1201,563013179299782678),(1202,8412701700842472407194),(1203,1099002566443196530),(1204,188022327369750),(1205,3449175),(1206,2810143),(1207,3247018808627060531226),(1208,3383639),(1209,8375664079363223412878),(1210,391843407506694170),(1211,25840603807761),(1212,1139534962686836850),(1213,12987435652987310841948),(1214,1040432131183337622),(1215,1139536064883155144),(1216,1008923976489705526),(1217,2892119),(1218,3416445),(1219,932341891634380959),(1220,963869287847886934),(1221,14315123807345938333762),(1222,1135006073687965820),(1223,1040455773166624934),(1224,986406529787338927),(1225,15369388146),(1226,3959816221),(1227,76170591758937148277653564),(1228,986391133402873998),(1229,12322888959833724805134),(1230,10552519497145680912406),(1231,932341340804694166),(1232,1085491219147604166),(1233,8338770595064497520754),(1234,8670816494190054449266),(1235,8412701704137785655410),(1236,1040449723973427314),(1237,3416411),(1238,118208171557006),(1239,1139534963089514610),(1240,1085494517078286505),(1241,1040432130981970062),(1242,8486484121853924925523),(1243,1139534962821079154),(1244,129666149554696945015160984),(1245,86446239720610822038478870),(1246,68725986779167),(1248,8412701699742960402574),(1249,8633787858466026315806),(1250,16913399867),(1251,8634112177563386011744),(1252,8634058125027579388063),(1253,1099007517198532722),(1254,193520556802136),(1255,72543814295617704243101838),(1256,16980033590),(1257,1135030266030686301),(1258,43433863667734),(1259,1080987070167130256),(1260,206716575572056),(1261,127007553347726),(1262,8486511180284925698087),(1263,21475221521),(1264,175938773844027),(1265,68727262117948),(1266,193520556802135),(1267,3039543),(1268,118211393175694),(1269,8523422700980246069390),(1270,109411771653782901061181479),(1271,1058472916629209118),(1272,102816753819802),(1273,32989308665882),(1274,12617969311018801094687),(1275,1053945129088696474),(1276,1008892086827352125),(1277,15532671977602480005158),(1278,58830449360938),(1279,16979836958),(1280,8892123345789213483069),(1281,206715904262229),(1282,206715971444761),(1283,896318592710262899),(1284,3416435),(1285,1396172513025007638),(1286,11142315338119445266446),(1287,1135030261869445181),(1288,1666400589322010674),(1289,1040432681274695830),(1290,1058470171944542378),(1291,968388282987135121),(1292,6510313552),(1293,32989308600346),(1294,1008893737973841936),(1295,106394770266998495654314081),(1296,1080966175754780699),(1297,990912328639144095),(1298,1085492868750647503),(1299,1666447868322136114),(1300,1085496717980688557),(1301,1062978719844098255),(1302,13208332681418425950255),(1303,1058466322848465038),(1304,391843407506694158),(1305,385041),(1306,50031738740758),(1307,1288072927291629590),(1308,1139543212648317098),(1309,1441238752647159838),(1310,66196141802114400809312278),(1311,2089335797133173826439968242941962),(1312,1058448728581857422),(1313,347),(1314,48384350666774),(1315,837770147146227827),(1316,9335079442422691348680),(1317,1396179110363324454),(1318,8855477611153751400598),(1319,8412692696942356586638),(1320,103915594293390),(1321,3416427),(1322,3691397158),(1323,19949416053143706691321866),(1324,3579064711052628934726),(1325,11812593834),(1326,986391134678106271),(1327,102816149790893),(1328,15100788766),(1329,118211460325521),(1330,1135020363647705166),(1331,1058466323049865370),(1332,25234841688),(1333,131951059410991),(1334,131953073455153),(1335,123708951281806),(1336,3652689537967054798858),(1337,972895730905194646),(1338,31738066224962816346259490),(1339,1058469622188753101),(1340,14430126247),(1341,8412710711340798935190),(1342,114363102478503),(1343,1044962121573064870),(1344,118761685573782),(1345,118211594494102),(1346,120410617782426),(1347,111834936554358917139685426),(1348,1026944424662982860),(1349,118211594543254),(1350,128104850071694),(1351,981902930159517811),(1352,64683139808148346313629711),(1353,12416557208),(1354,842273747041992818),(1355,1288072926217814033),(1356,1026944424931451080),(1357,206715971362841),(1358,8634062632476034154611),(1359,14831853656),(1360,1058473471284396146),(1361,842273197286178931),(1362,3579064710499651502097),(1363,842273747243212914),(1364,3579082731499056414746),(1365,1288055334031769617),(1366,837770147750133875),(1367,968391028141899890),(1368,1139539913039519898),(1369,8338910223695779127410),(1370,1139513522008613021),(1371,4766930823712604552256693688451186),(1372,128107534688406),(1373,1058466322915647686),(1374,120410952818802),(1375,6715263390866586460175),(1376,413),(1377,127007620407462),(1378,1711436585663037499),(1379,193520556761168),(1380,8523382168583667310797),(1381,4243233067197262110767),(1382,123159866613912),(1383,1012721393541574235948121702410),(1384,563003285842837578),(1385,119309226369078),(1387,554660008236435892330417995916),(1388,21475860509),(1389,986391685037965471),(1390,15089999657227509891106),(1391,104576326557677773400432651),(1392,1135033560404377661),(1393,19109680920556404770813436538367787039),(1394,68916704768358342830153928),(1395,1040449725517127830),(1396,1526756559844163594),(1397,123709756661965),(1398,1139539913509396685),(1399,936862535235395729),(1400,626466576767674251924039385202),(1401,1008893737436971032),(1402,1585320401255915597),(1403,2515308503280075497729613917339700),(1404,127008023134358),(1405,122408351372412926619615298),(1406,1288061931101593614),(1407,134154512384051),(1408,102816753819818),(1409,123615100178952994213257226),(1410,68916852234211894783967389),(1411,226505905602640),(1412,3579064711049407315982),(1413,8670960626972464095346),(1414,1134993428028817424),(1415,170976138706966),(1416,101716571013289),(1417,409870999954382877),(1419,15571149026),(1420,1053956124741918895),(1421,100617193595030),(1422,287),(1423,8338941751643963318386),(1425,1450044),(1426,481917599077490714),(1427,1548336),(1428,13960339658),(1429,118211594543306),(1430,14497276114),(1431,1139531114798792861),(1433,94904624852840169098043423),(1435,123154966773807),(1436,4612212995665527406632),(1438,8486322008206566809616),(1439,1292580925502439455),(1440,31133049957884130555584529),(1441,129206576603341),(1442,8670996659067816632462),(1443,68725986951197),(1444,1058466873409683661),(1445,121510666354899),(1447,76171182131347190535807180),(1448,132503365976118),(1449,1445703864736694294),(1450,837765749569536142),(1451,1053962173465280654),(1452,12618009843415447429145),(1453,1013428126947156118),(1455,8707921672962785788108),(1456,409871001766641678),(1457,101167352111254),(1458,113811266068649),(1459,1040455772025577647),(1460,517964540790104090),(1461,15100985398),(1462,120402764980251),(1463,1288114711418036255),(1464,15827824379233628250182),(1465,125904752975896),(1466,12765664862997775466522),(1467,131956496080912),(1468,1080967276608700474),(1469,1080966172868272179),(1472,1747464832456163372),(1473,1085494518957662409),(1474,127008090284182),(1475,1044962121573015718),(1477,2621617),(1478,2908499),(1480,127008090284185),(1481,42041460300847410784164054476481880078),(1482,3357676757270472679438),(1483,1288055334031802385),(1487,118761684885527),(1488,120960977158219),(1490,1441275038544396384),(1491,1026942225773822109),(1492,127008090284191),(1493,63228495937586),(1494,109412398888122354550677578),(1495,12214599734),(1498,12483264570),(1499,7600878300365559554063),(1500,127008090284215),(1502,21475860539),(1503,96217939001497),(1505,119305401016411),(1506,842269349196808334),(1507,13208337187768711700553),(1508,1540278906819698713),(1509,130306826453197),(1510,343),(1511,63778184724567),(1512,986391685037899935),(1513,21475860533),(1514,1085463728604979342),(1516,117570471175457090184601610),(1517,1044962122311327951),(1518,1058466323519676623),(1520,1080987069696835665),(1521,14020088509750865256508),(1523,1103511116020621519),(1524,1012721393541574235948121825294),(1525,8412701696994047139994),(1526,163425616602537183590800834570),(1527,1040445877025063113),(1528,9335115471769533120691),(1529,129207314809039),(1530,1139513522008703133),(1531,1135026963334570077),(1532,47834259308566),(1533,311),(1534,1612345298024587305),(1535,1288077325875011598),(1536,113810125045910),(1538,1080983769818849307),(1539,1085496716705767622),(1541,10551947485560669921311),(1542,47832447049754),(1543,1630397080533745738),(1546,127007486197935),(1547,1049465171444301974),(1548,15101018170),(1549,12483035194),(1551,1040450275608232111),(1553,846820507706706249576388157522),(1554,43433863667738),(1555,1053962723422486682),(1557,118209782366383),(1559,31738066224962816346284066),(1560,10551947467966604615705),(1561,118210855952538),(1564,1010265462141132823407404638274),(1565,8634112154473641828406),(1566,1139513522210095274),(1567,127007485984943),(1569,96768768680081),(1570,11812593815),(1571,96768768688143),(1572,6510313560),(1573,1540347076943732806),(1574,990912328639144093),(1575,131957033476264),(1576,335),(1577,13355929156955920621615),(1578,9298140884736309698590),(1579,53332220174353),(1580,170436316160055),(1581,28723388447),(1582,14430126223),(1585,120406858768467),(1587,9298086833846011830353),(1588,7600761199081552486428),(1589,96768767614991),(1590,175937632559150),(1591,9298194954321929101383),(1592,12349530255),(1593,1080990919329906854),(1597,213862125977699),(1598,13355924648408021327914),(1604,124806650757288),(1605,8412557571359201657000),(1610,1139531115805499549),(1612,1085463728873529489),(1613,8412557571909225906343),(1614,127558852731046),(1615,120410617364555),(1616,1040432681274720431),(1618,1585335794821455960),(1619,157240564899862),(1620,1396179110363324438),(1621,8375664084311025746090),(1622,32947139713105627036581922),(1623,1053959970750283865),(1624,927840490828922958),(1625,8486430115490425069607),(1626,927827290380279867),(1627,8265123242997524987979),(1628,2312442300355490579888528234397719),(1629,2312442301262406305528384630046738),(1630,68725987041360),(1631,131956429471833),(1632,1035926881885814886),(1634,1396163716931960863),(1635,117277610981831136350953506),(1636,127008761307311),(1638,8265069173412978876431),(1639,7018293144695921571928420030791706),(1640,463919145969901590),(1641,176478126571607),(1642,96768768680078),(1643,11289920815357093109783),(1644,86446460955412531392208922),(1645,517946396431958042),(1648,67133518563449852033142546417290903586),(1649,122406174417886809864421391),(1651,113811735838895),(1652,199027308986435),(1654,111829881547431942942285874),(1657,10551947481162623344671),(1660,9298140897930449190966),(1661,34456821090472030252523530),(1665,122105197404644304371384354),(1666,50031738740750),(1668,113811266068646),(1669,96725502816238651771805737),(1671,21475172369),(1672,108202661326189092844003375),(1673,14955417426364607916704153666395979791),(1675,247724369865023502),(1676,113811198918822),(1678,12322780866295170981919),(1679,8043708243432174264408),(1680,842273747780182166),(1681,842269349196734606),(1682,8855477611151603654824),(1685,1085492866602901649),(1686,9298140877039728304144),(1687,1085492866602901679),(1688,25233760344),(1689,8043744286519219970071),(1690,175938773844124),(1691,2535548817784198423396314847182882),(1693,8043618185727237677083),(1694,206715166138455),(1696,13208332681419566997542),(1697,539769061058762446553242501160),(1698,596756014607177867081553363110),(1699,1026919682966642856),(1700,108203104088588605979025455),(1701,1080992565912002603),(1702,86447494243346119557873678),(1703,7600896314764337471503),(1704,8080367511959618904086),(1705,131953476337832),(1706,1080990368231252039),(1707,927825092632322126),(1709,1134990677303369817),(1710,837753100084912186),(1711,1135030265761988697),(1712,9298086840441269624910),(1714,9298140900131283918875),(1715,9298122869241979609168),(1717,1080987070233772121),(1718,8670987648569691291822),(1721,9298212957725321977899),(1722,131953073455164),(1724,8523422707028097401039),(1725,1080990919330291919),(1727,1040450275608486038),(1728,8265109735504090431638),(1729,1035915336006549520),(1730,9298086840444423774296),(1731,1080977171944816662),(1732,9298167939323516878878),(1733,9298167939323516395550),(1734,8855328947281171587153),(1735,13873086573691184054388),(1736,9298212923639857995875),(1737,1008892088639234076),(1738,11584825526706189361181),(1740,16107307055),(1741,175938773844154),(1742,702640715096104976),(1744,12684369951),(1746,1139531116342124698),(1747,131951932612632),(1748,92487031332919954129707026),(1749,203417369329699),(1751,177),(1752,1062978719843836079),(1753,8892357580805170086086),(1755,856725236946700783730016108570),(1756,109412029908202684592807978),(1757,37782879903088132489469969),(1758,71032804604059206840533146),(1760,8043708259925788049435),(1763,113813212414094),(1764,53332488609809),(1765,9298140911124588765262),(1766,1080977163420950543),(1767,1080977170870165519),(1768,138550948626493),(1769,76170370123287036018008080),(1771,12618036865563303231567),(1772,7342541796896791240926692544692264),(1773,846820506821127387566534443087),(1775,7600878292671192621082),(1776,32438747373585),(1777,481918149437284378),(1778,238060374720559),(1779,711652309981650974),(1781,1630361895557537869),(1783,8634112156672665083962),(1784,6510272592),(1785,1053962173465026702),(1786,8634058125026035843231),(1787,8670996655769617293516),(1788,16617236411973846406574652797659201545),(1789,1932087675817869326),(1790,14905446625006609326090),(1792,12765556771658043711519),(1794,11745411214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac2e484a50fdd 0xbb617684c58fae 0x1b2380c58315fd 0x1d0407f81030042) (w 0xd3c4d388c7010a 0x1f643d087e30896 0x1ac42ff86110cca 0x1f9430287e1139a)) (q (w 0x1e0c1768457082e 0x2f543dd434f802e 0x2af453c871d176e 0x3cc05e893f0202) (w 0x1fac00b8783069e 0x1ac430883c50fb6 0x1f9430287e1139a 0x3ce1768457082e))) (q (q (w 0x1f944448abd0461 0x3ce48680f305da 0x11c2c9896d0201 0x262c01885df0d1a) (w 0x2d42118c0930ce6 0xb3c1a2823108ce 0x1e843f189e50a3a 0x3cc0a3843f0fb2)) (q (w 0x1684283890285db 0x9cc1d389cb0b06 0x1a9c35589711152 0x3cc0a3898105da) (w 0xe0c11842ed895e 0x1f8c4c08df10a3a 0x51c21f87d90f42 0x16f449b84af01e6)))) (q (q (q (w 0x27941e98dd68463 0x3cc0a389810462 0x16f449b8699095e 0x1f5c3f582ed0fce) (w 0xf0c1fb4231975e 0x1fac30c850f05a6 0xb743f384d310ee 0x51c3f2823105aa)) (q (w 0xf7445a423181e6 0xc0c5e342ed8756 0xb861d882e0869f 0x5021d5c1190e39) (w 0x124c427444b951a 0x1d6a3ddc08f0f8e 0x260c16747bd8926 0x1e063c0881e90fb))) (q (q (w 0x12d2389c7130e51 0xec45ac48ef8e6a 0x1640b08e049227 0x334c158493f80d6) (w 0x260e28585a292db 0x21a24dfc11104dd 0x138c5154ad58b9a 0x2dcc3c94a2b89ce)) (q (w 0x2fec12686c1011e 0x214c31088f70ee6 0x26244c9820515aa 0x4e409f813d123e) (w 0x138c27489670fca 0x11442d88a9e89d3 0x132c432853304fa 0x1b94508856d074e))))) (q (q (q (q (w 0x214c27384e3086a 0x4fc4a4898d15aa 0x16c61028139027a 0x16c4430816309fd) (w 0x263427484e509c6 0x16c609f813d0272 0x1d440528a8104b9 0x124c20b8621085a)) (q (w 0x214c09e8139027e 0x263427485b115aa 0x16c609f813d0272 0x78453a8a01102d) (w 0x2f4c248817f053a 0x10a42d184b70562 0x2b0424988a90cba 0x2b5442987af086a))) (q (q (w 0x138c6d8886509d2 0x2634274894909ce 0x1d4609e8139027e 0x5dc18e836d1045) (w 0x219429981b51456 0x21420982d5044a 0x24ec20b8621049e 0x1704249814b127a)) (q (w 0x1ac58b8cc1086a 0x139c27284e30ea2 0x13a42d887e515aa 0x4fc09e8139131a) (w 0x2b5450c885282ef 0x13946d785630702 0x214c0bb884508ba 0x4f409c898d15aa)))) (q (q (q (w 0x1ff20bbc4e7027e 0x4e44c68177094a 0x4e62e4813f027a 0x2a3a09ec0ad1559) (w 0x4e4434413f815a 0x5de18e8ad08273 0xffa0dac0a11bcd 0x2140da836d979a)) (q (w 0xdb20dac78b074e 0x225c1ff44e3883a 0x101e203842a89cb 0x34434f41b5836a) (w 0xe7434444e78e1a 0x10d44b583ff1522 0x28bc58c806b088e 0xc0048255028e))) (q (q (w 0x101c0da83a7010a 0x245c34444e98142 0x25ac2f483ff1376 0x1ac0a384350b7a) (w 0x16c653781248a67 0x3e415a868916a5 0x5440a086e90a5e 0x25145aa81e10b62)) (q (w 0x51c29981dd1632 0xe9c04280030012 0x13a41e6800f036a 0x3e60508139080e) (w 0x136456183c305a5 0x141451782551b8e 0x2fe20a8c1390012 0x2140a382d5074e)))))) (q (q (q (q (q (w 0x267207cc0f90816 0x131c12a41b58236 0x1a6465f83fe880f 0xf0c51281470b7a) (w 0x101c12a83a7010a 0x17244eb44e98272 0x9542b08c448a67 0x357c3f688b48b63)) (q (w 0x294c12183ff0996 0x16f428086a70d32 0xf24299819d1582 0x51c1d3808509d2) (w 0xdfc18e82550702 0xf2620380090022 0x215c20e887d07fd 0xe9c04283c909d3))) (q (q (w 0x240088a2f028e 0xf2612a8381080e 0x15c41088aa30cfd 0x90c46a84cb02fe) (w 0x1b941ff898109d2 0x16f421a86a70d32 0xf2447a83c31582 0x28bc0a383a7010a)) (q (w 0xc7412a8381080e 0x24008837f089a 0x3c0a8813901f2 0x2040da41518022) (w 0x2cf412741b5810a 0x6d40358aab0e3a 0x16f426085e90c96 0xcec007866b0f32)))) (q (q (q (w 0x44004837f059a 0x2bc0a883cd078e 0x9520dac08501f2 0xb3416481b5074a) (w 0x109a0dac151078e 0x1a9c121c7291a5a 0xe042238ac1007e 0x2142d8806b04aa)) (q (w 0x5440da85c90b9a 0x1e740bb837e8677 0x172419d878f0f1a 0x441d381b50b9a) (w 0x138a0a8c1510012 0x21641d38147010a 0x2bc0a8811f0a32 0x3e605180af81f2))) (q (q (w 0x4920a8c9770e6d 0x1f120bbc0af0146 0xe041cf8859113e 0x5dc05780f914c6) (w 0x4e4261837c81f3 0x102c0048a6e82ef 0x29c057c0f9015e 0x20c093801881f3)) (q (w 0x185c30985f50bde 0x8cc18483e100de 0x2cc126816b034e 0x192c15a82b1016a) (w 0x139434d86650bfe 0x21433a83ff09f2 0x1d3442887ad074e 0x6620380f90fc2))))) (q (q (q (q (w 0x2bc00c80a9028d 0xffc1c0887c8033 0x2140a3868904aa 0x2bc0548407074e) (w 0x66057809b0032 0x4e4204843311e1 0x169c2c28d5e815f 0x33e43f040f98b46)) (q (w 0xb4a093c7bd0f76 0x4e446341b58272 0xcee09c897e85a7 0x2a221cac1390729) (w 0x4e457243a58272 0xf3609c88f08793 0x502203c1390b71 0x4e444441418272))) (q (q (w 0x130e09c8ba68813 0x1872271c139110d 0x4e404f44e58272 0x13a609c8924813f) (w 0x259227cc13913d5 0x4e44e045198272 0x16c609c8a488a67 0x293a100c1390401)) (q (w 0x4e44a545b98272 0x184e09c8a248bdf 0x326a30bc1391915 0x4e453d461d8272) (w 0x19fe09c89a68c43 0x36ca34fc13917d5 0x4e46de46e98272 0x16ae09c85aa8ea3)))) (q (q (q (w 0x12e2198c1390661 0x4e469544b98272 0x41609c81048ee7 0x2e4a3c9c1391531) (w 0x4e458247af8272 0x1f9609c8d468f77 0x152a3f6c13911e9 0x4e46a2454b8272)) (q (w 0x208e09c8d788ffb 0x34ba422c1391689 0x4e410a48538272 0x14fe09c853e842b) (w 0x1b32292c1390a49 0x4e407a46cd8272 0x218609c8ab681eb 0x1aea432c1391bed))) (q (q (w 0x4e401946bb8272 0x21a609c8af08067 0x112a302c1390c09 0x23c12741398272) (w 0x1ec57483bc8897 0xb746688bf907a2 0x21f6223862b0042 0xd140598df90169)) (q (w 0x22266288d1c910f 0x231e15d82bd0751 0x23c615d82bd1009 0xae4035818713f9) (w 0x35fa47ac7f1057a 0xdca383c7070032 0x27f4342817f188e 0xaf415c82b70b7a))))))) (q (q (q (q (q (q (w 0x71424849179b5e 0x27f43428373123f 0xaf415c82b70b7a 0x245e404891700d6) (w 0x50c53f81c91015 0x130434c864b0496 0x249615d82b70b7a 0x168a4a2c853187d)) (q (w 0x70c28382af0b5a 0x203c1258ce9124a 0x1974377864b14a6 0x130428089fd0b9a) (w 0x146c15e82b91582 0x202a157c06b122e 0x251415749258e0e 0x81411085c91032))) (q (q (w 0x368440742af922e 0x5fc3c385cd04fe 0x251615c82bd13fa 0x20344a4cad1101d) (w 0x29744a5c5cd1032 0x27f40bf89450b92 0xabc15d82bd0572 0x30fc2b089da855f)) (q (w 0x1074492456180ba 0x1b8437785a5082e 0x203c40c8585118e 0xabc48b85cd0b92) (w 0x146c0b08686855f 0x245c15788f500be 0x196c13482b08d0f 0x1994308864b0d82)))) (q (q (q (w 0x1e1c04b89690d36 0x9a615787f10d0e 0x2b2401c8b951019 0xae416983911b8e) (w 0xe4638382f10576 0x182c53a88a90b4d 0x1c14390820703d2 0xe402b88c11a2e)) (q (w 0x23d427582bf0f4a 0xe443a28707082e 0xabc3f882691016 0xe7c0924207922e) (w 0xbc4407820706fa 0x9a4405839101f6 0x49648b82af0fe2 0x203409285ab1341))) (q (q (w 0xe443a2808b09ce 0xabc3f882bb0572 0x9a4405870705e2 0x13a43c34125922e) (w 0x23d4134880b024a 0x1ba2092c917055e 0xae4700420797ba 0x186435d42698576)) (q (w 0xadc44442af89a6 0xbc410342bf8572 0xaa103c3350e0e 0xafc404402b88ba) (w 0x2a8462c857a8723 0x34f42d285070b06 0x1a6c4b8864b0dde 0x1734407841d04e6))))) (q (q (q (q (w 0x204c26982bb056e 0x252a273c80b024a 0xae427382af0b92 0x49609288130576) (w 0x4942e488051031 0x2032092c2bb057a 0xae420b8ad1121a 0x20642e6880f0576)) (q (w 0xe1c39044e78b92 0x8e42b183750ee6 0x216c29785291012 0xc3c2f18a670616) (w 0x36c22b84c308fe 0xf1415c82b7189a 0xc2c25287f08617 0xaec15c8ad1101a))) (q (q (w 0x139c40c88f70ece 0xc2e2e485cd101e 0x20341bac3c50ded 0xae418584d515a2) (w 0x20642e6880f0576 0x2f3413944e78b92 0x23c4273880b083a 0x17342e4880f1032)) (q (w 0x49609282bb056e 0x2052134ca4304d1 0xadc0e44125824a 0xf5c41141c98576) (w 0xf321ebc4d30e0e 0x1392273c05d05e6 0x173440a44e980ba 0xc2e18588148b57)))) (q (q (q (w 0xd4c390877300d1 0x174c5528007069a 0x105c20a88090672 0x2434056831309aa) (w 0x4943ec8abd0e36 0x20543c385ab101e 0xf1422880bd11d6 0x120c06f40078616)) (q (w 0x2b433f886b0c42 0xf1409287d914f2 0x172440c4007800e 0x105c3b388f700d3) (w 0x2ac33f849701b2 0x203c09287d9000e 0x6c2003c8150b56 0x2f340e4430b81ba))) (q (q (w 0x16ac40780071016 0x7260fa81dc800f 0x172440c85cd1291 0x1c40682bb0572) (w 0xce665588dc800f 0x67a003c0071029 0x1c841c38a59082e 0xae415b891b021e)) (q (w 0x104a1a6c1250fb2 0x22ac53c801307f2 0x1c06c80d70c43 0x1a1e09287d90156) (w 0x28cc3df434d869a 0x246c1a6880900be 0x1f64343810f0e42 0x105c015434d824a)))))) (q (q (q (q (q (w 0x1a6420f82728057 0xadc08685bd0e8a 0x203c1a6880b0576 0xaec15e8baa869b) (w 0x1aee1028687800e 0x67414f80691029 0x3652034c34d0ece 0x1794483434d851e)) (q (w 0x1a1e3438435040a 0xadc5fc80ad1015 0x4943ec82bb8576 0x204434386f7810a) (w 0x4943ec82bd056e 0x1a41348786857b 0x1c841cf881484d3 0x1e1c01c803f0176))) (q (q (w 0x1ba440a468780d2 0x114c34f847f05ce 0x2bf40808767017a 0x1e1c62d85e90d0e) (w 0xcd415e880f00d2 0x9a63f88269101a 0xb9e19983c908a1 0x1a43c382690721)) (q (w 0x1a415f878684d3 0x1f3c1038228857f 0x20240018bb902c6 0x1c09287d9057e) (w 0x1a15fc269057a 0x12c5b043c9951e 0x1a43c382b9056e 0x1f6215bc2bf101a)))) (q (q (q (w 0x20241e481250006 0x1bdc13482bf056e 0x49432687d884d3 0x1c13484d9057a) (w 0x1e03487870722 0x1c1c53f841714d1 0x1f74081406982be 0x9a63328611056a)) (q (w 0x1c3df86bb12f9 0x1e09287d9057a 0x1f6400380850575 0x10c41e64007824a) (w 0x2532092c2f10e0e 0x16ac00342b78662 0xb241e38406800f 0x173425e84e30df6))) (q (q (w 0xae62e5866b09a6 0x155409a801318e5 0x20f42e682bb89a6 0x172c26982b91212) (w 0xae43488406857b 0xbd45af42bf8b96 0xae426982bf059a 0xb342e688b68573)) (q (w 0xaf415c852d0b96 0x33c08042b9857e 0x1c58142bd808e 0x5560aa81c8857f) (w 0x2a3409c82a30971 0xfac24685c48273 0x3c607889008393 0xb2607f88930561))))) (q (q (q (q (w 0x200a166c8a50201 0x7841664331906a 0x65c47c81d70072 0x61413f439182be) (w 0x16942c48a74830b 0x47c42e43c78b4e 0xcd40c08bf28793 0x7942f04181969e)) (q (w 0xccc0da43cd83c6 0x58c18683bf0d3e 0x1142186cbb90e36 0x26b21f5c3bf094e) (w 0x134085440781ba 0xdbc3408b06809b 0x37e06f84528863 0x76c5e282390281))) (q (q (w 0x16c272447f832e 0x129e19a85e2891b 0x3602271c39f14c5 0x33121f4c40f07d2) (w 0x23bc3f5452d8c96 0x116c22c8af68aab 0x79436d4459800e 0x8b42f045ab8356)) (q (w 0x12d40ce887103c6 0x178e00384910f66 0xf144868a770749 0x105c44d88768d03) (w 0x212a343cb8505ee 0x105222fcc4908be 0x2e1417b84bd0aee 0x1c02485d08d23)))) (q (q (q (w 0x5fc1338b788d77 0x1c435d81cf04cf 0x12441028075045a 0x1fac1f6824f0496) (w 0x24f441488670f6a 0xa242e08953086a 0xa2413346bb833a 0x15cc42c4267840a)) (q (w 0x2664425811706b2 0x94010810f0aca 0x15413388e90ba2 0x14044d581ff10ea) (w 0xfb4127808500ea 0x24f4072822d00e2 0x1244433819d086a 0x1c3da87eb0382))) (q (q (w 0x73c013810080ab 0x1543cc8bd919c6 0x1d411680710696 0x254c2f480e5049e) (w 0x16f40ce8491127a 0x7041f684350b82 0x1c3f587b510ce 0x51c02884f880ab)) (q (w 0x1fac2238bff010a 0x1762072c5bd0bd2 0x93c1258bd9045a 0x79407281c7008a) (w 0x124449e81e314d6 0x1ed44338435033a 0x39600380550fd6 0x51c0ffc08509f1)))))))) (q (q (q (q (q (q (q (w 0x12440e3852c84cf 0x14b604b84470982 0x19e237bc11d0e65 0x2fe420d80210196) (w 0xec43e384470c56 0xbec2d0441b800e 0x15f217dc50909e2 0x165c4e54509874e)) (q (w 0x43424e40338066 0xdcc03282b48b2f 0x170449d83270842 0x1ec2032c4c10cca) (w 0x1086094812f1a82 0x359c6c283870e25 0xaf45ec86d68cf3 0x1f1462485e9070a))) (q (q (w 0x932389c0070b7a 0x185c61e4721961e 0x2ae45c347458282 0x1dce17b866a8ecf) (w 0x1dca3c3c5731399 0x18b23b9c687001e 0x2254414462d91b6 0x348c65381388f4b)) (q (w 0x1de428187a500d6 0xbdc54b8c310e66 0x1e643ab89a90fd6 0x3c3168b1d1052) (w 0x21400480a30152 0x3e3b982f71096 0x27f42b9817f17e9 0xc9c01588830d66)))) (q (q (q (w 0x1b4c5d6402b9096 0x220c25f85c10d66 0x132401588590b96 0x212c1938691097a) (w 0x2e1420b877310f6 0xbdc0078415074e 0x1ac07287988057 0x20a427c805d00b6)) (q (w 0x3e4d4800f0056 0x2bf2015c5650339 0x1edc50d85e9038a 0x1de440187990b7a) (w 0x1b2c28641398aca 0x29141b287c48f4b 0x2342238d6b06cb 0x1ede42c883b0eae))) (q (q (w 0x10023dfc08b0f31 0x2752200c2250492 0x132c43d47d9810a 0x21646b587868fbb) (w 0x1fc64bc82628f0f 0x1aa402c14b0895 0x84439048099466 0x1162405c803180a)) (q (w 0x16944e68ca5045e 0x181c17c88a90d4e 0x25bc46989750c16 0x219c406c0970cb6) (w 0xc0c22c480f8fd6 0x169c4e68ca5045e 0x181c45486a70b4a 0x3fc46987210c16))))) (q (q (q (q (w 0x2046003892888b3 0x22ebc0070bad 0x1c2ee4001800e 0x177e00385de8bbb) (w 0xb5a409c007159d 0x1c16242d7800e 0x19c60038670858b 0x19ca40ac0071315)) (q (w 0x1c2e84673800e 0x175600385d48ba3 0xc211ac0070469 0x1c52b4031800e) (w 0x208e0038a3e9033 0x7e236ec0070db9 0x1c57d41f9800e 0x18de0038636907b))) (q (q (w 0x2f62444c00719c5 0x1c33e4893800e 0x11a600384688cfb 0x16ca06ac00701a9) (w 0x1c67d45b3800e 0x226e0038be8912b 0x34a45bc0071a25 0x1c21240d3800e)) (q (w 0xf7e00383de884b 0x1062036c00700d9 0x1c4574419800e 0x231e0038c38915f) (w 0x1eca1dbc007076d 0x1c5f647b3800e 0x19a6003866891b7 0xe22106c0070419)))) (q (q (q (w 0x1c69b4389800e 0x1b5e00386d691df 0x2b8a238c00708e1 0x1c43e48f1800e) (w 0x1e003888690fb 0x1302443ccd7049d 0x1fac03583ed1192 0x3c60788a949193)) (q (w 0x1b4382802101fd 0x1ac433286110bfe 0x115c3f58757139a 0x114404280ad0146) (w 0xf143da88670cfe 0x2732382c90d082e 0x17ec35380b301d2 0x12b445e860b0c0e))) (q (q (w 0x2b412e40e98116 0x174c6a944ad8446 0x135403581ef03e6 0xd4c1998dcf15ae) (w 0x21a42d887330f5e 0xbdc4418aa50902 0x105447b882905aa 0x7ec05182d31516)) (q (w 0x36c3bc80e90eae 0x216407d8705017a 0x1fac4868417157a 0x3a61e28a79095a) (w 0x2af407484070f31 0x1144302890c81d3 0xd4e1e280e903df 0x2141a980bd0c55)))))) (q (q (q (q (q (w 0xd4c054879886a7 0xbdc34084d486a7 0xd4c24b8415163e 0x1efa074c3c501d2) (w 0x8143e8824d02a6 0x160c4b3857b0fd6 0x135421a84bf127a 0x1b721a9c875082e)) (q (w 0x6742c8858f053a 0x172c44187cd097e 0x105c3da868710ea 0xd4a19ec3a5067a) (w 0x10dc3ab80e9001e 0x7840ee433d867a 0x4c35d849100d6 0x3c0cf895905e6))) (q (q (w 0xcf41a9c41301d2 0x101e6e7806a867b 0x32c48e83630201 0x43c3cc82bd0ba2) (w 0xe143bc85e90dae 0x117c2de8c4917c2 0x105c3da88670f8a 0x2164074884b06a6)) (q (w 0x1aa19ec829067a 0x139c035445f81ca 0xa9c007831700aa 0x3a41a9833d06be) (w 0x23240408b5680ab 0x3a40088009001e 0xd7c1538055010a 0x12fc38084b4867b)))) (q (q (q (w 0x3fc453819c86a7 0x15404284b5040a 0x16f42f481530f32 0x3c46444818fd6) (w 0x120402a808501d2 0x20d40558d86801f 0x154042833d001e 0x15607d80c6801f)) (q (w 0x1c52063cb1d15f9 0x28cc38f40e99466 0x1d72063c0e9018e 0x31c38b87851bc2) (w 0x9ac0e540c780d6 0x18cc08080e98566 0x16f426085e90cca 0x1ca4221878e84d7))) (q (q (w 0x25c3a4865a8567 0x110e1c08a18867b 0x1e72240c097088d 0x12b63c7875d168e) (w 0xb3a273c21304a1 0x69c53a457b98ce 0x12441c282330b1f 0x37c425f87cd0c2a)) (q (w 0x17ee41f87b90ba7 0x2052340c3c508a1 0x93450182130ba2 0x147c0d288188e03) (w 0x10c20d2c32718fa 0x10c0e544318086 0x2f4612404383ce 0x201c15387d90362))))) (q (q (q (q (w 0x65c382c06b0a3f 0xa9a3a4c8071602 0xe4520806b0096 0xac432e86070202) (w 0x26344d28289036e 0x2f4435816f0e92 0x6723a4c8070362 0x1efe4d287af8512)) (q (w 0x263412f8d5b1891 0xc2c06b89d30f7e 0x21ac0b787490f3a 0xc2e25788070362) (w 0x25f2077c7af01dd 0x18044354749814e 0x1d240778a93013a 0x1d2646e84d50446))) (q (q (w 0x88c382819106b5 0x1d243ce88dd09aa 0x9a4260435b900e 0x88c0af897d010a) (w 0x1e741ad80ef09aa 0x3be40388dd0e92 0x1c2c19c81b704f5 0x147c035819704fe)) (q (w 0x9ee07788070446 0xc2c42e85cd1105 0x3bc13d879d014e 0x20fa077c265110a) (w 0x93213dc3871be2 0x1aa185c5a50ad2 0x47438b433980b2 0x147e0278bd486b7)))) (q (q (q (w 0x2c440bf81af0661 0x36bc0eb41af84c6 0x22840d741938326 0x8140ae81930282) (w 0x31c412e85cb043e 0x64e004815d0b9a 0x2ab20d7cbbd0e6d 0x5020c9c1930012)) (q (w 0xf9c0f687fd030a 0xe443cc418582ba 0x1d8414184d7017a 0x2c440a085cb036e) (w 0x6142f6844100b2 0x65c0eb804f0012 0x3814638815d0326 0x26e42de400982ba))) (q (q (w 0x16605684e4809f 0x24027811f1ae9 0x2ec071404f80b2 0x13c053810b098e) (w 0x144063404f8b9a 0x24027803900b6 0x31e5108138809f 0x1e64044810d0ead)) (q (w 0xa2c2ec88930ba2 0x1ed443388030aca 0x616045880a8273 0x844405897504cd) (w 0x27320c9cc051006 0x25c449b83ff18c6 0xf7a0dbc65d0cc6 0x2734167830508b6))))))) (q (q (q (q (q (q (w 0x17f449b80b50166 0x93439080210c92 0x1a010c08b1182 0x3fc4e682cf019e) (w 0x22c2fe85e9126e 0x116c2b48aa8800f 0x1744162821b019e 0x20c2f985f50c72)) (q (w 0x2cc184806f07c2 0x2252037c22f016a 0x33c22d83030e02 0x1ac407f89cd059e) (w 0x1bc2fc85ff0c0e 0x192450285a7045e 0x22c01080070dea 0x17442ec4007885a))) (q (q (w 0x1be22b84428043 0x1aa2041c20d102d 0x1602059c2dd083e 0xa7c0ce40b5840a) (w 0x8be29c8816841b 0xc1616e8dfb0b79 0xc263ab8d550181 0xcc63838acd10c9)) (q (w 0x15b21c8cb7b0fd5 0xa5450943df89da 0x1afc49582b0852b 0x147444986d687c3) (w 0x21bc2f48937057a 0x168a216c45d0f72 0x32c2ef444194ea 0x1f8c3d982bf0c56)))) (q (q (q (w 0x16f42f482bd0f42 0xdbc1a08a18857f 0xd062de86850706 0x110e10b822d0561) (w 0x26222dc6311095 0x11740b440998baa 0x1c4c2118814898f 0x16f42f482bd1126)) (q (w 0xa340b386348acb 0xac4248824b0516 0x17b6612806a8ad3 0x14160b182f70a09) (w 0x8de12082370af9 0x1d322f9c2a900d5 0x175433b446388c6 0x13e405787068bab))) (q (q (w 0x17d617581b4815f 0x125a2fec4c31615 0x2f2c169463185a6 0x105233bc497078a) (w 0x1f921fcc41307f2 0x5ce0ee81df02e6 0x6d2354c4170e0d 0x326403546bf9506)) (q (w 0x103600c840c8deb 0x1aa380c5851589 0x16e420a470583ee 0xbd416c45b98826) (w 0x2e7c1f242d98d46 0x19ec19643e58c56 0x28c545432d8bae 0x28d457a85648baf))))) (q (q (q (q (w 0x354233dcac10d4e 0x32c31546a3817a 0x9c01489fc8e17 0x1efe11a834a8e93) (w 0x1aa3e8c1f100d5 0xf9c03541918322 0x76e0ed806a87cf 0x1f2a1b2c365088d)) (q (w 0x13bc03547d98522 0x12fc2d7819c89df 0x22a469847e59892 0x1c34068860b08b2) (w 0x12de25b806a88b3 0xffa23fc47f00d5 0x22a449e896b0616 0x316c4788b708617))) (q (q (w 0xb8433386d68e1b 0x1f1434c87c905f2 0x1e32170c5bd1892 0x1e2c3ca87890e1e) (w 0x1f2608789d28ccf 0xe142c9868d1029 0x25ac49d864508ce 0x10d42e08c490f8a)) (q (w 0x40401483048b27 0xe146eb83b5008e 0x18444b5893b0c8a 0x10d42e08c490f8a) (w 0x188a1c2c2dd0982 0x4643b143b58bba 0x219645888408c8b 0x3492434c0bd1611)))) (q (q (q (w 0x233452544fd89fa 0xe12453c5070b4e 0x108465f887510ce 0x201a458c4350bca) (w 0x22f63fb87f50d3a 0x107465287b90e19 0x106404985de9183 0xb86170841b129e)) (q (w 0x212a0f8c1f114bd 0x1c8a466c7b50e1a 0x302c40348f19466 0x73a47ac84f0fde) (w 0x3412480c12b0252 0x1f5c69d82e115be 0x36ac2de86950fc2 0x241e1d885011412))) (q (q (w 0x25c32d841b10c9 0x28240de8dab120e 0xec42de85010bd2 0x196c667441b828e) (w 0x24360b98a12920f 0x8c604b82310fb5 0x16021b2c41d06c9 0x2cfc5ff4581874e)) (q (w 0x24961488de2922f 0xa560af82951219 0xd8e50c836306b1 0x40404280390529) (w 0xa562de85e90c56 0x117401780a51155 0x3442e488bd1aca 0x22f614a886502be)))))) (q (q (q (q (q (w 0x1fdc2e48bbd109d 0x22f62608665117a 0x1fec3eb851d0ac9 0x24362de893715ea) (w 0x1102494c2110ad1 0x124428e8441853a 0x1e8c158858517a6 0x24dc43280d11aca)) (q (w 0x1bbc26086650b7a 0x10b43f7492b9582 0x404315836308ba 0x21721b1c5bd0bd2) (w 0x25163fc842d977a 0x13ac2e4892b06c6 0x130433285011356 0x105c291492b917a))) (q (q (w 0xf1c69983870a47 0xac40d385bf0ad2 0x1f7c248851d0422 0x1eac42188410fee) (w 0x17a427588bd1256 0x19942de89370d0a 0x2b0437784c10c96 0x108c33948bd8382)) (q (w 0x353434e819d15ba 0x147445181e50b92 0x242c43287fb15ea 0x24dc2f480fb184a) (w 0x1ac02589010b7a 0x24ae2608633117a 0x14342c3828b1159 0x1744365867300e2)))) (q (q (q (w 0x324365c1e50bbe 0x30940748949819a 0x21043fb851d0682 0x12c480892b1086) (w 0x199431988bd00d6 0x13ac2de84c1126e 0x24ae2698832917b 0x24aa486c90d0ff1)) (q (w 0x250c359492b917a 0x1fec40089e5093e 0x359457a845d194a 0x252e43280d10196) (w 0xa541b1842d1219 0x24ac3af894b0c56 0x140452989ab117a 0x130433285bd126e))) (q (q (w 0x1a1c3fa43638b92 0x21944a580850d3a 0x30944ea8cf31a9a 0x24dc1b1806b0096) (w 0x3ec2e485bd0bd2 0x26f44274363917a 0xd8c42087f70b92 0x22f608f871e86c7)) (q (w 0x168c14e842f14e9 0x1d0c0ce84910926 0x161456086ef0f46 0x4260428108885f) (w 0xf821b1c5cd06c5 0x4240d9490d8522 0x51a084c0d10522 0x24ae04280970d0e))))) (q (q (q (q (w 0x7fa3eac1f70fa9 0x36ac19541ff8072 0xec45b4809316ea 0xe402284f9028e) (w 0x341434a8a09010a 0x3442de8501146a 0xb84328837a8657 0xec45ba8dab063a)) (q (w 0xfc27c8147037a 0x28240428039008a 0x140451a8d051356 0x1d0a328c0d109d6) (w 0x1f4c03548bd917a 0xd8c07d8dc1052a 0x1a7403487f49297 0xa540688d6510ca))) (q (q (w 0x7e2034cac10dde 0xc041a38423035a 0x32f434e84c717c6 0x194440387f90b0a) (w 0x14044c2806900d6 0x146c2e4894b06c6 0xe6c15b83ae80d3 0x46c5e9842e835b)) (q (w 0xa5402a80d11aca 0x156260866509d6 0xade5198bc91179 0x1ac19585bd0d32) (w 0x6b40a383b100aa 0x252c1b1851b00d2 0x1fd434e40558b92 0x263c0688d6510ca)))) (q (q (q (w 0x51a034c15f052a 0x230422e8c490d52 0x19443fd88070ff2 0x16f449b806900d6) (w 0x13642e4894b06c6 0x20b202ac5cd00aa 0x6b63f98069977a 0x3412180c493100d)) (q (w 0x105c1808a3503fe 0x46c11d41ff8e0e 0x11944fa8c0b0eca 0x106c1d888f516d6) (w 0x19940d681ff028e 0x13044d585e90d32 0x172402a85010b7a 0x340a02ac36309d6))) (q (q (w 0x17741588d0f051a 0x193c084806a83ff 0xe7c11f8b088213 0x21fa11dc06b0702) (w 0x222431e423f8212 0xcae11682198432 0x28d411680750431 0xd1e252882c8433)) (q (w 0xd8e2e483630fe6 0x1ce21d7c4d30c99 0x1c7c39686b1194a 0x105c58c806b09c6) (w 0xd8c1d788070e0e 0x329220dc0550b92 0x1734217c7f90fea 0x201c20d8ac10d4e))))))))) (q (q (q (q (q (q (q (q (w 0x137c485441b8b92 0x131e084873688cb 0x2c9448e832b1bc5 0xc7408480d10f72) (w 0x23cc263839f06f6 0x13ac12384650072 0x106c58c806b047e 0x1542e48363075e)) (q (w 0x1ba41a885628213 0xb4c0f085070c26 0x1d0c15a85a70866 0x1aac00386651152) (w 0x105c65288f70d62 0x1f5c39c87a30ff6 0x1741be4007900e 0x6cc42e423f85e2))) (q (q (w 0xf04573808511a6 0x105c11f83810c26 0x1c2e680d10e0e 0x172402a870705e2) (w 0x176a11fc10906c6 0xad43608d3d02d6 0x199432588a9053a 0x1aac4b680cb0b22)) (q (w 0x11744068bcf0d62 0x51c3fc87f5085e 0x1f5c2e687a30ff6 0x4242e48055100e) (w 0x217440687ee8657 0x1f821a8c86f1abe 0x25c0d9441b91be 0x173406883510836)))) (q (q (q (w 0x4240a385c906a3 0x8fe02a823f0656 0xe45ca83a718b9 0xbc44a6837d063a) (w 0x2140d981508837 0xe7c30983c115ce 0xbc4003806b0836 0xd8c2e480550e0e)) (q (w 0xcaa003c109047e 0x154003814706a2 0x1bfa003c1090b92 0x19f4038405588ae) (w 0x1724252884e8213 0x229a003c0070fee 0x263c5ed84170286 0x34414a41518e0e))) (q (q (w 0x25f20d9c0d10bda 0x6cc414423f810a 0x309414a806a8367 0x200c0d9884a8657) (w 0x224c2ec4351800e 0x19ec214871286c7 0x1ed4433880b0837 0x200c41480070fd6)) (q (w 0x1c42c800706a2 0x200a1a8c0071096 0x1c0d98433800e 0x1d5c08d88fc8367) (w 0x3443f5818507c2 0x1c1a881b31006 0x51a0c2c0071096 0xe402284f905c2))))) (q (q (q (q (w 0x1fd20d9c06b010a 0x26ca170c4170e0e 0x2b427c43518a5e 0x28d414a81b2898f) (w 0x3441af84eb1a0a 0x6ce42c87b510ce 0x105c20e8707028d 0x61400381b289bf)) (q (w 0x1c42541b38866 0x47409841b38366 0x341414a806b018e 0x10cc0d980d101f6) (w 0x4c6003884b000e 0x200c0c980391a09 0x4c40c280070fd6 0x51a098c0071096))) (q (q (w 0x28d401c8097024a 0x106c51a41259a0a 0x20a442c832b0fd6 0x212c43387b51006) (w 0x1dc20c2c007180a 0x1fac020819396ee 0x6141958d05146a 0x20a44018c051096)) (q (w 0x134c4974185800e 0x378c10c84648367 0x21ec58c806b164a 0x200c3da8c05075e) (w 0x4c4003824709d6 0x866003884b030a 0x32fa02bc0570c59 0x24ac00c84590d0e)))) (q (q (q (w 0x1c42c87eb07ee 0x134c15c8219030a 0x273a1d7c4330262 0x1c1c178805700ba) (w 0x203a02bc0e500d6 0x216402b8147197e 0x8640c28131000e 0x15e21980d1075e)) (q (w 0x10cc02b812516d5 0x1c4258219030a 0x37245b686e6800f 0x1fe438f832b0082) (w 0x15e2de86850fe6 0x9a2092c15f1155 0x13040af8125010a 0x18cc4808948824b))) (q (q (w 0x14741a08c250982 0x1ca4391872b0263 0x1ac4aa826b03ce 0x2b043538057024a) (w 0x15e00384eb01f6 0x4961c1846b084d 0x168a0c2c425118d 0x2f4c15a82b10b1e)) (q (w 0x13ac2e488070b0a 0x11bc37f42198f46 0x9a640387651ba2 0x1fcc3fc851d0431) (w 0x1bbc35384c10cca 0x57c28f42199582 0xebe0e28a1a8707 0x1a9c416886f0261)))))) (q (q (q (q (q (w 0x11ac2a041319582 0x16145e986ff0b6a 0x7940f181310522 0x18cc332890101d2) (w 0x4c656086fd0982 0x20b433e8cc70e7d 0xfde02588210f4e 0x2f4c37f8cad0b69)) (q (w 0x21741488585084b 0x3a409881e503c6 0x18cc33283f71202 0x4c656086fd0982) (w 0x20b414883af0e7d 0x1724098832b0202 0x184410c838300d6 0x146c27580570982))) (q (q (w 0x866266847280af 0x181c4c2865d0849 0x7ac47743838c12 0x124430a8dc90852) (w 0x201c3d187fb0602 0x109c46285a2875f 0x10a414c88ef14ea 0xebc3f943f79176)) (q (w 0xebe38f85c90ff2 0x634212c5dd0c4d 0x18443428522831b 0x10ce26085bd0f8a) (w 0x188c67089e70299 0x2a9420b8b8488b3 0x24422c85dd019a 0x28c42478147010a)))) (q (q (q (w 0x1cdc10881e903d6 0x13ac3f787b910de 0x2e144c087ca88cb 0x7ac1c18a97010a) (w 0x1e84569871d03d2 0xebc14880570a36 0x20f422c41eb8b0a 0x5ac183812b0342)) (q (w 0x24b43e589e309ba 0x16140f58211115a 0x124427584650522 0x146c02b83af0b92) (w 0x243407e896283d7 0x3ec0f586ed071e 0xd1c02b83af0b92 0x11c20f5c5c9075e))) (q (q (w 0x197c1ec8307130a 0x1f2c4f188ad068f 0x16141088bbd017e 0x21743f080410522) (w 0x106428881f0e52 0x23c405fc1311849 0xebc2e4804103d6 0x146c003843f09d6)) (q (w 0xa64220404180ae 0xc040ce86ef0852 0x201c2c287a31582 0x1fe42e481318922) (w 0x1a3c10c41eb89d6 0x20f4162841d0d6a 0x49428e846713b2 0x261445489370cae))))) (q (q (q (q (w 0x197c33086630dc2 0x2ef42c287e30cba 0x10fc27587ef0522 0xb9c34f42198a36) (w 0xb340ea8274858b 0x1d9c26182c5017a 0x50c04281470efa 0x92c65486c1069a)) (q (w 0xad432e896111b2 0x4646ad42c58422 0x24dc377851d078e 0x59c525864912c2) (w 0x13ac146828b0c6a 0x1df443787b900c2 0x177422c41198186 0x92c13681670342))) (q (q (w 0xac432e896111b2 0x13ac06680c90232 0x21bc3dc82110a36 0x9d4023818c8233) (w 0x190c2f489470202 0x18d40b38a4b0c92 0x1c84146828b0122 0x21bc162811907c2)) (q (w 0x7dc030851b0f72 0x18da030c21100d6 0x4ac21484dd0bbe 0x22b44f180cd0192) (w 0x1614486892d0f96 0x86410880610522 0x7ac2e4851b017e 0x13ac00380570082)))) (q (q (q (w 0x10a423585508083 0x1f2c4f180cd1422 0x844148890d0dc2 0x1f6c532882d0cba) (w 0x10441087a7035a 0x10602b81eb0b92 0x22b44f180c3068d 0x16144868bbd0f96)) (q (w 0x214442e87e10522 0x15c0f585c90082 0x200c020c007087e 0x1ac1a884fc80af) (w 0x1aa030c0390096 0xc343db860f04d6 0x2884242845300c2 0x1c07d8057017a))) (q (q (w 0x229407f41198082 0x57c45580850257 0x46608c8c2500d6 0x1ac1a585891169) (w 0x1edc35b860f099a 0xe9c18680310bba 0x3340648a211b4a 0x3ec28d84eb017a)) (q (w 0x22aa0c6c8670f6a 0x3094035815f188a 0x1c08c81e1031a 0x2eaa08cc0570082) (w 0xe9c01886b7099a 0x3ec05e8a211b4a 0x1cca018c7b50a36 0x105c6278aa51886))))))) (q (q (q (q (q (q (w 0x58417b8b850a06 0x1c840358147010a 0x7840188c2512ea 0x1c1c887eb0922) (w 0x15c020811909d6 0x173a018c0411052 0x10442c80310082 0x10627585d28063)) (q (w 0x15e0a78027039d 0x4660a387f50ba5 0xc400384eb055e 0x63640187f90f46) (w 0x21340da81630b35 0xcaa0f5c4d30c32 0x7ae0f581f7817a 0x130431989010ba5))) (q (q (w 0x1a10cc41d0096 0xd920f5c03103d6 0x51c0f5826d8462 0x7ae0188007055e) (w 0x51a082c86d0209 0x2bb429f81050432 0x1ac00384d309d6 0x7ac01885cf0366)) (q (w 0x1b441368146820b 0xc42698007020a 0x1724252885c8063 0x2164018818d020b) (w 0x26f441640318062 0x20a43f985c9031b 0x1e7a018c031103e 0x2fcc1c087cf0a0e)))) (q (q (q (w 0x2ab411d41eb8b0a 0x239c5f980bd0032 0x172419a84c30d3e 0x8ec54f80de8477) (w 0x81c0a3841d03d6 0x7ae19a80b101f6 0xa4407d805501bd 0xe7c15940558ff2)) (q (w 0x15434f8bf3017a 0x1fe4148856100d6 0x2c42e481eb10ba 0xc4003833501f6) (w 0xe41c0886880ab 0x105c21c875101bf 0x1c1c17884c7129a 0xfd20f5c3350662))) (q (q (w 0x11545f980df81be 0x7ac0a3841d066a 0x1c01880550552 0x2dba02ac05510b2) (w 0x25c1858a3d0c16 0xb843eb8207028e 0x2f44ba41eb866a 0x37443f7869f0422)) (q (w 0x305211dc96d0522 0x37c229426d866a 0x8ec20e845717e6 0x9b410385c9028e) (w 0xcd4058805503d6 0x258a058c031000e 0x17240a3885d012e 0x2c43fc87e1040e))))) (q (q (q (q (w 0x2c602a80070062 0x117a06fc0970615 0x1540588335182a 0x35b202ac0070062) (w 0xc402a84d31992 0x1bfc4034031800e 0x115c23d84791ba2 0x1540fb845280ab)) (q (w 0x21416440558fe6 0x9bc6e884130186 0x11ec23c860505d6 0x20b2058c0070f26) (w 0x105c2e587d90656 0x2c422980bd1772 0x2c6003803100aa 0x2c419983a51771))) (q (q (w 0xc2058c0070062 0x30c19541eb8b9a 0x1c23d882904de 0x8ee612882883ef) (w 0x114c05e800900d6 0xc40f5805503ee 0x7ac4014055800e 0x29b46d3877883ef)) (q (w 0x275413580c3011a 0x184004806b184a 0x7ac05881470062 0x7ac41481f700aa) (w 0x1dc417b8b5a80ab 0xc45b585bf010a 0x22da030c05503ee 0x111c25a80e70426)))) (q (q (q (w 0x25c2e585130c56 0x10fc3d187f30fae 0x7de04b83768163 0x51c058826d8fd6) (w 0x1c02a81eb00c2 0x4d40cc40558062 0x58c3358c730576 0x6cc26985e70666)) (q (w 0x1c01881eb0b96 0xddc5b5406180aa 0x51c11885cd1006 0x15403084d30da2) (w 0x2fba02ac031000e 0xb32030c7930bde 0x3054536837f0072 0xe7417a80bd0736))) (q (q (w 0xcd40308bf308a6 0xc6003803100aa 0xcaa02ac2ef0635 0x1852030c0fb1442) (w 0x200c030881f196a 0x27945d2406191f6 0x51c560865d0d4e 0x4d619d85128163)) (q (w 0xc426c80b11706 0x1d8a0ccc00708ae 0x104c04284a10b7e 0x4d20d9c5bd0bd2) (w 0x273420b81b305d6 0x2c432e86a7174a 0x1840cc88031582 0x1fe2030c457000e)))))) (q (q (q (q (q (w 0x1fd418040b193ca 0x1a9c4f2842c826b 0x51c09a8ac10cba 0x66601884d91706) (w 0x366a0d9cb6700d5 0x6640f5cac10cba 0x1c03084850986 0x105c5dc406188ae)) (q (w 0x1bbc2c285a50333 0x1b7c58b42319582 0x2b0437782310fea 0x13642e488070b0a) (w 0x114420588aa8463 0xa545b3815d017a 0xed40a742a989b2 0x324488890102ce))) (q (q (w 0xcac0258a0d019a 0x18cc12384eb017e 0x42450d40bf8982 0x61c148873f17a6) (w 0x20843d38827105a 0x2fe560865d017e 0x172405f82a900d5 0x186018800700c2)) (q (w 0x18458b850701f1 0x13642e48ac10dde 0x1fe2030c0310462 0xe1c21940bf8262) (w 0x1ee4437892881f3 0x8c65de81318fde 0x138426d82c308e5 0x32400086cb0d1e)))) (q (q (q (w 0x30944808341019a 0x147407c82310096 0x24f456086a70cba 0x130431984350dca) (w 0x2fc216849107e2 0x10fc27585c9035a 0x184560865d000e 0x37c41c38230817f)) (q (w 0x24f4560865d0432 0x6b409a842d086a 0x197405f81470b92 0x18627580611582) (w 0x33406488670d95 0x147413589010682 0x18cc275804b0656 0x20a456086a70982))) (q (q (w 0x13f4035880310b2 0x2fe030803109b2 0x187c33e8c250299 0xa3414581670bb2) (w 0xe4424882b11496 0x20a43da88670fd6 0x10d449e8ac10cba 0x13ac03080bf1006)) (q (w 0x119c0d581f880c3 0x32604b85be817f 0x14743398423118d 0x13643264135824a) (w 0x6ae18182d6829b 0x7e6018814d00c1 0x1f340d385890be1 0x1f1424882b1097e))))) (q (q (q (q (w 0x13ac3d187f905c2 0x1c1c0a88ad28463 0x17244ec87ee82a3 0x1bbc21a841d01be) (w 0x13640a881471582 0xaa406487e08553 0x7e41188151028e 0xc426c84c10cca)) (q (w 0x37c3f540c980c2 0x1b0206fc435083a 0x200c06f87e10422 0x51c21a893d03f2) (w 0xc426c80c91af6 0x2b4573403180c2 0x19743574061878a 0xf1438d40c99582))) (q (q (w 0x51c3fa804081bf 0x1e8c003803101be 0x1a020c7f90fe6 0x319a0a8c03101be) (w 0x172430a8df10522 0x8640c641f98faa 0x13ac0fc806b0b92 0x5460a881470082)) (q (w 0x4120c6c5c90859 0x8fa020c04102a2 0x2f42288d510aee 0x1074624829508ae) (w 0x54649780df028e 0x37c0a382191051 0x1c275815100d6 0x10442c80410062)))) (q (q (q (w 0x18fc443824a8083 0x24f431a813502ce 0x3e414c81a7126e 0x124430a8c5b086a) (w 0x1e8c3fd85c9100e 0x1fcc08c87d70fe6 0xc402084eb0f46 0x29d43e640df8382)) (q (w 0x20b43dc851d082e 0xa441458937092e 0x185462d81a7010a 0x3e6079849106ee) (w 0x17ea08cc4eb0b92 0x2b0432e81ad177a 0x5460a3841d09d6 0x1c06f81190b92))) (q (q (w 0x51a06fc0410062 0x21405e81198cfe 0x1f5c4ea8c250a5a 0x3e40a841f98fe6) (w 0x37c03585c903f2 0x104018800709d6 0x3e608287f881bf 0x41640180df81be)) (q (w 0xf141bb808515f1 0x9b40a3415181e6 0xc4003810502a2 0x201a020c0df0082) (w 0x51c20e85c90fca 0x1a8c31540df80c2 0x2ef41ee81aa820b 0x34c425f87cd0d5e)))))))) (q (q (q (q (q (q (w 0x312432e86ef068a 0x107421f8ac11be2 0x1c030814701be 0x37e018804101f2) (w 0x124407cc5f10f99 0x1ed430a828b051a 0x51c20e8df11006 0x10400384eb00c2)) (q (w 0x37c42c80df0062 0x2b9c042835280c3 0x1c1c07983c5082e 0xe241d5876281bf) (w 0x1e843f784910ed6 0x37c4698809706ba 0x37c0a3841d020a 0x172456086a70dde))) (q (q (w 0x104003803101f6 0xe0412a415180c2 0x1c1c20b80bd11a6 0x7dc0a341ab810a) (w 0x7de3fc87e101be 0xc4030804102a2 0x19041274151800e 0x29fc22b8143139a)) (q (w 0x2140d5830f0d02 0x3cc1e2841715ce 0x5443f541ab8e0e 0x1074082415180c2) (w 0x5440fcc097020b 0x18402081ab028e 0x1040fb80070062 0x1e003803100c2)))) (q (q (q (w 0x240408440318b9a 0x1a020c10101d2 0xc440189e10b96 0x1aa003cac10cba) (w 0x336c01c803183b2 0x8440688d051666 0x8ea030c4c10bd6 0x107446640e9980a)) (q (w 0x1b94084c147037a 0x4f43f54151886a 0x1724074806b02a2 0x4040ea8cda81d3) (w 0x92c0f08143180a 0x84435d806b0922 0x17a42e480e9048e 0x1c21a893d0b7a))) (q (q (w 0x422074c5c910b2 0x42621a86e5027e 0x34433e88430bb1 0xe40e3803081a3) (w 0x59c068810119b6 0xa2c14681430252 0x1244158824b03c2 0x197408487eb0422)) (q (w 0x24f42de85e91582 0x17240748859086a 0x22c40a34031920a 0x106192804081a3) (w 0x3ec09e806b1b9e 0x16f42f48ac10cba 0x3a643384c10c66 0x52435e80cd0271))))) (q (q (q (q (w 0xddc5258569051a 0x1aec3f583910562 0x219c43a80d101d2 0x2b0432e88290f6a) (w 0x10d449e85bd0bd2 0x24142e480d1800e 0x27a432a85b081d3 0xcd402e888d145e)) (q (w 0x4e61c08df08213 0x35b409e8bf3028e 0x2f410a415189ae 0x3a40848d6c8357) (w 0xc426b85bd0d32 0x172442c80070b92 0x2b2c2d584908213 0xc741a1844f074e))) (q (q (w 0x132c24289fd0a42 0x21d443d80c71a96 0x140452985a90f6a 0x3ec58c806b1006) (w 0x13940a340c7800e 0xddc360805d010a 0x3941c887eb00d6 0x31c4018435127a)) (q (w 0xc42e4810901d2 0x31e0f081d88063 0xc62e4803110b1 0x3a6560865d1289) (w 0x161409a89830c05 0x1e8c40387ff0fe6 0x2b0437786a70ff6 0x1cda084c0070062)))) (q (q (q (w 0x4f428f81d584f6 0x12c02041d982ba 0x17a443781d900d6 0x197426086330b7a) (w 0x2fc2da40419582 0x494148873f0b6e 0x146c28e80410b0a 0x1a456086fd0d4e)) (q (w 0x1af2020cac10cba 0x52c31a85d90cfa 0x92c145828d02ce 0x21bc3dc82110562) (w 0x12445de88790fde 0x19740848041035a 0x24f42de85e91582 0x25140038031086a))) (q (q (w 0x1060188ac10cba 0x1a7421184290b65 0x2b0437e845d197a 0x5a428588ee80d3) (w 0x14e421482b10b46 0x1fdc19a85310602 0x201c3ff858500d2 0x146c26b87fb0f46)) (q (w 0x2fe56086ef0cba 0xa340118d0b06c5 0x1fbc15882750516 0xe40a380590922) (w 0x1ee46a68a351182 0x3ec4278d6510de 0x17a456086a70cba 0x17ac21a893d0b7a)))))) (q (q (q (q (w 0x2b0432e8bbd0982 0xa2c33e85d88047 0xac413a8d0f03d2 0x21bc3dc87ef0262) (w 0x124429c817f0e02 0x5440e085310a6e 0x2fc0118d6d066a 0x2b0437e865d09ae)) (q (w 0x13042f58435127a 0x2b0432e8945000e 0x126a011c0410062 0x10642582910b0a) (w 0x10426b818101a1 0x8c00388031106 0x8e01188590062 0x286429d83890719))) (q (q (w 0x20f409a849102d2 0x18ec31e863f0cda 0x1b746f58a188083 0x168c14e88ef0846) (w 0x85c1588bfd0602 0xbec2b6807d0082 0x17943728a5317a6 0x140433289370dde)) (q (w 0x16f445a8ac1086a 0x1ffc6f784c10b0a 0x1fec3d18801100e 0x2c640ec882c8083) (w 0x1b540f18542817f 0x3094025867d04d6 0x20b41cf8b2881a3 0x1cdc1a1831d01a2)))) (q (q (q (w 0x35cc5198c5313fa 0x132c3dc80bf00d6 0x1404529887910fe 0x18434983b8817f) (w 0x50c04883d50bc2 0x15c42b6828b051a 0x2ff40f084b50d82 0x124410882b11496)) (q (w 0x179437280bf0fde 0x132c21a86650c96 0x21bc3dc887f0982 0xc4011804110f2) (w 0x2c640354061800e 0x1044de8060817f 0x271400380310046 0x8c01880070082))) (w 0x1734011c03101d2 0x63 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(1,117661637238967),(2,1040418382992457758),(3,15503671327),(4,129207717257391),(7,131955825270898),(11,12215115830),(12,14161666199),(15,8892371075658583056529),(16,30225064149929771279728650),(17,123157785501727),(21,16107651228),(22,819742553087066140),(23,1008908581313675322),(24,132503634337823),(25,1058472920119418994),(26,8892389092256384262289),(30,132505044328590),(33,1360130521329647633),(38,87421510402193),(39,71032693869540023041491004),(42,8892371093803142553736),(43,6126015639875505131857889691025419),(44,118211393020046),(49,127007553347743),(50,481935193209880593),(51,1080978821413699752),(52,4612208494264990834779),(53,1425454),(54,53174921293819927685976947402278617098),(55,14832771169),(56,14315123789751940145186),(63,274752016553861145),(64,129205167054999),(65,20605366676720917908702815054700265506),(76,25993897523210070901538826),(79,968386083359547545),(87,1040449725315358862),(88,12987516736468811440186),(89,31133418915283601272807438),(90,124258907734067),(91,68725987041305),(93,1058466322915647630),(95,1053956124741918766),(96,1540278906014588953),(99,788221203784802347),(100,483357),(105,2170458015767001613509831155744785),(106,27202970916779489044348938),(111,8523382168583599997042),(114,1080977722236592159),(116,138553499009120),(117,562982392235900954),(118,2621629),(119,1135009922716500082),(120,842273747042017394),(121,986406528108871734),(122,3793263735438554786575352534868118),(123,76170370343942527038193742),(124,30830855391950177244119074),(127,157232243359766),(128,157232243359758),(129,157232243326990),(130,986341650546810902),(131,118211392823450),(140,986372990856740950),(146,1585335794821357645),(147,623989487689330232623090040919),(149,26390359654422),(153,14905419600110310195234),(154,15054128499942016950351),(156,14026547287),(158,968376186748395635),(159,981902930159788147),(160,12081004712),(163,1753174),(166,1053969320290738291),(167,1324114369164148775),(169,118210050777247),(170,1085494515534733454),(180,68727195140188),(182,127006882013353),(185,833264898855452814),(187,68010157995617108115374222),(188,8597025012095827361942),(189,16108036233),(190,68725987041367),(192,9298240006267967594703),(194,1010265462141132823406800633881),(197,10994520702001000833034),(198,1441284386942877755),(199,10994736881380184383498),(200,102815948431406),(201,8855450495535393464336),(204,127008022913113),(206,60),(207,14497276047),(210,7342497225312352008643822783447050),(212,120404174446681),(213,1058466322848006171),(215,1441290428887818256),(216,842273745968218226),(217,1040455772025577518),(218,14228750536),(219,97024377391585950889074710),(221,708177872841491411419981119575),(222,1666451723256750181),(223,15100674095),(228,9335115470120399896733),(232,284756435760210560454618267674),(234,9298122862643030794319),(237,1058448728111824942),(245,16913399994),(246,1085468127255675049),(247,8302021239699286474866),(248,132503701938349),(252,986341650547007519),(253,14430052505),(254,138548129792047),(255,96717755183716146807447562),(256,8523382168583801094294),(259,8892389116448727556303),(262,1024029),(263,8634058129426230091926),(266,1058466322848104590),(267,11289668611578937106450),(269,11289920815357093109778),(271,100617462112370),(272,102816485367922),(273,102816619585650),(274,517972787932479526),(275,100067639189619),(276,594281647309348227890413748339),(279,1067416340786896938),(282,1824007879146070043),(283,115461137539186),(284,102816485294234),(286,1135031362992357490),(289,106394770294026689950908432),(290,9297978721614216740889),(298,13960339607),(307,1040445322906222615),(308,9297996768449930207290),(311,1277980),(313,1540279456911474758),(316,981904030208155763),(336,2515266397298923014271456770277404),(338,1139535512979595432),(339,102816619053134),(347,846818995811134084593482063903),(348,1058472921126355058),(350,1288079526508879883),(351,55009703870686927526289433),(357,1441281634741862540),(359,193520556769360),(360,1139531116678127770),(361,119311441690777),(363,307039356319764441765379637276),(364,8634116677870652891278),(367,1468220762757857351),(369,1468229559387750471),(374,517967839459205205),(381,13873563895874768879689),(383,1639378441399312428),(386,463918595677175822),(388,103372013050147349216288823),(389,15532676472404940611606),(392,1058466323519627465),(393,118211594543287),(394,1013430327111262322),(395,118211795869846),(396,113644783112542010357768220),(399,1135030261601239129),(401,127558852731055),(404,27649875997),(405,1040432124538380314),(406,32039854976035746497052682),(412,10671480878),(413,139103053766856),(414,3210102802481504575514),(416,53331616178190),(421,14905419600110645796898),(423,13208332681419567013961),(427,70730204155700334916419614),(428,1558296054712582170),(429,1013396788113293328),(430,963870386419859479),(433,2028377149487147582856308617043978),(435,15503999119),(436,837770146072354931),(437,132504976588878),(438,48384350765078),(439,1504246261309063182),(440,102816619552927),(441,1504245711217672206),(442,1135031365609906290),(444,1008923974476660796),(449,5821361076320942754117333966716962),(450,2332732150294759442171193404440607),(453,1139544861982818365),(457,1017933926738837618),(458,123709286916303),(460,8634062633025789968498),(464,8892344068353730928655),(466,123709622509772),(468,1666400589322141778),(469,819741454112309264),(473,1139531114798727325),(475,2332742054721878788405404268511246),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(480,118211795902578),(481,120410819158130),(482,120410953375858),(483,930965669923452034702578647074),(484,1134991228468691040),(485,69519064483545852848431127),(486,15089887040847741313058),(487,103372013023130145136459846),(491,1058472920455176306),(493,47833453633558),(495,111829918476949987696984103),(498,7969961764346052993050),(499,1085470326815825966),(500,8265136758751122096278),(501,120410953392282),(502,1080990366620311591),(503,132501755133982),(507,170160459335461509911574747668926899224610),(508,981902929555538035),(509,1134993975368638494),(510,1540279456911376406),(511,1540279456911474710),(512,6936868843000473018281953585455155),(513,1558295504352788506),(514,13651540937845836177511),(515,1080977171944816655),(516,14832836817),(518,972895730905170071),(524,15052993577442018517068),(525,2028481148238765653707132259000343),(528,1612415116274950179),(530,164379270201354),(531,193520556802128),(533,118761685901495),(535,106393737231304972481290298),(536,29319698112943136233086993),(538,420),(541,123159866687693),(545,11807294340549549907986),(546,2914833287466688176150),(547,2080555022),(548,26390359621646),(549,1396163716931960857),(554,986405979695562867),(557,100954161428939081547038734),(561,10201333784),(564,15052993577442286829597),(566,1080977169930641423),(571,118761685852343),(574,8523413684427155759126),(575,1058448727105191982),(576,47832447049742),(579,1058449279075868826),(580,7600770169993634693134),(581,8389001245),(582,118211392823446),(584,48),(585,8389550168),(586,9335110950026084720754),(587,986407080079573106),(589,563013731606028348),(590,106394770212927811797917783),(591,1585320401323024457),(593,15503999127),(594,1024059),(595,8670956121173276180594),(596,1072142521072692277179434000415),(597,1396179110094872614),(598,9298167906338033238046),(601,12765628834750780792858),(602,3691397142),(603,21476229166),(604,6936818041063652671602),(605,47832447205401),(606,1080990919330308294),(607,950360),(608,432),(610,12483739702),(611,1040449725315604622),(614,194620672491619),(615,194621209362531),(616,194621209395299),(617,129208120270962),(618,15705358563),(619,15436898419),(620,15705333875),(623,127007485337689),(625,132505581248657),(626,118211392749710),(627,11437499269896189689875),(628,118211392954518),(631,131956899332142),(636,1040449725315334286),(637,70730241089731879131857010),(640,416),(642,127008761372855),(644,134152364900435),(646,1621353597059530792),(649,16912957596),(650,1135000575055970365),(651,128108541313192),(652,986403230916870298),(654,193520556695625),(655,132502896558225),(658,127008761372879),(662,47832447180831),(665,986402131404865678),(671,1058472920589369458),(672,32947139636544433371283490),(674,963870386016690230),(675,1085496717511073962),(677,9335110971468507898056),(678,1139539913509134509),(679,72544293987523164351414387),(680,247616118444883924500303011850),(681,1135037413930401964),(682,1080963976328306738),(683,131957033410728),(688,132506654990511),(690,16617317566371968862434698710594347031),(691,109413152407694),(697,1080983767806124125),(698,16443400371),(700,134155586912370),(701,106394770212921213385973848),(702,134154512908402),(703,1099002567986659442),(704,124256760250451),(709,1139531115805270173),(713,2535583481012140433784463245828166),(714,139104664330354),(715,871585957584318149998381113431),(716,134704470073458),(717,127008761258150),(718,138554908508340),(728,1139531116342493384),(729,7707625169460216035147098670899272),(732,968387732626915470),(733,3383599),(734,428),(736,424),(739,32438948806682),(744,213857293451274),(745,30831187464887944874311711),(746,179772432990218),(747,118211594543257),(748,14315123789751604543522),(750,222653386473482),(751,224852409729034),(752,15089887040847405711394),(753,2028481148238765635688335702958102),(754,3449191),(756,3514655),(757,3547451),(759,1013431426891784399),(761,131956899176494),(762,1040449725651321031),(763,968374537346556018),(766,71032472544650382047158386),(767,3547417),(768,128658095661223),(769,1842040973782482978),(771,3383583),(776,3547423),(777,132505379938511),(778,6510051359),(779,842273747646120104),(780,1085496717980950733),(781,3187043),(782,842274297670369447),(783,3186983),(784,8043748792324112695411),(786,3186987),(788,3350827),(789,2080587798),(791,1080990919330029718),(792,8080642290365123182706),(793,3547439),(795,15053106169082507141192),(796,3186995),(799,3350835),(802,819739254552182812),(805,3547447),(809,9335106446426121814170),(811,1711436585595797564),(812,623991298790492225148673056790),(813,1288077325875011610),(818,3547457),(819,569518312424578215683681878046),(820,257521754895882646562586034210),(821,1058472919313989746),(823,3318099),(824,1824012830304206920),(825,1837523629186318408),(826,123155503587415),(827,8744743097464490475634),(828,41875225656876670220566574954529349711),(831,986406526230118514),(832,990912328974418034),(833,2312442312143882537840047045541915),(834,3514703),(836,123159664853081),(838,3187027),(840,8855477605104021061746),(842,3514715),(843,972895731106496535),(844,3514711),(846,68725987041368),(847,986399382491603098),(848,100954161410918086504693774),(850,100617260548239),(854,8670983144970466771151),(855,21475319837),(857,481935743771099215),(860,1135031363462160498),(861,1080990368232030255),(862,1288072926217846801),(863,968390482211733654),(864,1396163716932059167),(865,3247018815222519611406),(867,130305953980587),(870,6752305564330484818070),(871,1058469622188712090),(872,8338914727845095194738),(873,3481963),(875,14315123814493904920648),(877,37480722140563735033741346),(878,31738103172507353634668578),(880,3383667),(881,851274341038809102),(882,3449203),(883,12322861933837510909966),(885,113811735699610),(888,1135031363327901810),(889,9298212975317508284491),(890,1085460979356147758),(891,131956496113680),(892,120410483581133),(893,118761685827751),(895,68727195009084),(897,1085494518957351078),(898,132503030603822),(899,127008090284239),(900,8117553796211801309340),(901,50029859618835),(902,284756435760206055206260326431),(903,4243215057748501389391),(904,1017933376915914866),(918,29058523153),(922,1080963976328306711),(927,8389091376),(930,9334894775044209459368),(932,58830448975883),(933,8043600154838469697559),(940,8080637785668265959539),(943,1630431714076123171),(944,9298240006267967332527),(947,1040449724912812182),(949,1585335794821423133),(952,1013393482733314071),(953,129208120172658),(954,623994626214584615929455706284),(957,3357555140287445311510),(960,8265105228602035347534),(963,106394327572168925619912856),(973,10402127886),(978,1837526379173314600),(980,1085496717913841871),(983,189),(985,15052993577442152669209),(989,8080516178031825715357),(990,1134990676699316248),(991,247615512838154373681889140763),(992,114363102470286),(993,1032495794575179479632694444058),(994,6510280784),(995,517963990832963606),(996,9298167939323583930461),(997,68727194976316),(998,852056),(999,127558852665527),(1000,132503030833198),(1001,76170370343981556345069594),(1006,1080992561147732067),(1010,8389402712),(1014,116562259992721),(1016,76472896852210410891444338),(1018,1008923976758140986),(1022,72844680538322124993282214),(1026,11437445244293988343833),(1028,1425425),(1032,32342455257719094366240786),(1033,123623216985037856336625674),(1034,1747451636638908488),(1035,517973337956999210),(1036,2140029502325308669962),(1041,255045873156951779398740230154),(1045,10133889074),(1049,132506655146159),(1050,131953946189999),(1054,14942425704640249831496),(1058,1058469621718966414),(1062,1017933926604423282),(1065,132503232192687),(1069,1135031365140103282),(1072,581898015011997952938223976562),(1074,8265123232001669980187),(1077,842273746773524594),(1080,385065),(1083,1058473471284658290),(1086,282281462117727569246540783638),(1088,1040433780786192499),(1090,102816686727282),(1092,14942074387581001416719),(1093,2892063),(1094,1058466322848489614),(1095,936862535235526815),(1096,563003285641232413),(1097,14351814606019314769930),(1098,4206118886174890352650),(1099,23019192408),(1100,1035951069798907993),(1101,123623216985037856336748558),(1102,1288147144863375386),(1103,131956428963929),(1104,12282306713),(1105,3547184),(1108,3449209),(1111,30226724568576032986357789),(1113,1008925627771396248),(1114,63779392733266),(1115,1825612476385536330874805383479311),(1116,16980508768),(1119,1134986278787244048),(1121,53801811172330366824841242),(1124,1080990366621351958),(1125,481918149437308975),(1127,127006881923160),(1128,238050106335263),(1130,517972787932512298),(1131,26391433527334),(1133,17531416866987304116437002),(1134,9298176929482153582706),(1136,7785349168),(1137,3481959),(1138,463901001410535438),(1139,1058466873409683663),(1140,463901001343385614),(1141,990912328974811250),(1142,30239791300630),(1147,68725987016733),(1148,1058448728514674830),(1149,16174760092),(1151,1080965627676819609),(1152,166029410197518),(1153,129208187412594),(1155,57494912166266088324436146942078345242),(1156,129207784546474),(1159,119861197004915),(1161,103367400765086945107173401),(1162,127558852591791),(1163,391843406701387790),(1164,8670987648019868377263),(1165,968374535870169230),(1166,50032745373715),(1167,3154468879),(1168,12765709902292852490266),(1169,1058455326389821582),(1170,563008781253206042),(1171,1771099123350428139534),(1176,132506184548448),(1177,1135020366264647741),(1178,4612203985717024194620),(1179,3514721),(1180,138554572185715),(1181,3481935),(1182,3449143),(1183,15503450158),(1184,4612208489316584226864),(1185,2312442312143882537840047045541906),(1186,1441290434257567840),(1192,1139531116141191322),(1193,3481903),(1194,927828394320977935),(1195,25233883237),(1196,109413957820530),(1197,8265082711149895884847),(1198,963857188186169374),(1199,63779392602162),(1200,3383607),(1203,1099002566443196530),(1205,3449175),(1208,3383639),(1209,8375664079363223412878),(1211,25840603807761),(1213,12987435652987310841948),(1216,1008923976489705526),(1218,3416445),(1219,932341891634380959),(1222,1135006073687965820),(1224,986406529787338927),(1226,3959816221),(1227,76170591758937148277653564),(1228,986391133402873998),(1229,12322888959833724805134),(1231,932341340804694166),(1233,8338770595064497520754),(1234,8670816494190054449266),(1239,1139534963089514610),(1240,1085494517078286505),(1242,8486484121853924925523),(1243,1139534962821079154),(1247,15100796956),(1249,8633787858466026315806),(1251,8634112177563386011744),(1252,8634058125027579388063),(1254,193520556802136),(1256,16980033590),(1257,1135030266030686301),(1258,43433863667734),(1260,206716575572056),(1262,8486511180284925698087),(1263,21475221521),(1265,68727262117948),(1266,193520556802135),(1270,109411771653782901061181479),(1271,1058472916629209118),(1272,102816753819802),(1273,32989308665882),(1275,1053945129088696474),(1276,1008892086827352125),(1277,15532671977602480005158),(1278,58830449360938),(1279,16979836958),(1281,206715904262229),(1283,896318592710262899),(1285,1396172513025007638),(1287,1135030261869445181),(1288,1666400589322010674),(1290,1058470171944542378),(1291,968388282987135121),(1292,6510313552),(1294,1008893737973841936),(1295,106394770266998495654314081),(1297,990912328639144095),(1299,1666447868322136114),(1300,1085496717980688557),(1302,13208332681418425950255),(1303,1058466322848465038),(1305,385041),(1307,1288072927291629590),(1308,1139543212648317098),(1309,1441238752647159838),(1310,66196141802114400809312278),(1315,837770147146227827),(1318,8855477611153751400598),(1320,103915594293390),(1321,3416427),(1322,3691397158),(1325,11812593834),(1326,986391134678106271),(1328,15100788766),(1330,1135020363647705166),(1333,131951059410991),(1336,3652689537967054798858),(1337,972895730905194646),(1342,114363102478503),(1345,118211594494102),(1346,120410617782426),(1347,111834936554358917139685426),(1351,981902930159517811),(1353,12416557208),(1354,842273747041992818),(1357,206715971362841),(1358,8634062632476034154611),(1360,1058473471284396146),(1361,842273197286178931),(1363,842273747243212914),(1367,968391028141899890),(1368,1139539913039519898),(1369,8338910223695779127410),(1370,1139513522008613021),(1372,128107534688406),(1373,1058466322915647686),(1374,120410952818802),(1375,6715263390866586460175),(1376,413),(1379,193520556761168),(1380,8523382168583667310797),(1382,123159866613912),(1384,563003285842837578),(1385,119309226369078),(1387,554660008236435892330417995916),(1388,21475860509),(1389,986391685037965471),(1390,15089999657227509891106),(1392,1135033560404377661),(1395,1040449725517127830),(1397,123709756661965),(1398,1139539913509396685),(1399,936862535235395729),(1401,1008893737436971032),(1402,1585320401255915597),(1408,102816753819818),(1414,1134993428028817424),(1417,409870999954382877),(1420,1053956124741918895),(1421,100617193595030),(1422,287),(1425,1450044),(1426,481917599077490714),(1427,1548336),(1428,13960339658),(1429,118211594543306),(1430,14497276114),(1431,1139531114798792861),(1435,123154966773807),(1436,4612212995665527406632),(1438,8486322008206566809616),(1440,31133049957884130555584529),(1441,129206576603341),(1444,1058466873409683661),(1445,121510666354899),(1448,132503365976118),(1451,1053962173465280654),(1452,12618009843415447429145),(1457,101167352111254),(1458,113811266068649),(1460,517964540790104090),(1461,15100985398),(1472,1747464832456163372),(1477,2621617),(1478,2908499),(1480,127008090284185),(1483,1288055334031802385),(1488,120960977158219),(1490,1441275038544396384),(1492,127008090284191),(1498,12483264570),(1499,7600878300365559554063),(1500,127008090284215),(1502,21475860539),(1503,96217939001497),(1505,119305401016411),(1508,1540278906819698713),(1510,343),(1512,986391685037899935),(1513,21475860533),(1523,1103511116020621519),(1528,9335115471769533120691),(1529,129207314809039),(1531,1135026963334570077),(1532,47834259308566),(1534,1612345298024587305),(1535,1288077325875011598),(1536,113810125045910),(1538,1080983769818849307),(1539,1085496716705767622),(1542,47832447049754),(1543,1630397080533745738),(1547,1049465171444301974),(1548,15101018170),(1549,12483035194),(1551,1040450275608232111),(1553,846820507706706249576388157522),(1554,43433863667738),(1555,1053962723422486682),(1557,118209782366383),(1559,31738066224962816346284066),(1561,118210855952538),(1565,8634112154473641828406),(1569,96768768680081),(1570,11812593815),(1572,6510313560),(1573,1540347076943732806),(1574,990912328639144093),(1578,9298140884736309698590),(1579,53332220174353),(1582,14430126223),(1587,9298086833846011830353),(1588,7600761199081552486428),(1589,96768767614991),(1590,175937632559150),(1591,9298194954321929101383),(1592,12349530255),(1597,213862125977699),(1604,124806650757288),(1610,1139531115805499549),(1614,127558852731046),(1615,120410617364555),(1616,1040432681274720431),(1618,1585335794821455960),(1621,8375664084311025746090),(1623,1053959970750283865),(1624,927840490828922958),(1625,8486430115490425069607),(1627,8265123242997524987979),(1628,2312442300355490579888528234397719),(1629,2312442301262406305528384630046738),(1630,68725987041360),(1632,1035926881885814886),(1634,1396163716931960863),(1638,8265069173412978876431),(1642,96768768680078),(1644,86446460955412531392208922),(1648,67133518563449852033142546417290903586),(1651,113811735838895),(1654,111829881547431942942285874),(1666,50031738740750),(1668,113811266068646),(1672,108202661326189092844003375),(1676,113811198918822),(1678,12322780866295170981919),(1679,8043708243432174264408),(1680,842273747780182166),(1686,9298140877039728304144),(1688,25233760344),(1690,175938773844124),(1697,539769061058762446553242501160),(1700,108203104088588605979025455),(1703,7600896314764337471503),(1704,8080367511959618904086),(1707,927825092632322126),(1709,1134990677303369817),(1710,837753100084912186),(1711,1135030265761988697),(1712,9298086840441269624910),(1714,9298140900131283918875),(1721,9298212957725321977899),(1725,1080990919330291919),(1729,1035915336006549520),(1730,9298086840444423774296),(1732,9298167939323516878878),(1733,9298167939323516395550),(1734,8855328947281171587153),(1735,13873086573691184054388),(1736,9298212923639857995875),(1737,1008892088639234076),(1740,16107307055),(1742,702640715096104976),(1746,1139531116342124698),(1748,92487031332919954129707026),(1751,177),(1752,1062978719843836079),(1755,856725236946700783730016108570),(1756,109412029908202684592807978),(1757,37782879903088132489469969),(1760,8043708259925788049435),(1765,9298140911124588765262),(1766,1080977163420950543),(1767,1080977170870165519),(1768,138550948626493),(1769,76170370123287036018008080),(1771,12618036865563303231567),(1772,7342541796896791240926692544692264),(1773,846820506821127387566534443087),(1775,7600878292671192621082),(1776,32438747373585),(1777,481918149437284378),(1778,238060374720559),(1779,711652309981650974),(1784,6510272592),(1785,1053962173465026702),(1786,8634058125026035843231),(1790,14905446625006609326090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc444185cb0045 0xc425288028047 0x19c436c40238046 0x1060ee806a8063) (w 0x1866b285c91809 0x3122068c1490495 0x42634084570352 0xcd458c88090719)) (q (w 0x375c139882d05b6 0x204c3f783a70d16 0x3f404b845108a6 0x27946a88457068a) (w 0x4240a38d5f1be2 0x2b0435380bd095e 0x21e42de86990bd2 0x2f240a341098f72))) (q (q (w 0x1d6c2288681074e 0x42442e811b08f6 0x33406185c90efa 0x2f45da85bd0d32) (w 0x336003802300c2 0x4261e28da50ef1 0xbe416b83dd097d 0xd1422883a704e6)) (q (w 0x37c44f28d3108ae 0x10fc0848147083a 0x2b0437786a70186 0x2f45da85bd0d32) (w 0x22e4066802300c2 0x3f443e4061819a 0x18444140c3860a 0x2b433f4061819a)))) (q (q (q (w 0x21404b8118819b 0x96c10f81728213 0x466056815d1856 0xec0ff413180d6) (w 0x2d8c0ae81728077 0x124406385c682a3 0x31e0ae8c2b040a 0x9720b3c5cb103d)) (q (w 0x5460ae8151043e 0x18ac0428dcd00d6 0x16f42f481010072 0x5ce03085c90046) (w 0x219c425841b0fd5 0x6a631588290f6a 0x6b63f5819310b1 0x18ac2de85e90d7a))) (q (q (w 0x196c3f5416782ce 0x6a40b341d9828e 0x1845da85c902e6 0x14a41c589f282cf) (w 0x16542be8579040a 0xba413981b5074e 0x2d0c594837d05aa 0x279456384570702)) (q (w 0x1a9c02c8147083a 0x5ce2de86991582 0xe4315808509c9 0x6a62de85e90202) (w 0x1c441028b2510f5 0x135458c806b0352 0x17a4080803902e6 0x2ed42e481670b7a))))) (q (q (q (q (w 0x22e403080070046 0x13a403541738b92 0x59c2e4808501ca 0x76403081730c56) (w 0x16f42f480610b92 0x1643e9416782e6 0x374a063c0c700d6 0x6ec04989e50076)) (q (w 0x22bc3be80c7028e 0x21bc07d85cd10ba 0x213c68280390f72 0x17a456086a70cba) (w 0x1a4a063c62b0b7a 0x220a0b9c3bb0bbe 0x1840b38bb5018e 0xec586875a818f))) (q (q (w 0x324048808b0efa 0x18ac32e80c70fde 0x1ee44278d051582 0x2ed4030816710de) (w 0x31e1e283128077 0x2c946f1863d1b51 0x373403541679112 0x17a408080390232)) (q (w 0x4661e283130b7a 0x21401c8151080d 0x17242de85e90202 0xf3a0d4c62b01f6) (w 0xb5443083a7108a 0xcd44468a2f0b62 0xe42de869901f6 0x59c43d41bb828e)))) (q (q (q (w 0x6ec58c806b0f6a 0x4640a380930352 0x16f431585e90202 0x96208cc2470b92) (w 0x2c9410280130de2 0x2ec1be84d510fe 0x2e5c4168737073e 0xe40a8806b0096)) (q (w 0x17a404288830202 0x2ed408c85bd0c56 0xec0308023000e 0x14a40e486be8233) (w 0x16c414487090666 0x2a0c15884d50676 0x7641e286d1092e 0x8c01d80fb0b92))) (q (q (w 0x17a40428ac10cba 0x1c08c862b0b7a 0x17f4169416780c2 0x1b4424b8a8309aa) (w 0x1df40a3875b078a 0x1fbc06480970116 0x18ac0428167100e 0x18401180070232)) (q (w 0xe045f9403b8076 0x177c09a4061958e 0x21942e68c048233 0x32c353811902cf) (w 0x1e8c3fb8ac1019e 0x10aa0d4c4a50ff6 0x1fdc0b381bb9786 0x129407d81a91b82)))))) (q (q (q (q (q (w 0x40401c815082cf 0x30942f4808500d6 0xec0b385bd0c56 0x6ec60d41518046) (w 0x54425287f70fe6 0x339c03541518076 0x3094004806a82cf 0x1fdc60c842e8013)) (q (w 0x6a62528ac10d4e 0x196c36080cf1129 0x6ee01187f70fae 0x2474201846102e5) (w 0x1a5402383270966 0x5ce2de85e90202 0x54601d81510351 0x6a65058cbb0499))) (q (q (w 0x224c44a80d10bb1 0x34606780cb0352 0x117434e841707c9 0x72408d87f88393) (w 0x344315808b0e86 0x2f4c1588dd1053a 0x1e8c3ff87f70fae 0x197421a893d0ff6)) (q (w 0xec2d480071582 0x19745de802302a2 0x6ea0ecc03b1582 0x7640a38bbd17a6) (w 0x10d432e85e9127a 0xec0a88ac10b7a 0x1ac1a588a282a3 0x1fcc55d883d1632)))) (q (q (q (w 0x9cc6eb82d505b6 0x115c1c08451074e 0x1fe43fa80b11be2 0x13043ff87a30ff6) (w 0x2f4c2de86990d4e 0x51c05e8ac10cba 0x1cc56c80d48163 0x10fc061887d0052)) (q (w 0x13a061cac10cba 0x114c23d804f9ba2 0xadc03540d5866a 0x213442d8b19074e) (w 0x30c3f980d509aa 0x2f406681470162 0x8c0a8803b0b52 0x16f434c87ff0f46))) (q (q (w 0x353c09840b1800e 0x462061c039018e 0x1843f98047808e 0xe52063c7a30ff6) (w 0x243f980bb10c2 0x2b0435380c70ff2 0x30c0a380930072 0x3ec2de85e90202)) (q (w 0xd2c24840098c56 0x2b0432e8bd31112 0x11c58c87f2818f 0x1ac60d87a30ff6) (w 0x51c0498009018e 0x2c431581010186 0x2b042de86a70bd2 0x3ec0a880230076))))) (q (q (q (q (w 0xcb2004c7a30ff6 0x266c1b9833f0052 0xec2528008808f 0x111c03c88b68013) (w 0x126407380b1896a 0x2143eb87a30b52 0x129c1f58c190fe6 0x19fc3408a8509aa)) (q (w 0xec00383c50da2 0x240118151087e 0x282c65d40c3817a 0x12d449e829d00f2) (w 0x25c066c435033a 0x8c01d80c3028e 0x1c3ff87a30ff6 0x18ac061c0090fae))) (q (q (w 0x23ac241876481ab 0xb4c3fc833311ee 0x125c3a18417086e 0x135406a80850116) (w 0xec01180070da2 0x1e00487d702a2 0x30c0038c0d028d 0xec25280090fae)) (q (w 0x2602e8058800f 0x8e1698a730369 0xee07f80bd1479 0x3272061c1c91059) (w 0x12c42d940d582c6 0x4c620c838481f7 0x2e82058c0b10c55 0xb541758d1d0676)))) (q (q (q (w 0x104c1df85f482a3 0x222c01d41bb881e 0x7660a188ce8077 0xcd4030841d0075) (w 0x77616981ba8077 0x13ca0f4c43b0a7d 0xdfa0fbc4dd09b6 0xf541dc41ff8ace)) (q (w 0x21e2108c5710ada 0x235210cc8470392 0xa4c465421f863a 0x31ac128420b8416) (w 0x8c621a893d088e 0x4c211dc3d31891 0x175416f41319026 0x204211fc0970122))) (q (q (w 0x24f412882130412 0x52c1274251886a 0x6842ee8dfc84b3 0x3f447488e5004e) (w 0x1034011426b8122 0x8e0da82e505a6 0x18c212cc64b04b1 0x1614034426d8a8e)) (q (w 0x1fdc217880684eb 0xa4e1c0806284f7 0x2b24197835511d5 0x1f844c08c48852b) (w 0xabe6e589e48553 0xb7435a84cf13f9 0x27942c9883d06c2 0x24dc28e8df1083a))))))) (q (q (q (q (q (q (w 0x1a742c942b38b7a 0x105c3838898856f 0x1d6c489884e8577 0x361433c87808587) (w 0xe9c64f89fc858b 0xb2621a86e50ae2 0x201c3b28d5d11ed 0x1fcc6ae8c56859b)) (q (w 0x315c3b442d78e3e 0x1d1a16fc7151b26 0x25ea170cb591bb6 0x361416f8d5b08de) (w 0xaee15d868885bf 0x1aa0cbc19700d5 0x174035415d82ba 0x5860b0806a80bb))) (q (q (w 0x1aa172c91500d5 0x7d403541d783ae 0x66e0e0819a83eb 0x1aa0efc1df00d5) (w 0x14c035415f82be 0x74e0e9806a80a7 0x1aa02fc05f00d5 0x294403541f383e6)) (q (w 0xba64d8806a85cf 0x1aa175c97300d5 0x70432942ef9392 0xc0e52d806a8603) (w 0x1aa186c91900d5 0x30ac035430f91f2 0xc964cf806a8637 0x1aa196cc4500d5)))) (q (q (q (w 0x33540354331911e 0xcfe655806a8677 0x1aa1a3cd1900d5 0x12e403541ed83da) (w 0xd460e089f6869b 0x1aa1a9cc1f00d5 0x121c03543238646 0xd864c3806a86ab)) (q (w 0x1aa1b2c83500d5 0x328403543739b62 0xdfe3fe806a86ef 0x1aa1c2c99100d5) (w 0x2d940354389977e 0xe36429806a8717 0x1aa1c7cc4300d5 0x37d403543919246))) (q (q (w 0xe76366806a8737 0x1aa1d7c76100d5 0x20cc035437186e2 0xeee684806a876b) (w 0x1aa040c08100d5 0x54c03541f183e2 0xf3e2b0806a82a7 0x23220aac15500d5)) (q (w 0x147c03541c18382 0x4f609e806a87b3 0x1aa118c23100d5 0x2403541ff83fe) (w 0x1ae16a81d88013 0x8142c1850907fd 0x32bc25d8a9b011e 0x1a6456086ef028e))))) (q (q (q (q (w 0x1e620ecc7550b7a 0xf962e483e1800e 0xf943c284a50f39 0x227c16743e5800e) (w 0x4c086810f1b1a 0x1a9c15a81e10082 0xb3e560802b0cba 0x16c416a89711895)) (q (w 0x1844468a2f0d4e 0xaa1fac41d066a 0x2162015cd99021e 0xb3e1f28339059e) (w 0xef2011caaf0045 0x134404a83d5171a 0x34441fe82730b4a 0x258447186990dde))) (q (q (w 0x15b204ac6470c92 0x1021dec4e109b6 0x38c60043d58026 0x1fc158440384aa) (w 0x2b0432e879d0eb6 0x101e088851280ff 0x2bba0d7ca33035d 0x36434f440b873e)) (q (w 0x103e22b89e2881b 0x1b7220cc7dd10e9 0xb3a20dc34507ba 0xae00387990056) (w 0x1ac06042cf8b96 0x32408d877880d7 0x1fa064c02b1006 0x200c16780c9094a)))) (q (q (q (w 0xb3c203802a80ff 0x172403fc07f0057 0x1fe2e6807e8193 0x357401785af097d) (w 0x19741588dd1021a 0x1fe406488071582 0xbe03f80070f0a 0x93c14c81e51971)) (q (w 0x197415884910496 0xb3e260864b1582 0x312215bc2dd056d 0x363c3e687c50836) (w 0x3744145810d1ab6 0x217443c82b1051a 0x2b04377865d0f72 0x2ef41f2802f0192))) (q (q (w 0x106e0178ac10cba 0x106a203c0c9080d 0x3e43e2407f80fe 0x3744145810d1ab6) (w 0x21741588491051a 0x197403f84eb0f72 0xbc1f280c91582 0xbc560865d177a)) (q (w 0x112a017c3e5080e 0x1a64260864b00d6 0x2b743d2406b8b7a 0x32601787ea80ff) (w 0x1c01780bf0f05 0x59c1ce8346817f 0x5c07cc0a702ba 0x5a145c02f07c2)))))) (q (q (q (q (q (w 0xbc262439d805e 0x3ac0d5878c880f 0x5fc2e4879d0d3a 0x1740ef841d03c2) (w 0x240ae814702ce 0x1c3c284070516 0x2fc145800707de 0x362a05fc40701f2)) (q (w 0x43c07140eb8b9a 0x51a07cc0a7009a 0x123442c85cf07ea 0x59e06483e1014e) (w 0x59c071810f1b31 0x2fc1f080a71802 0x44402741678192 0x3241f081670b96))) (q (q (w 0x3662027c3e100b6 0x26543b74167822e 0x1fb43e28a6b0ff2 0x105c2268a7d0702) (w 0xc4c18b8a4701b2 0x300405f813f0856 0xc417f41ab814e 0x106440b82ed069e)) (q (w 0x9c4148828d10ea 0x34c41a28803030e 0x216420e89e51be2 0x21ec0b381ab028e) (w 0x1bbc2de8937009e 0x179426085eb1582 0x300405e80bf086a 0xc61f080c9014e)))) (q (q (q (w 0x55c08689b704c5 0x97412b877903d6 0x2c946f18205051e 0x29c43d84d51006) (w 0xc40538c01017a 0x32402780bf07c2 0x1c519835a8063 0x13c357875c809f)) (q (w 0x2b0432e8785017e 0x2ef43ce404f800e 0xc4560865d0b92 0x1c72064c0070f0a) (w 0x6ae017810f1466 0x1f5c0d586af0ec5 0x2fc560865d005e 0x173401841ab8192))) (q (q (w 0xa2e053848c84e3 0x1fe403085c904f5 0x32414581470062 0x1860d585bd126e) (w 0xa3608887a901c5 0xac4087829103f9 0x2fc5f985c90806 0x29c600828d00c2)) (q (w 0x2b0432e80310192 0x1cfc49841fd8356 0x2fc0fe813912b6 0xa34030828b028e) (w 0x3240d580a71802 0x172401840618062 0x364106826e83fb 0x1640fe827b100e))))) (q (q (q (q (w 0x29c600805b04e2 0x6ac2de89370192 0x2c9446a80b484e3 0x7f443f88791ae6) (w 0x135420e8273074e 0x2ca418e85bd0d32 0xdf4158829105aa 0x300405e81470272)) (q (w 0x2fc0308ac10cba 0x16c02c8271014e 0x215a05ac1ab0192 0x7f42e6885d124a) (w 0x300405e8271016a 0x32405f8061014e 0x1e72018c1ab0062 0x137c3cc85c90fca))) (q (q (w 0x1e3a030c0070062 0x1e0038061009e 0x1fba027c02f002e 0xa4c3e240618d3a) (w 0x2d601884df000e 0x2fe3e7855d00c5 0xc405f80b510b1 0x7aa003c04f000e)) (q (w 0x1c2e680070b96 0x16c05484e4800f 0xae01583e08063 0xf62027c0ab0c41) (w 0x20f41a540b582ba 0x1cfc5e982910cae 0x3262e4802a817f 0xe7209cc1250309)))) (q (q (q (w 0x14c382804102ba 0x2e92029c02b07ca 0x2b0432e86a7093a 0x4340a381ab800e) (w 0x42a0f5c39d027a 0x7f66a880850672 0x16141bc427181b2 0x9ee3fc885d0522)) (q (w 0x1a2413d82710589 0xe74003813d028e 0x287c4a2413d83d6 0x9ee003865d0d4e) (w 0x3240f5813d1582 0x37c2029c3e500a6 0x209c398813d870e 0x147405f8b5083d7))) (q (q (w 0x2b0432e86a70dfa 0x1e843f187e10fb6 0x1c015802f0fae 0x43c6e882b0805f) (w 0xac2e48ac10cba 0x51c503809e817f 0x186404e810d0356 0x135c01585c9017e)) (q (w 0x2761f28053005e 0x29c04fc3690215 0x2fc04e82df01b2 0x17242de893701d2) (w 0x14c01780070056 0x1abc3bb409d87ca 0xb3405e8de31002 0x29c087804d1ba2)))))))) (q (q (q (q (q (q (q (w 0x44c0648ac10cba 0x3a62c58ba4817f 0xbec1a583d30ce1 0x1cfc14885b70ad6) (w 0x3a442e820b0b0a 0x61c293831d0642 0x207c42a89c710ae 0x19743fc88510f5a)) (q (w 0x238c56086fd0dde 0x10d437285c10da6 0x37843bb40e9800e 0x37843b441ab8e62) (w 0x1abc38a420b8e46 0x6ac0c3820b0086 0x13043198ac10cba 0x43416b4043800e))) (q (q (w 0x27a0c3c00704d2 0x29c0c3804301b2 0x27407480bf0192 0x10e1f28053005e) (w 0x17240a387c913c9 0x16f449b804f0056 0x6343fc409d805e 0x2b0432e809f8056)) (q (w 0x17242cb827a817f 0xbc02781470056 0x1c2de89371582 0x14c02180bf013a) (w 0x22041f2402f87ca 0xbe01783e5073a 0xaa021c6710695 0x6ba017c02f0b9a)))) (q (q (q (w 0x20b2027cac10cba 0x14e40f876911ee 0x251204ec0ab0cfd 0x2fe560865d04e2) (w 0x434087804f05ad 0x2fc4a283e5000e 0x1a240a38ac10cba 0x364086802f013a)) (q (w 0xbe06483e5080e 0xbe01788fb0055 0x43c560810d04f5 0xf94017802b0b92) (w 0x104c0718c32809f 0x1c07c8d1f082e 0xbc0278ba50156 0xf942038ac10cba))) (q (q (w 0x3e42e4849c813b 0x1a9c017802b009e 0x1c1f284071582 0x197404f809d028e) (w 0x1e01585cd1582 0x3542015c98100c1 0x994003402f8d12 0x2b0432e8c6c809f)) (q (w 0x1740ff4061800e 0x2760038197066a 0x75a04fc365000d 0xd5400582891646) (w 0x2fe003819708fe 0x27f41a182970db5 0x205c15880c98536 0x1de443d841917fa))))) (q (q (q (q (w 0x19743f587b510ea 0x3662e088e31582 0x25442ba854f0b89 0xaac59784851b4a) (w 0x16a406c800701b6 0x2fc2071c17f00c2 0x2cbc2428da50d8e 0x1c06d82ab192a)) (q (w 0x16a407180d901d3 0x197425b817f00c2 0x1a071c5cf1582 0x87c22a40f99546) (w 0x132c43c418790ea 0x6ae10e8006831b 0x1a0d7c221000d 0x65400341ff8546))) (q (q (w 0x65e0cb8006832b 0x1a06dc0db000d 0x9f400340dd81ba 0x35e06b80068417) (w 0x1a10ec27f000d 0xa14003421f8506 0x99614080068443 0x1a134c2ab000d)) (q (w 0x13c0c74271850e 0x86e027821a831f 0x62a10bc04f042d 0x88c003418b809e) (w 0x6460c880068447 0x1a13bc277000d 0x21ac003427b93e2 0x9fe442800684fb)))) (q (q (q (w 0x1a140c2eb000d 0x13c40c42838602 0xa1e5e88006850b 0x1a145c30d000d) (w 0x3134003428d861e 0xa461d98006851f 0x1a149cb01000d 0x187400342978c2e)) (q (w 0xa8e4b380068537 0x1a155c9a3000d 0x26bc00342c5934a 0xb5e46e8006859b) (w 0xa82175c33f000d 0xd400342a1809e 0xbb635c8006806b 0x34a17fc34d000d))) (q (q (w 0xd4400340d3809e 0xc3654a80068603 0x1a187c355000d 0x1eec00343179446) (w 0xcfe1b980068643 0x1a0edc1db000d 0xa9400342a7854e 0xd362a68006854b)) (q (w 0x1a1a7c37f000d 0x2ad400341b18362 0xd56514800686a3 0x1a1adcd21000d) (w 0x2564003436595b6 0xdce553800686d3 0x1a1bcc391000d 0x13c46d417982f2)))))) (q (q (q (q (q (w 0xe461d7800686ff 0x1a07ac0f5000d 0x2acc003437186e2 0xe0018006873b) (w 0x1a1d7c3e7000d 0x8e400340818102 0xece3ac80068473 0x1a1f0c495000d)) (q (w 0x7c400343e594ba 0x54e0a9800683e3 0x1a078c0f1000d 0x1d1400343e79332) (w 0x3be077800687eb 0x692003c00f000d 0x13c221400f809e 0x33602780cc834b))) (q (q (w 0x6a2058c04f0161 0x13c13541a9809e 0x34602780d084d7 0xb3a201c04f1975) (w 0x30ec2b8404f809e 0xb3e048807500ee 0x101e3f7876b0ec5 0x220c32d80970199)) (q (w 0x1fac3da886710ea 0xe62066c4c10c22 0x216220dc3930416 0x1fac3cc8097020a) (w 0x7cc1c7442d828e 0x38c003842c83e7 0x1fbc106876281c7 0x260048002871f)))) (q (q (q (w 0x1e62071c09f01c5 0x130430880390202 0xdf40378450885b 0xe2a037c2f3077e) (w 0x1ebc132438b83ea 0x51c20e8c22885f 0x30ec1d487ee8867 0x105c34b862a8753)) (q (w 0xefc1c087c5095a 0xe1417981b506fa 0x8343ce438580ba 0x10ee32d826f0873) (w 0x18441c28147080e 0xf456084c10d4e 0x6721c2c0e300ba 0x38c2e48385141e))) (q (q (w 0x101e2e480e2870b 0x1e541fd84050f2d 0x51c20b81010822 0x12746c28039001a) (w 0x7d40f9833b065a 0x13043088ac10d4e 0x158a202c4350dca 0xe0443c887f045e)) (q (w 0x104a117c7c511ee 0x8bc20b819f07aa 0xcb40cb817f182e 0x51c32d8438845f) (w 0xe3c6d7826f045e 0x18440718407080a 0x2f406d83850982 0x2ff4064422f832e))))) (q (q (q (q (w 0x6743b7881715b2 0x21543d68857138e 0x1974471822f0fc2 0x10bc06d8ac10b82) (w 0x6d2064c19702fe 0x174309803d0df2 0xf0c2cc857e845f 0x8be1c5822f0282)) (q (w 0x1a641c985810865 0x1354064822f0b7a 0x8be0cb80e303e2 0x18441178cd90fc1) (w 0x51c21780bd0982 0x65c26a80c90726 0x8be04b82308193 0x14cc197806f0369))) (q (q (w 0xe046d7856280df 0x145c03781471be2 0xf42e48553026e 0x14cc1978197044e) (w 0x7c4064820b00ba 0x271c164403d81c6 0x364443c406f90ae 0x1b942b885c90b0a)) (q (w 0x309c1d3843512be 0x5fc071806f007a 0x3241058205032e 0x207c5a08728807b) (w 0x10cc3f0878f10aa 0x106c1d38147179a 0xbfc0f9838b184e 0x3241058277007a)))) (q (q (q (w 0xf6071819709aa 0xc0a064c2a51471 0xf601e81f19b5e 0x75642e81d51059) (w 0x1304308843b071d 0x2040ae825283e7 0x87406482ad0526 0xc8418187d1052e)) (q (w 0xf2040c19703da 0x105c2bd40c98012 0x8140cf806f1422 0x57418d83d90082) (w 0x10d43728ac10d4e 0x309c1d3817f0b92 0x1be0408a9d0102 0x1be037815d03ad))) (q (q (w 0x172411182ab0479 0xa5c593826483db 0x1bc0f087d103ea 0x32404084d503da) (w 0x972037c03d01c6 0xc0c105815d065a 0x3d2040c03d00de 0x2b0435382df0142)) (q (w 0x326245876e8143 0x2c8c05082890439 0xc6c20381d50192 0x1f4438281f5052e) (w 0x2406d808103c2 0xf4071806f02ba 0xc3c2e1833e8013 0x37cc1dd403d89ae))))))) (q (q (q (q (q (q (w 0x2401e806f80ba 0x9a406c403d9b5e 0x8bc3cc40818b52 0x1bea050c1470fd6) (w 0x104009c01304f2 0x8140508041921e 0xa2c0bf808104ca 0x2e2c004803d09ae)) (q (w 0x87a01ec4c10cca 0x199401e808181da 0x51a01ec5cf0982 0x1e643f5800711a2) (w 0x1ba01ec03d0982 0x65c037c49103c2 0x1c44e40a18012 0x37ca064c7990fd6))) (q (q (w 0x184181834703a6 0x1f6a050c0a10012 0x3663f387df1b72 0x21d44258db91051) (w 0x5fc0cb80e390f6 0x28400485c10da6 0xe400981de81db 0x18444838101028e)) (q (w 0x4e2de86950982 0x322076c0ed03e1 0x2f407684c10c22 0x65c07c403d807a) (w 0x3d626b828a81db 0x9920aec5c90079 0x2ff456e41d3840a 0x213c15884cb026a)))) (q (q (q (w 0x1eac42188471092 0x130433287df103a 0x17044718ac10d4e 0x2344020814683ab) (w 0x7b6260849103c2 0x126c0d186290315 0x161406c82bd026a 0x1f8c3f487db0fde)) (q (w 0x130430881d503da 0x17043698ac10d4e 0x4d45fe860281b3 0x1e543ce87891386) (w 0x3643c1877f0f22 0x17044718ac10d4e 0x184050800902ba 0x52410d824a81b3))) (q (q (w 0x2c456e863f0122 0xac409a8bd315b2 0x1eac4218847109e 0x13043258665103a) (w 0x6a2058cac10d4e 0x2bd428e891d0aca 0x21e443f882d064e 0x130432587b910de)) (q (w 0xbfa0a4cac10d4e 0x72405e819f0676 0x1a7420b841d028e 0x7840d382890292) (w 0x130433284910562 0x10744a140b18162 0x147434e891d15a2 0x1f6c3f7832715ea))))) (q (q (q (q (w 0x2c43f187e90fbe 0x1a0a058cac10d4e 0x31244f2849f15ea 0x31543c483571b6e) (w 0x36405887910f1a 0x2b042de86a70d2a 0x184050800902ba 0xa6406881728163)) (q (w 0x6a404b85c910ba 0xaf40d382851b72 0x184432586d30922 0x32dc26085c1123a) (w 0x210440f8857033a 0x1e3c42a88510f5a 0xf400480b10fc2 0xa2a01ec0610142))) (q (q (w 0x2c600484d70142 0x2c418680f101c1 0x2c601e8009032e 0x20ba068c1eb1071) (w 0x36640e8727027a 0x206c070c41d0e19 0xeb4359413d8f4e 0x177c2e886730dae)) (q (w 0x2bd415e851d123a 0x36409e83270ebe 0x130430881bd01a2 0x17043698ac10d4e) (w 0xa5a06cc4350dca 0xebc18d804103ea 0x3644ae86668083 0x2404f80b50082)))) (q (q (q (w 0x10605080b1007a 0x207c48e82bd001d 0x210442b89c7196e 0x184436980410f1e) (w 0x2c405084c10b82 0xc6c1ce400f8012 0x2c426a800f0446 0x3b2004c03d0012)) (q (w 0xc2c355400f81ba 0x114422b841d13ca 0xc940428019002e 0x240a980dd028e) (w 0x54c00780dd153a 0x5fc46a40198012 0xa241d98287063a 0x6442a8857033a))) (q (q (w 0x3e0048153001e 0xde40ed80670661 0xd8402f81b90ab6 0x135c0cb833f01ea) (w 0x24007806f0033 0x21d43878828807b 0x51c2e4841d1096 0x9d443f404182a6)) (q (w 0x274c08682c280bf 0x17c19386b315a2 0xabc0ea83b10752 0x1a9c4b581470082) (w 0x10d437281bd1582 0x1002020c1530032 0x207c16e8ced0762 0x1f8442a884110ae)))))) (q (q (q (q (q (w 0x10d44b586e50082 0x3c00c8147007a 0xcb2007c00902a6 0x2406e83251b5e) (w 0x54c1c486888033 0xce41f3403d81ba 0xf40fe4041810a 0x2406e8153028e)) (q (w 0x3041c4874c807b 0x54c0a3843512d6 0xb7402fc7e10012 0x6401e8855103e) (w 0x2406e8153028e 0x135410587108033 0x54c0088325007b 0x64030839b05de))) (q (q (w 0x10ba033c009001e 0xce4085882b040a 0x2c600489d10143 0x347c37a81130611) (w 0xf42de8699083a 0x51c4e880b101ae 0x19c00c800f02a6 0x2bca007c00900c2)) (q (w 0x19434c87290182 0x215c40f82dd0b7a 0x3c3f088551082 0x640048153028e) (w 0x22007c06100ce 0x1a24624403d8142 0x35c24e89d30226 0x1a9c0a38017007a)))) (q (q (q (w 0x19c00c800f1582 0x17a00cc00902a6 0x217416e89f901ae 0x6442a881f033a) (w 0x54c0a38067001e 0x167c45a400f8012 0x238c1d8870f09e2 0x215c2e0839d0996)) (q (w 0x215416e884109aa 0xdc400440199062 0x17bc2284009801e 0x3e179837d02ee) (w 0x1734007818710f5 0x27402e80f902fe 0x28440c6400f8012 0xa2413282050592))) (q (q (w 0x2b0432e887b0562 0x172c2e684350dca 0x5fc0cb8c27074e 0x3e004800f01f2) (w 0xf61ca87c10369 0x17e23a83c308a1 0x17c575805d0079 0xf140f7403d8012)) (q (w 0x3343cc40618012 0x1840a385cb0b9a 0xe42007c009001e 0x18626b85cb0b9a) (w 0x1ba032c5cb0011 0x19e004800f00c2 0x1704369817f01c5 0x3c03385cd00c2))))) (q (q (q (q (w 0x37cc1a3400f8012 0x8841028a8680cf 0x2b0432e82b10512 0x3c2e584350dca) (w 0x242e6800900c2 0x51a037c007001f 0x194007806f019a 0x3e00485cd0f32)) (q (w 0x10dc17981770821 0x21432d8771028e 0x1962de85e90c56 0x2402e87eb0f32) (w 0x2d5a02ec00f017a 0x196c01c814705e6 0x16f42f480bd0202 0x1743cc81970fd6))) (q (q (w 0x17600485cd001e 0x17a431586bd0325 0x1fac41487990b7a 0x2f400485cd00df) (w 0x1faa02ec05d001e 0x17a4080803900ca 0x242e687990b7a 0x22032c00f017a)) (q (w 0x3c03280bd00de 0x22032c0090b9a 0x10b4033406180c2 0x2f400480610b9a) (w 0x186032805d001e 0x3c05e80f50025 0x1e64032806100ba 0x1e72009c0090b9a)))) (q (q (q (w 0x1734064405d9476 0x16f42f480130012 0xc62007c00f017a 0x220c08a811115b2) (w 0x172c560865d0dde 0x54c0a380090b9a 0x2b646374013801e 0x9bc2608bf90cca)) (q (w 0x216c08883a70082 0x2fc02f84d50b96 0x51c00480dd007a 0xf6009800f02a6) (w 0xb9c10e820514a9 0x50c0ed81970406 0xce408b85cd051a 0x240cb80170606))) (q (q (w 0x4540044041801e 0x814388405f801e 0x192c0a38735049a 0x54c02f87eb0982) (w 0x10426a803d0026 0x3e00485cd001e 0x3a009c9330339 0x2600485cd013e)) (q (w 0x22007c007028d 0xf60cb84d909de 0x1a4417b816d0659 0x130446887ea8083) (w 0x10402fc1470f32 0x2413b803d05fe 0x13043328081085e 0x18606987168083))))))))) (q (q (q (q (q (q (q (q (w 0x104032c4d90769 0x19e07c81970012 0xbfc0aa800d05d1 0x19c217800904ee) (w 0x5840eb40678082 0x1040338239071a 0x65c03240418012 0x2201ec009007a)) (q (w 0x19600483cf0be6 0x21408080390029 0x1e642de862b0bd2 0x58419182f702f6) (w 0x19e0048041017a 0x51c3f58c0d0f31 0x19e02080bd00ce 0x2af4191855f0501))) (q (q (w 0x7cc0a3406f876a 0x10405e80db00de 0x2401e80670b92 0x20620b87cc80df) (w 0xc8c283855f06a6 0x1e3a04ec00900ce 0x1e343c48d8b00c2 0xf646ef877f000a)) (q (w 0x10405e80e702c2 0x19c2e485cd00ca 0x51c0378009007a 0x2740a381f3013a) (w 0x10405e80670b92 0x1062af82e4807b 0x58418181df001a 0xf601e80670012)))) (q (q (q (w 0x440bc4061813e 0x64426c84ff0366 0x2401e815f032e 0xddc175870280cb) (w 0x1940eb834f0fa2 0x2401e806102be 0xda4020832c80cb 0x57c030806504fa)) (q (w 0x265a01ec009007a 0x22020c85d13f2 0x12d2004c03d127e 0x10d449e824b0796) (w 0x1e6407286ba807b 0x9ac08040618012 0x70c4514065888e 0x18ec0d2856c80cf))) (q (q (w 0x640880010b12 0x2e02037c5c900c1 0x205c4fe83430ba2 0x1144498070813b) (w 0x124403284ab049e 0x16f42f487b910de 0x27e0a58435127a 0x16f42f4890100c9)) (q (w 0x31a032c5c112a6 0x13d427b84dd025e 0x21404885b905aa 0xe40a585c111c6) (w 0x52c28d8065049e 0x2860048435127a 0x12440388893049d 0x24f441087a70956))))) (q (q (q (q (w 0x2c6022804b086a 0x2c40508cc5028d 0x27c0a58435127a 0x2428d806500de) (w 0x2d6183807e8143 0xac40b284930b46 0x217c43c8cc10b0a 0x197437780a10f62)) (q (w 0x1841aa806f1582 0x2d42d240a189ae 0x197437782b10b46 0x24f40e9824a816b) (w 0x52c0ce84350512 0x28600480a10f2a 0x63a05fc4ed0b45 0x15b405f81cf004e))) (q (q (w 0x1c43128639042e 0x404451807303c6 0x1f8c3d0851b088e 0x1bbc2de85e90982) (w 0x1b942e089531582 0xc7448e40bf886a 0x8541cf87df06f6 0x2fc01c8bb7018e)) (q (w 0x28cc32e871d17a6 0x1e0c3f785851582 0x2843d087e30fce 0x28603780610012) (w 0x6240c1836304a1 0x132c1128bfd0106 0x238c3dc886f10fe 0x24f40a584ab0b82)))) (q (q (q (w 0x137409940c1886a 0x132c6a485dd17fa 0x19416781890306 0x254c223890111d2) (w 0x12ac37285c111c6 0x32621a893d0296 0x1b2434682350771 0xf44183850d0d8a)) (q (w 0x92424985a312be 0x161456086ef028a 0x20440b585a2819b 0x33425581cd039e) (w 0xb3c4ab80c6819b 0x10d43728ac10dde 0x92c09680c90b0a 0x10d449e80c1049e))) (q (q (w 0x79405a40c18296 0x21e4064c5850922 0x2b0406087b110be 0x9401040c18012) (w 0x23a440b89fd0a7a 0x15b425582131022 0x1e744e1814b17fa 0x1e443ca83fb0f2e)) (q (w 0x170447180c10efe 0x8621a86e5127a 0xd242a840258012 0xdfc11686ff0b6a) (w 0x17a4080874900fa 0x1b942b686fd0b7a 0x170447182fb086a 0x1bfa060cac10dde)))))) (q (q (q (q (q (w 0x177c3f0822d0c6e 0x30402285cd06fe 0x1fa42b682fb00fa 0xea43f78c3b0b0a) (w 0x1e843f187e70f06 0x1bbc47186e5004a 0x28456085c1086a 0x1f603780610012)) (q (w 0xe041d0839f0485 0x2410a80a186fa 0x5fc11c40d38072 0x38e17e823e81b3) (w 0x72a073c14b11ad 0x842076c5c112a6 0x4040488249046a 0x19bc0e3844717fe))) (q (q (w 0x10d437285bd0bd2 0x222444984e681eb 0x24f407a81cf008a 0x13342e0843512a6) (w 0x12441a580710c36 0x146c03e822b0012 0x3643ca885f0f62 0x10940c740d980fa)) (q (w 0x24427340f5804e 0xb5406980b0822b 0x78c08a8a7109ee 0x11401f849103ca) (w 0x18403e822b00ca 0x16f449b814b0a36 0x10d449e85c111c6 0x74a069c00901b2)))) (q (q (q (w 0x34c02e824b03fe 0x2b0432e814b00fa 0x2406c8435127a 0x1f7a069c0610b92) (w 0xe45db8275042a 0x8ac5b580bf0fc2 0x243c187e30a36 0x1f9c03e87ef0b0a)) (q (w 0x2fe03085c901a6 0x9603085c9004a 0x6240c182cf1045 0x254c07681cd088e) (w 0x34e21a86e50b82 0xdec18e8c0f0471 0xe45db8abf073e 0x1fa43c185c10da6))) (q (q (w 0xea42c280c081b3 0x10d437287ef01b2 0x1e0c3f387e30f42 0x89206cc7e91876) (w 0xc7416a852700ce 0x2afc1cf837b06fa 0x8ac0698039176e 0x1f8c2e086d30982)) (q (w 0x1fa461d87830fce 0xb3c3a485dc80cf 0x16f42f484470202 0x13da069c4350dca) (w 0x34c0e381c50106 0x3642d480670696 0x1f9c3c18c3b0fd2 0x238c01287a10fc6))))) (q (q (q (q (w 0x2403080bf0b82 0x1e6c012c07d0456 0x19e4da833c80c3 0xb5403384e3028d) (w 0x1cbc1cf80bb06fa 0x20940308039007e 0x9405e8009184a 0x19e2c280b480c3)) (q (w 0xfc38c872b018d 0x20843d380c6807f 0x136c063407d905a 0xdf416a8a2d025e) (w 0xe404f803f073e 0x1704471851b00ca 0x1f4004862b0122 0x184032862b0122))) (q (q (w 0x9405e8009184a 0x3ac1ac403f8a36 0x2854030c31d0f1a 0x135c01280bd0a6e) (w 0x2ec030837a80fb 0x79c01c8717073e 0x1f40bf80e711d2 0x1e5401280bd0012)) (q (w 0xcdc06d805c80c3 0x23a40bf89090a6e 0x2b0432e84d7004a 0x1e542de869500c2) (w 0x177202ec03f0012 0x1f61a5824b0426 0x1e2402e80490922 0x1a5449e84ab00c2)))) (q (q (q (w 0x1e540a585bd086a 0x2401f877f0f22 0x1762e687e0807f 0xdec3ef831d1242) (w 0xe7c08080390176 0x1f6c38e85e90d2a 0x1fbc6128a330b7a 0x2f4004803f0f06)) (q (w 0x604547403f804a 0x196c0a3862b010a 0x373c05e85bd0bd2 0x9405e84d70202) (w 0x2401f85bd0bd2 0xfc3f5803f0f32 0x1862e480e4807f 0x4046e78009007e))) (q (q (w 0x242e485bd0bd2 0x27fc01f8025017a 0x38c279403f807e 0x238c3da8419145a) (w 0x1cba04fc14b0b82 0x2ee412887509c6 0x86004803f0041 0x27a041c0830449)) (q (w 0x51c02280bb0b92 0x18ac5cb8c250202 0x130430880bd0cb6 0x247c041409f8012) (w 0x1f40e640bb8296 0x192c31984ab0176 0x52c04181890982 0x1e543bf87910f2e))))))) (q (q (q (q (q (q (w 0x9401085a9013e 0x31a010c03f0012 0x1bc3f787e30f42 0x1e0c3158101059e) (w 0x10d430886e50042 0x9401f80bd0982 0x13e441440218012 0x18ac32d8085028e)) (q (w 0x1304308804b0072 0x37340728008804b 0x196c133403f8012 0x1be26086110c56) (w 0x1f605881c70921 0xfa041c1c7049d 0x219c1a5403f8b92 0x7340c485dd0956))) (q (q (w 0x111c048864b039e 0x2426086331202 0xb540a8845a813f 0x141c04040b18012) (w 0x20a405885030826 0x16f4342809f0286 0x184408080bd010a 0x25c0a38d7b0982)) (q (w 0x172443d84d9088e 0x17243cc8021007e 0x2ac40ee403f93a2 0xd0428e85651096) (w 0x2f44338757035a 0x3094480814703ce 0x21404580970922 0x111c41486a70c66)))) (q (q (q (w 0xfc0048ac10982 0xfe2e489ff0042 0xfa040c481028d 0xfe00489ff00fa) (w 0xfc4ff80610011 0x1863258082807f 0x2204fc4c10922 0xfc4e840bb93aa)) (q (w 0x1ed44338066807f 0x2b04248888303ca 0xfc01084eb0012 0x73c0d080f4817f) (w 0x9242b840d3839a 0x13240bf83a7039e 0x18cc30c8547150a 0x36621a86e50982))) (q (q (w 0x6ec0ee84170f79 0x366042800901b2 0xac4150820919c1 0x21bc4278b13046a) (w 0x16144ab806681c7 0x39e0f286ef00cf 0x36407380e31059 0x240405e81e303ca)) (q (w 0x18cc37281010922 0x10d404585e90cca 0x111c2de84c11582 0x20428d84eb0012) (w 0x114c499840e81b3 0x77416383330d3e 0x36401040e3905a 0x32206cc0bf007e))))) (q (q (q (q (w 0x32656087910efe 0x2406c80e78f3a 0x36601f802109d6 0x39c06c807d0011) (w 0xfc01084eb0012 0xf1c20b8b9081b3 0x22c3ad84eb0a3a 0x3ae045875b0792)) (q (w 0xaf417c85d505c5 0x1bcc4278d1d06de 0x78c075873681eb 0x24dc004849113be) (w 0x1bbc26086650b7a 0x18cc00489011582 0x73a075c4470982 0x79403341159022))) (q (q (w 0x2b0437784eb0922 0x130431980091202 0x17a45ff814701d6 0x299406640678b7a) (w 0x19c4108827105a 0x2ffc08089010122 0x16f42f484eb088e 0x1bbc260864b0c66)) (q (w 0x8403e80091582 0x19e06c8009007e 0x2401084eb0191 0x19e033803f0f3a) (w 0xe9c2b8824901a5 0x51c6bd8ae70992 0x24404b81010f6a 0x17a431986e5010a)))) (q (q (q (w 0x16f42608435088e 0x20203ec51b0012 0x1f603e84d91af6 0x3f4040c09f0011) (w 0x1f40048025013f 0x2a3a012c02100ce 0x21404b8147040e 0x840338025088e)) (q (w 0x19c04f806e804b 0x9601280390042 0x25c037c081088d 0x1494040c14700fb) (w 0x84033802509b2 0x84275800901ce 0x2f4c1e64025807e 0x1304332849100cf))) (q (q (w 0x1e84064c135013f 0x1f6c2de89370fc6 0x243f5805d0fde 0x276202ec03f004a) (w 0x2b0437785cd1302 0x1fbc02e8707017e 0x8401f802515a6 0x2ee411480d48043)) (q (w 0xa42012c163015a 0x940a3403f81d2 0x279428e846880bb 0x373c41488591136) (w 0x24dc3da805d10ce 0x9bc00485bd0bd2 0x8202ec021007e 0x38442540bf804a)))))) (q (q (q (q (q (w 0x1b943da81bd10b2 0x17405f8147086a 0xc8469a405d8b9e 0x1d5c22a82610a5e) (w 0x23405e825b0c5e 0x111c1958665010a 0x373c41484c102c6 0x172c0048025028e)) (q (w 0x502012c02100ba 0x9c413d8159032a 0x1efa066c25704ba 0x220c42580d397a6) (w 0x1ed433284910656 0x6f441480d58982 0x9405f84350dca 0x84004805d0b96))) (q (q (w 0x2b740c240258f32 0x6d40fd812080bb 0x2fe01f82d11562 0x33c2ef87b30131) (w 0x2fc425409980e6 0x111c61280bd0132 0x1ed46e7882910b2 0x24010824710ce)) (q (w 0xf3409a409987e2 0x220c42c849117a6 0x19943da88671052 0x2fe2de84c1126e) (w 0x172c04cc0090132 0xe9423b81b481b3 0x40405e86cf07d6 0x2642de85e91b9e)))) (q (q (q (w 0x124204cc0090042 0x220c425810101a6 0x1ed404c88671b9e 0x16f426085e90cca) (w 0x4c204cc00901b2 0x1a841a081010052 0x20a442c883b10ea 0x1a143da88671b9e)) (q (w 0x9400485bd0bd2 0xa6c12d40258132 0x20a4254883a8053 0x242de84c10bd2) (w 0x963cc80250132 0x136405884bd0825 0x2f422380850d0a 0x20a400485bd184a))) (q (q (w 0x38454e884a8133 0x1ed443380991076 0x20a461280bd10b2 0x108c50140998012) (w 0x10643a485d1102a 0x1bbc039851d0132 0xd042238c25126e 0x216443d85bd1582)) (q (w 0x219c3da8dcf1052 0x2405f80250012 0x2c608e89328133 0x28441d38c2701a9) (w 0x2f4c0388639042e 0x2f403985cb1106 0x111c61286650dca 0x91c26084350922))))) (q (q (q (q (w 0x20a43da88670012 0x30606088b4817f 0x21d42e589391106 0x373c43d80bf0832) (w 0x91c04c88670f6a 0x1e6401280090042 0x49402e819c804b 0x4e202ec5bd126e)) (q (w 0x1974353806780ce 0x187c0a781148133 0x80205fc1e500e2 0x3341028a11074e) (w 0x108c11d856e81ab 0x147467086710b0e 0x16f449b885d0682 0x36621a86e5077a))) (q (q (w 0x16140388c7b0ad9 0x8141de80d917a6 0x78c0f28901019a 0x18cc3728085017a) (w 0x275461284910cca 0x12c27584c1086a 0x15a06cc5c90a36 0xd2c03885dd0c3e)) (q (w 0x2202bc90103ca 0x30bc2d140d981b2 0x1bbc2de89370a3a 0x13043328bd31582) (w 0x136428240e18b0a 0x357c2e940e781b2 0x18cc480885d107e 0x215a074c04b0982)))) (q (q (q (w 0x2f4c0708851017e 0x240424880e701d2 0x3094332863300e6 0x91c06c84c113aa) (w 0x8401285c909d6 0x73a06cc0090096 0x1cc02b40e1831e 0x163414c89e280af)) (q (w 0x942e680d881cf 0x18cc48080be81b3 0x3ea074c04b0982 0x16941fb84290846) (w 0x182c1c189851152 0x1b9450840eb8c12 0x31c21a807b00f2 0x794075810301fe))) (q (q (w 0x2946ab40fb83c6 0x1b8445480d50b4a 0x299415a865d0cc2 0xad207fc5c9105a) (w 0x3fc40d841d036e 0x2b400e80148207 0x6ac0a0816305ee 0x9bc144803504ca)) (q (w 0x5f40628941028e 0x3ec05e8103103a 0x1724532882d0a36 0x2427588210f4e) (w 0x122401c89550256 0x2084275800901f6 0x3644168a650f4e 0x84012851b0b92)))))))) (q (q (q (q (q (q (w 0x16940718d56802b 0x299406a86e10dde 0x24d200ec5c9105a 0x65401a85151ac2) (w 0x1d1c00f835b1962 0x1724416808d083a 0x39c3df401f810a 0x51c00e8dcb103a)) (q (w 0x1e9c41080bd003e 0x1c8c04285c9105a 0x284200ec00903ce 0x31c372807500ee) (w 0x3ac00e8101086a 0x13ac00481e303ca 0x20b453287a71042 0x238200ec51b0b92))) (q (q (w 0x1f2a00fc81b083a 0x36c5dc8933082e 0x7c2e4882d01fe 0x3da00fc5c914ca) (w 0x20740be81470332 0x20b400a801d003e 0x8401285c901b2 0x1ec03c8a10802b)) (q (w 0x1b943158447018e 0x1cc05f401d886a 0x1dc4af401f81fa 0x2224080403580ea) (w 0x7401a834b003e 0x18cc3088bd30922 0x5441384c10cca 0x208427582470012)))) (q (q (q (w 0x3644168a650f4e 0x5601080250b92 0x36400a85cd103d 0x161c0214015804a) (w 0x22846ad401f8b12 0x9ec00f84bf131a 0x147448084910052 0x21405e89370c66)) (q (w 0x30942de84c10682 0x1724437835513aa 0x217426b80090096 0x841b585cd0b92) (w 0x27200fc015004a 0x78c0f287490002 0x21bc43f88a30996 0x240403985c910f2))) (q (q (w 0x91c02589d5184a 0x1b9426086330cca 0x7c1b58009086a 0x600a80250042) (w 0x217c4518bd300ad 0x11a00fc6330cca 0x5a2014c07305ba 0xee416083d30a82)) (q (w 0x19bc31c82171422 0x78c0f2834b00e2 0x2f4c31989011146 0xa44ab80438cca) (w 0x1bbc2de8685048e 0x240421a86e51582 0x1cc26086330096 0xa62c289d5184a))))) (q (q (q (q (w 0x1c4411862501c1 0x18cc48088a303c6 0x11c1bf83bc808f 0x7c5e98029057a) (w 0x2754612890100e6 0x16f42f482470096 0x1b9426086330cca 0x7e28d8009086a)) (q (w 0x15b41f984ed0b41 0x10c0e782171422 0x1c406780270c72 0x17a408088a3008e) (w 0x2b0437786330b7a 0x19945e984350dca 0x9e00e80350982 0x299400e8035018e))) (q (q (w 0x7c41288210f4e 0x16a400482470a36 0x21cc07488a2803f 0x309403984c110be) (w 0x132c060402993aa 0x13043198901004e 0x1d241bf40278b0a 0x9c26d8863077a)) (q (w 0x24040398bd30052 0x199402589d5184a 0x10d437284c10c66 0x7401a80c68053) (w 0x20843d38a65004e 0x16a400f8029104a 0x91c00480150002 0x172401240018042)))) (q (q (q (w 0x178409a83ee802b 0x1e443bf81e303ca 0x1e745e98491003b 0x130449b8665002a) (w 0x243c480250b7a 0x81451340018002 0x29340668ae70992 0x21408080bd0006)) (q (w 0x10d422385e90dca 0x5600080210b7a 0x5401c84c70005 0x40a680010042) (w 0x152c0c040158042 0x10ac09f83bf0622 0x7e26b80030626 0xa0a012c11d15c1))) (q (q (w 0x285c49c8205089a 0x10643f688b50ae2 0xe9c1f18a330e66 0xc189842b027e) (w 0x5421a86e5003e 0x5601080010012 0x8142b78a33117d 0x2b402c83a70d4a)) (q (w 0x7e2e484e30626 0x10d437280150012 0x8400180210002 0x7a00ac7990002) (w 0x5400184350dca 0x600480210002 0x13200ac05105b1 0x1b8c132401f8152)))))) (q (q (q (w 0x4ec0cd402187ca 0x9e18080f9044e 0xa6053804d1bc9 0x130201ac46d0399) (w 0xa600080090052 0xf1c021c113113d 0x14742488a6b03c6 0x1aec41484eb10b2)) (q (w 0x1bbc2de89370002 0x15e00487b51582 0xa24425820506c9 0x19d43e3819d0aaa) (w 0x41c042809b028e 0x15e00080571802 0x15cc6cc80431891 0x15c06e80d710b2))) (w 0xa4021c0010012 0x53 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294451),(1,14362992823),(2,1040418382992457758),(3,16107888754),(4,46),(7,16107061334),(9,138552290803790),(10,1053969321029132433),(11,12215115830),(12,579425459885309057231007514703),(14,7140004915341505459131174772662302),(15,118208171557009),(16,66195256380948194284396558),(17,7933032308978427805810),(18,9298194964768698974269),(19,1053942378698530863),(20,131956428980339),(21,76170591740937042211332150),(22,819742553087066140),(23,554663334184374365561819947030),(24,14430101663),(25,1058472920119418994),(26,91282754745880574572224550),(29,71032472508562203815960598),(30,8486213926214093389871),(31,139102919442589),(32,9298167939323382358112),(33,131956429209715),(35,8782545832803031232291901934780426),(38,87421510402193),(39,309519467896800624219152236578),(41,9298167932726312370254),(42,8892371093803142553736),(46,37782621648664500868759577),(47,131955758121118),(48,15975128092753166254095),(49,127007553347743),(50,3911173644627768238094),(51,58492522495124703488162769838299955225),(52,4612208494264990834779),(53,1040379898273128473),(54,53174921293819927685976947402278617098),(55,3691241494),(62,5838921759),(63,309516747887696143326615240738),(64,14361747487),(65,11437229050620616556559),(74,423330208098777844438874704313498806444079),(76,8356662271941034074262333083107353),(79,1842040973782540322),(80,479159448195149100312825702514530428518415),(87,1040449725315358862),(88,9298172436325201461309),(89,31133418915283601272807438),(90,124523971628798870961848354),(91,68725987041305),(93,5301854230),(95,411078879733990671016301320377988903223310),(97,623986767163131402432503078938),(99,37782621423459779884498959),(100,106390084262519089115029538),(104,8634040110075689648225),(105,6490680588404858899221212244992027),(107,10671595675),(109,14698127515),(110,14698143899),(111,8523382168583599997042),(114,1080977722236592159),(118,26391433527310),(119,138550747037810),(120,100616723734642),(121,986406528108871734),(122,249954599148662771660113297470406329068401727753043982),(124,100066967896179),(128,157232243359758),(130,986341650546810902),(132,8080367521303252688919),(140,871547570278556378029449429002),(147,623989487689330232623090040919),(154,15054128499942016950351),(156,123323420671525002857275417),(159,981902930159788147),(160,12081004712),(163,1753174),(179,131956496130095),(185,2535583483127539239161829917974554),(190,68725987041367),(192,9298240006267967594703),(202,15772000427),(206,60),(207,14497276047),(213,12282405043),(215,12148170866),(216,100615649935474),(218,14228750536),(222,1666451723256750181),(223,15100674095),(224,1080990366620311574),(228,7932662954980949614618),(232,284756435760210560454618267674),(236,8634040080386862432311),(244,8671010169317278531698),(251,196819494412326),(252,986341650547007519),(253,14430052505),(261,12013887643),(262,1024029),(263,8634058129426230091926),(266,1058466322848104590),(268,623991301078208245865556205594),(273,12282388594),(283,115461137539186),(286,1135031362992357490),(289,106394770294026689950908432),(290,9297978721614216740889),(298,13960339607),(300,1950115267191627798),(306,12617924762),(309,262474420197709230964178378775),(310,596758131408097923638817374322),(311,1277980),(313,1540279456911474758),(314,4612203990665363464283),(318,100616455241842),(319,12349530226),(323,120409141100703),(327,120960977617053),(330,8523382168583600185458),(337,134155586691186),(338,139103456174248),(339,12281856078),(340,1008923976489730102),(343,106394770266998491962859598),(345,2535583483127871330100803462094890),(347,309519468007683778135385104463),(348,1058472921126355058),(349,1008920126185848921),(351,55009703870686927526289433),(354,1058449278807416946),(357,1441281634741862540),(358,139103388999794),(361,119311441690777),(363,1135031363327942770),(368,56829162284100301369451494536578220087),(374,138553633202290),(384,128654807089199),(386,463918595677175822),(394,1013430327111262322),(395,120960977617055),(399,1135030261601239129),(400,986388935117963421),(404,27649875997),(416,53331616178190),(421,14905419600110645796898),(422,139103993348269),(424,139100167594141),(426,132506923581613),(430,963870386419859479),(434,120409141166239),(435,15503999119),(436,13356163186),(438,48384350765078),(441,100616924930162),(442,1135031365609906290),(458,123709286916303),(460,8634062633025789968498),(462,1017933376915955826),(469,819741454112309264),(475,2332742054721878788405404268511246),(480,118211795902578),(481,120410819158130),(482,120410953375858),(491,1058472920455176306),(493,47833453633558),(495,111829918476949987696984103),(496,1139539910623338610),(500,8265136758751122096278),(502,1080990366620311591),(506,1139511322582794408),(508,981902929555538035),(510,1540279456911376406),(511,1540279456911474710),(513,282280554353289553171869614098),(516,14832836817),(517,1085481322938622097),(518,986399382491619485),(528,1612415116274950179),(531,193520556802128),(536,29319698112943136233086993),(538,420),(546,2914833287466688176150),(547,2080555022),(548,26390359621646),(554,986405979695562867),(561,10201333784),(574,8523413684427155759126),(581,8389001245),(584,48),(585,8389550168),(587,986407080079573106),(590,106394770212927811797917783),(593,15503999127),(602,3691397142),(607,950360),(608,432),(617,129208120270962),(618,15705358563),(620,15705333875),(625,132505581248657),(637,70730241089731879131857010),(640,416),(651,128108541313192),(652,986403230916870298),(654,193520556695625),(658,127008761372879),(662,47832447180831),(674,963870386016690230),(683,131957033410728),(690,16617317566371968862434698710594347031),(697,1080983767806124125),(702,134154512908402),(715,871585957584318149998381113431),(717,127008761258150),(718,138554908508340),(733,3383599),(734,428),(736,424),(747,118211594543257),(751,224852409729034),(753,2028481148238765635688335702958102),(754,3449191),(756,3514655),(763,968374537346556018),(767,3547417),(768,128658095661223),(771,3383583),(776,3547423),(777,132505379938511),(778,6510051359),(780,1085496717980950733),(789,2080587798),(791,1080990919330029718),(793,3547439),(802,819739254552182812),(805,3547447),(812,623991298790492225148673056790),(818,3547457),(820,257521754895882646562586034210),(821,1058472919313989746),(827,8744743097464490475634),(831,986406526230118514),(834,3514703),(836,123159664853081),(844,3514711),(846,68725987041368),(854,8670983144970466771151),(861,1080990368232030255),(865,3247018815222519611406),(878,31738103172507353634668578),(882,3449203),(883,12322861933837510909966),(885,113811735699610),(891,131956496113680),(893,118761685827751),(895,68727195009084),(899,127008090284239),(901,50029859618835),(904,1017933376915914866),(918,29058523153),(922,1080963976328306711),(933,8043600154838469697559),(947,1040449724912812182),(949,1585335794821423133),(952,1013393482733314071),(953,129208120172658),(954,623994626214584615929455706284),(957,3357555140287445311510),(963,106394327572168925619912856),(983,189),(993,1032495794575179479632694444058),(994,6510280784),(998,852056),(1010,8389402712),(1016,76472896852210410891444338),(1026,11437445244293988343833),(1054,14942425704640249831496),(1062,1017933926604423282),(1080,385065),(1083,1058473471284658290),(1096,563003285641232413),(1099,23019192408),(1104,12282306713),(1105,3547184),(1113,1008925627771396248),(1121,53801811172330366824841242),(1128,238050106335263),(1139,1058466873409683663),(1142,30239791300630),(1147,68725987016733),(1151,1080965627676819609),(1152,166029410197518),(1153,129208187412594),(1163,391843406701387790),(1165,968374535870169230),(1171,1771099123350428139534),(1179,3514721),(1181,3481935),(1182,3449143),(1193,3481903),(1194,927828394320977935),(1200,3383607),(1211,25840603807761),(1216,1008923976489705526),(1247,15100796956),(1254,193520556802136),(1256,16980033590),(1257,1135030266030686301),(1258,43433863667734),(1262,8486511180284925698087),(1263,21475221521),(1266,193520556802135),(1270,109411771653782901061181479),(1271,1058472916629209118),(1276,1008892086827352125),(1277,15532671977602480005158),(1279,16979836958),(1288,1666400589322010674),(1292,6510313552),(1294,1008893737973841936),(1295,106394770266998495654314081),(1305,385041),(1307,1288072927291629590),(1321,3416427),(1328,15100788766),(1330,1135020363647705166),(1333,131951059410991),(1353,12416557208),(1358,8634062632476034154611),(1360,1058473471284396146),(1367,968391028141899890),(1372,128107534688406),(1376,413),(1382,123159866613912),(1387,554660008236435892330417995916),(1388,21475860509),(1392,1135033560404377661),(1395,1040449725517127830),(1398,1139539913509396685),(1421,100617193595030),(1422,287),(1428,13960339658),(1429,118211594543306),(1430,14497276114),(1435,123154966773807),(1436,4612212995665527406632),(1438,8486322008206566809616),(1444,1058466873409683661),(1445,121510666354899),(1460,517964540790104090),(1461,15100985398),(1492,127008090284191),(1499,7600878300365559554063),(1513,21475860533),(1523,1103511116020621519),(1529,129207314809039),(1531,1135026963334570077),(1535,1288077325875011598),(1536,113810125045910),(1539,1085496716705767622),(1554,43433863667738),(1555,1053962723422486682),(1559,31738066224962816346284066),(1561,118210855952538),(1572,6510313560),(1582,14430126223),(1587,9298086833846011830353),(1588,7600761199081552486428),(1592,12349530255),(1604,124806650757288),(1618,1585335794821455960),(1625,8486430115490425069607),(1630,68725987041360),(1638,8265069173412978876431),(1686,9298140877039728304144),(1688,25233760344),(1690,175938773844124),(1697,539769061058762446553242501160),(1704,8080367511959618904086),(1709,1134990677303369817),(1711,1135030265761988697),(1729,1035915336006549520),(1730,9298086840444423774296),(1732,9298167939323516878878),(1737,1008892088639234076),(1740,16107307055),(1742,702640715096104976),(1757,37782879903088132489469969),(1767,1080977170870165519),(1772,7342541796896791240926692544692264),(1779,711652309981650974),(1784,6510272592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2564744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2164425857303a1 0x2f441488670f6a 0x401480d701ba 0x15c09f800280af) (w 0x4021802901ba 0xa614f8c688007 0x312418f8ad91b25 0x24dc50f810f13a6)) (q (w 0x10e26086650b7a 0xc5a02bc10f13f1 0x16622b82e1074e 0x105c297840d1b09) (w 0x2a45d4876706ce 0x79c59e40718016 0x3b431981cf00e2 0x42c01c85c90982))) (q (q (w 0x5fc00480a9003e 0xa038c00101f2 0x21401740758b92 0xbe0a3804d0226) (w 0x20b439b8c670861 0x1a2424940779abe 0x16f449b849d021a 0xc740a3802f00ee)) (q (w 0x24038807508aa 0xfe2017c0030002 0x49a038c0a91866 0x165a03bc1470d12) (w 0x1d40a380770226 0xbc2de893700e2 0xbe00480270002 0x4004801f166d)))) (q (q (q (w 0x28cc50e868880e3 0x1c403a885d0926 0xbe000802f0012 0x1f143728a1118cd) (w 0xe9c20b8205086a 0x2c62e819f04ba 0x2ac48d85c9003e 0x7e01780030002)) (q (w 0x14bc28883210939 0x341b38503028e 0xc14391400b8016 0x1682038c7250e5e) (w 0x206c102841d07be 0x7340108a65104a 0x2c03881e70dce 0x24dc31986ef0dca))) (q (q (w 0x130456084350d0a 0xc7401c80750b7a 0x29c02684550216 0xc0008009003e) (w 0x165c50f400b805e 0x20bc13a883e803f 0x1b940de85c9003e 0xfe42de8435126e)) (q (w 0x29c026810b001a 0xc000851b0016 0x13459b400b805e 0x40058009014e) (w 0x2c6c3ba400b805e 0x10f41318a931572 0x31c405c8acd1166 0x42c0cf83bf0356))))) (q (q (q (q (w 0x29c6138a9d0602 0xc000800900ea 0x207a010c00b005e 0x1bfc63340198032) (w 0x274c1db40719432 0x43440d882f106e 0x24dc50f801f01a2 0x130431989010b7a)) (q (w 0x6421a86e5037a 0xe400683f906ce 0x1724053804d0216 0xbc00584d90042) (w 0x2e00180010012 0x19942e489df0485 0xe042de84c1126e 0x85400882550816))) (q (q (w 0x4004805b1802 0x2401380030016 0x2e000800b0dd6 0x44c038802918cd) (w 0x274c02084270086 0x35c2de89370b92 0x4001800b01ba 0x213c106876c801b)) (q (w 0x51c2e489d316d2 0x3401880008023 0x2f40088002801b 0x400580dd01ae) (w 0x2e2e58003801a 0x28cc0ce8d9d0e6d 0x220c24589be801b 0x2c2e6811714d6)))) (q (q (q (w 0x600480010006 0x400487730d75 0x1fac1f689168007 0xff2005c7991b9e) (w 0x19ac28382d5112e 0xd340a0815b1542 0x1a2400584d3059a 0x24001814706ba)) (q (w 0xe2e585c90002 0x172426984a30c5d 0x2cc43a400b8002 0x373c42c87571076) (w 0xa9c00480070f32 0x2f40d840118002 0x2451b8101010a 0x240258001054e))) (q (q (w 0x4200cc001054e 0xc2e4800b0b96 0x2e58e80188007 0x2ffc22486070131) (w 0x219c3da88830fd6 0x373c42c88290eae 0x240a008c35d028e 0xcc00fc1410a22)) (q (w 0x1d1a010c4d306aa 0x17fc41087a700da 0x11402586650c22 0xe9c1ff86c30d36) (w 0x2434480110042 0xd740a389ef0006 0x20a2008c0010ee6 0x9e00089ef0176)))))) (q (q (q (q (q (w 0x1dcc1ae80110b9a 0x400340118002 0x217c03388788053 0x11144ee814b0ea6) (w 0x1a9c32e804b0892 0x1fba017ca370c0e 0x1f8c3f0874100ce 0x1a9c480802f0067)) (q (w 0x183430389530cba 0xbe0258449146e 0x2404580650ea5 0x3cc15f874a8083) (w 0x402087e10e82 0x146c004802f0096 0x10e12c84c08083 0x1d1c3ed88250116))) (q (q (w 0x262020c0090082 0x136476824f12c2 0x1e443bf81e500b9 0x177a02dc0090f3a) (w 0x24dc0e681390092 0xad432e86630b76 0x52c026808900b6 0x1e3c3c187950f3a)) (q (w 0x1dfc3c8873b0f12 0xc00880090082 0x12629687da8083 0x132017c009005e) (w 0x1e0c3ca879d0296 0x1e4439d87890f1e 0xd74004802f0efe 0x440018041028e)))) (q (q (q (w 0x52c0128b3c805f 0x19741588b6b088a 0x9651b89770c0e 0x24012877116d5) (w 0x197405882b0804b 0x93c4bb89610e46 0x943ed8cb30ee2 0x4401780090006)) (q (w 0x12440f1804e804b 0x1e543ce814b005f 0x943bf87910f06 0x4400480030002) (w 0x961b484148023 0x9fa020c17f01e1 0x2b4012404d8002 0x960008d89078a))) (q (q (w 0x1e2a02dc41f0fc9 0x4077805b004a 0x44005878f0e76 0x1bdc69a40258006) (w 0x64303865d13be 0x17340018a610012 0xa2001c011004a 0x2ec02440118b92)) (q (w 0x440a3835d004b 0x4643ad40498012 0x22c067874d0e9e 0x240433f80330e96) (w 0x18cc05e8073010a 0x30944ea89370cca 0x2402585bd0982 0x71c223405b8002))))) (q (q (q (q (w 0x1f6c416808b009e 0x16c41087a70e8e 0x24000849103c6 0x9400440498092) (w 0x96024814706ba 0x1e7456080990921 0x1e3c4ff87910efe 0x24012873b0f12)) (q (w 0x2752024c5cb004b 0x474009405b8ee2 0x1dc402d89770e46 0x124012800916d6) (w 0x27fa009c02514c2 0x4c2de85e90032 0x9402e879c804b 0x1e4439d878f10e2))) (q (q (w 0x16f42f480190efe 0x4c00082a70012 0x1260058012804b 0x16e00085cd000d) (w 0x180413e4025804a 0xe9c1ff808500bb 0x160c34c857d0546 0x1e2c6f384bf0b7a)) (q (w 0x4c11180250092 0x6c2001c0010006 0x4e00080dd014e 0x3542012c5e31095) (w 0x1ed439a802501ba 0x1fac42c875710ce 0xa40a386891052 0x2b82012c0030012)))) (q (q (q (w 0x7dc20140499b06 0x93c1258089025a 0x6740f180490296 0x242488a3310e2) (w 0x1794260864b0002 0xbc42e4049886a 0x1eb442887e113ba 0x1dca032c0010012)) (q (w 0x52c02740678002 0x1cf43ad8753053a 0x126024819d0e9e 0x5c2e4800900ce) (w 0x3741cc40718002 0x312414f8d5a80e7 0x287c0878bf704de 0x217203acac10d4e))) (q (q (w 0x1cc03a8b3700ae 0x1c400085c9033a 0x15e0048003004a 0x18640da850f1205) (w 0x426980dd109a 0x1c440d7801e80e3 0x4269835500e2 0x1c62e48024803f)) (q (w 0x215440282dd0129 0x4004874d103e 0x1cc02c89cc80e7 0x1a9c28d8689028e) (w 0x7c2de86991582 0x10fc001802500ae 0x1f6c019849080b3 0x197403880590f42))))))) (q (q (q (q (q (q (w 0xce0048ac10d4e 0x8cc21086dd10f1 0xabc1a283dd0b5e 0x12fc3e689e503c6) (w 0x67424880651be2 0x10d42f28ac10d4e 0x51c2e480598012 0x9402b801f0d12)) (q (w 0x1d6a00fc0330006 0x7643a687470566 0x5fc10284b5011e 0xa24698828706ca) (w 0x1724560819d0dde 0x10fc34481470002 0xc02b801f004a 0x1fa00fc003002e))) (q (q (w 0x1cf43a3875b0a3a 0x34c403587cd0e9a 0x1a9c37781e509d6 0x2b040ce849100b2) (w 0x7c00b80090b92 0x9402b81470d12 0x1cd40e0401f8006 0x240b3801e804b)) (q (w 0x7e00f85cd0006 0xce00f80130005 0x8dc2958b4b0b89 0x98c1fa82a50482) (w 0x29c13e825702ae 0xc1f08029073a 0xcc000801f0446 0x18040b787f080af)))) (q (q (q (w 0xc055827d04ae 0x166000801f0446 0x16456086a70f0d 0x88c001835100ae) (w 0x15e0198001003e 0x34d433189370f0d 0xa400081b101ae 0xc00f803300ae)) (q (w 0xce00f8003014e 0x197c47b87c31081 0x1bec56c829f082e 0x35c1b489d304de) (w 0x2ac13e81b1017a 0x4c00080ef0446 0x23dc461884080af 0x35c4e9826f053e))) (q (q (w 0x1a2405381b1017a 0x3bc111801300ae 0xcc2e480030002 0xce2e58013803e) (w 0x197453585bb0069 0x4440a18d35022e 0x400480a704fa 0x4c00f80030066)) (q (w 0xc2e680128007 0xd7c15380de8007 0x4402f40138002 0x4001835f054e) (w 0x134c0c040118b92 0xce1e28b2a803f 0x1d6c3a9826b0391 0xd604584630e7a))))) (q (q (q (q (w 0x1fa009c0130005 0x21c41ed819d05fa 0x1d042a287ef0f9a 0xd7403e87a10fc6) (w 0x440048013028e 0x4001835f054e 0xe4050401389d6 0xf042e6843c8073)) (q (w 0x111c0428ae7041e 0x28cc35380070072 0xf5c38382f11582 0x50201cc0010012) (w 0x21dc33581af02e2 0x1b202bc2f50e22 0x19742fc8611008a 0x1e843f187410a8a))) (q (q (w 0x14b456084c1088e 0x4c01c814706ba 0xd7c15380110012 0x27b2009c0010006) (w 0x294c02785ad1672 0x2b0428081e3016a 0x1e74248819d10e2 0x1dfc3c88783000a)) (q (w 0x4400484eb0026 0x4001835f054e 0x419a8032800b 0x111a019c0030027) (w 0xe6260849100c2 0x1fbc223870b018d 0x1bc3d087e30fbe 0xa9c00880090066)))) (q (q (q (w 0xce000800306be 0xf143b883e911cd 0x2141af82a701e6 0x4040678046808b) (w 0x13040ce86110532 0x1f9c3f78087018e 0xd43d087e30e82 0x146c01980450e96)) (q (w 0xa9c00280110012 0xce000800306be 0x1943a082450fbd 0x111c0e385cd049e) (w 0x192c00480e50922 0x41af82a70982 0x1d3c39e8402806b 0x240458091007a))) (q (q (w 0x2dc032403d8002 0xf43a087ef16d6 0x78c0f280350e96 0x13541ba8491033a) (w 0x1400880090066 0x4001835f054e 0xdb403d80c68067 0x15143f784470c56)) (q (w 0xd7403e87a10fc6 0x440048033028e 0x4001835f054e 0x1e443bf802e8067) (w 0xd63c180010012 0xf63ca879d0296 0x1401980458f06 0xc1af82a70012)))))) (q (q (q (q (q (w 0x155a002c0110002 0x21dc335855d02e2 0x46000806305ea 0x13ac2e582bb00d5) (w 0x5c2e48029028e 0xc1af82a7000a 0xce2e487570002 0x99406b80150019)) (q (w 0xa24008800906ca 0x16bc6244011833a 0x1d6c3a682bb016a 0x23c09485cd0e9e) (w 0x81425a824b0e6a 0x124432581e50022 0x51c56084c1033a 0x13ac00480330062))) (q (q (w 0x41af82a7002e 0x3a008c003000a 0x4400485c9004a 0x4001835f054e) (w 0x140088049001f 0xb2008c0090002 0x28cc0ce871d053e 0x2400780110fde)) (q (w 0x4001835f054e 0x9644124003800a 0x1600484c113aa 0x20b2007c0430011) (w 0x25c22240119122 0x243cc882907da 0x216404b803a802b 0x12009c013028e)))) (q (q (q (w 0x1c7200bc147012e 0x2b5c09140258e5a 0x2a842cd81750746 0xdc0a0836702b6) (w 0x134c1a68aed059a 0xb62e7803f0002 0xa43f58015028d 0x3c42a4015805a)) (q (w 0x1e6400987ea805b 0x1a6c1fe4013802a 0x107423e88d105aa 0x5600084d3012e) (w 0x25c00a8ccd088d 0x51c00089ef0012 0x1540da401580ce 0x1c74010801b0786))) (q (q (w 0x1f6c6f88381070e 0x18640a380150fc2 0x4269806703d2 0x4200ac0130006) (w 0x7844938ccd0096 0x167409b85170ac6 0x2d24137857d0812 0x2f406d817f0416)) (q (w 0x19dc136841705a6 0x2cb40fd867f155e 0xc00083c50146 0x1fba008c0090b92) (w 0x1f6c3f38981056e 0x51c00b87e30fc2 0x542e480010022 0x2400a80450026))))) (q (q (q (q (w 0x15f2008c0130b92 0xf0c5f385350416 0xe5c30985590a32 0x4c00883351652) (w 0x97c0a040118002 0x173c1f0827f1142 0xb12009c0030002 0xbb412f8c890f5e)) (q (w 0x4c2e4827f1142 0x4600180010022 0x1f7a009c097004d 0x51a00ac7e10056) (w 0x1c3f580178a5a 0x1e00480010f32 0xc00088ff04fd 0x173c000800707c2))) (q (q (w 0x20b200dc5c9000f 0x275440f881d02fa 0x240338147012e 0x19a2010c01b0022) (w 0x12441a0859f03ca 0x1fbc65e80690d3a 0x1f843ef87db176e 0x2401087a10fc6)) (q (w 0x8600d80110a36 0xd54010852500ad 0x1c008800109a6 0x21e406488248043) (w 0x9e42f87b110aa 0x92c26e812d0805 0x9c015c14b13f6 0x24f404881e303ca)))) (q (q (q (w 0x14248819d126e 0x400485bd086a 0x27c49b8134800b 0x1f843ed87ef0b7a) (w 0x2400287a10fc6 0x301a002c0210036 0x1bc042802305e6 0x11a011c0010006)) (q (w 0x164406780cb018e 0x1fbc03481c90982 0x1f8c3f087df0fce 0x146c00480230f42) (w 0x8400d80070022 0x5f443c4005800a 0x25c0078855108e 0x140a38015001f))) (q (q (w 0x1600d80110042 0x143c189ef0079 0x1600080090036 0xdcc0ca85490595) (w 0x98412f82d71912 0x64303865d009a 0x1c00085c90006 0x7415a4015800a)) (q (w 0x1a432e86a70b22 0x1e443c7878d1582 0xa9c2e480ef002a 0x240088007000a) (w 0x172c002c51b0002 0x7c00987ea800f 0x403381470b9a 0x1ab2008c007000a)))))))) (q (q (q (q (q (w 0x418a40138786 0x52c48b40158006 0x46c08f89550cb2 0x2dac0048003012e) (w 0x4c1ca8bf28033 0x4400a81470032 0x460028001000e 0x1c9c59e877b0e29)) (q (w 0x16c002401392ee 0x6608f8002802b 0x25c08d811f0025 0xc0048015028e) (w 0x1400080110572 0x1e72008c00516d6 0x1e540a58007005e 0x1dfc3c8878313de))) (q (q (w 0x1e00080090022 0x1c2e6800b0f31 0xa400b4005800a 0x14405740078012) (w 0x1c3f540118006 0x14a009c5c9000f 0x2f406d8417184a 0xe40428109092e)) (q (w 0x5600980090002 0x54383829505a5 0x2400b80030002 0x31c05f88a2802b) (w 0x19744a9809317a6 0x2b042e084c1020a 0x1fa43f780f3028e 0x543d087e30fc2)))) (q (q (q (w 0x13ac00280010012 0x15946a140158026 0x1f342d1842309c2 0x147407a8bd3185e) (w 0x1bbc353865d0682 0x78c048893b1582 0x254c480849103ca 0x208406940178b82)) (q (w 0x40400b881d105a 0x254c560865d1202 0x207200bc4910b82 0x5c02580fd0186) (w 0x34c0b9401787e2 0x217442b8841103e 0x124400b88510f5a 0x16f432e85e90072))) (q (q (w 0x427580091582 0xfc40028013002a 0x19744ef8d2c802f 0x138c59b8ac11892) (w 0x2400b8707082e 0x2040098015000e 0x1f6c6dd83aa800f 0x9435840178006)) (q (w 0x1c1c20b8ca50022 0xaa400487df002e 0x117430a829f0ec6 0x1f843f487ef0fbe) (w 0x140098015000e 0x242e486ba800f 0x41e285d7000e 0x7e401640118006))))) (q (q (q (q (w 0x440a38015812e 0x20f2008c9d1000e 0xe9c1a5827305b6 0x1d8c5e9828f1146) (w 0x23dc34c865d08ae 0x16f456084c11892 0x1f843f787e71302 0x51c00a87a10fc6)) (q (w 0x1354000801106ea 0x4600380050012 0x21e200ac083088d 0x1ec4423821901a6) (w 0x5e560865d10be 0x24f4000802b0011 0x6c00b88548037 0x78c0f280150122))) (q (q (w 0x3c0a384910562 0x10d449e8ac10cba 0x1c00480110026 0x1c741948644800f) (w 0x2b0400387ef1466 0x1e00180090026 0x294c05a85ad1bb1 0x5140a581c303c6)) (q (w 0x12440ce85011582 0x1e443bf879d006a 0x143cb87830012 0x9f2003c00713fe) (w 0x88c00180a509f6 0x17411e400f8002 0x88c00185f7014a 0x2c00340118002)))) (q (q (w 0xacc020875c8017 0x1a9c2e480ef0ed6 0x3c3c58ac10f32 0x1e4400082a7087e) (w 0x443c5400f8f2e 0x3bc3c6869d083a 0x1e3c000800f13fe 0x600280070016)) (q (w 0x400481bf0032 0x408980028003 0x32002c0091b32 0x43400180090226) (w 0x400285c90006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h80 h95 h96 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564744 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4060,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R Z1233 u96 96),(R Z2195 u59 59),Z3445⟩,⟨⟨(R Z483 u2 2),(R Z4162 u56 56),(R Z483 u2 2),(R Z483 u2 2)⟩,(R (R Z1496 u95 95) u125 125),Z2363,Z3680⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1810 34),(R Z2644 u123 123),Z3875⟩,⟨Z1025,Z2011,(R (R Z2964 u123 123) u125 125),Z3963⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1268,(R u60 Z2233 60),Z3500⟩,⟨(R u67 Z546 67),Z1525,(R u63 Z2392 63),Z3739⟩,⟨(R (R u80 Z826 80) u96 96),Z1855,(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨(R u18 Z1077 18),Z2057,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z3983⟩⟩,⟨⟨⟨Z309,Z4124,Z309,Z309⟩,(R u82 Z1329 82),Z2283,Z3572⟩,⟨Z620,(R u34 Z1723 34),(R u128 (R u80 Z2477 80) 128),Z3791⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1910 34),(R Z2776 u56 56),Z3923⟩,⟨Z1129,Z2093,(R u128 Z3217 128),Z4022⟩⟩,⟨⟨⟨Z353,Z4142,Z353,Z353⟩,Z1428,Z2335,Z3616⟩,⟨(R (R Z666 u69 69) u73 73),(R Z1769 u3 3),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u67 Z962 67),Z1959,(R u128 Z2905 128),Z3943⟩,⟨Z1182,(R u34 Z2137 34),Z3328,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4079,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1239,Z2205,Z3462⟩,⟨Z515,Z1500,Z2370,Z3692⟩,⟨(R u80 Z755 80),(R u34 Z1815 34),(R u60 Z2655 60),Z3882⟩,⟨Z1039,Z2026,(R u60 Z2969 60),Z3969⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4110 u56 56),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1286 u73 73) u81 81),(R u60 Z2240 60),Z3525⟩,⟨(R u67 Z556 67),Z1535,(R u63 Z2399 63),Z3759⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2732,Z3909⟩,⟨(R u18 Z1088 18),Z2065,Z3177,Z3995⟩⟩,⟨⟨⟨Z316,Z4128,Z316,Z316⟩,Z1355,(R Z2302 u61 61),Z3578⟩,⟨Z630,(R u98 Z1736 98),Z2488,Z3799⟩,⟨Z926,(R u34 Z1922 34),Z2783,Z3929⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3292 127) 128),Z4026⟩⟩,⟨⟨⟨Z402,(R Z4146 u56 56),Z402,Z402⟩,Z1453,Z2342,Z3632⟩,⟨Z690,(R u67 Z1779 67),(R u98 (R u82 Z2587 82) 98),Z3841⟩,⟨(R u18 Z982 18),Z1973,Z2922,Z3949⟩,⟨(R u32 Z1196 32),(R u98 Z2154 98),Z3337,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4091,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1248,(R Z2220 u123 123),Z3467⟩,⟨Z524,(R u32 Z1504 32),Z2376,Z3704⟩,⟨(R u80 Z807 80),(R u98 Z1836 98),Z2680,Z3886⟩,⟨Z1051,Z2040,(R u60 Z2978 60),Z3973⟩⟩,⟨⟨⟨Z262,Z4115,Z262,Z262⟩,(R u18 Z1305 18),Z2250,Z3540⟩,⟨Z565,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2446,Z3764⟩,⟨(R u18 Z891 18),Z1881,(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R u82 Z1107 82),Z2076,Z3197,Z4005⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4133,(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨Z634,(R u98 Z1742 98),Z2513,Z3805⟩,⟨Z948,(R u98 Z1937 98),Z2802,Z3933⟩,⟨Z1156,(R u34 Z2119 34),Z3317,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1471 u31 31) u61 61),Z2351,Z3639⟩,⟨(R u80 Z700 80),Z1789,(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨Z1212,Z2170,Z3372,Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4101,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1259,Z2224,Z3493⟩,⟨(R Z536 u3 3),(R u32 Z1513 32),Z2381,Z3722⟩,⟨(R u80 Z814 80),(R u98 Z1841 98),(R Z2699 u124 124),Z3898⟩,⟨(R (R Z1070 u69 69) u81 81),Z2044,Z3001,(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z300,Z4119,Z300,Z300⟩,(R u82 Z1319 82),Z2258,Z3553⟩,⟨(R u80 Z610 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2459 u16 16) u64 64),Z3784⟩,⟨(R u82 Z909 82),(R (R Z1901 u69 69) u97 97),Z2753,Z3918⟩,⟨(R u82 Z1115 82),Z2086,(R (R Z3201 u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z4137 u56 56),(R u67 Z343 67),(R u67 Z343 67)⟩,(R Z1391 u123 123),Z2330,Z3602⟩,⟨Z648,Z1752,(R (R Z2539 u81 81) u97 97),Z3816⟩,⟨Z952,(R u98 Z1948 98),(R u128 Z2899 128),Z3937⟩,⟨(R Z1178 u119 119),(R u34 Z2128 34),Z3323,Z4036⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1479,Z2358,Z3651⟩,⟨Z722,(R u34 Z1800 34),Z2630,Z3866⟩,⟨(R u82 Z1011 82),(R Z2006 u111 111),(R (R Z2959 u123 123) u125 125),(R Z3957 u56 56)⟩,⟨Z1224,Z2185,Z3432,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z4061 u56 56),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R Z1234 u96 96),(R Z2196 u59 59),Z3456⟩,⟨⟨(R Z484 u2 2),(R Z4164 u56 56),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1497 u95 95) u125 125),Z2364,Z3684⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1811 34),(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨Z1027,Z2013,Z2965,Z3964⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4107,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1274,(R u60 Z2235 60),Z3505⟩,⟨(R u67 Z547 67),Z1532,(R u63 Z2394 63),Z3745⟩,⟨(R (R u80 Z827 80) u96 96),Z1860,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u18 Z1081 18),Z2058,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z3985⟩⟩,⟨⟨⟨Z310,Z4125,Z310,Z310⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3574⟩,⟨Z621,(R u34 Z1726 34),(R u80 Z2479 80),Z3792⟩,⟨Z917,(R u34 Z1911 34),(R Z2779 u56 56),Z3924⟩,⟨Z1130,Z2096,(R u128 Z3218 128),Z4023⟩⟩,⟨⟨⟨Z356,Z4143,Z356,Z356⟩,(R (R Z1446 u96 96) u124 124),Z2337,Z3618⟩,⟨(R (R Z669 u69 69) u73 73),(R Z1770 u3 3),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨(R u67 Z963 67),Z1962,(R Z2908 u119 119),Z3944⟩,⟨(R u32 Z1184 32),(R u98 Z2145 98),Z3331,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4081,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1242,Z2211,Z3463⟩,⟨Z518,(R u32 Z1501 32),Z2371,Z3696⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1826 98),(R u60 Z2656 60),Z3883⟩,⟨Z1044,Z2029,Z2971,Z3970⟩⟩,⟨⟨⟨Z247,Z4111,Z247,Z247⟩,Z1288,Z2241,Z3536⟩,⟨Z557,Z1536,(R u63 Z2401 63),Z3760⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,Z2733,Z3910⟩,⟨(R u18 Z1089 18),Z2067,Z3194,Z3997⟩⟩,⟨⟨⟨Z320,(R Z4129 u56 56),Z320,Z320⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2311,Z3579⟩,⟨Z631,(R u98 Z1737 98),Z2499,Z3800⟩,⟨Z935,Z1929,Z2787,Z3930⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),(R u128 (R u127 Z3293 127) 128),Z4027⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1455,Z2343,Z3633⟩,⟨(R Z694 u16 16),Z1780,Z2594,Z3848⟩,⟨(R u18 Z983 18),Z1976,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨(R u32 Z1199 32),(R u98 Z2157 98),Z3339,(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4093,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1251,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨Z525,Z1507,Z2377,Z3706⟩,⟨(R u80 Z808 80),(R u98 Z1837 98),(R Z2694 u124 124),Z3895⟩,⟨Z1053,Z2041,Z2990,Z3974⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4116,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1306 18),Z2253,Z3543⟩,⟨(R (R Z588 u16 16) u28 28),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2456 u64 64),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,(R (R Z2748 u119 119) u125 125),(R Z3914 u56 56)⟩,⟨(R u82 Z1108 82),Z2077,(R (R Z3198 u61 61) u64 64),Z4007⟩⟩,⟨⟨⟨Z334,Z4134,Z334,Z334⟩,(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3594⟩,⟨Z639,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2525,Z3806⟩,⟨(R u67 Z949 67),(R u98 Z1938 98),Z2804,Z3934⟩,⟨Z1161,(R u34 Z2122 34),Z3318,Z4031⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1472 u61 61),Z2354,Z3641⟩,⟨(R u80 Z701 80),(R u67 Z1790 67),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),Z2946,Z3954⟩,⟨Z1214,Z2174,Z3412,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4103,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1260,Z2228,Z3495⟩,⟨(R u67 Z543 67),(R u32 Z1514 32),(R u63 Z2385 63),Z3724⟩,⟨(R u80 Z816 80),Z1850,Z2700,Z3900⟩,⟨(R (R Z1072 u69 69) u81 81),Z2045,(R Z3015 u124 124),Z3978⟩⟩,⟨⟨⟨Z302,(R Z4120 u56 56),Z302,Z302⟩,(R u82 Z1322 82),(R Z2270 u124 124),Z3559⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R (R Z2460 u16 16) u64 64),Z3786⟩,⟨(R u82 Z910 82),(R (R Z1903 u69 69) u97 97),Z2761,Z3919⟩,⟨(R u82 Z1119 82),Z2088,(R u128 Z3214 128),Z4017⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4138,(R u67 Z344 67),(R u67 Z344 67)⟩,(R (R Z1392 u95 95) u123 123),Z2331,Z3613⟩,⟨Z654,Z1754,(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u67 Z953 67),(R u98 Z1949 98),(R u128 Z2900 128),Z3939⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3324,Z4038⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z4158 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1481,Z2359,Z3665⟩,⟨Z724,(R u34 Z1801 34),Z2636,Z3868⟩,⟨(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3958⟩,⟨Z1227,Z2188,Z3434,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4062,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1235,Z2198,Z3458⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R Z1498 u125 125),Z2365,Z3686⟩,⟨(R u80 Z751 80),(R u34 Z1812 34),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨Z1037,Z2016,(R u60 Z2966 60),Z3965⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1282 u73 73) u81 81),Z2236,Z3517⟩,⟨Z548,Z1533,(R u63 Z2396 63),Z3756⟩,⟨(R (R u80 Z828 80) u96 96),Z1861,(R Z2725 u61 61),Z3907⟩,⟨(R u18 Z1083 18),Z2063,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z3989⟩⟩,⟨⟨⟨Z314,Z4126,Z314,Z314⟩,Z1337,(R Z2299 u61 61),Z3575⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),(R u128 (R u80 Z2480 80) 128),Z3793⟩,⟨Z922,(R u34 Z1916 34),Z2781,Z3926⟩,⟨Z1132,Z2102,(R Z3228 u125 125),Z4024⟩⟩,⟨⟨⟨Z363,Z4144,Z363,Z363⟩,Z1447,Z2339,Z3619⟩,⟨(R (R Z670 u69 69) u73 73),Z1777,(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨Z970,Z1965,Z2912,Z3945⟩,⟨(R u32 Z1187 32),(R u98 Z2148 98),Z3333,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4083,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1245,(R (R Z2217 u111 111) u123 123),Z3464⟩,⟨Z519,(R u32 Z1502 32),Z2374,Z3697⟩,⟨(R u80 Z804 80),(R u98 Z1827 98),(R Z2670 u56 56),Z3884⟩,⟨Z1046,(R Z2034 u56 56),Z2972,Z3971⟩⟩,⟨⟨⟨Z249,Z4113,Z249,Z249⟩,(R u18 Z1293 18),(R u60 Z2242 60),Z3538⟩,⟨(R u67 Z558 67),(R Z1552 u96 96),(R u63 Z2402 63),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z2736,Z3911⟩,⟨(R u18 Z1094 18),Z2070,Z3195,Z3999⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4130,(R u67 Z331 67),(R u67 Z331 67)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2320,Z3589⟩,⟨Z632,(R u98 Z1739 98),Z2511,Z3801⟩,⟨(R Z940 u3 3),(R u98 Z1932 98),Z2788,Z3931⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2116 u73 73) u97 97),(R u128 (R u127 Z3298 127) 128),Z4028⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1469 u31 31) u61 61),Z2344,Z3635⟩,⟨(R Z695 u16 16),(R u67 Z1781 67),Z2598,Z3854⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨(R Z1205 u56 56),(R u98 Z2160 98),Z3341,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z4095 u56 56),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1254,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z528,Z1510,Z2378,Z3716⟩,⟨(R u80 Z810 80),(R u98 Z1839 98),(R Z2695 u124 124),Z3896⟩,⟨Z1058,Z2042,Z2997,Z3975⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R u18 Z1308 18),Z2254,Z3546⟩,⟨(R (R Z590 u16 16) u28 28),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z2457 u16 16),Z3773⟩,⟨(R u82 Z906 82),Z1892,(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨(R u82 Z1109 82),Z2080,(R (R Z3199 u61 61) u64 64),(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z335,Z4135,Z335,Z335⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨Z643,Z1746,(R (R Z2537 u81 81) u97 97),Z3810⟩,⟨Z950,(R u98 Z1942 98),Z2805,Z3935⟩,⟨(R Z1176 u95 95),(R u34 Z2125 34),Z3319,Z4033⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4154 u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1473 u31 31) u61 61),Z2356,Z3642⟩,⟨Z706,(R u67 Z1791 67),(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨(R u82 Z1009 82),Z1985,Z2948,Z3955⟩,⟨Z1215,Z2175,Z3417,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4104,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1262,(R u60 Z2229 60),Z3496⟩,⟨Z544,(R u32 Z1515 32),(R u63 Z2388 63),Z3733⟩,⟨(R u80 Z818 80),Z1852,Z2719,Z3901⟩,⟨(R (R Z1074 u69 69) u81 81),Z2046,(R Z3017 u124 124),Z3980⟩⟩,⟨⟨⟨Z303,Z4121,Z303,Z303⟩,(R u82 Z1323 82),(R Z2275 u124 124),Z3560⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R (R Z2461 u16 16) u64 64),Z3787⟩,⟨(R u82 Z912 82),Z1905,Z2762,Z3920⟩,⟨(R u82 Z1121 82),Z2089,(R u128 Z3215 128),Z4018⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4140,(R u67 Z345 67),(R u67 Z345 67)⟩,(R (R Z1393 u95 95) u123 123),Z2332,Z3614⟩,⟨Z660,Z1763,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u67 Z960 67),(R u98 Z1950 98),(R u128 Z2902 128),Z3940⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3325,Z4039⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4159,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1490,Z2361,Z3670⟩,⟨Z735,(R u34 Z1802 34),(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨Z1021,(R (R Z2009 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3960⟩,⟨(R Z1229 u96 96),(R Z2191 u59 59),Z3437,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4064,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1236,Z2200,Z3460⟩,⟨Z513,(R (R Z1499 u95 95) u125 125),Z2368,Z3688⟩,⟨(R u80 Z752 80),(R u34 Z1813 34),Z2647,Z3881⟩,⟨Z1038,Z2020,(R u60 Z2968 60),Z3967⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1285 u73 73) u81 81),(R u60 Z2239 60),Z3524⟩,⟨(R u67 Z555 67),Z1534,(R u63 Z2398 63),Z3758⟩,⟨(R (R u80 Z829 80) u96 96),Z1866,(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨(R u18 Z1087 18),Z2064,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z3993⟩⟩,⟨⟨⟨Z315,Z4127,Z315,Z315⟩,Z1341,(R Z2300 u61 61),Z3577⟩,⟨Z628,(R u98 Z1735 98),(R u128 (R u80 Z2481 80) 128),Z3794⟩,⟨Z924,(R u34 Z1917 34),Z2782,Z3928⟩,⟨Z1135,(R (R Z2112 u73 73) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4025⟩⟩,⟨⟨⟨(R u80 Z399 80),(R Z4145 u56 56),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1452,Z2341,Z3620⟩,⟨Z671,Z1778,(R u98 (R u82 Z2586 82) 98),Z3840⟩,⟨(R u18 Z971 18),Z1969,Z2921,Z3947⟩,⟨(R u32 Z1190 32),(R u98 Z2151 98),Z3335,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4085,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1247,(R (R Z2219 u111 111) u123 123),Z3465⟩,⟨Z522,(R u32 Z1503 32),Z2375,Z3703⟩,⟨(R u80 Z805 80),(R u98 Z1828 98),Z2679,Z3885⟩,⟨Z1048,Z2039,(R u60 Z2977 60),Z3972⟩⟩,⟨⟨⟨Z251,Z4114,Z251,Z251⟩,(R u18 Z1297 18),(R u60 Z2243 60),Z3539⟩,⟨(R Z561 u73 73),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2435,Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z2745,Z3912⟩,⟨(R u82 Z1103 82),Z2074,Z3196,Z4002⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4132,(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3591⟩,⟨Z633,(R u98 Z1740 98),Z2512,Z3803⟩,⟨(R Z941 u3 3),(R u98 Z1936 98),Z2800,Z3932⟩,⟨(R (R Z1155 u31 31) u55 55),Z2117,(R u128 (R (R Z3316 u96 96) u124 124) 128),Z4029⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1470 u31 31) u61 61),Z2345,Z3637⟩,⟨(R Z697 u16 16),(R u67 Z1782 67),Z2604,Z3858⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨Z1211,(R u98 Z2163 98),Z3352,Z4049⟩⟩⟩,⟨⟨⟨⟨Z158,Z4097,Z158,Z158⟩,Z1256,Z2223,Z3491⟩,⟨Z531,(R u32 Z1512 32),Z2379,Z3719⟩,⟨(R u80 Z812 80),(R u98 Z1840 98),(R Z2697 u124 124),Z3897⟩,⟨Z1064,Z2043,Z2998,Z3976⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4118,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1316 82),Z2256,Z3547⟩,⟨(R u80 Z604 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2458 u16 16) u64 64),Z3774⟩,⟨(R u82 Z907 82),(R (R Z1900 u69 69) u97 97),(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨(R u82 Z1113 82),Z2083,(R (R Z3200 u61 61) u64 64),Z4011⟩⟩,⟨⟨⟨Z336,Z4136,Z336,Z336⟩,(R (R Z1390 u95 95) u123 123),Z2329,Z3596⟩,⟨Z647,Z1751,(R (R Z2538 u81 81) u97 97),Z3813⟩,⟨(R u67 Z951 67),(R u98 Z1943 98),Z2898,(R Z3936 u56 56)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2126 34),Z3321,Z4034⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1478,Z2357,Z3644⟩,⟨(R u80 Z713 80),(R u67 Z1792 67),(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),Z2958,Z3956⟩,⟨Z1218,Z2183,Z3424,Z4055⟩⟩⟩,⟨⟨⟨⟨Z184,Z4105,Z184,Z184⟩,Z1265,Z2230,Z3498⟩,⟨Z545,(R u32 Z1516 32),(R u63 Z2390 63),Z3735⟩,⟨(R u80 Z821 80),Z1854,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R (R Z1075 u69 69) u81 81),Z2047,(R u60 Z3085 60),Z3981⟩⟩,⟨⟨⟨Z308,Z4123,Z308,Z308⟩,(R u82 Z1325 82),Z2276,Z3561⟩,⟨Z619,(R u34 Z1714 34),(R u128 Z2473 128),Z3789⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),Z2773,Z3922⟩,⟨Z1126,Z2091,(R u128 Z3216 128),Z4020⟩⟩,⟨⟨⟨Z346,Z4141,Z346,Z346⟩,Z1423,Z2333,Z3615⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1768 u3 3),(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z961,Z1958,(R u128 Z2903 128),Z3941⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2135 34),Z3327,Z4040⟩⟩,⟨⟨⟨Z478,Z4161,Z478,Z478⟩,(R (R Z1495 u95 95) u125 125),Z2362,Z3672⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1803 34),(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),(R Z2963 u125 125),Z3961⟩,⟨(R Z1232 u96 96),(R Z2193 u59 59),Z3439,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
