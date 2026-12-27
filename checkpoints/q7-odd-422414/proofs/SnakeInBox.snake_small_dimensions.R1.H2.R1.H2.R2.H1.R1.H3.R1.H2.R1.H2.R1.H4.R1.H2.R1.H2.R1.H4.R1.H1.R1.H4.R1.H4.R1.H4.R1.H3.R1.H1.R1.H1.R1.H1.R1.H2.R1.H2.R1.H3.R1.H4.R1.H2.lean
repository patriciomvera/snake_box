import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 8389107757) (lf 1859683) (lf 3187075)) (node (lf 14429905047) (lf 129206509478091) (lf 7315726417) (lf 10603487262)) (node (lf 1368103) (lf 1728595) (lf 3482023) (lf 14362001475)) (node (lf 792729753094504590) (lf 119311441666201) (lf 3162443) (lf 792729753094504590))) (node (node (lf 2885902347) (lf 11953940565911115726914) (lf 1941733) (lf 9663963152)) (node (lf 102815008792731) (lf 14027432139) (lf 134706483585203) (lf 1490979)) (node (lf 15637749897) (lf 133055269994707) (lf 3473695) (lf 138552290541646)) (node (lf 97318457376912) (lf 990912328639266970) (lf 3408215) (lf 97318457376912))) (node (node (lf 11745239183) (lf 127007486189767) (lf 7047274569) (lf 10604445726)) (node (lf 1288081172555022350) (lf 12322848423588720623686) (lf 1135041811574325428) (lf 119858445107246)) (node (lf 102266259734699) (lf 16443482325) (lf 3359023) (lf 15033213024)) (node (lf 16443220149) (lf 105180088500219139439820828) (lf 3539297) (lf 16443220149))) (node (node (lf 5570256915) (lf 14564270279) (lf 129758144315562) (lf 86871887822876)) (node (lf 123155906789528) (lf 6510223439) (lf 16980484285) (lf 15436529766)) (node (lf 15906218155) (lf 118761685926038) (lf 3408193) (lf 133056611369066)) (node (lf 1414163272302936090) (lf 6510338127) (lf 3375473) (lf 1414163272302936090)))) (node (node (node (lf 1368207) (lf 103916399599773) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 32437673631771) (lf 128656686547147) (lf 202317388120112) (lf 10603749406)) (node (lf 11745435815) (lf 63228026216531) (lf 3211535) (lf 15435874371)) (node (lf 1450033) (lf 1794139) (lf 3342667) (lf 1450033))) (node (node (lf 112161730035853) (lf 1745101) (lf 1612345848116297798) (lf 9664225296)) (node (lf 102265185861787) (lf 14832771277) (lf 134156727763122) (lf 14630469667)) (node (lf 58827026571307) (lf 5973385299) (lf 3195173) (lf 15369683030)) (node (lf 1378133375235407890) (lf 1810525) (lf 3391835) (lf 1378133375235407890))) (node (node (lf 13892837519) (lf 15503794375) (lf 1925227) (lf 12483493946)) (node (lf 87421577519247) (lf 114912858300615) (lf 860249) (lf 126455514972206)) (node (lf 1417261) (lf 48934106587159) (lf 3506479) (lf 133055940280416)) (node (lf 12282380454) (lf 139103322218715) (lf 3359079) (lf 12282380454))) (node (node (lf 1237015) (lf 15638012041) (lf 7315742797) (lf 102265050841116)) (node (lf 319523) (lf 6510223433) (lf 2064608) (lf 12482797626)) (node (lf 1433647) (lf 1777753) (lf 3522881) (lf 1433647)) (node (lf 102816351084699) (lf 6376087583) (lf 3482023) (lf 102816351084699)))) (node (node (node (lf 1630375) (lf 139100905906333) (lf 133056612303075) (lf 3408255)) (node (lf 50029859659795) (lf 5436448843) (lf 64329148424243) (lf 123155906297886)) (node (lf 15503532199) (lf 102157552558725185994768402) (lf 3211543) (lf 117661569302606)) (node (lf 3288719377) (lf 52232909905995) (lf 3490127) (lf 3288719377))) (node (node (lf 43432789811215) (lf 1630279) (lf 127008828350631) (lf 123154966773776)) (node (lf 1286173) (lf 1695823) (lf 8389566579) (lf 15704342563)) (node (lf 58827831861259) (lf 7852499029) (lf 3326245) (lf 138552827412566)) (node (lf 133603213615283) (lf 53332555816989) (lf 3342685) (lf 133603213615283))) (node (node (lf 44533509398543) (lf 15503909063) (lf 1630362445917470762) (lf 14630977626)) (node (lf 15100797085) (lf 114363102478478) (lf 68726792364093) (lf 12483739706)) (node (lf 4094042157) (lf 12617996333166656897046) (lf 3309875) (lf 15704342629)) (node (lf 100617260679318) (lf 139103053766861) (lf 3506535) (lf 100617260679318))) (node (node (lf 100615985504407) (lf 58829979639883) (lf 8389500973) (lf 119857237147676)) (node (lf 160535408902178) (lf 114912858316945) (lf 3227907) (lf 123157785346106)) (node (lf 1360113478899417126) (lf 6510288983) (lf 3227973) (lf 1360113478899417126)) (node (lf 102816283967642) (lf 1843297) (lf 3391859) (lf 102816283967642)))) (node (node (node (lf 5033271307) (lf 581699) (lf 893029) (lf 3539327)) (node (lf 50031738707987) (lf 7315529805) (lf 1666395641519685682) (lf 128653464518686)) (node (lf 15503646887) (lf 133605092925651) (lf 3490077) (lf 15369617486)) (node (lf 97318524526737) (lf 12765570287405265141786) (lf 3162451) (lf 97318524526737))) (node (node (lf 43433863667727) (lf 12027664488512367419458) (lf 127008761233574) (lf 128652524994576)) (node (lf 1302559) (lf 52232104534087) (lf 139104664576213) (lf 102266258800686)) (node (lf 102816082665643) (lf 16443416787) (lf 3162411) (lf 126458467762266)) (node (lf 133053390684339) (lf 53332555767837) (lf 3440993) (lf 133053390684339))) (node (node (lf 1812127763) (lf 5973352521) (lf 130307900137643) (lf 15436284006)) (node (lf 10537345169) (lf 53331750412365) (lf 1711436585126035516) (lf 14631223386)) (node (lf 7315234829) (lf 119311441748119) (lf 3522875) (lf 16912449637)) (node (lf 33539064422427) (lf 139103322218701) (lf 3178861) (lf 33539064422427))) (node (node (lf 118209782161559) (lf 99739700883462732043010058) (lf 130307900154029) (lf 126454307012636)) (node (lf 1482925) (lf 123709085556881) (lf 3326211) (lf 128655343566906)) (node (lf 97318524510351) (lf 123709622509781) (lf 3162439) (lf 97318524510351)) (node (lf 8389107771) (lf 1585320401457315920) (lf 3375481) (lf 8389107771))))) (node (node (node (node (lf 1237129) (lf 8389107741) (lf 63229100089443) (lf 3219847)) (node (lf 14563877001) (lf 129207314784459) (lf 7315726385) (lf 95668115193886)) (node (lf 161631296610338) (lf 50033618231379) (lf 3514795) (lf 14630469699)) (node (lf 96768768688270) (lf 1008925627905638552) (lf 3195211) (lf 96768768688270))) (node (node (lf 5033385995) (lf 1679561) (lf 2007269) (lf 95667175669776)) (node (lf 120407194837147) (lf 14832738507) (lf 133605898215603) (lf 12482723875)) (node (lf 1044931881915957384) (lf 133055538430163) (lf 3490079) (lf 119861129461846)) (node (lf 97318323159184) (lf 120960977617050) (lf 3424599) (lf 97318323159184))) (node (node (lf 13892722831) (lf 13893181639) (lf 860233) (lf 1245219)) (node (lf 10671579287) (lf 12322848423588720623630) (lf 7852597337) (lf 123156980039726)) (node (lf 128654538801323) (lf 16443416725) (lf 3408175) (lf 15369764960)) (node (lf 16443154581) (lf 105181121517887267174711324) (lf 3162467) (lf 16443154581))) (node (node (lf 5570453523) (lf 14564335817) (lf 129207784521898) (lf 10469269532)) (node (lf 123155906789520) (lf 53331750412305) (lf 1139544861982818492) (lf 15704965226)) (node (lf 12685025453) (lf 972895731106496662) (lf 3440961) (lf 138554169589866)) (node (lf 1414162721943142426) (lf 6510338079) (lf 3408241) (lf 1414162721943142426)))) (node (node (node (lf 1630351) (lf 139100906021037) (lf 133606435250403) (lf 3473789)) (node (lf 50029859676187) (lf 128657491853515) (lf 202317387923504) (lf 113260301500446)) (node (lf 127005338443943) (lf 50033618214931) (lf 3244303) (lf 15704342595)) (node (lf 3288719405) (lf 52233044189267) (lf 3359055) (lf 3288719405))) (node (node (lf 1171471) (lf 1876173) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 119857371906203) (lf 15906513101) (lf 1099011914909499570) (lf 15033172003)) (node (lf 58827831877675) (lf 6241820755) (lf 3227941) (lf 126458199326806)) (node (lf 1378164161560985618) (lf 53332555817045) (lf 3473755) (lf 1378164161560985618))) (node (node (lf 13892968591) (lf 127008023109831) (lf 59930565173323) (lf 1245251)) (node (lf 87421510402190) (lf 113813078204559) (lf 206715971502168) (lf 128654538260526)) (node (lf 3288703019) (lf 52232775721031) (lf 3522863) (lf 138553498501216)) (node (lf 12282380438) (lf 123709890977949) (lf 3408231) (lf 12282380438))) (node (node (lf 47830836371475) (lf 8560262142083443769480) (lf 7315742765) (lf 10469531676)) (node (lf 352291) (lf 6510223377) (lf 3162371) (lf 113262180548666)) (node (lf 26941189349391) (lf 53332287348821) (lf 3547567) (lf 26941189349391)) (node (lf 103366643826858) (lf 6376054863) (lf 3506545) (lf 103366643826858)))) (node (node (node (lf 891803995751956616) (lf 1135011022027194524) (lf 1876069) (lf 3441023)) (node (lf 32437673615371) (lf 6241755211) (lf 63228563054643) (lf 10604027934)) (node (lf 12282355879) (lf 102158438002440724053245970) (lf 3244315) (lf 119860592590926)) (node (lf 3288702993) (lf 12765570287955625001034) (lf 3539279) (lf 3288702993))) (node (node (lf 43433863553039) (lf 56630151028807) (lf 127558852821190) (lf 9664503824)) (node (lf 10478164998020038606868) (lf 44535523139599) (lf 7852679253) (lf 16241279011)) (node (lf 90067113590792198824411146) (lf 7852433429) (lf 3162407) (lf 123159932829786)) (node (lf 133603213631667) (lf 68725718605909) (lf 3318163) (lf 133603213631667))) (node (node (lf 10035389090457605750796) (lf 5436416071) (lf 1630362445917274154) (lf 15033630816)) (node (lf 10671562897) (lf 114363102445710) (lf 1711436585663037532) (lf 1491011)) (node (lf 3288702989) (lf 12617996333166656798742) (lf 3326259) (lf 15705350250)) (node (lf 1531963) (lf 121510733389981) (lf 3359083) (lf 1531963))) (node (node (lf 118208171548823) (lf 50033081278475) (lf 110016824868412175078228012) (lf 123155772080156)) (node (lf 1417385) (lf 123709085573321) (lf 3260675) (lf 12483076154)) (node (lf 1360113478899417102) (lf 5973401673) (lf 3260741) (lf 1360113478899417102)) (node (lf 1548349) (lf 53332555800657) (lf 3424627) (lf 1548349)))) (node (node (node (lf 1812062219) (lf 614467) (lf 958565) (lf 10201726992)) (node (lf 50031738707979) (lf 5436448781) (lf 1666395090623021106) (lf 133051511095326)) (node (lf 11879653543) (lf 133605361361107) (lf 3522845) (lf 126457662455886)) (node (lf 97318524493969) (lf 121510733439179) (lf 3277139) (lf 97318524493969))) (node (node (lf 9961593097067841052682) (lf 12027736546106405347394) (lf 1908841) (lf 133050571571216)) (node (lf 17044242358287) (lf 43435743043599) (lf 139104664576181) (lf 11677491246)) (node (lf 129204361732267) (lf 14295916693) (lf 3244331) (lf 128657491050586)) (node (lf 12685058227) (lf 68725987057741) (lf 3473761) (lf 12685058227))) (node (node (lf 3422740499) (lf 7047094345) (lf 129207851638955) (lf 15704719466)) (node (lf 15100780697) (lf 5436465229) (lf 16980549869) (lf 15033876576)) (node (lf 11879686315) (lf 119311441649815) (lf 3277117) (lf 16913309820)) (node (lf 32439015923739) (lf 139103322218653) (lf 3244397) (lf 32439015923739))) (node (node (lf 12282224791) (lf 99740291179273090748661770) (lf 1135037413930598604) (lf 128653330300956)) (node (lf 1876141) (lf 123709085524113) (lf 3350935) (lf 133053390143546)) (node (lf 97318524477583) (lf 119311441764505) (lf 3211591) (lf 97318524477583)) (node (lf 68723570860077) (lf 1843421) (lf 3424633) (lf 68723570860077))))) (node (node (node (node (lf 1630345) (lf 11658900734477227884572) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 972861642219094152) (lf 129207314800843) (lf 7315529777) (lf 12215107614)) (node (lf 161635054706722) (lf 63227757764691) (lf 3547567) (lf 15033172035)) (node (lf 96768768655502) (lf 1008925627905540248) (lf 3244363) (lf 96768768655502))) (node (node (lf 5033517067) (lf 1745097) (lf 1892455) (lf 12214992912)) (node (lf 120409073885339) (lf 15906480331) (lf 134156727894226) (lf 13825064995)) (node (lf 1400875) (lf 133055538446547) (lf 3522847) (lf 123159664394326)) (node (lf 1466419) (lf 120960977551514) (lf 3490135) (lf 1466419))) (node (node (lf 113811198713999) (lf 127008023060679) (lf 128108541542600) (lf 11678187566)) (node (lf 10671579279) (lf 12322848423588720590862) (lf 958569) (lf 11677769774)) (node (lf 128655344107691) (lf 1761367) (lf 3440943) (lf 126458870415456)) (node (lf 100617327796375) (lf 123709890978005) (lf 3309923) (lf 100617327796375))) (node (node (lf 116560313385109) (lf 15638077641) (lf 1941613) (lf 95667980976156)) (node (lf 123155906756752) (lf 5436465169) (lf 3129438) (lf 16241836146)) (node (lf 15906250925) (lf 118761685827734) (lf 3473729) (lf 15906250925)) (node (lf 103916399648939) (lf 6376087639) (lf 3441009) (lf 103916399648939)))) (node (node (node (lf 1368215) (lf 139100906021021) (lf 128658297356515) (lf 3359103)) (node (lf 50031738724379) (lf 128657491869899) (lf 202317119488048) (lf 117658348077086)) (node (lf 12282306727) (lf 63227757748243) (lf 3490065) (lf 16241279043)) (node (lf 3288719377) (lf 51133398278219) (lf 3408207) (lf 3288719377))) (node (node (lf 17043571204107) (lf 1876181) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 119859250954395) (lf 15906611405) (lf 133605831098546) (lf 1876003)) (node (lf 58827831894059) (lf 6241853525) (lf 3260709) (lf 128657222615126)) (node (lf 102816619602099) (lf 53332555817037) (lf 3490139) (lf 102816619602099))) (node (node (lf 113811198828687) (lf 14430101703) (lf 58830516477995) (lf 13825671246)) (node (lf 10671595673) (lf 114363102478534) (lf 2072701) (lf 133052584837166)) (node (lf 4094009387) (lf 48934106488855) (lf 3162419) (lf 15435874405)) (node (lf 100617260679318) (lf 139103053766869) (lf 3424615) (lf 100617260679318))) (node (node (lf 152837887811602) (lf 1663051) (lf 68726792478765) (lf 113260167282716)) (node (lf 417827) (lf 101553310987325458780586000) (lf 3187075) (lf 117660227125306)) (node (lf 26941189316623) (lf 5973401685) (lf 3178821) (lf 26941189316623)) (node (lf 103366643826842) (lf 6376054815) (lf 3539313) (lf 103366643826842)))) (node (node (node (lf 10268844169) (lf 499761) (lf 827491) (lf 3473791)) (node (lf 50029859659787) (lf 7315497035) (lf 1666395641519816786) (lf 15369224222)) (node (lf 127005875364007) (lf 102158438020455122562727954) (lf 3277083) (lf 123159127523406)) (node (lf 401453) (lf 12765570287955625000986) (lf 3244369) (lf 401453))) (node (node (lf 25840603750411) (lf 56630687899719) (lf 127558852821158) (lf 15369109520)) (node (lf 10478164998020038606860) (lf 52232238784583) (lf 8389566549) (lf 16912449571)) (node (lf 90068884478223274941366282) (lf 14564368595) (lf 3211559) (lf 14630559834)) (node (lf 102266796671155) (lf 68725718605853) (lf 3375457) (lf 102266796671155))) (node (node (lf 10035389090457605750792) (lf 5973286983) (lf 1630361895557480490) (lf 1245285)) (node (lf 15100797081) (lf 113813011087502) (lf 1711436585663037500) (lf 13825917006)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3359035) (lf 16241279077)) (node (lf 33539064487979) (lf 139103053766813) (lf 3391851) (lf 33539064487979))) (node (node (lf 12282175639) (lf 58829174300683) (lf 139104127639757) (lf 10469810204)) (node (lf 1482921) (lf 114912858284177) (lf 3293443) (lf 15369453626)) (node (lf 1360113478899384334) (lf 6510288981) (lf 3293509) (lf 1360113478899384334)) (node (lf 4094124077) (lf 1585320401457348696) (lf 3309941) (lf 4094124077)))) (node (node (node (lf 2885804043) (lf 680003) (lf 1876195) (lf 85771570872336)) (node (lf 85232590831888008332066826) (lf 7315628109) (lf 134706483716307) (lf 138549069316126)) (node (lf 15637749927) (lf 133605361377491) (lf 3359007) (lf 128656685744206)) (node (lf 97318457409704) (lf 120410684874907) (lf 3342675) (lf 97318457409704))) (node (node (lf 9961593105863934074890) (lf 12027736550504451858498) (lf 860263) (lf 138548129792016)) (node (lf 1288081172555055126) (lf 52232104534031) (lf 134706483601589) (lf 113261375242286)) (node (lf 129205167038635) (lf 14832836821) (lf 3309867) (lf 133055537627226)) (node (lf 12148170901) (lf 53332555702301) (lf 3490145) (lf 12148170901))) (node (node (lf 5570224147) (lf 7047159881) (lf 129758144512202) (lf 16241590386)) (node (lf 15100780689) (lf 53331750412361) (lf 16980549853) (lf 1491045)) (node (lf 12684992683) (lf 118211661586583) (lf 3350935) (lf 128658296356966)) (node (lf 1414163272303001642) (lf 6510338139) (lf 3342701) (lf 1414163272303001642))) (node (node (lf 14429708439) (lf 99740291233316286277107722) (lf 1067481769849749676) (lf 133051376877596)) (node (lf 1876149) (lf 1008921229322191048) (lf 3416479) (lf 138550948364346)) (node (lf 792729753094504590) (lf 123709622509769) (lf 3293511) (lf 792729753094504590)) (node (lf 68723570860061) (lf 1843417) (lf 3449251) (lf 68723570860061))))) (node (node (node (node (lf 1237135) (lf 139100906021045) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 1269787) (lf 119860593524939) (lf 202317388120144) (lf 102265185058846)) (node (lf 100617059377319) (lf 63228026200147) (lf 3383707) (lf 1876035)) (node (lf 96218677297294) (lf 1008925627771322520) (lf 3293515) (lf 96218677297294))) (node (node (lf 1155085) (lf 1876169) (lf 57731273252903) (lf 102264245534736)) (node (lf 120409073901723) (lf 13758980237) (lf 134156727894194) (lf 14362001443)) (node (lf 32438747504683) (lf 1744981) (lf 3178789) (lf 14362124374)) (node (lf 63225878437907) (lf 120410617757850) (lf 3359067) (lf 63225878437907))) (node (node (lf 11745353871) (lf 14430052551) (lf 128108407095464) (lf 1491096)) (node (lf 10671546511) (lf 12322848423038629232654) (lf 958553) (lf 15369355310)) (node (lf 128655344124075) (lf 52232775721043) (lf 3457327) (lf 128657893703776)) (node (lf 100617260679318) (lf 123709890977997) (lf 3342691) (lf 100617260679318))) (node (node (lf 116560313417877) (lf 15638143177) (lf 8389501035) (lf 12215091228)) (node (lf 123155772539024) (lf 6510223437) (lf 2072801) (lf 16912924796)) (node (lf 12684992653) (lf 118211594469526) (lf 3506497) (lf 12684992653)) (node (lf 103916399583387) (lf 6376087631) (lf 3457393) (lf 103916399583387)))) (node (node (node (lf 1630359) (lf 139100905971869) (lf 133056343867619) (lf 3383707)) (node (lf 32437673615379) (lf 1679437) (lf 1990771) (lf 119857371365406)) (node (lf 127005875314855) (lf 63228026183699) (lf 3522833) (lf 16912449603)) (node (lf 401455) (lf 51133398212635) (lf 3457359) (lf 401455))) (node (node (lf 25840603766799) (lf 125358554317000) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 119859250970779) (lf 15906480269) (lf 2007157) (lf 15435874339)) (node (lf 58827026554891) (lf 5973385237) (lf 3309861) (lf 133055269191766)) (node (lf 133602945179827) (lf 68725987057755) (lf 3244381) (lf 133602945179827))) (node (node (lf 1187857) (lf 15503843527) (lf 1630362445917470794) (lf 14362542166)) (node (lf 10671595665) (lf 936862535504150670) (lf 68727329366109) (lf 138550143057966)) (node (lf 7315234859) (lf 12617996333166656897094) (lf 3277107) (lf 15436914790)) (node (lf 12282282134) (lf 121510733455517) (lf 3457383) (lf 12282282134))) (node (node (lf 10671562903) (lf 50033081294923) (lf 8389501005) (lf 117658213859356)) (node (lf 811043) (lf 123709085573325) (lf 3195139) (lf 119859250413626)) (node (lf 25841409253391) (lf 53332287348809) (lf 3195205) (lf 25841409253391)) (node (lf 103366643761306) (lf 6375989279) (lf 3359091) (lf 103366643761306)))) (node (node (node (lf 13490135177) (lf 21475328048) (lf 860261) (lf 3506559)) (node (lf 50031738740763) (lf 6241787981) (lf 1666395641519816754) (lf 126454441230366)) (node (lf 15503581351) (lf 120410953392339) (lf 3375389) (lf 13825253454)) (node (lf 401425) (lf 12765570287955624935450) (lf 3342673) (lf 401425))) (node (node (lf 43432789794827) (lf 56630687948871) (lf 127558852591782) (lf 126453501706256)) (node (lf 8117414155484147122316) (lf 44535523106831) (lf 13724936101522781798484) (lf 12215238702)) (node (lf 90068884532266470469812234) (lf 14832804051) (lf 3309863) (lf 15369715802)) (node (lf 133053122248883) (lf 68725987057749) (lf 3408225) (lf 133053122248883))) (node (node (lf 7674638247921714299016) (lf 4899528713) (lf 130307900334283) (lf 1876120)) (node (lf 15100797073) (lf 1712209) (lf 1711436585662906428) (lf 14362787926)) (node (lf 7315365933) (lf 119311441748167) (lf 3391803) (lf 16242221170)) (node (lf 33539064487963) (lf 139103322218709) (lf 3457387) (lf 33539064487963))) (node (node (lf 14429659287) (lf 58829979607051) (lf 139104127639725) (lf 15369207836)) (node (lf 1876137) (lf 123709085573265) (lf 3318163) (lf 126456320278586)) (node (lf 1360112928808026126) (lf 6510288969) (lf 3342661) (lf 1360112928808026126)) (node (lf 4094124061) (lf 1585320401457348688) (lf 3252619) (lf 4094124061)))) (node (node (node (lf 5033287691) (lf 811075) (lf 1908965) (lf 86871082516496)) (node (lf 85232590957988797898440714) (lf 7315496973) (lf 134706483716275) (lf 11677319203)) (node (lf 15637815465) (lf 119861130461395) (lf 3408159) (lf 133054732320846)) (node (lf 97318457409680) (lf 120960977617098) (lf 3359063) (lf 97318457409680))) (node (node (lf 10671497359) (lf 118211393167559) (lf 7047274569) (lf 10470227996)) (node (lf 1288081172555055118) (lf 52232104501263) (lf 1103514964915290292) (lf 117659421818926)) (node (lf 129205167055019) (lf 16443449557) (lf 3326251) (lf 138553095848026)) (node (lf 16443154611) (lf 68725987057693) (lf 3514795) (lf 16443154611))) (node (node (lf 3422773267) (lf 14027399367) (lf 129758144512170) (lf 16912679036)) (node (lf 15100747921) (lf 5436465225) (lf 16980549821) (lf 1876150)) (node (lf 11611234445) (lf 118761685926086) (lf 3375425) (lf 138553901154406)) (node (lf 1414163272303001626) (lf 6510338135) (lf 3285391) (lf 1414163272303001626))) (node (node (lf 118209782210711) (lf 120410416455883) (lf 1135037413527748780) (lf 138548935098396)) (node (lf 125356406571176) (lf 1008921229187940496) (lf 3449251) (lf 13825065027)) (node (lf 96768768688294) (lf 123709622509721) (lf 3342663) (lf 96768768688294)) (node (lf 4094009373) (lf 1843409) (lf 3506553) (lf 4094009373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0a3b2c31d06bd 0x11ca3b3c6310322 0x63c31147698832 0x554239476b832e) (w 0xb023b6c487091a 0x1db23b7c2e107c2 0x10aa3b6c4870832 0x8ba3b8c0e901de)) (q (w 0xb4c140877384c6 0xb5c168477585aa 0xb5412f82d08eef 0x1dee03b83648ef3) (w 0x1df6140822f047e 0x5ca3bfc76b0919 0x183c2e44781805e 0x1e16307851c8f07))) (q (q (w 0x10f43a247878abe 0x1e2e307855e8f13 0x2f23c6c787042d 0xbc4168478f812e) (w 0x15a628285688f23 0x17923c9c5fd0bf5 0x12343cac5fb0bfa 0x1df404086468f2f)) (q (w 0xd7c1b2849d08ba 0x136c2118369049a 0x25c37847998972 0xd7c13183868f37) (w 0x139c22e82cd093a 0x10ca3cec4b909b6 0x10ec3c4879f8816 0x1c1b247a189ce)))) (q (q (q (w 0x99c3d2c2d30f47 0x139c32947a784ca 0x1eae03b83668f53 0x1df43d6c381045d) (w 0x1eac24e845d0502 0x1df625c84db0846 0x17e43d5c60f0a81 0x191421e84cb02e6)) (q (w 0x12c021876b0cb2 0x12bc21187750056 0x17ec2fe85b88f5f 0x1ece1f183f88f63) (w 0x187c21e81970919 0x16e42f287b30d2e 0x1ede21e84ca8f6b 0x1edc39c80970ded))) (q (q (w 0x147405e808703da 0xf8c3d985b50a0e 0x1ed427f85fb0c82 0x1f413582d705ea) (w 0x1ebc1b280690006 0x1e6426f84af0942 0x1e9c21982850f52 0x108c25c8281045e)) (q (w 0x117c092877d0f3a 0x1c3ba451d89b6 0x14743bac35f06ce 0x16d228ec4b90846) (w 0x1ecc060877d8f0a 0x1140c786828f33 0x17943da87b3091a 0x1edc2fd84ff0b72))))) (q (q (q (q (w 0x185c272479d887a 0x1ea629185030f4f 0x183427247af8182 0x1ee62fc87b38a0e) (w 0x108c28e849d0ee9 0x1e4c3db451d8972 0x183c30647758f6a 0xfe43dac4e50b6a)) (q (w 0x10a43c185f88f77 0x15523dec43d0f6e 0xbac31b45558c1e 0x1f06175861e8f7f) (w 0x3c42ba85b30a5d 0x14042e747c38442 0x14723e3c42f0f8b 0x1ee43db451d849a))) (q (q (w 0x1f2e00482d28f93 0x90421c843304ca 0x1e2e3c585408f9b 0x117414284b9063d) (w 0x1a323e7c4db0a3a 0x7dc04b866f019a 0x13f42ab81dd03c6 0x6cc37684e50c22)) (q (w 0x1f3c25681a50dae 0x49439183dd0c9e 0x1c9422e845f050a 0x1f3e26d851d09ce) (w 0x1f4632780750395 0xe7a3e9c00705a9 0x1f4436b47d5850a 0x147628e87cf093e)))) (q (q (q (w 0x1f3e0e580790cb5 0x9943e8c11d088d 0x92c21c8433059a 0x1cb43e786e28faf) (w 0xb5c3ce47cf8a3a 0xda4131838700e6 0xd7c1b382d5059a 0x196c03c86e28f3b)) (q (w 0x1f663db836906c2 0x8841ba83ab07e9 0x15b42ec876d05d2 0x10a420485c309da) (w 0x13fc2e485b90bca 0x1f642fc85fb0a0e 0x8c411f822f051e 0xf743e784a10f3a))) (q (q (w 0x12e4266848f095e 0x1d1c3a8870b0d62 0x1f5c3ae843d09ce 0x179628e84230e5a) (w 0x1cec3b6c31d073d 0x147439684dd0bca 0x98c00382d28bcb 0x8bc11f835f06ce)) (q (w 0xa843b9479d84fe 0x1c3ebc2d30f9f 0x1f623edc35f06ce 0x1f6c125875d0f72) (w 0x108c3ce873b07ba 0x139c3a384b9095e 0x1e762f2851d0e5a 0xda417587750eb9)))))) (q (q (q (q (q (w 0x241b286390872 0xb4c00380430092 0x183c2f047758542 0x1394246860d0fb3) (w 0x1dd414547dd887a 0x17943ce831d049a 0x1cb42738747095e 0x1e6434c45e58a3a)) (q (w 0x98c1ee838700e6 0xb3439d802b05ae 0x1a43ed839f05aa 0x92c1af836706d2) (w 0x1cb42f2840d093a 0x139c211851d0e8e 0x1b2a28ec4b909ba 0x10dc080811502ea))) (q (q (w 0x132c3ae843b0dc6 0x13fc2a085fb0f6e 0xfe42da85b90a0e 0xbd41174541832e) (w 0x18e43bac2f10bcb 0xb3401582d70a82 0x1e66257842305aa 0x14bc07f814901e1)) (q (w 0x15d40e784f7021e 0x1d7422182210dc6 0x1edc265830300d2 0x167c2fd834f06a6) (w 0x16d42dc850709fe 0x97c117828f07f2 0x1ac4257842305ae 0xf7c1b887510e16)))) (q (q (q (w 0x2c16844f78462 0xe7c39d879909ee 0xdc425d84b909ba 0x1474273874707be) (w 0x19ec06c865a89ef 0xfd417583b10c72 0xdc43d985b507f2 0x1474273874707be)) (q (w 0x9fc121822e8a0f 0x1e74283873a8f3b 0x141e27b84b90846 0x10c31c82eb0a81) (w 0x46437145418056 0x17ec3db875d086e 0x9941fc85b909fe 0xb4c16b82a1045e))) (q (q (w 0x150625784230a82 0x15022fdc2d70f75 0xdc425c84f70a0e 0x1474273874707be) (w 0x141e2a0879889ef 0x16943db85030bfd 0x8c4127834f0eba 0xf7c1b884af0a0e)) (q (w 0x139c3a384f70602 0x1b8227bc51d0972 0x74436d83710f7a 0xa0422e8401093e) (w 0x90c008800f045e 0x12bc2118231049e 0x141e26d84b909ce 0x1792292c5050a49))))) (q (q (q (q (w 0x10c16a82d30502 0x17962fb85da8a83 0x17fe07884730a56 0x88423985e50ae1) (w 0x14362df850c88e7 0x44c2f2c13f030d 0xbac3cb87b68f33 0xdc4257843d032e)) (q (w 0x1e5c3df87ba8f2f 0x1e623cbc37107be 0x15043cb47998096 0x1e5e21184b90a0e) (w 0x5c43cec7ab0bc1 0x117c16b8125091a 0x2424f86c305a6 0x73c0e581010226))) (q (q (w 0x65c32986db00ea 0x136c27387970f42 0x6cc0f5449f8a0e 0xf7c1b887c889b7) (w 0x12bc24f86310c6e 0x1474283854109ce 0x127e21184b909ee 0x10e408e87cd088d)) (q (w 0x141c24f840b0866 0x127e28e84f70846 0xb4a27bc23105a9 0x1a40e545078462) (w 0x150617583f88a3b 0x1e5e1ee83df0e45 0x1e5c39283e50e65 0x1e8604b80be8f2f)))) (q (q (q (w 0x7223dfc7d705a9 0x10f43bf47cd821e 0xf741f1868e8eff 0x1ccc1f486908faf) (w 0xdc43dd47d78fae 0x12323edc6ed0de2 0x17841fc87df8992 0x45c21b47e18b6a)) (q (w 0x1f9617b82d28fc7 0x6ac29386010a99 0x1fc065454d81e2 0x97c13183648fcf) (w 0x17263ec85c88fd3 0x5d23f5c5550abd 0x15c23f6c5010a8e 0x8842d787ef8bee))) (q (q (w 0x45421a47f18782 0x85c3c380c08fe7 0x1fde2df85bc8feb 0x163a3fcc3f70ace) (w 0x16fc2c8458f8bd2 0xfda3fdc5490b23 0x18242b0477d8efa 0x1ffe10b87fd8c0e)) (q (w 0x169a400c3e50d1d 0x18242ab45a78c1e 0x2016179822e9007 0x2012403c24b0599) (w 0x184c2724805878e 0xf641eb822e8c27 0xf4413f83a487af 0x1eb61bd87ac87b3))))))) (q (q (q (q (q (q (w 0x20261f383eb0e45 0x15922a3c5010a8d 0xfac39247ed8fda 0xf7c361480b87c2) (w 0xbbc117480d8d7e 0x1a741f68730901f 0x1a2c1f687109023 0xfbc1f5868c9027)) (q (w 0xf9436c48139026 0xf7439b48158dae 0x106422748178e86 0x17f42d14819882a) (w 0x167e307859e8b47 0x206e10b87b30abd 0x152a40ec5e90c29 0x4540e8454b8a0a))) (q (q (w 0x20861e8822e903f 0x208e36d83710dad 0x181a412c59f0b69 0x140c29148278c12) (w 0x148e39480fe8a07 0x3fa414c56d0441 0x13ec298482b8eb6 0xf7c34844fb81e2)) (q (w 0x108c253453187da 0x1ed41fb482d883a 0x1bc41ef86ec905f 0x20ce205845e9063) (w 0x162a3f6c7ed042d 0x20de2da88358c1e 0x168441cc6090b51 0x14862c785208b43)))) (q (q (q (w 0x20ee34183ed0d7d 0x20f634a83ed0e51 0x1c8a400c8010d19 0x200640083ed07d2) (w 0x1ce241fc115030d 0x7dc33f48418612 0x80c40d484383f2 0x1bdc0fb8678908b)) (q (w 0x199410186ce908f 0x212e21e842c9093 0x14c439283e30d19 0x1d141f186968a63) (w 0x213e2018698909b 0x100c3a348518d36 0x21441f1874910a7 0x1a541f1874290ab))) (q (q (w 0x107421184a490af 0x1a5c044867890b3 0x16fc30b485b8dee 0x98c15082fe8c2f) (w 0x179a42ec2d305aa 0x2186246885f8a02 0x1cca431c3710d7d 0x2196339874b076a)) (q (w 0x219e112822905fd 0x17e42e9c60f0ba5 0x21ae12782d290d3 0x21b60fe812d03c1) (w 0x17ba2f9c5fd0be5 0x93416945ef8c1e 0x21c62f785e090df 0x21ce38a83e70e65))))) (q (q (q (q (w 0x149c43ac60109d5 0x4bc43bc0f10002 0x18242f8412f8252 0x21ee096817690f3) (w 0x17c62f886090b95 0x1a7243ec55f042d 0x1e2c10b487f8962 0x6340fc888182e6)) (q (w 0x22160d281c69107 0x13ae27684eb0001 0xb4a276c8270bc5 0x12c424c4887801e) (w 0x222e0ad81449113 0x1c7a3f5c7eb03c1 0x1b52446c74907c2 0xe8a447c6db07c2))) (q (q (w 0xf843894891814e 0x1562439c87307ba 0x12c426b45058a0a 0x103e20e840e8ab3) (w 0x1c42449c28505a9 0xa1444ac71507be 0x123244bc80b0f2e 0x162a44cc2eb0322)) (q (w 0x14042b2458b8fb2 0xf841f1868a8a03 0x1c541f786908fb3 0x1f5c14287d98fb2) (w 0x227609f81829137 0x194a280c5010bcd 0x1a1244fc64107c6 0x2082450c6db07c6)))) (q (q (q (w 0x228e1cf8821879a 0x1a0a44ac80b1129 0x175a452c6c307c6 0x58c0c145d78bd2) (w 0x46c0c1415d82ba 0x22a630485d4914f 0x5ca455c50503b9 0x64444c879d8f3a)) (q (w 0x22b6024888e9133 0x22be3a283e10e35 0x15b42ccc6010b31 0x160630085809163) (w 0x22ce11082790ada 0x201245ac4b10e41 0xa141d34805878a 0x22e623384d8916f))) (q (q (w 0x4445dc3ff05a5 0x12400680ca917b 0x230611f8364917f 0x173422a82b9085d) (w 0x151427e84ff0baa 0x100c09681770a86 0x13f6233848a8573 0xb5227fc5fd0b99)) (q (w 0xf1c11745458496 0xf1e1e3839e8b9b 0x342eac01106cd 0x230e19e822e8bfb) (w 0x231615487e906c2 0xe8a463c01106c9 0x3e40d148c98546 0xde41be822e9197)))))) (q (q (q (q (q (w 0x233e1268366919b 0x1732468c3fd06c9 0x3cc0cf48d3878a 0xb241af419f8342) (w 0x12342e4842c8343 0x17262eb8452885b 0x122a407c2f3101d 0x13416a479d8f3a)) (q (w 0x443a856c91ab 0xf9c36a48758442 0xf9c32848d78db2 0x6cc0e848d98c9a) (w 0x1c4c1f2871091b7 0x6cc0f848099012 0x103620e840c91bb 0x237e38e83e10e8d))) (q (q (w 0x238635e83e10d85 0x1dea2f5c5bf0bd5 0xd0425248e38f5a 0x239618d83a30683) (w 0x1892473c2850599 0x60c3b548e9805e 0x5643e148eb8312 0x135c26c8333053e)) (q (w 0x145c30280b3016a 0xa7e46483a682b3 0x103a199c1b30959 0x182428f44318862) (w 0x23263da83f48a2f 0xe4c476c8390c21 0x9cc43a48ef89ca 0x22c0ac426f84de)))) (q (q (q (w 0x102c25241598406 0x23c6144839e84e7 0x12860df84a1097d 0x76e22a81db0935) (w 0x29c1d3845b03e1 0x23ce233844e897f 0x165228bc5170b51 0x16a617682210fde)) (q (w 0xc0e185830310e9 0xc2e138808b072d 0xd9a3f7c0890179 0xebc1cb48f58496) (w 0x229e453818691ef 0x9ec27c855d0b11 0x6cc35c45898002 0x23ee23a845c91f3))) (q (q (w 0x17ac2de48fd8502 0x17ae13f87908b7b 0x129a297c52f01e1 0xba424348ff8366) (w 0x20dc1604901887e 0x1ea405e490387f2 0x241617084868f53 0xfe2483c2dd07f1)) (q (w 0x183c2da890985c2 0x1ea2306c4e50c1a 0x185c2d2460f812e 0x1844272461789ca) (w 0x24361df88c89217 0x2322487c10d039d 0x18243084911875e 0x134c303c4e50c0e))))) (q (q (q (q (w 0x15de2bb82208c23 0x244e21980110869 0x10a4272881d0b9d 0x1e432245cf887a) (w 0x185630a84e4903b 0x173c36449158bd2 0x245648a85e68b9f 0x16fc2d24917890e)) (q (w 0x78c28286188b4b 0x1f24364491989ca 0x1826304890a9237 0x24763db8795090d) (w 0x247e1af800f06c1 0x2486168800b0599 0x248e467824d0fa5 0x73a492c2e107ed))) (q (q (w 0x24a60088927801e 0x1302495c2e10915 0x340e5492d837e 0x24b4256492f8392) (w 0x24c6205892d894a 0xfe2499c2eb07ed 0x121c2f385e90b76 0x15b22f4c2d70bcf)) (q (w 0x15b611085c30c02 0x88249ac43d0851 0xb8441745718ae2 0x24e621d8912926f) (w 0x10e249dc24f0871 0x155a3e8c4330fa2 0x18260f085578c12 0xd8a488c3dd1221)))) (q (q (q (w 0xda446443638462 0x24fe1408920927b 0xf1a4a0c22f101e 0x25c1cb43c78506) (w 0xd9c03c83869287 0x15d4110494586be 0x251e141839e8aeb 0x132a4a4c15508e5)) (q (w 0x22c411047b18f62 0x16b62df85ac9163 0x1b0a2abc55703bd 0xa1c22e494b9192) (w 0x253e08081c8929b 0x191240ec81d0d6d 0xa1449149518f5a 0x25561d4882e92a7))) (q (q (w 0x23b627288ed0729 0x132a4abc3c50fa9 0x92c1af49598876 0x257601880be92b7) (w 0x13024afc2310589 0x108423e44c18846 0x111620f844488fb 0x11fa223c41f088d)) (q (w 0x108423d447f8842 0x128621184a088f7 0x12da09ac0eb0269 0x86411e44b78836) (w 0x9f610d827c847b 0x9e213dc21b04f5 0x3ac09b42798436 0x6ae07681aa826f)))))))) (q (q (q (q (q (q (q (w 0x40a0d4c0ed0351 0x87418a410381d2 0xc4610e8310862b 0x4ca189c21d0625) (w 0x3a4082413381d6 0x8ee10c823a820b 0x101a11cc2190471 0x3bc202440781de)) (q (w 0x10260778408880b 0x1e3a456c8ad1141 0x1d4487478f87d2 0x23de1ee88f6921f) (w 0x16222a6c0ed0a99 0x3ac09745898436 0x9be10d826e825f 0xc0a481c3e11205))) (q (q (w 0x13d40004303843a 0x13e627c800089eb 0x2277c4ef0001 0x13cc00044f189e2) (w 0x13ce29380f08003 0x3c2293c52901e1 0x14b407845298a56 0x14ae2b7822081e3)) (q (w 0x1392110c5730441 0x16fc28c44e58c32 0x143e2b5850e8a33 0x170a28dc56b0a35) (w 0x18042bc452d8c02 0x14ce30085328ad7 0x160a29cc6010a71 0x180c277456f8c06)))) (q (q (q (w 0x149e301852689df 0x13c2295c6030a55 0x17dc29444f18bee 0x15c62fb85708a53) (w 0x3c2000c5df0001 0x177c11040f18bbe 0x15ce2d9857c8443 0x13d22bcc5b30b0d)) (q (w 0x16cc2ba44f58b66 0x14fe2ae853e8aeb 0x13e22a9c55d0aa5 0x87c20344f98aba) (w 0x101610f8404880f 0x101a204c21f0811 0x10542024407882a 0x102620a8408880b))) (q (q (w 0x1282208c41d0821 0x20c43ed44a18672 0xdcc1b685748abb 0x160e40e83648afb) (w 0x1f422c3c2310599 0x94418f45b3849e 0x122410a84d48b7f 0x1854485885f104e)) (q (w 0x177e13888ee8b87 0x1f0a2fbc2590f85 0x4040e746018882 0x186613f89208c07) (w 0x12b21a0c3370681 0x2fa3edc4a70672 0x2fc34145218a42 0x23cc2eb861491df))))) (q (q (q (q (w 0x1ac27c49618d96 0x13ea4b2c0c112c7 0x212410b49678402 0x191406f80db0ed6) (w 0x139c3d9855f1093 0x7e4280821692d3 0xc2e1da830a92d7 0x1672276c4ed09a9)) (q (w 0x40421b496d89f2 0xb9429082c292df 0x9441b345218062 0x25ce18083a292e3) (w 0x135a2e8c5ad0ba1 0x12c41da82030ffe 0x25de03487a892eb 0x11fa4bcc0bd0d05))) (q (q (w 0x25f6231897b82c2 0x69428e497f88ba 0x1edc43488f28a3b 0x247a434c4b10806) (w 0xe744904981862e 0x11c423787c29307 0x261e2338486930b 0x15fe27c857f0475)) (q (w 0x206a4c4c28512fd 0xed41ca498b83f2 0x2c1b3498d8116 0x264636380fe931f) (w 0x10d2458c8b10625 0x15ec11e49938202 0xddc1f9852b0582 0x265e23384d2932b)))) (q (q (q (w 0x191406c876b0fc1 0x1fdc1fb83b10cca 0x266617087a70f66 0x125a4cdc32306bd) (w 0x8f4160499d8802 0x2686128877a933f 0x12924d1c40b08b9 0x132a4d2c4b90632)) (q (w 0x1e41b244b7896e 0x26a625d84a6934f 0x264440e810f039d 0x251240ec211041e) (w 0xa4c16049ab893a 0x17418a49ad852e 0xa224d7c34f06a6 0x6944ce49b1854a))) (q (q (w 0x15c42d783c2933b 0x16be431860c8787 0x125c24a80630621 0xb0400f827c9367) (w 0x2044b849b5858a 0x19144d086c892e3 0x8c43bd49a186d2 0xfcc4d08403136a)) (q (w 0x1aec36285710b0a 0xda4322837706ea 0x17cc2c889b30776 0x20a42cc86130f4e) (w 0x1aec36283bb0962 0x1dee1ba8377068a 0x15ec2c2823d1369 0xdd41bb852b0ae2)))))) (q (q (q (q (q (w 0x8c4471452b87e6 0x1124295828f135a 0xd1435d86c50d8e 0x1cc4bc452b8c8a) (w 0x9441b2407380d2 0xe9404380730af7 0x1aec362899504da 0xdd41b483450752)) (q (w 0x164427285250c8a 0x14ba4bcc6c90f4e 0x267c22985730296 0x25e414e82930916) (w 0x1a7c362852b0d96 0x22a41f98377068a 0x217c3d385911216 0x1b042d7860d0c2a))) (q (q (w 0xa744a4452b9332 0x252621e8487091a 0x25e635d86c50892 0x265614e8293089d) (w 0x130c243846b0a5d 0x15d441485991366 0x25e43658403132a 0x17cc454885f0a56)) (q (w 0x1dec309890b0c2a 0xd1434f86bb0d8a 0xdd41bb89990b5e 0x247a295c60d07e6) (w 0x14ac366477b863a 0x16bc30683690ef6 0x265a295c9990d82 0x14ac49b45af8962)))) (q (q (q (w 0x266612484388a57 0x13024d0c0a503d9 0xefc1fa41c18382 0x26ce05286650983) (w 0x6da4dbc4650bcd 0x26e60f881ef0376 0x26ee25d81b1094d 0x135a4dec237069d)) (q (w 0xed40ac49bf898e 0x14ac42486c282b3 0x121a424c4e50ad2 0x266a4e0c2db08de) (w 0xe924cdc225048a 0x139c42449c384da 0xe92295c52b0d86 0xc8447848498512))) (q (q (w 0x27160d981c891e3 0xf3e1e983cf045d 0x117423182ad12f5 0x14a429d8134855b) (w 0x26d42c0882887a7 0x271e0d3849892f7 0x1ec4e4c119039d 0x27361b483f89397)) (q (w 0xd523e7c3350f9d 0x5024e7c30d00d6 0x11e622e846308f2 0x1dca4e8c0810af5) (w 0xe7a3b9c33d0552 0x7e410b49d38642 0x23ee14188fa93ab 0x121a4ebc1b703d5))))) (q (q (q (q (w 0x121426c49d98876 0x13cc29c813293b7 0x184c2f984948a73 0x277e21d843293bb) (w 0x12324f0c0cf0c45 0x8444c8496b92d6 0xc244de420f841e 0x15b420342118c2e)) (q (w 0x2646154822e8c2f 0x24ba4dec31f0949 0x14b427949e38366 0x9b42c349e58812) (w 0xab411489d28b0f 0x92c21949e79312 0x22ce01288b293d3 0x23ba4f5c3350fa9))) (q (q (w 0x8ba477c02b0092 0x5840a049ed8502 0x1e9612687a493df 0x27c6414858104f5) (w 0x27ce1fb82d70f49 0x2124f3c28513cd 0x23ba4fac00f000a 0x16f424549f7810e)) (q (w 0x27ee11d834e93f3 0xb324f5c33d13d5 0x128427149fd8482 0x160e1b485828943) (w 0x27fe14289f70749 0xe92500c2851241 0x260e14287d51306 0x21c1a788ef09ed)))) (q (q (q (w 0xa143ea83a50602 0x280e12587ca89ef 0x10e2502c2c9073d 0x1f423e5c24b0f96) (w 0x11423e5c7cb04ca 0x14bc23584890296 0xba417384b30aea 0x1aec362891b087a)) (q (w 0x1ecc2f084030d3e 0x246e364890b1152 0x1ae2503c19509f5 0xa8c4614a0991b6) (w 0x102c3e5879e8547 0x12a23e5c24b0d8e 0x1a0c25c878f11f2 0x98c034807f128a))) (q (q (w 0x1e3e125895b11ea 0x102c36382250b65 0x1af44f986be8b67 0x252c1b486c30a56) (w 0x1b0c4a583710f6a 0x1e46140879091f3 0x27a24a5c2810599 0x201a24ec95b093a)) (q (w 0x6ec0da49f38516 0x28362a781a89417 0x17d2507c1a50935 0x17a45014a118aea) (w 0x92c4f484390876 0x114448088b28bd3 0x18544b088a910be 0x1aec36284031216))))))) (q (q (q (q (q (q (w 0x22ce36584670a56 0x184c2d1823b06a5 0x114c00f80be9203 0x2402509c1310126) (w 0x15dc414856b12c6 0xeec1db83f305d2 0xb5429289fe9203 0xb5c1fc824d0b82)) (q (w 0x1b041d48983050a 0x1af436188f9075e 0x17a436449638a56 0x1b2c20888b308ce) (w 0xedc29586bd12c6 0x1b0c47c83af0776 0x11e44c445e98d9a 0xb54003857b081e))) (q (q (w 0xa141d280a5049a 0xd94006843892c7 0x104445986c90496 0xea42f4836912c6) (w 0xefc33283bb076e 0x23e436783af0d82 0x1b3429586bd0d86 0x10c12782d48bd3)) (q (w 0x279c4e9840f10ce 0x25ca433c983050a 0x8ec35c834f1366 0x24044148a130ad6) (w 0x1aec36283f905d2 0xeec1db83a90d3e 0x1b0c47c83af0d82 0x1ecc2da84670a56)))) (q (q (q (w 0x22a43d385a50a06 0x1b2c45988631216 0x1af42f486bf10ce 0xeec1db83a90a56) (w 0x1b0c47c83af0d82 0x13da11dc6cf0d9a 0x17042da85250b3e 0x260c16b86c307f2)) (q (w 0x14ac35e88f90752 0x16d41b8854089ef 0x4c422a48678f66 0x1afc43389e08263) (w 0x199411d86830bd2 0x1b0c36788f9077e 0x1a0c4bb88ce8477 0xc741d180870146))) (q (q (w 0x1af41df86650752 0xebc360823b0a56 0x17a636188f90d9e 0x101c490826d12c1) (w 0x219e29586bd084a 0x22ce08c824f086d 0xb5c174856d10cd 0x1b143d985b507f2)) (q (w 0xeec1db84f70d76 0x8ec2f486bf091e 0x1b0c36783af0d82 0x24c504456d91f2) (w 0x2434189650d6e 0x15dc015804911de 0x1a4118823505a6 0x1aec3628351069e))))) (q (q (q (q (w 0x7448c48678d3e 0x166c3ed8001034a 0x90c02e89af045e 0xb4c05e80bf0462) (w 0x28c47786b90d06 0xc041d18087014a 0xb5c490827f10ce 0x16d428185a507f2)) (q (w 0x13dc20687b30f4e 0x1aec363856d0d92 0x123c1dd83b70d3e 0x1af411d85e90d7e) (w 0x1b041df86650a56 0xea436186cf075e 0xbd43b5456d91f2 0x2764245826b10cf))) (q (q (w 0x5c3d984670bc2 0xc6c365822f0486 0xe941d1828504fe 0x14ac35e86cf0d8e) (w 0x740d581e2802f 0x200c03580bf09f2 0x1e9c48587a90a06 0x28c35c86830aa6)) (q (w 0x191400b8087014a 0xda41f9836f0aee 0x123c2f486bf0ada 0xeec36086650476) (w 0x1b3c1d783bf076e 0x1b0c34f86bb0d8a 0xc8a00bc8f90752 0x10c437423b866a)))) (q (q (q (w 0xb5c29586bd04d7 0x16d42a0862307f2 0x154e35f86c30f66 0x25222b6c24b0b05) (w 0x1ecc2f083f306ee 0x1b14224856d0d92 0x1b041d584cd0d76 0x14ac35e88f90d86)) (q (w 0x92c4cd87d08adb 0x173a2f4c3690d8e 0x8e2341c6c90806 0x95435cc8290ad6) (w 0xeb435d86c50d06 0x14ac36188f90756 0x15b436584110bd2 0x14ac35e86bf0aa6))) (q (q (w 0x154e36086cd002e 0x15b621982670fa1 0x27ea2f4c7b107f1 0xb4a341c8290ad6) (w 0x188c11886cf8086 0xfe42a0834f05ae 0x1ecc3d385b50b4a 0xc24361852b0d7a)) (q (w 0x1ec636086cd0aa6 0x16941fc82e90d05 0x1b143d987a70b6a 0x1ec2341c52b0d76) (w 0x1b0c2a9834510c6 0x16d44e6857a8aa7 0xb544ff8785000e 0x1b0c4c1828505ae)))))) (q (q (q (q (q (w 0x1af412588f90752 0x27dc16a47b18a56 0xc5c117827f07b2 0x21be12586c70bfa) (w 0xda4477c00d06c9 0x21bc3c285b507f2 0x10e450182d704ca 0x92c3d8841113d2)) (q (w 0x1af400b85530d86 0x218c27b47b18a56 0x1ec435f85530d86 0x27dc16b886a90df) (w 0x1e9c2da850307f2 0x1b0c18083a30f66 0x1af42a988f90752 0x12cc4ac49018a56))) (q (q (w 0xa5c11886830866 0x17e42d283f9069e 0x24043d987a70b6a 0x1afc21288f90d86) (w 0x1b3443784110f62 0x1ec636187b110c6 0xa1416b89b708b9 0x246c3dd486f9306)) (q (w 0x1af421e886f0d96 0x23e41d486c30a56 0x1ec4364840f0aa6 0xaac117486f8d9a) (w 0x1fa429280729203 0xe9411785ed010e 0x260c14288fb12f2 0x1af426683a90d8e)))) (q (q (q (w 0x8c42c140738a56 0x1cc36584030b9e 0x218c1bb89810c8a 0x1b2400b85530d9a) (w 0xfcc1b487b1081e 0x23e4437832d0d86 0xaac152880680e7 0x128c3e6820f09c6)) (q (w 0x88c11487d1128a 0x122a107c24b0d8e 0xc64232822f10ce 0x217c40e878f09c6) (w 0xfe42e085bb0a4a 0x1b1c10789f305ae 0x1b041d886650752 0x1cc3e586c311f2))) (q (q (w 0x83e00b852b0d7a 0x12722a9c9ab0fa1 0x88c4f9826304ca 0x1b1c10784b90aa6) (w 0x5c03987cb0496 0x160c35b852b0d7a 0x83e29586bd0496 0x102c24f85b31379)) (q (w 0x1204227449d8892 0x14b42fa8407096e 0xfe417488290aea 0xe343fb87931152) (w 0x1a0c3d386131216 0x1afc431849d0d96 0x1aec3628425041e 0x123c266852b0d7a))))) (q (q (q (q (w 0x1b041d583ad00e6 0x83e00b86c311f2 0x15d42fa87b9096d 0x12763da83f905d2) (w 0x15dc3d98a070fc1 0xeac1d683f306ee 0x83c364843d093a 0x1b1436083ad0756)) (q (w 0x23e4361869f0d76 0x5c039848f099a 0xe7c13f8950841f 0xea4363877b063a) (w 0x1af4107807311f2 0x10c311449d8a56 0x93c16987b50a82 0x17ec29586bd0d86))) (q (q (w 0x127436188630d86 0x154e2de848c893f 0x188c3b582eb0a82 0x16ce12182d28b07) (w 0x17ac11785bd85ea 0x173e363831b0086 0x12e411780430b79 0x173c1cf84a504fe)) (q (w 0x13dc206843d0b06 0x23e41d486c30d8e 0x1af4107801700e6 0x1afc24f86c90a56) (w 0x1b0c24e8863093a 0x1ce1848350802f 0x1232107c309069d 0x8fc1af449d887a)))) (q (q (q (w 0x25a400b449f863a 0xbac4fc8540802f 0x14ae2a983f889ef 0xe522a9c4b51309) (w 0xcec0334583811a 0x16f620587d080cf 0xf7c065807d0dad 0x32a2e7c6db1142)) (q (w 0x127437045eb80fa 0xda4411857b0beb 0x1b5444782e307f2 0x159c3fb856510be) (w 0xf7c2a045fb8db6 0x21742bd86d71046 0x1b6c21e86e1049e 0x9341b246238c4a))) (q (q (w 0xbac311848c8ccb 0x159c3fb856510be 0x34c31285fb0db6 0x1b822fdc21701aa) (w 0x123421d843d086e 0x208c1fc85bb10be 0x188e36b86db07be 0xec4373820d0ccd)) (q (w 0x33c3124683875e 0x1af617086d48d3f 0x54c14d832f0f85 0x1b8a059c0b50166) (w 0x54e232846708c2 0x163c24582c304da 0x4940b9429b90be 0x18542a3829b065f))))))))) (q (q (q (q (q (q (q (q (w 0x1b061bf83648537 0x1b9c0c782e50535 0xfac31286b709ce 0xb8c0c686228537) (w 0x1adc312829b0db6 0xfc004800b0daa 0xd140158049008e 0x188e2af89d48537)) (q (w 0x1eea362c1f71035 0x139c41146c785c6 0x1b2e06886668d93 0x23423c7c13f0dc5) (w 0xa6c36b80070016 0x15ac3bf823c8f63 0x85c0b9814d09e6 0x217c02a82c504ae))) (q (q (w 0x15a42a5850f106a 0xfe42e085b50b76 0x5a401586dd0d42 0x1c1b28369115a) (w 0xb8c005829b0dae 0x1ec436d80490daa 0xfe01f8625031a 0x1ada02ac13f03e1)) (q (w 0x85a01fc03f008e 0x10f4430423d83ee 0x9441fc86e10b76 0x95e48f836706d2) (w 0x16ec08b885f0be9 0xd5c04183f90026 0x19c042408386d2 0x6140ad81a301ea)))) (q (q (q (w 0xd940088005030e 0x19e01f82570106 0xda441a895f06c9 0x1adc01986c70fc2) (w 0x1b6c073819700ce 0x19e274804f09ce 0x19c041c0d50c8d 0xebc3fc89d480cf)) (q (w 0x95e06686468347 0x139c373406780ce 0xa6e1d883b50db6 0x143e31280d30c8d) (w 0x233c126839d05a9 0xd9419a87be8beb 0x54a363c8cf049a 0x1e3e35b84670f1e))) (q (q (w 0x223c1ef86c70dad 0x1ec61f8803f0dbe 0x1b7c36380670da9 0xc0a033c50f007e) (w 0xe5405a801908de 0x209c10188f709b2 0x16d42db851b0b4e 0x1b7435089330b82)) (q (w 0x199c05086d08033 0x1b9c0cb80190346 0x19c36b86c906de 0x1ec4287808705d6) (w 0xbac3dd40198186 0x6406187b10a1e 0xec412b86668033 0x65c2fd40198032))))) (q (q (q (q (w 0x1b4433380e703ee 0x6436c80a70146 0x143c027803f0186 0x110c4c2401987e2) (w 0x2d603e86c680cf 0xb941ce81530915 0x1b1c1fe86d5123e 0x1b9c01f86df00fa)) (q (w 0x68e287819709ce 0x95e01f85fb0c8d 0x1adc142886d0dc5 0x34007818705aa) (w 0x1b5c1f586d504ae 0x159442f803f0346 0x157c2aa81e1024a 0x21c287819713aa))) (q (q (w 0x199c05386d103ee 0x1b6c27386e70146 0x27542b484e50032 0x139c37380a70da2) (w 0x6436d850f032e 0x54c0f484a88347 0x13641368301095e 0x209c1cb839509ae)) (q (w 0x157c2b086e50b4e 0x65c043821712ea 0x2c405682030536 0x1b6c28784e70dce) (w 0x1b2c0d186d90032 0x205200cc0190db6 0x68c00c88d7016a 0x191a00cc03f0dbe)))) (q (q (q (w 0xfc00c80cb00de 0xfe28084fc8033 0x2d6047809309f1 0x13d20a9c18b09e5) (w 0x14ba0d1c091012a 0x6ec0f8418b8316 0x2940f7425783de 0xcfc19a84a48537)) (q (w 0x146e02081848a03 0x14022d3c13f03dd 0x7c2c445b78816 0x1ade00881868bf7) (w 0x1732218c48f0861 0x222c0c3433d867a 0x13416945cd830a 0x1ec6150828a8d97))) (q (q (w 0x16861cc85a1069d 0x118c22f82a5050d 0xe0c11283848f6b 0xe1650884b68707) (w 0x61225bc6df01fd 0x102c4be47b9808a 0xfa405f47cb9346 0x90411747d18116)) (q (w 0x14c412687d88ff3 0x11840928898902b 0x8bc208843b0556 0x10e421b861f114a) (w 0x12c18e83170fd2 0x248c00380090086 0x201c12582d50056 0x1f5c3ec853110ae)))))) (q (q (q (q (q (w 0x1fa4480480787c6 0x228240ec8e708ba 0x93416a8009039e 0x228242ec5310fb2) (w 0x17842f7849b110a 0xd9c4628a0490c3 0x218c04088a090c7 0x215c11783170fb2)) (q (w 0xbc417a87d70a62 0x20841d142f18fb2 0x2284040853090c7 0xbc4135853090cf) (w 0x219c1b342f18fb2 0x121a436c24d0a62 0x17c424a486f90e2 0xb54003885c8be3))) (q (q (w 0x6fc0db485d8fb2 0x14a6294858490e3 0x14c43ec824d10b9 0x8fc471889e90bb) (w 0xc5c42e827f045e 0x1f5c3ec853110ae 0x1f6443685309117 0x404118842c90db)) (q (w 0x228403c81cf06ce 0xbac21e8197113e 0xbc430f86910a62 0x10442b642f19116) (w 0x1a5c12588571136 0x14c418e87d905e2 0x1a5c34888070fae 0x2662216c86d05e2)))) (q (q (q (w 0x9fc208822f001a 0x10b41b2885d1136 0x215c436831d062e 0xbc434b824b0fae) (w 0x227a178c5310fb2 0x1dfa216c27f0f5a 0xc743a4830110c2 0xf8c43687d70a62)) (q (w 0x103c40e885505e2 0xb5c1ac831d084a 0x10c1ce82cd0012 0x1f5c18b87bf0096) (w 0x21b4298835710ae 0x152c0b9477f8fb2 0x123423085ed024a 0x10dc21c843b0822))) (q (q (w 0x22943b3877f0e8a 0x12c00480430556 0xac16b8263045e 0x215c1ce87bf059a) (w 0xc7417883e30fb2 0x14c41ab87d7062e 0x226c1d2477f90da 0x2421c48078fae)) (q (w 0xc5c3ec88570f7e 0x21b429883570fae 0x215c02587be903b 0xd5c3eb83170fb2) (w 0x123242ec86d0a62 0x1d24180878910c2 0x2074426885506b2 0x1f5c436831d0822))))) (q (q (q (q (w 0x1d9c3bf88070a62 0xbc617883e310ba 0xbc416b842d0599 0x1f6442b80090086) (w 0x14c43eb886d06ae 0xc5c3ec88570f7e 0x21b429883570fae 0x14c43e9836485e3)) (q (w 0x1f6412687d905e2 0x219c1b2442d8a62 0xc5c13f822f047e 0xbc4298885710da) (w 0xbc63ec87d7085a 0xe6c3ec88150599 0x10b63eb886d05e2 0x1fa41cd80070ef1))) (q (q (w 0xc5c17882a9045e 0x215c3eb853110da 0xb52154c7d9085a 0x11c15442f18096) (w 0x14c63f58216885b 0x61c0c4812503ee 0x44c4474767830a 0x28c37886730ece)) (q (w 0x10b44398087014e 0x10b444a85eb0552 0x6ec10945eb8552 0x1ec00c41bb82c6) (w 0x1bc421680a70196 0x1f415442138552 0x84c3cb86c70eff 0x84e2f5842d0e86)))) (q (q (q (w 0x26423e9c23b06c9 0x97c1d383a5066e 0x235444b85cc84bf 0xaa403e800f001a) (w 0x51607981448faf 0x74c2f5842d0fad 0x6fc0da47d98426 0x1b6a0dfc4ad094a)) (q (w 0x28c33987670226 0xaa43ec80cb010e 0xb4a3ecc213085a 0x1f3c1b247b18f62) (w 0x233c46a87cf85a6 0x1d0c15487e9849a 0x1f643cb85eb085a 0x11b623684d48fb3))) (q (q (w 0x84c0e987d70fb1 0x12b2109c42d0bd6 0x53443b442d863a 0x65c01f89d48bd7) (w 0x19b40898766807f 0x29c05180c50dd6 0x84c1f082a9010e 0x1f9a062c88f10e6)) (q (w 0xaa444780c5008e 0x84c1ef83e10e22 0x1f6608a81ce818b 0x314026807b0195) (w 0xaa402685cf0552 0x44c36b45cf818a 0xf7c418866f0ece 0x29c05180870426))))))) (q (q (q (q (q (q (w 0xaa4062804d0b9e 0x233c1ce88d48ecf 0x29c3eb8767049a 0xaa4062804d0b9e) (w 0x13403e87e88b9f 0x173c39b83df0e46 0xaa4062821307ba 0x233c19a8364809b)) (q (w 0x27bc22e40c5849a 0x92c21c421388c6 0x7dc1ea866e8b9f 0x4b444188810e62) (w 0xe9c1d182850e5a 0x97c1684767831a 0x914117425f85aa 0x1fa60c781708faf))) (q (q (w 0x1b0e026818f0d85 0xaa406188170d8d 0x201e20184948fd7 0xaa406185f50fd5) (w 0x17d623284608187 0x39a35cc2190d71 0x21e424c40e78162 0x1fae2a581708933)) (q (w 0x30c154877f0195 0x107c4f4874e8187 0x1f3c47a477f883a 0x1efa2a2c24b0a8a) (w 0x5c219ac33506ae 0x22a42e5478b8f16 0xafc15e842f08aa 0xc7444682b90806)))) (q (q (q (w 0x238443981010bfa 0x13410942b9809a 0x4642fe831d081e 0xae215ec873039e) (w 0xe7415e88df025a 0x73c08c85fd115e 0x23843788715111e 0xaa406580a7009a)) (q (w 0x14c215cc0c310e6 0x237c09681f7031e 0x134109804d11c2 0x4642fe831d081e) (w 0x21cc1f086eb039e 0x21c0e785fd073a 0xae41f0866d014e 0x30c43980cb0146))) (q (q (w 0x1f4061888f0552 0x73c44740c38552 0x30c15480c70012 0x240058438818f) (w 0xaf60c689d48573 0xaa40618049018d 0x30c026880c8187 0x31e2fa848a809b)) (q (w 0x494396885f112e 0xaf4441803f0aca 0xf7c02681910186 0x70c032403f85d6) (w 0x1d9c27180b70672 0x3341ea8465004e 0x19bc22980530146 0x7cc0fb88a90a1a))))) (q (q (q (q (w 0x5cc44085430a92 0x9b4142872d025a 0x28c1ea83a4804f 0x217c063872c80a7) (w 0x22042b28125025a 0x14c33781f7047a 0x20c401f8731004e 0x30c3cb88950552)) (q (w 0xbac026819107be 0x32c03d86d6804f 0xaa4029c0a7007f 0x10e2032c0c30f2e) (w 0x19401340b7801e 0x2254154804907be 0xb5c24540278186 0x34c327406588ca))) (q (q (w 0x30c15480270c5a 0xf7c029402787be 0x1e5c15480270056 0x19449040538186) (w 0x1cb4032c89708c2 0x217c0f08125025a 0x85c2af85650aaa 0x21c051866f03ee)) (q (w 0x14c4188797112a 0xaa402683df031e 0x9c015803f0186 0x9e06182a907be) (w 0xec04e804f01cd 0x403885090a2a 0x334329403b89de 0xaa401fc1f70ce6)))) (q (q (q (w 0x9c36d4053804e 0x17c01d80ca813b 0x784015801b010e 0x202c05c817303ba) (w 0x13406187970712 0xaa404e86ab0e0a 0x85c2af85550f56 0xee02980270d86)) (q (w 0x49409680650e8d 0x85c2b2885f0076 0x1b0c02680c3112a 0x73a01dc053004e) (w 0x14e45f804d80f6 0x20c415480a7112a 0xee06187970076 0x32a032c3370641))) (q (q (w 0xec36d409d8092 0x1244354027804e 0x4445d80268077 0x200436c804d0092) (w 0x742051c3e51012 0x31e0c380c383d2 0x39e22f82a508c5 0x70e01980390c3d)) (q (w 0x70c345802f0c55 0xa9611b82c48387 0x1232154c2e10c55 0xb842f342bd85ca) (w 0xce601c87ae857f 0xe763a582030ce5 0x1bac34580890cd9 0x143617082c287bf)))))) (q (q (q (q (q (w 0x7e428ac8ab09c9 0x150e27a853c8a63 0x240bf41338266 0x1a5407f45498306) (w 0x44c03a81d08b97 0x17d612780128bcf 0x10d2361c40b0871 0x82c4eb47678816)) (q (w 0x61c09d85cc8f2f 0x202e23b845e8f9f 0x5740f7480d8276 0xec433f415d8272) (w 0x171c2034815875e 0x9c4160481789f6 0x17f400887d2903b 0xe9c14f82889063))) (q (q (w 0x213608981d08513 0x205433883bf0e7d 0x215611b86d4902b 0x1ed242bc4030dc1) (w 0x205443247b5827e 0x21762338698902b 0x146a430c1170309 0x340c248658212)) (q (w 0xa5c2fb4867800e 0x1354269848702a2 0x10f424441518912 0xa6a2fbc18f09a7) (w 0x15ac279429b841a 0xfc401388c890db 0x220e14b87c290e7 0x222e48588a908a1)))) (q (q (q (w 0xe8a446c271072d 0x17c4214488f814a 0x225623389168be3 0x1a3a44bc12d08a1) (w 0x9843cf4899875e 0x73c0da489b84ce 0x24b44de84bb113f 0x1a5414382290b7e)) (q (w 0x93c128800f0022 0x12f444f44bb8816 0xa0c117831b094a 0x924008800f0976) (w 0x8ba25dc40b0d2a 0x102c34a828311ca 0xbac1b88902897b 0x15c273861f0d22))) (q (q (w 0xa8415385bf125a 0x47c25e82870452 0x142e5868d1226 0x4f412882490572) (w 0x1a5425d81b103d2 0x93c34582310816 0xa0c18f42a784da 0x1f6c1288249045e)) (q (w 0x102c34a82a7095a 0x244c0798446854f 0xc6c25284b908fe 0x39c124822f08be) (w 0xa1c2058695054e 0x93c20582a701ce 0xc7c23a892c850f 0x1f2a153c40b045e))))) (q (q (q (q (w 0x21432044bb8452 0x12ec25c84a50676 0x1400782a70b6e 0x268c205869504a2) (w 0x12e423f42a7850e 0xcee114831b094a 0x16141b683730ae1 0x20d42cf89b5069e)) (q (w 0x187c17284870bc2 0x24b408f830100ae 0xabc1558475088e 0x1419d822f051e) (w 0x204c489843b0572 0x1a4c34486950d1a 0x93c34582310892 0x118c4d1816108ca))) (q (q (w 0xa9c1c4840b050e 0x1a12002c24904a2 0x1420584390232 0x92614282d0800b) (w 0xa1e17b804505a1 0xa9e20187c70c29 0x194a157c265088d 0x12ee327833b86e2)) (q (w 0x72225ec2710ec5 0x1434d46958372 0x47c08e8184800b 0x20d629981048f8f) (w 0xcf244fc0390da9 0xd14051433d86fa 0xdf61f489428147 0x2132039c3e500e5)))) (q (q (q (w 0xfa44c6484d8102 0x22961f7895c9143 0x1e82185c3e70615 0xfb44e747a187d2) (w 0x22b61f187a69157 0x24b215fc3e1057d 0x87445848af90b2 0x22fe10d89f09163)) (q (w 0x4ca108c3e70421 0xfbc290413381d6 0x231620c89848a43 0x19a2d0c3e50b41) (w 0x10642a94067882e 0x234607488768aa7 0x2592300c4170c01 0xf8448448d587da))) (q (q (w 0x83e1f2820e91af 0x2492286c3e10a19 0xf9c2ef48df87c2 0x5860b0847c8bbf) (w 0x142e278850b0079 0x73a470c007131d 0xa1414348f98226 0x24261d483a29203)) (q (w 0x10aa489c1570f85 0x8dc3af49178806 0x1c0e7491b8e42 0x8c413685a09247) (w 0x266422345a185a2 0x10f43af4925886a 0x24ce02282d2925b 0x40a4a1c14108bd)))))))) (q (q (q (q (q (q (q (w 0x44c02649458a6a 0x18c41728714809b 0x2566025888692a3 0x257622f80e708fd) (w 0x1c924afc43d0eb9 0x25863a4873300e6 0x258e39784b10e61 0x72a4b2c27108a9)) (q (w 0xc2424a496980f2 0x25d6258875a92e7 0x25e607f89778eae 0x3fa4bec41d01fd) (w 0x3c42ad4981835a 0x156e05581ee81e3 0x12924c1c13f0a91 0x2941d24985863a))) (q (q (w 0x263e10188b8931b 0x7c44c0820903dd 0x264608c81c88413 0x72a4cdc981125d) (w 0x26ae006810d1302 0x230a4d9ca070aed 0x230e1b0836704c2 0x1902491c0091245)) (q (w 0x21e424b49b580f2 0x25740b2845e936f 0x2736293894482cb 0xe9a4e7c4e70d21) (w 0x4540e449d784da 0x2426180890893b3 0x72c0e7810f1301 0x1566303855893c3)))) (q (q (q (w 0x1a2a303c081039d 0xdcc26549ef846e 0x121a4f8c8c500ce 0x1e0c42f8935056a) (w 0x10f426a86050c16 0x3c4f0460b8962 0xb1a4f9c10f0872 0x3fa4fbc7a70b22)) (q (w 0x1c6407f49f98cae 0x19c6044867093ff 0x1cca501c4030e71 0x19c2502c71504e2) (w 0x4b43714671812e 0x25c3304a098da2 0xfa43454a11811a 0x1d0c07f4a1387ce))) (q (q (w 0x285e3a780fe942b 0x139250cc26d08a5 0x230c1d147eb8fd6 0x17aa14fc31d053e) (w 0x230e0ba8171003a 0x4a405c13d1015 0x63c10b4a1b8462 0x287e4d581ce943b)) (q (w 0x7740ef80210269 0x288e20d852e9443 0x2582512c0390e29 0x9c43ae49618b4a) (w 0x289e16282c3046e 0x2492514c467112d 0x5040b880f30202 0x4240c24141824a))))) (q (q (q (q (w 0x28ae017868c8213 0x1cb2516c0270f65 0x1004232844b08ba 0x278c376444b84da) (w 0x279625889e4945f 0x2312518c3b70ae9 0x1354246832d04b2 0x1594413885f09ae)) (q (w 0x131c10b8a338ac2 0x279251ac6a70e02 0x217c3db848908e2 0x10f42b185650f26) (w 0x1c9c51a8217146f 0x152251ac43d0d4e 0x1bb451cc13f02ca 0x28d451dc4cd03f2))) (q (q (w 0x206a51ac72d0802 0x28d439884e7004e 0xe4c1838408947b 0x1c8c29685710756) (w 0x1da414285d90bb6 0x112c0ab871108ba 0xba417382e108ca 0x217c2d6848d0912)) (q (w 0x1c9c38086150f4e 0x1c94013872d0802 0x244a225c73109ce 0x176e246848905ce) (w 0x10f451a844b1479 0x28dc4f28a32946b 0x17dc273873108e2 0x15943d9885f004e)))) (q (q (q (w 0x1a9c39387010abe 0x85c51a86bf087a 0x28ce03a81ce93cb 0x13a433780db0c9d) (w 0x112c51ac4cd0406 0x266a225c43d13ca 0x117c09e899b921e 0x279c40949e58e52)) (q (w 0x37c2744a379002 0x65c316864f099a 0x25241fb4a3d8896 0xdd41bb857705ce) (w 0xba41738576947f 0x28fc3db87bb0966 0x184c42f87f70f26 0x9c39286150f4e))) (q (q (w 0x102451e873109ce 0x1c9c3808a070b8e 0x15d2225c44b0d4e 0x258a51ec37506ee) (w 0x28ba51fc4af11fe 0x17b42b486d713aa 0x146a517c7310912 0x4942294a418202)) (q (w 0x1142e9826d0306 0x37c3274287850e 0x28bc521c1970c5a 0x13a43988467087a) (w 0x112c201872f148b 0xb440928a18948f 0x232250cc0450306 0x176c1ba87b70662)))))) (q (q (q (q (q (w 0x1a9c39387011036 0x123417486130f26 0x1c9430a885f087a 0x291c524c4e7004e) (w 0x1eec2348a3c9497 0x28f630a885f090e 0x12141708a190e21 0x18b42978a3d05ae)) (q (w 0x63c0cb81950d7e 0x18542eb8a4b0312 0x112c35387270e02 0x139c3928027087a) (w 0x278c36b444b948e 0x291e00e81369433 0x15da4edc9db105d 0x193a525c3bb076e))) (q (q (w 0x1b5c3ec8a4d80ea 0x117a527c44b0e56 0xa5c2ba41418282 0x122424584b50886) (w 0x50423284d509b2 0x15943d5882710be 0x1afc4ea855f0ac2 0x1c0437681f9149e)) (q (w 0x1cb439584010e4e 0x50622584050b8a 0x13ec0a4807513c1 0x1ca439386d70c9e) (w 0x10142e3872b0d4e 0x291c0ba4a518896 0x29440a04a4782e2 0x241e1bb89068283)))) (q (q (q (w 0x28ca518c3bb1461 0x29463278a338232 0x171c3538727140d 0x5060a0844b080a) (w 0x294e08a80b70fb1 0x1cac20086bf0dae 0x123c34a4a558896 0xcc4258861694af)) (q (w 0x1354244825b052e 0x1c0423384fd1172 0x1584413844b0e4e 0x185e0a0856510be) (w 0x65426a84b1102d 0x1a9c393861708ce 0x5042b088270896 0x119c49c84888c2f))) (q (q (w 0x45c49d48178802 0x185c10a88169273 0x112c395856510be 0x205e4ea86178282) (w 0x516492814502fd 0x1afc0a281150dad 0x100440b8189031e 0x504224844b0e56)) (q (w 0x185c10b41418dda 0x249407989f2828b 0x63c35f86d7022a 0x1cac2008729028a) (w 0x1f620a0c1410896 0x28d40a0414590ce 0x185e08281708283 0x1cc440bc4e71459))))) (q (q (q (q (w 0x21f4516c14113e7 0x28d652786bf031e 0x28d452cc1f509f5 0x1a9c39384050b8e) (w 0x1c4251ac6ed0896 0x10ec24682e1049e 0x5c40808439086a 0x1ecc27285e10a96)) (q (w 0x1afc0c78a35025a 0x1cac20086ed149e 0x139c39280270896 0x132a51ac1410e62) (w 0x176e2ed83750966 0x10ec527c1190869 0x286436b872f0bb6 0x17e43f0821705d2))) (q (q (w 0x1c04516855f0bc2 0x1cac20086a70e4e 0x1c9451a80270896 0x5060a0873109ce) (w 0x5060a0818f14a9 0x112e0c78a59042d 0x1f1e21a87c71249 0x14e2516c9270871)) (q (w 0x6944a74025804a 0x15543c181dd0856 0x188c22f81250282 0x28ec529872b087a) (w 0x253e2668a390dda 0x28bc244896309d9 0x10f451d894f08ca 0x13b62668a530e56)))) (q (q (q (w 0xea44a7c39f0e45 0x16bc180839104da 0x17bc413880711e6 0x17842f185c30ba6) (w 0x2914244872f12c6 0x1334276872d08ce 0x294c395843d0282 0xe4452487308723)) (q (w 0x20021c8ca530e56 0x4940f780a1014a 0x13b62e987b308a2 0x119c479802508a1) (w 0xe461c886d6804b 0x5c40808a4d039d 0x1eac232845f024a 0x1cac08c8a2c82e3))) (q (q (w 0x1afc2b2885f0bee 0x21f435f8171042e 0x1bb44f2864e82e3 0x122a2f1c17103f2) (w 0x178419584431106 0x1ecc30885c313ba 0x178c23280d1146e 0x19bc51f89e30e5e)) (q (w 0x7e410182010dda 0x1a9c393870102e2 0xe4427484cd0282 0x5c639686d7099a) (w 0x110e23387ff09a9 0x7cc10184ed0cdd 0x28a43768a3f0886 0x119c26681410ba6))))))) (q (q (q (q (q (q (w 0x10ec527872a8887 0x110c2f084890bee 0x5c423383910d7e 0xac12441718dae) (w 0x13b60b889f28887 0x1c8c1ba83ab1191 0x84c22582850aee 0x1a9c39387010dda)) (q (w 0x11dc4cd45e38d7e 0x1c4432785e313ca 0x1f8417382e905c2 0x139c39280270e52) (w 0xe4427686d70abe 0x11de39681710e62 0x178e27985330c2d 0x232430b83310f6d))) (q (q (w 0x13cc2a583750a66 0x112c0fa84e50aee 0x253a225c217025a 0xea4180838d04da) (w 0x21e44648495089e 0x132426284810bae 0x1cbc2ed86151216 0x1c0422586ed1432)) (q (w 0x9c0a086a70e4e 0x1c9417482e7042e 0x1c9401387e109ce 0x17e42f0855f09ce) (w 0x5c4398847709da 0x17920b8c3910d7e 0x6940e4438d8096 0x4543978963092e)))) (q (q (q (w 0x20021c8c1410816 0xad438886cb11ce 0x24d44b5823105ae 0x1ecc1c8872b087a) (w 0x1cc42f787830282 0xc040d284be8723 0x125424b88131012 0x4543978963071a)) (q (w 0x204a23bc1410816 0x236c1c685e50192 0x6cc21580550202 0x11dc395840f087a) (w 0x17bc3c181410f66 0x1cb440b83910dda 0x11412440558d7e 0x5c402a86d68193))) (q (q (w 0x1c4416f822080ab 0x19c3ea859b091a 0xe2c19587230622 0x135426b846f0752) (w 0x15842b2882710be 0xc0435387270e02 0x125424b806313aa 0x17bc0a0872f12c6)) (q (w 0x18e39881f90f66 0x1ae4265832d09ad 0x11bc12982b50aa6 0x1e4c42f85f7091a) (w 0x15842b18565104e 0x10f435387270e02 0x102c395893513aa 0x1e0c0a081f900c6))))) (q (q (q (q (w 0x2642031c7b30e62 0x103c4b18497034a 0x2712033c1410e5e 0x1cac21e842b0202) (w 0x18c37680670816 0x1b5c2f787830282 0x1cb402a881702e2 0x18e52886d680ab)) (q (w 0x1542248067881a 0x10c435405582e2 0x45402285cc8443 0xbac31682e10e22) (w 0x1cc402a8622856b 0x18c50c840e85bf 0x5c416f83118dda 0x277419588c885bf))) (q (q (w 0x14bc26284c90aea 0xb9c17481f50bb6 0x1c9c38087e1042e 0x17842af81410d4e) (w 0x7d42ff438b8bf2 0x12241738217071b 0x102c395843d091a 0x1a9c393838b0e5e)) (q (w 0x1542f0855f02e2 0x139c3928027099a 0x5c4188872d05be 0x112c15a86be8623) (w 0x1f8417382e90dae 0x1a9c39387010dda 0x103402a85f90abe 0x9c18881710892)))) (q (q (q (w 0x286416f84e70e4a 0x5c418884490822 0x5c62748a4300ab 0xad621e81030855) (w 0x8cc08087b90e21 0x10f40a089350856 0xc4614e847285bf 0x241446f87bb06ea)) (q (w 0x614022871105c2 0x1f1421582df0202 0x1ecc30a85b50bc2 0x6240a087270e02) (w 0x13340cb862d032a 0x5c42738725004e 0x10f402a818f0d7e 0x1f14520842a82e3))) (q (q (w 0x18b40c481410c2a 0x1540c786bf032e 0x5c4395438b887a 0xe46170823882e3) (w 0x1c42031c06302e1 0x13543058605050e 0x291439789630b86 0x133423381f909d2)) (q (w 0x63c35f81890282 0x10f402a81970c5a 0xe4451e417180c6 0xb7c15a85370ae6) (w 0x1c9430a87c5126a 0x5c439884e7004e 0x6240a087270e02 0x10f403181970c5a)))))) (q (w 0x63c35f8a530e56 0x174c012417180aa 0x85423384d50c0a 0x1a9c39384cd147e) (w 0x1bb40c781950282 0x4b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(2,1058472916629209118),(11,11677712430),(12,1491103),(18,559613582040412606676012056625),(19,1835103),(29,127007553347743),(31,1008893734148350011),(38,12282355871),(41,113811735699610),(42,14362001456),(49,14362165334),(50,133055739773139),(51,128658095915094),(57,12618090910408166268950),(65,15100985503),(78,113810125045910),(81,14630510679),(89,3166841946426044148032764345845681046144917530),(90,15089733922307694649371),(91,127008760971415),(97,6899906536318566621334),(98,118211795869846),(99,56524034363536096271450254),(100,8670956117324985655441),(115,129207784546474),(120,174279304249378),(129,19730382887),(130,19730841639),(132,96768768680078),(151,3948053628023619280914),(152,13355924648406880313355),(153,19949416053143706691321866),(154,10994736874783114616842),(155,10994736881380184383498),(162,127005875372207),(168,517290344743221005784890492409459530809378),(169,1747451634289860642),(172,8356662271940812681817596153290781),(174,842269349196808334),(176,130307833036971),(178,1135036313881682090),(184,1017931175811530811),(197,1819509228327788578),(207,11879694480),(208,7969961829225159319755),(209,14942272563556993196059),(212,168229171781650),(213,168232929878034),(221,1135011021960126620),(223,1094498968359354550),(224,138554908508349),(225,927828394320977935),(237,7505387856700126030729720984199195),(260,68915671624569631903293594),(263,12618090910408166268998),(264,4243215057748501389391),(265,1058470170803519662),(272,127007553347729),(284,1468220762757857351),(285,133055538471123),(286,175925820260381),(292,1058466322915647630),(299,102816485294234),(303,8412701699742960402574),(309,118211460325521),(311,247615514018881117783834509330),(313,1099011915513651410),(316,12175256455500821782538),(317,12175328513094859710474),(318,12175328519691929477130),(324,1053962723422486682),(333,1139531114798727325),(335,8966144560948835467414),(337,1026942225639629000),(338,100949106390486919353589774),(339,4243233078744483151910),(340,927820694585745424),(342,1135036313882042570),(343,15638077608),(348,15503999119),(350,1657381842778980369),(351,486445940870938703),(376,113813011087535),(385,247615514129579597174357114890),(389,104576695564619044209549341),(392,2515288693821595332952751874785324),(393,12470512451469814947858),(394,12470512453668838203410),(407,1360181098931675150),(409,1094498968359362743),(410,8412692696942356586638),(412,423381798836494358),(413,123155503587415),(414,8412728729038447386839),(416,133605831188693),(433,972895731106103367),(446,12765561280205473407007),(449,123159866687640),(450,62476231102963663551733362021586501698),(453,117654657155158),(454,307042076882518952194691522594),(462,1135030261869445181),(481,2515266406971510306941989988876316),(483,1058469622188753101),(487,1026942225773822109),(489,32040223775792190040850442),(491,1139536065151606984),(492,1139531116141191322),(495,7600896314770914394139),(514,194620672491619),(515,194621209362531),(516,194621209395299),(518,15705358563),(519,16242229475),(520,16242262243),(534,1094498968963571890),(536,124807925784691),(545,1058466322915647503),(546,15638249672),(547,15638003880),(566,14020088509751536091181),(572,8670987640872774353070),(573,138554371817676),(574,130307833036972),(575,138554371571884),(588,1878064824006098994),(590,202317052379184),(591,8966104026902922125513),(592,9335115471769533120691),(603,100067639132328),(605,123159664853081),(606,9298212923638247186507),(608,12987070831177568550941),(617,202317388111920),(621,1094478076094898346),(626,3539038),(629,1751936541212688394),(631,1769950939722170378),(632,1787965338231652362),(633,213311967035426),(634,1823994135250616330),(635,3984933620768070565905),(636,1842008533760098314),(637,224856839127074),(638,1657393389530382384),(639,3449191),(640,133605831155925),(641,3514655),(642,3547451),(643,114363101986887),(645,193138595101796551330933891082),(646,1504255607157899278),(647,12215115792),(650,423371354281492522),(651,2842911),(652,3514653),(653,96768768655505),(654,12281339927),(656,355825054573084689),(657,963869287847886934),(658,3547423),(659,216060746104866),(660,181975885643810),(661,3837359668178394415152),(662,3187043),(663,222108060057634),(664,563001634427650090),(668,30225285519868054676455434),(671,3350827),(672,1585320401457315857),(673,1346612574749343754),(674,8523422700980246069390),(675,3481903),(676,11812593834),(677,3547439),(678,513465336524537874),(682,3383611),(683,423371354281492506),(684,563013181648896060),(685,8043627195683057156252),(686,1008923976758067258),(692,3547457),(693,3187015),(694,1040456873416532166),(695,3219787),(696,14647165200672710262850),(698,14942313105852063088706),(699,15052993570294320398402),(700,3318091),(701,127008090284182),(702,14942313108601580388418),(703,252563344724350999822212415498),(704,3187019),(705,104575551798932480008347677),(707,114363101438023),(708,32039412254177977467813898),(709,3023183),(711,3481935),(712,3514703),(716,3187027),(719,3383639),(720,4219253764885110406635521900691482),(721,3449175),(722,3514711),(723,1058449279075868826),(724,2028478670243140771177216585777168),(726,3514715),(727,1711436585595920476),(729,114363102470286),(731,1094503917571219669),(734,8966176092744169619654),(735,1040451374918820039),(737,563013732344332382),(740,1914089222441615402),(741,810742502202261534),(742,1053944579131490446),(743,1040455773166624934),(744,2941275),(746,118211594215574),(747,3481963),(751,481935743771099215),(753,747746615026334872448526532642),(754,1058448728514674830),(755,100617260753049),(756,4280113052794485407824),(757,30225580735326678079913994),(760,35063091988392191936053318),(761,3449203),(762,8523328098446211137672),(763,202317388111919),(765,32039412254177977467813903),(766,14430126247),(767,37480722275698114281439266),(768,31738103172507354574192674),(769,12282150951),(771,14429905062),(772,423371354281426970),(774,53332622901327),(775,423388396711567382),(776,563013732344250460),(777,3440734),(778,3473502),(780,120410483581133),(818,118761685901462),(824,981870484633411611),(833,6973711533054597242971),(842,1089973376687440038),(847,100066229723152),(859,109413152407694),(860,30226318708691662164000839),(862,113261912268881),(864,1013428126947156118),(865,1094503917571063974),(866,51681006321693),(867,1026938926433222798),(868,139102583701593),(869,936862535235526815),(871,114363102445713),(946,1094495120471548102),(947,1094503917638443174),(948,13429788191944845393964),(949,11678122033),(950,1094495670428688586),(951,1504255607157899334),(952,196819561537571),(953,125359158403281),(954,1026937277300465809),(955,113813010628689),(956,113813011112078),(957,133605361385687),(958,1292586425678266448),(959,125908511481958),(960,11142049619144025038865),(961,3383655),(962,3383583),(963,2629919),(964,126458870440032),(965,1445681871819456550),(966,19260735536),(967,7453326878972924764206),(968,1058459725644046478),(969,3449209),(970,3088753),(971,76473487157030168680571050),(972,1058459724436398255),(973,8264979067335235330075),(974,3984857034282886316046),(975,1094503917638443206),(976,1288079525166702606),(977,118761685827727),(978,118761685909711),(979,3506270),(980,51679127093270),(982,1026940026482163865),(983,51679127060494),(984,8634058125027915120782),(985,3383390),(986,8670987648019868377263),(987,206715971493976),(989,53332622901328),(990,522474188201197638),(991,8412692695292820635790),(992,711647912471961630),(993,30226244885683271100629026),(994,3481959),(995,1040455770481934478),(996,63778587394136),(997,9298253517067185127626),(998,127005875388585),(999,837765749569536142),(1000,1288079523287638030),(1001,8929206034605851328662),(1002,1058466873409683663),(1003,8523422700980582056135),(1004,127005875363990),(1005,133605831123122),(1006,56631157719088),(1007,202316112855088),(1008,1855536379099480112),(1009,127558852591791),(1010,1013423728900579470),(1011,968374535870169230),(1012,166029410254886),(1013,423364756406353958),(1014,270242369075724302),(1015,10551960980964509982742),(1016,2028478672963555933725056765018140),(1017,1044962122311065775),(1018,3468258128225397555214),(1019,3514721),(1020,8523422699330979070151),(1021,2744623),(1022,3121473),(1025,3416379),(1026,8412728729038447321295),(1027,13651113095330943262802),(1029,1139539913509134509),(1030,1139539913509036205),(1031,1026944424327389391),(1032,1135024764445753439),(1033,117661569892447),(1034,1135030266030686301),(1036,199018786103370),(1037,6308724784),(1038,100949253964441708053258310),(1039,1040432131183337622),(1040,1139536064883155144),(1041,123159665098841),(1042,2892119),(1043,3416445),(1044,14315123807345938333762),(1045,1135006073687965820),(1046,16309330098),(1047,53332622934096),(1048,1089990971020861590),(1049,1094504467595583658),(1050,26106183719),(1051,2892111),(1052,3416411),(1053,963865988372881454),(1054,125908443971679),(1055,1040432130981970062),(1056,8486484121853924925523),(1057,138548934582331),(1058,68725785362461),(1059,1035930179346415677),(1060,8634067138824441004186),(1061,196819494158374),(1062,118209782366383),(1063,8633787858466026315806),(1064,8929278060856559296542),(1065,8634085096041432768608),(1066,927841585709375559),(1067,1035927977571737699),(1068,16309330130),(1069,8486340030308973068315),(1070,1053929182612791326),(1071,3481969),(1072,127005405601934),(1073,9335079442422691332250),(1074,96768768680081),(1075,11812593815),(1076,4612203991215320531018),(1077,127007553347726),(1078,179776862388258),(1079,203966655561808),(1080,134706416238771),(1081,6510313560),(1082,247613398103517356855681761290),(1083,3689646076508854435850),(1084,3416435),(1085,11142315338119445266446),(1087,1134993975368638494),(1088,270242369075757070),(1090,100616455241779),(1091,114363102060686),(1092,1666400589322010674),(1093,486447590205538346),(1094,104576031423286146071388186),(1095,990912328639144093),(1096,990912328639144095),(1097,1058466322848465038),(1098,563008784273490000),(1099,13355929156955920621615),(1100,8043492053604476100638),(1101,1094503917571219657),(1102,1058448728581857422),(1103,927841581950820367),(1104,12765709898993713274909),(1105,9335079442422691348680),(1106,1288072926217846801),(1107,96218677321870),(1108,3416427),(1109,12618090908207934595091),(1110,28723388447),(1111,1135040711928479954),(1112,282280555275775397087943393298),(1113,127558852665527),(1114,1135020363647705166),(1115,1058466323049865370),(1116,1711436585058926652),(1117,123708951281806),(1118,123708951027854),(1119,262473514573395310948597170186),(1120,972895730905194646),(1121,6125535308260188286704046848622610),(1122,4612176956971092033570),(1123,118761685573782),(1124,53332622934104),(1125,99517681959056),(1126,1026944424662982860),(1127,118211594543254),(1128,3689646076509189980170),(1129,1026944424931451080),(1130,1012721393541574235948121702410),(1131,193520556769359),(1132,119860593098847),(1133,1094477526070509718),(1134,1094477526070542490),(1135,193520556802127),(1136,14430126223),(1137,1026938926232289433),(1138,1094498968963555482),(1139,1058466322915647686),(1140,819734300173000719),(1141,93468153200689),(1142,423388948615282714),(1143,118761685827751),(1144,599233709292125307270466224332),(1145,1630371791766306890),(1146,1040449725517127830),(1147,12765709902292852490266),(1148,12282355862),(1149,1139539913509396685),(1150,1139539913509298381),(1151,1099011914909311159),(1152,8670983144970063831185),(1153,3579064711052628934726),(1154,1657384043480358991),(1155,1585320401457242185),(1156,120406858768467),(1157,3407966),(1158,563003286044213277),(1159,12282306713),(1160,68725987041368),(1161,269901154809098583199109849122),(1162,3022942),(1163,13208386729564038815782),(1164,423370803921633306),(1165,9298194954321929101383),(1166,4280131071041889566800),(1167,14497276114),(1168,13960339658),(1169,1499279),(1170,127008760987814),(1171,13356163238),(1172,1630391),(1173,1657384043010449456),(1174,138553901154409),(1175,1499314),(1176,76171292811814382176207058),(1177,936862535235526801),(1178,196819494387782),(1179,53332622934095),(1180,127008761307311),(1181,127008761307302),(1182,119303521943644),(1183,129206576603341),(1184,8670996659067816632520),(1185,8707921672960638042284),(1186,26307051559),(1187,1058466873409683661),(1188,61147003087371404818831084904031780930),(1189,1058460275534569670),(1190,8707921672962785788108),(1192,1008919575893114961),(1193,1058466323385434319),(1194,121502545199184),(1195,8670983144970466771151),(1196,114363102257303),(1197,1040450275608510671),(1198,1135036313881641130),(1199,128658296356969),(1200,1062225701984066208323351543830),(1202,13355924648408021327914),(1203,1842040973782655010),(1204,118209782366361),(1206,1526756559844163594),(1207,127558852591655),(1208,127008023134391),(1209,13651113095330339184727),(1210,138553833988211),(1211,138554707320949),(1212,9298248983227028275317),(1213,3724368744495445259213762556098501381221564482),(1214,124806650757288),(1215,1135036313881903306),(1216,8412557571359201657000),(1217,129205167063215),(1218,1099011914909573335),(1219,1657393389530579024),(1220,9298217483321558556876),(1221,68725785452592),(1222,990912328102273181),(1223,1711436585058926621),(1225,127558852821031),(1226,1630361895557636173),(1227,1711436585663029340),(1228,127008761258150),(1229,1026923531660001433),(1230,1666456668710273139),(1231,6775131975356348764950071230414920),(1232,986391685037965469),(1233,1094504467595583690),(1234,1139544311555875029),(1235,972895730301067417),(1236,1139544311555596466),(1237,1026923531660001447),(1238,12322848430735546228806),(1239,6937420966373282454330931436748870),(1240,130307833053387),(1241,30226244885683271100669986),(1242,968374535803035678),(1243,1878064824006230066),(1244,1089973926376063130),(1245,1139544311555645621),(1246,9003105606939157643476),(1247,1711436584052269116),(1248,1657393389329047629),(1249,120960977158219),(1250,133603213631654),(1251,13651113095329265180691),(1252,15503646870),(1253,15503646879),(1254,450385254457597986),(1255,139098824900638),(1256,127008090284215),(1257,8929215044004330766538),(1258,175930249535536),(1259,120410617364555),(1260,127005875388591),(1261,114852564986309046060941361),(1262,522480785271013458),(1263,127008761233513),(1264,8523422685585472848022),(1265,16308986039),(1267,76171255918323485374070991),(1268,1044962122311327951),(1269,1058466323519676623),(1270,8670996651920655474888),(1271,7600770183740147687454),(1272,930968692754604489180243836962),(1274,118760611717268),(1275,423381800648753166),(1276,98967590600856),(1277,6937391252185562137352696987500616),(1278,1040445877025063113),(1279,927840490828922958),(1280,129207314809039),(1281,8486484121854260568154),(1282,8265123242997524987979),(1283,224856839168034),(1284,1053944579600277547),(1285,103916332564659),(1286,219906218287122),(1287,1666430276136091730),(1288,711654509138894875),(1289,113260301639771),(1290,1008905284121591904),(1291,1035926881885814886),(1293,747680011046158407),(1294,21475328047),(1295,1026923531660001430),(1296,777516413555760094553181634604),(1297,222109200908322),(1298,8265069139324829949967),(1299,6774904233074746505169469876854798),(1301,7895918079570966880271),(1304,122408351372412926619615298),(1305,15503646873),(1308,1135036313881764015),(1315,747805852612901954708832616486),(1317,123315045737123898500644930),(1321,127008761110703),(1323,837770148085809267),(1324,1842027227270045730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc427380270715 0x294c3958171004a 0x18c02a818f0d7e 0x18c22480670dae) (w 0x1562eb8450804b 0x18e1ba83771189 0x612033c04b0b99 0x5c602581418226)) (q (w 0x13aa0a0c9230281 0x119c44542878126 0xb7e0cb82bc856b 0xe2e25687db063d) (w 0x6021c8c2ef0c31 0x23c1434181824a 0x112e17389b2850f 0x262a239c3b10b05))) (q (q (w 0x4b428a4477831e 0x12fe2968404892b 0x772276c03509e9 0x17c2a64515825a) (w 0x126a02fc1e103ba 0x6bc4d445338806 0xb3e13682ce8aa7 0x100c48588a908a9)) (q (w 0x158e01c87a08ac3 0x73a2b9c4ed0315 0x12c433f459b80d2 0xc2444445d38cfa) (w 0x13c4289809e8bb7 0x144e0258184813f 0x4040b68185002d 0x21820b6c1890056)))) (q (q (q (w 0x3c410245ef8096 0x81601787f481e3 0x61a305c2030cd9 0x63410246178096) (w 0xaa617582a8840b 0x4e430cc1990305 0x1a9e44f86848c47 0x1afe0cd81070309)) (q (w 0xe523d5c18f1035 0x11721a4c5ad0692 0xa4c2c4439593da 0x1ee60ff84fa8b13) (w 0x23243d383490f51 0x1fd622c89b08693 0x1a723ffc18f1255 0xee42bb48019132))) (q (q (w 0x25c1a443bd877a 0x43e08786948693 0x1824281816b0f41 0x25c0fc87a71316) (w 0x106c20b84ca8d2b 0x205e30181749013 0x20bc41c8291072d 0x17d2430c3ad1216)) (q (w 0x5403a80430232 0x21f64b38a4a8beb 0x1b2441c0970da1 0x20d40a9406d8a22) (w 0x3c60ab80f08a23 0x1c7241ac237085d 0xdc4337488b88ce 0x1aa438187c29133))))) (q (q (q (q (w 0xebc39d489f8e6a 0x26c27a492b8ec6 0x277c48240998132 0x11d41ca409b8462) (w 0xc1443a4395845e 0x25413b839888eb 0x253e0ad80fe84ef 0x1486138808b0a41)) (q (w 0x1df61d8877d0fa1 0x1f4637e87a10d39 0x258e37580390d0d 0x1e7609284650f39) (w 0x3fa4b5c73701fd 0xb8432649918c6a 0x222c39049a987ee 0x26c614282129117))) (q (q (w 0xa5c3c983310709 0x184c21e87c905d2 0x73a4d9c7bb1192 0x140445745d58baa) (w 0x1f463e8873e93bf 0x279637e80970e7d 0x189a4f6c56d06c9 0x2f4017862f012e)) (q (w 0x8a41c340bd8182 0x92c3bf89ec870f 0x174c3db867893db 0x1bf4096876293e7) (w 0x28a615782d29433 0x27b2516c00d1249 0x3d408749ed884a 0x28be20f8432821f)))) (q (q (q (w 0x1efa51ac24b06c9 0x22c3774a378496 0x64448a82bc9477 0x18462338610857b) (w 0x274a48ac67701fd 0xab61148283055a 0x288a4e9c2eb0c39 0xfac1524a2381d2)) (q (w 0x20761f3881c854b 0x1fba239c3dd08e5 0xfa413b43e387c6 0xf861f0890684ef) (w 0xc4229cc0eb0a71 0xf9451343118832 0xce61f7833887cb 0x27da1eec3dd0ef9))) (q (q (w 0x20241c2477d87ce 0xf9e1f3888c870b 0xc8419b82291091 0x29c41843378512) (w 0x2c3e9483180fe 0x4040e347d391c2 0x22360ad81429093 0xa92483c4670e8d)) (q (w 0x1a5a2c5c48d0b16 0x8dc39c49ef93de 0x134c3ca87b693ef 0x289e08a89248f2b) (w 0x1bb637683710de1 0x1cc2506c0011419 0x1d8a51ec74b06e2 0x233448f4a3f8806)))))) (q (q (q (q (q (w 0x542520c31d078e 0x4745164151918a 0x4764f485cf13da 0x7f44f6c08903bd) (w 0x148c1b88a14945b 0x290e09c80fe942b 0x291611f83d9045d 0xe2a524c2e10d15)) (q (w 0x1e2c10b4a4d8366 0x293e1ea83a28f17 0x276a528c05b09d5 0x18144c581f9075e) (w 0x17445849db8f66 0x3b4077849a9163 0x14ce184853294ab 0x259252dc14b0a99))) (q (q (w 0xc3423a4a5d8806 0x297e06b802688eb 0x9c05680d1015d 0x15540d28514815f) (w 0x85c080855f03a2 0x1cb228ac12d0f16 0x1c4a2aac69907da 0x1e2e509868f07de)) (q (w 0x941f580d50c99 0xffc12443eb804e 0x7dc31f4a13804e 0x23ac32d86490a2a) (w 0x9c06580a701aa 0x297c50981470c8a 0x32c05380d101aa 0x9c03d83eb0092)))) (q (q (q (w 0x36c3204147809a 0x19161f6802707d7 0x1902475c28504bd 0xfb428a8a1380ea) (w 0x7dc4758555031e 0x20ec41e80a90cc2 0x941f688130d0e 0x51c0128645028e)) (q (w 0x84c127840e8a2b 0x24ea322c2851126 0x139c34e493b8232 0x248c28a4a5f83f2) (w 0x173449388928a2b 0x204c28a81130096 0xd2c2f84515828e 0x21fc1a3c795068e))) (q (q (w 0x10f44f1869b10a2 0xfb434b818f08ce 0x9c27380251022 0x51c41d85150aaa) (w 0x17c60d987cc8697 0x10dc4358411055e 0x1e5608c824f0872 0x21fc233843d068d)) (q (w 0xfb434d86970806 0x940c4881113c6 0xd2c089818509ce 0x14542aa80270f2a) (w 0xd1e49181471026 0x224a1a5c4e71311 0x103c28ac24f1246 0x203c3ea831b0696))))) (q (q (q (q (w 0xa1449082ef100a 0x51c41e8813068e 0x44c0334147804e 0xd1e04088f880cf) (w 0x73c46383fd004d 0x11e20a3c1470102 0x152c40b44798506 0x7344f081b88aab)) (q (w 0x107c22380f501e6 0x51c05180248f2b 0x19041f486508147 0x93401386c1028e) (w 0x51c3c580a30102 0x1f9c4f180ae8f17 0x28c0a38049015f 0x2c36088d88f9b))) (q (q (w 0x28c04080af004e 0x1e2c3e681470f16 0x31419188ce815f 0x9c06a88d8818b) (w 0x51c0518081018a 0xb32051c0af0f16 0x6841cf40af86ae 0x21a42c387bc828f)) (q (w 0x1d5c3a989770806 0x25dc233891c8343 0xb3621e87530eb6 0x161e233886f100d) (w 0x12222b6ca2f0ad9 0xfbc36a46c1831e 0x26621f7c0a30d0a 0x9fc466478b91de)))) (q (q (q (w 0xb36166874e8f7b 0x1ef43a781a10eb5 0x104408e802706d2 0x684057839e8343) (w 0x2be01384e707de 0x2bc47383570fa9 0x2be1f787a507de 0x28c34283ed0dad)) (q (w 0xb32057c0af0343 0x233420e8989023a 0x161a166c02706d2 0x25dc3a9874f087a) (w 0xc5c407875b0eae 0x107440743578602 0xbbc3ea8989062e 0x4741ab814687db))) (q (q (w 0xb5c16683ed0822 0x9c1f780af05de 0x2be0d0802709ce 0x28c34283e90db1) (w 0x1dea057c0af028f 0x216401383ef0f7a 0x684057831d073e 0x68623587c2815f)) (q (w 0x9c1fd80af028d 0x9e05180270106 0x1892051c7d70ec9 0x1cc2057c6d505be) (w 0x51e337872d131e 0x1e8a155c2ab08b9 0xc431e400b8016 0xd5e01383f6859b))))))) (q (q (q (q (q (q (w 0x262a1f4c05b0a99 0x209c4df43ed804e 0xfbe013890b1192 0x19321fbc02713b5) (w 0x9c4aa43fb81b2 0x1b5e013882e8b0f 0x1c4a3d1c3691221 0x158c34847a585c2)) (q (w 0x91c47145638e66 0x1ece01387b2848f 0x1a5a3dec1010025 0x9c49e47c3926a) (w 0xfd601383f48f9b 0x1c823ebc0271035 0x9c3d5460b8c16 0x7b40d88a428f57))) (q (q (w 0x45c28d480783de 0xd8e18083628a37 0x1d2a408c2510fc5 0x9c49b4813920e) (w 0x206e21e80ae902f 0x16d2309c0270c25 0x9c476482f8f66 0x30601380c09077)) (q (w 0xfe21a7c027069d 0x9c05f43f9804e 0x15060138540817f 0xe4a1cbc027072d) (w 0x9c1a94393804e 0xd56013835486a7 0xe621a8c02706a1 0x9c3f04399804e)))) (q (q (q (w 0xb0e01382c28fc3 0xb02162c0270589 0x9c16342c1804e 0x1ebe01387ae858f) (w 0x1fba41ec0271089 0x9c2e147ef804e 0x139601384e48b87 0x1e9a422c0271215)) (q (w 0x9c30a47a7804e 0x2166013899e8c2b 0x26ba434c0271231 0x9c3d4486f804e) (w 0x231e01389ac8f53 0x5a464c02712f5 0x9c27b4017804e 0x236601389fa89ef))) (q (q (w 0x14c23ddc0270f75 0x9c2c14531804e 0x225601388948b07 0x2772153c027054d) (w 0x9c2f448ed804e 0x1f2601387c88bd3 0x155a2acc0270ab1 0x9c15a4557804e)) (q (w 0x12560138494856b 0x158223bc02708ed 0x9c3f54561804e 0xd2601383488fd7) (w 0x21820b6c02702d9 0x9c3044861804e 0x81601382048c13 0x1b12483c0271351))))) (q (q (q (q (w 0x9c34a46c5804e 0x242e01389b28d2b 0xaf2308c0270c21 0x9c05e42bd804e) (w 0x130601384c0817b 0x14aa486c0271219 0x9c306452b804e 0x1f7601387dc8c1b)) (q (w 0x61a013c0270c1d 0x1e9a0e2c1c5000e 0x16941a9460f8b5a 0x24760c280169233) (w 0xf9613883e50e59 0x1f4a396ca2b0c59 0x51400b47d3800e 0x249e10b8a1d0312))) (q (q (w 0x22411e8787017d 0x1e1e06c867c847b 0x17841ab829d0915 0x199249bc2e70b6a) (w 0xe416246658102 0x255604480be927b 0x21d24bbc0a50411 0x17aa4bdc32b00c2)) (q (w 0x2fc0b980590042 0x306292854b0182 0x1da22f5c83706ad 0x85a41bc12d13aa) (w 0x1392060c5690182 0x209c422498b8a4a 0x267e0c487d6931f 0x1f5a4d4c12d10d1)))) (q (q (q (w 0x80c50e49ad83e6 0x26ce3d586cc935f 0x98e131826111cd 0x20c20c8c1910f01) (w 0x44c30b478193c6 0x1ec63d882d49063 0x73a21cc1150871 0x20ea3c0c07d0f02)) (q (w 0x1694107483b8612 0x276e1848398937f 0x2fa28bc5170731 0x276a4eec5930a4a) (w 0x53c0f049e184da 0x277416149fb82ae 0x28ae05d835493bb 0x145e04b85170f41))) (q (q (w 0x1ea2517c02f017d 0x17cc3094a43810e 0x298e1d4835694c3 0x10a2532c85f0c29) (w 0x37c3264a67846a 0x29ae2d287a694d3 0x1f7a536c1970915 0x19b23efc61510be)) (q (w 0x4ec30c4a6f81b6 0xd5653583548277 0xb0a30cc98f09a9 0x140c05f43e587ca) (w 0x2112538c0390f4e 0x3bc22a44998932 0x163c30a4a7381d6 0x1a3439680be94eb)))))) (q (q (q (q (q (w 0x17262e4861494ef 0x185253cc3af07e9 0x119c30c4a7b8bae 0x29f63e286148c33) (w 0x9fc3fc4a7f8856 0x1fe63ba82d105a6 0x191a540c2eb06ad 0xefc0a34a8381be)) (q (w 0x17220a3c66f0e62 0xebc36b45c984e2 0x2a1e1388398950b 0x1b6436a86e30612) (w 0x2a2e4c784d89513 0x174194801f10e9 0x16b4430858306fa 0x1ea43d38503017e))) (q (q (w 0x1b5c43982590112 0x7409588768b07 0x1e9c28180bf03c2 0x15da095c8451006) (w 0x1f5a43bc36b06de 0x24643d34a8d832e 0x2a2a547c2371233 0x64c2794a8b83f2)) (q (w 0xc0c1a74a91842e 0xb4c13082a29527 0x29ec22a426185a2 0x2a5610786d88547) (w 0x1e8254bc7ab002d 0x37c31d47a19316 0x2a661ea898c9317 0x17923bcc2850ef1)))) (q (q (q (w 0x60e09f81830236 0xb1a54dc7f706ad 0x6b40e54a9d8072 0x6240c7891c953f) (w 0x72c0d285569543 0x1c6c29987109547 0x2a96389871f0e3a 0x1eaa429c8530e89)) (q (w 0x24241a84aa783e6 0x242630985a310e6 0x122227ec18f09f9 0x50a554c69d10ba) (w 0x1232555c05702be 0x20043484a6594ca 0x2a9e55381ee9003 0x1b5a154c2a912a1))) (q (q (w 0x263c45c49519002 0x21444db88449173 0x117a428c69b0d2e 0x6bc0e549b7827e) (w 0x2a8e0348aa2955b 0xbec17b8719045d 0x2abe17282c485f7 0x2502558c26d11e5)) (q (w 0xb4a4a0c80f0b66 0x186a150c2d50542 0x2a8c3d44ab3805e 0x2ad6180834e9547) (w 0x2ade008800f11b5 0x152255cc1b30395 0x3e43cb41e783ce 0xb5207cc16108fa))))) (q (q (q (q (w 0x586025824d04fe 0xfe213fc37107e9 0xc5c431447d86e2 0x540704797844a) (w 0x8344d040e180ae 0xbe617c82fa9343 0x1e5a123c223048d 0x23ec15642fb845a)) (q (w 0xf4e07583d2855b 0x11ea0e2c1e90389 0x8744bd40f981f2 0x11d610e847488f7) (w 0x91a3cbc14f106d 0x99c3ca4247844e 0xdfe1bf877a84cf 0xbc0c6878d017d))) (q (q (w 0x1e5606c863c8f1b 0x48a41bc04b0211 0x34c31340038006 0x82c103897c8247) (w 0x47c0258a2892f7 0x17be12787e30bde 0x23ba3f1c4e70e85 0x173c15c824b146e)) (q (w 0x7ee0fd846c8b9f 0xf9416289f70e45 0xf963388a3a858b 0xb12166c2cd0d39) (w 0x25c37542c594ea 0x2a1a236c68b0e26 0x12f439f497d812e 0x27de0cb87de897b)))) (q (q (q (w 0x27122c1c3b10b05 0x28943484a29820e 0x19a410186fc944b 0x8dc1a748439086) (w 0xe9403283a6946f 0xd3c42a86e080cb 0x1dae3b587d690ab 0xfd41fc82dd1495)) (q (w 0x13640aa84f29477 0x52c1e944d9842e 0x7760ef81dd0042 0x72c4b4807f0c81) (w 0x2ce12c80b29577 0xda41b8877b0049 0x162e21e858a957b 0x199c31285210dc5))) (q (q (w 0x2afe30783e68a43 0x2b0611b84031269 0x28460458a110cd1 0xf5e1ed867707ad) (w 0xf6e3388a110ddd 0x1892338c1f70cd9 0x140c508c6d5114a 0x4b43044ac38f4e)) (q (w 0x2b1e06e8626958b 0x1f0a441c8830db1 0xb9453647c393de 0x29b60c7848a93df) (w 0x1cec3918ac10e71 0x2b2635c84288e47 0xc6618c837b06c1 0x102c122889b0f15)))))))) (q (q (q (q (q (q (q (w 0x1be420186f68f17 0x215e42b86e29597 0x1ec2566c3710f75 0x98c1174acf8022) (w 0x164416349eb93d6 0x238618e88e095a3 0x1e7622e879d08c5 0x16de2db889b045d)) (q (w 0xc6c05483cf0fa9 0xe6244dc22511d6 0x2b561848ad3812e 0x71a530ca610935) (w 0x19416a81e9001e 0x44c30b804b13c6 0x2b66233875e95af 0x12344af85610cb1))) (q (q (w 0x287c03a895905ae 0x4e409287b30bc2 0x12c0c281890c2e 0x278c3cc84111276) (w 0x266c32e49598226 0x4e456b826d12b2 0x25664f181130c2e 0x1d4c2b0826d15ad)) (q (w 0x185c09287570e9e 0x1e64208893b0226 0x9e24acc95913c6 0x106414a81570a52) (w 0x178c0ff867884f3 0x9e422884150806 0x5cc3f5801f01d2 0x18542eb84e50a96)))) (q (q (q (w 0x106c186812e852b 0x7ac0d284970936 0x21e414a8125089a 0x86c3eb81f3108a) (w 0x113601780c0852b 0x1acc294c69b0c76 0x139410d82950eaa 0x14a63868528852b)) (q (w 0x4bc0f5830d141d 0x21e42018561024a 0x113434b412f908a 0x1f5c0f984e5025e) (w 0x257e30a85d714e6 0x257e4af8a2f0d11 0x257c314812f0c6d 0x7cc53b84e50a52))) (q (q (w 0x18542eb8a730fae 0x29c53b82951032 0x175c1c48087014a 0x4bc29442958c2a) (w 0x1cb420c821f0bc6 0x5cc22982a30292 0x7cc0f781250286 0x13942a580170fae)) (q (w 0x9b430a85d714e6 0x140c14a806500a6 0x5c208893b0f4e 0x63c15889e312b2) (w 0x1132097c959002e 0x29c0294143831a 0x18e40a1869880a7 0x4bc38587510d62))))) (q (q (q (q (w 0x256400b805309ca 0x14f44688a46825f 0x13d43b5818f03fe 0x18cc31486210c3a) (w 0x2fc035802f006a 0x1ea4281854b14ee 0x5c0e987a709ca 0x19405280870892)) (q (w 0xd2c17f4295850a 0x6343ce802b0ef2 0x103c15682950c3e 0xa1449082d70a2a) (w 0x278c4ac8017025e 0x30c231405380a6 0x1942078011001e 0x278c14285151126))) (q (q (w 0x1eec329400f8086 0x119453640658676 0x44c105801709c6 0x243c54f81cf01fe) (w 0xb5c012806500ea 0x1963d985e105ee 0x17e43dd87b70e89 0x5404240c38f66)) (q (w 0xd0c06184bb00ea 0xb5c03284af067e 0x278c208893b05ee 0xbd400788210eea) (w 0x1d0c50a87ba80cb 0x19407e80f701f6 0x51a032c2f705ae 0x1ecc302898d06e2)))) (q (q (q (w 0x2163d387f707f2 0x44c00b818f0939 0x12ec03a80150026 0x1fdc1fc87b30bc2) (w 0xdc439540c38f4e 0xfe404282c90186 0xbdc3d387f70086 0x278c208893b05ae)) (q (w 0x5c0928830810b 0x1d1c4298a6d08a2 0x104449d88130e92 0x18542eb80850187) (w 0xb5c17b87b30bc2 0x194061858713c6 0x1ecc30a85e10bae 0x278c00782d705ee))) (q (q (w 0x2a9c4468aaa801f 0x24a41694065802e 0x3e0298043001e 0x10ec16b818f14c9) (w 0x14c491886a80a7 0x24ec2088799002e 0x1c9a029c9e31166 0x105439a875512e6)) (q (w 0x176c31e40858836 0x36c33c40c38c5e 0x994222412f8cb2 0x14c491892905a6) (w 0x24a445d84e8828f 0x89c4c0420b9246 0x82c273880b05fe 0x278c029840f125e)))))) (q (q (q (q (q (w 0x3c150828b05a6 0x14e491892905aa 0x3dc0868003143d 0x51c0cf805301e6) (w 0x3c150828b0f32 0xe491892905aa 0x14e3d387bb12c1 0x51e395847d0e89)) (q (w 0x1eac2fb82e91225 0x1944321864b0756 0x194c3dd8873052e 0x21e404287b30bc2) (w 0x196425d800f108a 0xa6425985a8833f 0x1f742fb87b7046a 0x192c32e820f031e))) (q (q (w 0x169402786510c9e 0x1ecc2fc85e10f4e 0xfc44228879010a 0x3c32c8003033e) (w 0xa642d4420b8562 0xdb40c787dd0bee 0x82c327864b06e6 0x1ecc2f0804f0cb2)) (q (w 0xac44228879010a 0xc0cf83f1001e 0x266c027c9e3002e 0x56e0ad855a833f) (w 0x56c0ce80f7033d 0x3c0c487d703e6 0x13c00180d901a6 0xa43c8806482b7)))) (q (q (q (w 0x7ba032c043002a 0x15c032816702be 0x3c06c80ab02b6 0xc021801501a6) (w 0x63c3ee4057809e 0xb5c3d387f7028e 0xc02780df00ae 0x17c4029404f802e)) (q (w 0xb5c17b82af0976 0x1a42fa88b3001e 0xc0278119039e 0xc021804f10d6) (w 0x7240d689f8809f 0x13c08986bf0c46 0x71a02bc0030086 0x285410740659302))) (q (q (w 0x3f439487570e6e 0x4c11880df00ca 0x15c03a801511b6 0x1afc31187a70b4a) (w 0x10c007804f0226 0x50c27240038006 0x1bc423b874a809f 0x1960cb86c480af)) (q (w 0x14aa0a3c007110d 0x204467415b831e 0x59e089801682bf 0xfb436b84851515) (w 0x67e20182b4833b 0x19b20d6c2d30cd9 0xb5c17089d304d6 0x82e4338016838f))))) (q (q (q (q (w 0x232a132c60d0cd9 0x1f7c3dd429581ea 0x1f62156c18f0543 0x277c48f42b580f2) (w 0x14b42048a7e8593 0x245424a814909e6 0x10f40d281af002e 0x19e40e581010226)) (q (w 0x1d448781cf0cd2 0x18fc33389e31466 0xbd624786630cea 0x18fa05bc00d016d) (w 0x6140c3894f121e 0x154c49181130cee 0xbfe17a89e31086 0xcee15c81170f8d))) (q (q (w 0x199a17fc2ff0ccd 0xbd617a884313c6 0xab448581c71131 0xbd426684e70ce6) (w 0x5c247866b0cea 0x272433341c785fe 0x2de0e38679016e 0x6b616b82e10359)) (q (w 0x4861348121088d 0x199a0e3c1cf0ccd 0x1124206863f1466 0x1d40e34269816e) (w 0x10ac080863f0cce 0x19e421e861309fe 0x1004134867b0816 0x1dc0e340b7816e)))) (q (q (q (w 0x9403b83650022 0x9a61b483710c7e 0x71e1b28011038d 0x71e0e380810ccd) (w 0x198c42188c509a9 0x2dc33f85d30cd6 0xbfe06f861c85eb 0x27dc17f433f85ca)) (q (w 0xbfe13486730c7e 0x199c001833f0cd9 0xda40e3863f05fe 0xbd217fc2690ce6) (w 0xdb417f87b30c0a 0x139c0e3866f06e6 0x71e1b482690ce6 0x542134c48309a9))) (q (q (w 0x31c06541518992 0x23e2023c0470226 0x6b43dd40c780ea 0x6b63338929038e) (w 0x17e433984e713e5 0x199c51987b3035a 0x2de0e380b70c7e 0x2de05b89230ccd)) (q (w 0x16c36e86d30255 0x18242ab87a901d6 0x259435841ad83f2 0x1c520e3c0eb01de) (w 0x17a217ac747157e 0x18e241848500c6 0x1ef217fc3710981 0x8c44b7433f8462))))))) (q (q (q (q (q (q (w 0x1b340c6898a8687 0x354294434b8cba 0x1b343aa86b301be 0xd2e272834b0cba) (w 0xab2007c26b001d 0x1b94007826b85ae 0x30401c871f0e92 0xd2c0c7870d09ca)) (q (w 0x3e36687550d66 0x1b341a5826b0e91 0x1ea452889a884d7 0x9243b084f3050e) (w 0x3c37d81f504d6 0x1c7c01a802b0f56 0x1c3427280c10072 0x1b343aa86b3031e))) (q (q (w 0x1ea402e8398801f 0x1ac062872e84d7 0x1cf404887a900d2 0x19740ff8786882b) (w 0x13b429786cd0f56 0xe438f800f082a 0x63c38684e50182 0x3e35986cd0eaa)) (q (w 0x1e9c2d6809104d5 0xea42f582c284d7 0xe9e1d383a304da 0x9b42da8a63073d) (w 0x21c05f89dd0f0a 0x1acc027439f874e 0x3c31d87550e1a 0x9b447b400f8d9a)))) (q (q (q (w 0x29b412e81a0874f 0x68630a885f14ca 0x197212ec0cd0cf9 0x1056007869b01a6) (w 0x1a6c32e820304b9 0x17fa007c9b3001e 0x132427b8157053a 0x11240c687550d66)) (q (w 0xd2c3a4800f1366 0x1b5c20a863b0d9a 0x18ec1a5874905d6 0x1d241758a65082a) (w 0x105431d818d0696 0xcb40d0400f8d9a 0xbac49b8a810a82 0x1d843d985b5031a))) (q (q (w 0x1d2420a863b001e 0x1c343aa86cd0696 0xdc4306400f8d66 0x97614c85fe8343) (w 0xd2e37280750cb9 0x27ec09a805b0a85 0x1b920f0c1e103be 0x3e1a5800f11f2)) (q (w 0xbc6142824d05e1 0x46e08f811b086d 0x138a177c2ef1295 0x9b40ed434b83e6) (w 0x293c1ea8301074a 0x1056258861883b7 0x191a21bca751039 0x2c06544458f02))))) (q (q (q (q (w 0xff603e83fd088a 0x34430d80650c7d 0x1961fe864901ae 0x5c0c481410c8d) (w 0x197c0fc87ab0fae 0x22720a0c64909ce 0x6240c780170082 0xff632f82030fae)) (q (w 0x135442f84c50911 0x111610b898f0aca 0x63c223c84d002d 0x105400781b3088a) (w 0x191c1fe865b08ce 0x50406e863f0406 0x5a0a0c4e70cbe 0x190c02783fd868e))) (q (q (w 0x186c32386550c96 0x19603286410282 0x20a20a0c6c3001d 0x3a1d6c3ab075a) (w 0xc436a442d885a 0x1eec34844458c4a 0x12761e483a2889b 0x13064ff896512d5)) (q (w 0x3a256c4ad001d 0x133c47644a7894e 0x18542eb844f0bbe 0x4cc15144cf84e2) (w 0x80c26c44f784e2 0x1a5437545158752 0x14a653887210e26 0xc24295c4b111d9)))) (q (q (q (w 0x154e49a86f68a87 0x3a2adc833001d 0x123c0dc431d863a 0x6be0d7800e8373) (w 0x3a0d8c1b1001d 0x12a400744a5894a 0x12ae255800e8953 0x1042205c40b001d)) (q (w 0x128c0074411891e 0x6de24781b68947 0x3a191c48f0645 0xc6c00744b98972) (w 0xc8624783208637 0x3a192c48f0649 0x123c20741b38366 0xcce199800e881f))) (q (q (w 0x3a2b2c8e5001d 0x24c40074587915e 0x174e4d2800e8b53 0x3a2edc79f001d) (w 0x1f6c00743418682 0x17ae4d1800e8bbf 0x23c22f8c765001d 0x26f400745f5891e)) (q (w 0x186e4f1800e8bff 0x3a2dec5bd001d 0x127c00745018a02 0x188624789e6893f) (w 0x3a311c7cb001d 0x2614007462f8ef6 0x18de24789788c67 0x3a31cc8ff001d)))))) (q (q (q (q (q (w 0x271400744db89b6 0x6fe0df800e8c77 0x3a14fc29f001d 0xe2c007464f9376) (w 0x9ce139800e8717 0x1f4a32eca41001d 0x123c0624663891e 0x99e2478266818b)) (q (w 0x43a322c48f0c89 0x1db4007410f891e 0x19d6403800e8cdf 0x3a051c0a3001d) (w 0x123c19b467991ba 0x19ee2478870866f 0x3e233ec767001d 0x123c55240f9891e))) (q (q (w 0x1a6e55c800e8d2b 0x8ea359c48f1371 0x123c428423b891e 0x1b36416800e8d87) (w 0x3a372cab7001d 0x28a400746fb957a 0x1c7e3c5800e8e1b 0x2122dbc5b7001d)) (q (w 0xdfc0074085891e 0xc6618c800e86ff 0x3a164c2c9001d 0x226c0074727949a) (w 0x14e24780528e57 0x3a247c8e1001d 0x1e2416f400f955a 0x11e03e80468e5b)))) (q (q (q (w 0x137e4bd84df094d 0x17f2023c0470031 0xed455f45fd8476 0x1cf62e486d48e5f) (w 0x1c7430a840300a9 0x280c22840558e36 0x1d2630a85d70b92 0x245a39ec73d0dc5)) (q (w 0xba42254755887a 0x1d5e17089028897 0x1b54312824b0d9d 0x1b3e16b860d05d6) (w 0x1f5a111c223070d 0xef422584fb03fe 0x1a8436e83f905d2 0x199c1dc83690da6))) (q (q (w 0x1b6a0ffc7cd105e 0x7fe0ff838789ce 0x132c10182691079 0x1ecc2fc86050962) (w 0xda433381ff0dce 0x9a632380db03ff 0x276a039ca6b00e5 0x25405f83b9803e)) (q (w 0x21cc12983ad09d6 0x140c039806b0f76 0x2a543b0c7a70b5a 0x1d9e18084a48ecb) (w 0x21f23b6c0db0c8d 0xf5c271477b84b6 0x159e54d856687af 0x1b4436c87a10d09))))) (q (q (q (q (w 0x100425786328f0b 0x8c437089350f6e 0x1e1e36f85f10146 0x1e1c3c5c7ad0c8d) (w 0x1e0c36f83cd07a2 0xfd42dc87930b6a 0x1b7c3c543cd8752 0xc7427385868b73)) (q (w 0x1dc32347838a02 0xf323c3c31d06ce 0xf2436d862f06d2 0xd0618e83410b0e) (w 0x1b541e6c7570db5 0x18bc12683690f06 0x19bc3c3826d0462 0x19741e643418682))) (q (q (w 0x8c412886d5081a 0xc7436f8367119e 0xda4337826d0682 0x1ea434243418c5e) (w 0x21c1a0806900fa 0x1b6a1a0c31d0746 0x1b5419e83cd8c1a 0x197636f834106d2)) (q (w 0x982337c0190d09 0xd0436f8773091e 0x1892130c62f0cba 0x231c464434181be) (w 0xdbc3d386d70b22 0x1b4c36e87bb06d6 0xb8413080250712 0x1534516448f8892)))) (q (q (q (w 0x64c40184e70dce 0x1114452823d0a3e 0xac436e80df0c4a 0x984012806b0c8e) (w 0x1b443b686670112 0x121a0c9c48f0db6 0x29c401b82b703c2 0x199c04481fd12aa)) (q (w 0x200c36d85250eda 0x211430684e510be 0x1b4c35086e70c2a 0x282c27141e18da2) (w 0x17ac13984a70736 0xafc2f48465095e 0x78427386db05c2 0x10ec205834d0892))) (q (q (w 0x9411b86e10bb6 0x64e0c9823104c2 0x786182833111d9 0x6a20fec25b14cd) (w 0x132c186860103f6 0x12c42a888ed092e 0x7840fe83c30aea 0x1a8436e86e110ae)) (q (w 0xa5c0ff80b10da6 0x1b6c1b487bb10e6 0x17cc27f879304d2 0x1b8c42288270c26) (w 0x8f618488d88353 0xbac31280d90705 0x9a436d81ff0f76 0xda43dd86cf06d2))))))))) (q (q (q (q (q (q (q (q (w 0x9212dc2690db6 0x6434287650f16 0xda436c86130b46 0x1b7c36986a10dba) (w 0x6a215fc2690db6 0xb8c36a825b13d6 0x941c180d90c4a 0xe240ff86df0b72)) (q (w 0x1b6c1b487bb057e 0x3c450e41a984d2 0x217c2e085690ffe 0x7fa12dc8d70b76) (w 0x6a4134822301b2 0xda43dd82eb0c4a 0x1b520d4c2690db6 0x20941fc41ff879a))) (q (q (w 0x9a603485548447 0x19da15fc3f10fc5 0x25d2171c8a101b6 0x100c18488ed09ce) (w 0x1d4c2918a17061b 0x3f44db80470fe6 0x108420f80fb01ee 0x107421186390e6e)) (q (w 0x80c06880b6808f 0x3dc415818f0fae 0x11c00b80fb01fa 0xf5c3ad404789ce) (w 0x89c0f981f903ee 0x18d2113c4210846 0x1bd411380d7151a 0x26dc00b4047808e)))) (q (q (q (w 0x20ac20185428663 0x3f44db84e70ea6 0x18e421080fb01ee 0x1c621a6c41d0846) (w 0x18e410883838006 0x285c291841d0846 0x84607e80f701f6 0x107401a832f08bd)) (q (w 0x53c09b432f8842 0x5cc01c82ec826f 0x165419781370322 0xa642bb85710a7e) (w 0x104c3a984d30fba 0xc340e983f10e0e 0x63c108836d06e6 0x217c2a3834d002e))) (q (q (w 0x108c20e86390c2a 0x285c02385cb0e6e 0x3dc07e80fb0a46 0x11841868752826f) (w 0x20e409289db04da 0x285c21088450c12 0x148c37a8097044e 0x84607b80fd01f6)) (q (w 0x20ac32b830105c5 0x20e40d284e70956 0x25c42285570422 0x107409b86f5044e) (w 0x11c2e587370846 0x4de07e80f701f6 0x10742ab81a5094d 0x1d4a108c0970846))))) (q (q (q (q (w 0x117c41582e3882a 0x844304812509ce 0x107437a8227012e 0x11c2e587370842) (w 0x84607e80f701f6 0x8b419180810ba9 0x108c1088639026e 0x13c31a4137883a)) (q (w 0x84638386ad0826 0xe40ba83431279 0x8b416b821105f2 0x107c3f98017031e) (w 0x264c0ba4211883a 0xbe620f841d0072 0x156c1848a2b13b5 0xac168826d0516))) (q (q (w 0x8c43f58175024a 0x10d421985230202 0x84417c871913d2 0x168c41c85470b1e) (w 0x63c30988450c2a 0x172c09b87f3002e 0x107c115841d008e 0x3ec07e80f70842)) (q (w 0x3f425b40478e6e 0x11e02380fb01ee 0x18cc32b81b912d1 0x3f4023841d0846) (w 0x5c4db82e2826f 0x20ac21087d7031e 0x108c3198137057e 0x3dc07e841d008e)))) (q (q (q (w 0x69424c421181f6 0x29444781ed0602 0x7cc10186770796 0xafc41586370422) (w 0x3ec07e80f7026e 0x107402384230c66 0x8b419041378dbe 0xa2e1e5888e8423)) (q (w 0x1c642fa8a710661 0xe8c2e580870006 0x1084116822b1122 0x84407b80fd01f6) (w 0x8ae20e84230c72 0xafc415818f1079 0x19dc07e80fb01ee 0x108c31c82110516))) (q (q (w 0x11c09b86df083a 0x26dc45c875285c7 0x8ac1d482e3002e 0x84414586770406) (w 0x107431c82bf1056 0x4dc02384210846 0x1b7c07b80fd01f6 0x8dc48087188423)) (q (w 0x26443aa884b0ea6 0x13fc52b8101032e 0x1fcc50b86130fae 0x1b7c023841f083a) (w 0x4dc29186f5044e 0x84407b80fd01f6 0x84437a8227152e 0x1bd411387d6826f)))))) (q (q (q (q (q (w 0x12d41e0422b8422 0x22e430c85b1052e 0x1d4c5168a07130e 0x35c22f85cb087a) (w 0x14c4401885f024a 0x285c4c888450c2a 0x63c00b87f3032e 0x1b3441581a50456)) (q (w 0x1bd4113813709ce 0x104c20e86df0422 0x3dc3568421083e 0xe241f880fb01fa) (w 0x6d43664047808e 0x26439b413781fa 0x19dc27183d50a5e 0x1b144d481f303ea))) (q (q (w 0x10744a18753092a 0x1ab421084130846 0x1b340d286f50e0e 0x26607d8017031e) (w 0x8b421183470bfd 0x242a0dac137083a 0x285c0da8633142a 0x3f409b80990fe6)) (q (w 0x3ec21180f7083a 0x1d0c383841f0826 0x295a04cc4cd008e 0x1b7c04c80fd0226) (w 0x6d61a386de826f 0x1cdc29981d71075 0x10d41d483d5142e 0x7cc2f9810109c6)))) (q (q (q (w 0x1f5c30987eb0cee 0x107c211841d0d8a 0x3f407b818f0842 0x84600b812d01f6) (w 0x1b7c062c0810189 0x100c42288a90982 0x4b407d80fd01ee 0x2072113c729002e)) (q (w 0x8c417087e90ff6 0x10d421987190202 0x1cdc113874f0efe 0x11c3a1841f083a) (w 0x8443948017025a 0x7cc1ea84e28423 0x84436287d70cee 0x5c4a1818f0ea6))) (q (q (w 0x1084211841d026e 0x13a404c86f501f6 0x199425b4099808e 0x21cc46f83690e32) (w 0x3f407b80470e86 0x4de3d985b501f6 0x1344536877b0911 0x1d0c38386ad0826)) (q (w 0x17843d5818f008e 0x4dc0da80170f66 0x844271875a8423 0x1eac0f981370752) (w 0x108421181b5002e 0x18341c186de826f 0x2640238743142a 0x3dc07e80fb026e))))) (q (q (q (q (w 0x26606d8660808f 0x1eba07bc3590cc9 0xbdc25d40fb80d2 0x184c2d183511566) (w 0x224c03380170f5e 0xc0038147004a 0x3dc509830100d2 0x1f9425d40fd80ea)) (q (w 0x168c2818351017a 0x5c01286130f4e 0x39645d80e4817b 0x1afc07f81af0391) (w 0x1c05e87cf01ca 0x284c18080690006 0x3dc07e8325001a 0xd52003c075008e))) (q (q (w 0x1a401282310602 0x51a003c00706ba 0x27dc318400d87fe 0x208c1a840bd86e2) (w 0xc0403487a70b4a 0x1dc003800d004a 0x642003c0070c8e 0xac3d840779432)) (q (w 0x3de03d800681cb 0x88a07ec00d0ca5 0x12ec0a3835105ae 0x341808069004a) (w 0x1f603e8006801b 0x1bc03e800d01f9 0xdec3df4007800e 0x8ba006c04706b6)))) (q (q (q (w 0x11c3d6406f808e 0x3f6023882080fb 0x238a09bc047101d 0x11c4664147808e) (w 0x6d602387be8323 0x3fa108c0470b51 0x11c1e740ff808e 0x89e02385bc8447)) (q (w 0x1512115c0470d8d 0x11c12f422d808e 0x97e02388a2845f 0xcd2145c04710c5) (w 0x11c40242bf808e 0xbe6023898085c7 0x26aa104c0470411 0x11c14f430d808e))) (q (q (w 0xc860238a44853f 0x28a191c0470ce9 0x11c46940a3808e 0xcbe0238976864b) (w 0xe5219ac0470ee9 0x11c2e74343808e 0xd660238940869b 0x23aa1adc0470ff1)) (q (w 0x11c2db435d808e 0xe0e023872a86f7 0xc52023c0470679 0xd54194806112da) (w 0x1ea400d8237151e 0x29d454e40618f5e 0x87410f852a862b 0x5c09682a28653))))))) (q (q (q (q (q (q (w 0x28d219ec21f0436 0x2b4a1cac95b000e 0xc521cdc21d0436 0x1bfc18ac21b0432) (w 0xdc4535834e8783 0xf3e307839a879b 0x18a21ebc1110281 0x29f449a43f981ae)) (q (w 0x87410c83cc87ff 0x104e20589b0879b 0x102c1ca85010699 0x97c131849e869b) (w 0x1c0a20ec31d050a 0x9340da441f879e 0x12c11544218096 0x87c10c83fe8847))) (q (q (w 0xbbc0c843ff8e12 0x234068866a8323 0x1c3c0fc8556811b 0x4644cc806f0972) (w 0xe8c37481a5010e 0x9cc1e38333095a 0x1ba139c6d30816 0x5044cc86e508f2)) (q (w 0xbbe369840b0232 0xbba139c2730636 0x1ba2139c273078a 0x1c2c369833d0c36) (w 0x29ec479427384e6 0x1c3c529840b0e16 0x87c10d827309ce 0xfe2139c3ff0da6)))) (q (q (q (w 0xbbe2c782c105ca 0x1c0413983cd0e09 0xcf618e89708667 0x86431783690ead) (w 0xccc13987050436 0xf1e18e895284e7 0xc74139815f0dfd 0x1a6a139c6d30666)) (q (w 0x87410c835500d2 0x1a6c36943338da6 0x1b4c19987010102 0xf3c06a86888667) (w 0x1ba41e687050c96 0x1c0413987030666 0x87410d851687f3 0xccc37482730e06))) (q (q (w 0x10cc02486888867 0x24d2219c6ff0056 0x21c38483990ba2 0x86403f87e7045a) (w 0x1b4c10e821f0436 0xfe437f82730e06 0x20411644358866 0x16ac3e289350e12)) (q (w 0x10cc21a86890736 0x87c10c86ff07f2 0x1ba413987030da6 0x9cc20f439b8666) (w 0x192a1fcc3330dd2 0x20e4239866b019a 0x864382876f0b1a 0xccc374821d0436))))) (q (q (q (q (w 0x1a241cd82730e06 0x234381441f87f2 0x1a2419986e904e6 0x16aa046c41f07f2) (w 0x107c046839905de 0x86c10c83f90d12 0xe6c1398703043a 0x87410f8a60811b)) (q (w 0x87e0d2821b811a 0xf34380807f0396 0x27b2139c7050da6 0x20438042ef83ee) (w 0x86610e821906aa 0x1a2210ec0690da6 0x732199c273079e 0x23401588930862))) (q (q (w 0x75c493439b8da6 0x6942b4839b017e 0x22b410d84e50a06 0x1c1436982730d12) (w 0x86e199870307fe 0x1a407b8a43116d 0x1b4c13986890436 0x1c0c4d883330e06)) (q (w 0xf0437481690666 0x1a2207bc2730d12 0x22ca10dc273062a 0xc4e8811904ce) (w 0x234369821b0dfe 0x3de10e80f707fe 0x10441ff893b0da5 0x1a241e0808d01ee)))) (q (q (q (w 0x87c40f40f784e6 0x1b4c1ff80f70d76 0x3dc034821881ef 0xde40da40f78da6) (w 0x1c3a0dac24b072a 0x3dc04684e70652 0x89418f8210811b 0x102c2b6822711de)) (q (w 0x249207bc4e70282 0x102c23f80f30022 0x3dc073855b0433 0x1ba073c4e70816) (w 0x84210dc2410502 0x84627380f70b7e 0x844114824f1299 0x188a07bc0f70816))) (q (q (w 0x3dc22c84e70452 0x2fa073c21101ce 0x126a07bc037012a 0x1d2a108c42906c6) (w 0x87e31e821d81be 0x262414282ab1401 0x4f609e830c844b 0x3fa114c0a90749)) (q (w 0x4fc0c1815d04ae 0x9062e9806e8307 0xd42133c0490455 0x1c7c113427388f6) (w 0xec43d2428184a2 0xd9a155c8730f76 0x15ec128856d0946 0x2bc06f86da861b)))))) (q (q (q (q (q (w 0x1b843ee843d05c2 0x1b540c7861510be 0x1a411640af8c8e 0x6c048857e862b) (w 0x1ebc3d4835506de 0xc7e046830900e6 0x110421482550995 0xcce06982a88653)) (q (w 0xe6400d88c710e9 0xdb4137877d0726 0xd8e046830906e6 0x1aba1b7c28f00dd) (w 0x3be07480ef106a 0xfcc1d68255086d 0x141402f4373811a 0x246415b87ba80bf))) (q (q (w 0x45416585cc86f3 0x15cc3f542cb8872 0x23430a854710f6 0xec60fc8aa28737) (w 0x15f20acc08d02b1 0x23427843c1811a 0x60468000879b 0x13e21e7c08d09e9)) (q (w 0x23446a43f3811a 0xffe046894887f3 0x15d21e1c08d0785 0x234414441f811a) (w 0x10ce04685768863 0x13ba21ac08d09d5 0x2343f8443b811a 0x68e04681a28883)))) (q (q (q (w 0x4ca05ac08d0169 0x2341c24133811a 0x116604688d0870b 0x28c222fc08d13e1) (w 0x2344614461811a 0x11e60468a4a88e7 0xa1a23fc08d09d9 0x2341884287811a)) (q (w 0xef604683bc8623 0x242a04fc08d013d 0x234060448f811a 0x4ae046812a8183) (w 0x160a255c08d10ed 0x23428544ad811a 0x112e046844a896b 0x28ea059c08d0165))) (q (q (w 0x23402744b7811a 0x5460468150809f 0x18a0a1c08d0285 0x2345064063811a) (w 0x134604684f68983 0xeb2275c08d10f9 0x2343b043ad811a 0x186046806089db)) (q (w 0xf92046c421002d 0x2e41ed43e58162 0x3d40dc81cc87b7 0x7640b940f5855e) (w 0x152c05f8173842e 0x1e9c27285030ad2 0x7362af89268373 0x1892157c0890c11))))) (q (q (q (q (w 0xe8a210c7d7032e 0x53c09944ef863a 0x4ce1388965089e 0x11ea0a7c0c109c9) (w 0x73223dc253052e 0x36c32441cd8f66 0x13d606e81c289e3 0x13de3eb820109e5)) (q (w 0x197a0efc88503bd 0x6140c4864907da 0x248c2f288f900ea 0x8aa0c2c4e70226) (w 0x61454b44f98102 0x28dc25787668a03 0x9d4098450b8f6e 0x9d600e83d28263))) (q (q (w 0x1e9a28bc43509e5 0x5a28fc23715a2 0x146405945238fb2 0x22b443986d70fae) (w 0x12d228cc08b0167 0x9c260452b803e 0x13063d3850301ee 0xb0412a84350759)) (q (w 0xb0607b8091071e 0x5a036c43b00d9 0x17bc00b438f94e2 0x14fe03286528a67) (w 0xed62ac83b5016d 0xe522a2c47f0a5d 0xd9a006c22d001a 0x5a11dc3650476)))) (q (q (q (w 0xda41ca455b8b9a 0x5f60be80168adb 0x5a1afc00706bd 0x13ec2194571808a) (w 0x5cc00d84588ae7 0x152c3d9855f0fd6 0x63c0a7457589ca 0xd9415f83668aef)) (q (w 0xd9e0018066857f 0x9f61e6858504f9 0x22fa2bdc0871211 0x8c151457d812a) (w 0x29bc32640218042 0x4e609c80168aff 0x1eba0aec15d002d 0x7d42f1437986f2))) (q (q (w 0xcee19d80168b07 0x5a2c2c3d50ce5 0x13b44df41838306 0xa5c13944ed915a) (w 0x21cc2d282530036 0x1e9c48c87a90f5e 0x1aa439a80530e66 0x1a9423d405380e6)) (q (w 0xde443987bb0e2e 0xd443d487af0036 0x1c541a987a70b4a 0x6e3d38a8f0b4a) (w 0x6c38d83790e89 0x8f42b583ac8037 0x1eec2d2820f04a6 0x147a039c7a710e6)))))))) (q (q (q (q (q (q (q (w 0x11d401b80bf0046 0x163c46382dd146e 0x21cc3dd85250b46 0x8dc27286130c2a) (w 0x8f606c8666841f 0x2fa139c79b0e65 0x140c43089db0bf6 0x289a16ec7a70b5a)) (q (w 0x1a8c107410f821e 0x83e37586ed0de6 0xdc453c86b509d9 0x20040ce869c86a7) (w 0x941078686833b 0x12ac03583f2841f 0xde6039831f10c2 0x1e9c1bc85ad04ed))) (q (q (w 0x21043ae86f7012e 0x1c6a13bc6af0e72 0x9dc34b44758c1a 0x11ee1b8802484ef) (w 0x12ae39d86b109d9 0x107c3e48a230ea9 0x12ac20181e103fa 0x1eec14b861309fe)) (q (w 0x1cc39c41e190e6 0x7f617487ba80e7 0x133a2c6c3cf0315 0x1a3c34e86990612) (w 0x5da267c68d109e 0x1e820bbc0eb01d2 0x1b4444183790772 0x29543d385ad0db6)))) (q (q (q (w 0x214184884510f2 0xee6012884510f2 0x123a2cac82303fd 0x1b7424745a986e2) (w 0x64c36a45ab8dc2 0x6e1b8801a8327 0x102428583c10b89 0x1b62204c9c10802)) (q (w 0x1a843688667095a 0xacc1cb44ad8dba 0x12b436d42b38dae 0x12b603487d8872f) (w 0xebc373450b8f52 0x1e9c28180bf0566 0x16c613584348567 0x1b74371843104e2))) (q (q (w 0x16de3d3850301ee 0x11122dcc0df0c4d 0xac18a44459506 0x276c52a8588862b) (w 0x94184883b00d6 0x1a40158035045a 0x9c3d085ad10f2 0x162604b87a7108a)) (q (w 0x16ee01286ed09d9 0x922dec5b90c91 0xc543d0456d8ada 0x16841694315804e) (w 0x2a440fa852e8b43 0x29e22dfc435079e 0x142a2e2c6f10dda 0x140c2c880170582))))) (q (q (q (q (w 0x18343d382ad0dae 0x1bac2e5c6f105c2 0x173e37786f30d46 0xe3c2e8c0970a15) (w 0x1a440f438f812e 0x179604087d88bb7 0x17a6096827b04d5 0x13cc2f1806d0b02)) (q (w 0xd40fa854b06f2 0x1eac01384e510c2 0x174400b818f0aee 0x10941c787170d4a) (w 0x142c00b4581812e 0x160438a85d194e2 0xad40124581812e 0xab45668651002e))) (q (q (w 0xad6389873305c2 0x9ba2c0c5cf0b02 0x241420b84c3138e 0x10dc3b78a550622) (w 0xd941b082310602 0x21e40348025032a 0xdd43ef85910bc2 0x1b5c566836906ee)) (q (w 0x1e9c3d98845004e 0x9be26682e10c1a 0x9bc3d385ad0565 0x160436886d5012e) (w 0x160436c85810db6 0x178407889ee84df 0xf6c1f28ac70f66 0x3c626686a30de6)))) (q (q (q (w 0x5c24b8401021d 0x174404883390982 0x43c4ce881e8567 0x1a405d8577002e) (w 0x3c437e84b10566 0x15a443c89270ba2 0x1a8c37584e5108a 0x5a159c26f0de6)) (q (w 0xf96338850b09ea 0x13943d08569124e 0xacc1c780970172 0x11143d042b384de) (w 0x9bc15984378da2 0x7e4273873e8567 0x15a437784c1924e 0xacc36c84f589ca))) (q (q (w 0xbac3f0426f84de 0x3432442b3832e 0x1ebc18f802b004a 0xc7e35182b1084a) (w 0x1a405d85770a45 0xc7e35186f3063e 0xd411683790049 0x2fc00b80690056)) (q (w 0x140c18f850b0f52 0x1bcc15884250f4e 0xe54376431f8d46 0xc7c378437986d2) (w 0x51414a8a56863f 0x189c0278017022a 0x20fa0a2c6a30de6 0x37c324429588b6)))))) (q (q (q (q (q (w 0x9bc377831f028a 0x4b407685e2863f 0x16240fa80851352 0x5c50e822d031e) (w 0x152c43c802b00d2 0x1e84013850b0ad2 0xac421284e5108a 0xe5401240ed812e)) (q (w 0x9ba22dc36906e2 0x14a076c31f01da 0x125c0348025098e 0x10040eb87d90bca) (w 0x86a029c10f0a16 0x227c39d821b864e 0xba409682d305a2 0xac2f1893705ae))) (q (q (w 0x5c2bb818f055a 0x21e449381f500a6 0x1ecc42285690a96 0xc7c137842509ca) (w 0x3b439987350d52 0x13942b484c080a7 0xc7c02980ed0983 0x3b601587a080a7)) (q (w 0x10941dc83150da1 0x1b64029826f0562 0x92c0c8431580a6 0x14c3684191872a) (w 0x7dc3b686668497 0x2784012431f8842 0x16b401581b505a2 0xbdc04b87a70f42)))) (q (q (q (w 0x14c137824b063e 0x14e02986d9062a 0x92e3d0802b0019 0x9be29783ab083d) (w 0xbde0d583cf0aa1 0x172a18ac40b14a5 0xc7e1c786f30d46 0x178c2bc85e908fd)) (q (w 0x63c01a81f50a5e 0x218400b854b0f56 0x1c543d0850b09ca 0x1c5c35286eb08da) (w 0xad421280b9063e 0xa040e385b6856b 0xcb41f08acd004a 0xb84306886111be))) (q (q (w 0x1b6c3d985b5012e 0xad436888451152 0x1b6415a86d500a6 0x281c27b42b5856a) (w 0x23cc20385c70a5a 0x249c13880f10dfa 0x71c04b86f30df2 0x13942b484250ba2)) (q (w 0xf943d040f181ce 0x3c4375846d124e 0x139442285691152 0x13d402982b50172) (w 0x10dc36c80f1856a 0x16c2078c2b501e2 0xba41d583ad117e 0xab4439803505ce))))) (q (q (q (q (w 0xde418a80170aee 0xac437986a30de2 0x3ac0f141c78892 0x20242d0854d0606) (w 0x11f41b882d705d2 0x16d4272850510c2 0x145a0f1c7b30bf2 0x1ac0f186ab0e82)) (q (w 0xd414081e3804a 0x1e8401381f50056 0x25c18a80170f56 0x53422841c7838e) (w 0x14b427d8481080e 0x10c42198385124e 0xeac2b485f91152 0x211448882e705d2))) (q (q (w 0x1eec43984e50f66 0x1a8c37883790df2 0x78a0a6c4250de6 0x7d40158069045a) (w 0x63c0dc8035004e 0x25c28580170f56 0x3c402981c7029a 0x30401785bc829b)) (q (w 0x13940338017031e 0x39c37986a3005f 0x71e02980f1029a 0x15344d486b10a89) (w 0x105c20c848883c7 0x9403581e3045b 0x7d401585e1036a 0x63c0dc87b3004e)))) (q (q (q (w 0x25c28580170f56 0x14c0a680e7038e 0x86c44f414d81e2 0xb9c17482d305a2) (w 0xab40fa802b05ae 0x5c3d5818f0372 0x4b42f141c7862a 0xad600b818f0437)) (q (w 0x152c49381f500ce 0x71c39d84e50ad2 0x1aa40788053084a 0x71e0a686ef0e6a) (w 0x1bbc0e384c10e65 0x71e368814d829a 0xe5c15980d90c49 0x39c36d86470f66))) (q (q (w 0x191a029c053029a 0x2964095424b8496 0xeac174806b0866 0xd24566802710c2) (w 0x1b6c36e86a10dc6 0x3c41258025012e 0x92e0e38053029a 0x4aa076c0ed0369)) (q (w 0x199c01381f700d6 0x1b74350876d0dc6 0x92c0768025012e 0x5340788053038e) (w 0xd5a029c14d0db2 0x1b9a076c2d90776 0xf3c29e40f187da 0x179400b4135826a))))))) (q (q (q (q (q (q (w 0xb8430682ad0dda 0x53636886eb0de2 0xe400b8295021d 0x132448241b58056) (w 0x1f7c2f081950622 0x1b5c3d9837706ea 0x133422482e10c1a 0x31e063864c838f)) (q (w 0x1ea402e84b3138d 0x13ec14384350866 0xd40fa887909e6 0x1eac42282e705d2) (w 0x1b5202ec2ad0aee 0x1a9402e8017018e 0x71e0a681c70e2e 0x1b9a125c2e10559))) (q (q (w 0x131c36e86a102a2 0x71e0e384e8852b 0x10042bb810f002d 0xc041d2849b036a) (w 0x1d2c3398a4f07aa 0x7e40fb808703ae 0x1d0435589270ba2 0x21e436d87b30abe)) (q (w 0x5340e38715108a 0x21c2e8414d80a6 0x28e2e980a2838f 0x28c0ebc1a10049) (w 0x14c20588fb06f6 0x54a051c14d09d2 0x29c40dc82d1850e 0xe42bb42d98072)))) (q (q (q (w 0x1aac18a80170607 0x53405186db0e82 0x1184129886e8147 0xedc0a9818b0b32) (w 0x22b41f683ef0b4a 0x54e1b881f9159a 0xaa43eb83fb0ce1 0x5c0c78715055a)) (q (w 0x53405186eb062a 0x1912051c0a30daa 0x1dda0a6c5770056 0x1a8c2bb82ad0056) (w 0xb5c221431f8de6 0xc7c0c782ad0372 0x28c2f78017050a 0x1d040a6431f80a6))) (q (q (w 0x17bc00b831f0d56 0x26c20a6c0530146 0x28c0a6840b1272 0x156437e40a380a6) (w 0xea41e583c91086 0x5340e383a4829b 0x2242e8414d8dd6 0x1ff426b41c7816e)) (q (w 0x71c45a8721124e 0xea41e583c91086 0x36c33841c780a6 0x5c53887ab0c9a) (w 0x71c1d28087030a 0x53602980a3029a 0x15dc3d784ad002d 0x1bcc35186eb036a))))) (q (q (q (q (w 0x63c0dc41c7829a 0x6d40c28017063f 0x5360e3814d0146 0x1eac31580dd0ce1) (w 0x1a940c28017009e 0x28c0e3814d0e2e 0x25520dac6d1029b 0x65428183d3006e)) (q (w 0x1b7407887a70c12 0x2dc421808914e2 0x1b5405184490eda 0x53405181b509ce) (w 0x8640798942829b 0xa0c08c8141124a 0x139c18a840b0426 0x5060a680530146))) (q (q (w 0x1db433380890f51 0x5340a081930da2 0x27f20a0c0a300a6 0x28020a6c32505c6) (w 0x22cc3ea800701ea 0x1e142814d0232 0xbcc12782270eda 0xa140a68a010452)) (q (w 0x2e402980a30282 0x1bac40b86f08147 0x22446f867281eb 0x19c405941198ba2) (w 0x1a9438a866d07be 0x1ecc2da81190e2e 0x2ce1d480f50172 0x1ecc2da827f0db5)))) (q (q (q (w 0x15643734119804a 0x199a07ec0fd1086 0x140c1b2806907c6 0x91407e41418f4e) (w 0x1b6c1fa83690282 0x3d43d981190b6a 0x2ce1d480530166 0x269a07ec27f0de1)) (q (w 0x5c02b89070702 0x1d2a08cc2450872 0x9fc3a3814d8b5e 0x16d43028119004a) (w 0x53208cc4110f66 0x181436a86e311be 0x88c08c87b30b6a 0x28c02980b307aa))) (q (q (w 0x92c37840b38752 0xe418f41198dd6 0x1c5c352805c829b 0x15da0a6c14d00bb) (w 0x1aac3a08193944a 0x43c00b8119029a 0x6d605184110172 0x8c43b7826d0451)) (q (w 0x1e9c2c880b90282 0x231a0a0c60d06d2 0x241204dc29d0136 0xf0a0e3c4170832) (w 0xe2426681410162 0x18342da88df065a 0xa543d985e1038e 0xcb41b880250136)))))) (q (q (q (w 0x14c1f088df0c1a 0x18142f085b50822 0x28c3d385910f66 0x6d436886db0daa) (w 0xdd425b409b8166 0x2ce07683e10866 0x11fc23985370209 0xe82076c1b90fae)) (q (w 0xb2c1188087156a 0x1e9c2d284390a16 0x3b4288839a820b 0x24ec04d4141825a) (w 0xd3a0dac0a30822 0xb4c1e18231060a 0x24dc16b82e91012 0x16d4566827f06e2))) (q (q (w 0x1e9c2d287b30bf2 0x112c4ea86c50427 0x157c1c4835b064e 0x1ecc2fc83711012) (w 0x15dc00b4219959a 0x189410c802b008a 0xdc440486a10566 0x1b4436d87b30bf2)) (w 0x14c08e8025036a 0x11604d80a30822 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217930),(1,117661637238967),(2,1058472916629209118),(3,581901642232232709337057255539),(5,14497276047),(6,1040449725315358862),(7,100617461874802),(11,1425454),(12,1491103),(13,69521499696981054815723542),(16,58830448975883),(18,1753174),(19,50031738740758),(23,4746640982840943478393552433856543),(29,127007553347743),(31,1008893734148350011),(34,1040454671708086303),(35,1013431426891849943),(38,12282355871),(39,450385803542257681),(41,127008224264223),(42,70730646877534465519370282),(43,1135030263882711087),(46,62263922898182404462469151),(47,130870426281325365985378346),(48,282281462117727569246540783638),(49,4612208495914056556578),(50,15101255832),(51,1053956124741918895),(54,387328261195186186),(55,14228750536),(57,4665493985457393523432644292567118),(59,747791954688919371876713881617),(62,119311441690777),(65,15100985503),(66,1666451723256750181),(70,977399330868158510),(76,1013396787844857884),(78,113810125045910),(79,27202970916779489044348938),(81,129208119935007),(87,126457663111215),(89,15054128499942016950351),(90,1842004685469507611),(91,1277980),(94,1008885487341592656),(95,157232243359758),(96,130869909538296972991258638),(97,916151799441246122774821748752),(98,981902930159788147),(99,113261980016718),(100,8670956117324985655441),(112,554660008236435892330417995916),(114,1053962173465280527),(115,1058472921126355058),(118,6125540270296141107973199323455506),(119,1612415116274950179),(120,138550679396400),(122,1008919578711654458),(123,1288079526508879883),(124,8744810645413869043827),(125,10133692430),(126,12987516736468811440186),(127,12081004712),(129,19730382887),(130,2609501646690271408016901954237610928772931615),(132,96768768680078),(135,8523413677836462317683),(140,1008919578711375919),(141,127006882013353),(144,1908873),(145,837756952133451792),(149,264949393766436764474719551506),(151,126458937524252),(152,13355924648407215857675),(153,7342497225312352008643822783447050),(154,32038231518424479794610186),(155,123709286916303),(156,102815948431406),(157,1058442131310518414),(158,1058448729051586727),(160,6125552650302509554136902986358802),(161,15975330753636013957137),(162,69822329095778159156477983),(163,118211191816345),(166,7600576525655756627999),(167,3689565013364829315086),(168,7708226811039760758973440211877922),(169,20771499876451454433557803914886397983),(172,1020100374992774985571289522205),(173,468427693466714159),(174,842268248410013742),(175,118211594543287),(176,986406529787338927),(178,1135036313881682090),(179,12282290222),(182,3288653839),(184,113811735838895),(185,96725207668329623993933838),(187,166029410197518),(190,792727004046802990),(192,792729752825872427),(193,1058448727105191982),(194,129207717257391),(197,1819509228327788578),(200,1058472921126330575),(201,554659403109182056591972909087),(206,76170591758938246581018654),(207,563013182521401386),(208,6510272591),(209,1824007879146070043),(212,14564114547),(213,168232929878034),(214,6715177851611529863194),(215,100617462112370),(216,102816485367922),(217,102816619585650),(219,100067639189619),(220,265738769448296462),(221,1135011021960126620),(223,1017928976990388338),(224,138554908508349),(225,927828394320977935),(226,6899906540717217112215),(227,202316918300751),(230,15503646780),(235,14362091599),(237,503678055741790088286143465109240276279323),(238,777458384895057663468281143342),(239,94907429095759373452927002),(240,38884340726759727911867029232143400991),(241,38882231319009446819972175616475807759),(243,851283145722814619),(253,14020088509751536082989),(254,6510280777),(255,123159128227928),(258,270241818246037521),(260,6899906535768945041562),(261,11812397102),(263,4543789651821330928302633519947834),(264,61484056442545548688442607980019204146),(265,4198810400407996421844257697300508),(269,6125552650302509554137453614694434),(270,1134991228468691040),(271,1134991227059175440),(272,127007553347729),(274,1135036313882026191),(277,118211392749710),(278,24696889392),(279,986402131404865678),(284,1468220762757857351),(285,981902929555538035),(286,100065826971676),(288,9335070433024010682482),(291,14430052505),(292,1058466322915647630),(293,6510207023),(299,102816485294234),(301,2515266408180362317052428905889820),(302,37480722275698114616983586),(303,1139531116342493384),(304,120410953138290),(305,1058466323519627465),(306,927827291655569436),(307,118211392823446),(308,15975704552955713871886),(309,50032745373715),(311,247617327739705976799652839458),(313,8265123232001669980187),(314,3911160128880882573327),(315,318542515164903073180556016228831041609806),(316,32946549349753919444893706),(317,12175328513094859710474),(318,32039854976035746497052682),(319,193520556802135),(320,129208120172658),(323,1751932692922097691),(324,1053962723422486682),(325,1139531116342476954),(333,1139531114798727325),(335,986406526230118514),(336,6510215216),(337,58830449360938),(338,12322888959833724805134),(339,517972787932479526),(340,123159127916625),(341,981897974974709789),(342,6510215215),(343,270248416054075421),(345,27649646609),(346,747768375949585576323547758626),(348,15503999119),(350,57179906629649),(351,968387732626915470),(352,3724613747799689189566023328769629919654436891),(353,1504246261309063182),(354,70730646931632084994351118),(355,1504245711217672206),(356,1135031365341429874),(358,9297870661063897899023),(359,936862535235256395),(360,30225322426868649641107483),(364,3689704631551220006943),(366,19109802615014026643901939334496075794),(367,202317119479825),(375,1414162721943052317),(376,1058466323385409711),(378,70730425516595134570651674),(379,513438397348593674),(380,842273747646120104),(381,1139531116678127770),(383,1585335794821423133),(385,450403396600741919),(389,104576695564619044209549341),(390,1040449723436286066),(392,37480722275694266527842348),(393,12470512451469814947858),(396,968391028141899890),(397,120410819158130),(398,120410953375858),(400,76472638732920062094139546),(401,6936818041063652671602),(404,13873563895874768879689),(407,8080516178031825715357),(408,1062978719843835950),(409,1008919576900214865),(410,116562259992721),(411,8634062632476034154611),(412,43433863667734),(413,15503999022),(414,1040451924875731058),(415,675618018558533671),(416,123707273191440),(417,9335110971468507898056),(419,14429905071),(421,1139544861982818365),(422,1058472920455176306),(423,1540279456911474758),(424,1540279456911474710),(425,871585954226744985415345430559),(426,47834259308566),(428,1058469621718966414),(430,1058466322848104590),(431,972895730905170071),(433,471006293420127573605149673973784644960274),(435,1053959974441902255),(439,14228717645),(441,960673812940915499691307376719),(444,8523404682182280290362),(446,12765561280205473407007),(447,1013430327111262322),(449,581898015011997952938223976562),(451,16980033632),(453,1017933376915914866),(454,307042076882518952194691522594),(456,123709756661965),(457,1558296054712647754),(458,127008090284239),(460,1558295504352788506),(461,2170465433431975833848122089660434),(462,1135030261869445181),(463,66196436693305054948745230),(467,12766061198457352970266),(472,824227455245213722),(474,702630269064798268),(478,15052993577442286829597),(480,1824012830639841356),(481,307039356319764441765379637276),(483,1058466323385409650),(486,218255339962378),(489,3911160128880882573322),(491,1058472919314014322),(492,1139531116141191322),(493,981886983817388059),(494,3579078221848289452046),(496,193520556695625),(499,12765628834750780792858),(500,513465336524537879),(501,123705662611486),(502,8389091376),(503,68725987049532),(505,224852409729034),(507,68725987041339),(508,123623216985037856336625674),(510,14429904942),(511,7464233775313892189798716418949192),(514,194620672491619),(515,194621209362531),(516,4193041049794897175314912476793960184888877135),(517,129208120270962),(518,15705358563),(519,15436898419),(520,15705333875),(521,71032915284523648158122098),(522,68727195131964),(526,9335110967620418527346),(528,12214992956),(529,118211392954518),(534,1017933926738837618),(536,1747451636638908488),(537,1837523629186318408),(538,213857293451274),(541,216056316706826),(544,247617025508246573941046968348),(546,1013423178070089743),(547,118209782366254),(549,3689785710090689847330),(550,1008893183855820830),(556,450384154610253834),(557,127007485337689),(559,113643639252271055808135202),(560,14942425704640249831496),(566,8043708259925788049435),(570,1035941170838773848),(571,8389091375),(572,15053106169082507141192),(573,14362091609),(574,193520556761168),(575,14942074387581001416719),(583,4575305997269049548888),(586,481918149437308975),(588,63779392602162),(590,1139534415481421978),(591,8080646800015688802418),(592,9335115471769533120691),(593,124808731189362),(594,134155586912370),(595,134155586650226),(596,134154512908402),(597,4746623623872147779081022974124063),(602,23575750736072334194630666),(604,139104664330354),(605,123159664853081),(606,9298212975317508284491),(607,213862125977699),(615,5111746641952959591896167779786782),(616,2170460491344405912926766057537546),(617,202317388111920),(620,960756330244797695202607726626),(621,846779546565165170),(623,9334903784442890092658),(626,432),(629,37782621648672199597858850),(630,284756435760206055206260326431),(631,990912328974418034),(632,123707541659706),(633,213311967035426),(635,1747465381607768098),(636,118211393020046),(637,224856839127074),(638,1657393389530382383),(639,3449191),(640,129207717257276),(641,3514655),(642,3547451),(643,114363101986887),(645,1040432130980831258),(646,1504255607157899278),(647,12215115792),(649,113811266068646),(650,960756330245230054511267299357),(652,247617327702812479853590470685),(653,127005405601937),(654,12281339927),(655,463918595677175822),(656,70728875764939349811650591),(657,127005875159086),(658,3547423),(659,216060746104866),(660,76170370343981556345069594),(661,23576820701280601104318479),(663,222108060057634),(664,68723436568618),(665,15503843374),(668,3689610048812018393098),(671,14429651040),(672,193520556769297),(673,563013181917323351),(674,30224879682485735448002575),(675,3481903),(676,11812593834),(677,3547439),(678,513465336524537874),(681,13208904686951492796474),(682,15975704609030874193934),(683,32989308665882),(684,68727195009084),(685,1053944578527313966),(686,1008923976758067258),(688,517972787932512298),(689,708169410360627974136431861807),(690,1017933926604423282),(691,176478126571600),(692,3547457),(693,3187015),(694,127007485272150),(695,3219787),(696,113809185431598),(697,3689727158896883499042),(698,247605841284014495210829733906),(699,450385803542257678),(701,8080110801832988860438),(702,17614299410440977953203345825040949275),(703,123708883189788),(705,6125540270296214944489640691056674),(706,9335061429124296605724),(707,1135031365140103282),(709,3800421136337515970574),(710,3689569516964456579082),(711,3481935),(712,3514703),(714,123159665295542),(717,12282282007),(719,3383639),(721,3449175),(722,3514711),(723,1058449279075868826),(724,4575305997269049548887),(725,8486321997215947300952),(726,3514715),(729,114363102470286),(732,1013412181007876112),(733,37222724778181280820038419188308787231),(735,96717755183716146807447562),(737,68727262249064),(738,106393737231304972481290298),(740,486447589735653418),(742,1053944579131490446),(745,1139534964968824946),(746,118211594346646),(747,3481963),(749,1040432131183337495),(751,124259109585010),(753,747746615026334872448526532642),(755,100617260753049),(760,986407080079966322),(761,3449203),(763,202317388111919),(765,32039412254177977467813903),(766,981904030208155763),(769,12282150951),(771,14429905062),(772,32989308600346),(773,1135020366264647741),(774,6510280783),(776,68727262240860),(777,420),(778,424),(779,113811198918822),(781,12550856818),(784,76170997623370208167714931),(791,120411020517490),(793,1099002568590942322),(797,102816619479154),(807,1139534963089514610),(817,119861197004915),(818,118761685901495),(823,1490974),(824,927827290380279867),(828,842273747041992818),(829,134702389682291),(830,1058473471284396146),(833,6973711533054597242971),(842,7505070978810781986970028349177906),(845,102816619348082),(847,100066229723152),(851,927841589400035343),(857,842273197286178931),(859,109413152407694),(860,30226318708691662164000839),(862,113261912268881),(863,824254950418817166),(864,202317388120111),(865,70730646661362233630933022),(866,3959816221),(868,139102583701593),(869,936862535235526815),(875,6510313552),(886,1008923976758140986),(893,120404174446681),(902,842273747377660018),(913,886435798775263908915116195919),(915,8338910223695779127410),(918,13577839589316270612497),(919,4612167953620597448730),(926,8634004068082115108906),(932,69521277926230652866912298),(938,1612351895698726950),(948,13429788191944845393964),(949,11678122044),(950,15100985501),(952,196819561537571),(956,1058466322848489614),(960,968376736504078491),(962,981886985563258894),(964,126458870440032),(966,270241818246070289),(967,7453326878972924764206),(968,1058459725644046478),(970,1134993428028817424),(971,901317066687058524539715969067),(976,50031738740750),(977,119305401016411),(978,981897974974726225),(979,428),(980,2080587798),(981,491567),(983,2080555022),(984,1053962173465280654),(985,413),(986,8670987648019868377263),(987,206715971493976),(988,1842027227269840925),(989,6510280784),(992,711647912471961630),(993,108207347285611608764243998),(994,3481959),(996,7785472088),(1000,86447494243346119557873678),(1003,491568),(1006,6912868400),(1007,5973344304),(1008,226505905537072),(1011,968374535870169230),(1012,166029410254886),(1014,270242369075724302),(1015,1288061931101593622),(1018,130305953980587),(1019,3514721),(1028,25233760344),(1029,1139539913509134509),(1030,1139539913509036205),(1032,127558852731055),(1034,1135030266030686301),(1037,1657437924784996455),(1038,12322906976431257542726),(1039,1040432131183337622),(1041,123159665098841),(1051,113811266068649),(1053,517964540790104090),(1054,8389001245),(1057,138550948626493),(1058,416),(1059,1035930179346415677),(1060,100617260548135),(1061,196819494158374),(1063,8633787858466026315806),(1065,8634112177563386011744),(1066,103371644007166285533864018),(1067,1053968768856645731),(1068,827042477460455760500823244872),(1069,8486340030308973068315),(1070,1053929182612791326),(1071,3481969),(1072,53332421484570),(1074,96768768680081),(1076,32438948806682),(1078,179776862388258),(1081,6510313560),(1087,1134993975368638494),(1088,270242369075757070),(1089,981886985562218523),(1090,100616455241779),(1092,1666400589322010674),(1093,1135035762783133774),(1095,990912328639144093),(1097,1058466322848465038),(1098,68726658236496),(1099,13355929156955920621615),(1106,1288072926217846801),(1107,96218677321870),(1108,3416427),(1109,12618090908207934595091),(1112,282280555275775397087943393303),(1114,1135020363647705166),(1118,123708951027854),(1120,972895730905194646),(1131,193520556769359),(1135,193520556802127),(1139,1058466322915647686),(1140,819734300173000719),(1142,63779392733266),(1143,118761685827751),(1146,1040449725517127830),(1148,12282355862),(1149,1139539913509396685),(1150,1139539913509298381),(1154,1657384043480358991),(1156,8080367511959618904086),(1158,68725987016733),(1159,12282306713),(1160,68725987041368),(1165,9298194954321929101383),(1166,96768164479022),(1167,14497276114),(1168,13960339658),(1169,1499279),(1170,127008760987814),(1171,175937364090940),(1172,1630391),(1173,9298212975316300472413),(1174,138553901154409),(1177,936862535235526801),(1178,196819494387782),(1179,226505905512496),(1181,127008761307319),(1183,129206576603341),(1186,26307051559),(1187,1058466873409683661),(1192,76170591758938246581190686),(1194,1288061931101593614),(1195,8670983144970466771151),(1198,1135036313881641130),(1201,7600896314764337471503),(1203,1842040973782655010),(1204,118209782366361),(1214,104576031409769848825667615),(1215,1135036313881903306),(1217,129205167063215),(1226,1630361895557636173),(1227,1711436585663029340),(1228,127008761258150),(1231,1450044),(1232,1139531114798792861),(1235,972895730301067417),(1236,481917599077490714),(1238,1548336),(1239,175930249437213),(1240,8670987648569691291822),(1242,968374535803035678),(1249,120960977158219),(1252,15503646870),(1253,15503646879),(1254,450385254457597986),(1255,139098824900638),(1259,120410617364555),(1260,127005875388591),(1261,12765664862997775466522),(1266,9298140900131283918875),(1274,118760611717268),(1280,129207314809039),(1282,8265123242997524987979),(1283,224856839168034),(1284,1053944579600277547),(1288,10552465451750323904538),(1292,9298212957725321977899),(1293,747680011046158407),(1294,21475328047),(1296,777516413555760094553181634604),(1298,8265069173412978876431),(1305,15503646873),(1307,12618036865563303231567),(1308,1135036313881764015),(1310,1135030265761988697),(1311,9298212923639857995875),(1316,927828391167139870),(1319,1139531116342124698),(1321,127008761110703),(1325,4206308036809350012946),(1326,109412029908202684592807978),(1327,1013396781671079966),(1330,6979977264),(1332,123708883738702),(1336,43433863667738),(1345,15100985489),(1346,68725987041360),(1347,12765628834200420999194),(1348,856725237389638863760793460762),(1350,491537),(1353,56826525286097205461726660409856114698),(1354,103371201177185291808202822),(1356,1139531115805499549),(1360,11141234737),(1361,824191721117311002),(1364,111230473617488214889988126),(1367,1504245710948802574),(1368,1630414673927823458),(1370,1540347076943732806),(1373,118209782366238),(1376,13208386729563971575887),(1377,927841588460380186),(1378,481918149437284378),(1379,1013412181276311568),(1380,59485062437019639940397353020015870024),(1381,8634112156672665083962),(1382,6510272592),(1383,1053962173465026702),(1386,104576326557677776622018591),(1388,1135033557250302054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e18e808111e9 0x258c00b81150b99 0x2e418e839f0056 0x1bc4170855d0dd6) (w 0x14c02280a30dd6 0x242425185da823b 0x142c1d480870746 0x941b881b590e6)) (q (w 0x1eaa10cca53067a 0x152c096818f0b06 0x139438b86a50e3a 0x5c19e80250342) (w 0x28c02984250432 0xa8a0d0c11d008a 0x19cc0ec83d51386 0x157c0438089124e))) (q (q (w 0x294c20087b30a16 0x2e40c941d98e8e 0x13a20c9c7410d56 0x6840c9801703b2) (w 0x4760518053023a 0x14c0d0c2610b29 0x1ea208ec11d008a 0x88431342198af6)) (q (w 0x16d456682d70a82 0x26c01283710f66 0xea40da81048447 0x63c076410590e6) (w 0x3b6272854b0d62 0x506272854b0281 0x5040dac0e90fd1 0x41400b80ed025a)))) (q (q (q (w 0x152c03588090446 0x1ecc27282190bf2 0x109404d802506e2 0x11408e80530146) (w 0x1d2c0ec82b48137 0x152c49381f503f2 0x1d043d984e50abe 0x26c3a386f10d56)) (q (w 0x26e02980a3084a 0x41616b82210c49 0xdc43d987bb0566 0x47404d8261004a) (w 0x862022c053008a 0x11436d411d86e2 0x2d43d440458136 0x1a8c4b185768137))) (q (q (w 0xb4205ac0b90de6 0x50605f817302ee 0x249a0b9c4e70089 0x1ecc2af83cb1086) (w 0xac07d881e83b3 0x21c1d185cd0946 0x3ee08a850b14a6 0x51423b80770c79)) (q (w 0x210c06e84e50a96 0x5c02281730f56 0x3760518411021e 0x112087c8430399) (w 0x5160b9805303b2 0x178a0e6c173021d 0x7d43ac86b51432 0x249c0c784f108ee))))) (q (q (q (q (w 0x3ec2af854b002e 0x73421287b309ca 0x37402280a3028a 0x1b9a029c17300a6) (w 0x14c36840dd882a 0x1a8402d812a81f7 0x22417787ef0dba 0x1e9c28188430cce)) (q (w 0x3ec3b684e50a0a 0x11405181730dc6 0x101c558404580a6 0x26c04385c7074a) (w 0xbd439940538f52 0x1ccc50289da8137 0x3ee47c80168147 0xaba095c74900a9))) (q (q (w 0x76c339414583ee 0xc420b9c0870112 0xb841d587df02aa 0x3d446b890507c2) (w 0x17842da86f10dd6 0x1bcc2dd41cd8f66 0x13e20ecc6f10d46 0x7340ec86d10086)) (q (w 0x10f43d982b30c4e 0x11437886f70dde 0x11b20e6c449099a 0x1720edc0b90496) (w 0x13b202ec1db14e2 0xdc43d2860d0d4a 0x17cc0128085159a 0xb841ff41db8c26)))) (q (q (q (w 0x7fc46f83e106ea 0xd1c37086d50dba 0x133402e801703b6 0x1143d985e10b6a) (w 0x28dc11b83628433 0x1b6a111c06b0612 0x5c1118025068e 0x1d1438a8563004e)) (q (w 0x86439986ab0e82 0x16942c885030172 0x86602287a70b5a 0xf0a111c06b05b9) (w 0x1dc42258ad50d8a 0xba421e84b304da 0xa5c03987b71242 0x2b341b8827f05ae))) (q (q (w 0x16d40628025010a 0x1e9c2d687b30bf2 0xac430985f309fe 0x12441948ac880e7) (w 0xe6443483ab0926 0x17e400f801d06fa 0x13fc3d385ad0f66 0x15bc13d401f8c26)) (q (w 0x12d401e826b0a12 0x1eac1c685f6807b 0xacc111801f007a 0x10f43d0802710c2) (w 0x1b7435086d91106 0x1143d985e10dc2 0x7e158804500e6 0xafc11886031095)))))) (q (q (q (q (q (w 0xf6015861309fe 0x2b5403582930bf5 0xf436d40739076 0x9c0348073004a) (w 0x9cc35587450f42 0x864158801f0e66 0x133402287a70b5a 0xffa00fc1cd0892)) (q (w 0x18342f0837506ee 0xb8437987b301ea 0x1bdc22484cd0dd6 0xb5c0644027808a) (w 0x178415984870c4e 0xa1422e84650f66 0x1bdc21e80271362 0x9e022801f081e))) (q (q (w 0x1ce1a381d7018d 0x237c1f0837507fd 0x3260e382e10c1a 0x73637080f58daa) (w 0x13340a6801700e6 0x1ecc2f085b50892 0x2b32013c045004e 0xd1c500802505ae)) (q (w 0x2802039c40f1362 0x88e24381d785ae 0x119403986e1087a 0x1784013828508ba) (w 0x11400f840f0f66 0xd5405d851e804f 0x293c1d2830104da 0x21c044867307aa)))) (q (q (q (w 0xb6c3b44073846e 0x299426981f50bb2 0xdc0b681df086a 0x1cc3d480bf00d2) (w 0x8dc455884b0202 0x11242668347004a 0x17843a2843d0d56 0x169428186f10f66)) (q (w 0x141430984ff0f4e 0x5c36d871509ca 0x114013801f0326 0x1174232822282db) (w 0x10f42f0816d050a 0x103c01387450f66 0x46200fc01f008a 0x76c1a3801700ba))) (q (q (w 0x1760ca89cc804f 0x1b843aa87df01d2 0x8640e382e10c1a 0x9c05786d50da2) (w 0x184c27f87b30bc2 0x7643774027808a 0x225c23581e081d3 0x11ec255840301d2)) (q (w 0x5c012808504ee 0x184c2f98067018a 0x7c05c88451152 0x21601382b1008a) (w 0x39649a823101c9 0x2e437088570f0a 0x9c042861309fe 0x10c2013c045003e))))) (q (q (q (q (w 0x26541358435060e 0x2814098897d0466 0x1e9c2d687150136 0x1d0435587470e66) (w 0x1e84118802b0f62 0x9cc3788745126a 0x13fc01388530e66 0x7c42288a90c26)) (q (w 0xff41074027808a 0xf0a042c6f70232 0x20243db80b10966 0x2a414b82e908ea) (w 0xcdc13f8acd06e2 0x53400b8347004a 0x16d426680b9010a 0x11400f87b30bf2))) (q (q (w 0x2992042c0270712 0x1b743aa82e100ba 0x10f43b886e30daa 0x2bc370861309fe) (w 0x216022801f010a 0xd40b782790545 0x15dc2fb87550f56 0x1a8c37c86f71596)) (q (w 0x13fc3d985e10de6 0x86a04dc0450c26 0x2a63ae874d0d5e 0x10d43cb81a710d1) (w 0x13ec27985dd050e 0x10f42fb87710832 0x6e449b80350152 0x26c3d5818f03ea)))) (q (q (q (w 0x17842af8067002e 0x152c30984ff0f66 0xac41c4804509ca 0x2c643682388137) (w 0xc9c1bb89950d71 0xcd43dd8acd0dae 0x9e2074c2b105ae 0x17dc08cc2a3006a)) (q (w 0x5c50487ab0aee 0x24d411880e91266 0x1b8c36e862510ae 0xac442288a90bc2) (w 0x10f43b887b30566 0x11430984ff0dc2 0xe2400f80850136 0x6240c04085804e))) (q (q (w 0xaec00b848d08aa 0x178438a8193056e 0x1eaa04dc02b0f66 0x17842fb812d0232) (w 0x26c158855b0f66 0x1e2405f81010056 0x1d140b989350eaa 0x214c3a386f10d56)) (q (w 0x22a40138389010a 0x211428184ff0be6 0x11400f87a70c26 0x9427c86e6803f) (w 0x1d643e883530056 0x1ecc2da80b90e7e 0x542013c7a70a06 0x18141ba808586ee))))))) (q (q (q (q (q (q (w 0x12c43d987c90bc2 0x1bcc35186fd0dee 0x188417889b08137 0x17840648721004e) (w 0x103c3af87b30b6a 0x2b3401240278892 0x5c26a8347090a 0x1ecc1f684770c0a)) (q (w 0x26c01384b103f2 0x21208cc01f008a 0xedc3e486dd0d42 0xfbc37085e10c0a) (w 0x46425881f90f66 0x7c022809b004e 0x2164b48024804f 0x77422f8653034a))) (q (q (w 0x1b6c2fc8505065a 0x1ecc27283ed0ab2 0x1f2421e81f90b86 0x1d143a580570962) (w 0x9c37886ab0e82 0x9e00f80450892 0x5a02bc4590735 0x269c32f411980ce)) (q (w 0x4a098c369147a 0x197c021801500ea 0x1b9c098860d0e42 0x24d431e81010462) (w 0x1d8c20182b30eaa 0x184c27f87b30ebe 0x105435880628263 0x7e41f684b109aa)))) (q (q (q (w 0x26c3d986050262 0x18e013801f008a 0x7ec4ca832b0ae5 0x13fc45485590652) (w 0x7e447685f90c0a 0x12c43d98613108a 0x1aac3a087450e96 0x18c42987470de2)) (q (w 0x7e022801f004e 0x134c246815704b9 0x7a013c43d042a 0x9c32c406389ce) (w 0x255204dc6550c86 0x1e9c281814504ea 0x740d381348263 0xbbc075816b0296))) (q (q (w 0x1e9c281814512aa 0x9a09ac4e50a0a 0x1d7c0a6c7b30bc2 0x54622486b50eb2) (w 0x197c31e80d9016d 0x5443eb8197026a 0x18c37e80450892 0x29c403b82ec82a3)) (q (w 0xa1c23482530206 0x134c24685970a6a 0x85427d852709e6 0x13942a587b30bc2) (w 0x7d43b186b50eb2 0x100c49a87550dfa 0x184c27f875f0ec6 0x1f5c3d5805c80ef))))) (q (q (q (q (w 0x5443b1875500ee 0x1d7c3ac86b5125a 0x11430984ff00c6 0x221202ec01f07e2) (w 0xc0442588890202 0x1e44d383610462 0x11c429783c1004a 0x170c368864908de)) (q (w 0x10f41b484ff0be6 0x1a8c37b87c90c26 0x92031c4b10de6 0x1943db852f0782) (w 0x212032c6430cb2 0x77426581a50782 0x1abc23b84830a5e 0x1de0aa841903f2))) (q (q (w 0xcb40d2845f0109 0x10f43db81dd0ee2 0x2dc3b6807708ee 0x184c27f85f9026a) (w 0xa7420c84e50a0a 0x1ecc30284d50ab2 0x119c1f684b103f2 0x106414e815500ca)) (q (w 0x15642fc860509aa 0x7e425887b307da 0x174022801f00c6 0x17627386f0803f) (w 0x18e17082c111bd 0x18c37586650da1 0xfc424783690dda 0x1bbc37b86a30de6)))) (q (q (q (w 0x164428187b30b6a 0x174022801f0f4e 0x91c1b7406393ca 0x9403a84310632) (w 0xdc41ba83770ca2 0x1cd43548287091e 0x19604b87391106 0x5c03bc0270f55)) (q (w 0x1942738272810b 0x7c02289e500c6 0xc8446f86ea80c7 0x13bc2f882fb0752) (w 0xfc424783690dda 0x16d402e86fd0de6 0x11437e86f70f66 0x7d42ba4065803e))) (q (q (w 0x127452786728207 0x4be0978744826b 0x197a0a8c3c90b09 0x19b20aac74b01b6) (w 0x21cc46f8369093e 0x13bc527828b0752 0x55e3d985b5063a 0x50400b88f90b55)) (q (w 0x202448480690176 0x2240ab802506e2 0x140c3d985f90abe 0x194272854b0f4e) (w 0x11400f8063010e 0x63c096810282af 0x1d1c1b380170f56 0x1d040398715050a)))))) (q (q (q (q (q (w 0x5441d2808f0e8a 0x11427380870112 0x4d400f831d004a 0x1b6a039c0870112) (w 0x55c03986670eda 0x18c04380650112 0xacc3ca865e80e7 0x147c05d80608207)) (q (w 0x19fc0818154826b 0x19404487b300e6 0xa7a031c08700c6 0x1af423e40658102) (w 0x5450d881c80e7 0xb8432480c90226 0x5c313805d0dee 0x1bf437580b5114a))) (q (q (w 0x16443d985e10b6a 0x2fc01587a900d2 0x40e37787a70a06 0x17424783690cc9) (w 0x1bf437b86f30206 0x942d4805c8207 0x1bdc379810300bb 0x18c00f86d10dfa)) (q (w 0x16c02b4103808a 0x2b144d4803503ea 0x1c5c35280bf025a 0x1ea453885030e3a) (w 0x2a1c36a40578f4e 0x16fa089c6d90dc6 0x1a94013402d805a 0x29c450e871b0e2e)))) (q (q (q (w 0x3ec3d985e10abe 0x5463d480690892 0x1a40a8805701f5 0x18c08180450f52) (w 0x16d406486e080af 0x54636a87b30bc2 0x140c05f84450db5 0xc0408941558f4e)) (q (w 0x10343d385ad037e 0x15c0aa81510892 0x15e031801f008a 0x69422b834b0aad) (w 0xc0425c84a9094a 0x8c4121834f00de 0xb5c49f892105a6 0xdc413f847d0752))) (q (q (w 0x1ecc2da84f9004a 0x8aa0a8c7a70b4a 0x2fc01587a900d2 0x3b20aac7a70a06) (w 0x69440489a9091e 0x941c5806b06e2 0x1034033801702aa 0x1ecc2fc87a902a2)) (q (w 0x1e9c28180bf0056 0x11400f810300ae 0xf43a240ed80c6 0x3fa0a8c4e700d2) (w 0x3c042813b0d7e 0x1aac3a0802d0c62 0x1ecc2f0855f0e8a 0x1a427384490056))))) (q (q (q (q (w 0x2fc0a8802500d6 0x3e3d487a70a06 0x1eac4d481f50a99 0x1d1c3a08067002e) (w 0x2163d4802500d6 0x2a40f184190bed 0x2a63d5818f03ea 0x54400784e70109)) (q (w 0x1ea428180bf01da 0x40c00f80450f4e 0x902007c05700c6 0x1b8449a840111fa) (w 0x13fc15f8231047e 0x140c05f802b0c26 0x2163d480690f4e 0x108a076c423002d))) (q (q (w 0xfa4434413b80d2 0x1eac50486dd03ea 0x7c042813b002e 0x3c3d480570206) (w 0x16aa02bc063008a 0x4ee012808586e2 0x114007801f00ae 0x1672007c00f070e)) (q (w 0xff202bc31307e6 0x1cfc3d0803d0a52 0x40c3af87a900d2 0x546007804500c6) (w 0x1ac2d4802d043d 0x5440aac0250cbe 0x1e8435a8759003e 0x1ecc2af81030e7e)))) (q (q (q (w 0x114007875f0f52 0x3e00786e700c6 0x3ea081c31d0ba9 0x54603480b912c6) (w 0x1740abc31d02bd 0x1ea428180bf02a2 0x1bcc37e86f70f4e 0x7c0078063008a)) (q (w 0x1ea4034810280bb 0x11d4404848e82a3 0x5ae3d985f90df6 0x8dc21d89451095) (w 0x28943a286ab006e 0x5ac27380b90e2a 0x140c05f861309fe 0x544012806b0f4e))) (q (q (w 0x2f41a7416b8f52 0xe0c1808359066a 0x224c16b825f0462 0x2e414282490ef2) (w 0x9401587a70b4a 0x19c0548016817b 0x94035816b017a 0x140c2a580bf02a2)) (q (w 0x1e9c27287a90bc2 0x87432f40a98f66 0xb3408180250b52 0x1d7c3ac80b90e42) (w 0x55c0aa40bd80d2 0x157c28180bf017a 0x1ad43d987a70f52 0x174054875f0eb2)))))))) (q (q (q (q (q (q (q (w 0x3c031801f008a 0xb41a086da80bb 0x1ac36e86a10b52 0x98401286470dc2) (w 0x157c00f800f0da2 0x1e9c28180bf0f66 0x18c022805d0f52 0x1760eb847c801f)) (q (w 0x13e2031c185002d 0x2f605f80a98056 0x18a059c3f30165 0x16d40598273016a) (w 0x1bbc3d980950122 0x24615886f30d46 0x19440a8c0db04e5 0x1cd43d985b50166))) (q (q (w 0x25c049808f0d52 0x1992048c3db0122 0x15dc03141558f46 0x1bbc0aa82730152) (w 0x24423686f30d46 0xf4c02f40918172 0xfb42728477032a 0x7e404b80930e6a)) (q (w 0x3ea02fc4490122 0x2463d48a7100d2 0x242020c041002d 0x24600f800f00be) (w 0x1bac3d385030179 0x17c04883b100be 0x1b202fc01f001e 0x1824350805b003a)))) (q (q (q (w 0x2fc36881f90aae 0x1e9c28188830f52 0x17e007834500be 0x8dc2a9843d0811) (w 0x17e42f086f30dee 0x13fc3d385a50f66 0x772048c0250c26 0xfb439a82d905ee)) (q (w 0x7e404b8093011e 0x7c22480ef0122 0x141430984ff004a 0x3c022805f09ca) (w 0x6142a280168123 0x14ba054c6a30de6 0x2f635186f30346 0x5ae0ca82010fad))) (q (q (w 0x5a05ec6ef017a 0x6240a9816d82e2 0x19440b8c15107da 0x2f404b86a90e6a) (w 0x2e41ed809108da 0x3c00f805f004a 0x2f653880628123 0x1bbc2e2816b0151)) (q (w 0x140c05f87b30b6a 0x943d4806b0f4e 0x3c02f80910762 0x18240358a5a8123) (w 0x220c36e87a90aae 0x24436881f901e2 0x133400f805f004a 0x65429c405f801e))))) (q (q (q (q (w 0x2d423384d30b92 0x1be437b86f30562 0x1bbc04a87b30bc2 0x134c0cb8ac68123) (w 0x11b40aa827308ce 0x1bdc05c83db0122 0x1ecc2f086f90dde 0xe641d980568123)) (q (w 0xdc13883e704d6 0x1e9c28180bf0b5a 0x15c01e86ea80af 0x2443d480bf00d2) (w 0x1bbc37c87a70a06 0x3c02286a30dee 0xf61a2801f00be 0x1e447c858d002d))) (q (q (w 0x1aa439a83ed0ca2 0x2a8c04b8093011e 0xf6007803d03f2 0x19a202bc4f107b5) (w 0x246324872f01b6 0x1bac23385f70231 0x1be42e280570122 0x17842da86f70dde)) (q (w 0x2cc0a840578f66 0x23c04983db0b6a 0x1ecc32887350d52 0x5c42364091812e) (w 0x1aa439a86510122 0x2a8c05c83db012e 0xf4012805703f2 0x17c007801f008a)))) (q (q (q (w 0x6b202bc6d1007b 0x3c37180571106 0x30201ec03d00be 0x118403380170316) (w 0x8c411a86eb11ce 0xe8c180834f146e 0x24241d482d70176 0x1bc437680fd159a)) (q (w 0x139437b86a30de6 0x1ecc3d385a50b6a 0x27a02bc025010e 0x1641d284350a2a) (w 0x4d4030826d0046 0x1ecc302855f0712 0x210c280405f810e 0xa141d283cb0123))) (q (q (w 0x15c02f86eb005e 0x13340438065004a 0x1bcc00f803d001e 0xbe02286f70d46) (w 0x15e0ab896307f9 0x1bac02fc0370165 0x25e35186f300ba 0x1bac1248383026d)) (q (w 0x16d404b86f1017a 0x94035802b0f66 0x1e9c28180bf00ae 0x13da04bc7a90172) (w 0xd423f84350316 0x17c03386ea813f 0x16e202fc6a30de6 0x10f4269889500a2)))))) (q (q (q (q (q (w 0x5c02f86f108ce 0x1ac04b86f9013e 0x2fc02b80250c92 0x1784281802f0f52) (w 0x3c3d987a70b6a 0x1bcc05c803d003e 0xbe02286f70d46 0xb1c148802304f9)) (q (w 0x21c0324051854a 0x18400d874480af 0x6e30984ff01de 0x14c40a584771441) (w 0x429d854f0356 0x13fc1f680ef079a 0x7e427285050c26 0x54c063801680bf))) (q (q (w 0x19638a87170d4a 0xa1c26c405f80be 0xe9435587410752 0x112402f828500ba) (w 0x24c04381f90712 0x18142da855f011e 0x125407d40978f66 0x1a4000854f0356)) (q (w 0x184c27f80ef0036 0x6032805f03f2 0x1d04016809f0969 0x1ebc1a883710d56) (w 0x1e9c2d287b30abe 0x20240a080168037 0x5a016c37100ce 0xb43a0814106ce)))) (q (q (q (w 0x4158801b0176 0x10342b285870602 0x24c0438389012e 0x17e42af8025011e) (w 0x152c3d385030f66 0x6266805709ca 0x13fc0778061025d 0x106426a401b8c26)) (q (w 0x14740ee402d8836 0x6e27285050036 0x18442d83cb00a5 0x13fc07783890172) (w 0x52407f40538c26 0xa1c08381af09e6 0x14c03481cf0396 0x3bc16c80170036))) (q (q (w 0x13fc1f680890712 0xfc442288a90c26 0x7e43d98605005a 0x135c14e84408037) (w 0x9541b684c709aa 0x161c180835506a2 0xac1ae840d0aca 0x16941c484cd0f5e)) (q (w 0x1ecc302802d0f4e 0x2ec0a0816c80a7 0xb400d857f00a6 0x140c2a5800107e2) (w 0x13940c4855f0c0a 0x941f687b30f4e 0x114043808900ae 0xbc0fc803d003e))))) (q (q (q (q (w 0xb42a64001801e 0x1824302805b0296 0xfb43d987a90aae 0x7c017800103f2) (w 0x6e3688001801e 0xc0423c8253069d 0xea405d83a307f2 0x208c13f8acd1212)) (q (w 0x199c350876d0db6 0x16d404380890126 0xb43d385a50a06 0x98401287b30c0a) (w 0xf4000801b03f2 0x296a000c01f001e 0x155c30487a900b6 0x1ecc302802d0002))) (q (q (w 0x3c00d81f907da 0x12c27c4001803e 0x1f4460806e801f 0x152c0bb80c08037) (w 0x5c0c4851a803f 0xbe35b82d4805b 0x7f201ec8230b55 0x8c286404586ee)) (q (w 0x6a011c037017e 0x1bc11f807d06be 0xde29086d48037 0x1fdc439827f0ad9) (w 0xb5c01d40538f4e 0x15e5248acc8077 0x216202dca4912a1 0x113202fc3730ad6)))) (q (q (q (w 0x275c15140619492 0x184c2f9849b0602 0x19e083801680cb 0x5a044c13f002d) (w 0x45c00b404b8096 0x24e0bf8016811f 0x5a04bc187002d 0x5ec00b40a9822a)) (q (w 0x2d60bc80168167 0x5a05dc10b002d 0x66400b40bd8336 0x31e45380168183) (w 0x5a077c549002d 0x179c00b40f18f6a 0x136026801681fb 0x5a083c6cb002d))) (q (q (w 0x294c00b41098212 0x45630b80168217 0x5a08bc323002d 0x169c00b412f9022) (w 0x4fe4068016826b 0x5a0a0c983002d 0x79c00b4149838a 0x54e0b0801682a3)) (q (w 0x1daa0aac837002d 0x219400b415782d2 0x5ae386801682c3 0x5a0b8ca39002d) (w 0x276400b41738a26 0x5a60b4841282ef 0x5a017c02f002d 0x174012400f801e))))))) (q (q (q (q (q (q (w 0x8c42cf8ab4802f 0x1de444985b504be 0x1761b8828500ba 0x51a0bcc101012d) (w 0x6743484147849a 0x1c74064875c82f7 0x1ecc2f085b50e8e 0x12144d684e28193)) (q (w 0x741f382c30752 0xc3c25784d10042 0x16b42c8849b092e 0x297430985f30f4e) (w 0x9c4227846b08ca 0x1a9200ec8451152 0x8607586a914ba 0x1d8a075c0eb0369))) (q (q (w 0x9c3eb417f88ee 0x1ecc0b685e10312 0x1a1434b86810d26 0x13400c416d8002) (w 0x1124266816d0303 0x5ee0bd868682db 0x1b6c37383f70db1 0x8940bd804d0da2)) (q (w 0x5b6207800102da 0x5ee00081190d09 0x189411880e9020d 0x215c159843d0852) (w 0x1b7436d86e10dc6 0x22a430984ff0f66 0x4640b6817b108a 0x13342d440e982da)))) (q (q (q (w 0x1a4400784e9004a 0x434286970d26 0x148a074c18101d2 0x4342864100ea) (w 0x1ec291410781d2 0x3a607481070032 0x5143eb814b0261 0x1b74368844903ee)) (q (w 0x19bc074876d0cce 0x19ba074c0e900c6 0x3a408c81078002 0x4660a687aa81d3) (w 0x1b74370813188ee 0x112407486d10d42 0x1a4c0988696828b 0x4c600086870d02))) (q (q (w 0x1d140a5c47700ed 0x1ecc2f086f10e82 0x536272854b01d6 0x534274805d0049) (w 0x514098807b04ce 0x55a02ec0e90892 0x2b406780cd0136 0x27427484cd00ba)) (q (w 0x4c403d87b30bc2 0x1760a280e90892 0x17427380d10121 0x51407484490262) (w 0x112407481310092 0x1b6c159869e8093 0x7dc323866701aa 0x1b4434287ab0f66))))) (q (q (q (q (w 0x1f0202ec0e90002 0x198406d869101b2 0x63c3ee86c50c82 0x3a400086870d2e) (w 0x1be40a5875c8123 0x3ac3d985e10ea2 0x18fa04dc4e50a96 0x354324818f0d8a)) (q (w 0x21243f440cf81a2 0x36609689a9034a 0x1922067c0cf0de1 0x1ecc06782b30246) (w 0x26c272854b01b2 0x1ec04e808700f6 0x17402480e90122 0x24606a86488093))) (q (q (w 0x1b0453282990f2d 0x17742028497098a 0x178c27d81d50b8e 0x157c2f0854b0be6) (w 0x1ecc272861303ea 0x1404dc18f0f56 0x12421280e90892 0x434986810d0e)) (q (w 0x1eac2a58582813b 0x1f02067c18f09ca 0x36615682d70442 0x1a4c3408425019d) (w 0x1a1c04e8699025a 0x276000804901d2 0x1b74350809b0da1 0x49c14b826e8263)))) (q (q (q (w 0x33c02282ad00a6 0x109409881690db2 0x1b7435086d10892 0x14e02486db01d2) (w 0x1eec32482eb0245 0x27402483790de2 0x2024075809a8247 0x1ecc27285f90a96)) (q (w 0x1094074845b0892 0x1aac04d41278092 0x109407481270e82 0x49e09184490092) (w 0x49c024840b1275 0x2444373405380a6 0x1d1c09680ce824f 0x1eea098c7410d56))) (q (q (w 0x12422d809d0076 0x109407481230262 0x13da01dc0530092 0x1bbc0c78543097e) (w 0x14e35186f30dfa 0x11dc35a87590135 0x644003802500a6 0x139c224842501d2)) (q (w 0x1e02e80490076 0x3a4003816901cd 0x33a003c03b0092 0x5fc23b812d0eb2) (w 0x13942a5809101d6 0x139c003842501d2 0x1e04e803b0092 0x1a4402b83fd0049)))))) (q (q (q (q (q (w 0xee00380010d0a 0x4348824b0d15 0x143a01dc0070076 0x12601d87b30566) (w 0x1b62029c03b009a 0xea02bc6e7150a 0x34c329405d8032 0x272c048c72d0c62)) (q (w 0x1ecc2f087150db6 0x14e02980070076 0x11d44448755004d 0x44180836506d2) (w 0x17cc27f87ab0baa 0x2e455d81a50c26 0x63c3d985e1045a 0x404272854b01d6))) (q (q (w 0x1c4e5807f039e 0x176029803b00ba 0x26e56683330c99 0x174012803b000e) (w 0x155202ec0530496 0x1fc04ec02b031e 0x1bc401f87aa8173 0xfe01d805300ba)) (q (w 0x2ba02ec60d0c99 0x1fc08140af800e 0x3341b4805c819f 0x1f9c49480ad06ca) (w 0x1fc00384e50172 0x2bc06780530076 0xfe029803b007e 0x26a02ec43d02b5)))) (q (q (q (w 0x9400380530496 0xea01fc03b007e 0xfe01f80491396 0x1c5430a885f0121) (w 0x12601d803f000e 0x12403d89c90db5 0xee01d803f0db6 0x1c31586711519)) (q (w 0x1260b381c8807f 0x1902029c0010d2d 0x217c16f861f01be 0x43458615087a) (w 0x14e02980070076 0x1fe029804d020d 0x24601d80d700a5 0x5d204dc4270579))) (q (q (w 0xb7c0198aaf084e 0x1c37586f70c4e 0x5d404d8846800f 0x187401f8033155e) (w 0xec00381f701a2 0x55c0c7885f00a6 0x24430a85470b1e 0x297c493400780fe)) (q (w 0x1a1c01d87b30abe 0x600380010d0a 0x1c06884e7021d 0x601d80010032) (w 0xa9a003c07501f5 0xce3af87631236 0x201dc823024d 0x1324306403f83a6))))) (q (q (q (q (w 0x178436a86db120a 0x118c23282850f66 0x4044840f0662 0x3d420e801680a7) (w 0x16d422484cd0db6 0x54200bc7b30bc2 0x7ac0f881f3133e 0x1b8203fc0010112)) (q (w 0x5e2748053002e 0x224142804b005d 0x2f4154402f8002 0x1fc2f082f90916) (w 0xa1400081890f66 0x118c09f84650126 0x103c198816702e2 0x14e00080170112))) (q (q (w 0x5ac0d984df09d1 0x22400b805309b6 0x267c04940178002 0x4d4004805383e6) (w 0x1fe00080890306 0xf6417d801b0c8d 0x3fc0c481548123 0x4e40f982070fae)) (q (w 0xea413f409b8002 0x7b4012867b09c6 0x3e4048809b0002 0x43d985b507b2) (w 0x54c0a386468123 0xacc29585608137 0x1a8437086e300d6 0x9434280bf0f52)))) (q (q (q (w 0x1ecc04880870136 0x139429281250562 0x1282048c6db002e 0x26841ea8a4f0fea) (w 0x4052820d1532 0x29940058aa08137 0x1b5430682e106d2 0x1f1421e87550202)) (q (w 0x2b04012400b8c2a 0x18543e2800b0daa 0x24406486db0dc2 0x5e2005c017099a) (w 0x1b8c31287550ae2 0x1ecc36d82b30dc2 0x281a048c6150f8a 0x1143f083bd0d42))) (q (q (w 0x237c0e382e10f66 0x24405b86db0daa 0x17842da800b0536 0x13a400080170f66) (w 0x2b635980008017 0x1d7a057c19f0d39 0x6c400040b98806 0x2260448000819b)) (q (w 0x2052c0a50001 0x7a400040a7814e 0x2860508000819f 0x2068c1eb0001) (w 0x7b400040d783de 0x3d6106800081d3 0x207cc1f10001 0x4e400040fb8366))))))))) (q (q (q (q (q (q (q (q (w 0x41e0f280008207 0x2087c61b0001 0x3c400041238d06 0x49e0ae800081e3) (w 0x2096c88f0001 0xbe400041318536 0x4fe10480008273 0x20a2c78f0001)) (q (w 0x193c00041478c76 0x45e08b80008297 0x20a6c6790001 0xcbc0004135826a) (w 0x54e3c0800082a3 0x20aac3310001 0x52400041418282 0x55e40580008293))) (q (q (w 0x20adc69b0001 0xc000415d8e4e 0x5a612b80008007 0x20b5c03f04b5) (w 0x60c000413d827a 0x4ce01f81328003 0x3fa00ec03f0039 0xfe0b48127018e)) (q (w 0xf431984dd09dd 0x10b401e40c7899a 0x133420680c7019e 0xf600b800b0db6) (w 0x31e37382ff0ccd 0x58201ec03d09d1 0x2343174127817a 0x21436d408d8ba6)))) (q (q (q (w 0x1034266808d004a 0xb22042c00b002e 0x12c01f408d863a 0x1b6c06380a502c3) (w 0x1ecc2da808d004a 0xf40058017081a 0x2c0d0403d810a 0x3c001400b807a)) (q (w 0x59c3038336801f 0x1ea425d8060807b 0x111c0e8806900ea 0x59c01e8087019e) (w 0x33c032403d821e 0x2b043928447034a 0x1d1c3a2812510a6 0x194a030c6150f8a))) (q (q (w 0x1c5403080fb01fa 0x2c00b800f007a 0x59c4918096802f 0x1d7a005c00b002e) (w 0x55200bc4b1147e 0xf6207813509c2 0x1860258acf02e5 0x27d2042c00b007a)) (q (w 0x940de8a9506d2 0x7cc074824d036e 0x1e9c2d286470fae 0x2d43d882310312) (w 0x244005803d010a 0x17f4477403d807a 0x198c48e80858022 0x246005803d0b2a))))) (q (q (q (q (w 0x1b6c36a82e10fc1 0xf43d980910312 0x67c373403d89d2 0x119c37340918dc2) (w 0x31e371812b016b 0x1b6433381230a31 0x3d434286a10dba 0x49c31240f583e6)) (q (w 0x1ecc07a81170566 0x13a436d803d0016 0x3d60e38716807b 0x2fa02bc6bd00ad) (w 0x1a14370885701ca 0x18543e284e50a4a 0xf40058089010e 0x1a4076813a81cb))) (q (q (w 0x21c26686850f52 0x39627480e5007a 0x3bc08a80b3159d 0xb4c16b82a08167) (w 0x62408a804b0022 0x2c05980e50282 0x297436a401181ca 0x133406486e10db2)) (q (w 0x175c0928089018e 0x2ce008800b0c2a 0x940158085012d 0x13942928a89017e) (w 0x21c34287a70b5a 0x4420780f10166 0x732042c00b007a 0x1ecc2f085b50892)))) (q (q (q (w 0x2ce00884e9099a 0x16a41ba88611161 0x1b840ff86d90226 0x1e9c2d684cd0f52) (w 0x1143d985e101ea 0x2cc04280110d0a 0x15c005803d010e 0x1c4a008c0110016)) (q (w 0x4436d403d8e46 0x15e15582648023 0x8c042c26b0265 0x222c02a40238806) (w 0x12f4201808480ab 0x18542eb875f0ec6 0x216272852501ee 0x3c4059c00f0021))) (q (q (w 0x44087800b081e 0xda40d28210818f 0x100c21e8081088e 0x1c4c39c87230c1a) (w 0x184c2f986150f8a 0x3b6040823a81cb 0x1c44078c37109d9 0x3f4138802281fb)) (q (w 0x8449a823101da 0x164427285250806 0x18542eb87c50f4e 0x863d985e101ea) (w 0x237c170837100bd 0x8438d847504e2 0x1e9c2c885b5008a 0x3943d985e101ea)))))) (q (q (q (q (q (w 0x1a340d284468043 0x1a2c4278ac1003a 0x32407280210d2e 0x7630a87c5099a) (w 0x8438e892b11bd 0x1ecc2da801d00b6 0x2cc06380110016 0x9ac07b8132803b)) (q (w 0x1d1c4298a050e2a 0x175c00e86910e66 0x2cc27286150a4a 0x57200ec00b018e) (w 0x103400e80fb088e 0x2e008800b018e 0x13400540118032 0x58c077400b8022))) (q (q (w 0x114c2b08ad88023 0x139c30a85d70dc6 0x2b4117812504da 0x76005802f0096) (w 0x69403288890171 0x1b8c06e81f301d2 0xc0427386130be6 0x2b409280890512)) (q (w 0x1ba00ec00b003a 0xe8a010c1370b66 0x82011c3c50636 0x2c01183910096) (w 0x13bc023891e805f 0x129a023c00b063a 0x8c074805b8382 0x2c03f84e7081a)))) (q (q (q (w 0x130c4cb4023803a 0x9b449683a50752 0x215405a84530912 0x18142d285d70dc6) (w 0x1ecc3d386150bc2 0x33407f81090312 0x49414483010046 0x9403f84e70206)) (q (w 0x2c00e802f008e 0x178440d86e08047 0x8c02fc0410f66 0xfa011c01d005e) (w 0x74017802300be 0x8e273800a803b 0xbe34b80af0d31 0x1ce439f819f0e75))) (q (q (w 0x17e04886e2807f 0x36c333883d0dcd 0x1be0c480658c8e 0xda03fc1450e79) (w 0x85a01bc6d90eda 0x1db433386e70406 0x2c03780608123 0x186044801d0046)) (q (w 0x49436c807f0dcd 0x2240118061051a 0x21742e44061803a 0x1a6434e868b0d1e) (w 0x4004809280df 0x1db40dd400180c2 0x3e400584e70002 0x1b52000c06101ae))))) (q (q (q (q (w 0x1b8c33386e70616 0x58400586d90eda 0x139c34287a70b5a 0x18400e800b0002) (w 0x2c273805e8003 0x592004c089024a 0x7620780ef0046 0x40437087550dc5)) (q (w 0x140c05f802b012e 0x17e30a87c50f4e 0x17c34b843d1551 0x3bc0c487b30bc2) (w 0x4004801d010e 0x12c45e40098046 0x76044800b022a 0x8202fc76d0155))) (q (q (w 0x10341c8804b0bbe 0x4004801d019e 0x17c00540098016 0x192004c0010012) (w 0x2c077818909ce 0x2a0c56140098012 0x1a145418a10803b 0x24043801c8043)) (q (w 0x6342800b0002 0x3fa004c05b01a1 0x1a2a00ec103024e 0x2a025c697099e) (w 0x2a000c0010106 0x202dc00100c6 0x5c24c400f801e 0x111c18081a50936)))) (q (q (q (w 0x17cc00584e70512 0x5e00080470c26 0x43a003c0070a7d 0x3c00b8001066e) (w 0xff4000401780b6 0x1260248000808f 0xb1202fc0c30c59 0x1d22018c03105ca)) (q (w 0x12c042865b08ce 0x16c206800102ba 0x1540248139121e 0x8c023815d007e) (w 0x3c20681250206 0xfe00b800100b6 0x4fc1da80330e61 0x7cc0a6810100ce))) (q (q (w 0x30409c403381ae 0x1040be4047817a 0xc402f80470066 0xf407c81a50d2a) (w 0x17cc01180070096 0x53430a86130f8a 0x2c1f88017007e 0x1e000805b001e)) (q (w 0x59c3d4806903a1 0xbc00380cf010e 0x16c00081250046 0x1ea2005c001021e) (w 0x21fc361400f8b36 0x21c0b3800e802f 0x1240d28017000e 0x1e000805b0046))))))) (q (q (q (q (q (q (w 0x1c07d85df0011 0x16c20680010046 0x13400040078016 0x1e2998001800e) (w 0x7cc3eb802d0841 0x2004c00101d2 0x2e04484110676 0xc34128811b0415)) (q (w 0x139c01b806e801f 0x128c144800f0b2a 0x45c299833b003a 0x224083800b019a) (w 0x2e0048001024a 0x4406b400f815a 0x14c06b40118016 0x4407f80bb002f))) (q (q (w 0x40078009019a 0xac00940098016 0x1ea42818069017e 0x94409086850f4e) (w 0x24043808f025e 0x1c27385950002 0x2c01084e88017 0x1c3d38503010e)) (q (w 0x22400b40078012 0x1c054810b0822 0x5240e740098002 0x1c05481770012) (w 0x1c05481470002 0x1eac000c1810002 0x6dc074400783e6 0x13340134007800e)))) (q (q (q (w 0x1162004c6dd0d42 0x49413687e904d6 0x1b9c0b4897f0402 0xd743c886d90012) (w 0xac01a86a711d2 0x1b8434287ab0aee 0x103c22486a10dba 0x151c3d985e1000e)) (q (w 0xa8a003c0010c2a 0x5bc11882d7059e 0x1f143aa89350fba 0x1a9c004c02b0c2a) (w 0x215c3718577031e 0x1a8436e86e10d0a 0x1a9a003c001000e 0x2e000802b06ba))) (q (q (w 0x1b6c36c83a712fd 0x23a404882250f22 0x15dc0c7802b0d4e 0x1a8436e86850dce) (w 0x1e9c3d985ad0abe 0x1c043840f0002 0x13342248118801f 0x437086dd0d42)) (q (w 0x63c004400f801e 0x1b5437186e110ae 0x1c04380bf14e2 0x3c00084e50a4a) (w 0x1a842bb40078d0a 0x1a14004c0010dba 0x84c3dc83bc801f 0xab413f82e901e2))))) (q (q (q (q (w 0x133432380df0db6 0x1eac0c786dd0d42 0x1a9c00440118002 0x42004c6850002) (w 0xac47487a70fee 0x241ca8025001e 0x1c00081a90d0a 0x2c0528666801f)) (q (w 0x1a843428577135e 0x427285690dba 0xdac2be83928023 0xc2412c82e71076) (w 0x1b6454283af1222 0xac436e86850022 0xe5401287a70b5a 0x1b9c0d480070012))) (q (q (w 0x199a008c449001e 0x1b6c009c76d135e 0x427285690022 0x9fa008c00f0dce) (w 0x13f43d582e909d6 0x1ecc2f087a70fee 0x9436e86a10db6 0x1b8c37381a9072a)) (q (w 0x13942b480110026 0x2400786e70002 0x28cc3264007800e 0x3e04d81308013) (w 0xe427282690671 0x260c780090023 0x42009c0070002 0x28cc3204017831e)))) (q (q (q (w 0x1c6a009c0070026 0x44075822d004e 0x1eac0c7854b0bc2 0x112400084e50f66) (w 0x762668013000e 0x8602c809500d9 0x3b409e810d02a1 0x4449486070c16)) (q (w 0x7400087ab031e 0x8b41814011800e 0x8e3d985e1031e 0x11bc23883c10a5d) (w 0x1c4445a85f70f6e 0x8c38d87170e42 0x152c2f085f901d6 0x4400e84e50f66))) (q (q (w 0x1a5a008c0130002 0x40c780130fba 0x273c00ec0111492 0xfac33040238022) (w 0x1a44011869d107a 0x4008818f003a 0x7600f85c08023 0x1d400a833f0851)) (q (w 0x70c2018755087a 0x15dc38d864d0056 0x13fc07a80eb0606 0x184c0c9854b0bc2) (w 0x2406484e50f66 0x13340088001000e 0x11427586108013 0x1c5445a871d0f56)))))) (q (q (q (q (q (w 0x5c38b86a50e42 0x240088001000e 0x13c534862a8013 0x1c00b87170d4a) (w 0x1552004c0090002 0x1f7434682b700f2 0x13fc32087c3126a 0x1a5c20184e50c26)) (q (w 0x1a2c34c818f0026 0x1c00080110012 0x16411b80508013 0x105c20c86c08023) (w 0x178403b87448027 0xd0c11240158f66 0x1994062831704c6 0x5e207800302be))) (q (q (w 0x2042bb802b0455 0xc33283691012 0x152c07587b30bf2 0x1c004800109ca) (w 0x64406c86908047 0xc00080230012 0x2400b80070012 0x24ec0044017800e)) (q (w 0xb600380170822 0x1fa421f81290161 0x73a017c42b085e 0xd140178101136a) (w 0xac400186930d02 0x13fc272854b109e 0x1a6401686970c26 0x240008023002e)))) (q (q (q (w 0x237c1ce4007800e 0x1e9c3fb87ab0c16 0x2740654009902a 0x400bc4e500f6) (w 0x92c36d4023800e 0xab436d402d8daa 0x34c1758624805f 0x401786470db6)) (q (w 0x8e011802f800e 0x12ec06982a90559 0x28c00a403180ae 0x4c4e580310e4a) (w 0x152c2f084cd01d6 0x13943d980090b5a 0x21c00081530f4e 0x8c05380a1005e))) (q (q (w 0x3140014009800e 0xbc01180a70012 0x262738003800e 0x400380170c8d) (w 0x4e001800701aa 0x63c05b883d0cbd 0x4c00080090142 0x1c00180d5000e)) (q (w 0xa02003c10f0007 0x43c32340098006 0x93c1eb40138006 0x102c0a5815701fe) (w 0x102c11240158006 0x8e00183c6802f 0x38a017c0030c5d 0x266408f82fd01c2))))) (q (q (q (q (w 0x3fc15c81110cfa 0x55c47d814b0052 0x13a400780030816 0x1f41e88946801f) (w 0x4c001831d005e 0x63c35e858a8053 0x1b6c36a86e10d4e 0x13a40078029004a)) (q (w 0x159c4d7400f8002 0x2c0a74029877e 0x63c0148667014a 0x1a8436e86db0dce) (w 0xa1449082d70002 0x172005c685001e 0x1b6c37086c905ae 0x8c00580151242))) (q (q (w 0x1c000800f050a 0x1af41ee816a8017 0x1b5436c86a71046 0x435086dd0db6) (w 0x133400180050016 0xb2002c009002a 0x260018001069a 0x2436d803b0db1)) (q (w 0x1b82002c00b000a 0x112435086dd0232 0x1626680050002 0x1eac17389670865) (w 0x2444542837706ea 0x1b7436d86d90dce 0x2c00280010d42 0x139c002c003021e)))) (q (q (q (w 0x2494079895c8013 0x1fb44408101024a 0x1a9c333818f0406 0x102c00b86e70eda) (w 0x2400280030002 0x3e18d89568017 0x56009800306fd 0x8143c685930021)) (q (w 0x80c06f86250286 0x1b8435386d50cce 0x1a8436e86e70eda 0x461c480130002) (w 0x4400781371401 0x240058015004a 0x2600284490006 0x50c3c685ed004d))) (q (q (w 0x4c26680df0c4a 0x1b8436e86a10892 0x1db4333808b0002 0x1940c683408017) (w 0x2407386d90016 0x1400980030002 0x261018098800b 0xc08780050d09)) (q (w 0x1a9c00e8072800b 0x412005c18f0dba 0x9400582ad009e 0x1a84000800304c2) (w 0x32005c6db0dba 0x2a4a006c0130086 0x168c01580350a0e 0x9441186130aee)))))))) (q (q (q (q (w 0xba41738625001a 0xab416b86bd05d6 0x1b7436d800b0db2 0x123a005c0010d42) (w 0x1b6c13086e11046 0x2c00184cd0dba 0xd3c11a8460801b 0x4b400f83010316)) (q (w 0x1ac1d48667013e 0x1394439890d0b4a 0x1b8441187a7023a 0x1a8436e86db0dce) (w 0xc006808d004a 0x2c0028001081a 0x2fc01087ae801b 0x15ca007c6a10d4e))) (q (q (w 0x16ac2fb837508d6 0x3c00d828f008a 0x4c00183450ba6 0x1b7435084cd081a) (w 0x178437086d90dc6 0x92007c0010f66 0x1e9c281800f0b52 0x133436e86db0dc2)) (q (w 0x3400580050006 0xddc0ac823c800b 0x1b6402789110c4a 0x1a8436e86db0dce) (w 0x400680050f66 0x1600386850026 0x13c1a0400b89ce 0x400986a10dba)))) (q (q (w 0x243eb400d800a 0x1a7406f861f031a 0x4c000800b001a 0x64000c007000a) (w 0x14038815a800b 0x980030002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h80 h95 h96 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u32 Z1515 32),Z2488,Z3866⟩,⟨(R u67 Z558 67),Z1881,(R u56 Z2871 56),Z3961⟩,⟨Z917,Z2064,Z3335,Z4081⟩,⟨(R Z1178 u119 119),Z2258,Z3661,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨Z647,(R u98 Z1932 98),Z2948,(R Z3983 u27 27)⟩,⟨(R u82 Z1012 82),(R (R Z2114 u73 73) u97 97),Z3464,Z4113⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2324 u111 111),Z3718,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z332 67),Z1778,(R u60 Z2655 60),(R Z3919 u12 12)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1979 u55 55),(R Z3017 u124 124),Z4024⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2160 98),Z3536,Z4133⟩,⟨(R u82 Z1332 82),Z2351,Z3764,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3940⟩,⟨(R (R u80 Z826 80) u96 96),(R u56 Z2019 56),(R u128 Z3218 128),(R Z4044 u27 27)⟩,⟨(R u82 Z1109 82),(R (R Z2219 u111 111) u123 123),Z3615,Z4159⟩,⟨(R (R Z1471 u31 31) u61 61),(R u63 Z2390 63),Z3826,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1534,Z2513,Z3875⟩,⟨Z621,(R (R Z1901 u69 69) u97 97),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3967⟩,⟨(R u67 Z949 67),Z2076,Z3384,Z4091⟩,⟨Z1182,Z2276,Z3670,Z1182⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1942 98),(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨Z1027,(R u34 Z2119 34),Z3489,Z4117⟩,⟨(R (R Z1256 u26 26) u27 27),Z2329,Z3735,(R (R Z1256 u26 26) u27 27)⟩⟩,⟨⟨(R u67 Z344 67),(R u67 Z1782 67),Z2700,(R Z3924 u12 12)⟩,⟨Z761,Z1985,(R u60 (R u28 Z3091 28) 60),Z4028⟩,⟨Z1076,Z2174,Z3542,Z4138⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2358,Z3784,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u98 Z1841 98),(R u56 Z2756 56),Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R u56 Z2028 56),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z4051⟩,⟨Z1129,Z2223,Z3619,Z1129⟩,⟨Z1490,(R u63 Z2398 63),Z3830,Z1490⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1546,(R (R Z2539 u81 81) u97 97),Z3882⟩,⟨Z631,(R u34 Z1906 34),Z2922,Z3972⟩,⟨(R u67 Z953 67),Z2086,Z3424,Z4103⟩,⟨(R u56 Z1192 56),Z2287,Z3686,(R u56 Z1192 56)⟩⟩,⟨⟨Z309,Z1746,Z2636,Z3909⟩,⟨Z671,Z1958,(R u60 Z2966 60),Z4007⟩,⟨Z1043,(R u34 Z2134 34),Z3496,Z4123⟩,⟨Z1268,Z2333,Z3749,Z1268⟩⟩,⟨⟨Z363,(R u67 Z1792 67),(R (R Z2722 u55 55) u61 61),(R Z3930 u12 12)⟩,⟨(R u80 Z807 80),(R (R Z2008 u111 111) u119 119),Z3197,(R Z4034 u27 27)⟩,⟨(R u18 Z1087 18),(R Z2193 u59 59),Z3560,Z4143⟩,⟨(R (R Z1393 u95 95) u123 123),Z2363,Z3791,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z544,Z1866,(R u56 Z2768 56),Z3951⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z2041,Z3321,Z4056⟩,⟨(R (R Z1151 u31 31) u55 55),(R u60 Z2229 60),Z3635,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2435,Z3835,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z637,(R u34 Z1917 34),(R (R Z2935 u59 59) u61 61),Z3976⟩,⟨(R u67 Z963 67),Z2093,Z3456,Z4107⟩,⟨Z1211,(R Z2302 u61 61),Z3697,Z1211⟩⟩,⟨⟨Z320,(R Z1768 u3 3),(R (R Z2646 u119 119) u123 123),Z3913⟩,⟨Z724,Z1969,Z2997,Z4018⟩,⟨Z1051,(R u98 Z2151 98),Z3517,Z4127⟩,⟨(R (R Z1286 u73 73) u81 81),Z2342,Z3760,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1810 34),Z2736,(R Z3934 u12 12)⟩,⟨(R u80 Z814 80),Z2013,(R (R Z3201 u61 61) u64 64),(R Z4040 u27 27)⟩,⟨(R u18 Z1095 18),Z2200,Z3596,Z4151⟩,⟨Z1455,Z2369,Z3810,Z1455⟩⟩,⟨⟨Z548,Z1874,Z2789,Z3955⟩,⟨(R u82 Z910 82),Z2052,Z3327,Z4060⟩,⟨Z1158,Z2250,Z3642,Z1158⟩,⟨(R u32 Z1504 32),(R (R Z2460 u16 16) u64 64),Z3858,(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u32 Z1516 32),Z2499,Z3868⟩,⟨(R u80 Z609 80),Z1886,(R u56 Z2872 56),Z3963⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2065,Z3337,Z4083⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2272 u124 124),Z3663,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z648,(R u98 Z1936 98),Z2958,Z3985⟩,⟨(R Z1021 u92 92),(R (R Z2115 u73 73) u97 97),Z3465,Z4114⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2325 u111 111) u125 125),Z3719,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z333 67),(R u67 Z1779 67),(R u60 (R u56 Z2664 56) 60),(R Z3920 u12 12)⟩,⟨(R u80 Z751 80),(R Z1982 u55 55),(R u60 Z3085 60),Z4025⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2163 98),Z3538,Z4134⟩,⟨(R u82 Z1334 82),Z2354,Z3765,(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨(R (R u80 Z827 80) u96 96),Z2020,(R Z3228 u125 125),(R Z4045 u27 27)⟩,⟨(R u82 Z1113 82),(R Z2220 u123 123),Z3616,Z4161⟩,⟨(R (R Z1473 u31 31) u61 61),(R u63 Z2392 63),Z3827,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1535,Z2525,Z3877⟩,⟨Z622,(R (R Z1903 u69 69) u97 97),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3969⟩,⟨Z950,Z2077,Z3385,Z4093⟩,⟨(R u32 Z1184 32),Z2277,Z3680,(R u32 Z1184 32)⟩⟩,⟨⟨Z300,(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1943 98),(R Z2963 u125 125),Z3999⟩,⟨Z1032,(R u34 Z2122 34),Z3491,Z4118⟩,⟨(R (R Z1259 u26 26) u27 27),Z2330,Z3738,(R (R Z1259 u26 26) u27 27)⟩⟩,⟨⟨(R u67 Z345 67),Z1789,Z2706,(R Z3926 u12 12)⟩,⟨(R (R Z776 u95 95) u111 111),Z1997,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4029⟩,⟨(R u18 Z1077 18),Z2175,Z3543,Z4140⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2359,Z3786,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z525,Z1850,(R u56 Z2757 56),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R u56 Z2031 56),Z3317,Z4053⟩,⟨Z1132,Z2224,Z3620,Z1132⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3831,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1552 u96 96),Z2541,Z3883⟩,⟨Z632,(R u34 Z1910 34),Z2932,Z3973⟩,⟨(R u67 Z960 67),Z2088,Z3445,Z4104⟩,⟨(R u32 Z1196 32),(R Z2297 u61 61),Z3688,(R u32 Z1196 32)⟩⟩,⟨⟨Z310,Z1752,(R (R Z2641 u119 119) u123 123),Z3910⟩,⟨(R Z694 u16 16),Z1962,(R u60 Z2968 60),Z4011⟩,⟨Z1044,(R u34 Z2137 34),Z3498,Z4124⟩,⟨Z1274,Z2335,Z3756,Z1274⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),(R Z3931 u12 12)⟩,⟨(R u80 Z808 80),(R (R Z2009 u111 111) u119 119),(R (R Z3198 u61 61) u64 64),(R Z4036 u27 27)⟩,⟨(R u18 Z1088 18),(R Z2195 u59 59),Z3561,Z4144⟩,⟨Z1447,Z2364,Z3801,Z1447⟩⟩,⟨⟨Z545,Z1867,Z2778,Z3952⟩,⟨(R u82 Z906 82),Z2042,Z3323,Z4057⟩,⟨(R (R Z1153 u31 31) u55 55),(R u60 Z2231 60),Z3637,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1500,Z2446,Z3837,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),(R Z3895 u12 12)⟩,⟨Z638,(R u34 Z1918 34),(R (R Z2938 u59 59) u61 61),Z3978⟩,⟨(R u82 Z997 82),Z2096,Z3458,Z4108⟩,⟨Z1214,Z2307,Z3703,Z1214⟩⟩,⟨⟨(R Z322 u3 3),(R Z1769 u3 3),Z2647,Z3915⟩,⟨Z735,Z1971,Z2998,Z4020⟩,⟨Z1053,(R u98 Z2152 98),Z3521,Z4128⟩,⟨(R u82 Z1319 82),Z2343,Z3761,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1811 34),Z2745,(R Z3935 u12 12)⟩,⟨(R u80 Z816 80),(R u56 Z2014 56),(R u128 Z3214 128),(R Z4041 u27 27)⟩,⟨(R u82 Z1103 82),Z2205,Z3602,Z4152⟩,⟨Z1464,Z2371,Z3813,Z1464⟩⟩,⟨⟨(R u67 Z555 67),Z1875,(R Z2800 u120 120),Z3956⟩,⟨(R u82 Z912 82),Z2055,Z3328,Z4062⟩,⟨Z1161,Z2253,Z3644,Z1161⟩,⟨Z1509,(R u128 (R u80 Z2477 80) 128),Z3860,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z1525 u26 26),Z2511,Z3873⟩,⟨(R Z615 u92 92),Z1892,(R u56 Z2875 56),(R Z3964 u27 27)⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),Z2067,Z3339,Z4085⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2274 u124 124),Z3665,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1736 98),Z2594,(R Z3901 u27 27)⟩,⟨Z654,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨Z1023,(R (R Z2116 u73 73) u97 97),Z3467,Z4115⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),Z3722,Z1235⟩⟩,⟨⟨Z336,Z1780,(R (R Z2694 u120 120) u124 124),(R Z3922 u12 12)⟩,⟨(R u80 Z752 80),(R Z1983 u55 55),(R u60 (R u28 Z3086 28) 60),Z4026⟩,⟨(R (R Z1074 u69 69) u81 81),Z2170,Z3539,Z4135⟩,⟨Z1381,Z2356,Z3773,Z1381⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1837 98),Z2753,Z3943⟩,⟨(R (R u80 Z828 80) u96 96),(R u56 Z2021 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4047 u27 27)⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3617,(R u82 Z1115 82)⟩,⟨Z1478,(R u63 Z2394 63),Z3828,Z1478⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1536,(R (R Z2537 u81 81) u97 97),Z3880⟩,⟨Z628,(R (R Z1904 u69 69) u97 97),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3970⟩,⟨(R u67 Z951 67),Z2080,Z3397,Z4097⟩,⟨(R u32 Z1190 32),Z2281,Z3682,(R u32 Z1190 32)⟩⟩,⟨⟨Z302,(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4002⟩,⟨Z1038,(R u34 Z2128 34),Z3493,Z4119⟩,⟨Z1262,Z2331,Z3739,Z1262⟩⟩,⟨⟨Z346,(R u67 Z1790 67),Z2719,(R Z3928 u12 12)⟩,⟨(R u80 Z804 80),(R (R Z2005 u111 111) u119 119),Z3177,Z4031⟩,⟨(R u18 Z1081 18),Z2179,Z3553,Z4141⟩,⟨(R (R Z1391 u92 92) u123 123),Z2361,Z3787,(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u12 12) u27 27),Z1852,Z2762,Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z2033,Z3318,Z4054⟩,⟨Z1135,(R u60 Z2226 60),Z3632,Z1135⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z2401 63),Z3832,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u32 (R u28 Z1617 28) 32),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z633,(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),Z3974⟩,⟨Z961,Z2089,Z3446,Z4105⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2299 u61 61),Z3691,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z314,Z1754,(R (R Z2642 u119 119) u123 123),Z3911⟩,⟨(R Z695 u16 16),Z1963,(R u60 Z2977 60),Z4015⟩,⟨Z1046,(R u98 Z2145 98),Z3500,Z4125⟩,⟨(R (R Z1282 u73 73) u81 81),Z2339,Z3758,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),(R Z3932 u12 12)⟩,⟨(R u80 Z810 80),(R (R Z2010 u111 111) u119 119),(R (R Z3199 u61 61) u64 64),(R Z4038 u27 27)⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3589,Z4147⟩,⟨Z1452,Z2365,Z3803,Z1452⟩⟩,⟨⟨(R u67 Z546 67),Z1868,Z2787,Z3953⟩,⟨(R u82 Z907 82),Z2044,Z3325,Z4058⟩,⟨(R (R Z1154 u31 31) u55 55),(R u60 Z2235 60),Z3639,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1502 32),(R (R Z2458 u16 16) u64 64),Z3848,(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨Z640,(R u34 Z1922 34),Z2946,Z3980⟩,⟨(R u82 Z1000 82),Z2102,Z3460,Z4109⟩,⟨(R (R Z1230 u96 96) u120 120),Z2320,Z3706,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R Z323 u3 3),(R Z1770 u3 3),(R u60 (R u56 Z2652 56) 60),Z3917⟩,⟨(R (R Z747 u16 16) u31 31),Z1973,Z3001,Z4022⟩,⟨Z1058,(R u98 Z2154 98),Z3524,Z4130⟩,⟨(R u82 Z1322 82),Z2344,Z3762,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),(R Z3937 u12 12)⟩,⟨(R u80 Z818 80),Z2016,(R u128 Z3215 128),(R Z4042 u27 27)⟩,⟨(R u82 Z1107 82),Z2211,Z3613,Z4153⟩,⟨(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3817,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u67 Z556 67),Z1877,(R Z2802 u120 120),Z3958⟩,⟨(R u82 Z914 82),(R Z2058 u120 120),Z3331,Z4064⟩,⟨(R Z1176 u95 95),Z2254,Z3649,(R Z1176 u95 95)⟩,⟨Z1510,(R u128 (R u80 Z2480 80) 128),Z3861,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1533,Z2512,Z3874⟩,⟨Z618,(R (R Z1900 u69 69) u97 97),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3965⟩,⟨Z948,Z2070,Z3341,Z4088⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2275 u124 124),Z3668,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z247,(R u98 Z1737 98),Z2604,Z3902⟩,⟨Z660,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨Z1025,Z2117,Z3488,Z4116⟩,⟨Z1254,(R (R Z2328 u111 111) u125 125),Z3733,Z1254⟩⟩,⟨⟨(R u67 Z343 67),(R u67 Z1781 67),(R (R Z2699 u120 120) u124 124),(R (R Z3923 u12 12) u27 27)⟩,⟨(R u80 Z755 80),(R Z1984 u55 55),(R u60 (R u28 Z3087 28) 60),Z4027⟩,⟨(R (R Z1075 u69 69) u81 81),Z2171,Z3540,Z4136⟩,⟨(R (R Z1388 u92 92) u95 95),Z2357,Z3774,(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1839 98),(R u56 Z2755 56),(R Z3944 u27 27)⟩,⟨(R (R u80 Z829 80) u96 96),(R u56 Z2025 56),(R u128 (R u127 Z3293 127) 128),(R Z4049 u27 27)⟩,⟨(R u82 Z1119 82),(R (R Z2222 u111 111) u123 123),Z3618,(R u82 Z1119 82)⟩,⟨Z1481,(R u63 Z2396 63),Z3829,Z1481⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1545,(R (R Z2538 u81 81) u97 97),Z3881⟩,⟨Z630,Z1905,Z2912,Z3971⟩,⟨Z952,Z2083,Z3399,Z4101⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2285,Z3684,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z308,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1950 98),Z2965,Z4005⟩,⟨Z1039,(R u34 Z2132 34),Z3495,Z4121⟩,⟨Z1265,Z2332,Z3745,Z1265⟩⟩,⟨⟨Z353,(R u67 Z1791 67),(R (R Z2721 u55 55) u61 61),(R Z3929 u12 12)⟩,⟨(R u80 Z805 80),(R Z2006 u111 111),Z3194,Z4033⟩,⟨(R u18 Z1083 18),(R Z2191 u59 59),Z3559,Z4142⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2362,Z3789,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u67 Z543 67),Z1854,(R u56 Z2767 56),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),Z2039,Z3319,Z4055⟩,⟨Z1141,Z2228,Z3633,Z1141⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z2402 63),Z3833,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z634,(R u34 Z1916 34),(R (R Z2934 u59 59) u61 61),Z3975⟩,⟨(R u67 Z962 67),Z2091,Z3451,Z4106⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2300 u61 61),Z3696,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z315,Z1763,(R (R Z2645 u119 119) u123 123),Z3912⟩,⟨Z722,Z1965,(R Z2990 u26 26),(R Z4017 u27 27)⟩,⟨Z1048,(R u98 Z2148 98),Z3505,Z4126⟩,⟨(R (R Z1285 u73 73) u81 81),Z2341,Z3759,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z402,(R u34 Z1803 34),Z2732,(R Z3933 u12 12)⟩,⟨(R u80 Z812 80),Z2011,(R (R Z3200 u61 61) u64 64),(R Z4039 u27 27)⟩,⟨(R u18 Z1094 18),Z2198,Z3591,Z4148⟩,⟨Z1453,Z2367,Z3806,Z1453⟩⟩,⟨⟨(R u67 Z547 67),Z1872,Z2788,Z3954⟩,⟨(R u82 Z909 82),Z2046,Z3326,Z4059⟩,⟨(R (R Z1155 u31 31) u55 55),(R u60 Z2240 60),Z3641,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u32 Z1503 32),(R (R Z2459 u16 16) u64 64),Z3854,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3897⟩,⟨Z643,(R u34 Z1924 34),Z2947,Z3981⟩,⟨(R u82 Z1009 82),(R (R Z2112 u73 73) u97 97),Z3462,Z4111⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2323 u111 111) u125 125),Z3716,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z331 67),Z1777,(R u56 Z2653 56),(R Z3918 u12 12)⟩,⟨(R (R Z748 u16 16) u31 31),Z1976,(R Z3015 u124 124),Z4023⟩,⟨Z1064,(R u98 Z2157 98),Z3525,Z4132⟩,⟨(R u82 Z1323 82),Z2345,Z3763,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),(R Z3939 u12 12)⟩,⟨(R u80 Z821 80),(R u56 Z2017 56),(R u128 Z3216 128),(R Z4043 u27 27)⟩,⟨(R u82 Z1108 82),(R (R Z2217 u111 111) u123 123),Z3614,Z4157⟩,⟨(R (R Z1470 u31 31) u61 61),(R u63 Z2388 63),Z3823,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z557,Z1880,(R Z2805 u120 120),Z3960⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2063 u120 120),Z3333,Z4079⟩,⟨(R (R Z1177 u95 95) u119 119),Z2256,Z3651,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1514 32),(R u128 (R u80 Z2481 80) 128),Z3863,(R u32 Z1514 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
