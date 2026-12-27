import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12282380438) (lf 1007723) (lf 141838208024582)) (node (lf 14161240211) (lf 129206509478091) (lf 105564793733166) (lf 14161240211)) (node (lf 6509830161) (lf 64877092192278) (lf 6509830161) (lf 6509830161)) (node (lf 15906349229) (lf 130307900334283) (lf 15906349229) (lf 15906349229))) (node (node (lf 92919001391241) (lf 102816351084699) (lf 1007735) (lf 92919001391241)) (node (lf 188423) (lf 1695823) (lf 133053390143546) (lf 188423)) (node (lf 123708011454617) (lf 53332555767837) (lf 123708011454617) (lf 123708011454617)) (node (lf 1450033) (lf 7449960527) (lf 1450033) (lf 1450033))) (node (node (lf 86321394720907) (lf 103916399599773) (lf 3244315) (lf 86321394720907)) (node (lf 972865490711117960) (lf 123709085573325) (lf 128657893703776) (lf 972865490711117960)) (node (lf 12282355879) (lf 123710025212121) (lf 12282355879) (lf 12282355879)) (node (lf 11879653521) (lf 134706483716275) (lf 11879653521) (lf 11879653521))) (node (node (lf 113811198697607) (lf 178126521466952) (lf 136349106503696) (lf 113811198697607)) (node (lf 8117414157133615939732) (lf 7718199315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 15235342503) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089971177462849682) (lf 974963) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 9799024774) (lf 35737953558553) (lf 8255266875) (lf 9799024774)) (node (lf 99516339626131) (lf 128656686538890) (lf 105565330604086) (lf 99516339626131)) (node (lf 53330676293661) (lf 8120901657) (lf 53330676293661) (lf 53330676293661)) (node (lf 61026049810471) (lf 130307900137643) (lf 61026049810471) (lf 61026049810471))) (node (node (lf 1138699) (lf 1126003273486450858) (lf 2056415) (lf 1138699)) (node (lf 83573018345606) (lf 122609573945543) (lf 123158187999296) (lf 83573018345606)) (node (lf 1008911880453030032) (lf 123709890928797) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106114751783085) (lf 15906709681) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 918828891648401546) (lf 851282596235411612) (lf 3342661) (lf 918828891648401546)) (node (lf 3959644179) (lf 14027448521) (lf 136355146301546) (lf 3959644179)) (node (lf 11879653543) (lf 123710025179297) (lf 11879653543) (lf 11879653543)) (node (lf 63225878470707) (lf 1126033512673722546) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 7674638247921714299016) (lf 14228750536) (lf 105563317338136) (lf 7674638247921714299016)) (node (lf 2147696662) (lf 16242073746) (lf 2147696662) (lf 2147696662)) (node (lf 1053944579064430763) (lf 15570878630) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12148170901) (lf 66528440393785) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 10134610055) (lf 1531963) (lf 138004951548090) (lf 10134610055)) (node (lf 117110136348821) (lf 13758980237) (lf 128655075131446) (lf 117110136348821)) (node (lf 53330676293649) (lf 136904298930377) (lf 53330676293649) (lf 53330676293649)) (node (lf 97318524510375) (lf 1062978719843958954) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 13624254603) (lf 1548349) (lf 1056833) (lf 13624254603)) (node (lf 1253401) (lf 122609439662223) (lf 123159127523406) (lf 1253401)) (node (lf 1482925) (lf 123160135041180) (lf 1482925) (lf 1482925)) (node (lf 11879702697) (lf 15839592624) (lf 11879702697) (lf 11879702697))) (node (node (lf 5301739535) (lf 576496490458251296) (lf 85771570872336) (lf 5301739535)) (node (lf 102814874558603) (lf 14027448465) (lf 102814874558603) (lf 102814874558603)) (node (lf 1400875) (lf 1013431976714698912) (lf 1400875) (lf 1400875)) (node (lf 102816485367955) (lf 136905641320629) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 5570256915) (lf 113263121064070) (lf 136349643374616) (lf 5570256915)) (node (lf 2214830105) (lf 14832836821) (lf 2214830105) (lf 2214830105)) (node (lf 11879686315) (lf 1908937) (lf 11879686315) (lf 11879686315)) (node (lf 16443154581) (lf 4722911483302723125304) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 13355901063) (lf 549472143847800858) (lf 576527830298099772) (lf 13355901063)) (node (lf 3691192343) (lf 15906611405) (lf 113262180548666) (lf 3691192343)) (node (lf 106113677893777) (lf 1008925627771322520) (lf 106113677893777) (lf 106113677893777)) (node (lf 96768768688294) (lf 15906726093) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11476885643) (lf 106115557187765) (lf 3162371) (lf 11476885643)) (node (lf 720660063086346376) (lf 999913480378695822) (lf 1835104) (lf 720660063086346376)) (node (lf 11745435815) (lf 1843297) (lf 11745435815) (lf 11745435815)) (node (lf 12953460909) (lf 4501537042520553046066) (lf 12953460909) (lf 12953460909))) (node (node (lf 96216999387271) (lf 12953551024) (lf 113259361976336) (lf 96216999387271)) (node (lf 121506840682651) (lf 14027399313) (lf 121506840682651) (lf 121506840682651)) (node (lf 129204361732267) (lf 16309379299) (lf 129204361732267) (lf 129204361732267)) (node (lf 133603213631667) (lf 136355885252788) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10403111059) (lf 14564335817) (lf 1277980) (lf 10403111059)) (node (lf 2214797329) (lf 14832803989) (lf 2214797329) (lf 2214797329)) (node (lf 12685025453) (lf 16712016073) (lf 12685025453) (lf 12685025453)) (node (lf 531455546046595094) (lf 16712106200) (lf 531455546046595094) (lf 531455546046595094))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 1007675) (lf 1138823)) (node (lf 14161436819) (lf 129206509461643) (lf 1425454) (lf 14161436819)) (node (lf 6510092321) (lf 1777753) (lf 6510092321) (lf 6510092321)) (node (lf 15906218125) (lf 130307900334251) (lf 15906218125) (lf 15906218125))) (node (node (lf 110511187435657) (lf 138001260109995) (lf 1007727) (lf 110511187435657)) (node (lf 450583) (lf 61028331806735) (lf 136351925076026) (lf 450583)) (node (lf 123708011454609) (lf 6510321741) (lf 123708011454609) (lf 123708011454609)) (node (lf 35737416622125) (lf 7449960495) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 95118293082253) (lf 106115557138589) (lf 3326235) (lf 95118293082253)) (node (lf 1269787) (lf 14027448525) (lf 133055940280416) (lf 1269787)) (node (lf 11745419399) (lf 123710025212113) (lf 11745419399) (lf 11745419399)) (node (lf 12953460881) (lf 1126034063570518226) (lf 12953460881) (lf 12953460881))) (node (node (lf 783705509597364358) (lf 1679561) (lf 85772107743256) (lf 783705509597364358)) (node (lf 8117414157133615939724) (lf 1522279351851835410) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 15571108038) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089973376486105234) (lf 7986896951) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 4764852231) (lf 66524816023607) (lf 16846315755) (lf 4764852231)) (node (lf 117110136283283) (lf 14027432139) (lf 113261912113206) (lf 117110136283283)) (node (lf 35736342700049) (lf 136904298930389) (lf 35736342700049) (lf 35736342700049)) (node (lf 61026049777679) (lf 138004481728683) (lf 61026049777679) (lf 61026049777679))) (node (node (lf 1812062219) (lf 1126003273486450842) (lf 2048222) (lf 1812062219)) (node (lf 100065759912082) (lf 114912858267791) (lf 128655746220096) (lf 100065759912082)) (node (lf 160532187676712) (lf 123709890863261) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524526737) (lf 15906513073) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 918828892453707914) (lf 864795044384964764) (lf 3342675) (lf 918828892453707914)) (node (lf 3959644171) (lf 114912858284177) (lf 136355683172466) (lf 3959644171)) (node (lf 11342766217) (lf 123710025113761) (lf 11342766217) (lf 11342766217)) (node (lf 102816619602099) (lf 2007157) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674638256168252850316) (lf 1630279) (lf 113259898847256) (lf 7674638256168252850316)) (node (lf 2147696654) (lf 14564368595) (lf 2147696654) (lf 2147696654)) (node (lf 1053937981860438154) (lf 15168225446) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443154611) (lf 4722911483303528562776) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 33539064487963) (lf 8255152189) (lf 11208351879)) (node (lf 954862087250813074) (lf 14832771277) (lf 133053121708086) (lf 954862087250813074)) (node (lf 88521223381137) (lf 123709622395033) (lf 88521223381137) (lf 88521223381137)) (node (lf 97318524510351) (lf 1126029664986939562) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 10403045515) (lf 4362575931) (lf 8658034785) (lf 10403045515)) (node (lf 119307817394327) (lf 999913480378728646) (lf 128656685744206) (lf 119307817394327)) (node (lf 12081004712) (lf 121510263619740) (lf 12081004712) (lf 12081004712)) (node (lf 106114751783057) (lf 15839396016) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 576496490189815840) (lf 100065222246416) (lf 43433863553039)) (node (lf 85772310036618) (lf 15101206733) (lf 85772310036618) (lf 85772310036618)) (node (lf 58827831894059) (lf 1013431976446263456) (lf 58827831894059) (lf 58827831894059)) (node (lf 133603213615283) (lf 136905641074869) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10403094675) (lf 14027399367) (lf 102265050841116) (lf 10403094675)) (node (lf 2214830097) (lf 16443449557) (lf 2214830097) (lf 2214830097)) (node (lf 12684992683) (lf 1908905) (lf 12684992683) (lf 12684992683)) (node (lf 1098981675319574676) (lf 136905641238745) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 13356032135) (lf 103916399648939) (lf 1056891) (lf 13356032135)) (node (lf 204823) (lf 14832738445) (lf 1523770) (lf 204823)) (node (lf 123708011454621) (lf 1117012018828214424) (lf 123708011454621) (lf 123708011454621)) (node (lf 96768768688270) (lf 15906726061) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624369291) (lf 106115557187757) (lf 3187075) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 999912930287337614) (lf 1917034) (lf 7969714099905612644488)) (node (lf 100616656707719) (lf 576514084792107040) (lf 100616656707719) (lf 100616656707719)) (node (lf 11879686289) (lf 138005152948451) (lf 11879686289) (lf 11879686289))) (node (node (lf 113809185431687) (lf 12953551008) (lf 1179664) (lf 113809185431687)) (node (lf 121508719763613) (lf 15101206673) (lf 121508719763613) (lf 121508719763613)) (node (lf 102815948431499) (lf 16242262243) (lf 102815948431499) (lf 102815948431499)) (node (lf 133602945163411) (lf 8121147507) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 12013723795) (lf 15638077641) (lf 123155772080156) (lf 12013723795)) (node (lf 4362346521) (lf 16443416725) (lf 4362346521) (lf 4362346521)) (node (lf 11879686285) (lf 16712016041) (lf 11879686285) (lf 11879686285)) (node (lf 531454995955236886) (lf 16712007896) (lf 531454995955236886) (lf 531454995955236886))))) (node (node (node (node (lf 1204359) (lf 12282282134) (lf 8255332459) (lf 1204359)) (node (lf 7748434236364146507923) (lf 113263389532298) (lf 123156980039726) (lf 7748434236364146507923)) (node (lf 35736342732817) (lf 8120967257) (lf 35736342732817) (lf 35736342732817)) (node (lf 1433647) (lf 138004616011979) (lf 1433647) (lf 1433647))) (node (node (lf 900812294115631238) (lf 138001260044443) (lf 974959) (lf 900812294115631238)) (node (lf 100615582834835) (lf 114912858300615) (lf 113262583201856) (lf 100615582834835)) (node (lf 1008894837687255184) (lf 53332555702301) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 35737416622121) (lf 7449731119) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 112710479126669) (lf 106115557073053) (lf 3178789) (lf 112710479126669)) (node (lf 1946378251) (lf 114912858316945) (lf 136354475212896) (lf 1946378251)) (node (lf 12282290311) (lf 123710025212065) (lf 12282290311) (lf 12282290311)) (node (lf 7084346957107568115856) (lf 1126034063570518194) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 97317584773263) (lf 1745097) (lf 100065759117336) (lf 97317584773263)) (node (lf 8117414155484147122316) (lf 16242082003) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 15571108006) (lf 129205167022219) (lf 129205167022219)) (node (lf 1482805) (lf 974903) (lf 1482805) (lf 1482805)))) (node (node (node (lf 9597689991) (lf 66524279136281) (lf 16846315707) (lf 9597689991)) (node (lf 99516339658901) (lf 14832738507) (lf 1490998) (lf 99516339658901)) (node (lf 53328528744465) (lf 123709622493337) (lf 53328528744465) (lf 53328528744465)) (node (lf 495422350444281870) (lf 1126029664987136202) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 10403029131) (lf 1126003273486385306) (lf 1056889) (lf 10403029131)) (node (lf 100065759912070) (lf 122609573945487) (lf 136352327729216) (lf 100065759912070)) (node (lf 1417385) (lf 123160135106764) (lf 1417385) (lf 1417385)) (node (lf 11879702701) (lf 15638077617) (lf 11879702701) (lf 11879702701))) (node (node (lf 1171471) (lf 1581121) (lf 3252619) (lf 1171471)) (node (lf 10404224881745549475850) (lf 15101206735) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15637749927) (lf 1013431976714764496) (lf 15637749927) (lf 15637749927)) (node (lf 100617462112403) (lf 8121131123) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 7674638256168252850312) (lf 13893181639) (lf 1245208) (lf 7674638256168252850312)) (node (lf 2147663886) (lf 14832804051) (lf 2147663886) (lf 2147663886)) (node (lf 1053944578930204810) (lf 1908841) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12685058197) (lf 4722911483303528562744) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 13355835527) (lf 549472143847866410) (lf 7852499005) (lf 13355835527)) (node (lf 954862087519248530) (lf 15906513101) (lf 136351656640566) (lf 954862087519248530)) (node (lf 106113677893785) (lf 136904298930329) (lf 106113677893785) (lf 106113677893785)) (node (lf 97318524477583) (lf 1126029114627145898) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 11476787339) (lf 4094124061) (lf 8658034753) (lf 11476787339)) (node (lf 119307817394325) (lf 936862535504150670) (lf 133054732320846) (lf 119307817394325)) (node (lf 1368103) (lf 15101321423) (lf 1368103) (lf 1368103)) (node (lf 12953460911) (lf 15570960560) (lf 12953460911) (lf 12953460911))) (node (node (lf 5301985295) (lf 106115557105825) (lf 102264245534736) (lf 5301985295)) (node (lf 102264984453258) (lf 14027432081) (lf 102264984453258) (lf 102264984453258)) (node (lf 102816082665643) (lf 1013430876934635680) (lf 102816082665643) (lf 102816082665643)) (node (lf 133602810945683) (lf 136355885498580) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 12013707411) (lf 14564270279) (lf 105563585773596) (lf 12013707411)) (node (lf 4362346525) (lf 14564368533) (lf 4362346525) (lf 4362346525)) (node (lf 11611234445) (lf 16712016073) (lf 11611234445) (lf 11611234445)) (node (lf 1499191) (lf 136905574121688) (lf 1499191) (lf 1499191)))) (node (node (node (lf 7305658333200028598407) (lf 138001394393267) (lf 1056887) (lf 7305658333200028598407)) (node (lf 3691192343) (lf 15906480269) (lf 123157785346106) (lf 3691192343)) (node (lf 106113677861009) (lf 1810525) (lf 106113677861009) (lf 106113677861009)) (node (lf 96768768655502) (lf 15906480301) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 13624500363) (lf 106115557187741) (lf 3227907) (lf 13624500363)) (node (lf 972865490711134356) (lf 1712209) (lf 1982578) (lf 972865490711134356)) (node (lf 12282306727) (lf 576514084792041504) (lf 12282306727) (lf 12282306727)) (node (lf 106114751733905) (lf 138005152948403) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 113811198713999) (lf 106115489988768) (lf 123154966773776) (lf 113811198713999)) (node (lf 6936696433977169445004) (lf 8265082710607389065360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 15638225063) (lf 129205167038635) (lf 129205167038635)) (node (lf 133603213598867) (lf 991351) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 14161207443) (lf 15638143177) (lf 136349911810076) (lf 14161207443)) (node (lf 6509830169) (lf 9003002018649834406036) (lf 6509830169) (lf 6509830169)) (node (lf 15906250925) (lf 136904835670185) (lf 15906250925) (lf 15906250925)) (node (lf 100617260679318) (lf 2056315) (lf 100617260679318) (lf 100617260679318))))) (node (node (node (node (lf 1204363) (lf 100617260679318) (lf 8255332411) (lf 1204363)) (node (lf 86321931657363) (lf 128656552321162) (lf 136351119769646) (lf 86321931657363)) (node (lf 53328528777233) (lf 6510288921) (lf 53328528777233) (lf 53328528777233)) (node (lf 61026184060943) (lf 138004616011947) (lf 61026184060943) (lf 61026184060943))) (node (node (lf 900812294652502150) (lf 846779546229620890) (lf 70376932425838) (lf 900812294652502150)) (node (lf 100615582834823) (lf 122609573945547) (lf 1572928) (lf 100615582834823)) (node (lf 1008911880453062800) (lf 6510321693) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35737416622097) (lf 15906709713) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 112711552966797) (lf 864795044787683500) (lf 3350935) (lf 112711552966797)) (node (lf 3959660571) (lf 123709085573321) (lf 133056611369066) (lf 3959660571)) (node (lf 819750800968704134) (lf 123710025179345) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1466419) (lf 1126034063570387122) (lf 1466419) (lf 1466419))) (node (node (lf 7674566190327676371080) (lf 1745101) (lf 102264782405656) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 14228807826) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 837765199746654346) (lf 127558517047462) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12685058227) (lf 2039929) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208302727) (lf 66524816023577) (lf 16846250171) (lf 11208302727)) (node (lf 117108525703317) (lf 15906480331) (lf 123157516910646) (lf 117108525703317)) (node (lf 53330676293657) (lf 136903762026649) (lf 53330676293657) (lf 53330676293657)) (node (lf 495422350444249102) (lf 1126029664987136170) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 11476770955) (lf 1126002723126591642) (lf 1056865) (lf 11476770955)) (node (lf 100065692762246) (lf 122609439695047) (lf 1687630) (lf 100065692762246)) (node (lf 1482921) (lf 123160135106716) (lf 1482921) (lf 1482921)) (node (lf 106114751783081) (lf 15839592656) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 3154255887) (lf 576496490458316832) (lf 83572547584016) (lf 3154255887)) (node (lf 102814874558611) (lf 123709085573265) (lf 102814874558611) (lf 102814874558611)) (node (lf 15637815465) (lf 1013431976714764448) (lf 15637815465) (lf 15637815465)) (node (lf 133602945179827) (lf 136905641320661) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674638256168252833928) (lf 13893165191) (lf 123155503644696) (lf 7674638256168252833928)) (node (lf 1318945) (lf 16443416787) (lf 1318945) (lf 1318945)) (node (lf 1053944579064422538) (lf 2040041) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16443220149) (lf 4722911483303528431672) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 11208417415) (lf 549472143847866394) (lf 576527830298230844) (lf 11208417415)) (node (lf 1237015) (lf 14027432077) (lf 105565599039546) (lf 1237015)) (node (lf 123705863938201) (lf 136903761928345) (lf 123705863938201) (lf 123705863938201)) (node (lf 96218744414351) (lf 1941613) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13624270987) (lf 4362575901) (lf 8657838145) (lf 13624270987)) (node (lf 119307280490633) (lf 999913480378728590) (lf 136353267253326) (lf 119307280490633)) (node (lf 100617059377319) (lf 15034212558) (lf 100617059377319) (lf 100617059377319)) (node (lf 11879702673) (lf 1990771) (lf 11879702673) (lf 11879702673))) (node (node (lf 113809185431691) (lf 106115489988768) (lf 105562780467216) (lf 113809185431691)) (node (lf 1286173) (lf 15101206729) (lf 1286173) (lf 1286173)) (node (lf 96218878664843) (lf 1859683) (lf 96218878664843) (lf 96218878664843)) (node (lf 102816619585683) (lf 134706416484532) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 14161191059) (lf 15638012103) (lf 113260167282716) (lf 14161191059)) (node (lf 6509830173) (lf 16443482325) (lf 6509830173) (lf 6509830173)) (node (lf 15906218155) (lf 16712016041) (lf 15906218155) (lf 15906218155)) (node (lf 531455546046693398) (lf 16712106216) (lf 531455546046693398) (lf 531455546046693398)))) (node (node (node (lf 84122371432583) (lf 138001394393259) (lf 1056879) (lf 84122371432583)) (node (lf 188435) (lf 8707854109071898132620) (lf 128655343566906) (lf 188435)) (node (lf 123705863905425) (lf 6510321749) (lf 123705863905425) (lf 123705863905425)) (node (lf 96218677297294) (lf 130307833036972) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 7453250302387237781643) (lf 103916399665309) (lf 3326211) (lf 7453250302387237781643)) (node (lf 972865490711134344) (lf 53331750363153) (lf 2031736) (lf 972865490711134344)) (node (lf 100617059360903) (lf 576514084523606048) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953460905) (lf 134706483716307) (lf 12953460905) (lf 12953460905))) (node (node (lf 113811198697611) (lf 12953452704) (lf 128652524994576) (lf 113811198697611)) (node (lf 8117288054694580748428) (lf 1728595) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 15637995687) (lf 102816082649227) (lf 102816082649227)) (node (lf 837769598330101906) (lf 8121147447) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 12013756563) (lf 14564270217) (lf 100067235512366) (lf 12013756563)) (node (lf 4362346513) (lf 64877092290582) (lf 4362346513) (lf 4362346513)) (node (lf 12684992653) (lf 4501501009324950700074) (lf 12684992653) (lf 12684992653)) (node (lf 12282380454) (lf 1007731) (lf 12282380454) (lf 12282380454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd8a266c27904d1 0x40c19f44cf86b2 0xae414584cc89a3 0xb14165826889a7) (w 0x135e0b0819e89ab 0x1366053813f0409 0x80226dc0a50401 0x102424d44dd812e)) (q (w 0xf741f2849489bf 0x134e26982ba89c3 0x1172271c1530319 0x22272c10301fe) (w 0x26407644e783ba 0x13ae0a0836489d3 0xd4a276c1b504bd 0x6fc12f44ef859a))) (q (q (w 0x13ce16b835289e3 0x13d606780d10011 0xb0413444f78936 0x13ee0d4825c89f3) (w 0x125227ec141040d 0x4ca27fc48f060a 0xffc20c4501829a 0x9640b882288a07)) (q (w 0xf4428045058476 0xe4a283c3f907f6 0x962284c40f02c2 0xcd4215450b836a) (w 0x10bc21684c48a1b 0x12a421984ac8a1f 0x10dc21a84c48a23 0xdcc1b445118a22)))) (q (q (q (w 0xdc03145138272 0x9a228ac2b90566 0x145e1a882b3051a 0x12ea28cc1e703fd) (w 0xb0428b44df89be 0x14760a0819e8a37 0x67a28fc3ff084d 0xe94252452182be)) (q (w 0x7a404a44818902 0x17c0af819a812b 0x148e1ce83ae83d3 0x78a292c14d0769) (w 0x8a2293c1eb077a 0x802294c2390396 0xed2295c0a503ae 0x1302296c27904fa))) (q (q (w 0xe4a242c4850746 0xfba297c1730302 0xc241f74531879a 0x14d60e382288a67) (w 0x229bc27f0049 0x85221cc43b0872 0x5c40b642158392 0x14e60d082508877)) (q (w 0x94a29dc13503f1 0x82c238453d8342 0x92412c453f8412 0x1506096812f037e) (w 0x121e2518153090d 0x9a22a1c20d07dd 0xec1ca45458592 0xdc1ca45478072))))) (q (q (q (q (w 0x82c1294549806a 0x5cc0bc819a8a97 0x153e0a4819a8a9b 0xd322a8c23104a1) (w 0x8342564553859a 0x15561788268895b 0x9a22abc31104d1 0x14c0c6455984ea)) (q (w 0x156e0a783fa80a7 0x9a2163c2c709f1 0x76411744f985ae 0x157e11d822c8abb) (w 0x158612f817904b5 0xd3a2b1c3cb0831 0x9c22b2c35104f2 0x99c198456784ea))) (q (q (w 0xbdc1e1432f865e 0x11fc02784528663 0x15a606180e888ff 0xf222b5c09b01d1) (w 0x8022b6c40d03b2 0xf6c213456f839a 0x9ec13983688ae3 0x15d621a824e8ae7)) (q (w 0xed22bbc299073d 0x45412d457986de 0xc4c18682688af7 0x155e18585568afb) (w 0x15da27cc2d309f1 0x15de1da83af02fa 0x4e400481570265 0x7bc11441578286)))) (q (q (q (w 0x31c074457f83d6 0x160e206842a8b03 0x161622780f308c5 0x1bc035800d004d) (w 0x153e2a7819e801b 0x145615c80130a29 0x109a2c3c10301d5 0xe6c0994589874a)) (q (w 0xf240f583d88b17 0x70c12f458d8786 0x27604e83008b1f 0xd922c8c0a301d1) (w 0x97a2c9c13d06e6 0xc9c19d4595837a 0x16660bb81668b2f 0x15ea2cdc13b0409))) (q (q (w 0x1124130459d847a 0x1126205842a84c3 0xaca2cfc2bd0679 0x150a2d0c2b7002a) (w 0x48412d45438612 0x169600c82048b47 0x8022d3c39904d1 0x64103407d80fa)) (q (w 0xddc1fd45a986d6 0xddc09e83648b57 0xd9400d82708b5b 0xdaa2d8c3630b5f) (w 0xdbc1fa45b384de 0xf440e783c687eb 0x16de16a83b28b6b 0x16e619d830307f1)))))) (q (q (q (q (q (w 0xa122ddc3030675 0x16f61c7838d007a 0x16fe1a882f106a5 0xeba2a9c3350aa5) (w 0x30c11745c186de 0x94e10482528b87 0x1716100801703fd 0x134203ac0750129)) (q (w 0x29c2cd4095886e 0x166e21b833a89a3 0x146a28bc3350a2d 0xc1c04e451b84c6) (w 0x17261f284268b8f 0x221fc43f0001 0x11140954001887a 0x622680008257))) (q (q (w 0x10fa21ec4470885 0xf942e3443f888e 0x111604182e68887 0x942223c03902d5) (w 0x92412d444d8466 0xbb617683308b8f 0xbbe1e282ef0791 0xa1a198c0a303ed)) (q (w 0x172e15c82b3006e 0xebc1da817d073d 0x173e01780de8b9b 0x3b4050809f087d) (w 0x10fe1e783f4813f 0x8122e8c3fd084d 0x14f41d945d3828a 0x175607d856a8a7b)))) (q (q (q (w 0x15da2ebc35d03fd 0x14e41da45d986de 0x28c076453986de 0x177620084268bb7) (w 0x10fa2efc2310ae9 0x26c17f45e18616 0x8f412d45e38612 0x179e00980088bcb)) (q (w 0x15d2298c3db0a61 0x9722f4c20f0466 0x3b22f5c1b90476 0xdbc1fd45ed8136) (w 0x17c61e583f88bdf 0x24a2f9c09701d1 0x1ce07380e300e6 0x9722fac37106c5))) (q (q (w 0x9cc1d745f78386 0xd642c645f984ee 0xd641c645fb8816 0x17fe12181328bfb) (w 0x18061b5827706c9 0x16f2301c12d028d 0x18161ac85fd051a 0x8bc11681e703c1)) (q (w 0x1826068822c8c0f 0x10aa305c4f906a1 0xdc42e6460d881e 0x25c076460f84c6) (w 0x184e0ec81fe8c23 0x51a29cc59f0a71 0x18561b283630036 0x9a230bc3990719))))) (q (q (q (q (w 0xc0c04a461986f2 0x18761ba83628c37 0x187e1b182750b61 0x188618b830f04d1) (w 0x1332311c1eb07ad 0xfea149c2f10526 0xe641d744cd86f2 0x189e1e983f88c4b)) (q (w 0x18a611f81cb0455 0x166a315c1ef07ad 0x642b3462d8606 0x189627c86248c5f) (w 0x1852318c3d107f1 0x8cc29c46338b56 0x18de13c860e8c6b 0x8aa31cc0a70ba5))) (q (q (w 0x74c1e3463b83b2 0x11141e2463d87a2 0x8ec12c44458786 0x190618884cc8c7f) (w 0x8aa321c28104d1 0x31404f464580f6 0x7bc11540c581d6 0xd415b464783d6)) (q (w 0x185e14086168c93 0x1552281c3cd0a05 0xdb41b44555851a 0x193614783ae8c97) (w 0x17322a2c2c30a89 0x193e13482c906f2 0x972328c00f0049 0x194e0dc83b30302)))) (q (q (q (w 0x8ba326c64d0b99 0x9dc2e6465583ba 0xb24131840b0b96 0x196613583008caf) (w 0xcec32dc3030bdd 0x197e0a285b28cbb 0x19860a2826f06d1 0x1872331c14906d1)) (q (w 0x5240a3461d84da 0x199e1bb83f68ccb 0xfda334c4e70455 0xbdc134466b85e6) (w 0x19be1ad85b08cdb 0x19c61348299075d 0x7ea339c2990b81 0xbcc1eb46758392))) (q (q (w 0xfda33cc3f70cef 0xa44024467b83de 0x17c62f884188cfb 0x19fe24883a10915) (w 0x12522cdc3270b35 0xd641ca4681841e 0x68c0d2812a8d07 0xcac19482688257)) (q (w 0x8b40f3822e8347 0x4c0ca8664834b 0xbcc17583c2832b 0x1a160d9825e8ccb) (w 0x1132343c1b70335 0xd643324689834e 0x1a360d6819a8d17 0x67a347c2eb05cd))))))) (q (q (q (q (q (q (w 0x155a21dc19d0876 0x672348c30b0c4a 0x4e41b24693836e 0x1a5e14582868d2b) (w 0xe541c7828f0509 0x1a6e121825a8d33 0x109a34ec0cf01c1 0x9142ff469f886e)) (q (w 0x1a76044869c8d43 0x8a2351c1390331 0x122352c22d00fe 0x1a9e06f80e102fe) (w 0xdaa354c135031d 0x1ec004453b8a76 0xf0c0f581de8d57 0x1a5c15c46ad8792))) (q (q (w 0x181e0af86068d2f 0xec2357c1410409 0x5340a346b182ee 0xe32359c36306d6) (w 0xda22ccc3950b32 0x6e431f46b584fa 0x4c00a836a8d6f 0x1aee1b783648d73)) (q (w 0x1ad2335c66b0c65 0x69c12846b584da 0x169e29685a68d7b 0xe5235fc379075d) (w 0x1112360c38f051e 0x13c22c46c38cca 0x15407646c580aa 0x28c1f282fe8d8f)))) (q (q (q (w 0x12a408084568d93 0x126406384768d97 0x1b3e1cd838e8d9b 0xfe2368c3e50919) (w 0x15425246c38d86 0x66401985e68da7 0x10340f045e78336 0x179a0f0c22d044e)) (q (w 0x55436ac22d0d4a 0x4fc05382068daf 0xed414a839e8db3 0x5cc11546db8762) (w 0x9bc00e46dd845e 0x1b7e3008270803b 0xd92370c35906d5 0x56421d46e386b2))) (q (q (w 0x1534116443b833e 0x13e41da46e582aa 0x1ba620786988dcf 0xcec375c32708f1) (w 0x1bbe207816a8ddb 0x122378c23904b5 0x584374429b8536 0x98c13283328dd3)) (q (w 0x1bce37584b88667 0xdfa199c3330ac9 0x50c0ce437f86ae 0xd9237ac6b90acb) (w 0x1bde207840d06b6 0x1aac00880170339 0x1bee0ac86ce8df3 0x8aa16ec26705b9))))) (q (q (q (q (w 0x7ac0f7857f0072 0x13e430746fd8852 0xdbc1d846ff84ca 0x1c0e27c834c8e03) (w 0x1062382c2d904d1 0x9d42674707863a 0xddc1b2470984fa 0x9c400282e68e17)) (q (w 0xa1400182708e1b 0x6410281de8e1f 0xe641b882688e23 0x10bc21884a88e27) (w 0xc14184846e8e2b 0x11c418384c48e2f 0x6bc12f47178e2e 0x1c6e0f581fe8e33))) (q (q (w 0x78a01ac0350331 0x78e10281ff00f6 0x13ca01ac0350339 0x169a279c2630afa) (w 0xfec36d83f705e6 0x1b0e20586c28b4f 0x8760f1821d03fd 0x1c760a7814d0339)) (q (w 0x1c5a38fc37b0db5 0x4ca390c30307f6 0x57c35547238272 0x4ca392c22b045a) (w 0x1ca60df87278372 0x85a395c3d304d1 0x30210bc235018e 0xe8c2714235811a)))) (q (q (q (w 0x8d6310823489c7 0x17f2018c0310cf9 0x102c34545fd8816 0x139627286ca8cfb) (w 0x1652345c1150d35 0x10c42264595823a 0x19562068654889b 0x1afa34dc23f0d39)) (q (w 0x10b428142c98592 0x195e21486568a07 0x14c228dc2670a35 0x4242cd4531885a) (w 0x150e1f285428b37 0x181234ec12d0e3d 0x10cc19f46058816 0x10d621a853c8867))) (q (q (w 0x2b229dc3df0a75 0x146a055c0ab000a 0x1c30340ad866a 0x14f61ee85e28a37) (w 0x14e22f1c4370c69 0xf641e24539886e 0xd642d7460785de 0x1c7409945af899e)) (q (w 0xd40bb816c8c6b 0xa2c14246bf8332 0x1c7e155836a8d97 0xf22396c0110409) (w 0xe2c1ad472f8102 0x1cc617684448717 0xe3c1c6803d02cd 0xbee17d80928e67)))))) (q (q (q (q (q (w 0x7fa39ac36f07ed 0x7ac10041cd839a 0x73c0ff473787ee 0x1b7e36f836a8e73) (w 0x49239dc1590331 0x1a239ec2d1059a 0x53436d406980ba 0x8ec11c81328e7f)) (q (w 0x18aa3a1c50b0e83 0x9641fd83f705e6 0x8aa315c1bf06f6 0x1c03c82270dde) (w 0x14a4223822a8ddf 0x962223c2390262 0xe0c1d84745837e 0x1d1e20682288707))) (q (q (w 0x4ca3a4c13d0c25 0x6a431f474b8396 0x1d3e0d782588e9b 0x1a94116803b01a5) (w 0x103c0b086d48ea3 0x8b4120874a8dab 0x7643a34753845e 0x184c00b82008e8f)) (q (w 0x1d2c100475583b2 0xcea09dc0170276 0x1d2c0ff47578e2e 0x1cb6009872c8eb3) (w 0x9e613d827907f5 0xf5a13dc3150151 0x67a3adc1d90396 0x152426b475d827e)))) (q (q (q (w 0x14c618485308ebf 0x1d2a3b0c14103fd 0x1d8e1008205027a 0xfea3b2c0b30151) (w 0x19e42d547678cf2 0xc1419d467986ee 0x1dae090825e8ed3 0xdbc319866b0ab1)) (q (w 0x18ce09b82048ab3 0x11e2335c1550d49 0x1dbe075876d818e 0x8623b8c36f0c29) (w 0xf8c0fb44098812 0xb402447738392 0x11923bac0e701c2 0x11723bbc0a30136))) (q (q (w 0xed23bcc0f901fa 0x28c0fc477b85a2 0x1df60ae874683f3 0x1dfe10480fb049d) (w 0x4c437e86ef0011 0x7fc100801703de 0x3bc076478183d6 0x374022832c8f07)) (q (w 0x3d423d478581c2 0x1e2602780ec8f0f 0xe8c259478b88ba 0x7641e344b3874a) (w 0x60c0be806a8f1b 0xc8c18f82608f1f 0x1e461db81e28647 0x8aa2d9c1430b65))))) (q (q (q (q (w 0x29c05e479383a2 0x1e5e35c86de8f2b 0x10621f4c3e9049d 0x10e21f4c3e90842) (w 0x68422640cb8196 0x108618a83f88833 0x93a21cc1390e15 0xeca127c2330862)) (q (w 0x5dc36d470b8e26 0xa041c947138e02 0xb3c1a947998732 0x100c34f479b866a) (w 0x1e7618a85ee8d3f 0x1e7e1e482ef05cd 0x13e23d0c20b049d 0x7bc12447a38bc2))) (q (q (w 0x1e9e16685788f4b 0x15f23d4c11b04b5 0x100c10b42c18582 0x1eae0f3850a842f) (w 0x1eb60ce82b106d5 0x2f405c800f0a6d 0x18841fd400f83da 0x1ebe1bc86e68a6f)) (q (w 0x1ec6305830b069d 0xd6426786170ab1 0x14b414c82688ab3 0x102c34147b38766) (w 0x156620585588d07 0x32a3dac1c30ef5 0x48c12f40c98192 0x13be19a84ee8197)))) (q (q (q (w 0xcac163855706a5 0xbc43d947b78652 0x1ee616683b48f67 0x109a3ddc3590dbd) (w 0x5f41c943e987d2 0xe7430c47bd82e2 0x1c1230cc3b3076a 0x1aa16ac61905aa)) (q (w 0xd437c46198086 0x50401ac6af03fe 0x1c1609b80348df3 0xb661b882d90769) (w 0xfea3dfc5bb07f5 0xfea18bc375062e 0x4dc0f147c18d22 0x1f1604682468f87))) (q (q (w 0x79c097800f03f9 0x7f62d383b0801f 0x12f22d3c4010975 0xf8426547c787fe) (w 0x82c0fc47c987ba 0x12fc253848d0f97 0x1f360ce813509c2 0x1343e7c5db0919)) (q (w 0x8fc12081328fa3 0x1f562ed84948fa7 0x1f4607787d10f99 0x12343ebc04f0bb5) (w 0x3bc3e884830fb3 0x12342a584a68fa3 0x12fa2a5c4bf0342 0x152c3e847db860a)))))))) (q (q (q (q (q (q (q (w 0x1d2a3e8c71501de 0x804319875302aa 0x3ac07680c3012e 0x105412846338852) (w 0xaf41da836d07d6 0x120c0d3833b067e 0x2220ac3dd0c66 0x120c0f4819d027e)) (q (w 0xcdc20a804d009e 0x7a625f84a70a56 0x7a201ac13f0069 0x6443a9413f8e2a) (w 0x1d2c36c81ff09ee 0x10a410881ad0362 0x10560af860883d3 0xa404f46098852))) (q (q (w 0x14ac19186390012 0x13c19d833f057e 0x1c5409f81e90906 0x1f4404fc7db0053) (w 0xcea09fc0ef024e 0x177c11541e98de6 0x16440fb80c3038e 0x3bc229820b0146)) (q (w 0x7de1ee84570852 0x118209fc13f08b5 0x5d407241f783ee 0xc8e12084290ea6) (w 0x3322efc3730ef5 0x66a000c0010882 0x25c02682010442 0x110606180e901d6)))) (q (q (q (w 0xc14319c71503d1 0x14bc14183368db3 0x10a40b2822d0496 0x14be1d185dc8497) (w 0x7642eec5f30401 0x3bc36c84be8be7 0x1b7a09fc13f0226 0x4fc25c47538282)) (q (w 0x18d631a8482827f 0xfe23e8c187009a 0xdec09947dd8c5a 0x158e2b187dc8fbf) (w 0xb8c066843d0895 0x1f44128407180e2 0x1b2418183fb019b 0x176c2c8802b00e2))) (q (q (w 0x109c2b1831f091a 0x2c170800085c7 0x164436483010056 0x624680a30bb6) (w 0x109c24680cd0bb5 0xb8c000830307f6 0x2e0ce84828003 0xcec18187df07f5)) (q (w 0x11fc0d3818c819b 0x114c24881610906 0x13c22d42e182a2 0xc0c1fd863505c7) (w 0x13401580710d92 0x33418f85db0b22 0x100417083ff0422 0x904000802b8846))))) (q (q (q (q (w 0x8bc1158231047e 0x1c606b84290422 0x120a066c37b0769 0x176c02682e30a9e) (w 0x117a015c1330056 0x5540ae84830d7a 0x10a40158241045a 0xae246840101ae)) (q (w 0x12ea170c1d30979 0x1f3c171848302c2 0xb840158231045a 0x1c4214840107fe) (w 0xf5c1e087708057 0x39405a808f07f2 0x8b418fc15502ea 0x844000812d0482))) (q (q (w 0xac03880d70852 0x1592000c0ef0226 0x6841d9402b80c2 0x12414e829704a2) (w 0x23411680e5005e 0x10a40008131047e 0x3bc38a813f0226 0x35e05187828003)) (q (w 0x12414e8297075d 0x1c741fd80b501ca 0x134171848302be 0x10a4116811301ae) (w 0xad206bc13f0266 0xcdc2ed804d0cb2 0xbc0248303052e 0x7ac07283f90062)))) (q (q (q (w 0x4fc07780d7011a 0x10a4118822d0226 0x4b418f40318146 0x44c03880310262) (w 0x8b40778715027e 0x621480010462 0x1232018c1610d39 0x3bc2c840018002)) (q (w 0x6000848d0186 0x2024c5910919 0x1f5c24140018da2 0x4dc0d6874a80e3) (w 0x25c24182050882 0x30c07580e9009e 0x30c2ee80ef08b6 0x1d2a06bc11301de))) (q (q (w 0x2d4102814d0646 0xa5e1fc83f70166 0xc7e26883230265 0x10a4116802f01c9) (w 0x10061bd874a8647 0xc7c00483230482 0x1d6c33b808f07f6 0x14ac0ec81cb052e)) (q (w 0x2cc28083fa852f 0x8040ff823f0482 0x10a406b82970456 0x1cd2000c001027e) (w 0x30c02440d783d6 0x7041bd81fc852f 0xc8e1f28330863f 0x10f60c081790e01)))))) (q (q (q (q (q (w 0x1bcc29c823708f1 0x609f800101de 0x4fe24186d301d9 0x67a000c001094d) (w 0x425c444180c2 0x112e17185da8003 0x28c2464453891a 0x140633c813288ff)) (q (w 0x66a29cc4530905 0x153e214822d04aa 0x153e2a7821b0a15 0x15a42a7804d0bb5) (w 0x14e424680ef0146 0xcea2a7c0ef023a 0x120c22584ff89fe 0x12fa225c6f30a1e))) (q (q (w 0x143c07785638ed2 0x1a743a045658de6 0x8bc115816104aa 0x10a407785910186) (w 0x4742a78539091a 0x95608a856501de 0xc0c1fd86b70801 0x5c42af44018676)) (q (w 0x3bc200454f8c7e 0x1bf40994401885e 0xfec1fc814d0012 0x7fc28280b3014e) (w 0x157e29584290402 0x95408a86f30802 0x1006214854e84ab 0x158a12ac2550001)))) (q (q (q (w 0x1596287854f8de6 0x15922eec7490265 0x408a80ef04aa 0x2d605a81f28003) (w 0x1cd2000c0010971 0x1dc41ad87710782 0x7ce096815502ba 0x956026871d0f7d)) (q (w 0x1f3a2b2c37706d1 0x4cc3ec848304aa 0x188a0f9c1f303a6 0x7cc2dd83f905ee) (w 0xb8c24141f3863a 0x3bc0f9845a84ab 0x36c06c822d0e2a 0x49e2148001024e))) (q (q (w 0x1c54026854b0f99 0x82c3ea41f381de 0x138407781f30662 0x13fc07784a700e2) (w 0x71c38a831d01de 0x49c0fb81270002 0x1c4089832e80e3 0x36411540718002)) (q (w 0x366197842901b6 0x1d6a038c00100e2 0x3bc2dc40db85ee 0x1c406d8715063a) (w 0xa422d40db8002 0x1f6c089807101de 0x364000832f01b6 0x45419740298002))))) (q (q (q (q (w 0x625c80010052 0xed2014c27d0631 0x1c6168837b0382 0x36629f868108c9) (w 0x36e29f84ad08d1 0x1d6a093c1bb0af1 0xdbc39a83fb05e6 0x7de04d86c683e7)) (q (w 0xcc213ec36f0ab1 0xa0c1c9432f8416 0xfc4135864a8663 0x82c0fc81350602) (w 0x123425380a3060a 0xcc20fcc4e1097e 0xfa2198c42902ca 0xc8413043e9846e))) (q (q (w 0xfa423c4261864a 0x70429282048643 0xfa6344845a864b 0x14e2232c4830936) (w 0x178c24d44ad81de 0x44c27fc6f30972 0x12b600080ef095a 0x116a292c0c701d5)) (q (w 0x7e425c45398f12 0x7e625384ad0a22 0x120a256c0010935 0x144625680ef07d2) (w 0x85c0e384dd0b01 0x3bc288811308f2 0x7120fcc4ad03f2 0x4f40f144ad829e)))) (q (q (q (w 0x137e26f842689bb 0x7e6253871503f1 0x176a288c6a90409 0x954246853f8206) (w 0x120c027858684ab 0x10a40f9822a8a97 0x40c21b85508ab3 0x69c2a580c30ab2)) (q (w 0x956241825508b6 0x152e22d81030fb1 0x12f41f087c7084d 0x152c081809e8aa3) (w 0x27e22d848304aa 0x40c21b86eb0cb9 0xafc062826084ab 0x12fc2b18305012a))) (q (q (w 0x13c081843708f2 0x27c22d82550906 0x40c21b865c812b 0x39c0228620813f) (w 0x4cc11f808d07f6 0x1c41b785790376 0x27e04f831d05a2 0x3b2062c1bb0c31)) (q (w 0x11403342618206 0x7e404f8254857f 0x1f2c25f409f812a 0x152e241818b04ab) (w 0xcec21384130ae9 0x10dc25f83050416 0x40c2ed854b0206 0xcdc04f84e1091a))))))) (q (q (q (q (q (q (w 0x594141803e8827 0x15c39680088a97 0x16ee3aa80088ab3 0x8022f9c1030be5) (w 0x101425e461983e6 0x56c11644058976 0x34406785ba82b7 0x177612085dc8b77)) (q (w 0x7227bc63909ed 0x7c053805b028a 0x84610884f6803b 0x2402080570a95) (w 0x13de29584bb0c72 0x13da2a5c4290c51 0x109a108c3a30422 0x1f1c21b84f78f92))) (q (q (w 0x8aa2ddc5bb0c47 0x152c21481d90bba 0x120c10885bb0c46 0xd8401087588423) (w 0xe5415a878f00ce 0xb401d82d10662 0x34c26480570072 0x7e4214852b0db2)) (q (w 0x84424183a30206 0x8604a8413013e 0x1bac21b8321097d 0x17ca069c1030f8e) (w 0x84401080d30186 0x8604a8413013e 0x74190c52b0011 0x132200ec413012a)))) (q (q (q (w 0x72c11743318db2 0x7419881650496 0x27c10881030852 0xe8c01080950826) (w 0xbd403a401d8906 0x29c2e280bf0172 0x167c15a4075803e 0x1e7c117803d06c2)) (q (w 0x10dc21481d90c26 0xc8402b852b0dd6 0x74069810300ea 0x254209809f0422) (w 0x7619b802103f2 0x86214824102b5 0x119203ac1eb0265 0x35204ac103086e))) (q (q (w 0x31204fc003000a 0x40c14b40b985a2 0x7c15f8234818b 0xc7431640d38012) (w 0x10405780df017a 0x23408180d30006 0x8c39583f8815f 0x2205ec2350c42)) (q (w 0x15e057805700b6 0x1143cc85d901bd 0x15c0038167017a 0x49c099808d0852) (w 0x25419b807105a2 0x15e062801d03f2 0xcb4146803f0011 0x5e406e80e3011e))))) (q (q (q (q (w 0x19c035801f02e2 0x7bc39a403f8086 0x19e0f780e680b7 0x188404ac4cd04d1) (w 0x38c3e280de815f 0x23c01280c0818b 0x34e31080af04ca 0x49e161839d0b81)) (q (w 0x56e04f812d01a6 0x84631085ab01a5 0x16b40ff83c103c5 0x15e40e28149025e) (w 0x1fc26d41e38e6a 0x84416181e2846b 0xcb20adc09f02b6 0x19c39a41e385ee))) (q (q (w 0x23405e87990bb2 0x2e416880710266 0xe4016803302b6 0x7e4214823501aa) (w 0x1e52016c057003a 0x188405780d3011e 0x19e09681270067 0xce10884d10065)) (q (w 0x2361d984ad075d 0x23414c829d0189 0xce03380330586 0x9a4165802300dd) (w 0x37c071808f02f2 0x18841fc81e30086 0xfe2ac803e8047 0x21c3c2817905a9)))) (q (q (q (w 0x8c13382c5007e 0x23c17b80e08047 0x91c1fc831704d2 0x31201fc0bd0c42) (w 0xfc16280450ce6 0x7e401680330046 0x8e19b8057003a 0x13fa016c14b0409)) (q (w 0x8e011801d0206 0x120c0c582550919 0x126a019c48d0a7e 0xce27080330d3e) (w 0x4ca01fc1030899 0x161c064812b03ca 0x61c1d184bb0736 0x98404b80a1064a))) (q (q (w 0xfc0d081870766 0x120c24d83e905a2 0x8c0198103086e 0xf7434f4033803a) (w 0x132201fc49b097e 0xcc01f4057890e 0x7619b801d0046 0x12e2011c4030935)) (q (w 0x7042ef401d803a 0xfe06780088067 0x1142033c4290d31 0x16da043c1090222) (w 0x82c25b408d8732 0x23c07340a18916 0x3161cc85c0817b 0x3261d881810db5)))))) (q (q (q (q (q (w 0x34e123817f01bd 0x10a41c781730e65 0x4261e8873481ab 0x8aa016c02d017d) (w 0x2fe1e4879f0102 0xfda093c04d0569 0x74253412b87a2 0x52e07b8474803b)) (q (w 0x1884062c5450189 0x56e1b783fb061e 0x4ca0bfc1810761 0x78e0a7818782e2) (w 0x79607b810108a1 0x10a40f381ef0789 0x47608e858e83cf 0x7e620183ff0941))) (q (q (w 0x84637885eb0265 0x92211ac0f308f5 0x454077844b00b6 0x10bc19e424b803a) (w 0x92c0c083b3057a 0x97c07781150de6 0x12e400e811d003a 0x7bc2dc844a8497)) (q (w 0x1bcc0f28249085e 0x92c0e181790d42 0x114a125c4b9003a 0x15ec12c81c303ca) (w 0x92c00e84830972 0x95612281328497 0x7412580010421 0x600082488497)))) (q (q (q (w 0x6fc12f8259022a 0x74125812d025e 0x126c171876e8497 0x1a2c12a857a84c3) (w 0x4740f2826084ab 0x1adc3a5855e84c3 0x98612a82610422 0x153a15fc1e50ac5)) (q (w 0x98415f42c583ca 0x92c12a86f3023a 0x4542784255803a 0xafe059825a84c3) (w 0x19dc05986130b8d 0x5241fd83f7040a 0xb2e096812f029e 0xb2c12c800104bd))) (q (q (w 0xb12000c12d025e 0x95413080010b2a 0x12e4217801d0496 0x3f423440018906) (w 0x3dc231401d8206 0x70c092424b81fa 0x17f212ac25b04b2 0x12fa162c68302ee)) (q (w 0x1b342b542cb87ba 0xb8c2f642d588d6 0x408c82e388da 0x96c0778339030a) (w 0xce40c2800104aa 0xce437985b885ef 0x90c0f786f30eae 0xbdc19c81850002))))) (q (q (q (q (w 0xcec18185f08643 0xeca192c2f70462 0x1bcc192432d8e7a 0xbdc19c8133048a) (w 0x7a2192c3210046 0x1c5c19c8133048a 0x6140008321064a 0xbdc3a082f70672)) (q (w 0xc9637985028643 0x419086a10495 0xbde17b8339030a 0x6f4190c11904bd) (w 0x61400082e28663 0xd8617b83310672 0x5240a786130ecd 0xdec390438f825e))) (q (q (w 0x4379833b0672 0xce417b8361030a 0xf143798756878b 0xce40c2800106c2) (w 0x40407e844e86c3 0xd841258331078b 0xce40c2800105ee 0xbe404942f7894e)) (q (w 0xc62049c0dd01c6 0x4642c742f987a6 0x3f40fb84ae8663 0xf3c18c83fa83ef) (w 0x12f439a836f0cae 0xb2c1f083390856 0x1452058c0b103ee 0x7fc2a2831904da)))) (q (q (q (w 0x1d9c1fd81eb07a6 0x7de39a836f0662 0x17da1b0c0fd0f11 0x26c1b0845b0232) (w 0x1bcc35083390de6 0xbdc05841198672 0x160c25e40b1849a 0xfa636384ae86c3)) (q (w 0x95208cc1190675 0xdbc3b381ef03ee 0xe8c25d41f78e6a 0xc1c07e811884ab) (w 0x93417b85828233 0xe8c30684ba87ff 0x1f1c12682f7084e 0x112412a84268807))) (q (q (w 0x2c412682f70046 0x104c09784dc8827 0x100c1ff81198232 0x492058c1190162) (w 0x92412d8259037a 0x6f4190812d025e 0x9140c0832c8233 0xcb61de842a8643)) (q (w 0x1d9a1dec4110855 0x1cdc3b343ff86de 0x104e0e584468807 0x7da21bc1650729) (w 0xfec17983190cae 0x7de215836f0e6a 0x6fc223c3730db5 0xcb41fb444b825a))))))))) (q (q (q (q (q (q (q (q (w 0xcb609e837703fe 0x114e09982430495 0x1bb2232c0b108d9 0x1a840f444878af6) (w 0x7a623284870672 0xce408c8789089d 0x119609e8205012e 0x119424382610491)) (q (w 0x2c40f4812f025a 0x113c08c845283d3 0x96c12f81790672 0x1a2c099411981de) (w 0x70c229c1e504c3 0x3bc12d825f02f2 0x40412f8119037e 0x40605881e901de))) (q (q (w 0x96a08cc6a104ad 0x187c1fd41e9848a 0xafa0fbc36f03ee 0xfec3b3840303de) (w 0x15ba15fc36f0e6a 0x17bc3ed4403814a 0x10aa080c1010606 0x119612682f70ba2)) (q (w 0x97c12d81790f49 0x12862c08478890f 0xcb420985050265 0xcb6306840d03b2) (w 0x1834196835b03ed 0x93417b8339030a 0x2c605884710202 0x1d8c23080970f11)))) (q (q (q (w 0x160c35b82bf023a 0x93417b81010162 0x3bc2f2824a8163 0x8ec1c7813283ef) (w 0x92e12d825f0472 0x7dc125859d08f9 0x40405880ef01ee 0xf9c2c187c88163)) (q (w 0x93417b81010162 0xbdc306825508ca 0xd92058c101049a 0xe5207bc13d029e) (w 0xbcc18c41018ea2 0xafe183846c83ef 0x5fe0dc817f04b9 0x8217bc40d0f19))) (q (q (w 0x103431e402181a2 0xcb6207875e860f 0x14ca1c7c07b0ddd 0x4bc33c446587ba) (w 0x134613287ae895b 0xc7a26dc0ff0d79 0x10b41f6431f825a 0x137619a87b687db)) (q (w 0x4ca16ec26505b9 0x2c425c44ff82ee 0x48c09082e28a07 0x1212171c0ef0a06) (w 0x1f02242c1850892 0xf8425e450386de 0x14ce27882108a57 0x14fe1a985bf0635))))) (q (q (q (q (w 0xccc29f82cd095d 0x116c07c846c8667 0x152e07c84508a7f 0x130e26283250985) (w 0x152a262c7c709ed 0x182a27bc58501e2 0x96a2a5c34f061a 0x7a42ff454f85c6)) (q (w 0x2c42a784b90666 0x13141d282e309e2 0xb3438383508667 0x8c421183cd095e) (w 0xe9412d80b10972 0x1462211c4c505c6 0x9a4056862506be 0xc3421184b5098e))) (q (q (w 0x3c05380250182 0x474278824903da 0x5e425c853309e6 0xccc058825b04be) (w 0xb8c26283a50746 0x97c0bc8261097e 0xb8c278833304b6 0x96c02d83fe801f)) (q (w 0x137a007c2e3001e 0x96165800f0b06 0x960128449001d 0x5e41af85190265) (w 0x16fc3d985770a2e 0x1bfc27782cd06a2 0x13c401284850966 0xb8c058854f0892)))) (q (q (q (w 0x75c004400f801e 0x2b6182849c804b 0x17b2060c07b0151 0x8d422e411d80a2) (w 0x13b424141ed83ca 0x98612284fa846b 0x120c171c1b50df1 0x117a007c00f061b)) (q (w 0x90c3d44333809e 0x121609787c28847 0x91612281a904b1 0x128a1dcc3cd0771) (w 0x1e439240ad815a 0x8a225ac2010152 0x13163a581ff0322 0x436234810d08ad))) (q (q (w 0x15720a5c1030295 0xf432444c7881a 0x6c409b819889bf 0x1f6041807c89f7) (w 0x1cba041c08105cd 0x43c227407f80fe 0x41c22b410f8222 0x11aa043c08708ea)) (q (w 0x2643b9410781f6 0x11ae02684e28223 0x1a7228bc36f0c3d 0xdbc1b2854f8292) (w 0x36c24445598ee2 0x157635f83b281b7 0x114607f80f508a1 0xf161e2877908dd)))))) (q (q (q (q (q (w 0x11e2081c103094d 0x3c4234455f81ea 0x3ec23140f188ea 0x11bc085845c88c7) (w 0x10641d9410b821e 0x12941d084aa821f 0x12ec1d084ae8ac7 0x15ee08184b88adf)) (q (w 0x7060e081bb0265 0x118a2adc55b04bd 0x3fc22c40f581ea 0x1e1c2544463894a) (w 0x6dc16c414b8296 0x42c08684a885b3 0x3c607a80f08217 0x129a07ac5a7084d))) (q (q (w 0x554099410d8862 0x4b4223458583a6 0x161e20a8668888f 0x8b611685850455) (w 0x1d1c31d8039007d 0x165621784b08b0b 0x161a2b2c1390ac9 0x4ca01fc415007e)) (q (w 0x57c00440218042 0xf7c1f184ca882b 0x124c1ed849487bf 0xe8426443db87be) (w 0x443ae43df896e 0x132e07985248927 0x2722c3c1b50905 0xb7c17f409d883a)))) (q (q (q (w 0x13e42918556883b 0xd940a481328b3b 0x102c1dd859d0db6 0x167639a83f307a2) (w 0x1b1425584e3092d 0x6c418f81bf0906 0xf4421583350266 0xfcc36d81a10b3a)) (q (w 0x122218fc4310e6a 0x184c234826b013a 0x4cc0a481bf06d2 0xc54181831f0862) (w 0x1cd41f986db07a2 0xfcc27c85570a46 0x1cd41f986910e6a 0xc7e1a5825e813b))) (q (q (w 0x12f42f0809d0bdd 0x10c608d81e8813b 0x189c099839b0cdd 0xed414a86e70aae) (w 0xdbc25687010f4e 0xe9c2de448989a2 0xedc24442d385a6 0x1a441de4489813a)) (q (w 0x2741db85ef0692 0x6d424443bd86de 0x8e4285838e8913 0x7fc09d80a90266) (w 0x1adc315874b0402 0x48c0778538892f 0x120c09084970eee 0x122404e83b7077a))))) (q (q (q (q (w 0x4060b081008913 0xdbc207854f0ded 0x134602680ec892f 0xc44357801904e1) (w 0xd4a271c5ab0aca 0x1c6c39a45238f66 0xc00380a88a9f 0x17040be85788acb)) (q (w 0x16761cd870082fb 0x1ba2cfc7b306a1 0x1be02280df016e 0xd52013c27f004d) (w 0x2205bc11f0afa 0x8ba06fc44100be 0xaea08fc1d700f2 0x5041b541d78d2e))) (q (q (w 0x9fe166817c845f 0x402219c2bd0865 0xcd421486e90c12 0x16a60a285a88203) (w 0x199a2dbc6210b55 0xedc1fd812f0cee 0x6c424145b986f6 0xdbc34883f48b77)) (q (w 0x171e14682848b7f 0x1a3221bc40f086d 0x1a9a2e8c1ad0d62 0x36406d45dd800e) (w 0x177e1b785b081b7 0x179600e80fb0951 0x126a2f5c10d084d 0x1dfc23745ed8942)))) (q (q (q (w 0x17c608684a9091e 0xa2e1c6828b0b79 0x1b5a2f9c407084d 0x3ec12945f7835a) (w 0x16c4139836284a7 0x182e19a84ae8bff 0x1c8a050c0a10949 0xdc196854d03ce)) (q (w 0xd6434180670202 0x432080c161066a 0x10a436e432d84be 0x1d3c26282588c47) (w 0x131611c874d0852 0x189e102862f07f5 0x109a314c2d10765 0x7c036462d89c2))) (q (q (w 0x68c2a5401f80b2 0xdcc1da405989e6 0x5600a827080db 0x2fa279c43d0bed) (w 0x2fe20681d303ce 0x74e075804d09ad 0xd9a0f3c1430881 0x11060ce83b50556)) (q (w 0x152e1af82a90769 0x6741b382730029 0x9ce1b9813900da 0x15d202cc11700b1) (w 0xdbc0fe43678416 0x6742b980148aeb 0x5609987230a26 0x15522b9c24d0bd5))))))) (q (q (q (q (q (q (w 0x9d615b82b904ea 0x19a2aac5610219 0x8c410c45f786b2 0x184e0a086128433) (w 0xc022afc55f094d 0xcd41a8430188fe 0x6c435142cf859e 0x1e603c86448c6b)) (q (w 0x5840cd814909ad 0x18ee19a80008c73 0x2a231ec3890569 0x6b4099463f8842) (w 0x72c27d81990c8b 0x742f2846e8c93 0x17961b78368803b 0x1b3a325c52b084d))) (q (q (w 0x7642804657881e 0x1d1409945018396 0x130a32cc6b70396 0x8c428781d90162) (w 0x1d02261c483047a 0x196410d84c309f6 0x4ca261c6b70a02 0x2209bc4c5026e)) (q (w 0x8e42098165071e 0x4dc21481330a52 0x8042e2813d026f 0x130c0ff84290a0a) (w 0x104e214873082cb 0x792261c1af0e09 0x984077825f0366 0xaf41d944c581de)))) (q (q (q (w 0x10bc0c081a9067a 0x1dbc2394327864e 0x9142a6804d064e 0x6a40b28259098a) (w 0xcf60268524864f 0x97c2a6847b01de 0x12740d48259048a 0xcda193c165064e)) (q (w 0x6d41d980b30e7a 0x13160c283f9046a 0x11ca282c7ab0401 0x3bc25080ad0b2e) (w 0x90c25c81650a1e 0x141404b81b504b2 0xcdc1d38068815b 0x1594133804b098a))) (q (q (w 0x2cc0138319024a 0x2b433d83f906f2 0xd4282812f064e 0x6d412c81ef0486) (w 0x4ca013c185046a 0x130c09940358e32 0x2c2013c027064e 0x120c025c4b9085e)) (q (w 0x1e8c0be4027804e 0x15b403e879e80d3 0x4963c48454815b 0x10ea193c31507f5) (w 0x50436f80030d72 0xe9e091868486f3 0xbcc29684f90631 0x10ee39a85ef0af2))))) (q (q (q (q (w 0x134a250c55707f5 0x18fc185872d0032 0x1ec007852707f2 0x11dc36285248987) (w 0x10bc3c544c58236 0x96c0e180ef077a 0x81404b851904b2 0x9640598320877b)) (q (w 0xef409981b90aaa 0x81403d852707f2 0x14921dec42b03fe 0x128c230847d009e) (w 0x46c09180ef085a 0x146412d404f8a1e 0x1ecc0dc813308fb 0xb3402784ef06a2))) (q (q (w 0x97a027c3bd0a1e 0x9621dec47d0e4e 0x2cc09981b90642 0x10ac03d852707f2) (w 0x130c3c54321801e 0xc8428c82590386 0x81404b83bd01de 0x10ac02780b103fe)) (q (w 0xadc1c2864c809f 0x1d940038063040b 0x1cd41e985450b82 0x8041b780170bde) (w 0x18e21581c301ae 0x18e031805b04b1 0x1c9c12c843d0265 0x18c02d825a8643)))) (q (q (q (w 0x13410240638642 0x14541af83af031e 0x10ac24181a10386 0x143c166841f026a) (w 0x172a0c7c063001e 0xd7c159828f070a 0xb340c787b90766 0x13c031800f0a1e)) (q (w 0x3a027c4830856 0x112434e40638a1e 0x13c408d8063095a 0x13e0278541037e) (w 0x63e07781230989 0x3c102c42d096d 0x97c02d8726801f 0x63c02dc4f104b6))) (q (q (w 0x13c24c8483001e 0x12c42ca80b0801f 0xb8c241804f001e 0x3bc09082d4801f) (w 0x3c19a842304be 0x3c18f8026809f 0x168c07782d48163 0x2c41d9818104ba)) (q (w 0x3c01383350862 0x3bc08d82d48163 0x2c409984f10ed6 0x3c0138335009e) (w 0x108c2658476809f 0x120c22c81330d8a 0x6d40dc81c3037e 0x9c19a8499009e)))))) (q (q (q (q (q (w 0x7cc0ff400f801e 0x160c1a48164809f 0x1adc027824b0a0e 0x2cc0fb40b1801e) (w 0x17bc39a863704f6 0x8e4306850b071e 0x2c43158133026e 0x1adc280813b0402)) (q (w 0x18c007824b009e 0x4ec1c780a88163 0x4cc0e581ff0402 0x872059c6b70e82) (w 0x4bc3a281bf0e7e 0x484215840f0166 0x2c600786b70162 0x1d0427d821f0855))) (q (q (w 0x14cc00780b10a16 0x182c0b240b1801e 0x2c600780b10167 0x2c42c180b3001d) (w 0x5cc03c400f801e 0x13440cf4079823e 0x11d407984568163 0x99c31240b388a2)) (q (w 0x47e244810c8237 0xfa09bc15d0cad 0x10342c2403f881a 0x596206822c8277) (w 0x9ca037c11300dd 0xd741c841138362 0xe6c34680370762 0xde0d681590332)))) (q (q (q (w 0xffa0c0c7410219 0xb34169418f8262 0x7de1f0830083e7 0x116a013c02700c5) (w 0x3c031c46d023a 0x9c091812101de 0x80621684be823b 0x8d210ec42d08c1)) (q (w 0x47400782a10d8a 0x8b41d38026845b 0x8b402a8482845b 0x10b4251422d801e) (w 0x9ce08e85608497 0x97c23e81a10d51 0x8d41d2822d0492 0x96c007811d04e6))) (q (q (w 0x47412d422d823a 0x474278822d0e82 0x8b42118132845b 0x9cc08e84f1004e) (w 0x4761c5836a804f 0x964116c43d0ae9 0x12e025830c8493 0x9a139c1230b1d)) (q (w 0x25c363405b80b6 0x6d424180ef001e 0xe94362851100b6 0xa840d081b50906) (w 0x9240258273001e 0xec365400f804e 0x4cc1b98694804f 0xd6401dc4290df6))))) (q (q (q (q (w 0xecc36583928097 0xe6c0ac8037035a 0xecc0f183ae806f 0x16e36083990516) (w 0x10a4033854703c1 0x34e06980e083c3 0x17da070c11504c1 0xa441c6415982b2)) (q (w 0x19120f1c429053a 0x37c0cf42498362 0xf1434581ec81bf 0x1aac0b180de833f) (w 0x1abc3b08141014a 0xe3427f839481bf 0x1904336834c84e7 0xb3408d85bf0d22))) (q (q (w 0x2208dc36f066a 0x19c213dc40309b2 0x1172149c2f10526 0x21c23d84a9020a) (w 0x3360d880cc810f 0x15c2082c3d10d85 0xa4c1fd42b3880a 0xc543cd42d386de)) (q (w 0xb56077845101e2 0xed2171c76d0935 0x120c1b981b1002a 0x56096812f0966) (w 0x129a05bc2db016d 0x116a097c46d0412 0x782180c4a701fe 0x78611486a50782)))) (q (q (q (w 0x15e2083c1070949 0xa542bc42298b0e 0x99c062430d8e02 0xc7e2258726818b) (w 0xc8633e870904d1 0x19821c2c3050865 0x73c124438d86de 0x2b60ec80ac871f)) (q (w 0x1f1c1fe85a706b2 0xe942f543918046 0xd44160834e8727 0x4742d286de8583) (w 0x73c3cf411d8716 0xe562cf84ee8717 0x11021ccc52306a1 0xe6e1b981390362))) (q (q (w 0x135a1d3c1910db5 0x15fa008c0170022 0xd4a1dec161081e 0xe0a1ffc33504ea) (w 0x44e089863506e6 0x44a201c1a3016d 0xf40eb41138362 0xdbc38941d78576)) (q (w 0x101608a87188577 0x15e41b782ab06c5 0x108e0a786628557 0x936126810d0efd) (w 0x1be2218c00f094d 0x11c21c7c761071e 0xacc25e4433885a 0x6d406482588567)))))))) (q (q (q (q (q (q (q (w 0x110622484bc8193 0x11ba224c6e10979 0xd6c2ac4451885e 0x61422cc09d076e) (w 0x10bc260810d001e 0x1174216805688bb 0x47c2994057830a 0x43402b842d0992)) (q (w 0x127202bc42f0982 0x15c0a9845d885e 0x11be278810c88c3 0x84623782110219) (w 0x3c10884590495 0x15c0a98185021a 0x11bc108846088df 0x103620684bc8423))) (q (q (w 0x43423081230249 0x844077805702a6 0x143c090843280af 0x3bc3c44125821a) (w 0xefc18344338422 0x1cd42ac813306b6 0x1adc287800f0896 0x15e02b8185021a)) (q (w 0x15c091811f0439 0x15e108810d0866 0x47c091c42d0929 0x123a1dfc10d001e) (w 0x3c1df8433885e 0x28c02b43bf821a 0x130202bc211077e 0x3c2194211885e)))) (q (q (q (w 0x26409143bf821a 0x47c092821d0f12 0x266086800f01de 0xe5c1bf412384b6) (w 0x96e08f825e824b 0xdbc2ac812b06b5 0x10bc23d437f801e 0xc7c09283b08867)) (q (w 0x106c1b7855906fe 0x143c086800f083e 0x49602b81850422 0x84609280990659) (w 0xc7e19a82cd0729 0x49410880cb0219 0x84616682b68197 0x61400784590249))) (q (q (w 0x10b4264432d821a 0x4940e18122872b 0x43406581bf0302 0xf261e484bc8247) (w 0x15c0d0841f00a5 0x43406581c3043a 0x11ac13a4053865a 0xcd416684ef06a2)) (q (w 0x48c1258053040a 0x70c04c832d072a 0x43409280cb0342 0x181425e40538a06) (w 0x70c16d839880af 0x14e02982008133 0x12e2065c1bf0ed5 0x66a029c053085e))))) (q (q (q (q (w 0x14c11a4123867a 0x14c2c34125821a 0x13a42284205821a 0x3bc1b7830d0a6e) (w 0x6d40cd804d0402 0xefc08680530906 0x120c08681b504be 0x120c0da825b00a6)) (q (w 0x876100810d00a6 0x6d410e80310301 0x8040298483021a 0x60621d82008063) (w 0x10cc018858108b9 0xefc08a80a304b2 0x49404e818101de 0x81408683b70402))) (q (q (w 0xc410a845c813b 0x47c1df82590462 0x804086841b024a 0x27425e821d02a2) (w 0x4340298483036a 0x109a029c62d0063 0x1b94099409d8062 0x4560d28639021b)) (q (w 0x1a6a08fc6550979 0x8fc04480dd0536 0x2ca06ec131019e 0x37607780dd04be) (w 0x6942bf808105f9 0x18c4099408b8116 0x404240412582fa 0x3d2080c3350ac6)))) (q (q (q (w 0xcd42b781818062 0x67439c81868403 0x120c27181410a3a 0x15619a804d00aa) (w 0x9440d0879d0875 0x129c1658031046e 0x80623c855f0402 0xf740758055097d)) (q (w 0xb8c19a855f095e 0x10a41008359015a 0x3ae018858880ab 0x8560118205895e) (w 0x1c7409981cf0b51 0x13ac1bc87bb0f2e 0x15410a84830282 0xd642148335015a))) (q (q (w 0xea42de40558402 0x1ab437182e704ce 0x10a400286f50286 0xea40cd41cf86b2) (w 0x99c0b185490b7a 0x7ac0ea84450012 0x12e1ac84290096 0x99422281eb0075)) (q (w 0xd64214804b0b5e 0x1b9c0f9870a8077 0x1e7c00385f70322 0x73c3dd803b05de) (w 0x10a419a82150906 0xdcc099403b86b2 0x73e1ac80bf026e 0x1b8c2ff814900d9)))))) (q (q (q (q (q (w 0x2fc09b81cf0266 0x1b441ac83350076 0x120a01dc20100aa 0x17419b4055819a) (w 0xf042eb41378002 0x8de1a385ee843b 0xea125c0310b91 0x78211dc2410476)) (q (w 0x10a40ae823b0efa 0x5e403941e1866a 0x3ec227417982f6 0x2042ee425181fe) (w 0x1dd40f782fd05d2 0x20613381310122 0x2461ac81f30b5d 0x2040e4821708f1))) (q (q (w 0x44c0488133097a 0x15bc1d28483006e 0xd0c21484af091a 0x13e4132834b068e) (w 0x2043b741f3866a 0xdc08980910266 0x116c2b7830100a2 0xd0c21483a50906)) (q (w 0x13e4132834b068e 0x126c0f9800f066a 0x109a040c335095e 0x81a0f9c0310596) (w 0xb601680bb0ca2 0x8dc011808103e5 0xeac01385088103 0x10a404581a50bce)))) (q (q (q (w 0x5841a38343066a 0x22e0898132804f 0x9e27c8037004e 0x2ee04083350852) (w 0x13b425580ff0bb5 0x1441a580bb0922 0xe9424183a108b6 0xb5c04887c68177)) (q (w 0x8dc27080bb084e 0x3d40188429066a 0xc411b84e10176 0xe9401384828123) (w 0x182a013c3350852 0x173c26340918122 0x29c052800909ea 0xb5c27c808f005a))) (q (q (w 0xec1a583470686 0x24404081d9001e 0x274013856e805b 0x1f1c3058081066a) (w 0x9e11b802d0f92 0x9c218825100c5 0x9e16d860b0122 0x17ca016c1ad0e75)) (q (w 0xd6408240638062 0x23e0ea84bc8103 0x12f2048c3d10979 0xf1c25e40a58786) (w 0x2ee20584bc814f 0xf5207ac3590979 0xedc1eb4113876e 0x75627384bc834b))))) (q (q (q (q (w 0x12f211bc3b706b5 0xeec25e425b8782 0xa6e018833e84eb 0xfba16bc0310675) (w 0xc41f842e98062 0xcb601883ea85fb 0x105a172c3b705c9 0xedc208433b8062)) (q (w 0x7660ec84bc867f 0x12f21a1c3cf0979 0x76c25e41dd83ba 0xd1e2c684bc83b7) (w 0x12f21a5c5b50979 0x10fc25e43598bf6 0xde62f084bc86b7 0x150a1cac4cf0979))) (q (q (w 0xbb425e43ab8062 0xbbe17784bc85db 0x12f21ddc5fd0979 0x18c425e43bf888a) (w 0xf0e33284bc8783 0x146a1e3c6c30979 0x181c25e43cf876e 0xf562d784bc87a3)) (q (w 0x12f21ebc7550979 0xc423243eb8e92 0xbde17b84bc87df 0x12f2183c3070979) (w 0x1e7c25e43f18d5a 0x9f613e84bc8817 0x136a208c6830979 0xedc3e444178062)))) (q (q (q (w 0xb1616284bc8837 0x12120fcc3b703f1 0x1fc25e441f876e 0xf6e1db83da80ff) (w 0x12f201fc03f0979 0x59425e413b8276 0x63e1db818e82cb 0x12f2129c03104a5)) (q (w 0x184c25e40bf817e 0x10b637184bc884f 0x14ba095c12b0979 0xc4325442f8062) (w 0x42425e4433876e 0x104e20984bc8213 0x1d9a21dc3b70f8d 0x1a425e443f876e))) (q (q (w 0x11161db852a80d3 0x12f20acc1590979 0xedc2a84105820a 0xe2c25e444f8062) (w 0xc8619084bc8717 0x472056c0ad0979 0xc428f411d876e 0xe3e1c784bc88a3)) (q (w 0xc61db80310565 0x12f2092c1250979 0x12c25e41018202 0x73e0e784bc8097) (w 0x12f201dc03b0979 0x8ec25e421d843a 0x7860f084bc8477 0x142a040c0810979))))))) (q (q (q (q (q (q (w 0x127a116c1b5045a 0x472159c4990742 0x1f6c25c411d8282 0x22604480e4876f) (w 0xaea22cc3870975 0xd9222ec6bb0322 0xe1c19f4365874e 0xe9e1fe809c867f)) (q (w 0xe8c241446187b6 0x177c20d83a708cb 0xcfc0af839f04c6 0x11641c3823702ee) (w 0x47422e8460867f 0xe1c19f823702d6 0x2841f643a782ee 0xe9c1d083df079a))) (q (q (w 0x47422e83db08b2 0x8dc0b5836506da 0x9640bb8387067e 0x8dc0b583650752) (w 0xe1c19f816d043e 0xe3c0b440a182ee 0x4760bb8387081a 0xe1c1fe856f00a5)) (q (w 0x13fa08ec0a1023a 0x10340b480cd0212 0x5dc08e839f052a 0x11fa050c3870142) (w 0x374076809709fa 0x24111844709fe 0x5ac026805d0326 0x137c15b85a102da)))) (q (q (q (w 0x10a41cf82c3051e 0x2860508177070e 0xd206ec3970675 0x97a01ac68b04c2) (w 0x7c01f411d81de 0x88e011809c82d3 0xf7a130c5f90be9 0x1392147c09d05fa)) (q (w 0x4dc349419f833e 0xb8405342fd8002 0x1de03b83c88677 0x2219fc1b70619) (w 0x6dc00f806b0082 0x10617582e4803f 0x8da172c3cd0755 0xdc045436582c2))) (q (q (w 0x1e5a01bc4290ade 0x6640ce8161046e 0xe1e11b83628117 0xd960f383650b65) (w 0xe5e2ef85170999 0x8a6259822907bd 0xcca11ec23d04b9 0xb9a12ec48308ca)) (q (w 0x384099433384ce 0xe7e1e683ec81c3 0x16e05d861700b5 0x153424e833d08f5) (w 0x13b4077874d048a 0x54420442458a16 0x90c23d80c70246 0x112c3a08133093a))))) (q (q (q (q (w 0x6d427680ef0982 0x31e122850b0462 0x71c115823106cd 0x84c19141238646) (w 0x546104824d0baa 0x84e202868b01c1 0xdcc35183830d29 0x9163a086d48487)) (q (w 0x672126c34304d1 0xf7404e433d8362 0xe0e013842a86e7 0x7ac03a81e103bd) (w 0xa140e7859883bf 0x102c0ef83bf04ce 0x3d405d850d0856 0x50c0a28395029a))) (q (q (w 0x77e00180050892 0x2ec07a804b0815 0x23c177870a8097 0x56403381330322) (w 0x9c19a804b000e 0x3d405d86b30882 0x77c2248395029a 0x1fc03b80e48097)) (q (w 0x240f180d503b6 0x19c14285c70712 0x19e05d80ad0b32 0x38c072811705f5) (w 0x4cc01e86ce80ef 0x19c003838b04e6 0x3d405d83350076 0x3c0ef8395029a)))) (q (q (q (w 0x1104224804b0282 0xbbc0ed8008807b 0x1b0425083588097 0x1c17380f50176) (w 0x9a41368277050a 0x2ec07a86c10822 0x154c3874067807a 0xf436083210822)) (q (w 0x2ec03382ed04ca 0xb1c145406781ea 0x3561368642811f 0x5360f78173048d) (w 0x2941ac83f307a9 0xf407a80bb0e1a 0x1400d8710814b 0x1c3413881e10792))) (q (q (w 0x16ac1a68133077e 0xf407a80bb020a 0x1c341ac40a5814a 0x15c13180a5814a) (w 0x2ec04780d50b7a 0x15e1dd803d01ea 0x16f419a82a50699 0x15c13383c305da)) (q (w 0xf407a80bb0776 0x73c0ce859880af 0xc35c801b0752 0xf41a6827107aa) (w 0x15c1c4855304ca 0x2ec1e182ed00ce 0x23e05d838301ea 0x9a414c82950149)))))) (q (q (q (q (q (w 0x2960478057007a 0x102c056800702cd 0x5240c880750c2a 0x180413b86e7077e) (w 0x5dc01e80f50176 0xf6047806700ae 0xf405283350881 0x5ac0568602807b)) (q (w 0x159c2d5405782de 0x24a033c6b3028e 0x1dc1a281a3062e 0x3c056814d0076) (w 0xd1c0ab842b00ce 0xbc20582e703d6 0xefc00180070072 0x5040b740038a1a))) (q (q (w 0x68c01d402f815a 0xdd41348401053e 0x4b40bb81750c2a 0xf4017802702d6) (w 0xe409c81648073 0xd1c1f882210436 0x1434144840b05ce 0xf4001802f0856)) (q (w 0x7743118132805f 0xf6201cc07f017e 0x5b409881770b82 0x1402b81390072) (w 0xc2158027005e 0xea001c3bf007a 0xbe2098345090e 0x47c01786ff0345)))) (q (q (q (w 0x20c00286df0006 0xf419a82ed05ce 0xc2ec83468007 0xe1768027007a) (w 0xcf2002c23f0f25 0xddc21f402f8272 0x15e0a081d28073 0x7fa033c1610229)) (q (w 0x16b409e866704b6 0x1b203bc6d100eb 0x5242d5861f0552 0xdec21680f5072a) (w 0xa6a047c18100db 0xe8c0474093857e 0x1dc241806d0976 0x12e42db809280db))) (q (q (w 0xec415e8027052a 0xdec03681b1019a 0x3bc38c810280db 0x11b203bc0270972) (w 0x68a047c4a701f6 0xc541fd835506fa 0x1dc2bd80938076 0x1b40778719011e)) (q (w 0xc542ad809280ef 0x14fa049c001004e 0x24c047825f037a 0x1b603680ef00ee) (w 0x94423480f908ad 0xcd400a818080ef 0x4f43138368811f 0xf94047409386ee))))) (q (q (q (q (w 0x23e19a8093091a 0x23a052c24b0919 0x3d41e8408f807a 0x35601e85a6819b) (w 0x1e42081c7d30275 0x30c0334105839a 0x19e2ed8591009a 0xa6a088c2090221)) (q (w 0xc4c0d141158546 0xca4163411f8582 0x45c08f8353069e 0x19e2078066823f) (w 0x4e00d80130569 0x5e200dc40d0159 0x106c1cf40ad8262 0x4e60518674825b))) (q (q (w 0xf041a5807d0d1d 0x58c02f851c80fb 0x4ee0a0854e80bf 0xcd425780230725) (w 0x18442e9413d801e 0x1a4c180845b00a2 0xb2c257813d0906 0x1cb419a800f028a)) (q (w 0x5c00c85e480a3 0x3aa00bc0510ba6 0xcd410240518876 0xdaa075c4450876) (w 0x51400c8011046e 0x81c0e582488023 0x3ac241808b0022 0x460a28017066a)))) (q (q (q (w 0x4600883d7002d 0x114a00bc1f90139 0xf1407781e909e2 0xce427281e50672) (w 0xdbc0c781fc8033 0x3ae1b384a68117 0x114c0d581a909c9 0x3bc38c811d0366)) (q (w 0xf8c228411d8002 0xf8c00b413d891a 0x33605d80cc802f 0x120a07fc0ff08bd) (w 0x10c406d4145836e 0xaac0cd40db841e 0x16c20a6c1b508ba 0x55e19a82370dfe))) (q (q (w 0x11e4253859b0971 0x7bc25a878082b3 0x6b424141678852 0x5be0aa848282d7) (w 0x11420b9c309097d 0x5cc23641758836 0x5de3b0848282e7 0x5e6214864707f1)) (q (w 0x5ca0abc36f02ad 0x9c09241738cb6 0x83c298408f811e 0x66e25f800f094e) (w 0x12320d5c26b03ed 0x1dcc24d41ad841a 0x6b429841bd891a 0x126a0cdc4bf0336)))))))))) (q (q (q (q (q (w 0x10c410781cd849e 0xb7c17b41cf897e 0x83c29e83ef0796 0x66c25f81cf0862) (w 0x14c0e7c00f003a 0x138411140538046 0x77607a853a83a7 0x7360e780d90399)) (q (w 0x54624681510935 0x1234221826b03b9 0x66c25f8777035a 0xab42ae41df839e) (w 0x14ec064835d033a 0x110c232826b036a 0x6b424684a70976 0x73c19b8777097e))) (q (q (w 0x14e0ef81cd00a6 0x48a0cec1cf0919 0x1ddc25f819d0ad2 0x73c06c80530852) (w 0x33421b81d481b3 0x77405f826f055e 0x12fc246820d01ea 0x73c0cd83370eee)) (q (w 0x73c270818100a6 0x59401584f4819b 0x112c37981b50e82 0x15bc25d82d708ca) (w 0x36406684a703be 0x12e40cd817300a6 0x14c2029c4b901fa 0x123400784bf01b6)))) (q (q (q (w 0x12fa066c053007a 0x14c01e80cd05ca 0xcd42b78174819b 0x40a06cc053019a) (w 0x93c15940fd87d6 0xdcc00a85630206 0x80419a80110b4e 0xacc06181228207)) (q (w 0x2742b1824f0baa 0xcd406d8103091a 0x12fc1ee84290b4e 0x366066805301b2) (w 0x36404e80fb0ac5 0x12fc1ee85a7066a 0x27206cc053019a 0xdb414740db8cfe))) (q (q (w 0x27425984830192 0x169c19a80db041a 0x5cc06684bf07ba 0x11b402980d9001e) (w 0x32608a80ec80a7 0x1f2066c237072d 0x36e02980d98852 0xa04141804b04d1)) (q (w 0x10a407a82c50c3a 0xd0c2a2404b871a 0x4560be81038e6a 0xcdc06d813300a6) (w 0x36e029844f00da 0x1f6214807d0265 0x14c06d806900da 0x5c424940db889e))))) (q (q (q (w 0x1be43b0807b0152 0x36c368407b8d5e 0xfda0b8c2230247 0x30c0bc82eb0052) (w 0x24411183070ad6 0x1a6c347402980a6 0x23c18383410692 0x14c014803b0446)) (q (w 0x272014c123089e 0x90429a40918246 0x4bc2cd84790646 0x57425384b9091a) (w 0x5cc11180910b4e 0xa421481330246 0x14c227806d01b6 0x1cc02385568123))) (q (q (w 0x8ec1a083490616 0x24401d8171011e 0x14c03680290266 0x3043b04029889e) (w 0x49c07640478d5e 0xebc30e826d0702 0x71417984d50632 0xdbc04587350bde)) (q (w 0x14c1c6804700a6 0x12ea039c3370136 0x1cc023808b88ca 0x14c19b838d0052) (w 0x120a039c0530b72 0x11c047c425042a 0xa403983350022 0x23c053031e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(1,9224389974080586752114),(2,9224214309501433757843),(5,96768164479022),(6,515043509127709532471063355532),(7,1581239),(8,123710024900743),(9,936862535503896711),(10,128656686260335),(11,102262299803703),(12,9664471073),(13,124257364795506),(14,123158188458017),(15,515035952750991587235421364366),(16,8228090128972100378763),(17,1523835),(18,842273747645841542),(19,15101321425),(20,8228112631573181104153),(21,113811266068615),(22,129204361732262),(23,11745435790),(24,128650981564526),(25,13892919441),(26,869290946088640665),(27,1004415978682310767),(28,136901278638195),(29,1013432524591038578),(30,15772426354),(31,6936818041062914310258),(32,14564352115),(35,552179292823634142527758794777),(36,12214075418),(37,75264303245141838254153842),(39,136901748514982),(40,64878904205359),(41,16644825240),(42,136903157686318),(43,8670811988390865797146),(44,123709957578905),(45,1058470171004797042),(47,1058459724167897227),(49,64878904459323),(51,1058448728513765408),(52,136904298569842),(54,136904164319346),(55,4462667441652123926058495919726737),(56,136903090577553),(58,136901479964786),(59,105563317993505),(60,9224214310602019102867),(61,100617059410072),(62,9187482952041118367858),(63,1126024162059640946),(64,136904969724018),(65,14228807835),(67,1008911880117420065),(68,66497856869814173953056908),(69,15704899695),(70,129206375022737),(71,113262181335151),(73,136903023583401),(74,136903694909644),(76,1013431974902366353),(78,8188248174),(79,12483518599),(80,16846266539),(82,12214812782),(83,1126034061355532402),(85,12215058583),(86,66498742295524109997809816),(87,136903426408601),(88,788223404418531350),(89,105563586428961),(90,73752481730196617297141913),(91,1013430876128878737),(92,7637731257222756966542),(93,16846250098),(94,66498779238544706291048588),(95,1017936123883069554),(98,136904969937101),(99,1053965471060451424),(100,4095614081911188881430),(101,123708011520153),(102,136904902819955),(105,544751652587908354480348020884),(106,15100502130),(107,16711590067),(108,1121518915044155506),(110,130300316123196),(111,8670902060383414198406),(112,7121253956603356618905),(117,864757652935598112),(120,105563586494497),(122,15772442738),(123,124257096310953),(126,842273746169413746),(127,1053921484755968033),(128,68010305465973705980895296),(129,136903225106546),(130,837770147146129523),(131,927847086555775009),(132,16711590002),(133,1008911879848984609),(134,75564763618942042261110926),(135,1062963865631285280),(136,517949695235383321),(137,136355885252723),(138,136903090610290),(140,869291496381350045),(141,136904970084559),(142,8265145753851923275809),(143,1013431975841865881),(146,1121515068431073394),(149,136904768397426),(150,1116959235759734840),(155,1008928922346332303),(156,531487981908189222),(157,136901480063151),(158,12214755438),(159,7600923345158597246998),(162,11879456814),(165,123158188490785),(166,9187532515278868455599),(168,102266795728921),(171,1121524965177024627),(172,123158188490840),(173,136904969937049),(178,6936818041063652671602),(179,606658023764186392093990781062),(180,34563741446456073095415040207144231026),(181,11879686190),(183,102815948431406),(185,1245273),(186,16643940462),(187,12282380334),(188,9187482970184066965658),(190,16711811245),(191,127556302250144),(195,98967926169768),(199,16711524467),(202,100067437764751),(207,123157450194977),(209,123709890822301),(210,134704402956403),(213,109413621719128),(222,837769593967018006),(224,12081045649),(233,136351925583982),(235,8634076139426088837262),(236,102816619585650),(237,100617327632498),(243,113811198918791),(246,123155772473377),(249,16643997806),(258,113257885909039),(264,1013431975842234510),(265,106114617417881),(266,113262180876335),(267,3959832605),(268,851247403742085146),(270,1103510017045618802),(273,12483215470),(276,8634013088481213874287),(278,16711688367),(279,124258102993071),(282,12953321518),(283,15705333875),(286,869297544232173725),(289,129204428857513),(290,8670839012187721556136),(293,8188182583),(294,1121531011081502834),(297,35737819283481),(298,15704383535),(301,134705409581170),(302,1053937979980898319),(304,15839543497),(314,138005152817266),(316,16711819465),(317,824258249356419210),(318,9187537008431457484914),(319,136904298848429),(329,127558181658824),(331,12215083040),(341,1121520565922168975),(345,1053955574985515066),(349,136904902574251),(354,129206173671538),(356,136905037045961),(357,2031735),(359,1013430876330262673),(361,16711917768),(362,75263934238194521875161121),(363,53332488683552),(364,13490315409),(366,1008923428546789520),(368,102816485367922),(369,12483526683),(372,545000433883217976),(375,1126024165952209010),(380,75264672184532410771611800),(382,1008928923218813073),(384,12886081569),(387,1121511768487010418),(390,16711786672),(395,16711753881),(399,123708951101600),(400,129207180558450),(402,1008892086559072316),(403,136904768757913),(406,545000433883349080),(407,545000430460395570),(408,12953297041),(409,14161649810),(413,9224471030625125965938),(415,136902956408977),(429,136903694917746),(432,14899699826),(434,932347938948046963),(444,136904298897522),(447,1121524963029196974),(450,114907086069792),(451,128658431328371),(453,9224389950988023382130),(454,136903090692231),(455,12282355826),(456,1499259),(458,129208187142258),(460,1013431975909130400),(461,124258706907305),(475,16644833369),(476,4501550554418946785330),(478,1103511113872875695),(483,1121530463406276722),(487,75564763627949240576204915),(493,136351656632435),(495,1117021364273741935),(500,113252852039702),(506,16712106200),(511,8302030243050049241230),(513,8301953677454981931153),(522,842269349062525062),(523,35738154819601),(524,97311141617696),(525,16643973235),(526,116006396297238),(527,837770147750289523),(528,136905574064281),(529,13289005225),(531,102816619552882),(535,7919722543),(536,1499200),(537,8188223598),(538,8707800018038217441312),(540,136904365695145),(541,1007731),(542,16711655597),(543,136904768389235),(544,15772401778),(547,15704916137),(549,15705055401),(550,35738087718944),(551,942190),(558,1121524965243740331),(561,927847086018904097),(562,11677851755),(575,1490967),(587,138005420925097),(601,128656685785135),(614,16711876809),(620,100617059246215),(622,9187491980133442781341),(624,16644489335),(626,123158188392481),(629,127558516924591),(630,12953444512),(633,1126036808591073453),(635,85772108693537),(636,15101231313),(638,100617260753046),(640,1121499123834839212),(641,16712032481),(645,12953551023),(646,16779059407),(649,13288988841),(654,100617059385486),(656,842269348726947979),(667,136904768585881),(668,79167991578646),(671,10201727009),(674,14228791503),(677,1004416529713201319),(683,136904298930380),(684,1121524965243797678),(686,8634013077484957196454),(687,12886179873),(688,12953428128),(689,1053955575388168256),(692,10402136086),(693,2147696665),(695,15705161839),(697,67078129041473),(699,128658431516880),(700,16711811248),(701,15033958433),(702,123709622419609),(707,12953460782),(709,130307899949224),(711,12953321617),(713,15168102569),(718,136904969683117),(721,123708011675801),(723,1917051),(725,16711876777),(728,127558517113032),(729,124258706907271),(732,16711491699),(733,11879653422),(734,9224435015574619799756),(736,16712040656),(737,1126002723126591515),(742,128658431410380),(744,127555094290574),(748,136904902942928),(749,3691249678),(751,136904365949128),(753,9186915448453109080096),(755,792729753094414482),(756,544971292999417881),(757,105561304514670),(758,102265050628118),(759,2040024),(760,8265006136216093720636),(767,127558517137614),(772,8228094636420488208523),(773,15101321294),(774,15772401851),(775,15705178313),(776,10133700622),(779,1126029114627186893),(780,136901748514966),(781,119303521828929),(782,136904365957321),(783,127558517203150),(784,136903761952921),(788,129756265054353),(791,119310837670039),(793,8265006121918751506464),(794,11745444009),(797,122609439457433),(798,71637525718743957326094478),(804,6899906540717217235110),(806,128658431410379),(807,1121524964304478412),(809,114362162716832),(815,124258706972807),(821,9224218816400804126867),(829,136904768463029),(831,1053955574717079606),(834,106114617442449),(835,96218677125262),(838,96218878656654),(846,136904902574249),(848,106115557032093),(855,12282355862),(858,119310904795302),(861,16711958694),(872,1491063),(877,128658431148204),(883,127558450053296),(888,106115422920864),(889,15033663581),(891,138004280074406),(897,1013431976714764500),(908,106114617516192),(911,1017928428643729551),(916,12953485489),(922,2040052),(923,1121523862846480534),(926,941366132379713688),(928,106115557187752),(929,106115422871720),(933,842273747646120104),(934,106115422871725),(937,1017926777765748870),(944,12282380463),(952,1121520564244431016),(953,517946396499173398),(955,12215058455),(957,127557241798801),(968,837770148085809267),(974,16711950489),(976,544971292999606304),(982,8338932737844887019686),(984,1121520017173348512),(986,127557241938065),(990,1126029113016328365),(992,136904970141921),(1001,103916399558813),(1007,136904835498156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4cc025807b0115 0xcdc029806d01b2 0x1b406c813300d2 0x11e0148053008e) (w 0x11e0238151094d 0x932025c10900a5 0x1cd2039c61d0502 0xe340e5807b82ce)) (q (w 0xe4099409180a6 0x2a201cc0530122 0x246214807980f2 0xd8c11b87bd0b39) (w 0x5f41b782a9054e 0x14c19b84290072 0x1ec0994039808e 0x140400883350126))) (q (q (w 0x24430c407b80a6 0x14c01c801100f6 0x19c2464039808e 0x24601c804700f7) (w 0x24e39a82f90bdd 0xc6417a81d10109 0x5e41e780090082 0x18742b480530852)) (q (w 0x1ddc0298091046e 0x11c1b280390156 0x18d40994041866e 0x10e4099408582c2) (w 0x14c0208085046e 0x1dec22d4041808e 0x129c12981a1034e 0xe4029836f091a)))) (q (q (q (w 0xe60208483066e 0xe601c818f00a5 0xdc0ab83bd0e69 0xa401c8335008e) (w 0xe94305404180a6 0xe401480410906 0x13f403c81328073 0x10a40ec80d9071a)) (q (w 0xc1a020c05300da 0x1ddc0298173083a 0x2162b4816480f3 0x8c412086330be1) (w 0x1ddc03c8133010a 0xa421281730082 0x14c01c806d008e 0x3d425d4041866e))) (q (q (w 0x4ca00dc4650036 0x10400d8079022a 0x1b40238029084a 0x6e19b80530072) (w 0x19ec0718083060d 0xd242ab829d0266 0x1764034837906de 0x1b401e81250b82)) (q (w 0x6c01d8029804e 0x6e02980470072 0x14c036807d0149 0x3201cc01d01aa) (w 0xd54188830b015a 0x13340d1400d8086 0x9c01c800d0682 0x3bc00e80f100ee))))) (q (q (q (q (w 0x14c227806d0036 0xe600e801a801b 0xe9424181b70af1 0x9c19a8077020e) (w 0x6c029800d0072 0x6e227804a801b 0x3d41628073078d 0x4cc368809d0b4e)) (q (w 0xcdc227806d0036 0x6e029800d001e 0x3c01cc0d50149 0x6e00d844f001a) (w 0x1ad41c08013028d 0x1dc41bf82790592 0x3c11680930bde 0x3419b80530b72))) (q (q (w 0xaa42ce83868027 0x4cc1b7817d0372 0x3402985b90026 0x1060258013866e) (w 0xbd4072809f028d 0xda42e8835b05e2 0xab42a2873d0306 0x6e40bf83b10552)) (q (w 0x1b41b7817d087a 0x12ea021c00f00a6 0x13cc023c46504fa 0x10c0298429001e) (w 0x6c00680410266 0x14c009806d066e 0x10634684828027 0x14c009850302ad)))) (q (q (q (w 0x10c01e82288087 0x6c0098027066a 0x11b4006805307ce 0x25c0b180b0801b) (w 0x15c01285c28027 0x9ec3c8836502c2 0x40a0842900be 0x148424d401b801a)) (q (w 0xac428e818704f6 0x13ac11787ad029e 0x40a0801b046e 0x1ec24d401b801a) (w 0xcdc00d800d0002 0xcdc00d848c804b 0x1bcc00280088087 0x3a406183cf05ae))) (q (q (w 0x434214800d0002 0x3a42ed80c3009a 0xe6c1db80430146 0x9411b85b30852) (w 0x6c24d800d0002 0x37c006401b866e 0x8dc20c87ac804b 0x13640a08431004a)) (q (w 0x129a012c00d0002 0x90a021c4bf0f42 0x10c246404b8362 0x12e419b801b004a) (w 0x13c09d87908037 0x56c00640258282 0x6aa021c3370036 0xdbc2f783630606)))))) (q (q (q (q (q (w 0x6c0128043046e 0x1200dc00d0002 0x15ec00d4005819e 0x1a1c2a5863c8037) (w 0x6dc16882fd0c52 0x96006800100ba 0x2e400f800702d9 0x7e006868705a2)) (q (w 0x6dc16c808d0805 0x443a94043801a 0x71c1dc4053866a 0x4ec3b08357097e) (w 0xdc212843b00a6 0x113c25783a50906 0x126a01bc01b066a 0x12fa029c77300ce))) (q (q (w 0x11fc029820b0f3a 0xe942418037091a 0x34253856f095e 0xde227801b066a) (w 0x12bc1d280430905 0xdc2af83010ade 0x6e227801b066a 0x12c12282e30091)) (q (w 0x3c0068213036a 0x3840f640378036 0x340778719033e 0xdc021c0ef0d0a) (w 0x48427640378036 0x6c01b804b801a 0xb8c0078048806f 0x6c00680498426)))) (q (q (q (w 0x8dc00d839b0e86 0x31c08e8337006e 0x12c01b801b001a 0xf84102401b8036) (w 0x6c21d863b0906 0x194c099401b801a 0x10c00040378196 0x6c0844043801a)) (q (w 0x15e00d838e80a7 0x174202ec00d0002 0x4cc0be836f055a 0xbc158851280bf) (w 0x126c3d084be805f 0x17602e84a7091a 0x6c036805300bd 0x17400680538002))) (q (q (w 0x9400f405d866e 0x3bc19b800d0002 0x3427281370abe 0x14c19b401f80ba) (w 0x1240004025801a 0x7c021801f001a 0x10e00d8426803f 0x1bcc2af83b705ad)) (q (w 0x12fc182832c8093 0xa1c19980a70796 0xda41d6836d056a 0x9bc030802b0286) (w 0x8fc07a8609007e 0x10a405f82e1000a 0x12400f804309c2 0x34000801b066e))))) (q (q (q (q (w 0x79c33580088057 0x8409981550482 0xcdc214802f0056 0x1240068001003e) (w 0x142a010c4b9004a 0x7c00680010472 0xbc09940258042 0x34000874d004a)) (q (w 0x600f8021066e 0xacc2b187a107bd 0xcd402b848d03a6 0x7e00d8001007a) (w 0xf425982cb0bd5 0x419a80230036 0x2ba00fc01f0906 0xc541aa83290656))) (q (q (w 0xec08b8027003e 0x7e000800d0036 0x12ca010c00f0da1 0x6c0258483007a) (w 0x274012c001066a 0x7e011801f0042 0x35400f80430149 0x3f2010c01b0002)) (q (w 0x4600d80010022 0xf940518573027d 0x3540108011091a 0x401d801f066a) (w 0x9c01b40218036 0x1bc4000800d0242 0x3401081210057 0x4ca010c01f0002)))) (q (q (q (w 0xb7c1ce83cb0676 0x15f417f843505d2 0x68c10583550606 0x183c014801507be) (w 0x10940138429007a 0x28c00681170202 0x7c01d8011091a 0x419a8021004a)) (q (w 0x8c052401f8036 0xa601181f28043 0xc9c1aa821d0005 0x8401483150842) (w 0x9c00d800d0852 0xe00f80ef0002 0xd740cb807f0bcd 0xed42ae806f00d6))) (q (q (w 0xd5405b81b7008a 0x158c0d180ff0043 0x34214803d0c1e 0xec00f80ef004e) (w 0xe8400083350036 0xbe00183a50906 0x12cc0d180210905 0x34214803d0c1e)) (q (w 0x6c00f80ef004e 0xbc2318001066a 0xcd4001803b003e 0xe2001c01b0002) (w 0x6c01d80030022 0x1f4c0b440118002 0x3fc00a8021836e 0x3bc013800d007a))))))) (q (q (q (q (q (q (w 0x419a801b003e 0xbe1d284830742 0x12cc00a80210905 0x7c0778027001a) (w 0xf400083350036 0xbc23180010036 0xcd400180110202 0x6c000803b003e)) (q (w 0xf9401282228003 0xe000800f091a 0x400f80ef0055 0xe22080018006) (w 0x157c07d805908d9 0x22006c001094e 0x136435781050026 0x17a423640118282))) (q (q (w 0x4625f849b0022 0x44009c7a10919 0x15ea008c4bf0936 0x44001400d801a) (w 0x120c253856f001a 0x461508029074a 0xa0c1c582c50265 0x1e05d80f5000e)) (q (w 0x9a413683710729 0x1c00481db05de 0x2ec2c9865f0c2e 0xf3406e400781ea) (w 0x561198391021e 0xf3411980dd021d 0x126c00a84be8037 0x5625f84b9070a)))) (q (q (q (w 0x12fc00a82cd0035 0xe3c00ac49b0722 0x11940f9401b895e 0x5400384bb0036) (w 0x129c00884af0722 0x126c25384bf0026 0x42154007801a 0x4e1c784828023)) (q (w 0x3bc08f82cf00ed 0x8c21940158002 0x16f42d5858a8037 0x3d405d805b0642) (w 0x16ac092401f8102 0x9613a842a8043 0x183c39a85df0002 0x17fa00fc007003e))) (q (q (w 0x7c1b783f5004a 0x186c00080070036 0x6c00f82bd0972 0x960958132803f) (w 0x9e06180d305c5 0x1232014c3e50445 0x8c125802b801e 0xde09a8138805f)) (q (w 0xe62ed818b03f5 0x84c236820d0379 0x3c07484bf05c6 0x109401c403b8146) (w 0xec24181c90146 0xe624d802f0056 0xbc23284410975 0x96201dc0010072))))) (q (q (q (q (w 0x111c05185ed0d42 0xe401d8441036a 0xfa2015c02b0002 0xe61d2848b0146) (w 0x156201dc08b005d 0xf60078237029a 0x31429b87770a71 0x8b424187b5001e)) (q (w 0xf6015836f007a 0x120a01cc00f0071 0xbc01e8039045a 0x3c02340398056) (w 0xac01c802f045a 0x120c22084b2807b 0xf4116803f8002 0xae017802b0072))) (q (q (w 0x4f2017c3e500c5 0x67c0994039801e 0x97c0d781b30352 0xbc246403d81de) (w 0x47c239402f801e 0x115407c80f308ce 0xd423940438002 0x3bc07c80f308ce)) (q (w 0x62410c8256806b 0x3bc08c40478272 0xf9407780468093 0x11e007848d080e) (w 0x70c023804905c5 0xac01784830066 0xac00c84b88067 0x6401984ae8033)))) (q (q (q (w 0xf40178483074a 0x8d200cc49b0056 0x47c23c4033874a 0xc7c0e1853f042e) (w 0x3c24681c901de 0xbc01984af0002 0x3e00c802b01de 0x3bc02181c3063d)) (q (w 0xe6416d8454805f 0xe9424181b5006a 0x3c01c802f0932 0x401580ef0032) (w 0x3bc276803a801f 0x400784410056 0x662858482801f 0xae2015c0010131))) (q (q (w 0x41a8402f8002 0xd600082b68067 0x183201cc00106c1 0x4381403b8002) (w 0x10e0008058807b 0x75a023c0010f61 0x41cc40498002 0x600082108097)) (q (w 0x120a029c1610905 0x66424140578286 0x16e0c281c480b3 0x120a02ec15f0905) (w 0x65c241405f8282 0x18e0c9848280c3 0x120a033c1910905 0x13ac241406b8bce)))))) (q (q (q (q (q (w 0x1be31a848280db 0x120a039c6490905 0xb424140798736 0x1ee20a8482805b) (w 0x120a03ec5b30905 0x1174241407f867e 0x20e0c2825c8103 0x23a042c13b0905)) (q (w 0x61401f408b830a 0x23620f8482807f 0xca003c00f000d 0x137400a403387fe) (w 0xf4c3ef401581de 0x11b431083f907f6 0x4442368621012a 0x24600784a6811f))) (q (q (w 0x129a04ac6210bdd 0x1c062800f011e 0x11fc064408f8936 0x12e425785ef0606) (w 0x23c003801703ea 0x7403f8094802f 0x1c007801709ca 0x8c0478204802f)) (q (w 0x24200bc01707c6 0x16740d0849b089a 0x1cd2011c017000e 0x16740dd82dd034a) (w 0x2f4043407f82fa 0xb440bd82d30216 0x167421e82790a8a 0x5c003800f02fa)))) (q (q (q (w 0x4c403f802301de 0xdbc3e08007002e 0x12a00bc003000e 0x2ca011c2db028a) (w 0xdc35d404b8086 0x65401a4037846e 0x1fe1b785790c9a 0xa421280370935)) (q (w 0x9201bc017000e 0x40c1b7817d00aa 0x5c2b78007006e 0xa400b82550052) (w 0x1672012c48d002f 0x1aec099823702d6 0x17c0038085011a 0x4e0128013004a))) (q (q (w 0xd200ac01505a9 0x9b40174029809a 0x7040768093009a 0x105c22d82d10ef6) (w 0x129c119846d0136 0x4c1b7815b0936 0x6a017c00f000e 0x6e009802f04aa)) (q (w 0x6c00182550445 0x193401a402f8026 0x9c2b5403785a2 0xbd4168846d0252) (w 0x193c2e6835b061e 0x12e42f1831d0212 0xc007849b094e 0x9e003836f0036))))) (q (q (q (q (w 0x68432680290319 0x9c1b7830d0586 0xbc21284bb02a6 0x4c00d80030936) (w 0x19402d4003800e 0x8dc07b8001008e 0x46c2bc864d0aee 0x94007836f04fe)) (q (w 0xc16680070026 0x42403a81328003 0x1c012800104fe 0x19ec07340018006) (w 0x25409981f1008a 0xc5c2f787350526 0xb44038836f02fa 0x3c00e814b09ca))) (q (q (w 0xe00080ef000e 0x400180150121 0x7a000c007001e 0x244001c001001e) (w 0x8dc0168132801f 0x1b4042805f011a 0x4e1b78017091a 0x4c048808b0005)) (q (w 0x4ca00ac0070002 0x5ac2dd848d010a 0x17c02c401b802e 0x17fc07a867f0576) (w 0x244001801b0af2 0xe1b78001002e 0x54001803f001d 0x852001c0070002)))) (q (q (q (w 0x1c000801307c2 0x96c3178202801f 0x4cc39a81490846 0x8430f80250212) (w 0xde403484f90dce 0xdbc0008003001e 0xe0e88001800e 0x2003c2390001)) (q (w 0x344000400f80a6 0x5611280008027 0x200bc0cf0001 0x89c000401b8456) (w 0x7e10f8000803b 0x2010c16f0001 0xe4000402580ba 0xa601d8000804f))) (q (q (w 0x2016c6f70001 0x1d04000402f8e96 0xee24b80008073 0x201fc04f0001) (w 0x1ec000404580e6 0x13e11e8000808f 0x62000c0050001 0x161c34e80058072)) (q (w 0x4c00b80088033 0x1e00385a28013 0x1da009c0150021 0x5607780230096) (w 0x8e007844b0009 0x4cc0008325097d 0x8dc118802100f2 0x11c00d850d001e)))))))) (q (q (q (q (q (w 0x6007823700fa 0x3c005835f0091 0x2c030871e8017 0x8400786db0766) (w 0x6e1db81588017 0xcc01e80b50635 0xa3408980890036 0xd4143829104ce)) (q (w 0x18c033802d075a 0x28400f82610016 0x4cc01180250002 0x1f4023802100f2) (w 0x11c001800f046e 0x8403c813300fa 0x4b2000c00f046e 0x12fc24684a70416))) (q (q (w 0x28413085b106da 0x8c00782370022 0x8d400640018002 0x3ac246400381de) (w 0x741188039097e 0x12005c00100de 0x1232000c00100de 0x425f84a7065e)) (q (w 0xc1ed800b038e 0xe0098001804e 0x1392002c2970001 0x5c035400b802a) (w 0x54005814b028a 0x400280ef046a 0xbc0bb40018006 0x3c01082370b26)))) (q (q (q (w 0x1140bb40038002 0x9c000805f0006 0x9e415585de8003 0x4cc0be816b0082) (w 0x9c11b80810076 0x562001c0290022 0x24066807f059a 0x17bc18180d7003a)) (q (w 0x15c001867b0032 0x4411b802d0102 0x4013836f0052 0xc02f803e8007) (w 0x10bc25d40018002 0x1234000802907c6 0x1601480cc8007 0x1420d80510001))) (q (q (w 0xa425980308013 0x2400284b70002 0x10fc3088736800b 0xdc041400986de) (w 0xdbc0148009009a 0xc2278001000a 0xa425d400382ea 0x600080030746)) (q (w 0xe077858f03d9 0xcc4027819f0e51 0x2001c0ef0006 0x1c0994009801a) (w 0x10c29f400789ee 0xc7c01581bf000e 0x1400485610006 0x13800101de))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h45 h79 h92 h95 h107 h109 h115 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u43 := (R (R (R Z4114 u45 45) u107 107) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u62 := (R (R (R Z4132 u45 45) u109 109) u126 126)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 (R u62 Z3126 62) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),Z1881,Z4019,(R u65 Z450 65)⟩,⟨(R u15 Z786 15),(R (R (R u43 Z2195 43) u47 47) u171 171),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u82 Z1120 82),Z2732,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z184,Z1490,(R u63 Z3237 63),Z184⟩,⟨(R u43 (R u15 Z530 15) 43),Z1958,Z4062,(R u43 (R u15 Z530 15) 43)⟩,⟨Z822,Z2342,Z822,Z822⟩,⟨Z1182,(R u63 Z2820 63),Z1182,Z1182⟩⟩,⟨⟨Z275,Z1534,Z3445,Z275⟩,⟨(R Z617 u92 92),Z2039,Z4136,(R Z617 u92 92)⟩,⟨(R u115 Z961 115),Z2462,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u120 Z1227 120),Z2947,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z345,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3916,Z345⟩,⟨Z720,(R u43 Z2080 43),Z720,Z720⟩,⟨Z1064,(R u115 Z2636 115),Z1064,Z1064⟩,⟨(R Z1285 u81 81),(R u63 (R u43 Z3030 43) 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1400,(R u63 Z3139 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z491,(R (R Z1904 u97 97) u109 109),Z4035,Z491⟩,⟨Z793,(R u43 Z2233 43),Z793,Z793⟩,⟨Z1142,Z2736,Z1142,Z1142⟩⟩,⟨⟨Z194,(R Z1495 u95 95),(R u127 Z3255 127),Z194⟩,⟨(R (R Z560 u79 79) u107 107),Z1989,Z4070,(R (R Z560 u79 79) u107 107)⟩,⟨(R Z828 u79 79),Z2368,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1210,(R u120 Z2898 120),Z1210,Z1210⟩⟩,⟨⟨(R Z296 u66 66),(R Z1551 u126 126),Z3641,(R Z296 u66 66)⟩,⟨(R u15 Z630 15),(R u120 Z2043 120),Z4160,(R u15 Z630 15)⟩,⟨(R u82 Z997 82),Z2468,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1248,(R Z2964 u123 123),Z1248,Z1248⟩⟩,⟨⟨Z402,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3925,Z402⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R Z2116 u97 97) u107 107) u109 109),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1071 u81 81),(R (R (R u115 Z2645 115) u119 119) u123 123),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u82 Z1322 82),Z3075,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1447,(R (R Z3175 u109 109) u126 126),(R u65 Z125 65)⟩,⟨Z504,(R u98 Z1938 98),Z4045,Z504⟩,⟨Z797,Z2266,Z797,Z797⟩,⟨Z1156,(R Z2749 u119 119),Z1156,Z1156⟩⟩,⟨⟨(R u65 Z227 65),Z1500,(R u63 (R u62 Z3268 62) 63),(R u65 Z227 65)⟩,⟨Z565,Z2002,Z4105,Z565⟩,⟨(R u82 Z910 82),(R (R Z2379 u109 109) u126 126),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u120 Z1215 120),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1630 u31 31) u160 160),Z3896,(R u15 Z309 15)⟩,⟨Z652,(R u120 Z2047 120),Z652,Z652⟩,⟨Z1023,(R Z2485 u128 128),Z1023,Z1023⟩,⟨Z1267,Z2995,Z1267,Z1267⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1794 u97 97) u107 107),Z3938,(R u1 Z424 1)⟩,⟨(R u15 Z778 15),(R u98 Z2154 98),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u82 Z1103 82),(R u120 (R u115 Z2679 115) 120),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u82 Z1334 82),(R Z3096 u188 188),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1471 u31 31) u157 157),(R (R u62 Z3200 62) u190 190),(R u65 Z129 65)⟩,⟨(R u15 Z518 15),(R u98 Z1948 98),Z4053,(R u15 Z518 15)⟩,⟨Z817,(R Z2271 u107 107),Z817,Z817⟩,⟨(R (R Z1177 u95 95) u119 119),(R u120 Z2782 120),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1527,Z3317,(R u65 Z237 65)⟩,⟨(R Z612 u92 92),(R Z2009 u119 119),(R (R Z4124 u45 45) u109 109),(R Z612 u92 92)⟩,⟨(R u115 Z950 115),Z2435,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u120 Z1223 120),(R Z2934 u185 185),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z332,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3906,Z332⟩,⟨Z701,(R u120 Z2056 120),Z701,Z701⟩,⟨Z1053,(R u115 Z2525 115),Z1053,Z1053⟩,⟨Z1274,(R (R Z3017 u114 114) u126 126),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1836 98),(R (R Z3951 u45 45) u109 109),(R u65 Z443 65)⟩,⟨(R u15 Z782 15),(R u98 Z2161 98),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u82 Z1113 82),(R u120 Z2690 120),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1391 u92 92) u123 123),(R u63 (R u62 Z3128 62) 63),(R u65 Z24 65)⟩,⟨(R u65 Z452 65),Z1894,(R (R Z4024 u45 45) u109 109),(R u65 Z452 65)⟩,⟨(R u15 Z787 15),Z2223,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u82 Z1121 82),Z2733,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z185,Z1491,(R u63 Z3238 63),Z185⟩,⟨(R u43 (R u15 Z531 15) 43),Z1968,Z4063,(R u43 (R u15 Z531 15) 43)⟩,⟨Z823,(R u62 Z2343 62),Z823,Z823⟩,⟨Z1184,(R u63 Z2821 63),Z1184,Z1184⟩⟩,⟨⟨Z287,Z1538,Z3449,Z287⟩,⟨Z618,(R u120 Z2040 120),Z4138,Z618⟩,⟨(R u115 Z962 115),Z2463,(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R u120 Z1228 120),(R Z2959 u123 123),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1735 98),Z3918,(R Z347 u79 79)⟩,⟨Z721,(R (R Z2089 u33 33) u45 45),Z721,Z721⟩,⟨Z1065,(R (R (R u115 Z2641 115) u119 119) u123 123),Z1065,Z1065⟩,⟨(R Z1286 u81 81),(R u63 Z3031 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1401,(R u127 Z3161 127),(R u1 Z101 1)⟩,⟨Z495,(R u98 Z1932 98),Z4038,Z495⟩,⟨Z794,Z2261,Z794,Z794⟩,⟨Z1148,Z2744,Z1148,Z1148⟩⟩,⟨⟨(R u1 Z205 1),(R Z1496 u95 95),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u1 Z205 1)⟩,⟨(R (R Z561 u79 79) u107 107),Z1991,Z4074,(R (R Z561 u79 79) u107 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2370,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1211,(R u120 Z2901 120),Z1211,Z1211⟩⟩,⟨⟨(R Z298 u66 66),(R Z1552 u126 126),Z3706,(R Z298 u66 66)⟩,⟨(R u15 Z632 15),Z2044,Z4165,(R u15 Z632 15)⟩,⟨(R u82 Z999 82),Z2470,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1262,Z2965,Z1262,Z1262⟩⟩,⟨⟨Z403,Z1746,Z3928,Z403⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z2145 98),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1072 u81 81),(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u82 Z1323 82),(R Z3092 u188 188),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1453,(R u62 Z3187 62),(R u65 Z126 65)⟩,⟨(R Z509 u66 66),(R u98 Z1942 98),Z4047,(R Z509 u66 66)⟩,⟨Z814,Z2267,Z814,Z814⟩,⟨Z1158,(R Z2750 u119 119),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z231 65),(R u62 Z1504 62),(R u63 Z3270 63),(R u65 Z231 65)⟩,⟨Z598,(R Z2005 u119 119),Z4109,Z598⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2380 u109 109) u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1216,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z1216,Z1216⟩⟩,⟨⟨Z310,(R (R Z1631 u31 31) u160 160),Z3901,Z310⟩,⟨(R (R Z666 u79 79) u109 109),(R u120 Z2051 120),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1038,(R Z2486 u128 128),Z1038,Z1038⟩,⟨Z1268,Z3007,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1826 98),Z3945,(R u65 Z437 65)⟩,⟨(R u15 Z779 15),(R u98 Z2157 98),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u82 Z1107 82),(R u120 (R u115 Z2680 115) 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1337 u92 92),Z3111,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1478,(R u63 Z3232 63),(R u65 Z130 65)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1949 98),(R (R Z4055 u45 45) u109 109),(R u43 (R u15 Z519 15) 43)⟩,⟨Z819,(R Z2273 u107 107),Z819,Z819⟩,⟨(R (R Z1179 u95 95) u119 119),(R u120 Z2783 120),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1528,Z3318,(R u65 Z238 65)⟩,⟨Z613,(R Z2010 u119 119),(R (R Z4128 u45 45) u109 109),Z613⟩,⟨Z951,(R (R Z2458 u47 47) u176 176),Z951,Z951⟩,⟨(R u120 Z1224 120),Z2943,(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z333,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3908 u45 45) u109 109),Z333⟩,⟨Z713,(R u120 Z2057 120),Z713,Z713⟩,⟨Z1057,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1057,Z1057⟩,⟨Z1277,(R u63 Z3019 63),Z1277,Z1277⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1837 98),Z3952,(R u65 Z446 65)⟩,⟨(R u15 Z783 15),(R u98 Z2163 98),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u82 Z1114 82),(R u120 Z2691 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z3135 63),(R u65 Z25 65)⟩,⟨Z455,(R (R Z1900 u97 97) u109 109),Z4025,Z455⟩,⟨Z791,(R u43 Z2229 43),Z791,Z791⟩,⟨Z1129,Z2734,Z1129,Z1129⟩⟩,⟨⟨(R Z190 u66 66),Z1493,(R u63 Z3241 63),(R Z190 u66 66)⟩,⟨Z541,Z1985,Z4067,Z541⟩,⟨(R Z825 u79 79),Z2344,(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1187,(R u63 Z2826 63),Z1187,Z1187⟩⟩,⟨⟨Z288,Z1540,Z3488,Z288⟩,⟨(R u15 Z620 15),Z2041,Z4139,(R u15 Z620 15)⟩,⟨(R u115 Z963 115),Z2465,(R u115 Z963 115),(R u115 Z963 115)⟩,⟨Z1229,(R Z2960 u123 123),Z1229,Z1229⟩⟩,⟨⟨Z387,(R u98 Z1736 98),Z3923,Z387⟩,⟨Z722,(R (R (R Z2111 u97 97) u107 107) u109 109),Z722,Z722⟩,⟨Z1069,(R (R (R u115 Z2642 115) u119 119) u123 123),Z1069,Z1069⟩,⟨Z1288,(R u63 (R u43 Z3037 43) 63),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1404,(R u127 Z3163 127),(R u65 Z115 65)⟩,⟨Z497,(R u98 Z1936 98),(R (R Z4040 u45 45) u109 109),Z497⟩,⟨Z795,Z2262,Z795,Z795⟩,⟨(R (R Z1153 u31 31) u151 151),(R Z2747 u119 119),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1497 u95 95),(R u63 (R u62 Z3265 62) 63),(R u65 Z225 65)⟩,⟨(R (R Z563 u79 79) u107 107),Z1993,Z4077,(R (R Z563 u79 79) u107 107)⟩,⟨(R u82 Z906 82),(R (R Z2376 u109 109) u126 126),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u120 Z1212 120),(R u120 Z2904 120),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z300,Z1606,Z3854,Z300⟩,⟨(R Z643 u45 45),(R u120 Z2045 120),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u82 Z1000 82),(R Z2482 u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1264,(R u62 Z2966 62),Z1264,Z1264⟩⟩,⟨⟨Z404,(R u115 Z1778 115),(R (R Z3930 u45 45) u109 109),Z404⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z2148 98),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1074 u81 81),Z2647,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u82 Z1331 82),(R Z3093 u188 188),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1469 u31 31) u157 157),(R u62 Z3196 62),(R u65 Z127 65)⟩,⟨(R Z510 u66 66),(R u98 Z1943 98),Z4048,(R Z510 u66 66)⟩,⟨Z815,Z2268,Z815,Z815⟩,⟨Z1161,(R Z2752 u119 119),Z1161,Z1161⟩⟩,⟨⟨(R u65 Z232 65),(R u62 Z1510 62),(R u63 Z3271 63),(R u65 Z232 65)⟩,⟨Z604,(R Z2007 u119 119),Z4111,Z604⟩,⟨Z917,(R u127 Z2416 127),Z917,Z917⟩,⟨(R u120 Z1217 120),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u15 Z320 15),Z1646,Z3902,(R u15 Z320 15)⟩,⟨(R (R Z670 u79 79) u109 109),(R u120 Z2053 120),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1051,(R Z2487 u128 128),Z1051,Z1051⟩,⟨Z1271,(R (R Z3012 u114 114) u126 126),Z1271,Z1271⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1827 98),Z3946,(R u65 Z440 65)⟩,⟨(R u15 Z780 15),(R u98 Z2158 98),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u82 Z1108 82),(R u115 Z2681 115),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1341,(R (R Z3118 u123 123) u128 128),Z1341,Z1341⟩⟩⟩,⟨⟨⟨Z139,Z1480,(R u63 Z3233 63),Z139⟩,⟨(R u43 Z522 43),(R u98 Z1950 98),Z4056,(R u43 Z522 43)⟩,⟨Z820,Z2329,Z820,Z820⟩,⟨(R (R Z1180 u95 95) u119 119),(R u120 Z2795 120),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1529,Z3321,(R u65 Z239 65)⟩,⟨(R Z614 u92 92),Z2011,(R (R Z4130 u45 45) u109 109),(R Z614 u92 92)⟩,⟨(R u115 Z952 115),(R (R Z2459 u47 47) u176 176),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1225,Z2945,Z1225,Z1225⟩⟩,⟨⟨Z336,(R (R Z1656 u95 95) u128 128),Z3909,Z336⟩,⟨Z718,Z2059,Z718,Z718⟩,⟨Z1058,(R u115 Z2624 115),Z1058,Z1058⟩,⟨Z1280,(R u63 (R u43 Z3024 43) 63),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1839 98),Z3959,(R u65 Z447 65)⟩,⟨(R u15 Z784 15),Z2166,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u82 Z1115 82),Z2693,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1388 u92 92) u95 95),Z3124,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1393 u95 95) u123 123),(R u63 Z3137 63),(R u65 Z28 65)⟩,⟨Z486,(R (R Z1903 u97 97) u109 109),Z4032,Z486⟩,⟨Z792,(R u43 Z2230 43),Z792,Z792⟩,⟨Z1139,Z2735,Z1139,Z1139⟩⟩,⟨⟨(R Z191 u66 66),(R Z1494 u95 95),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R Z191 u66 66)⟩,⟨Z546,Z1986,(R (R Z4069 u45 45) u109 109),Z546⟩,⟨(R Z827 u79 79),(R u62 Z2345 62),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1190,(R u120 Z2897 120),Z1190,Z1190⟩⟩,⟨⟨Z293,(R Z1548 u126 126),Z3613,Z293⟩,⟨(R u15 Z621 15),Z2042,Z4159,(R u15 Z621 15)⟩,⟨(R Z964 u81 81),Z2466,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1235,(R Z2961 u123 123),Z1235,Z1235⟩⟩,⟨⟨Z401,(R u98 Z1739 98),Z3924,Z401⟩,⟨Z723,(R (R (R Z2112 u97 97) u107 107) u109 109),Z723,Z723⟩,⟨(R Z1070 u81 81),(R (R u115 Z2643 115) u119 119),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u82 Z1319 82),Z3071,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1413,(R u127 Z3165 127),(R u65 Z117 65)⟩,⟨Z498,(R u98 Z1937 98),Z4041,Z498⟩,⟨Z796,Z2265,Z796,Z796⟩,⟨(R (R Z1154 u31 31) u151 151),(R Z2748 u119 119),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1499 u95 95),(R u63 (R u62 Z3267 62) 63),(R u65 Z226 65)⟩,⟨(R (R Z564 u79 79) u107 107),Z1995,(R (R Z4104 u45 45) u109 109),(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z907 82),(R (R Z2378 u109 109) u126 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1213,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z1213,Z1213⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1629 u31 31) u160 160),Z3895,(R u15 Z308 15)⟩,⟨Z650,Z2046,Z650,Z650⟩,⟨(R u82 Z1009 82),(R Z2484 u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1265,Z2994,Z1265,Z1265⟩⟩,⟨⟨Z405,(R u115 Z1791 115),Z3931,Z405⟩,⟨Z777,(R u98 Z2151 98),Z777,Z777⟩,⟨(R Z1075 u81 81),(R u120 (R u115 Z2678 115) 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u82 Z1332 82),(R Z3094 u188 188),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1470 u31 31) u157 157),(R (R u62 Z3199 62) u190 190),(R u65 Z128 65)⟩,⟨Z512,(R u98 Z1944 98),Z4050,Z512⟩,⟨Z816,Z2269,Z816,Z816⟩,⟨Z1167,Z2753,Z1167,Z1167⟩⟩,⟨⟨(R u65 Z233 65),(R u62 Z1516 62),(R u63 Z3274 63),(R u65 Z233 65)⟩,⟨Z606,(R Z2008 u119 119),Z4112,Z606⟩,⟨Z948,(R (R (R Z2430 u79 79) u107 107) u109 109),Z948,Z948⟩,⟨(R u120 Z1218 120),Z2912,(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨Z330,(R (R Z1653 u92 92) u95 95),Z3903,Z330⟩,⟨Z671,(R u120 Z2054 120),Z671,Z671⟩,⟨Z1052,Z2488,Z1052,Z1052⟩,⟨Z1273,(R (R Z3016 u114 114) u126 126),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1828 98),Z3949,(R u65 Z441 65)⟩,⟨(R u15 Z781 15),(R u98 Z2160 98),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u82 Z1109 82),(R u115 Z2682 115),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1364 u31 31) u155 155),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨Z172,Z1482,(R u63 Z3234 63),Z172⟩,⟨(R u43 (R u15 Z525 15) 43),Z1955,Z4060,(R u43 (R u15 Z525 15) 43)⟩,⟨Z821,(R u62 Z2341 62),Z821,Z821⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2804 u114 114) u126 126),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1532,Z3327,Z244⟩,⟨(R Z616 u92 92),Z2029,(R (R Z4131 u45 45) u109 109),(R Z616 u92 92)⟩,⟨Z960,(R (R Z2460 u47 47) u176 176),Z960,Z960⟩,⟨(R u120 Z1226 120),Z2946,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z342,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3913,Z342⟩,⟨Z719,Z2064,Z719,Z719⟩,⟨Z1063,(R u115 Z2630 115),Z1063,Z1063⟩,⟨(R Z1282 u81 81),(R u63 Z3025 63),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1840 98),Z4017,(R u65 Z449 65)⟩,⟨(R u15 Z785 15),(R (R (R u43 Z2193 43) u47 47) u171 171),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u82 Z1119 82),(R Z2722 u181 181),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 (R u62 Z3125 62) 63),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
