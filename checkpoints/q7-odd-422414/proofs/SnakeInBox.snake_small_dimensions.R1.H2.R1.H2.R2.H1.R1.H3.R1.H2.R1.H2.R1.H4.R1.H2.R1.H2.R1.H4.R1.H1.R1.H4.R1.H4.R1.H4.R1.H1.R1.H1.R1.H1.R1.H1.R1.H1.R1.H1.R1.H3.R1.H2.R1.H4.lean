import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s228917 : Store4 := (node (node (node (node (node (lf 2113554) (lf 139103322218701) (lf 2113554) (lf 2113554)) (node (lf 12953460909) (lf 1135043461982863572) (lf 12953460909) (lf 12953460909)) (node (lf 14027399367) (lf 3375425) (lf 14027399367) (lf 14027399367)) (node (lf 119311441748119) (lf 1753174) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 5570453523) (lf 942179) (lf 5570453523) (lf 5570453523)) (node (lf 1396146674501828646) (lf 136905573990584) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14832771277) (lf 3408215) (lf 14832771277) (lf 14832771277)) (lf 136903762043093)) (node (node (lf 1946378259) (lf 7315497005) (lf 1946378259) (lf 1946378259)) (node (lf 136901614182553) (lf 8658067577) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728595) (lf 3228009) (lf 1728595) (lf 1728595)) (lf 51133398278219)) (node (node (lf 15101075617) (lf 134706483585203) (lf 15101075617) (lf 15101075617)) (node (lf 12953518256) (lf 3408159) (lf 12953518256) (lf 12953518256)) (node (lf 1089988771796639890) (lf 3187075) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 51133398294557))) (node (node (node (lf 13355901063) (lf 1843297) (lf 13355901063) (lf 13355901063)) (node (lf 1581233) (lf 70926621122665) (lf 1581233) (lf 1581233)) (node (lf 15638143177) (lf 3178821) (lf 15638143177) (lf 15638143177)) (node (lf 118211594469526) (lf 2031736) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 14161436819) (lf 196819158614054) (lf 14161436819) (lf 14161436819)) (node (lf 101167352135830) (lf 70926889492573) (lf 101167352135830) (lf 101167352135830)) (node (lf 5436432455) (lf 3539287) (lf 5436432455) (lf 5436432455)) (lf 123709622509721)) (node (node (lf 6107127827) (lf 15906480301) (lf 6107127827) (lf 6107127827)) (node (lf 12550815914) (lf 8658034753) (lf 12550815914) (lf 12550815914)) (node (lf 63228026216531) (lf 3244397) (lf 63228026216531) (lf 63228026216531)) (lf 1558296054712582170)) (node (node (lf 3691323431) (lf 2007157) (lf 3691323431) (lf 3691323431)) (node (lf 1679561) (lf 3178789) (lf 1679561) (lf 1679561)) (node (lf 6241820755) (lf 3359103) (lf 6241820755) (lf 6241820755)) (lf 68725987057741))) (node (node (node (lf 13758734477) (lf 1585337444088905808) (lf 13758734477) (lf 13758734477)) (node (lf 11289920815357093109778) (lf 13872528070710125199416) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 745547) (lf 3342661) (lf 745547) (lf 745547)) (lf 66526963769431)) (node (node (lf 5838675991) (lf 16712016073) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 14020102025498824769596) (lf 66524816023607) (lf 66524816023607)) (node (lf 1712209) (lf 3539291) (lf 1712209) (lf 1712209)) (lf 136904298930389)) (node (node (lf 121506840682651) (lf 1908913) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311925) (lf 3293443) (lf 68723839311925) (lf 68723839311925)) (node (lf 12470404365078758055954) (lf 3391859) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 120960977551514)) (node (node (lf 7046766631) (lf 13724936101522781667380) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 3309867) (lf 1630279) (lf 1630279)) (node (lf 14832836821) (lf 3473791) (lf 14832836821) (lf 14832836821)) (lf 123709890977997))) (node (node (node (lf 3422724115) (lf 123709823844560) (lf 3422724115) (lf 3422724115)) (node (lf 7852204085) (lf 136905641238713) (lf 7852204085) (lf 7852204085)) (node (lf 14027432139) (lf 3490127) (lf 14027432139) (lf 14027432139)) (lf 66526963769429)) (node (node (lf 5838921751) (lf 199018853187658) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297241) (lf 16980541676) (lf 136901614297241) (lf 136901614297241)) (node (lf 1712333) (lf 3490145) (lf 1712333) (lf 1712333)) (lf 136904298930329)) (node (node (lf 12953329821) (lf 1666395641519816786) (lf 12953329821) (lf 12953329821)) (node (lf 1441222253865304120) (lf 3514795) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 133605092925651) (lf 3252619) (lf 133605092925651) (lf 133605092925651)) (lf 53332555817045)) (node (node (lf 11544125578) (lf 139104664576213) (lf 11544125578) (lf 11544125578)) (node (lf 13423403142) (lf 3522871) (lf 13423403142) (lf 13423403142)) (node (lf 1540279456911474758) (lf 1277980) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 139103053766861)))) (node (node (node (node (lf 1204359) (lf 123709890863261) (lf 1204359) (lf 1204359)) (node (lf 1450157) (lf 1135041812513849524) (lf 1450157) (lf 1450157)) (node (lf 15638012103) (lf 3408193) (lf 15638012103) (lf 15638012103)) (node (lf 118761685926086) (lf 1785946) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 10403111059) (lf 196819561496646) (lf 10403111059) (lf 10403111059)) (node (lf 1396146674501828630) (lf 136904768684216) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15906513101) (lf 3424599) (lf 15906513101) (lf 15906513101)) (lf 119311441764505)) (node (node (lf 3959660571) (lf 1639378441399271468) (lf 3959660571) (lf 3959660571)) (node (lf 7084382990303170461848) (lf 8658067553) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 50033618231379) (lf 3309929) (lf 50033618231379) (lf 50033618231379)) (lf 51133398278171)) (node (node (lf 160532187676712) (lf 16376553682) (lf 160532187676712) (lf 160532187676712)) (node (lf 12953518240) (lf 3440927) (lf 12953518240) (lf 12953518240)) (node (lf 1089990970819895442) (lf 3375485) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 68725718605853))) (node (node (node (lf 13490135177) (lf 53332555800657) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 66528306077785) (lf 1466419) (lf 1466419)) (node (lf 1663051) (lf 3227973) (lf 1663051) (lf 1663051)) (node (lf 1777753) (lf 2064508) (lf 1777753) (lf 1777753))) (node (node (lf 1237015) (lf 1908841) (lf 1237015) (lf 1237015)) (node (lf 100617260679318) (lf 68727329366109) (lf 100617260679318) (lf 100617260679318)) (node (lf 663627) (lf 3359067) (lf 663627) (lf 663627)) (lf 136903762043081)) (node (node (lf 6107389979) (lf 1941737) (lf 6107389979) (lf 6107389979)) (node (lf 12550815898) (lf 8657838145) (lf 12550815898) (lf 12550815898)) (node (lf 50033618214931) (lf 3285391) (lf 50033618214931) (lf 50033618214931)) (lf 1558295504352788506)) (node (node (lf 161631833489447) (lf 68727597867123) (lf 161631833489447) (lf 161631833489447)) (node (lf 1745097) (lf 3309861) (lf 1745097) (lf 1745097)) (node (lf 14564368595) (lf 3383707) (lf 14564368595) (lf 14564368595)) (lf 68725987057693))) (node (node (node (lf 112711552966797) (lf 1585337444088873040) (lf 112711552966797) (lf 112711552966797)) (node (lf 133603213631667) (lf 13872528070710125068344) (lf 133603213631667) (lf 133603213631667)) (node (lf 13691871370) (lf 3408207) (lf 13691871370) (lf 13691871370)) (lf 53332287348761)) (node (node (lf 47832447000599) (lf 16712016041) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279136281) (lf 14020088509751603462204) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510223437) (lf 3244381) (lf 6510223437) (lf 6510223437)) (lf 123709622493337)) (node (node (lf 19193348118) (lf 15906709713) (lf 19193348118) (lf 19193348118)) (node (lf 35738221912093) (lf 3326211) (lf 35738221912093) (lf 35738221912093)) (node (lf 12470512451469814947858) (lf 3424627) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 990912328639266970)) (node (node (lf 12416524455) (lf 139104933028083) (lf 12416524455) (lf 12416524455)) (node (lf 598087) (lf 3309875) (lf 598087) (lf 598087)) (node (lf 16443449557) (lf 3506559) (lf 16443449557) (lf 16443449557)) (lf 139103322218715))) (node (node (node (lf 5570224147) (lf 123709823844512) (lf 5570224147) (lf 5570224147)) (node (lf 12416622771) (lf 136905641107641) (lf 12416622771) (lf 12416622771)) (node (lf 14832738507) (lf 3162451) (lf 14832738507) (lf 14832738507)) (lf 66526963769417)) (node (node (lf 118209782161559) (lf 199018181902378) (lf 118209782161559) (lf 118209782161559)) (node (lf 136902151184565) (lf 16980541660) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101206729) (lf 3514795) (lf 15101206729) (lf 15101206729)) (lf 9150562459341049888920)) (node (node (lf 15100813469) (lf 1666395641519816754) (lf 15100813469) (lf 15100813469)) (node (lf 1441222253865304112) (lf 3547567) (lf 1441222253865304112) (lf 1441222253865304112)) (node (lf 133605361361107) (lf 3375481) (lf 133605361361107) (lf 133605361361107)) (lf 53332555817037)) (node (node (lf 1417261) (lf 139104664576181) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 3391803) (lf 1646665) (lf 1646665)) (node (lf 1540279456911474710) (lf 1490998) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 139103053766813)))) (node (node (node (node (lf 9799024774) (lf 139103322218653) (lf 9799024774) (lf 9799024774)) (node (lf 12953460905) (lf 1135043461982617780) (lf 12953460905) (lf 12953460905)) (node (lf 14564335817) (lf 3522881) (lf 14564335817) (lf 14564335817)) (node (lf 118761685926038) (lf 1835104) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 14161207443) (lf 196819561496614) (lf 14161207443) (lf 14161207443)) (node (lf 1396146674501730326) (lf 2072701) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15906611405) (lf 3473751) (lf 15906611405) (lf 15906611405)) (lf 123709622509769)) (node (node (lf 6107144219) (lf 16980484301) (lf 6107144219) (lf 6107144219)) (node (lf 1414163272303001626) (lf 8658067521) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 63227757764691) (lf 3391851) (lf 63227757764691) (lf 63227757764691)) (lf 1558296054712647754)) (node (node (lf 1482925) (lf 16376553650) (lf 1482925) (lf 1482925)) (node (lf 106115221553312) (lf 3490079) (lf 106115221553312) (lf 106115221553312)) (node (lf 1744981) (lf 3391869) (lf 1744981) (lf 1744981)) (lf 68725987057749))) (node (node (node (lf 11476885643) (lf 12987084341976316444752) (lf 11476885643) (lf 11476885643)) (node (lf 63225610002451) (lf 66528305946681) (lf 63225610002451) (lf 63225610002451)) (node (lf 6107537483) (lf 3260741) (lf 6107537483) (lf 6107537483)) (lf 53332287348821)) (node (node (lf 1677910035) (lf 8121032777) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 14020102025498824900700) (lf 1515577) (lf 1515577)) (node (lf 614471) (lf 3391835) (lf 614471) (lf 614471)) (lf 119311441666201)) (node (node (lf 120407060603027) (lf 1941713) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311931) (lf 3162371) (lf 68723839311931) (lf 68723839311931)) (node (lf 63227757748243) (lf 3482023) (lf 63227757748243) (lf 63227757748243)) (lf 120960977617098)) (node (node (lf 11275657350) (lf 66528306159669) (lf 11275657350) (lf 11275657350)) (node (lf 1745101) (lf 3326245) (lf 1745101) (lf 1745101)) (node (lf 14832804051) (lf 3408255) (lf 14832804051) (lf 14832804051)) (lf 105181121517887267174711324))) (node (node (node (lf 114359947853960) (lf 123709890961569) (lf 114359947853960) (lf 114359947853960)) (node (lf 1482805) (lf 13872528070709319761976) (lf 1482805) (lf 1482805)) (node (lf 1679437) (lf 3440975) (lf 1679437) (lf 1679437)) (lf 66526426882121)) (node (node (lf 5838659603) (lf 7315677259) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023593) (lf 139104664527069) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510223433) (lf 3318163) (lf 6510223433) (lf 6510223433)) (lf 136904298930377)) (node (node (lf 10805813401) (lf 129757943038128) (lf 10805813401) (lf 10805813401)) (node (lf 68723839311901) (lf 3350935) (lf 68723839311901) (lf 68723839311901)) (node (lf 12470512453668838203410) (lf 3506547) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 120410617757850)) (node (node (lf 12416589993) (lf 136905641320661) (lf 12416589993) (lf 12416589993)) (node (lf 5839069255) (lf 3326259) (lf 5839069255) (lf 5839069255)) (node (lf 16443482325) (lf 3539327) (lf 16443482325) (lf 16443482325)) (lf 123709890977949))) (node (node (node (lf 3422773267) (lf 123709823778976) (lf 3422773267) (lf 3422773267)) (node (lf 16443154611) (lf 136905574121688) (lf 16443154611) (lf 16443154611)) (node (lf 15906480331) (lf 3277139) (lf 15906480331) (lf 15906480331)) (lf 66526963769369)) (node (node (lf 7969822190145161576584) (lf 1941613) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136902151184553) (lf 16980476124) (lf 136902151184553) (lf 136902151184553)) (node (lf 1712329) (lf 3424615) (lf 1712329) (lf 1712329)) (lf 9150593986187708924056)) (node (node (lf 123708011454621) (lf 1666395641519685682) (lf 123708011454621) (lf 123708011454621)) (node (lf 1441222253865271344) (lf 3383707) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 133605361377491) (lf 3424633) (lf 133605361377491) (lf 133605361377491)) (lf 68725987057755)) (node (node (lf 7315234859) (lf 139104933028053) (lf 7315234859) (lf 7315234859)) (node (lf 5973286983) (lf 3522875) (lf 5973286983) (lf 5973286983)) (node (lf 1540279456911376406) (lf 1523770) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 139103322218709)))) (node (node (node (node (lf 13355786375) (lf 9298154428528259072156) (lf 13355786375) (lf 13355786375)) (node (lf 1450153) (lf 2039929) (lf 1450153) (lf 1450153)) (node (lf 15638077641) (lf 3547567) (lf 15638077641) (lf 15638077641)) (node (lf 118761685827734) (lf 1982578) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 14161240211) (lf 196819561267238) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 70926889558125) (lf 101717107957911) (lf 101717107957911)) (node (lf 8707854109071898132620) (lf 3490135) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136904298930391)) (node (node (lf 50031738724379) (lf 16980484269) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414163272302936090) (lf 8658034785) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 63228026200147) (lf 3457387) (lf 63228026200147) (lf 63228026200147)) (lf 1558296054712647706)) (node (node (lf 12081004712) (lf 16309174450) (lf 12081004712) (lf 12081004712)) (node (lf 178126521466952) (lf 3522847) (lf 178126521466952) (lf 178126521466952)) (node (lf 5973385299) (lf 3416479) (lf 5973385299) (lf 5973385299)) (lf 53332555767837))) (node (node (node (lf 13624369291) (lf 1585337444088905816) (lf 13624369291) (lf 13624369291)) (node (lf 11289920813158069854226) (lf 13872528070710125199448) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 630859) (lf 3293509) (lf 630859) (lf 630859)) (lf 53332287348809)) (node (node (lf 3691192343) (lf 1621361843598065704) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 14020102025498824900668) (lf 35737953558553) (lf 35737953558553)) (node (lf 183623811153990) (lf 3490139) (lf 183623811153990) (lf 183623811153990)) (lf 136903762043033)) (node (node (lf 10478164998020038606868) (lf 1908945) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570860061) (lf 3187075) (lf 68723570860061) (lf 68723570860061)) (node (lf 63228026183699) (lf 3359091) (lf 63228026183699) (lf 63228026183699)) (lf 120960977617050)) (node (node (lf 3288670247) (lf 68727329415253) (lf 3288670247) (lf 3288670247)) (node (lf 14228750536) (lf 3309863) (lf 14228750536) (lf 14228750536)) (node (lf 16443416787) (lf 3441023) (lf 16443416787) (lf 16443416787)) (lf 123709890978005))) (node (node (node (lf 114361021759628) (lf 123709890896033) (lf 114361021759628) (lf 114361021759628)) (node (lf 3557187605) (lf 136905641238745) (lf 3557187605) (lf 3557187605)) (node (lf 7315529805) (lf 3457359) (lf 7315529805) (lf 7315529805)) (lf 66526426882073)) (node (node (lf 47832446984211) (lf 7315480619) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524816023577) (lf 139104597410012) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101206733) (lf 3375457) (lf 15101206733) (lf 15101206733)) (lf 123709622395033)) (node (node (lf 123705863938201) (lf 1990771) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222010417) (lf 3449251) (lf 35738222010417) (lf 35738222010417)) (node (lf 120410953392339) (lf 3309941) (lf 120410953392339) (lf 120410953392339)) (lf 1810525)) (node (node (lf 163831125213227) (lf 136905641320629) (lf 163831125213227) (lf 163831125213227)) (node (lf 712775) (lf 3424567) (lf 712775) (lf 712775)) (node (lf 1761367) (lf 1245208) (lf 1761367) (lf 1761367)) (lf 139103053766869))) (node (node (node (lf 5570256915) (lf 123709555343520) (lf 5570256915) (lf 5570256915)) (node (lf 16443187381) (lf 136905574121656) (lf 16443187381) (lf 16443187381)) (node (lf 13758980237) (lf 3342675) (lf 13758980237) (lf 13758980237)) (lf 123709622509781)) (node (node (lf 1269787) (lf 8389501005) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 3129472) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843409) (lf 3506535) (lf 1843409) (lf 1843409)) (lf 1794139)) (node (node (lf 123708011454617) (lf 1666395090623021106) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 3522845) (lf 106115288670369) (lf 106115288670369)) (node (lf 981902380739747986) (lf 3449251) (lf 981902380739747986) (lf 981902380739747986)) (lf 53332555816989)) (node (node (lf 1450033) (lf 139104933028021) (lf 1450033) (lf 1450033)) (node (lf 7047094345) (lf 3350935) (lf 7047094345) (lf 7047094345)) (node (lf 1540278906820018198) (lf 1572928) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 123709890928797)))))
set_option maxRecDepth 65536 in
private def p228917 : Prog := (q (q (q (q (q (q (q (q (w 0xc021c6c10501dd 0x12c029438f86d6 0xc1616d83048723 0xd721c9c03f0195) (w 0x6b4077435d86be 0xb741b482be872b 0xe5e1b5836885bb 0xd6a1ccc2bf066e)) (q (w 0x4641c64397872e 0xb9e16d82e68737 0xb641cec373057d 0xb6c1ba439f85ca) (w 0x5ac1cd43a1857e 0x7440e7821b043a 0xe8e118829c8737 0xc5a19cc33b0671))) (q (q (w 0x4ec10f4317869a 0xc6619d8318874b 0xc0a16bc2d705ed 0xcaa17bc36506ce) (w 0xd9c17d430386d6 0xcae181836285f7 0xbe21b7c36f057d 0x7f407743a18742)) (q (w 0x68c1ca43a78402 0xc8e1af83228347 0xd920fcc1f901dd 0xb64172439586ce) (w 0xb9618480e685b3 0xb5603182d505d9 0xc84176c3670659 0xeae09b82188753)))) (q (q (q (w 0x9f411883a701de 0x8721d6c2a10546 0xe3c1b443af826e 0xe3e06a82bf01b6) (w 0xec61bc80d50715 0xe221b9c33b06e5 0xd4a1d9c3810322 0xdac1a7435386be)) (q (w 0xbde17b80d8869f 0xd421dac3610599 0xb34000435186ce 0x2c41bf42cd859e) (w 0xb6c17e40b186f6 0xb6e13482b6859f 0x7e217ec2690575 0x8f416d41f783ee))) (q (q (w 0xd341a341f984b2 0xd161b3834485b7 0xc2418dc3610635 0xcf61af833c868f) (w 0xa0a1a6c1b501dd 0x27e14e82a3013e 0x8e2061c0750185 0x9a414e41f983f2)) (q (w 0x1cc03642838456 0xc22036c0ab0152 0x1ce0738001076a 0x86a055c13b01dd) (w 0x86a184c21f0242 0x98a1afc21d020a 0x7cc15d436182ea 0xede15d838a876b))))) (q (q (q (q (w 0x46e0ea811b039d 0xb820eac03100a5 0x1841d742e186ce 0xafc1cb82928773) (w 0x83a1ddc26b072f 0xbb41b643998732 0x1ca1dec2bf038a 0x3c089410d821a)) (q (w 0x362089c1cf039a 0xcb21dfc2c501aa 0x7241c882e185c2 0x50c03943918096) (w 0xdc415f43c18296 0xd360d8834c86e3 0x722055c1370155 0x30a1e1c111008a))) (q (q (w 0xa74151827701be 0x10c02940c384a2 0xf160ee81c88087 0xcbc12c833b06a9) (w 0xe861d080a286ab 0xafa1cfc39f00a5 0xd941b383c786da 0xafc1b9832686cb)) (q (w 0x39a1e4c17d06e7 0xe41e443118622 0xf2e01d83768793 0xc9a1e6c2530539) (w 0x3e40c143278676 0xbe618382f881f3 0x6121e7c0cf06f1 0x312004c1830012)))) (q (q (q (w 0x2407c40c5819e 0xf460d3821881f3 0x5e21e9c0b906ed 0xe402943d581ee) (w 0x49409182188073 0xf5e0ac81a701de 0x5e21ecc32302f5 0xf4c1bd437386e6)) (q (w 0xc2e18580e687a7 0xdda1edc16f0539 0xdec05880b300be 0xf7e13982b687bb) (w 0x8421f0c1a701f1 0xafc1b4836b066e 0xe621b5c1dd06d3 0xc3c07343e38316))) (q (q (w 0xf9605b8376861f 0x98c133809d0509 0x8a4038822e813b 0xb0c1cc422f8446) (w 0xd1c07343e783ba 0xcbe19d832e868f 0xdfc05880b70795 0x9e40fe82b68163)) (q (w 0xb04163838b070a 0xf2e1d382b68677 0x71a1f4c0f7025d 0xdb41b3832d008a) (w 0x3dc1b9432d857e 0xde40eb832c86cf 0xb141c7436d8406 0xb46168800086e7)))))) (q (q (q (q (q (w 0x18a000c2d30001 0xbac03142d385d2 0x39e18680e680c7 0xb7a15fc375057d) (w 0xd641a042df860e 0xbae1ac830a85d3 0xb42073c34b01cd 0xcd418742d1866a)) (q (w 0xbd617f82f4860f 0xfa2000c2ff0001 0xdc418b82ff8222 0x4c41c1830b8702) (w 0xe2c1c480f90582 0x9e413a81750432 0xc2a186c26302e6 0xcea187c0ef02b2))) (q (q (w 0x93c14e424d849a 0x4c4187824d0712 0x5b40b5816f0432 0x9361c180ef061a) (w 0x312186c13105fd 0x7bc08940c5808e 0x936077824d02b6 0x15c1bb804b03a9)) (q (w 0xde410183ae861f 0xcd61e382fb018a 0x2cc19dc02f0741 0x2ce045809306f6) (w 0x8041e581230439 0x2cc1be83350716 0xe0c18481a906ee 0x3b4014815f0116)))) (q (q (q (w 0x4dc1b682188167 0xf7419d43358282 0x4440e5434186f6 0x24c1be834b8096) (w 0x22c1ce832f0682 0x2cc19a81a906ee 0x3b4132802902be 0x98c0a08383049a)) (q (w 0x71c02383788167 0xd2a1a0c1d70406 0xe221a5c39d065e 0xc3410e40b38166) (w 0x3141bc8203061e 0xf1c18b82d905f6 0xef2187c371073a 0xcd412643178222))) (q (q (w 0xcc036837a866b 0xa41ce832702f6 0x57c1bb8003004a 0x62c0d381b90702) (w 0x2cc1318141066a 0x2ce1c1824d01da 0xb041c582450795 0xd66030837e866b)) (q (w 0xf2c1b6c38b058a 0x3b4014815f07ae 0x99419a83890612 0xdc612680b304c6) (w 0xa60af802904c9 0xcd41c48371034e 0x93407680b304c6 0xcd612282bc8167))))) (q (q (q (q (w 0x3b404e83718402 0xa640704375849a 0x24c0618255071f 0x33c1bf837d00be) (w 0xde41b282b101aa 0x75c09282030242 0xdd4139838b04d2 0x93418482670166)) (q (w 0x4c407c830a8187 0x30e1c180c30432 0x5ec0be80f50781 0xc9c049837b0066) (w 0xddc187839d06fa 0x62c0d381b90702 0x454133808b0186 0x9cc1c58383049a))) (q (q (w 0xac2061c0b306ea 0xde406780d586ca 0xac207ac1d70406 0xc2e0eb8203079e) (w 0x324032800d00f1 0x361d382850196 0xe001802500d9 0xc02032c0270195)) (q (w 0x3d41be406d85ba 0x3b41d3838b001a 0xeac006c26104d2 0x1e612680b30186) (w 0xf1c1768393038d 0x75c0a083830193 0xd8c181834081eb 0xe0c07a837d0616)))) (q (q (q (w 0x9cc1d5838b0282 0x984134824d00f2 0xf7203cc0b30186 0xd6c14980ad0152) (w 0x1940af818105ba 0x3b4006821d0316 0xe2409b80c304c2 0x934059826900f2)) (q (w 0xdf40a0834a801b 0x360618383001a 0x5ec019800306f5 0x57c1bb839d064e) (w 0x340d381b90702 0x50413080790316 0x2cc12680ed0186 0xb041b8838a8007))) (q (q (w 0x1e6126800d8712 0x1141e182e103a9 0x75c184805f06ee 0x38a054c20306f2) (w 0x2a4061c29b042a 0x9341f083810772 0x72411b82b28153 0xbec1768395018e)) (q (w 0xb14054837e81eb 0x2a603c82730716 0x57c0d380610611 0xbca032c0ed00ca) (w 0x25c017808f05a2 0x13c1bb83910032 0x30c023830900be 0x31406382b3046e))))))) (q (q (q (q (q (q (w 0x33c16f82cf06c6 0xde41988303008e 0xe0c0eb82030682 0x661c5814104d2) (w 0x33c07a832102f5 0xde4025803103c6 0x17c02e818b06ee 0xf4410e82190702)) (q (w 0x4dc032837d0032 0x9cc1c582c506fe 0x2a40a08261001a 0x95c05982690006) (w 0x272001c383049a 0xb640ea400d857a 0x6e41c08377073a 0x46410c800d07a2))) (q (q (w 0x46c0e6803f023a 0xeaa006c1f101da 0x62c1b3401983e2 0x5040ae83810032) (w 0x361268003001a 0x214033401980f2 0xdfc017c2550102 0xa5c08e838b058a)) (q (w 0x98c0e6827704e6 0x1961dc837e809f 0x7c401980a3015e 0x10c02d83788067) (w 0xdec049837d0062 0x874132808b0066 0x192019c1f1026e 0xcc139838b058a)))) (q (q (q (w 0xf5419482e705f2 0xe041bb804f0282 0x8641e8818b0372 0x7c40068019026e) (w 0xd82001c24d0006 0xcbc1e1400d82da 0x418f4019873a 0x10e09182bc8067)) (q (w 0xddc1bc804503a9 0xf62027c05f00ba 0xaf2032c2e3032e 0x3e41c04079823a) (w 0x25e1d880d4811f 0xc3412c83530629 0x3e41c081490442 0x5b40b88003070e))) (q (q (w 0xe2c001838704d6 0x7bc1c1838903fa 0xc341c040a381de 0xcac0e340a981f2) (w 0x71c1d4817a815f 0x23c0a481970062 0x5b402f8377008a 0xde410f8003070e)) (q (w 0x75c0f7838303fe 0x28c07781710712 0x2ce11082588147 0xd3c0598149011d) (w 0xdfc1d882b106c6 0xe1c135816d0146 0x7f41c581ff0006 0xe240eb81ef0706))))) (q (q (q (q (w 0xcb2047c0ef02e2 0xcbc19f40a38292 0x44407b8223038a 0x1b603683be8167) (w 0xe1c05183e10701 0xe0c0b681d70006 0x3bc0ff837903de 0x2f4033408f811e)) (q (w 0x2bc15840bb8176 0x62023c0cf008e 0x22c12e40af83ae 0xdf41e380c906a2) (w 0x4340ca8178817b 0xc9c1cf8035025a 0xf1c17681cb073a 0x13c01880648187))) (q (q (w 0x19602f83770292 0x5ea062c0b70775 0x62c018839d064e 0x86a064c377018f) (w 0xd4412c40cf811e 0xe040a480c681ab 0x6cc1bb8003070e 0x31e07780cf033e)) (q (w 0x33e047813f0431 0x5e411c82db0649 0x52408880f70442 0x46606283b681eb) (w 0xe041bb806506fe 0x62c0cf81b302e6 0x23c07780c7019e 0x31e00183870712)))) (q (q (q (w 0x61400480230009 0x7340e7800f0013 0x44a08ec1570047 0xe0c067812382d6) (w 0x31e04780ef018e 0x352023c1e3008d 0x2a41c083130292 0x884134816f07c2)) (q (w 0xe1c10c824f053a 0x2a607781b10006 0x864089824f07b5 0x23c05440cf8362) (w 0x33a054c383018e 0x2a407780c7011e 0xe601c83d2811f 0x612054c27d056d))) (q (q (w 0x641bc40c78282 0xe0c04781d70406 0x33e09b808e8033 0x30c17681e1038d) (w 0xde4061c045078e 0x862096c14900b6 0x71200cc019019e 0x11c05e415786aa)) (q (w 0x80c1bc81d704d6 0x2dc071837e808f 0x6a41bb83bb015a 0x62c02381490702) (w 0x11c067821c808f 0xe240018387011e 0xaf4122808e808f 0x11c1c5808f0402)))))) (q (q (q (q (q (w 0xaea023c0190706 0x75c15e40bd83ae 0x5ae1a3815282bf 0x44411e82210471) (w 0x6061cc838482e7 0x20c03341958316 0x60c0128162833f 0x53c0004025830e)) (q (w 0xda40998311062e 0xe641c4819b0332 0xe2c0b982bc82c7 0x7740eb83c7068a) (w 0xc740a9416382c6 0x4cc0e480e70092 0xc5c1e3836905da 0x66c0c881990222))) (q (q (w 0xdfa0a9c38902c6 0x5ce03f808901ba 0xe7a0a9c1530731 0x72a0d9c1c30036) (w 0xbb400081b30092 0x66c1888111078e 0x54c1c481d903b6 0xa5404c82708093)) (q (w 0x9e40ac82628133 0x26604c828e82b3 0xe2c0d9c2fd072d 0x154005803c8387) (w 0x2c405b8377035a 0x392005c0ad06fe 0x2b400580590112 0x9140ac80ef0386)))) (q (q (q (w 0x77c1bc81d7070e 0xe2415e81dd0716 0x54c0ee838b03ae 0xf02005c04902c6) (w 0x5e40e0812f026a 0xdbc1ce83230632 0x76c005838101ee 0x1ca005c04902a6)) (q (w 0x84c01ec1350266 0x6c0b4839d0672 0xdbc191817902fa 0x1261d9838101ee) (w 0x25406980b500c5 0xdfc03380db01ba 0x16603f8089010e 0x5e40be801b02a9))) (q (q (w 0x6c019815480c7 0x18a00dc17902fa 0x20c02c4087868e 0xbac19981ec80b3) (w 0x2260a082628107 0x96c12c802102a1 0xc6c05ac221012b 0x9ac147822d05ca)) (q (w 0x7a41b7835d06a6 0x47c00a40d383ca 0x1c1bb80550346 0xac0008189005a) (w 0x4c409a831100a6 0x7ac1bc81e503d2 0x13400280090426 0x7340e7803f001e))))) (q (q (q (q (w 0x7ac1bc81d702ba 0x36c069838681b7 0x5dc00583830712 0xce415f82e70092) (w 0x4ac10940d3873a 0xaf411e82210472 0xce41e3834503ae 0x396069838b073a)) (q (w 0x44c122805904a9 0xc1c1ab80990456 0xe2c1c181d70106 0x1c02a80148107) (w 0x3a408f8189037a 0x1402981130056 0x5940f38379009a 0x4c409a81330106))) (q (q (w 0x2401f82090712 0x75c0e781cd001e 0x84c1c1838702ba 0xd7419c80d301ca) (w 0xdbc1ce830505ce 0x160058049057e 0xc6c1b783530169 0x5dc0f4826b05ca)) (q (w 0x14a003c1990336 0x3c40c340098056 0xfc14580090446 0x42c0a081d104b2) (w 0x8f412282390226 0x8840c58389057a 0xcf415f82e70706 0xf1c1a2836f06a6)))) (q (q (q (w 0x1240eb80070716 0x1e1c480050016 0xe1a004c15d0045 0x140c58009000e) (w 0x2c1c181d70092 0x1e1748348800b 0x252007c0050731 0xab4110823f068e)) (q (w 0xdbc1e38353072a 0x6440cd838704d6 0x3404e40158332 0xa9400a815d0012) (w 0xe0c1d9818b000a 0x161c4800f0016 0x96c04a80210065 0x3c4111828b04b2))) (q (q (w 0x6640c8818b0306 0x43c1208238801b 0x4166831105a6 0xec1bd808d00d2) (w 0x88c11280f1030e 0x96412f828b04da 0x66c0c5800d0282 0x8840ce83770332)) (q (w 0xf1c19e8353068a 0x3c1d9838706de 0x162006c00b0712 0x104182825505a2) (w 0x98c1cf82bf056a 0xac080810306f2 0x6140c181f703f6 0xe2c006815d0012)))))))) (q (q (q (q (q (q (q (w 0xe0c1d9818b000a 0x161c4800f0016 0x2e0e8802702c1 0x6dc1bb80c506b1) (w 0x2ac1cd82190316 0x3ac00283850712 0x360898161004e 0x952007c0ab0439)) (q (w 0x1fc1578015847a 0xde41bf837301ae 0xe5c02b805f0456 0x8640c581bb051e) (w 0x3b41c4826b001e 0xdbc1ae808f026e 0xc5a010c3c7072a 0x75c0f883830292))) (q (q (w 0x141c2808f0042 0xe1a010c3870702 0x3607580e9001a 0x6dc1bf811906ed) (w 0x3c10c80650316 0xe1409d80eb0712 0x2b41cb4023800a 0x18410f80e30316)) (q (w 0x7d415883b106fe 0xe1c135800d03ae 0x141c2813b0712 0xf1c1ca838b0042) (w 0xc5c0eb8022801b 0xa0400683830292 0xe041c5802101d6 0x5041b3400d870e)))) (q (q (q (w 0x3a410c818b0226 0x5e2010c0030276 0x62c07b809d0282 0xac2011c0eb0702) (w 0xdfc1d883bf051a 0x5e40cb837700be 0x87c07b809d0282 0xc1419183950046)) (q (w 0xde415f836f078e 0xe2401081d703ea 0x4ec07583810716 0x141c2800d0006) (w 0x36402d83b08043 0x6dc1bf8377016e 0xe240078219009e 0xc09d80eb0702))) (q (q (w 0x87a007c005070a 0x3c103802300b6 0xdbc18282e70646 0x3a40108383057e) (w 0x34001813b01d6 0xeea006c005070a 0x3e0c581a907ca 0x8610c813b019d)) (q (w 0x141c2800d001e 0xe241c5838706fe 0x75c0fa8096801f 0xdfc0028385001e) (w 0xe241c5838704d6 0x3ac08080248047 0xce0d283a4804f 0x8ac00a403b808e))))) (q (q (q (q (w 0x37414882ad00fe 0xf1c182835d072a 0xddc05b82bf06de 0x3a4075820700ae) (w 0xec10a82170032 0x9ac0028385001a 0x75c1c4838b070e 0x106013821e802b)) (q (w 0xdfc0118015001d 0x560d28020801f 0xe14006800f0006 0xcc0014023800a) (w 0x141c2800d001e 0xde4058806c8067 0xe240ae81f5030a 0xc0d2837f0716))) (q (q (w 0xe14011800d001e 0xac0634047800a 0x11c02d82068093 0x3c00180eb01d2) (w 0x141c280230066 0x640f88020801f 0xee40474019811e 0x8e0028385001e)) (q (w 0x8c0f882150075 0xe14006808f0032 0x1841d24019800a 0x3c0068019034a) (w 0x23a006c005070a 0x3e1af821d0086 0x28c1c081a50081 0x8140f983790706)))) (q (q (q (w 0x3400781d7074e 0x3e1c38005070a 0xe1404783350019 0x841c24019800a) (w 0x9a41da4023800a 0xe241ac80b7072e 0xce0068005070a 0x8c0c581b706ee)) (q (w 0x640078005070a 0x8c09683828047 0xe1c00283850702 0x6400a800f0712) (w 0xde2007c005070a 0x7cc1c18205015e 0x141c2800f002b 0x541af400f801a))) (q (q (w 0x141c2800f0006 0x2dc0d94015801a 0xb641c1804f06fe 0x541c4839d0066) (w 0x6941c0818b001a 0xc01081b706ee 0x660028385001e 0x50c0a5810d0391)) (q (w 0xf1c17680c3008a 0xde40eb80fb0712 0x640f98383040a 0x141c2800f0006) (w 0x1240e3400f801a 0xf1c1768045073e 0x8141bc821503ae 0x5400c81f30706)))))) (q (q (q (q (q (w 0xe040068005070a 0xaac11c4005801e 0x3e0c98376801b 0x7440a0810b03f1) (w 0x5cc12a4015839e 0xa7415182b5015a 0xe64098818b0462 0xce400281d70422)) (q (w 0x6615f8305073a 0x8e0a6803502fd 0x5e409781450079 0x3ba019c0f70046) (w 0x83201ac1ab0342 0x1ca01dc1e5031a 0x3dc0118033031a 0xe32019c133026a))) (q (q (w 0x27a020c1710242 0x732021c0eb0462 0x640fb400b8016 0x3b40b781128033) (w 0xb32022c09f053a 0xb9400ec39f003a 0x96412f811504de 0x61c0a080ef0056)) (q (w 0x3cc1c08183023a 0x8ac11180f101ee 0xe2c0028043008a 0xdbc1a9833d0442) (w 0x3404a4045870e 0xc6c11780f70252 0x79418382e50686 0x84c1cc81350266)))) (q (q (q (w 0xcf416e83370442 0xf1c1a2836f06a6 0xa1c1c580450316 0xe141c18387000a) (w 0xc64019812e801b 0xe2019c0f7064e 0x42c0e9803f03aa 0x9a412c81410066)) (q (w 0x88c11582a3053a 0x88a01cc2d901ee 0x50407882590506 0xe7c0158185030e) (w 0xe41c08015007e 0xd4c19e839d000a 0x8841e3834506de 0xe141c38383001a))) (q (q (w 0x1ac16882ee8073 0x8a401183c900e2 0xc9c11080f70446 0x40b483108047) (w 0xe640168259026a 0xadc1cf82690426 0xdbc1a982dd066e 0x4541bb803f048a)) (q (w 0xe0401a81af002a 0xcf41a983450046 0x8841ce836f078e 0x1400680390316) (w 0x61c28383070e 0x6341838343045d 0xcc011810f031e 0x72006c22101ee))))) (q (q (q (q (w 0xb9407881870056 0x8ac08a81350446 0x27c077821104de 0x5040b6825904be) (w 0x341c0804301f2 0xdbc19b833d06a6 0xa1c11082dd073a 0xe2c0eb8387000a)) (q (w 0x400c81d707c6 0x84000c3850706 0x7c4021808e801b 0x140008383001a) (w 0x340f983aa801b 0x96200ac0010706 0x9a4110836f06a6 0x44c0838141053a))) (q (q (w 0x7cc10c8015011e 0x40028387001a 0x50408d400d8706 0xc4029817b007e) (w 0xb640dc83770316 0xe0c1a6839d064e 0x1400681a70702 0x3b404740018002)) (q (w 0x8fc039400d81d6 0x884111823901e6 0x51c0a7833d068a 0xe1c18b836f078e) (w 0x8ac00081dd0222 0x27c07580f8802b 0xc5c0a081490702 0x40ee8387000a)))) (q (q (q (w 0x561c2838b002a 0x6611c823d02bd 0xb44178804b00ed 0x6418b81c9029e) (w 0x88411d823900fa 0xe741e3832f068a 0x540008111070e 0x3dc0128380802b)) (q (w 0x8ac04f401d81e2 0xdbc19e801d0446 0x41c381bf0442 0x8e00a800d000a) (w 0x1f411780070485 0x8e411d80ff022e 0xcf41a2812f0446 0xe741b783c70632))) (q (q (w 0x8c1528221003a 0xa1c0888015001a 0xe1c00081bf000a 0x1c0c583e6800f) (w 0xf5200ac001070a 0xf9c1c2401d8292 0x1a012c18b0047 0x541c58019032a)) (q (w 0xf1c1a281110442 0x32200ac3870002 0x69c1c081490372 0xe1c0038005002a) (w 0xbdc15840018002 0x60c08180f8800f 0xddc0c98212802b 0x36c1cc40198172))))))) (q (q (q (q (q (q (w 0xb741ce833705b2 0x941c1818b070a 0xec00d402d8002 0x6040f280868037) (w 0x3dc00d81350266 0xb741ce8337064e 0xe2c012802d0702 0x62c1c2800104ae)) (q (w 0x9cc05e81948037 0x6e00280010036 0xdea012c089062d 0x2016c0a70742) (w 0xe2c1c281dd004a 0x5ac09a836a8063 0xc5c1e28167003e 0x8c407781150222))) (q (q (w 0x412b803104ea 0xcbc1c281dd000a 0x8e1c58023073a 0x4bc0b380fd02d5) (w 0x1d40cf4031841a 0xd6098803384aa 0x8fc1e2801f0062 0xab411e8111062e)) (q (w 0xa74151826904ee 0xd8c18c832f0046 0x95c16e839d066e 0x77400d80050002) (w 0xf200fc3850716 0xc5c17f81430296 0xe141ce831903ba 0x5200fc38b003e)))) (q (q (q (w 0x22c016401582ba 0x5415180ad04ce 0x140ae81850056 0x400f83830036) (w 0xb5406880d8802b 0x2e41bf837b00d2 0x1ec1888377017e 0x63c0c68193022a)) (q (w 0x26c0bc80ef00ce 0x994056814102b6 0xe1400282a104c6 0x7c1c1838b0036) (w 0x3a011c0f70002 0xdfc1d8820f00aa 0x94400880e1002e 0x19c11a812f0262))) (q (q (w 0xa6415682b101de 0x8c134827504ee 0x8c407b8223044e 0x4002822b0466) (w 0xcdc180838b070a 0xc9c18c82dd06c6 0xe041b7833d073a 0xd4108400f802a)) (q (w 0x9a413b82ad047a 0xd8c007829d0546 0x1400082dd066e 0x3e1c5801b070a) (w 0x4bc0858139024d 0xe2c0f583790026 0x9dc0338249070a 0x89c011827501de))))) (q (q (q (q (w 0xdbc19e822b01ee 0x75c00483810466 0xe7418c8327001e 0x7c1c182dd0602) (w 0x1411880010036 0x4d410580868023 0xc9c12b80f70022 0xe2c0f481e5073a)) (q (w 0x75c0048381070a 0x400f8383001e 0xdc04840118036 0xb5403780a1014a) (w 0x37406c80cd01a2 0x2fc033837f00f6 0xc441bb82f50182 0xdec109818f0326))) (q (q (w 0xcdc18082570032 0x9dc1b782d705ba 0x4415180ad053a 0x7a40eb80090702) (w 0xe0c007838b03ca 0xe1400f80050036 0x3dc03140118002 0x4d410580e7063a)) (q (w 0x7a400483810022 0x3c19381d703ca 0xe2c1c28257073a 0x400d801f0706) (w 0x413980248013 0xf7a007c0050012 0x56c0fb80ef048a 0x4400783828023)))) (q (q (q (w 0x9cc14e823104c6 0x14000801b0012 0x40048273017a 0xa41314009800a) (w 0x24c19d837a801f 0x3341be80cb0116 0x1741bb837f000e 0x24000805700a2)) (q (w 0x8f406f8254800f 0xd8c1df82ad06fe 0x1c1bc82dd0602 0x9a40568021074a) (w 0x2ac118829d0546 0x400181b5001a 0x1e1c580050012 0x75c00181b50041))) (q (q (w 0x140048001000e 0x1c13983a2800f 0x40048003036a 0x9f40774001800a) (w 0x7dc05480ee800b 0x3bc09282b8800f 0x260b88109052e 0xaf415d82450009)) (q (w 0x2ec07040058462 0xae40ba80ee801b 0x41c12980050242 0x36123800c8023) (w 0x92c128838f0571 0x19c13f829e8027 0x5604080850176 0x10414e400d801a)))))) (q (q (q (q (q (w 0x10415e4017856e 0xe0200cc2c30716 0x55c0778149004e 0x6415e81d70242) (w 0x9cc13e83870442 0x3412a801704d2 0xe2c0888013002a 0xb1c161837f0712)) (q (w 0x5e1c183850596 0x87c10e81b5074d 0xa9c15481568033 0xe1c0a480f50442) (w 0x6d40d380030702 0x44416083890316 0x6c030821e8037 0x6e00082c506fe))) (q (q (w 0x88413480d50641 0x52412282b7003a 0x8540018381070e 0x640da834d034e) (w 0x660c5801b0716 0xb241bf80610439 0x55a00ec0010712 0x8840a480b30512)) (q (w 0xad4017401f8222 0x7c1c3800f04f6 0xe9c0d281090702 0xdfc00e81d703fa) (w 0xe2c00c83890592 0xe0c00080170036 0x9fc15a8032801f 0xe9c1d68231053a)))) (q (q (q (w 0x6c1c5800f0432 0x661c18001002e 0x6e1c482c906b1 0x5c007821f0032) (w 0x400b813f0002 0x540068254801f 0x32002c005001b 0xb2c1bf80050012)) (q (w 0xb0c1c582c70712 0x91409180ee800b 0x4140208009857a 0x4161838b000a) (w 0x7c41dc4005801e 0xb141c4837f069a 0x1e400540158582 0xd340d381b10006))) (q (q (w 0x541c581f3036a 0x141c28001001e 0x260f980088007 0x7cc10e80030035) (w 0x141c280150716 0x22001c00f0002 0x541c58003020a 0x3c0008005070a)) (q (w 0xe2c009800c8007 0xb1c161837f0712 0x7cc1b640058596 0x141c28219043e) (w 0x16001800f0002 0xe2c161813f0709 0xa8a004c0050002 0x4415e82470176))))) (q (w 0x2c09e81f68017 0x2400182cb06fe 0xe140008005001e 0x9f41e680068017) (w 0x2c05581370276 0x14001800f0012 0xe1409f80048007 0x40018389058e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok228917 : (runProg 5 (evenMask 217) (s228917,get4 s228917 0) p228917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h59 h61 h79 h94 h95 h119 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have u72 := (R (R (R Z3900 u8 8) u23 23) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u51 := (R (R (R Z4028 u23 23) u87 87) u115 115)
  have u53 := (R (R (R Z4029 u23 23) u87 87) u117 117)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s228917 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),Z2369,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u120 Z1223 120),(R Z3012 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u98 Z1826 98),Z3614,(R u98 Z1826 98),(R u98 Z1826 98)⟩,⟨Z2200,(R (R Z4023 u23 23) u87 87),Z2200,Z2200⟩⟩,⟨⟨(R u1 Z426 1),(R u53 (R u51 Z2499 51) 53),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1942 98),Z3718,(R u98 Z1942 98),(R u98 Z1942 98)⟩,Z2252⟩,⟨⟨(R u15 Z619 15),(R u53 Z2763 53),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1440,(R u63 Z3265 63),Z1440,Z1440⟩,⟨Z2064,Z3795,Z2064,Z2064⟩,Z2281⟩,⟨⟨(R u72 Z823 72),Z2948,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z3462,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R Z2114 u97 97),Z3866,(R Z2114 u97 97),(R Z2114 u97 97)⟩,Z2336⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2435,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u120 (R u72 Z1228 72) 120),Z3082,(R u120 (R u72 Z1228 72) 120),(R u120 (R u72 Z1228 72) 120)⟩,⟨(R u98 Z1839 98),Z3632,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R (R Z2222 u111 111) u123 123),(R (R Z4032 u23 23) u87 87),(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3191,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u39 Z1959 39),Z3724,(R u39 Z1959 39),(R u39 Z1959 39)⟩,Z2256⟩,⟨⟨(R u15 Z631 15),(R u120 Z2795 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R u63 Z3271 63),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2076,Z3813,Z2076,Z2076⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R u51 Z926 51),Z2965,(R u51 Z926 51),(R u51 Z926 51)⟩,⟨(R u98 Z1735 98),Z3488,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R u34 Z2122 34),Z3880,(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z2343⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z2459 u16 16) u47 47),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1260 u17 17),(R Z3093 u59 59),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u53 (R u39 Z1866 39) 53),Z3641,(R u53 (R u39 Z1866 39) 53),(R u53 (R u39 Z1866 39) 53)⟩,Z2229⟩,⟨⟨(R u15 Z519 15),(R u120 Z2690 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,(R Z3200 u61 61),Z1401,Z1401⟩,⟨Z2011,Z3741,Z2011,Z2011⟩,Z2261⟩,⟨⟨Z701,(R u120 (R u119 Z2892 119) 120),Z701,Z701⟩,⟨Z1513,Z3325,Z1513,Z1513⟩,⟨(R Z2086 u33 33),Z3835,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u18 Z974 18),(R Z2990 u50 50),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1746,Z3524,Z1746,Z1746⟩,⟨(R u98 Z2154 98),Z3884,(R u98 Z2154 98),(R u98 Z2154 98)⟩,Z2357⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z2482 u111 111) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1303 18),Z3112,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1932 98),Z3686,(R u98 Z1932 98),(R u98 Z1932 98)⟩,Z2235⟩,⟨⟨(R u15 Z531 15),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1430,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1430,Z1430⟩,⟨(R u120 (R u72 Z2053 72) 120),Z3762,(R u120 (R u72 Z2053 72) 120),(R u120 (R u72 Z2053 72) 120)⟩,Z2268⟩,⟨⟨(R u72 Z817 72),(R (R Z2933 u59 59) u61 61),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R (R Z1629 u16 16) u31 31),Z3337,(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,⟨Z2093,Z3854,Z2093,Z2093⟩,Z2330⟩,⟨⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2997,(R (R (R Z1072 u81 81) u87 87) u117 117),(R (R (R Z1072 u81 81) u87 87) u117 117)⟩,⟨(R (R (R Z1795 u97 97) u103 103) u115 115),Z3579,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R (R Z1795 u97 97) u103 103) u115 115)⟩,⟨(R (R Z2191 u47 47) u59 59),(R (R Z3943 u23 23) u87 87),(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2370,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u120 (R u72 Z1224 72) 120),(R Z3016 u114 114),(R u120 (R u72 Z1224 72) 120),(R u120 (R u72 Z1224 72) 120)⟩,⟨(R u98 Z1828 98),Z3615,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R (R Z2217 u111 111) u123 123),(R (R Z4024 u23 23) u87 87),(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3122 u123 123) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1943 98),Z3719,(R u98 Z1943 98),(R u98 Z1943 98)⟩,Z2253⟩,⟨⟨(R u15 Z621 15),(R (R Z2779 u50 50) u56 56),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1441,(R u63 Z3267 63),Z1441,Z1441⟩,⟨Z2065,Z3799,Z2065,Z2065⟩,Z2283⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2959 u113 113) u123 123) u125 125),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z3463,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R Z2115 u97 97),Z3873,(R Z2115 u97 97),(R Z2115 u97 97)⟩,Z2339⟩⟩,⟨⟨⟨(R u72 Z185 72),Z2446,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1235,Z3085,Z1235,Z1235⟩,⟨Z1852,Z3635,Z1852,Z1852⟩,⟨Z2223,(R (R Z4033 u23 23) u87 87),Z2223,Z2223⟩⟩,⟨⟨Z512,Z2647,Z512,Z512⟩,⟨(R (R Z1393 u95 95) u123 123),Z3194,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u39 (R u7 Z1962 7) 39),Z3733,(R u39 (R u7 Z1962 7) 39),(R u39 (R u7 Z1962 7) 39)⟩,Z2257⟩,⟨⟨(R u15 Z634 15),(R u120 (R u119 Z2886 119) 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R u63 Z3274 63),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2077,Z3823,Z2077,Z2077⟩,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R (R (R Z938 u3 3) u17 17) u23 23),Z2966,(R (R (R Z938 u3 3) u17 17) u23 23),(R (R (R Z938 u3 3) u17 17) u23 23)⟩,⟨(R u98 Z1736 98),Z3495,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R u98 Z2145 98),Z3881,(R u98 Z2145 98),(R u98 Z2145 98)⟩,Z2345⟩⟩,⟨⟨⟨Z293,(R (R Z2460 u16 16) u47 47),Z293,Z293⟩,⟨Z1274,(R Z3094 u59 59),Z1274,Z1274⟩,⟨(R (R (R Z1901 u97 97) u103 103) u117 117),Z3682,(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R (R Z1901 u97 97) u103 103) u117 117)⟩,Z2230⟩,⟨⟨Z522,(R u120 Z2691 120),Z522,Z522⟩,⟨Z1404,(R Z3202 u61 61),Z1404,Z1404⟩,⟨(R u39 Z2013 39),Z3745,(R u39 Z2013 39),(R u39 Z2013 39)⟩,Z2262⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u120 Z2897 120),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1514,Z3327,Z1514,Z1514⟩,⟨(R Z2088 u33 33),Z3837,(R Z2088 u33 33),(R Z2088 u33 33)⟩,(R Z2327 u125 125)⟩,⟨⟨(R u82 Z998 82),Z2992,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u51 (R u39 Z1752 39) 51),Z3560,(R u51 (R u39 Z1752 39) 51),(R u51 (R u39 Z1752 39) 51)⟩,⟨(R u98 Z2157 98),Z3885,(R u98 Z2157 98),(R u98 Z2157 98)⟩,Z2358⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z2484 u111 111) u128 128),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u82 Z1316 82),Z3113,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1936 98),Z3697,(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2240⟩,⟨⟨Z548,(R (R (R u53 Z2726 53) u55 55) u61 61),Z548,Z548⟩,⟨Z1433,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1433,Z1433⟩,⟨(R u120 Z2054 120),Z3763,(R u120 Z2054 120),(R u120 Z2054 120)⟩,Z2273⟩,⟨⟨(R u72 Z818 72),(R (R Z2934 u59 59) u61 61),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R (R Z1630 u16 16) u31 31),Z3339,(R (R Z1630 u16 16) u31 31),(R (R Z1630 u16 16) u31 31)⟩,⟨Z2096,Z3858,Z2096,Z2096⟩,Z2331⟩,⟨⟨Z1076,Z2998,Z1076,Z1076⟩,⟨Z1799,Z3591,Z1799,Z1799⟩,⟨(R (R Z2193 u47 47) u59 59),(R (R Z4017 u23 23) u87 87),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩,Z2365⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2371,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u120 Z1226 120),(R Z3017 u114 114),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u98 Z1836 98),Z3619,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨(R (R Z2219 u111 111) u123 123),(R (R Z4025 u23 23) u87 87),(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3177,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1948 98),Z3721,(R u98 Z1948 98),(R u98 Z1948 98)⟩,Z2254⟩,⟨⟨(R u15 Z622 15),(R u120 Z2793 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u63 Z3268 63),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2067,Z3803,Z2067,Z2067⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R u82 Z910 82),(R (R (R Z2960 u113 113) u123 123) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1658 u94 94) u128 128),Z3465,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2117,Z3874,Z2117,Z2117⟩,Z2341⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z2456 u47 47),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1251,Z3087,Z1251,Z1251⟩,⟨(R u39 Z1854 39),Z3637,(R u39 Z1854 39),(R u39 Z1854 39)⟩,Z2224⟩,⟨⟨(R u15 Z513 15),(R u51 Z2655 51),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,(R Z3198 u61 61),Z1394,Z1394⟩,⟨(R u39 (R u7 Z1971 7) 39),Z3735,(R u39 (R u7 Z1971 7) 39),(R u39 (R u7 Z1971 7) 39)⟩,Z2258⟩,⟨⟨Z651,(R u120 (R u119 Z2888 119) 120),Z651,Z651⟩,⟨Z1504,Z3317,Z1504,Z1504⟩,⟨Z2080,Z3830,Z2080,Z2080⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R (R (R Z966 u81 81) u87 87) u115 115),Z2969,(R (R (R Z966 u81 81) u87 87) u115 115),(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨(R u98 Z1739 98),Z3496,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u98 Z2148 98),Z3882,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2354⟩⟩,⟨⟨⟨(R u72 (R Z401 u71 71) 72),Z2474,(R u72 (R Z401 u71 71) 72),(R u72 (R Z401 u71 71) 72)⟩,⟨Z1288,(R Z3096 u59 59),Z1288,Z1288⟩,⟨Z1905,Z3683,Z1905,Z1905⟩,Z2231⟩,⟨⟨(R u15 Z525 15),(R u53 Z2706 53),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1412,Z3220,Z1412,Z1412⟩,⟨(R u39 Z2016 39),Z3756,(R u39 Z2016 39),(R u39 Z2016 39)⟩,Z2266⟩,⟨⟨(R u72 Z814 72),(R (R u120 Z2911 120) u128 128),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1516,Z3328,Z1516,Z1516⟩,⟨(R Z2089 u33 33),Z3840,(R Z2089 u33 33),(R Z2089 u33 33)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u82 Z1007 82),Z2994,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u51 Z1754 51),Z3561,(R u51 Z1754 51),(R u51 Z1754 51)⟩,⟨(R u98 Z2160 98),Z3886,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z2359⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z2485 u111 111) u128 128),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u82 Z1323 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1937 98),Z3703,(R u98 Z1937 98),(R u98 Z1937 98)⟩,Z2242⟩,⟨⟨Z616,Z2753,Z616,Z616⟩,⟨Z1438,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1438,Z1438⟩,⟨(R u120 (R u72 Z2056 72) 120),Z3787,(R u120 (R u72 Z2056 72) 120),(R u120 (R u72 Z2056 72) 120)⟩,Z2275⟩,⟨⟨Z819,(R (R Z2935 u59 59) u61 61),Z819,Z819⟩,⟨(R (R Z1631 u16 16) u31 31),Z3341,(R (R Z1631 u16 16) u31 31),(R (R Z1631 u16 16) u31 31)⟩,⟨Z2102,Z3860,Z2102,Z2102⟩,Z2332⟩,⟨⟨(R u18 Z1083 18),Z3003,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u34 Z1801 34),Z3596,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨(R (R Z2195 u47 47) u59 59),(R (R Z4018 u23 23) u87 87),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩,Z2367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z2380,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u120 (R u72 Z1227 72) 120),Z3071,(R u120 (R u72 Z1227 72) 120),(R u120 (R u72 Z1227 72) 120)⟩,⟨(R u98 Z1837 98),Z3620,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R (R Z2221 u111 111) u123 123),(R (R Z4031 u23 23) u87 87),(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z3188,Z1370,Z1370⟩,⟨Z1955,Z3722,Z1955,Z1955⟩,Z2255⟩,⟨⟨Z628,(R u120 Z2794 120),Z628,Z628⟩,⟨(R (R Z1471 u31 31) u61 61),(R u63 Z3270 63),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2070,Z3806,Z2070,Z2070⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2964 u113 113) u123 123) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3467,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R u34 Z2119 34),Z3875,(R u34 Z2119 34),(R u34 Z2119 34)⟩,Z2342⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z2458 u16 16) u47 47),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1259 u17 17),(R Z3092 u59 59),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u53 (R u39 Z1855 39) 53),Z3639,(R u53 (R u39 Z1855 39) 53),(R u53 (R u39 Z1855 39) 53)⟩,Z2228⟩,⟨⟨(R u15 Z518 15),(R (R Z2673 u50 50) u56 56),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R Z3199 u61 61),Z1400,Z1400⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3739,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,Z2259⟩,⟨⟨(R Z694 u16 16),(R u120 (R u119 Z2891 119) 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1510,Z3318,Z1510,Z1510⟩,⟨Z2083,Z3833,Z2083,Z2083⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u18 Z971 18),Z2971,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3505,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨(R u98 Z2151 98),Z3883,(R u98 Z2151 98),(R u98 Z2151 98)⟩,Z2356⟩⟩,⟨⟨⟨(R u72 (R Z403 u71 71) 72),Z2476,(R u72 (R Z403 u71 71) 72),(R u72 (R Z403 u71 71) 72)⟩,⟨(R u18 Z1296 18),Z3111,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u34 Z1917 34),Z3684,(R u34 Z1917 34),(R u34 Z1917 34)⟩,Z2233⟩,⟨⟨Z528,(R u53 Z2710 53),Z528,Z528⟩,⟨Z1413,(R (R Z3224 u125 125) u128 128),Z1413,Z1413⟩,⟨(R u120 Z2051 120),Z3758,(R u120 Z2051 120),(R u120 Z2051 120)⟩,Z2267⟩,⟨⟨Z816,Z2912,Z816,Z816⟩,⟨Z1617,Z3333,Z1617,Z1617⟩,⟨Z2091,Z3848,Z2091,Z2091⟩,Z2329⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2995,(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R u51 (R u39 Z1763 39) 51),Z3575,(R u51 (R u39 Z1763 39) 51),(R u51 (R u39 Z1763 39) 51)⟩,⟨Z2170,(R (R Z3922 u23 23) u87 87),Z2170,Z2170⟩,Z2361⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z2486 u111 111) u128 128),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u82 Z1329 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1938 98),Z3706,(R u98 Z1938 98),(R u98 Z1938 98)⟩,Z2250⟩,⟨⟨Z618,(R u53 Z2761 53),Z618,Z618⟩,⟨Z1439,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1439,Z1439⟩,⟨(R u120 (R u72 Z2057 72) 120),Z3791,(R u120 (R u72 Z2057 72) 120),(R u120 (R u72 Z2057 72) 120)⟩,Z2276⟩,⟨⟨Z822,(R (R Z2938 u59 59) u61 61),Z822,Z822⟩,⟨Z1649,Z3458,Z1649,Z1649⟩,⟨(R Z2112 u97 97),Z3861,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2333⟩,⟨⟨Z1182,Z3004,Z1182,Z1182⟩,⟨(R u34 Z1811 34),Z3613,(R u34 Z1811 34),(R u34 Z1811 34)⟩,⟨(R (R Z2196 u47 47) u59 59),(R (R Z4019 u23 23) u87 87),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩,Z2368⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p228917 ok228917)
