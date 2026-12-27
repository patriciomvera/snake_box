import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s1491695 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 794705) (lf 3359063) (lf 9518817198302440800262)) (node (lf 10268893331) (lf 9150593986187843240088) (lf 138548129792016) (lf 10268893331)) (node (lf 127005875298439) (lf 15504007367) (lf 136351656640566) (lf 127005875298439)) (node (lf 68723570810909) (lf 136905641320629) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 13355901063) (lf 133605361377491) (lf 3539297) (lf 13355901063)) (node (lf 14563877013) (lf 1810525) (lf 13087506460) (lf 14563877013)) (node (lf 3154468903) (lf 1630362445917470762) (lf 15033983072) (lf 3154468903)) (node (lf 1679561) (lf 1711436585662906428) (lf 1679561) (lf 1679561))) (node (node (lf 1171471) (lf 14832803989) (lf 3457393) (lf 1171471)) (node (lf 51131384569869) (lf 123709890863261) (lf 1876003) (lf 51131384569869)) (node (lf 6863008549520194945170) (lf 130307900154029) (lf 15369764960) (lf 6863008549520194945170)) (node (lf 15638012103) (lf 3457297) (lf 15638012103) (lf 15638012103))) (node (node (lf 936828446616682632) (lf 53332287348761) (lf 3391869) (lf 936828446616682632)) (node (lf 53328528777233) (lf 63229100089443) (lf 126455514972206) (lf 53328528777233)) (node (lf 1482905) (lf 134706483585203) (lf 1482905) (lf 1482905)) (node (lf 1679437) (lf 3547567) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1597575) (lf 123709085556881) (lf 3359067) (lf 1597575)) (node (lf 12282159251) (lf 1794139) (lf 100065759117336) (lf 12282159251)) (node (lf 102816082665643) (lf 8121032807) (lf 117660227125306) (lf 102816082665643)) (node (lf 450607) (lf 9150688575524852891828) (lf 450607) (lf 450607))) (node (node (lf 40133852274697) (lf 8929206032956583854226) (lf 3359079) (lf 40133852274697)) (node (lf 50031738724379) (lf 68725987057749) (lf 128653330300956) (lf 50031738724379)) (node (lf 11745419407) (lf 15906726059) (lf 15705071722) (lf 11745419407)) (node (lf 1876173) (lf 16980541660) (lf 1876173) (lf 1876173))) (node (node (lf 9731956875) (lf 1540279456911474710) (lf 3359091) (lf 9731956875)) (node (lf 86321998758028) (lf 9298154428528259072156) (lf 16241680498) (lf 86321998758028)) (node (lf 7852236853) (lf 1925295) (lf 136354475212896) (lf 7852236853)) (node (lf 8560262142083443769480) (lf 3473689) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 14161207443) (lf 123709622509781) (lf 83572547584016) (lf 14161207443)) (node (lf 1368227) (lf 8929260084949279064226) (lf 138550143057966) (lf 1368227)) (node (lf 1531963) (lf 134156727763122) (lf 1531963) (lf 1531963)) (node (lf 14832771277) (lf 3342661) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 873787397950750854) (lf 1728595) (lf 3490139) (lf 873787397950750854)) (node (lf 14429905047) (lf 1558295504352788506) (lf 119856968712216) (lf 14429905047)) (node (lf 6862972516324592599178) (lf 8121032745) (lf 15369453626) (lf 6862972516324592599178)) (node (lf 1630403) (lf 206716307144792) (lf 1630403) (lf 1630403))) (node (node (lf 11476787339) (lf 14564368595) (lf 3359083) (lf 11476787339)) (node (lf 14698127515) (lf 68725987057693) (lf 12214255651) (lf 14698127515)) (node (lf 1433773) (lf 1941613) (lf 123159664394326) (lf 1433773)) (node (lf 6912925767) (lf 3187075) (lf 6912925767) (lf 6912925767))) (node (node (lf 11745222791) (lf 118761685926086) (lf 3424633) (lf 11745222791)) (node (lf 10403111055) (lf 1585320401323032608) (lf 102266258800686) (lf 10403111055)) (node (lf 1499191) (lf 24696946792) (lf 16242221170) (lf 1499191)) (node (lf 6107521035) (lf 3178789) (lf 6107521035) (lf 6107521035))) (node (node (lf 15944596496403) (lf 123709622509721) (lf 100065222246416) (lf 15944596496403)) (node (lf 10773348927599370633250) (lf 1908965) (lf 117659958689846) (lf 10773348927599370633250)) (node (lf 102816283967642) (lf 68727597867123) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832738445) (lf 3359055) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 10134560903) (lf 50033618214931) (lf 3440993) (lf 10134560903)) (node (lf 84628054144109948558278664) (lf 120960977617098) (lf 10940022812) (lf 84628054144109948558278664)) (node (lf 15906218155) (lf 1925227) (lf 136351925076026) (lf 15906218155)) (node (lf 696397) (lf 136905574121688) (lf 696397) (lf 696397))) (node (node (lf 15944059559947) (lf 14832836821) (lf 3539307) (lf 15944059559947)) (node (lf 14698111115) (lf 123709890977949) (lf 1597603) (lf 14698111115)) (node (lf 102816619602099) (lf 8389501005) (lf 15369715802) (lf 102816619602099)) (node (lf 1646665) (lf 3350935) (lf 1646665) (lf 1646665))) (node (node (lf 10035389081661512728588) (lf 118211594469526) (lf 3539321) (lf 10035389081661512728588)) (node (lf 1228942) (lf 15101296856) (lf 119858445107246) (lf 1228942)) (node (lf 100617260679318) (lf 1666395641519816786) (lf 133056611369066) (lf 100617260679318)) (node (lf 129206375243915) (lf 3211559) (lf 129206375243915) (lf 129206375243915))) (node (node (lf 954862087250813074) (lf 136904298930377) (lf 123154966773776) (lf 954862087250813074)) (node (lf 1876149) (lf 1612345848116297798) (lf 15369420854) (lf 1876149)) (node (lf 102816283967642) (lf 68727597867061) (lf 102816283967642) (lf 102816283967642)) (node (lf 183623408467982) (lf 3490127) (lf 183623408467982) (lf 183623408467982))))) (node (node (node (node (lf 1138823) (lf 6510223377) (lf 3408215) (lf 1138823)) (node (lf 10268893319) (lf 9150562459341049888920) (lf 85772107743256) (lf 10268893319)) (node (lf 819750800901554310) (lf 15503777959) (lf 138550679928886) (lf 819750800901554310)) (node (lf 68723570745373) (lf 139104664576213) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 7305658333200028598407) (lf 133605092909203) (lf 3162467) (lf 7305658333200028598407)) (node (lf 972861642219094152) (lf 68725987057755) (lf 119857237147676) (lf 972861642219094152)) (node (lf 1360112928808026126) (lf 1630362445917274154) (lf 1876035) (lf 1360112928808026126)) (node (lf 1745097) (lf 1711436585126035516) (lf 1745097) (lf 1745097))) (node (node (lf 1140973579) (lf 9003002018649834406036) (lf 3482023) (lf 1140973579)) (node (lf 85835946946058649289785356) (lf 139103322218653) (lf 1876131) (lf 85835946946058649289785356)) (node (lf 8929043885775664726162) (lf 1067481769849749676) (lf 126458870415456) (lf 8929043885775664726162)) (node (lf 14564335817) (lf 3522833) (lf 14564335817) (lf 14564335817))) (node (node (lf 5570224147) (lf 66526426882121) (lf 3416479) (lf 5570224147)) (node (lf 53328528744465) (lf 106994141352965631956762658) (lf 128654538260526) (lf 53328528744465)) (node (lf 2039989) (lf 133605898215603) (lf 2039989) (lf 2039989)) (node (lf 14027432139) (lf 3178821) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1204363) (lf 114912656949392) (lf 3391835) (lf 1204363)) (node (lf 14429642899) (lf 1558296054712647754) (lf 102264782405656) (lf 14429642899)) (node (lf 102815948431499) (lf 7047274569) (lf 119859250413626) (lf 102815948431499)) (node (lf 614467) (lf 9298276040562678857908) (lf 614467) (lf 614467))) (node (node (lf 5033287691) (lf 8929206034056095482002) (lf 3424615) (lf 5033287691)) (node (lf 10537361555) (lf 53332555767837) (lf 138548935098396) (lf 10537361555)) (node (lf 1433743) (lf 15772442827) (lf 16241942642) (lf 1433743)) (node (lf 1876181) (lf 16980476124) (lf 1876181) (lf 1876181))) (node (node (lf 9731956871) (lf 1540279456911376406) (lf 3391859) (lf 9731956871)) (node (lf 120956816408724) (lf 1843297) (lf 16644333688) (lf 120956816408724)) (node (lf 1482931) (lf 1892527) (lf 138553498501216) (lf 1482931)) (node (lf 1663051) (lf 3522841) (lf 1663051) (lf 1663051))) (node (node (lf 12013756563) (lf 136903762043093) (lf 85771570872336) (lf 12013756563)) (node (lf 1400995) (lf 827491) (lf 102266795671606) (lf 1400995)) (node (lf 4094124075) (lf 1099011914909499570) (lf 4094124075) (lf 4094124075)) (node (lf 15906513101) (lf 3375433) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1105927) (lf 50033618231379) (lf 3318163) (lf 1105927)) (node (lf 118209782145159) (lf 121510733439131) (lf 123155503644696) (lf 118209782145159)) (node (lf 8633859947400709554314) (lf 7047028777) (lf 126456320278586) (lf 8633859947400709554314)) (node (lf 1663171) (lf 206716307046488) (lf 1663171) (lf 1663171))) (node (node (lf 13624270987) (lf 14832804051) (lf 3391851) (lf 13624270987)) (node (lf 12550627475) (lf 123709890978005) (lf 12215148598) (lf 12550627475)) (node (lf 1433745) (lf 8389501035) (lf 15369683030) (lf 1433745)) (node (lf 5839052807) (lf 3195139) (lf 5839052807) (lf 5839052807))) (node (node (lf 783705509597364358) (lf 972895731106496662) (lf 3449251) (lf 783705509597364358)) (node (lf 10335993998) (lf 1585320401054597152) (lf 11677491246) (lf 10335993998)) (node (lf 3691405335) (lf 24696946768) (lf 16644874360) (lf 3691405335)) (node (lf 7181262859) (lf 3195173) (lf 7181262859) (lf 7181262859))) (node (node (lf 46731190509587) (lf 136903762043081) (lf 102264245534736) (lf 46731190509587)) (node (lf 1417379) (lf 1941733) (lf 119858981978166) (lf 1417379)) (node (lf 12550815914) (lf 66528306159701) (lf 12550815914) (lf 12550815914)) (node (lf 183623811153990) (lf 3408207) (lf 183623811153990) (lf 183623811153990)))) (node (node (node (lf 10134610055) (lf 102158438020455122562727954) (lf 3473761) (lf 10134610055)) (node (lf 10330573015638421454868) (lf 120960977617050) (lf 95667980976156) (lf 10330573015638421454868)) (node (lf 1417357) (lf 59930565173323) (lf 138550948364346) (lf 1417357)) (node (lf 11953940565911115726914) (lf 2072701) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 24740957921293) (lf 16443449557) (lf 3375473) (lf 24740957921293)) (node (lf 14698373275) (lf 139103053766813) (lf 14362632278) (lf 14698373275)) (node (lf 133602945179827) (lf 8389500973) (lf 133055537627226) (lf 133602945179827)) (node (lf 99135754527527676485877768) (lf 3482023) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 10035389081661512728584) (lf 1777753) (lf 3187075) (lf 10035389081661512728584)) (node (lf 10335993998) (lf 15101296848) (lf 123156980039726) (lf 10335993998)) (node (lf 1499317) (lf 1666395641519685682) (lf 136355146301546) (lf 1499317)) (node (lf 129207314768011) (lf 3326247) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 954862087519248530) (lf 123709622395033) (lf 15369109520) (lf 954862087519248530)) (node (lf 125356406571170) (lf 1612345848116297766) (lf 126456051843126) (lf 125356406571170)) (node (lf 68723570860085) (lf 66528305913909) (lf 68723570860085) (lf 68723570860085)) (node (lf 1712209) (lf 3539279) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1204359) (lf 663569) (lf 3424599) (lf 1204359)) (node (lf 12282175639) (lf 9150593986187843141784) (lf 10939990040) (lf 12282175639)) (node (lf 1035923583015338118) (lf 1044962122311188646) (lf 12482797626) (lf 1035923583015338118)) (node (lf 483383) (lf 139104664576181) (lf 483383) (lf 483383))) (node (node (lf 13745036271623) (lf 8043744303020015894674) (lf 3309923) (lf 13745036271623)) (node (lf 1269787) (lf 53332555816989) (lf 123155772080156) (lf 1269787)) (node (lf 11745452175) (lf 15906726115) (lf 1876163) (lf 11745452175)) (node (lf 1876169) (lf 139104597410012) (lf 1876169) (lf 1876169))) (node (node (lf 1140973575) (lf 1761367) (lf 3506545) (lf 1140973575)) (node (lf 85837127537679366701088780) (lf 9298167940976811344028) (lf 15436374118) (lf 85837127537679366701088780)) (node (lf 8929061900174174208146) (lf 1135037413527748780) (lf 128657893703776) (lf 8929061900174174208146)) (node (lf 14027399305) (lf 3375385) (lf 14027399305) (lf 14027399305))) (node (node (lf 10403111059) (lf 66526426882073) (lf 3506557) (lf 10403111059)) (node (lf 319523) (lf 106994141370980030466244642) (lf 133052584837166) (lf 319523)) (node (lf 2039961) (lf 134156727894226) (lf 2039961) (lf 2039961)) (node (lf 14832738507) (lf 3195205) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1335435) (lf 123159329734800) (lf 3440987) (lf 1335435)) (node (lf 12282159239) (lf 1558296054712647706) (lf 13087473688) (lf 12282159239)) (node (lf 129205167038635) (lf 66527500755017) (lf 123157785346106) (lf 129205167038635)) (node (lf 680003) (lf 1693419988130267224) (lf 680003) (lf 680003))) (node (node (lf 9597722763) (lf 1744981) (lf 3457383) (lf 9597722763)) (node (lf 10537361547) (lf 68725987057741) (lf 11677319203) (lf 10537361547)) (node (lf 11745452175) (lf 15772442795) (lf 16644595832) (lf 11745452175)) (node (lf 1026937276964864194) (lf 139104597410012) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 11745239183) (lf 1540278906820018198) (lf 3375481) (lf 11745239183)) (node (lf 120956816408716) (lf 1585320401323098192) (lf 16912769148) (lf 120956816408716)) (node (lf 16443154611) (lf 15705358510) (lf 15436914790) (lf 16443154611)) (node (lf 6107537483) (lf 3391773) (lf 6107537483) (lf 6107537483))) (node (node (lf 14161240211) (lf 123709622509769) (lf 10939924496) (lf 14161240211)) (node (lf 1466531) (lf 893029) (lf 12214362166) (lf 1466531)) (node (lf 3959840795) (lf 133605831098546) (lf 3959840795) (lf 3959840795)) (node (lf 14027432077) (lf 3162443) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 1543626759) (lf 47834460741651) (lf 3375457) (lf 1543626759)) (node (lf 7896026202252887867526) (lf 121510733373595) (lf 15369175064) (lf 7896026202252887867526)) (node (lf 1417261) (lf 128108541542600) (lf 128655343566906) (lf 1417261)) (node (lf 1728707) (lf 16712114393) (lf 1728707) (lf 1728707))) (node (node (lf 11476885643) (lf 16443416787) (lf 3457387) (lf 11476885643)) (node (lf 14698111123) (lf 123709890977997) (lf 12482723875) (lf 14698111123)) (node (lf 1417361) (lf 7315742797) (lf 136353804124246) (lf 1417361)) (node (lf 127008023044231) (lf 3293443) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1187857) (lf 118761685926038) (lf 3473785) (lf 1187857)) (node (lf 1261718) (lf 12986944727638820388896) (lf 13087653934) (lf 1261718)) (node (lf 3691307031) (lf 24696914000) (lf 16913309820) (lf 3691307031)) (node (lf 99740291233316286277107722) (lf 3309861) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 46731190542357) (lf 136903762043033) (lf 13087408144) (lf 46731190542357)) (node (lf 1482925) (lf 2007269) (lf 123157516910646) (lf 1482925)) (node (lf 12550815898) (lf 66528306159669) (lf 12550815898) (lf 12550815898)) (node (lf 183623811153934) (lf 3440975) (lf 183623811153934) (lf 183623811153934)))) (node (node (node (lf 11208351879) (lf 133605092925651) (lf 3490145) (lf 11208351879)) (node (lf 10330573015638421454856) (lf 120960977551514) (lf 100066027552796) (lf 10330573015638421454856)) (node (lf 1941677) (lf 59930564976683) (lf 14362894422) (lf 1941677)) (node (lf 1646787) (lf 1711436585663037532) (lf 1646787) (lf 1646787))) (node (node (lf 42333143965709) (lf 14564368533) (lf 3408241) (lf 42333143965709)) (node (lf 120409073868939) (lf 139103322218709) (lf 14631067738) (lf 120409073868939)) (node (lf 133603213631667) (lf 139104127639757) (lf 136354072559706) (lf 133603213631667)) (node (lf 14027399367) (lf 3547567) (lf 14027399367) (lf 14027399367))) (node (node (lf 10035389081661512712200) (lf 53332287348821) (lf 3219847) (lf 10035389081661512712200)) (node (lf 18143888220177) (lf 15101264080) (lf 11677769774) (lf 18143888220177)) (node (lf 1499289) (lf 134706483716307) (lf 138554169589866) (lf 1499289)) (node (lf 981896882577490058) (lf 3522863) (lf 981896882577490058) (lf 981896882577490058))) (node (node (lf 1237015) (lf 136904298930329) (lf 128652524994576) (lf 1237015)) (node (lf 88859811120682653817520134) (lf 1612345298024710182) (lf 128655075131446) (lf 88859811120682653817520134)) (node (lf 33539064438813) (lf 139104933028083) (lf 33539064438813) (lf 33539064438813)) (node (lf 663625) (lf 3342675) (lf 663625) (lf 663625))))) (node (node (node (node (lf 1335431) (lf 6510223377) (lf 3473751) (lf 1335431)) (node (lf 14429659287) (lf 9150593986187708924056) (lf 95667712540696) (lf 14429659287)) (node (lf 1400875) (lf 1908841) (lf 13087752250) (lf 1400875)) (node (lf 483375) (lf 9298276040563618513076) (lf 483375) (lf 483375))) (node (node (lf 22541666230281) (lf 8929188018558074372242) (lf 3342691) (lf 22541666230281)) (node (lf 50029725442059) (lf 68725718605853) (lf 15369207836) (lf 50029725442059)) (node (lf 1433771) (lf 15906726091) (lf 15436636262) (lf 1433771)) (node (lf 1745101) (lf 16980541676) (lf 1745101) (lf 1745101))) (node (node (lf 3154255887) (lf 1540279456911474758) (lf 3539313) (lf 3154255887)) (node (lf 85837127663781805736280076) (lf 9298167940976811278492) (lf 15704809578) (lf 85837127663781805736280076)) (node (lf 1482805) (lf 1925351) (lf 133055940280416) (lf 1482805)) (node (lf 15638143177) (lf 3408153) (lf 15638143177) (lf 15638143177))) (node (node (lf 12013723795) (lf 66526963769369) (lf 3383707) (lf 12013723795)) (node (lf 811043) (lf 8634112179769926238370) (lf 136351119769646) (lf 811043)) (node (lf 136351657132184) (lf 134156727894194) (lf 136351657132184) (lf 136351657132184)) (node (lf 15906480331) (lf 3293509) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1335443) (lf 123159329702032) (lf 3473755) (lf 1335443)) (node (lf 14429642887) (lf 1558296054712582170) (lf 117657945423896) (lf 14429642887)) (node (lf 129205167022219) (lf 8121032777) (lf 12483076154) (lf 129205167022219)) (node (lf 811075) (lf 206716307144808) (lf 811075) (lf 811075))) (node (node (lf 10403045515) (lf 102762974726248130400632852) (lf 3506535) (lf 10403045515)) (node (lf 12550643867) (lf 53332555702301) (lf 11678277678) (lf 12550643867)) (node (lf 11745419407) (lf 1062978719843958954) (lf 16913031292) (lf 11745419407)) (node (lf 1630279) (lf 3162371) (lf 1630279) (lf 1630279))) (node (node (lf 11745222795) (lf 119311441748119) (lf 3408249) (lf 11745222795)) (node (lf 120956816359564) (lf 1585320401323098144) (lf 100067235512366) (lf 120956816359564)) (node (lf 2007221) (lf 202317388120144) (lf 15705350250) (lf 2007221)) (node (lf 7181393995) (lf 3522845) (lf 7181393995) (lf 7181393995))) (node (node (lf 14161436819) (lf 136904298930391) (lf 95667175669776) (lf 14161436819)) (node (lf 1859747) (lf 1876195) (lf 13087719478) (lf 1859747)) (node (lf 102816351084699) (lf 2007157) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906611405) (lf 3342667) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 9597689991) (lf 63228026216531) (lf 3408225) (lf 9597689991)) (node (lf 1253401) (lf 120410684874907) (lf 136349643374616) (lf 1253401)) (node (lf 1417387) (lf 136355080077512) (lf 133053390143546) (lf 1417387)) (node (lf 1859779) (lf 16712016089) (lf 1859779) (lf 1859779))) (node (node (lf 13624369291) (lf 14295916693) (lf 3506539) (lf 13624369291)) (node (lf 12550627467) (lf 139103322218715) (lf 12483584058) (lf 12550627467)) (node (lf 11678351504) (lf 7315742765) (lf 123159932829786) (lf 11678351504)) (node (lf 1035937878814244998) (lf 3326211) (lf 1035937878814244998) (lf 1035937878814244998))) (node (node (lf 9346855575561) (lf 118761685827734) (lf 3506553) (lf 9346855575561)) (node (lf 1261710) (lf 123709823844560) (lf 117659421818926) (lf 1261710)) (node (lf 12282388631) (lf 1990771) (lf 136354877866086) (lf 12282388631)) (node (lf 129207314784459) (lf 3326245) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 810733705035423890) (lf 136904298930389) (lf 119856431841296) (lf 810733705035423890)) (node (lf 1876141) (lf 1892455) (lf 12214640694) (lf 1876141)) (node (lf 12550750362) (lf 68727597867093) (lf 12550750362) (lf 12550750362)) (node (lf 183623811121166) (lf 3457359) (lf 183623811121166) (lf 183623811121166)))) (node (node (node (lf 13355835527) (lf 133605361361107) (lf 3514795) (lf 13355835527)) (node (lf 14563877015) (lf 120410617757850) (lf 102265050841116) (lf 14563877015)) (node (lf 1433647) (lf 1630362445917470794) (lf 14631329882) (lf 1433647)) (node (lf 1745091) (lf 1711436585663037500) (lf 1745091) (lf 1745091))) (node (node (lf 112710479093899) (lf 16443482325) (lf 3441009) (lf 112710479093899)) (node (lf 8043618171440365453450) (lf 139103322218701) (lf 15033720928) (lf 8043618171440365453450)) (node (lf 133603213598867) (lf 139104127639725) (lf 138553095848026) (lf 133603213598867)) (node (lf 14564270279) (lf 3383707) (lf 14564270279) (lf 14564270279))) (node (node (lf 9731956877) (lf 66526963769431) (lf 3375485) (lf 9731956877)) (node (lf 53328528777241) (lf 1859683) (lf 15369355310) (lf 53328528777241)) (node (lf 2039991) (lf 134706483716275) (lf 2039991) (lf 2039991)) (node (lf 1053954476615417994) (lf 3350935) (lf 1053954476615417994) (lf 1053954476615417994))) (node (node (lf 47832447000599) (lf 8265118743802991411352) (lf 136349106503696) (lf 47832447000599)) (node (lf 100617059360903) (lf 15638257863) (lf 133053121708086) (lf 100617059360903)) (node (lf 68723570860061) (lf 136905641320661) (lf 68723570860061) (lf 68723570860061)) (node (lf 5436416017) (lf 3424597) (lf 5436416017) (lf 5436416017))))))
set_option maxRecDepth 65536 in
private def p1491695 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b22afc20103e5 0x119c21445618386 0x150c18485488ac7 0x159622984508a87) (w 0x159e2288453087d 0x114c20c456986aa 0xb4c2b6c4510ad7 0xe322b8c3910adf)) (q (w 0x119c22645738612 0x15de2b1844c8aeb 0x15e6184857305f2 0x10ea2b0c1e30ac1) (w 0x38c169457b88ce 0x4fc008457d840e 0x53c1c5413f81da 0xde40bd839e8aff))) (q (q (w 0x6f40e1825682f7 0x160e2bd84288b03 0x16161c9856706a1 0x5022c3c3330612) (w 0x8c42b045898296 0xa7414d82d905b6 0x16360b080fa8b17 0x163e26b808701a9)) (q (w 0x147628e84bb0021 0x13bc259804f0021 0xefc22f4591899e 0x14cc25d80fa877f) (w 0xfde22183f68977 0x10221fcc41f07f1 0x164e20a840988ce 0x12f628f84bd0021)))) (q (q (q (w 0x4228fc40908bd 0x42297c4cd0a5e 0x4225fc4bf0a42 0xfa2290c507096e) (w 0x16561eb819b0772 0x165e15f82bd0359 0x422ccc11d0755 0x2e400844c38986)) (q (w 0x114c202459b816a 0x167e23384008b3b 0x12cc00845a1889a 0xef41ee44b389de) (w 0x92c2ce83f4877b 0x167c20a43dd83ee 0x168e23184608b3b 0x1334274813101f5))) (q (q (w 0x4c426845a58aaa 0x1444275858d0312 0xf8c0cd44b7896e 0xbcc17a83a68b1b) (w 0x155426680fa8b4f 0x16a605b813e899b 0x13bc2d445ab89aa 0xf5a2d4c5ab0312)) (q (w 0x3521dcc0f10772 0x5621ebc0b30102 0x12f22d5c0e901da 0x16b605d80b70166) (w 0x16be0c8819504b1 0x16c605b80b30021 0xfc21dfc3bf07e1 0x118c20545b388ce))))) (q (q (q (q (w 0xa34201c4030817 0x12bc26a80108b6b 0x16bc2d580108b6f 0xbbc17a83648b57) (w 0x41607481048b73 0x11022ddc13902e5 0x97c27343bb8776 0xa9c29b45bd89ae)) (q (w 0x10c22dfc4a50a96 0x159c1c9443188ce 0x170607a81668acf 0xe4a224c4670891) (w 0x22c00845c3889a 0x52c0ba45c5811e 0x172622d83ae8b8f 0x172e078800107a2))) (q (q (w 0x2ec2d6804b08ed 0x112e231844a8b9b 0xebe1d883af0001 0x12fa1d8c5a30879) (w 0xbbc17445cf816a 0x15ec1f842e981de 0x17462b383548af7 0x7222e9c23b0711)) (q (w 0xa4c0bb41c9860e 0x10d622184348bab 0xeaa219c4630865 0x65414f45d7847e) (w 0x116c1f645d98326 0x176e19983a287db 0xeb22eec59f0875 0xccc1a943ad829e)))) (q (q (q (w 0x15d62ba83f08bbf 0x9622f0c1e50535 0x9b40d645e38116 0x9e40d645e584d2) (w 0x17a603680d48bcf 0xe622f5c2650721 0xe622f6c30706de 0x4140ac4315862a)) (q (w 0x17be04480d500d6 0x121624684850021 0xf8a2f8c0f5026d 0x17260cd80010b92) (w 0x1d40388029004a 0x9606e809b013a 0x17ce1a5834905cd 0x4122fac23305b1))) (q (q (w 0x9640ac8303025e 0xbc2d5806d00d6 0x59a097c0d901aa 0x12406b45f78be2) (w 0x17ee09e81588bf3 0x17f616e81e905b1 0x17fe0d081a70506 0x6b411d83430749)) (q (w 0x35c03280d88c03 0xb6c2b082d88c07 0x16562ca80f08ac3 0x70e16d81c305b1) (w 0xb9a302c37d0749 0x69c16342e785de 0x81c16942c5858a 0x181e20f8444858f)))))) (q (q (q (q (q (w 0x16da304c23f06c9 0x364035802f003a 0xea4274460b81aa 0x17862f0829e8c1b) (w 0x77a104c20905b5 0x77e14d8299006e 0x183e0a683610711 0x1722308c333063d)) (q (w 0x179a109c2190426 0xe040a045c984ee 0xe4a0a0c36506da 0x15be18482670ade) (w 0xb3a2f3c2a3051d 0x10722c9c28d0b26 0x8041a946078c0e 0x185605880d68c27))) (q (q (w 0x15ae202856b059d 0x185e21282e505f1 0xe421f4c3e90335 0xe742308463089e) (w 0xdbc1c184e90546 0xbf40aa824a8c33 0x107c233842f0802 0xe4a0aac41d082a)) (q (w 0x138418482f90aee 0x15de192836485fb 0x1876128861b8476 0xbe230fc37f0aed) (w 0x18861a785838b06 0x15da311c3090402 0x4fa312c3310c32 0x16f43124627821e)))) (q (q (q (w 0x8fc16c462989ce 0x15dc316c23b0c57 0x187430f862909b6 0x187626c84d5036e) (w 0x166a30fc1b704a1 0x187414f84af09aa 0xdfc31284e68b37 0x166e193859a8c3b)) (q (w 0x86128802104a9 0x18b426d461b8c36 0x187626c85770c3a 0x16f41bf84df0629) (w 0x166e12d859b0c36 0x136c2bb825b0c55 0x15da2cdc61d0b36 0xc9c2cd8299047e))) (q (q (w 0xd3c30382cc864f 0x10322cdc2010aef 0x186e147845108a6 0x18760bf817309a1) (w 0xb62312c1fb05b5 0xd1c193462984b6 0x187e010861e864f 0x1184231843d0c25)) (q (w 0x13a41b2836f073a 0x18ae048825888c3 0xa8c198832508c1 0xc9c0d6833d09d2) (w 0x3ea230c4df09aa 0x18b626f84af0296 0x136a317c26f0629 0x7bc0f5846105b6))))) (q (q (q (q (w 0xc9c26f84d5035a 0x118414c84d888c3 0xc9c0d681ef03ce 0x166a0f3c4df09aa) (w 0x3ea193c2a30b7a 0x137c25784618702 0xc9431683668b37 0xc52192c3410b36)) (q (w 0x6b4118859b846a 0x79c26a84df064a 0xa34052858e864b 0x99c2218487081e) (w 0xd3c2bb82450882 0xa8c2738201064e 0x844198833d09d2 0xc94273830903ce))) (q (q (w 0x91a193c4e109b6 0x8040d8834f0bba 0x87426b85bd0aef 0x139c1848327035a) (w 0xcc426a84df064a 0x136c27081e70422 0x16f41848576864f 0x10ec1a9457789ce)) (q (w 0x91c20084670bbb 0x118418a462d8402 0x12bc0d8862d04b6 0x79c108833109be) (w 0x87c0d6834109c2 0x88426b84df09aa 0x136c0f3832709b2 0x136411084d70aee)))) (q (q (q (w 0x84419884db064e 0x1342193c4e103ce 0x7ac16d44618176 0x17242cd457783de) (w 0x12c2d8459b835a 0x108c22d83e28c5b 0x15dc19343e38336 0x8c411982d68aef)) (q (w 0x15dc26f84d5035a 0xf8a16bc1e7064e 0x91c0e682e504c6 0xfc40d881f30c42) (w 0x10ec2218467080e 0xb5c0fd834f0882 0x87c10e84d909ae 0xc242bb81ad045a))) (q (q (w 0x137c26e84ad09a6 0xcc418c835709aa 0xc9427381e70422 0xc2417c41e789c2) (w 0x98e10082cc845b 0xb5e1308165090d 0xcba0f3c34703cd 0x766008862703b2)) (q (w 0x36c0e5816f065d 0x9640d7801f0abe 0x57c0a081d9011e 0x12bc20a846707e2) (w 0x5061b681e709aa 0x1403381b704b1 0x187c12d82cd0282 0xa8c1b684d50402))))))) (q (q (q (q (q (q (w 0x5061b2837d09d2 0x5da0ecc02508dd 0x133c0c284d10b52 0xfc06443258c56) (w 0x1e430e849b015a 0xda41b783810742 0x107420f8465064a 0x135400882a3059a)) (q (w 0xdf41d3403f895e 0xfc193c4e9064b 0x50419681e7036e 0x9d412d84df035a) (w 0xfe10084d50c3e 0x171412c801f01b1 0xfc00184d5095e 0x140db85e2807f))) (q (q (w 0x118201fc4d5007e 0x57c2674141830a 0x17841f1c1410703 0x13540d6803f09b2) (w 0x9bc30f403f89be 0xfe26a803f09b6 0x74410c80150001 0x7dc123824b076a)) (q (w 0xfc420084130abe 0x10541728467084a 0x8040d882cd02aa 0x137425684d305ae) (w 0x135c26784e10632 0x5042f041558546 0x13540d6815509b2 0x17f20aac4cf09be)))) (q (q (q (w 0x18b406c42d784b6 0x642d842e581aa 0x6617280d700c2 0x4fc0bc832d06d9) (w 0x6400d80d10092 0xb6c23781f105ca 0x135425781fb040a 0xc2c01481ba80c3)) (q (w 0x11bc14680130426 0x35c00c80a50b62 0x7dc0f9804103a2 0x114c1f583f5081a) (w 0x92c200840508ce 0xb7413e848700fe 0x134c15081f103d2 0x135426e84af095a))) (q (q (w 0x126a00cc1b103c2 0x10c06b80af004a 0xf141fa81f70082 0x1004202846708a6) (w 0x11bc243807f0496 0x6416c820904fa 0x78426e84ad09a6 0xb5c0c284d10362)) (q (w 0x13840c284d100c2 0x136c26784d7035a 0x137c26a835702aa 0xad414c4019807e) (w 0x136c00c84d903ae 0x13540d6835702aa 0x79c193803f09be 0xc2c20986168033))))) (q (q (q (q (w 0x540008213076a 0x91c12581d10432 0xfc4200855f03ee 0x105420f8467085e) (w 0x8040d882cd083a 0x660af8018804b 0xb3201fc629048d 0x66a030c24b0b3a)) (q (w 0x115c1c9413f87ce 0xb3420e8155883e 0xd920f8c2010612 0xe2a10cc36f05be) (w 0x5361b2836d029a 0x53416f82fd09cd 0x5da13ec4df0736 0x61426885b1021e))) (q (q (w 0x23c2e28091099e 0x12bc13e81af04b2 0x135430f825b09aa 0xa8c0f8410f8032) (w 0x138427385bd04fb 0x139c12d82fc85af 0xb5c26d81b10bfa 0xb7c27084d5035a)) (q (w 0x137c00c839b029a 0x7c216bc10f09ae 0xa8415a84db0b7a 0xb5c26c81d70532) (w 0x13540d684e1021e 0x43e00c84e709be 0xd941b785690719 0x804270830905be)))) (q (q (q (w 0xb3415083a483e3 0x10a41b78467082a 0x138418482f90af2 0x21c12c42d78402) (w 0xa1c0f882d7035e 0x79c26d861f04b6 0x13a400c84e709aa 0x165c1d542e5821e)) (q (w 0x13540f382e50617 0xb9608784e909be 0x16f40d881f105ad 0x135c27384e103ce) (w 0xc2c26d41f189d2 0x43c27482e503e2 0x6426f84d503ce 0x1354135861e8033))) (q (q (w 0x119c1f8855e821f 0xb340128415039a 0x8e430284e90546 0xc540d8820104b6) (w 0x137c26e84ad09a6 0x13840f3831906ae 0x107c20841f186fe 0x136c0f884d685cb)) (q (w 0x7c42e4831483e3 0x69c26a84df021e 0xa62087c01906fe 0x7c619583150472) (w 0x136205ec0bd053d 0xd9426f810f03e2 0x92087c01906fe 0x18640f8c2a30672)))))) (q (q (q (q (q (w 0x134c30f84d70b7a 0xd5c26a84dd095a 0x138408784e70632 0x641c184e90476) (w 0x157c2ba85728617 0x187c26b85bd0362 0xc2c26c82990396 0x138408784e709aa)) (q (w 0x6411f823b06de 0xc2c16c84da8617 0xc2e00c823f0476 0xcac14c827d09b1) (w 0x43c273826909b6 0x13a412d836509c2 0xc2c00c8239074a 0x6c417e427d83ce))) (q (q (w 0x96c1b282df09c2 0x43c273827d09ae 0x7c4311427d8616 0x137425684d30b7a) (w 0x7c626b81b109ce 0x133c193c18509a1 0x35c04180850b52 0x7ec0fb804101b2)) (q (w 0xbf4132848705ba 0xfd41ab81f109b6 0xc2417c842b08a6 0x139c27084d70362) (w 0x136c2de82d683e3 0x7c427483a5057a 0xb7c1b484e70632 0x138426b81b106ca)))) (q (q (q (w 0x136c2de826283e3 0x136414c82a10566 0x10a4233841503e2 0x135c18481b105f2) (w 0x79c26a832b0c3e 0x43c273801909c2 0x9f4185836505be 0x43e11684e08033)) (q (w 0xb720f8c1fb06a9 0x5d2116c2db0472 0x165c1d2427d815e 0x661a3801885af) (w 0xbe600c82310be9 0x1a611280690bd1 0x55420842fd89aa 0x1364052828d02ab))) (q (q (w 0x93c185c30901aa 0x138410882dd04b6 0xad417e81e90542 0x137c26a82f9035a) (w 0xbc06c43b58032 0xf9e12783c581aa 0x9f424d82a70615 0x564267818509a2)) (q (w 0x4426c80d9003a 0xd8c10884af09aa 0x79c1ae82d709d2 0x96c11184df09aa) (w 0x138416c8019049e 0x6417c82fd076a 0xb5c1f382d885af 0xed417c801905fa))))) (q (q (q (q (w 0x110c203803e85af 0x135c0d8810f085a 0x8441da82d70442 0xfe00c82df09c2) (w 0xbf415a83e30539 0xc54317859b0462 0xd74195803f09ce 0xfe00c84d509be)) (q (w 0xb72087c1e50ac1 0xbe403441e583d2 0x91a034c01909aa 0x43c19741e98b42) (w 0x8740d6803f03ce 0x137c26a801900d2 0x3540b780be821f 0x79412782d7878a))) (q (q (w 0x8740d682c10446 0x6b20f2c4df09aa 0x137c26a821d0bfa 0x15fa17cc01900d2) (w 0x7941b382f904de 0x8740d6803f057e 0x137c26a801900d2 0x7b406741e5821e)) (q (w 0x17c416d82d700f2 0x17f412782710412 0x135410e81ad0446 0x7c416d420989be) (w 0x10fc27084e70612 0x139c2b9845108a6 0x96c270836f04de 0x794104836705b2)))) (q (q (q (w 0xfc00c8069021e 0x5bc08b811080d3 0xb62087c035095e 0xe542734111856a) (w 0x1004233844d0ae6 0x6c4088825b048e 0xa74087836706de 0x6b40eb82b5065e)) (q (w 0x1a4110821f09ae 0x8440f384d509be 0xfe01f84e10032 0xb9a034c19705d1) (w 0x3b40a2410f81de 0x40e07481028223 0xe220a2c1950449 0x3b40a141e585ea))) (q (q (w 0x79e0ca82288287 0x772089c0eb0225 0x65411341938326 0x7c60ca822a83bb) (w 0xe1a0c8c191036d 0xbd42bf41b785ea 0x87e17a838a8413 0xc5a112c2f30685)) (q (w 0xbcc1a2422785e2 0x8ae07685888453 0x17ca16bc2f50ba5 0xbd430742e781de) (w 0x5060c4814085d3 0x86a0c5c18b03a9 0x39407e41d5831a 0x39e07382e281cb)))))))) (q (q (q (q (q (q (q (w 0x84a07ec15d096d 0xedc000418d831a 0x61d980008427 0x3c210dc3d101e1) (w 0xf5407842e387a6 0x66e1f2819a81e3 0x8ba0ddc3eb0375 0x118c1e6422f87fe)) (q (w 0x8be229822e85f3 0xf0a17ec4430781 0xf841e5430b87c2 0xcae1f083ce862f) (w 0x21a1c45b0845 0x1174171400188ba 0x66e22e819a85c7 0xf6a09fc413027d))) (q (q (w 0xf7c109434587be 0x3a607480108427 0x42077c0ef0021 0x3b400840eb81d6) (w 0x3ce079801081db 0x421aec4c50021 0x126400843878992 0xe2e26580108713)) (q (w 0x421d9c4c70021 0x1c07d401188da 0x3600680fa800f 0x3ea007c00f01f5) (w 0x63c07340fb8972 0x149426140e785d6 0x43e0cb810e831f 0xba2173c2ef05cd)))) (q (q (q (w 0x65c07742e9846a 0x3ee29280fa81df 0xe1a175c52706b9 0x12841c4435d8a56) (w 0xe26296838a870f 0x421c5c5290765 0x7a42b9401188ea 0xfe1a3803e83d3)) (q (w 0xfca1d9c23105b1 0x6141c043b58816 0xede03783668703 0x3b21e0c03f0699) (w 0x5121e1c00d000e 0x44a1dbc365076e 0x2bc0654035806a 0x2940aa828e8197))) (q (q (w 0x13540a0858a82ab 0x18221e2c4cf09be 0x8d41b643cb8466 0x29406b423586ce) (w 0xb940fa828f0082 0x73c308843707f2 0xa8427182dd03f6 0xf2c16f84e909b2)) (q (w 0xdb611c82b3057a 0x1844219843d06a5 0x166430043cb8666 0x7ec1e584e9079b) (w 0xdb427182db05b2 0xfc26a84df035a 0xf4611d82d8879f 0x77c26c81cf079d))))) (q (q (q (q (w 0x135426f81ad06da 0x77e16f803f09c6 0x77c1b2836d07a1 0xfc26a84df035a) (w 0x137c0d6836d0766 0xa3a0efc03f09aa 0xa9c05483a30a3e 0x404074436d82fe)) (q (w 0x3540ac802f0156 0x17f40ef40e981b2 0x184410c839c8767 0x86619984330b46) (w 0x7e40fe81b30319 0x10410c83f303ea 0x84405280a701ae 0x12b426e828b051e))) (q (q (w 0x1bc0a241fd839e 0x41c1b7861d06ca 0xc8c1d1839d05be 0x102421a845f0c22) (w 0x135c0fe8219881e 0xccc14481e1034e 0xb0424d82a1039e 0x17e418b81d8879f)) (q (w 0x22c30885b70872 0x35416f801b00fa 0x294053814d01ae 0x137c145828f0422) (w 0x69c25684d309ba 0x552053c39b03c2 0x5dc09f83b90626 0x5241bb8425084e)))) (q (q (q (w 0xe7407381070306 0x117c30883230746 0x29c2078409086a 0x9bc13884e7090e) (w 0xdb426883cf014f 0x137415082c10936 0xbdc1ab84ad09a6 0xecc12d81df03c2)) (q (w 0x138c1e081cf0666 0xb7c1e54107807e 0xb6c0a281fb029a 0x138c26f828307ae) (w 0xe6c0ef81a7007e 0xa9c0fe84e2828b 0x7840d384d70432 0x73c15381df0512))) (q (q (w 0x29c01f84e30666 0x1374153836d09a2 0xbdc1ab84ad09a6 0xccc1d9825b03c2) (w 0x138c0ef83c1039e 0x57426740a7807e 0xa0c0a284d1030a 0x13420a2c1df034e)) (q (w 0x33405781498702 0xd8c113830482ab 0x133c07482590c16 0x16dc0c281b5011e) (w 0x2bc05680ab09a2 0x7b40aa8145019a 0x41c053849b05b6 0xf0427184d5039e)))))) (q (q (q (q (q (w 0xfc1d9828903be 0xd4c1d8839e807f 0x3c00385b6814f 0x7ac1d540e9801a) (w 0x13a40ef82bf05b6 0x5742ff403f807e 0xad414c8221078a 0xad41e281e302be)) (q (w 0xfc26c82b505b6 0x6d412c403f83be 0x9340a9835a820f 0x133c226859f0892) (w 0x994243815d071e 0x138418481b103d2 0x135a0a2c371042e 0x8cc11c81450c3e))) (q (q (w 0xacc26c82bd09d2 0x139426a84df035a 0xa320a2c4e7007e 0x100c12441538a3e) (w 0x147c1454155851a 0x138c19981cf073a 0xefc0f94183868e 0x76619981cf073a)) (q (w 0x6bc0ec834709c5 0x60c10b84d704a2 0x8e40fd84e90542 0xdc415984d90466) (w 0x13a401f84e509ce 0x135426f81ad057a 0x6b411c82dd028a 0xc520a2c4d509be)))) (q (q (q (w 0x137c0d6823f0472 0x11120d7c14509aa 0x73c1a7828b05ca 0xa841a384e30666) (w 0x766274821703f6 0x76426b82ff04a1 0x6bc1cc82dd060e 0x8fc11982bd0472)) (q (w 0x137c0d682b309b2 0x51401f84e509aa 0x137c0b180e8828b 0x2a40a983a0835f) (w 0xc6c1ce415382fe 0x7662d1828b06b2 0xb620efc3f703f1 0xcc41a741e3828a))) (q (q (w 0x101c27483bb074a 0x6c40f4824706e2 0xa9c0c141e98612 0x5b41ad418386e2) (w 0x177420484490522 0x60c24d80cb09a2 0xf3427483710666 0x13841a384e3039e)) (q (w 0x8ec11e825b03d2 0x85c26a84df035a 0xfc27282db03f6 0x6b413484d7028a) (w 0x78c27384d509be 0x5b602580d88197 0x2d42db808d0416 0x133c14c803705b6))))) (q (q (q (q (w 0x78c118829b0282 0x51426a84df035a 0x16da065c0cb09b2 0x8612a802100ca) (w 0x16520a2c2a702a5 0x78a0a9c33b0672 0x137c0d680cb04ee 0xc40bb40cb89aa)) (q (w 0x60e00f82588063 0x3a20f1c2a10755 0x21c12a40e989be 0x7ae199839c83d3) (w 0x7b61c1821d06c9 0x84a0fcc38506cd 0x7dc0f9802b002a 0x92c03181d507fa))) (q (q (w 0xac0c54063848e 0x41a0eac1f703e6 0xdc40f540938126 0x7ae0d8824a820f) (w 0x5da073c34301cd 0xfb42c641f3821a 0x52c08841d583aa 0x234080811182b2)) (q (w 0x9cc13581ac83f7 0xaa412e82cc83fb 0x8e619f83aa8433 0xfba034c34700d1) (w 0x17b41a742138426 0x168c20d83bb073a 0x844010423d882e 0x69c0654021851a)))) (q (q (q (w 0x4340b9424d8346 0xcc41d3425d827a 0x854109818a84d3 0x91c01580150332) (w 0x167c2af81f700c6 0xb3403084150b66 0xcfc1d340158402 0x81c07082d08057)) (q (w 0x18e303835280c3 0x79a0c5c56d059d 0x69c11241998462 0xb1c3038354834f) (w 0x85c1244213840e 0x9c604480d484d7 0xe9a13bc11d074d 0x18c163428b829e))) (q (q (w 0x9cc26b4063840e 0x73410880250032 0x50c2f3859306ae 0xf8c05984e109b2) (w 0x5dc1a38173014a 0x134c26e8319021a 0x6bc0b1825b095a 0x136200cc15f0292)) (q (w 0x640f982a307c6 0x1054199840909c6 0x11bc071857d00c6 0x6bc0b28487026a) (w 0x96c26d84e90292 0x61413e84d08033 0x9ce0ad814b099e 0x121c15080a1019d))))))) (q (q (q (q (q (q (w 0x11bc103857d059a 0x9cc07481350236 0x54c30940a184b6 0xc44187837906ee) (w 0xeec2b283930722 0x134c26e841b0832 0x96c0508273895a 0x98e13982628143)) (q (w 0x96c050849b0562 0x136c274801909ce 0xde41bb81528033 0x15941b883908143) (w 0xc441c941538832 0xe641af832e84e7 0x13640a1828f0396 0x5cc05283e30166))) (q (q (w 0x138c1aa81f3060e 0x106c19984090776 0x81c2be8063082a 0x45c243846f01c6) (w 0x58c0b2811d026a 0xa460a4815f035e 0x98e148826309cd 0x6bc1f1811b0199)) (q (w 0x46c02f81368523 0x126c0588615019a 0xa8415182b109b2 0x8426c426384c6) (w 0x7cc05283e3016e 0x8f4204833309c6 0x38c26b82d1082a 0x121c2378261040e)))) (q (q (q (w 0x5240d78165026a 0x28c11b807a8043 0x16dc00f801704a6 0xf5c06c80af016e) (w 0x61426880870b1e 0x121c0b0815d099e 0x139c2de826704be 0x1364148849a810f)) (q (w 0x8415082a30562 0x136c2748263010e 0x2ac25940198032 0x21e0e7828e8043) (w 0x12ca010c0ad0041 0x8de27c800f001a 0x40e00e81290205 0xd9211bc007046d))) (q (q (w 0x170a11dc23b0462 0xea4281423d8b3e 0x12ca129c2a1054e 0xa12131c0b70166) (w 0x8da140c2810346 0x1ac0b9423789f2 0xd1c27e428582ee 0xa6610284708523)) (q (w 0x13ac1a58187099d 0x984244808304c6 0x1024043429b81ae 0x29414d82cd082a) (w 0x8da148c29101ae 0x6c076429b82c2 0x66412b42a980ce 0xace03380ec8333))))) (q (q (q (q (w 0x9540c8c1bf0321 0x2e42e742bf84b2 0xb9604580d4858f 0xb52082c1050221) (w 0x95a16ac5df0c0e 0x6420e0c1c70382 0x64612c8255003e 0x416082801d0221)) (q (w 0x71e1b983750b29 0xa7214fc1dd053d 0x1472058c0b10576 0xa7215dc08d0112) (w 0x2f605e81dd0466 0x2e001800b0129 0xe601c803b0b95 0xea20eec33d074d))) (q (q (w 0x8ac1d383290baa 0x7740ca81fd076e 0xdf41b3836500de 0xbcc1d341dd8476) (w 0xf0a0eec37d03ba 0xe640a582f10056 0xd940ca806f03ba 0xd520eec37d06ce)) (q (w 0x81423c41fd840a 0x75c15a829c85ff 0xc1e0c484f8856b 0xc1c2e480bb0569) (w 0x65413c83490782 0xd941b3806f0456 0xd04086832e856b 0x52c0d481d70786)))) (q (q (q (w 0x6c415080148353 0xc64197816f053a 0x148c26082f30512 0x5bc14b80d482df) (w 0x27c2a685330a82 0x6a412d827f035a 0x27e0ca806f0456 0x5be278818909ad)) (q (w 0x6a6270818909f5 0x7520ebc1890031 0x80400a8219055a 0x13b427b84f50a06) (w 0xfdc20a81d70962 0x6c412384070b3e 0x75c278401584b6 0x6e41a481a9002a))) (q (q (w 0xa2411082b5013e 0x8440ee83570632 0x561b383650476 0x15f406a85cd01b1) (w 0x2bc06a409f8922 0x27c15182a50956 0xf0a04fc201059a 0xa34052814b03e6)) (q (w 0xa8c04f84150812 0x13e427984f50a06 0x93c1a481d70456 0x541db826f04ea) (w 0x1bc108819503ba 0x8ec12d836706ca 0xdc0c94015868e 0x43408e832f02ee)))))) (q (q (q (q (q (w 0xd1c18a81a10442 0x1bc0a583c30456 0xbc41b38365032a 0x5da01bc0150732) (w 0xdc1db809f8176 0x4341a383150346 0x8ac0a582f10786 0x1bc0ca80150732)) (q (w 0xd7200ac36706ca 0xde2a8800d000e 0x1482037c131000d 0x6a6288800d000e) (w 0x3620dcc1850a41 0x12ca0eac08300a2 0x61427941b98372 0x62419341d78a16))) (q (q (w 0xa3c1da81f483bb 0x86612f859283e7 0x133a11dc00f0351 0x6140c3829b0262) (w 0x494142424f82ba 0x20604080b301a6 0x13c069c0ed02e1 0x3ec0ea80d7024a)) (q (w 0x3b40b941258102 0x4940ea80b701d6 0x58409880fb0102 0x28a040c24f01fa) (w 0xfc03d801704f6 0x1ee041824d01b2 0xe4412d81e90b79 0xdbc17484190aca)))) (q (q (q (w 0x81c07083a705a2 0x1ec26d801903c6 0x16dc24d81730286 0x139c0bb80b7015e) (w 0x47409a846f050a 0x160a03dc0e9022e 0xc2427883550362 0xb7c1b184fb04b2)) (q (w 0x73c27e832f068e 0xeac28140a38396 0x28a076c2a1054e 0x11c0f980d9003e) (w 0x50c07682050312 0x13cc24e808302e6 0x29405d80af04c6 0x4d4238828502ee))) (q (q (w 0xa6c2808117023a 0x3f4040807b0312 0x5940b0815d049e 0xa4c11981e680f7) (w 0x177c2bd81f48103 0x792041c205039e 0x822051c3a7047e 0x36207ec367046a)) (q (w 0x1ac0ac4125803a 0x5860c5839080d7 0x28e19f80a30471 0x5ca0b2c2170431) (w 0x175c0f2418b8286 0x8261a484fc83d3 0x6da10cc14b02e5 0xa9425541e983d2))))) (q (q (q (q (w 0x2cc25f42338546 0x64211fc50d016e 0xb9c1b3424f8126 0x9d6102856e84df) (w 0x4ba13dc34b057d 0x704113412f8122 0x6d40ac8363060a 0x2440fd81010126)) (q (w 0x38c13a4093800a 0x46c16080ce836b 0x61c28881a90bca 0xd32067c26d007e) (w 0x1c08b811d065e 0xa1c0d081a50326 0x87405f8079019e 0x93c12b83630442))) (q (q (w 0x36406a8051003e 0x16bc03d81590222 0x56c04980050006 0x2440928091025e) (w 0x6e2001c15f025e 0x8da049c051009e 0x4c405fc1a9030a 0x9ea067c00302c6)) (q (w 0x1406d812580da 0x61428840db8116 0x642097c00f046e 0x22c06d834b0bd2) (w 0x4c411b40cf819e 0x5240c384ea81b7 0x33e00180cf03ba 0xa3c18f833101d9)))) (q (q (q (w 0xd5421d84090862 0x73c1708309040a 0x9bc27e84fb09fe 0x53c23883490696) (w 0x2e40eb81670266 0x8411581b9093a 0x35c045808f014a 0x140403d84ef01b2)) (q (w 0xc0c384cf019e 0x49406a4191830a 0x64402885910116 0x6140018187099e) (w 0x6460e781f4824b 0x204137814f02cd 0x22c115809301ae 0x82c0de858104a2))) (q (q (w 0x1ec16c85fd05ba 0x77402a8507019e 0x156001812509d6 0xc2402a825b0ba1) (w 0x33c28c834b0a26 0xc27581dd040a 0x6d42864055824a 0x122c1a5851300aa)) (q (w 0x774067851900f6 0x156001812509d6 0x77402a813308e5 0x156001812509d6) (w 0x42040c0b305c9 0x136028804d009e 0x16aa045c1df081d 0x58c00340cf8122))))))))) (q (q (q (q (q (q (q (q (w 0x6a61598172824b 0x4c40d4821901f5 0x36406b808f016e 0x6a60958055024e) (w 0x244024804b0b55 0x7c0cc824e8383 0x66605b80bb0b56 0x57c11b8189035d)) (q (w 0xc141a641d782c6 0x79c0b98363002a 0x95c1188395072e 0x364081801f04b2) (w 0x5604f8081011e 0x5413181890b6d 0x20408b8177016e 0x1540d481d702be))) (q (q (w 0x13640c484f2802b 0x16dc0c484b28207 0x136c0c484f482ef 0x128c158853e83af) (w 0x17ec2fb41dd8466 0x96412b823103ce 0x12c00f801d0176 0x20404780d901aa)) (q (w 0x33e067817683bf 0xc605b803101ad 0x1ec01881df019d 0x15404080150352) (w 0xb642fe82c8802b 0x13940c484fe819f 0x5de108821706d6 0x84410b836909c9)))) (q (q (q (w 0x18320efc10302de 0x77c0aa82a1054e 0x121c24d84e704ca 0x5da0efc10302de) (w 0x9941298155065a 0x624244849d0a02 0x1f40b7811303be 0x40c05780a50016)) (q (w 0x58c2e381730176 0x1ec07a814b029e 0xaa40b8414b802a 0xaa40ba417181ae) (w 0x9e4067417781ae 0x59c00c824d007e 0x9da01fc28900f6 0xfc0b380e906fa))) (q (q (w 0x45c074403f80f6 0x2bc01f814302e6 0x54005817700ca 0x77e26a807b0296) (w 0x77c08180bb02ed 0x5403d800b09aa 0xce401284fa83bf 0x81c03182d50522)) (q (w 0x12c427b84ed04c2 0x81402383dc804b 0x79e0c484fb0362 0x13f4041c0470105) (w 0xc52108c189068e 0x96c06781a306fe 0x940eb821103ce 0x3b41ab83250a06))))) (q (q (q (q (w 0x40c27c807d0286 0x127406e80d100ca 0x5c40b98189015e 0x47409a809f08e2) (w 0x12240b38237022e 0x52c0ef818909de 0x5403d800b02de 0x962b5826a8017)) (q (w 0x16c14680290319 0xfec1f9830b0816 0x7cc0fb81d1039a 0x12c408e80ed040a) (w 0x6ea02dc0dd09ee 0xa418681f70b66 0x22c147409f83fe 0x6342da82468117))) (q (q (w 0x27c04581d1039a 0x53c280825304ca 0x6c402d8007024a 0x12c427c807b0912) (w 0x140a009c01309ee 0x8442e0811d064a 0x11c4267807b026e 0x58c08b818a80b7)) (q (w 0x16c2fb808b824a 0x540b7801309f6 0x2cc05284f900f6 0x13cc057849d04c6) (w 0x10402584710176 0x4e131800b01b2 0x4c020c00b01a9 0x12c2f8803e8027)))) (q (q (q (w 0x16dc057800b01b2 0x50408180b3016e 0x139a005c0130312 0x85c0aa82650116) (w 0x1fc26f800b09ca 0x540b7807b090e 0x62405b85b7014a 0x4c0a081030166)) (q (w 0x6bc0a782d6807f 0x16641d482d90016 0xa9c15284e903ae 0x40c24d803f0542) (w 0x4c0c48141015e 0xc40bb400b8082 0x1bc09382188027 0xfe00581d5092a))) (q (q (w 0x35a020c1ef0449 0x4b40bc404b816e 0xacc06a405b8166 0x13c24280b300b6) (w 0xfc03d848d0016 0x16e05980d6809f 0xfc03d804b0909 0xfe027805b009e)) (q (w 0x14406a81a90129 0x35c01f80970016 0x13e10c806e8097 0xbd40d583b70315) (w 0x23c093804f01f2 0x2402882e701b2 0x12e02580bb0016 0x4ac06c80150129)))))) (q (q (q (q (q (w 0x12c01f80970016 0xb22025c05b007f 0x16fa027c1a10346 0x13c0e1405b83ba) (w 0x2c096804a809f 0x5e403380d48017 0x2e01f80b30016 0xfe1d380410751)) (q (w 0x10613380e300c5 0x12e10681a1041d 0x122a033c30906a1 0x1222045c51904ca) (w 0x36a04ac50104ca 0x154278409782c6 0x61c04b84ce80ab 0x25402a4097830a))) (q (q (w 0x1560c28169012e 0xe2204ac1330415 0xb7204bc48504ca 0x25612d85fd012a) (w 0x14404680ff0045 0x694098800e8047 0x27e098800c80a3 0x14404f80970a39)) (q (w 0xc0af815b0046 0x2540d281bd038a 0x1540b4825b05ba 0x97c13284928047) (w 0x125c130854880a3 0xc29a405180a2 0x14c4133848e812b 0x14404a8003012f)))) (q (q (q (w 0x1540b4802302be 0x22403582708007 0x1ae1dd81fc8047 0x14602880970a69) (w 0x160204ac5ab0a39 0x139c13284d70122 0x17f416e81ad02be 0x137c26a825b049a)) (q (w 0x33e0a484e6812f 0x121c04b84db04ce 0x61c0b480550006 0x65c173400380f6) (w 0x25e04882ba80ab 0x2fa068c00f0785 0x3d405140bf825e 0x36e2dc814c8147))) (q (q (w 0x282076c00503f5 0x3ec06840a185da 0xd2c0f584fa81a3 0x80c02381f681f3) (w 0x144411d40ff8362 0x8d410f83668207 0x49e00d8182824b 0x6140c3812b099d)) (q (w 0xdf42ef85028257 0xd9c1b785730a02 0x15411584fb09fa 0x133c001834b0692) (w 0x113421d8185030e 0x5a406c80d700ca 0xdc428140558256 0xc0a78391074e))))) (q (q (q (q (w 0x1402032c331030a 0x1134032812d82c6 0x2fc1a9805509fe 0x5a40c384cf0262) (w 0x140a02ac43b030a 0xc441c880a1074e 0x53c0b18501061e 0xcc41dd856506aa)) (q (w 0x15f4031841b0832 0x2fc03d848901c6 0xc099813108e2 0x12c42768187099e) (w 0x61427a818502d2 0x4ae095860280cb 0xb6c2c681e10415 0xa415080750386))) (q (q (w 0xcac02e80c70186 0x140a014c0dd0616 0xd4c198833b0516 0xe40be8029088e) (w 0x13dc25884ed0436 0x2fc0a3813308e2 0x24c06b80a50262 0x6140c384cf0256)) (q (w 0x4b2014c16900ca 0x2fc001845904e6 0x6140c384cf0262 0xc5c04e403982d2) (w 0xebc01480270072 0x1f425884ed0006 0x114095809301b2 0x4cc23880dd0086)))) (q (q (q (w 0x6140c384cf02d2 0xe418b80988053 0x4cc2388003004e 0x9e0c28187099e) (w 0xe606e83170135 0xa840bf83ad0a05 0xf1c17c80c50186 0x4c405f80570136)) (q (w 0x133c099847101ba 0xc0b48185030e 0x85409f40438662 0x13c42808249061e) (w 0x13b4001801502c6 0x133c09880bf09ee 0x3c40b48185030e 0xbf402e803d0076))) (q (q (w 0xd5402180990792 0x9c01c844706a6 0xc06e802900e2 0x1542cf84f70962) (w 0x2fc0a3813308e2 0x29406c807d0262 0x133c095809301ae 0x9e0b48185030e)) (q (w 0x8404780f909e1 0x6140c384cf0006 0x8606c807d01ae 0x36403e800301f1) (w 0x1542cf812b0126 0x6140b48187099e 0x13cc0e782088053 0x13c404781b90172))))))) (q (q (q (q (q (q (w 0x7d406b80d90052 0x24c010849d004e 0x167c244812b0b66 0x5a40c384cf00aa) (w 0x7da010c07b030a 0xa62013c0450366 0x61c26780210266 0xe4c2734021830a)) (q (w 0x56c074402982be 0xee05582708073 0x92a021c08901d5 0x1160d88309047a) (w 0x284274836f04d1 0xd4c20c85650722 0xc166841b0776 0xc3c0c384d3095a))) (q (q (w 0x61c0b480cf0622 0x11bc09a803880ab 0xe40104057840e 0x78c00c405d830e) (w 0x15c02a805d023a 0x1560c380210596 0x5ac10d80e70641 0x168c1d1817b020e)) (q (w 0x177c21d843d0862 0x61c26e84ad0666 0xbdc1a384e3040a 0x32c0e182a109ce) (w 0x57c03d80150bfe 0x186a02bc1870042 0xe9c1b78391039e 0x139c001834709c6)))) (q (q (q (w 0xadc26c80a90542 0x32c0e182c30936 0x57c03d80150bfe 0x15c27481870042) (w 0x11bc0af84e70622 0x8408a8135023a 0xe40c3805509b6 0xa202ac021030e)) (q (w 0xa60c380210006 0x4d422a806b08dd 0x15401080390052 0x1ac22a4055830e) (w 0xc24237802900af 0x57c01c84e7026a 0x61c02a84e10042 0x180c04680108053))) (q (q (w 0x4a4011401181b2 0x841028011009a 0x4601481330052 0x56c04f820508f5) (w 0xa400881330042 0x3400782ea8023 0x174201cc13100de 0xe2001c0110006)) (q (w 0xe22008c54d02b6 0x154c003800d001e 0x4c40ad815f0073 0x1560148021009b) (w 0xc184834b0021 0xe01480550042 0x5d2010c26702c1 0xa607a85bb006a))))) (q (q (q (q (w 0x155201ac13d01f9 0x1562a9855106e2 0xe242978371006d 0x154003800d001e) (w 0x3400780ee80ab 0x34202ec2ef000e 0xec42ef40658272 0x1a4197406b8bb6)) (q (w 0x1be09e817280d3 0x28a038c1e9074d 0x79203ac10d00de 0x23e01f8071034e) (w 0x24e13382070ae1 0x23e047811d00e1 0x266044808d0909 0x1254006800f0909))) (q (q (w 0xe2a04dc495000e 0x153c007800d000e 0x3c00380ea813b 0x57c02e8124813f) (w 0x28600184d080bb 0x2a6001818909d5 0x2ae07080df08d1 0x36a01bc00f006d)) (q (w 0x30e0cb8195033e 0x352062c10b00dd 0xddc09f40138026 0x33e05685f8818f) (w 0x142206dc6250bbd 0xa8406d40e18006 0x39e09d81f881b7 0x186158815300c1)))) (q (q (q (w 0x27e07d800d013d 0x11da01bc551006d 0xfa2077c4810546 0x155a07ac2af0556) (w 0x3c1c340f981fe 0x34207ec00d000e 0x2a405040ff8b4e 0x1c25e40a98016)) (q (w 0x1e29c800f001a 0x194085c09f02e5 0x38c23541258b4e 0x3f2055c0ab0906) (w 0x11da07ec09b01be 0x37c2534129808e 0x7d207ec0fd0136 0x14ea094c28f0252))) (q (q (w 0x4ae29e853f02a6 0x3e623f80f90a69 0x324066824100f1 0x326181825880f3) (w 0x3360ad80d100b9 0xb4c167820701dd 0x1760ad805c81df 0x252096c0030a31)) (q (w 0xa204ac1110202 0x7b414340298272 0x95412c81bf0602 0xfe13b803e8223) (w 0x95412c81bf050d 0xcb4073809e825f 0x1bc2d3834d04ba 0x974087803481cf)))))) (q (q (q (q (q (w 0x4ce08e8136806b 0x145428c83330081 0x5b2020c48b08e6 0x24406c4139811a) (w 0xc290413b8382 0x35c0168078827f 0xd1c289402d815a 0x11cc28c8041036a)) (q (w 0x574001848b0a36 0xbc029404182be 0x1600285ee8283 0x57c06180f30199) (w 0x2d413840c3831e 0x3360018102816b 0x56c0208143826a 0x3540a080d88083))) (q (q (w 0xb409f41478122 0x41406c402d8076 0x12f2082c091000a 0x1f41ae8097004a) (w 0x15401040258112 0x262010c09b0072 0x38c049407d810a 0x24e10181f48113)) (q (w 0x36204bc0330179 0x26604080d50332 0x1562021c08d0085 0x156c254855d00c2) (w 0x4ac204808708fa 0x2ec02d80ef082a 0x1861658051014a 0x21402880310049)))) (q (q (q (w 0x16c06b80d50036 0x14401240878596 0x35c06a8049010a 0xd72012c1390596) (w 0x16b41c4851d02ca 0x21605280b70166 0xe1a012c139004a 0x9c4024807d01be)) (q (w 0x1f609c80d701aa 0x6c04b804301a5 0x176406b80d504e2 0x18404340438176) (w 0x46c09b40618156 0x56c057803b00f2 0x47c030809782ba 0x104021815d02be))) (q (q (w 0xe1c06f848480c3 0x9403e80b70166 0x4e402182cb00b6 0x35c02f807880fb) (w 0x18403e80af0076 0x5740af815b0082 0xd3c0e481ac80bf 0x43403483310682)) (q (w 0x4a401081cb01ee 0x8040258017003e 0x10241dd824301b2 0x1dc004808d0b66) (w 0x21420a841b03e2 0x21c16780a50166 0x25c055805b058a 0x5740288281023e))))) (q (q (q (q (w 0x57c0ad81b70596 0x26020805f0086 0x16c012813501f9 0x5740af815b0596) (w 0x2600480410086 0x2bc13e815701a9 0x1ba004c0410012 0x5e09e805d022e)) (q (w 0x102004c0410012 0x7e00480910132 0x5d408080b30185 0x1740af80c5006a) (w 0x24400f813d0bf6 0x5ca004c0410012 0x1c408e811301fe 0x46404f401f8052))) (q (q (w 0x1d4068810a8043 0xc40af801f02b6 0x7e004811f0b4e 0x84a012c06308e5) (w 0x144c28c84730612 0xc3c18881c68053 0x84c0448115066a 0x11cc245810300c6)) (q (w 0x145c25a850f0a32 0x50c00185150a0a 0x122a01ac2cb00a2 0xc020c47301c6) (w 0x56c0ae80350286 0x56c0664035803e 0x2401a80a30097 0xd3200fc15f003e)))) (q (q (q (w 0x11c0494035823e 0x45c089405b88e6 0xa202ec06f0062 0x47c00f805d0006) (w 0x8541bd822e8053 0x417180f500e6 0xf641a2849f0336 0x48c28580e50162)) (q (w 0x11c0e581cf03a6 0xc4419a8337063a 0x16c0138213061e 0x11cc28c8515004a) (w 0x142428284b50a1e 0x10841de84190006 0x80416984150b66 0x1740a8802905ee))) (q (q (w 0x608f8009003e 0x102012c15d00a1 0x94000800302ba 0x47c00f805d0596) (w 0x7c08f805d0286 0xe4407c400182b6 0x105420c85b30aca 0xac150836f059a)) (q (w 0xd1c10081370472 0xb2c0048001004a 0xd1c0738143023e 0x56c00f811f0002) (w 0x4da000c15f0012 0x1c4040811d0382 0x6ac007401f82b6 0x1b409a815d025e)))))))) (q (q (q (q (q (q (w 0x41407680950282 0xbc0ad8245003e 0x7e04880d501b2 0x5641b08133074d) (w 0x7042d58127003a 0x24406a80d9005e 0x88c0888004803b 0x574048801f003a)) (q (w 0xb2c004800102be 0x15c1c64001823e 0x41a004c5490a86 0xc2c2d180590182) (w 0xd4c0538447087a 0xdc423c82ff008e 0x241a385450666 0x152c1b88479094a))) (q (q (w 0x112c0ec40098a92 0x48417d401f8816 0x1432012c2e10642 0x10c401240278006) (w 0xccc033843b0ac6 0x129406e8008804b 0x408f809708f2 0x57400080510926)) (q (w 0x401380010a8e 0x9c402484be8013 0x12fa014c13901ae 0x514252803b019e) (w 0x8fc1638537042e 0xdc400481390052 0x152429885470a96 0xc2401240098002)))) (q (q (q (w 0xb741168282804b 0x25c02780298416 0x47c0ae85ff0086 0x941c5402b8012) (w 0x17fc014402f85d6 0x146a020c04f0053 0x57402040498006 0x15e0c980688083)) (q (w 0x46c08b8079015a 0x10401d81370266 0x240ae85ff006a 0x145201ac15b023e) (w 0x1240018513004a 0x6c0794025825a 0x76c06b80d504e2 0x4cc08b8069052a))) (q (q (w 0x22c284401b826e 0x67400d81c28077 0x57401a80250052 0x6e015811f0012) (w 0xac00d80030a2d 0x68c019829e8037 0x57406b802900a6 0x9405c813e804b)) (q (w 0x9605a811f01da 0x94014802d009d 0x6c0ad80ed02ba 0xba00dc0090056) (w 0x161c2a6800d001e 0xe425d809d04ca 0x3609a84cd0136 0x4c02b80b301d5))))) (q (q (q (q (w 0x3411480fb0062 0xeec06d400d826a 0x113c22a809d003e 0x342f58217068e) (w 0x15401c80070976 0x56c01b84cd0136 0x4d402181390bfe 0x50a003c0090036)) (q (w 0x6c0ae800702b6 0x1940b9400782be 0x1c4047833f0042 0xb5c1d440098b4e) (w 0x79401f400d85b2 0x3406680a3057a 0x56c0048001004e 0x142a003c15f000e))) (q (q (w 0x3600185150106 0x1641ce803d018d 0x37418585a301e2 0x127c223843d0302) (w 0xa8415c85df00d6 0xa40e18205008e 0x1614188830f001a 0x146424585150666)) (q (w 0x22c25a85050a1e 0x3600184730a12 0x144c184856703f9 0x11cc0068347001f) (w 0x142428c851b0116 0x3c239400d8006 0x3e28485190116 0x12c08a81350019)))) (q (q (q (w 0x1c0ae8017004e 0x45c092400d8002 0x642009c15b00de 0x16cc2858205008e) (w 0x16642268473056e 0x40c24585eb026a 0xdbc28485190a2a 0x56c0098027007e)) (q (w 0x340ae8001000e 0x4d400740018006 0x56c0ae80030206 0x1c000834701ce) (w 0x272000c11f001a 0x1442d283490b0e 0x56c02681310022 0x400c834b02ba))) (q (q (w 0x36098804a800f 0x3e0658043009d 0x6600385ff0002 0x26c25d82650b0d) (w 0x134008809d0b4a 0x46098834902b6 0x3a00cc0010032 0x42ff80190696)) (q (w 0x25a003c15d000e 0x3e0ad80e9026a 0x574007834b0021 0x282003c001000e) (w 0x1e0008007001a 0xec28d85870a31 0xc28983490a2a 0x400380170142)))))) (q (q (q (w 0x1c00b80a10696 0x1e00a815d0002 0x4ec011806d0191 0x3b404880d5028e) (w 0x1c0ad8008801f 0x23a004c00701ce 0x1c004834902b6 0x7e408481248023)) (q (w 0xd2409e806f021e 0x2600380090022 0x2405081050001 0x44002801c8023) (w 0x2400380a10002 0x14004800c800b 0x56c009808e800b 0x28400780008013))) (q (q (w 0x141a38009000a 0x324011400d800e 0x34048801d0446 0xd1c00480a10002) (w 0x141a58007000a 0x1600580e08003 0x2a4000c15f0001 0x58c09880be800f)) (q (w 0x144a004c001000e 0x122c03f80450696 0x5403d80050076 0xc27580090a32) (w 0x400580070002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1491695 : (runProg 5 (evenMask 217) (s1491695,get4 s1491695 0) p1491695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s1491695 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u56 (R u39 Z2019 39) 56),Z3716,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z539 79),Z2272,Z3917,(R u79 Z539 79)⟩,⟨Z963,(R u119 Z2632 119),Z4048,Z963⟩,⟨Z1519,Z2995,Z1519,Z1519⟩⟩,⟨⟨(R u65 Z129 65),Z2102,Z3764,(R u65 Z129 65)⟩,⟨(R u92 Z607 92),Z2329,Z3948,(R u92 Z607 92)⟩,⟨(R u31 Z1140 31),(R (R Z2722 u55 55) u61 61),Z4086,(R u31 Z1140 31)⟩,⟨(R u98 Z1735 98),(R (R Z3200 u61 61) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z300,(R u98 Z2161 98),Z3829,Z300⟩,⟨Z691,Z2370,Z4002,Z691⟩,⟨Z1282,Z2789,Z4134,Z1282⟩,⟨(R u98 Z1828 98),Z3395,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z401 u80 80),Z2230,Z3874,(R Z401 u80 80)⟩,⟨Z792,Z2499,Z4028,Z792⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2948,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z1905,Z3620,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2052,Z3733,(R u65 Z27 65)⟩,⟨(R u79 Z550 79),Z2276,Z3923,(R u79 Z550 79)⟩,⟨Z1051,(R u56 Z2652 56),Z4054,Z1051⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3015,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z159,Z2115,Z3784,Z159⟩,⟨Z628,Z2341,Z3956,Z628⟩,⟨(R u88 Z1161 88),(R u119 Z2730 119),Z4094,(R u88 Z1161 88)⟩,⟨(R u98 Z1740 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2193 u47 47) u59 59),Z3833,(R u79 Z328 79)⟩,⟨(R (R Z718 u80 80) u94 94),Z2380,Z4012,(R (R Z718 u80 80) u94 94)⟩,⟨(R u18 Z1306 18),(R u127 (R u119 Z2847 119) 127),Z4139,(R u18 Z1306 18)⟩,⟨Z1850,Z3436,Z1850,Z1850⟩⟩,⟨⟨(R u65 Z447 65),Z2250,Z3895,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2538,Z4033,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1447,(R (R Z2961 u123 123) u125 125),Z1447,Z1447⟩,⟨(R u98 Z1942 98),Z3641,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2064,Z3739,(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z557 79),(R (R Z2302 u47 47) u61 61),Z3930,(R u79 Z557 79)⟩,⟨Z1070,(R u56 Z2665 56),Z4058,Z1070⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z3094 u28 28) u59 59) u64 64),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2145 98),Z3801,(R u65 Z232 65)⟩,⟨(R u79 Z648 79),Z2345,Z3983,(R u79 Z648 79)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2753,Z4115,(R u96 (R u88 Z1210 88) 96)⟩,⟨(R u39 Z1763 39),Z3318,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2217 u111 111) u123 123),Z3860,(R u79 Z343 79)⟩,⟨(R u79 Z761 79),(R (R Z2459 u47 47) u64 64),Z4018,(R u79 Z761 79)⟩,⟨Z1341,(R (R u56 (R (R Z2881 u24 24) u55 55) 56) u64 64),Z4148,Z1341⟩,⟨(R u39 Z1867 39),Z3488,(R u39 Z1867 39),(R u39 Z1867 39)⟩⟩,⟨⟨Z460,Z2256,Z3901,Z460⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u82 Z2583 82) 98),Z4039,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1494 u94 94) u95 95),Z2966,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u98 Z1949 98),Z3680,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2077,Z3760,(R u65 Z116 65)⟩,⟨Z587,(R (R Z2323 u111 111) u125 125),Z3942,Z587⟩,⟨(R u82 Z1109 82),Z2700,Z4063,(R u82 Z1109 82)⟩,⟨(R u34 Z1723 34),(R (R Z3118 u123 123) u128 128),(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨Z249,(R u98 Z2154 98),Z3809,Z249⟩,⟨(R u79 Z659 79),Z2359,Z3992,(R u79 Z659 79)⟩,⟨Z1262,(R u56 Z2767 56),Z4126,Z1262⟩,⟨Z1799,Z3328,Z1799,Z1799⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z2222 u111 111) u123 123),Z3864,(R Z377 u24 24)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4024,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),Z4159,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1888,Z3500,Z1888,Z1888⟩⟩,⟨⟨(R Z509 u66 66),Z2266,Z3909,(R Z509 u66 66)⟩,⟨(R u82 Z914 82),(R (R Z2615 u55 55) u59 59),Z4043,(R u82 Z914 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2978,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z3686,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u39 Z2020 39),Z3718,(R u65 Z24 65)⟩,⟨(R u79 Z543 79),Z2273,Z3918,(R u79 Z543 79)⟩,⟨(R Z964 u84 84),(R u119 Z2639 119),Z4049,(R Z964 u84 84)⟩,⟨Z1520,Z2997,Z1520,Z1520⟩⟩,⟨⟨Z139,Z2106,Z3765,Z139⟩,⟨(R Z613 u80 80),Z2332,Z3951,(R Z613 u80 80)⟩,⟨(R (R Z1152 u24 24) u55 55),(R (R Z2724 u55 55) u61 61),Z4088,(R (R Z1152 u24 24) u55 55)⟩,⟨(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u39 Z304 39),Z2166,Z3830,(R u39 Z304 39)⟩,⟨Z692,Z2371,Z4004,Z692⟩,⟨Z1285,(R Z2802 u120 120),Z4135,Z1285⟩,⟨(R u98 Z1836 98),Z3399,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2231,Z3875,(R u1 Z421 1)⟩,⟨Z795,Z2512,Z4029,Z795⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2958,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R u98 Z1932 98),Z3632,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2060 u103 103) u120 120),Z3735,(R u65 Z28 65)⟩,⟨(R u79 Z551 79),(R (R Z2297 u47 47) u61 61),Z3924,(R u79 Z551 79)⟩,⟨Z1057,(R u56 Z2653 56),Z4055,Z1057⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3017,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z207 1),Z2116,Z3787,(R u1 Z207 1)⟩,⟨(R u79 Z645 79),Z2342,Z3960,(R u79 Z645 79)⟩,⟨(R u119 (R u88 Z1165 88) 119),(R u119 Z2738 119),Z4098,(R u119 (R u88 Z1165 88) 119)⟩,⟨(R u98 Z1742 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2195 u47 47) u59 59),Z3835,(R u79 Z331 79)⟩,⟨(R (R Z720 u80 80) u94 94),Z2435,Z4014,(R (R Z720 u80 80) u94 94)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R u127 (R u119 Z2850 119) 127),Z4140,(R u92 (R u82 Z1316 82) 92)⟩,⟨Z1852,Z3439,Z1852,Z1852⟩⟩,⟨⟨(R u65 Z449 65),Z2252,Z3896,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u18 Z2551 18) 34),Z4034,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u31 Z1449 31),(R Z2963 u125 125),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u98 Z1943 98),Z3652,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨Z88,Z2065,Z3756,Z88⟩,⟨Z558,Z2309,Z3931,Z558⟩,⟨Z1072,(R u56 Z2666 56),Z4059,Z1072⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z3096 u28 28) u59 59) u64 64),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2148 98),Z3803,(R u65 Z233 65)⟩,⟨(R u79 Z656 79),Z2356,Z3984,(R u79 Z656 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u56 Z2755 56),Z4117,(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u39 Z1764 39),Z3319,(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩,⟨⟨(R Z349 u103 103),(R Z2218 u111 111),Z3861,(R Z349 u103 103)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2460 u47 47) u64 64),Z4020,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u31 Z1353 31),(R (R u56 (R (R Z2883 u24 24) u55 55) 56) u64 64),Z4150,(R u31 Z1353 31)⟩,⟨(R u39 Z1868 39),Z3489,(R u39 Z1868 39),(R u39 Z1868 39)⟩⟩,⟨⟨Z466,Z2257,Z3902,Z466⟩,⟨(R u82 Z902 82),(R u98 (R u82 Z2586 82) 98),Z4040,(R u82 Z902 82)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z2968,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3682,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2089,Z3761,(R u65 Z125 65)⟩,⟨(R Z588 u28 28),(R (R Z2325 u111 111) u125 125),Z3943,(R Z588 u28 28)⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2706,Z4064,(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3177,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z261,(R u98 Z2157 98),Z3826,Z261⟩,⟨(R u79 Z660 79),Z2365,Z3996,(R u79 Z660 79)⟩,⟨Z1265,(R u56 Z2768 56),Z4130,Z1265⟩,⟨Z1824,Z3335,Z1824,Z1824⟩⟩,⟨⟨(R Z378 u24 24),Z2223,Z3866,(R Z378 u24 24)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4025,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z2935 u59 59) u61 61),Z4160,(R u96 (R u92 Z1421 92) 96)⟩,⟨Z1898,Z3506,Z1898,Z1898⟩⟩,⟨⟨(R Z510 u66 66),Z2267,Z3911,(R Z510 u66 66)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R Z2616 u55 55) u59 59),Z4044,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨Z1507,Z2981,Z1507,Z1507⟩,⟨Z2011,Z3688,Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 (R u39 Z2021 39) 56),Z3719,(R u65 Z25 65)⟩,⟨(R u79 Z544 79),Z2274,Z3921,(R u79 Z544 79)⟩,⟨(R Z966 u84 84),(R Z2644 u123 123),Z4051,(R Z966 u84 84)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z2998,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z146,Z2112,Z3773,Z146⟩,⟨Z618,Z2333,Z3952,Z618⟩,⟨(R u88 Z1158 88),(R u119 Z2727 119),Z4090,(R u88 Z1158 88)⟩,⟨(R u98 Z1737 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u39 Z307 39),Z2170,Z3831,(R u39 Z307 39)⟩,⟨Z693,Z2378,Z4006,Z693⟩,⟨Z1286,(R Z2805 u120 120),Z4136,Z1286⟩,⟨(R u98 Z1838 98),Z3432,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2233,Z3878,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2513,Z4031,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R (R Z2959 u123 123) u125 125),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u98 Z1936 98),Z3633,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2061 u103 103) u120 120),Z3737,(R u65 Z29 65)⟩,⟨(R u79 Z555 79),(R (R Z2299 u47 47) u61 61),Z3927,(R u79 Z555 79)⟩,⟨Z1058,Z2655,Z4056,Z1058⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3092 u59 59) u64 64),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z221 65),Z2117,Z3789,(R u65 Z221 65)⟩,⟨(R u79 Z646 79),Z2343,Z3981,(R u79 Z646 79)⟩,⟨(R u119 Z1171 119),(R u119 Z2739 119),Z4100,(R u119 Z1171 119)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R Z3229 u94 94) u128 128),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2196 u47 47) u59 59),Z3858,(R u79 Z334 79)⟩,⟨(R (R Z721 u80 80) u94 94),(R (R Z2456 u47 47) u64 64),Z4016,(R (R Z721 u80 80) u94 94)⟩,⟨(R u82 Z1323 82),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4142,(R u82 Z1323 82)⟩,⟨(R u39 Z1854 39),Z3452,(R u39 Z1854 39),(R u39 Z1854 39)⟩⟩,⟨⟨(R u65 Z450 65),Z2254,Z3899,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u18 Z2560 18) 34),Z4036,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u31 Z1459 31),(R (R Z2964 u123 123) u125 125),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u98 Z1944 98),Z3661,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2068,Z3758,(R u1 Z99 1)⟩,⟨Z562,Z2311,Z3933,Z562⟩,⟨Z1076,(R (R Z2696 u84 84) u120 120),Z4060,Z1076⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u92 Z3113 92),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2151 98),Z3806,(R u65 Z237 65)⟩,⟨(R u79 Z657 79),Z2357,Z3985,(R u79 Z657 79)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R u56 Z2756 56),Z4122,(R u96 (R u88 Z1222 88) 96)⟩,⟨Z1792,Z3325,Z1792,Z1792⟩⟩,⟨⟨Z353,(R (R Z2219 u111 111) u123 123),Z3862,Z353⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z2461 u64 64),Z4021,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u31 Z1358 31),(R (R u56 (R (R Z2884 u24 24) u55 55) 56) u64 64),Z4152,(R u31 Z1358 31)⟩,⟨Z1877,Z3495,Z1877,Z1877⟩⟩,⟨⟨Z472,Z2259,Z3905,Z472⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2587 82) 98),Z4041,(R u82 Z910 82)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z2969,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z3683,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2093,Z3762,(R u65 Z126 65)⟩,⟨(R Z590 u28 28),(R (R Z2326 u111 111) u125 125),Z3944,(R Z590 u28 28)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2710,Z4082,(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u98 Z1730 98),(R (R Z3198 u61 61) u64 64),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z262,(R u98 Z2158 98),Z3827,Z262⟩,⟨Z664,Z2367,Z3998,Z664⟩,⟨Z1274,Z2787,Z4131,Z1274⟩,⟨(R u98 Z1826 98),Z3339,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z379 u24 24),Z2224,Z3868,(R Z379 u24 24)⟩,⟨Z788,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4026,Z788⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2946,Z4161,(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z1900 u103 103),Z3543,(R Z1900 u103 103),(R Z1900 u103 103)⟩⟩,⟨⟨Z512,Z2268,Z3913,Z512⟩,⟨Z941,(R (R Z2620 u55 55) u59 59),Z4045,Z941⟩,⟨Z1508,Z2992,Z1508,Z1508⟩,⟨(R u56 (R u39 Z2017 39) 56),Z3706,(R u56 (R u39 Z2017 39) 56),(R u56 (R u39 Z2017 39) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z2031 56),Z3721,(R u65 Z26 65)⟩,⟨(R u79 Z545 79),Z2275,Z3922,(R u79 Z545 79)⟩,⟨Z1023,Z2647,Z4052,Z1023⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3013,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨Z158,Z2114,Z3774,Z158⟩,⟨Z627,Z2339,Z3954,Z627⟩,⟨(R u119 (R u88 Z1159 88) 119),(R u119 Z2729 119),Z4092,(R u119 (R u88 Z1159 88) 119)⟩,⟨(R u98 Z1739 98),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z2191 u47 47) u59 59),Z3832,(R u39 Z310 39)⟩,⟨Z695,Z2379,Z4008,Z695⟩,⟨Z1288,(R u127 (R u119 Z2843 119) 127),Z4138,Z1288⟩,⟨(R u98 Z1839 98),Z3433,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2242,Z3881,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2537,Z4032,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u92 (R Z1444 u84 84) 92),(R (R Z2960 u123 123) u125 125),(R u92 (R Z1444 u84 84) 92),(R u92 (R Z1444 u84 84) 92)⟩,⟨(R u98 Z1937 98),Z3639,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2062 u103 103) u120 120),Z3738,(R u65 Z31 65)⟩,⟨(R u79 Z556 79),(R (R Z2300 u47 47) u61 61),Z3929,(R u79 Z556 79)⟩,⟨Z1069,(R u56 Z2664 56),Z4057,Z1069⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R (R Z3093 u28 28) u59 59) u64 64),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z231 65),Z2140,Z3791,(R u65 Z231 65)⟩,⟨(R u79 Z647 79),Z2344,Z3982,(R u79 Z647 79)⟩,⟨(R u119 Z1174 119),(R Z2751 u125 125),Z4102,(R u119 Z1174 119)⟩,⟨Z1746,Z3317,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z340 79),Z2200,Z3859,(R u79 Z340 79)⟩,⟨(R (R Z723 u80 80) u94 94),(R (R Z2458 u47 47) u64 64),Z4017,(R (R Z723 u80 80) u94 94)⟩,⟨(R u92 (R u82 Z1329 82) 92),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4144,(R u92 (R u82 Z1329 82) 92)⟩,⟨(R u39 Z1866 39),Z3458,(R u39 Z1866 39),(R u39 Z1866 39)⟩⟩,⟨⟨(R u65 Z452 65),Z2255,Z3900,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2577 82) 98),Z4037,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1490,Z2965,Z1490,Z1490⟩,⟨(R u98 Z1948 98),Z3670,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2076,Z3759,(R u65 Z115 65)⟩,⟨Z565,Z2320,Z3938,Z565⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z2699 u84 84) u120 120),Z4062,(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u92 Z3117 92),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2152 98),Z3808,(R u65 Z238 65)⟩,⟨(R u79 Z658 79),Z2358,Z3986,(R u79 Z658 79)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R u56 Z2757 56),Z4124,(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨(R Z1795 u103 103),Z3327,(R Z1795 u103 103),(R Z1795 u103 103)⟩⟩,⟨⟨Z354,(R (R Z2221 u111 111) u123 123),Z3863,Z354⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2482 u111 111) u128 128),Z4023,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u92 Z1370 92),Z2912,Z4156,(R u92 Z1370 92)⟩,⟨Z1886,Z3496,Z1886,Z1886⟩⟩,⟨⟨(R Z506 u66 66),Z2261,Z3908,(R Z506 u66 66)⟩,⟨(R u82 Z912 82),Z2594,Z4042,(R u82 Z912 82)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z2977,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z3684,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2096,Z3763,(R u65 Z127 65)⟩,⟨(R u92 Z601 92),(R (R Z2328 u111 111) u125 125),Z3945,(R u92 Z601 92)⟩,⟨Z1129,(R (R Z2721 u55 55) u61 61),Z4084,Z1129⟩,⟨(R u98 Z1732 98),(R (R Z3199 u61 61) u64 64),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z282,(R u98 Z2160 98),Z3828,Z282⟩,⟨Z669,Z2369,Z4000,Z669⟩,⟨Z1280,Z2788,Z4132,Z1280⟩,⟨(R u98 Z1827 98),Z3341,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u88 Z382 88),Z2229,Z3873,(R u88 Z382 88)⟩,⟨Z790,Z2488,Z4027,Z790⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2947,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R Z1901 u103 103),Z3613,(R Z1901 u103 103),(R Z1901 u103 103)⟩⟩,⟨⟨Z522,Z2271,Z3916,Z522⟩,⟨Z960,(R u119 Z2626 119),Z4047,Z960⟩,⟨Z1510,Z2994,Z1510,Z1510⟩,⟨(R u39 Z2018 39),Z3710,(R u39 Z2018 39),(R u39 Z2018 39)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1491695 ok1491695)
