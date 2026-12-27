import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58827831861259) (lf 16443482325) (lf 3408215)) (node (lf 3154239495) (lf 132503030833297) (lf 893029) (lf 119856431841296)) (node (lf 119307280507029) (lf 4094124085) (lf 132506990739664) (lf 16107462768)) (node (lf 10671538318) (lf 58829979623499) (lf 3522833) (lf 16107044965))) (node (node (lf 10134560903) (lf 4094009387) (lf 1777817) (lf 3424615)) (node (lf 82209907429036952849072136) (lf 98968060313746) (lf 16175145129) (lf 15369175064)) (node (lf 50031738724379) (lf 139100906021037) (lf 13724904574675183108148) (lf 12482723894)) (node (lf 1368227) (lf 14832771277) (lf 3260709) (lf 1368227))) (node (node (lf 1812062219) (lf 26941189349415) (lf 68725718605853) (lf 3539313)) (node (lf 12013707411) (lf 31339772796967) (lf 62129722712141) (lf 131951865233436)) (node (lf 102814874558603) (lf 614467) (lf 14020102025498824769596) (lf 12483084346)) (node (lf 56628003282983) (lf 7583965201) (lf 3277107) (lf 56628003282983))) (node (node (lf 24740957921293) (lf 3288719405) (lf 6376087583) (lf 3359103)) (node (lf 30238650343447) (lf 101716906541208) (lf 9298240007368016167116) (lf 10604134430)) (node (lf 121506572230805) (lf 56630687883271) (lf 3187075) (lf 835670)) (node (lf 3825541129) (lf 102157552558725185994768402) (lf 3522881) (lf 3825541129)))) (node (node (node (lf 1204363) (lf 102816082665643) (lf 12617996333166656897094) (lf 3539287)) (node (lf 87420906365063) (lf 1466419) (lf 1941733) (lf 131951059927056)) (node (lf 119309428007061) (lf 68723570860085) (lf 1085497268139327664) (lf 16912769148)) (node (lf 2214846493) (lf 58829979607051) (lf 3293467) (lf 16912449637))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 12765570287955625000986) (lf 3342697)) (node (lf 792713258540826760) (lf 7852171315) (lf 1630362445917470794) (lf 10201481240)) (node (lf 50029859659787) (lf 851282596235411612) (lf 16443416757) (lf 827446)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 3309863) (lf 10773348927599370633250))) (node (node (lf 5033385995) (lf 1360113478899417126) (lf 14832853149) (lf 3506547)) (node (lf 12013756563) (lf 1396146674501828646) (lf 68727060930637) (lf 10940039198)) (node (lf 120407194820755) (lf 1679561) (lf 139104127525053) (lf 138550948364346)) (node (lf 56628003266567) (lf 14027399313) (lf 3424567) (lf 56628003266567))) (node (node (lf 918828891648401546) (lf 62125695688721) (lf 14832836817) (lf 3473791)) (node (lf 47830836371475) (lf 32439015923739) (lf 1974385) (lf 1335350)) (node (lf 990895282651873420) (lf 7047028807) (lf 3293443) (lf 16912449622)) (node (lf 15637749927) (lf 14631461010) (lf 3293509) (lf 15637749927)))) (node (node (node (lf 1105927) (lf 102816082649227) (lf 1777753) (lf 3490139)) (node (lf 96217938911367) (lf 63225475784723) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 972878684850667668) (lf 4094009373) (lf 1666395641519816786) (lf 119858445107246)) (node (lf 18143888220177) (lf 128656552321162) (lf 3408159) (lf 933990))) (node (node (lf 84122371432583) (lf 11879686315) (lf 120960977617098) (lf 3178861)) (node (lf 1204243) (lf 12685058227) (lf 130307900137643) (lf 95667980976156)) (node (lf 85232590831888008332066826) (lf 4094042145) (lf 16443580633) (lf 16107044918)) (node (lf 1482921) (lf 1504253957957566534) (lf 3326251) (lf 1482921))) (node (node (lf 13624254603) (lf 97318524510375) (lf 16980353237) (lf 3342709)) (node (lf 15944596496403) (lf 1515577) (lf 110016824881924623227781164) (lf 10603749406)) (node (lf 120409073868947) (lf 1876173) (lf 139104060407996) (lf 835651)) (node (lf 95668787273890) (lf 50033618231379) (lf 3391803) (lf 95668787273890))) (node (node (lf 25840603766799) (lf 7583703081) (lf 1769680) (lf 85771570872336)) (node (lf 47832446984199) (lf 1414162721943142426) (lf 13577380161132188991568) (lf 14630469667)) (node (lf 10551960966121102983190) (lf 15638077641) (lf 3482023) (lf 128657491050586)) (node (lf 15637749897) (lf 7852433491) (lf 3408207) (lf 15637749897)))) (node (node (node (lf 2617434119) (lf 8633859947400709554314) (lf 1777877) (lf 3162467)) (node (lf 44532435656719) (lf 92484965266054652776169490) (lf 62129454243881) (lf 102264782405656)) (node (lf 17044376608787) (lf 68723570745373) (lf 2007157) (lf 128654538260526)) (node (lf 319523) (lf 100344827939109294114947084) (lf 3522847) (lf 138554169589866))) (node (node (lf 900812294115631238) (lf 15906250925) (lf 1810525) (lf 3375473)) (node (lf 3422773267) (lf 16443187381) (lf 129758144315562) (lf 119857237147676)) (node (lf 102815008792731) (lf 1441222253529727008) (lf 68727329366077) (lf 12482953274)) (node (lf 1876149) (lf 1712209) (lf 3506479) (lf 1876149))) (node (node (lf 11476885643) (lf 96768768688270) (lf 16980353181) (lf 3219847)) (node (lf 954862087519248530) (lf 3825639449) (lf 139104127639757) (lf 15369224222)) (node (lf 33537051025421) (lf 6912811079) (lf 8658067569) (lf 16912449603)) (node (lf 3825541159) (lf 63228026216531) (lf 3350935) (lf 3825541159))) (node (node (lf 2080497675) (lf 132503030849709) (lf 15302680738) (lf 9664118800)) (node (lf 31337759301653) (lf 103366643826842) (lf 132507057856721) (lf 1335398)) (node (lf 87421510402190) (lf 15638012041) (lf 3293449) (lf 835685)) (node (lf 58827831877675) (lf 14832804051) (lf 3539279) (lf 58827831877675))))) (node (node (node (node (lf 1138823) (lf 90067113590792198824411146) (lf 14832803989) (lf 3424599)) (node (lf 3154370575) (lf 132503030800529) (lf 958565) (lf 15369109520)) (node (lf 101715094462601) (lf 4094124077) (lf 132506990739632) (lf 933923)) (node (lf 87421510402190) (lf 7181393995) (lf 3522841) (lf 16108003440))) (node (node (lf 10134610055) (lf 7315234859) (lf 1794139) (lf 3457383)) (node (lf 82209907429036952849055752) (lf 1482805) (lf 1080992018976014504) (lf 10201382936)) (node (lf 32437673615379) (lf 139100906021021) (lf 13724936101521842143284) (lf 548918)) (node (lf 1400995) (lf 15906513101) (lf 3309861) (lf 1400995))) (node (node (lf 2885804043) (lf 26941189349391) (lf 14832853205) (lf 3359091)) (node (lf 10403111059) (lf 31339772796951) (lf 62129722712109) (lf 10469916700)) (node (lf 120407060603019) (lf 680003) (lf 14020102025498287898684) (lf 128655343566906)) (node (lf 56628540153895) (lf 16174948557) (lf 3309875) (lf 56628540153895))) (node (node (lf 42333143965709) (lf 3288719401) (lf 778327) (lf 3383707)) (node (lf 47830836387863) (lf 1531963) (lf 8855504637150434525356) (lf 138549069316126)) (node (lf 121508719730837) (lf 1638599) (lf 3227907) (lf 15704342614)) (node (lf 7046897705) (lf 102158438020455122562727954) (lf 3547567) (lf 7046897705)))) (node (node (node (lf 1335435) (lf 96218878664843) (lf 12617996333166656897046) (lf 3178841)) (node (lf 96216999387271) (lf 32439284441139) (lf 2007269) (lf 9664610320)) (node (lf 119309428007049) (lf 68723570860061) (lf 64329148555315) (lf 11677384750)) (node (lf 18144022437905) (lf 129207314784459) (lf 3375389) (lf 16913309820))) (node (node (lf 13745036271623) (lf 4094009357) (lf 12765570287955624935450) (lf 3359083)) (node (lf 936828446616682632) (lf 4094107701) (lf 1630362445917470762) (lf 138548666662936)) (node (lf 50031738740763) (lf 1135011022027194524) (lf 2007273) (lf 1876022)) (node (lf 1417379) (lf 5436432455) (lf 3162411) (lf 1417379))) (node (node (lf 5033517067) (lf 1360113478899417102) (lf 139103053766869) (lf 3178869)) (node (lf 14161240211) (lf 1396146674501828630) (lf 68727060930605) (lf 95668115193886)) (node (lf 102815008776331) (lf 1745097) (lf 139104597410012) (lf 704579)) (node (lf 56628540137479) (lf 16174948497) (lf 3506487) (lf 56628540137479))) (node (node (lf 1171471) (lf 3288702993) (lf 14765719760) (lf 3506559)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 62129722695761) (lf 12482723875)) (node (lf 990895282651824268) (lf 7047094345) (lf 3326211) (lf 14630559834)) (node (lf 12416589993) (lf 1744981) (lf 3342661) (lf 12416589993)))) (node (node (node (lf 1543626759) (lf 129205167055019) (lf 48934106603545) (lf 3539291)) (node (lf 711647915559436422) (lf 32439284424723) (lf 1612345298024710182) (lf 10200834072)) (node (lf 972878684850667656) (lf 8389107757) (lf 1666395641519816754) (lf 11677769774)) (node (lf 2214830105) (lf 1679437) (lf 3440927) (lf 16912449638))) (node (node (lf 110511187370119) (lf 12684992683) (lf 120960977617050) (lf 3244397)) (node (lf 1812127763) (lf 16443154611) (lf 129758144512202) (lf 10469425180)) (node (lf 85232590957988797898440714) (lf 3825606689) (lf 134155989614776) (lf 933942)) (node (lf 1876137) (lf 1504253957957566478) (lf 3359023) (lf 1876137))) (node (node (lf 10403045515) (lf 97318524510351) (lf 14832803997) (lf 3252619)) (node (lf 46731190542357) (lf 3825655861) (lf 139104396091627) (lf 10603905054)) (node (lf 120409073868939) (lf 1876181) (lf 1139544861982818492) (lf 15704342595)) (node (lf 92370185240710) (lf 63227757764691) (lf 3506491) (lf 92370185240710))) (node (node (lf 2080514063) (lf 7583703057) (lf 63229100089443) (lf 86871082516496)) (node (lf 87421443301523) (lf 103916399583387) (lf 13577380161132188991536) (lf 14631067738)) (node (lf 10551960966121102983182) (lf 14027399305) (lf 3514795) (lf 131956025983066)) (node (lf 1400875) (lf 7852466261) (lf 3440975) (lf 1400875)))) (node (node (node (lf 4764917767) (lf 8633913990596238000266) (lf 14564368537) (lf 3309923)) (node (lf 44533509529617) (lf 92487031319405306755432466) (lf 13282128667113555558440) (lf 10201251864)) (node (lf 32437673631771) (lf 95509714816837451367415836) (lf 68727329415253) (lf 131953073193006)) (node (lf 352291) (lf 14027432139) (lf 3178789) (lf 16107061360))) (node (node (lf 900812294652502150) (lf 12684992653) (lf 68725718605909) (lf 3408241)) (node (lf 5570256915) (lf 12685058197) (lf 129207784521898) (lf 15369207836)) (node (lf 120407194837147) (lf 1441222253529661472) (lf 68727329235005) (lf 119859250413626)) (node (lf 1026919682631073954) (lf 7583965261) (lf 3522863) (lf 1026919682631073954))) (node (node (lf 13624369291) (lf 96768768655502) (lf 9298154428528259072156) (lf 3375485)) (node (lf 954862087519273109) (lf 3825541145) (lf 139104396091597) (lf 10604036126)) (node (lf 51131384569869) (lf 6912925767) (lf 1056893) (lf 14630469718)) (node (lf 7046766631) (lf 50033618214931) (lf 3375425) (lf 7046766631))) (node (node (lf 3154239499) (lf 97318524493969) (lf 1876069) (lf 102264245534736)) (node (lf 31337759301641) (lf 103366643761306) (lf 132507057856689) (lf 15704342563)) (node (lf 87421510402190) (lf 1663051) (lf 3293453) (lf 1876070)) (node (lf 32438747488267) (lf 14832836821) (lf 3277139) (lf 32438747488267))))) (node (node (node (node (lf 1204359) (lf 90068884478223274941366282) (lf 9003002018649834406036) (lf 3473751)) (node (lf 87420906365067) (lf 797232803100295312) (lf 1876195) (lf 9664512016)) (node (lf 119307280507017) (lf 4094124061) (lf 132506990543024) (lf 1335410)) (node (lf 18144022470681) (lf 6107521035) (lf 3244315) (lf 933989))) (node (node (lf 11208351879) (lf 4094042157) (lf 52232909905947) (lf 3506535)) (node (lf 114908697059469) (lf 3825639475) (lf 1925227) (lf 128653061865496)) (node (lf 50029859659795) (lf 139100905971869) (lf 16980549845) (lf 704566)) (node (lf 1466531) (lf 14027432077) (lf 3326245) (lf 1466531))) (node (node (lf 5033287691) (lf 26941189316623) (lf 14832853197) (lf 3391859)) (node (lf 12013723795) (lf 31339772698647) (lf 68726792478797) (lf 138548935098396)) (node (lf 120409073885339) (lf 811075) (lf 139104664527069) (lf 131953878499386)) (node (lf 30239724199943) (lf 14027432081) (lf 3359031) (lf 30239724199943))) (node (node (lf 9887797121271134789642) (lf 3288719377) (lf 6376054815) (lf 3408255)) (node (lf 47832447000599) (lf 33539064487979) (lf 9298226494919463764140) (lf 11677319203)) (node (lf 990878240020267148) (lf 1646665) (lf 3260675) (lf 16107044950)) (node (lf 11879653543) (lf 120410819158163) (lf 3178821) (lf 11879653543)))) (node (node (node (lf 1335443) (lf 102815948431499) (lf 12617996333166656798742) (lf 3359067)) (node (lf 96217938927759) (lf 63225610018867) (lf 1612345848116297798) (lf 138548129792016)) (node (lf 828746454143238280) (lf 4094074909) (lf 64329148424243) (lf 11677491246)) (node (lf 2214846489) (lf 129207314768011) (lf 3490077) (lf 15704342630))) (node (node (lf 40133852274697) (lf 7315365933) (lf 12765570287405265141786) (lf 3391851)) (node (lf 936845489248256140) (lf 7852204085) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 50031738707987) (lf 4094107697) (lf 2007257) (lf 835638)) (node (lf 1482915) (lf 5033746447) (lf 3244331) (lf 1482915))) (node (node (lf 9597722763) (lf 1360113478899384334) (lf 139103053766861) (lf 3277173)) (node (lf 14161436819) (lf 1396146674501730326) (lf 110016382146554406048989228) (lf 10603642910)) (node (lf 120407194820747) (lf 1876169) (lf 139104597409980) (lf 14630469699)) (node (lf 88859811084653856798556166) (lf 1080978823225868432) (lf 3522871) (lf 88859811084653856798556166))) (node (node (lf 17043571204107) (lf 7583703085) (lf 1802456) (lf 3539327)) (node (lf 30238650327047) (lf 1414163272303001626) (lf 62129722695729) (lf 704547)) (node (lf 17044242358287) (lf 7047159881) (lf 3350935) (lf 15369715802)) (node (lf 15637815465) (lf 5973385299) (lf 3391821) (lf 15637815465)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 48934106505241) (lf 3318163)) (node (lf 783705509597364358) (lf 63225878470707) (lf 1908841) (lf 10939990040)) (node (lf 972878684850651272) (lf 8389107741) (lf 1666395641519685682) (lf 15369355310)) (node (lf 2214830097) (lf 7315497035) (lf 3473695) (lf 131957099724906))) (node (node (lf 92919001391241) (lf 15906218155) (lf 120960977551514) (lf 3342701)) (node (lf 3422740499) (lf 12685090997) (lf 129758144512170) (lf 102265050841116)) (node (lf 87421711769747) (lf 1441184869865881632) (lf 2072701) (lf 16912449590)) (node (lf 1482925) (lf 1504253957957533710) (lf 3408175) (lf 1482925))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 16980353229) (lf 3449251)) (node (lf 99516339658901) (lf 3825655849) (lf 132507057873101) (lf 119857371365406)) (node (lf 8043618171440365453450) (lf 125358554317000) (lf 1056863) (lf 16107044931)) (node (lf 1384489) (lf 63228026200147) (lf 3522875) (lf 1384489))) (node (node (lf 3154255887) (lf 91882494582086001678942224) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 87421443301511) (lf 846779546229620890) (lf 13577380161132188794928) (lf 1876003)) (node (lf 10551960966121102950414) (lf 15638143177) (lf 3547567) (lf 14630666330)) (node (lf 32438747504683) (lf 7852499029) (lf 3457359) (lf 32438747504683)))) (node (node (node (lf 4765048839) (lf 1417261) (lf 1777865) (lf 3359079)) (node (lf 82208726765350394861289480) (lf 102816485367955) (lf 13282160193960214593576) (lf 119856968712216)) (node (lf 50029859676187) (lf 103916399665309) (lf 68727329415221) (lf 11677876270)) (node (lf 417827) (lf 14832738507) (lf 3195173) (lf 138554572243056))) (node (node (lf 1138699) (lf 15906349229) (lf 51133398294557) (lf 3457393)) (node (lf 10134659219) (lf 16443220149) (lf 1941613) (lf 10469818396)) (node (lf 102814874558611) (lf 1441222253261226016) (lf 14020102025498824900700) (lf 12483076154)) (node (lf 1368103) (lf 5436448785) (lf 3211569) (lf 1368103))) (node (node (lf 13624500363) (lf 96218677297294) (lf 6376087639) (lf 3391869)) (node (lf 1237015) (lf 12416622745) (lf 139104396091565) (lf 128653464518686)) (node (lf 85835946946058649289785356) (lf 5839052807) (lf 1056881) (lf 827478)) (node (lf 3825606697) (lf 63227757748243) (lf 3408193) (lf 3825606697))) (node (node (lf 25840603750407) (lf 132503030849705) (lf 827491) (lf 9664225296)) (node (lf 84628054252200188107210772) (lf 102816283967642) (lf 132507057660081) (lf 15704809578)) (node (lf 10671571094) (lf 6107537483) (lf 3375377) (lf 15704342629)) (node (lf 58827831894059) (lf 16443449557) (lf 3293523) (lf 58827831894059))))) (node (node (node (node (lf 1335431) (lf 90068884532266470469812234) (lf 47834326425623) (lf 3490135)) (node (lf 96216999387275) (lf 1080961228892078224) (lf 1908965) (lf 128652524994576)) (node (lf 119309428007063) (lf 8389107771) (lf 132506722107568) (lf 16912449571)) (node (lf 18144022470673) (lf 7181262859) (lf 3277083) (lf 1876082))) (node (node (lf 11208417415) (lf 3288702989) (lf 12765570287955625001034) (lf 3178857)) (node (lf 114908697059465) (lf 4094074931) (lf 59930565173323) (lf 131951596797976)) (node (lf 32437673615371) (lf 139100905906333) (lf 16980549813) (lf 14630469686)) (node (lf 1859747) (lf 15906611405) (lf 3162407) (lf 1859747))) (node (node (lf 2885902347) (lf 25841409253391) (lf 16980353243) (lf 3424627)) (node (lf 14161207443) (lf 30239992635415) (lf 68726792478765) (lf 10603487262)) (node (lf 102815008776339) (lf 11953940565911115726914) (lf 139104664527037) (lf 12483182650)) (node (lf 56628540203047) (lf 16174948553) (lf 3408183) (lf 56628540203047))) (node (node (lf 95118293082253) (lf 7583703087) (lf 778271) (lf 3441023)) (node (lf 30238650327059) (lf 33539064487963) (lf 9298240007367613317292) (lf 442403)) (node (lf 990895282651873428) (lf 5973286983) (lf 3285391) (lf 933974)) (node (lf 12416524455) (lf 14228807826) (lf 3227973) (lf 12416524455)))) (node (node (node (lf 89070240874630) (lf 129205167038635) (lf 12617996332616565440534) (lf 3391835)) (node (lf 96217938911371) (lf 63225878454323) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 972861642219094152) (lf 8389107765) (lf 63228563054643) (lf 11677646894)) (node (lf 2214846481) (lf 119860459298954) (lf 3359007) (lf 16107044966))) (node (node (lf 9740205152083657170950) (lf 7315234829) (lf 121510733373595) (lf 3457387)) (node (lf 936845489248239752) (lf 12416622771) (lf 1630361895557480490) (lf 10940022812)) (node (lf 50031738707979) (lf 4094107681) (lf 1908953) (lf 15704342582)) (node (lf 1417385) (lf 6375923727) (lf 3309867) (lf 1417385))) (node (node (lf 10403029131) (lf 1360112928808026126) (lf 139103053766813) (lf 3309941)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 110016824868412175078228012) (lf 102265185058846)) (node (lf 120409073901723) (lf 1745101) (lf 139104597278908) (lf 1876035)) (node (lf 96218610196615) (lf 1728595) (lf 3359035) (lf 96218610196615))) (node (node (lf 1140973575) (lf 3288670225) (lf 1802448) (lf 83572547584016)) (node (lf 47832447049751) (lf 1414163272302936090) (lf 62129722499121) (lf 1335382)) (node (lf 52228882915351) (lf 14564335817) (lf 3449251) (lf 14630568026)) (node (lf 12416524425) (lf 6241820755) (lf 3359055) (lf 12416524425)))) (node (node (node (lf 4764852231) (lf 6862972516324592599178) (lf 1549287205720621080) (lf 3514795)) (node (lf 1187857) (lf 63225610002451) (lf 62129454243913) (lf 10200989720)) (node (lf 1269787) (lf 68723570810909) (lf 1666395090623021106) (lf 11677777966)) (node (lf 2214797329) (lf 6241787981) (lf 3490079) (lf 15704408170))) (node (node (lf 110512261243017) (lf 12685025453) (lf 120410617757850) (lf 3285391)) (node (lf 5570224147) (lf 12416622741) (lf 1062978719843958954) (lf 10469687324)) (node (lf 87421711769739) (lf 1441222253529727024) (lf 68727329366109) (lf 12482797626)) (node (lf 1876141) (lf 1504253957554880526) (lf 3457327) (lf 1876141))) (node (node (lf 13624270987) (lf 96768768688294) (lf 14832738461) (lf 3187075)) (node (lf 954862087250813074) (lf 3825655833) (lf 132507057873069) (lf 10604027934)) (node (lf 1286173) (lf 5839069255) (lf 25636634718) (lf 933955)) (node (lf 3288670247) (lf 63227623530515) (lf 3277117) (lf 3288670247))) (node (node (lf 25840603750411) (lf 97318524526737) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 83573018345606) (lf 103366643826858) (lf 13577380161131920359472) (lf 835619)) (node (lf 10551960965571011592206) (lf 14564270217) (lf 3383707) (lf 138553095848026)) (node (lf 58827026571307) (lf 14564368595) (lf 3490127) (lf 58827026571307)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 14564270233) (lf 3408231)) (node (lf 82209907429036952849072140) (lf 102266662445218) (lf 16175145161) (lf 10201374744)) (node (lf 32437539397651) (lf 139100906021045) (lf 64329148440629) (lf 138550143057966)) (node (lf 811043) (lf 15906480331) (lf 3227941) (lf 16912449650))) (node (node (lf 1006739467) (lf 1433647) (lf 68725718605901) (lf 3482023)) (node (lf 10403094675) (lf 16443154581) (lf 68727060930667) (lf 128653330300956)) (node (lf 120407060603027) (lf 581699) (lf 14020102025498824900668) (lf 15369453626)) (node (lf 30239724216359) (lf 7583965257) (lf 3309873) (lf 30239724216359))) (node (node (lf 15944059559947) (lf 1450033) (lf 778331) (lf 3416479)) (node (lf 47830433718291) (lf 12416524441) (lf 139104127393965) (lf 131951999451166)) (node (lf 85837127663781805736280076) (lf 6912794631) (lf 3162371) (lf 1876054)) (node (lf 7046832169) (lf 63228026183699) (lf 3473729) (lf 7046832169))) (node (node (lf 2080497671) (lf 132503030849681) (lf 860261) (lf 9664380944)) (node (lf 84628054252200188107210760) (lf 1548349) (lf 132506789224625) (lf 16107044899)) (node (lf 10671571086) (lf 7181279307) (lf 3490065) (lf 15705350250)) (node (lf 58827026554891) (lf 14564368533) (lf 3342675) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd52267c481099d 0x198c30e47a186de 0x176c331858e8c3b 0x1e8e33185da8b1f) (w 0x5c22c7c58f0675 0x15d42f047a58256 0x1e9e33185b28bc3 0x15de2bb86610aad)) (q (w 0x188a2e7c6630b9d 0x1ea624986238ae2 0x1e822d9c7a30b65 0x198c31c47ab8736) (w 0x16623d7c6610f5b 0x185c2bf45998aea 0x1ec6109825c8aff 0xcf23d9c1c70491))) (q (q (w 0x19ac2ab47b584ce 0x1ee62cb85730f6f 0x1eee2ab85750cd9 0x92a3dec3050d81) (w 0xc1c19b47bf83fa 0x1f0e2e785da8f83 0x1eaa3e2c4d30a01 0x10cc236846f07ee)) (q (w 0x134c25947c7886a 0x1f2e20f84708f93 0x23c3e6c6ef001d 0x17d631f85f48f9f) (w 0x11c23e8c4210a65 0x185c2fb47d3878e 0x9341da85b90bef 0x1f5e2b785c88fab)))) (q (q (q (w 0x18323ecc45d0da9 0x197c2e8460d8cc6 0x1bce379800e8fb7 0x17aa306c60d0cb5) (w 0x1f762d283470ada 0x1732333c6670aad 0x11441aa47bb8f76 0x118c3ad47df88aa)) (q (w 0x15c42db47e188be 0x177e2ef824d0fc7 0x1f9623384630da5 0x1d6c0a4814d001d) (w 0x1f9e22f84630dde 0x176c2e2c6630b89 0x152a3f5c2cd0fd3 0x180a3f6c4890916))) (q (q (w 0x1f5c2c946038caa 0x1ba6374800e8fdf 0x155c2db863f0cd1 0x16ea3f8c24d0b6f) (w 0x180c2f945bb8aea 0x113622683548fe7 0x165a3fac65f0cb9 0x52c00745738ae6)) (q (w 0xa6c2b385c08b2f 0x1bbc0dd45678b42 0x1c240dd47f78ebe 0x15b42d247098f16) (w 0x23c0bf456d8352 0x1fe6079817c8b4b 0x1bbc2cb47fb828e 0x52c0a386f28b2f))))) (q (q (q (q (w 0x84c25c46ef829e 0x1ffe3ed85c68ffb 0x183a400c3c70fbd 0x200e300860f8cbe) (w 0x1b6437188010dbd 0x20161e1846e9003 0x1b52403c5f50b29 0x188c302480987b2)) (q (w 0x203632a85f29017 0x1d6a3ecc7d90da5 0x1f663ec846508c2 0x1e44407c3d90edd) (w 0xc1c18286c49023 0xcec3d186609027 0x1e8e18a86618aae 0x20563a083050d79))) (q (q (w 0x205e36183050e8d 0x206635883150e3d 0x2fc201816101b1 0x207623986dc9037) (w 0x84412c481f8dc2 0x19ae30b866a9043 0x141a411c7b902e9 0x18f2412c36f06ea)) (q (w 0x198c31545718ae2 0xc2c0fe82ee8c57 0x209e132833c8c7b 0x190a323c6550c8d) (w 0x71c3b746438cc6 0x197c2e346638e4e 0x14143cd48298c8a 0x20b624484e49057)))) (q (q (q (w 0xce4417c7c305d9 0x20ce32b855e9063 0x20d60d480010b36 0x191241bc1f703fe) (w 0x20a416546458cbe 0x92c2d9833a9053 0x15842af80009073 0x158609d817e8abf)) (q (w 0xb3a31dc7f50c75 0x86a41dc2eb0ffe 0x20f612e825b0462 0x20fe0d081a304b9) (w 0x1f0c177483d907a 0x7460d081d08f87 0xbc2420c14f0865 0x15d42ea4843852a))) (q (q (w 0x175616b869a8aeb 0x11e2422c1c70925 0x12ea23cc1a7090a 0x12d2423c05900b6) (w 0x15c25d4849897a 0x134c25a484b80aa 0x17be3d685ee909b 0x20c23d6c5190a95)) (q (w 0x153a418c555060a 0x134c2a5484f85fe 0x20c614a883090a3 0x1132429c2950a2d) (w 0x31c0be444b8896 0x1fa63f482ca889b 0x12f43d648558672 0x54421947ad8a22)))))) (q (q (q (q (q (w 0x18be31f862e90af 0x18fe119823704b1 0x74a42cc1e504b1 0x96412e81e5004e) (w 0x20f402c825c90b7 0x217614a82ec907b 0x138a316c65f0c59 0x11cc3b3485f89fa)) (q (w 0x12f42a848618ec2 0x21962ba82ea90c7 0x15be2b785c90591 0x1a222e4c11702f9) (w 0x8fc133871b04ca 0x21a625f854290cf 0x1882435c4bf09e9 0x11141aa46558caa))) (q (q (w 0x21be1fd835490db 0xd52438c3fd06a9 0x110c4364873883a 0x1ffe3ff82ca90eb) (w 0x12b23d6c7ad0951 0x1f8c12548778c5e 0x1a5634a800e90f3 0x1ffe42182950ffd)) (q (w 0xd1c00088330bc9 0x344016802b0bcb 0x64407e80ff01a6 0xa2c14988348057) (w 0x3461e38354805b 0x11b2069c08502fd 0x60207ec4710742 0x1d7a07fc17f0186)))) (q (q (q (w 0x1f740d4483388c6 0x11bc1b7846c8fbb 0x21ee1fe854a9087 0x19fa43ec4630ec5) (w 0x118c3b2487f88c6 0x1d6c09086b69103 0x1c3c22e87109107 0x221e06380f6910b)) (q (w 0x6a2444c4470a9d 0xe7421945678ace 0xf14237488b886e 0x223e3078664911b) (w 0x1792448c557084e 0xe42449c37d070a 0x2256219843100b6 0x225e16587ef02e9))) (q (q (w 0x22662ad83150671 0xbe2272c3a709c9 0xba428b489b829e 0x12fc25442e9895e) (w 0xf6c1e885e4913b 0x107c20d835487a3 0x21ce20c887287b7 0x10aa068c3c301a1)) (q (w 0x12da44fc383023a 0xdbc3d583550746 0xacc15e82f6896f 0x228e08d81709143) (w 0x229633781870d1d 0x2bc056801f0075 0x216642c825c8077 0xb2a0f7c1ef0071))))) (q (q (q (q (w 0x2140bc47bb8f76 0x19a63348556914f 0xb2a3dcc7b902e1 0x208a3f7c1710fde) (w 0x19ac30348a980e6 0x19942ab466b8aae 0x197432f86649157 0x14f4332c5570cbb)) (q (w 0x17ae2f58346915b 0x181a457c65b0a7d 0x19742a146078c2e 0xee41d8465d8aae) (w 0x15d433648b188e2 0x1732178c55705e2 0xc2c17645cd8bc6 0x22d606e817c9167))) (q (q (w 0x102245bc65f1155 0x3bc0b848b986b6 0xe9c1d1846a9177 0x1ebe3d78556917b) (w 0x17422f3c5e7068d 0x22de17785d1916e 0x22fe1c584450861 0x18421a3c5e9068d)) (q (w 0x3bc16545e98c2e 0x12cc02e838e8c23 0x174417648c1896a 0x188640686208ba3) (w 0x10a2406c4510a95 0x223c21448c3822e 0xfec238488f8aae 0x3140be48c588de)))) (q (q (q (w 0x23263ef854a918f 0x5ca465c35b0761 0xb5c19e48cd80e6 0xa860d282a0919f) (w 0x86a10bc1a3042d 0x68c10c421b8346 0x74e0d081d28433 0x138a14fc1a5053d)) (q (w 0x121c25144e38912 0x139e24484e68947 0x812270c48909c1 0x66c10342058336) (w 0x126e23f849a840f 0x148a24ec47f0939 0x120c29045238906 0xa6e0ce829a8a43))) (q (q (w 0x134214cc19d0531 0x120426644d18902 0xf8e1a183e2899b 0x80a1f0c34307c1) (w 0x6640e642038336 0x11d60cf8474839b 0x217a23bc19f08ed 0x11843d2485f8912)) (q (w 0x20fe41f885a8f4b 0x224a41bc19b106d 0xd0c1e8485b8682 0x1e8e2ad87a287a3) (w 0x22b4c5690001 0x158c000456b8ad6 0x62b280008ac7 0x6a22b2c59b0351))))))) (q (q (q (q (q (q (w 0x167c0d4459b8b3a 0x167e2d081a88b3b 0xe620d4c5a30351 0x19b42ab43998bda) (w 0xe6632f83988aaf 0x16022c6c6170b19 0x178c2c145818bc6 0x168632b86188b07)) (q (w 0x16aa2d1c6570b4d 0x19642cd45a78cae 0x158e32985628b37 0x179a2cec6530b39) (w 0x18dc00045ab8ca6 0x167e31b859e8003 0x15ea2bcc6150af1 0x18542c4457b8c2a))) (q (q (w 0x178e30a85fc8b13 0xd1a2b4c6150ad1 0x17642d843478c2a 0x15ae2ec856a8b63) (w 0x3a0d0c1a1001d 0x69c00741ad835a 0x68e0d1800e834f 0x3a0d2c1a5001d)) (q (w 0x1b2400741ab8356 0x179e37c800e8bb3 0x3a2f6c705001d 0x1abc00745fd8e02) (w 0x185e37e800e8c2b 0x6ea007c675001d 0x2c0dd4007800e 0x3600681ba8017)))) (q (q (q (w 0x11da0ddc34508e9 0x11f40dd4475868a 0x11d623e84748377 0x1f0223bc3a310bd) (w 0x119445d46198ab6 0x194e405848c8c6f 0x10b4207816d076d 0x19a430786030bea)) (q (w 0x232a32bc8ab0cce 0x183c2f846598706 0x19b63ed82ec8cbf 0x22ca33ac3b90cb1) (w 0x1c0d246af8242 0xe0c21646c98016 0x1bf618283388df3 0x2242380c60f1155))) (q (q (w 0x8cc10c47058706 0x176a3e0c2fd05f2 0x1ebc27a480b8aee 0x170e2b485c28f5f) (w 0xeda336c66d0b21 0x47431b47f38fe6 0x201e403817290bf 0x5fa448c8030859)) (q (w 0x22ce0358893822e 0x1c6c44e862f0cd1 0x8f427148bb8e32 0x2346189856c9197) (w 0x234e1ae83570bc9 0x4dc0bf804d02c9 0x227e220889e809b 0x5a405e82bb01ad))))) (q (q (q (q (w 0x223246ac17d02ca 0x15ac2ff48d788ae 0x236e1e084f491b3 0x552403c8070765) (w 0x1ac0c048dd800a 0x1cc1e0880691bf 0x23860fc87dc900f 0x1c6438d84bf0cb9)) (q (w 0x1ebe25f87ae8cbb 0x238e037835f0769 0x109a472c3df10b5 0xf6433a865f8cbe) (w 0xce233ac38308be 0x12f446048e78bc2 0x1c7c40c85430cba 0x114423c84390cca))) (q (q (w 0x1c541aa844308a6 0x1c541aa8443110a 0x65440583388ccb 0x13e429982d11032) (w 0x19d433b87191182 0x1c5c38886b10796 0x114421c870f118a 0x199423c844308a6)) (q (w 0x1c541aa840107f6 0xd5422188850e3a 0x129c29e46658e2a 0x129e3fa84270a22) (w 0x1504357850d0851 0x14f625e84b28a1b 0x139a33ac2950fdd 0x19942364677846a)))) (q (q (q (w 0x1abe01281a08ccb 0xd743f7c35710b5 0x12a431786049033 0xe0c1ad84730812) (w 0xf34235488587b2 0x23ae044818091d3 0x1992476c14f0869 0x199638a83550832)) (q (w 0x152a477c1170865 0x106423648f18a4a 0x1104090850c91e7 0xaf615e85508a1b) (w 0x23d608b828905f1 0x4e40be810102c9 0x23e61ce84b291ef 0x23ee08b806b02f5))) (q (q (w 0x21ea47ec56d0c69 0x18cc266487b87f6 0x14141b88502899b 0x103400983b691ff) (w 0x4c2b5490186ba 0x17fc1da83b1008a 0x102420680b707c6 0x24161cf83909207)) (q (w 0x12ca14cc2c30531 0x18a2483c4d50716 0xac415049098ada 0xbf4486c2fb1217) (w 0xdbc1ba87c4921f 0x8540a082fa86eb 0x244e2ed833c9223 0x245621a80cb07cd)))))) (q (q (q (q (q (w 0xd3c222838b117e 0x22fe068846e8717 0x139a48bc3070cc1 0x246625d84b3041e) (w 0x11ac1e383c30cc9 0x24761c884349237 0x22541f380090196 0x45405e80d8923f)) (q (w 0x15b432849218226 0x12ec1d386769247 0x16b410246778966 0x97c19d42058b3a) (w 0x249e035817e924b 0x1eb2494c4db0a95 0x10cc21a83cf06f6 0xf74074840e8f5b))) (q (q (w 0xfec1d087a081d3 0x1e8626a85008743 0xce248ac9150861 0xc1c19d492b860e) (w 0x14741478512925b 0x1c4c2d8856d0406 0xc7c2a745b18dca 0x324150492f8a4e)) (q (w 0x2452498c2f705f6 0x19941d8834b06f6 0x17dc387838b06b6 0x11ac1dc87170f6e) (w 0x144249ac7111267 0x16c41e785eb0a36 0x10c424b8499043e 0xdfc27a84f10956)))) (q (q (q (w 0x191c316837b070e 0x199c45588bb0c72 0x1c4c38b84730aee 0x11ac1dc871d0e1a) (w 0x1c7c49a8719097e 0x13c6388891b0e36 0x1f4c33b837b1161 0x17dc23c870f06b6)) (q (w 0x111433287170f6e 0x80a2d8c71109e2 0x12ac458c5650b4e 0xc5c1858319070e) (w 0x1c6c32e88bb097e 0x123424981db0fa6 0x1c7c372871306b6 0x195422486b10872))) (q (q (w 0x11cc455862d0cce 0x199438b871d0e32 0x1c3c38884f1088a 0x111c49941db8b62) (w 0x245218bc71103b6 0x111c235834f0736 0x144218cc71103b6 0x247a278c6670c8e)) (q (w 0xc5c18c86650696 0x76e38881db088e 0xc5e48a87ab08dd 0xc6643984450832) (w 0x76e0ed87110e2a 0x230a2d8c37b0a79 0x1b2c236817d0872 0x17a420780dd01de))))) (q (q (q (q (w 0x1c2c1ad87b70c0e 0x1c740ed83d90e2e 0xf54472465d8e1e 0x19961ec88b887ab) (w 0x1c5c3db86070e1e 0x197438e81db0822 0x197606887a083b7 0x5c2335c66b0cc9)) (q (w 0xc2c28646b181c2 0x1b9626a83548a1b 0x16f2388c235042d 0xd522cdc2750b36) (w 0x15b22dec44b11e2 0x5d2389c26d04e2 0x193c290471781de 0xe74437464f868e))) (q (q (w 0x1e8649185208e33 0x134c1ba887b06a9 0x16e02d817e86eb 0x12323d5c0ef0f49) (w 0x181c324487b86d6 0x152c1d188ca8c93 0xf6420548b98a9e 0x5ee09a817a9177)) (q (w 0x103a461c3d90811 0xb32465c4271006 0x111448a48e581ca 0x149c29948f190e6) (w 0x76c2ad871e9237 0x11bc20e87de8e3f 0x24ce38a892388e2 0x11b249ac52d0a95)))) (q (q (q (w 0x197c32c49378fbe 0x157438d465f8706 0x24cc38f41db83b6 0x24ce1e188728e37) (w 0x13e42a549398e2a 0x114449c846c9277 0x1c7c0ed871b01a2 0xe9c28041db8e2a)) (q (w 0x111c237471586aa 0x1c7e223846c8e37 0x136c2a585310a01 0x24f61c385689273) (w 0x10a2031c0630731 0x5fc36643998242 0x169c103493f8312 0x4d437449418aca))) (q (q (w 0x251611f80949287 0x68a4a3c21305f9 0x202c30c494980b2 0x252e18585429017) (w 0x250a4a6c3830855 0x85417e4943826e 0xce41568540929f 0x98c2b24951861e)) (q (w 0x4a42b4495384c2 0x114c1aa4955824a 0xb6419c495788ae 0x98c0d449598602) (w 0xac417e495b84c2 0x1ba24afc2fb12bb 0x1c395800d0016 0x258e13f825892c3)))))))) (q (q (q (q (q (q (q (w 0x153a4b2c21305f5 0xfec43642b18562 0x10d4065843090db 0x259e10d82568197) (w 0x197620c865d10e5 0x5fa4b4c27f04b5 0x84c1c8496b8272 0x25b617e888b086e)) (q (w 0x19924b7c383095d 0x19923f9c35b0fe6 0x1ba2448c3d91122 0xe3a4b8c14b028e) (w 0x25ce25d84b5073e 0x5aa4b0c72b12c1 0xea0b4c169017e 0xee05781f106f2))) (q (q (w 0x7c611b82390aa1 0xbda0f4c1e903a5 0x1a2064c2fb0192 0x1a60b281670476) (w 0xa8211dc1bd04b9 0x12f427a43798566 0x31401181a492eb 0x25e62dd824a92ef)) (q (w 0x15562aa82d710a9 0x6923f5c7eb0679 0x88441a4855818a 0x25f6108890e92f7) (w 0x25fe0d181a104b9 0xcea3f5c2d70fd5 0x12ca4c0c305032a 0x145a388c4bb0e22)))) (q (q (q (w 0x70441a4983879e 0x173c17641c18392 0x261e14a8514930b 0x15924c4c4bd0971) (w 0x1254247498b8b4e 0x263e3228514931b 0xb224c8c5bb0491 0x16cc1244993852a)) (q (w 0xd1423e88348b67 0x176c2e282c8932b 0x5240638182932f 0x4ec22784349333) (w 0xc00480f69337 0x267e1fc83e6933b 0xa2e145830905d5 0xc2607980f50de5))) (q (q (w 0x154205fc0bf02f9 0x209437244df89be 0x18441a46e58a0a 0x11cc289405f80be) (w 0x268624f850080c3 0x268e25a839f0975 0x269603a80830ce5 0x13da4d3c35b0769)) (q (w 0x16dc12749a98782 0x26ae04188228b6f 0x5f23f8c1c70fe1 0x46c36049ad8272) (w 0x12d24d7c7450dbe 0x15743ce49b189ae 0x1e3c1ad83b69367 0x21964328556936b))))) (q (q (q (q (w 0x15a42d749b7860e 0x1c2f649b98406 0x1b624ddc7870016 0x26f6006873f0ff6) (w 0x2c00381a304ad 0x68600580070342 0x26fe07a80910301 0x1aba4e0c1490ff1)) (q (w 0x1abe12c825700a6 0x10e422085510e69 0x27160a582fa9387 0x6824e3c0c90d5d) (w 0x271c17d41a1801a 0x27261ad86da938f 0x1b64003800b0bb1 0x20b24e5c6d9001a))) (q (q (w 0x20b628185070746 0x273607981470305 0x95a4e7c2b505ed 0x24c24e8c1eb03ce) (w 0x222c1c849d38642 0x2440c149d5886e 0x82431f82fa93af 0x273e15789ce8c7f)) (q (w 0x141a4ecc43908d5 0x82c12c49db81a2 0x27761c183b08417 0x5aa41ec83d02fd) (w 0x277e22b846f074a 0x244046808f001d 0x5fc02a82fa93c3 0x3f422d49e38296)))) (q (q (q (w 0x25dc17c49e588da 0x11cc396497782fe 0x25de4f1897693cf 0xf461c2837d07a1) (w 0x5f24f4c3a709c5 0x84c4b949eb90aa 0x27be10984ba93db 0x1136004844d13a9)) (q (w 0x27c61a4834b08b5 0x27a42a749f39086 0x22c12a49e98a9a 0xcda4fac27b039e) (w 0x10842364997932e 0xf141e4835493ef 0x8c013825a93f3 0x96c02a821a93f7))) (q (q (w 0x7ac0f381af13a2 0xa0414189ca93fb 0xa9405a829893ff 0x134c15e88508533) (w 0x28063ef8550857b 0x280e293831f0a99 0x28163ef841d0fa5 0x14ca503c6d9125e)) (q (w 0x1404283854503d6 0x1f7c400841d0942 0x200627485350db2 0x1494504c0d108d5) (w 0x20042364a0b8a66 0x283e26d8872941b 0x28342968a118a96 0x281c4e588010db2)))))) (q (q (q (q (q (w 0x71c13287d4940f 0x1b2c33989a506b6 0xee41e586d30fca 0x214428386db13fa) (w 0x1b640f58a090a4a 0x282c40084a10d9a 0x281c36c84a11002 0x145c44488088d97)) (q (w 0xb2c40f85c70c8a 0x1a44072829509a6 0x1b3436986e10a9a 0x14cc16882b505ba) (w 0x1f5629386db0d9e 0x11aa404c4d30a99 0x1f5424f87df1276 0x1b6436589cb0a4e))) (q (q (w 0x1f5629786cb940e 0x153240fc5490a01 0xe8440f8527141e 0x20044e5481f8db2) (w 0x1f563ea86cb103e 0x1b2c29686d91421 0x51421946cb8faa 0x1886310848c8fab)) (q (w 0x1ea623987a90cd1 0x1242400c3d91195 0xd3c1e6481f86b6 0x15412b43cd8696) (w 0x114427185529113 0xdcc01c48cb869e 0x2226444825a9277 0x27f61a483db0fa5)))) (q (q (q (w 0x145a503c3cb1349 0x19261ec88bb0c92 0x1ac2505c4a11059 0x23c41046b1830a) (w 0xbec1088854941b 0x7cc25c4a0f85f2 0x284e22487c69423 0x45250aca110495)) (q (w 0x3d43744a1781aa 0x8e423b4a1981e6 0x139624484e488ef 0x21aa496c55b1259) (w 0x34364486b8ab2 0x21a62ac88688d93 0x23aa45dc45d1175 0x117c32c48eb81ea))) (q (q (w 0x233623388cc8cb3 0x199244fc45f113d 0x1194074466588be 0x1196232871681d3) (w 0x193a38bc19f1329 0x117c335464f8906 0x26560cd89b88cd7 0x282a226c1490899)) (q (w 0x118c48049b9835e 0x201e23388069203 0x2542448c45f1121 0x6640e049518ab6) (w 0x23c620c88f08383 0x230a32bc4670cad 0x244be48c388ba 0x1c1622f870492fb))))) (q (q (q (q (w 0x197a3f9c4630fe5 0x156c48b465f88c6 0x26de2ad89b6922f 0x2212400c45d1001) (w 0x8d4271488588c6 0x286e239848e9417 0x86a46ec00311b9 0x8d612b8889046a)) (q (w 0x287603581bd04b5 0x140a50fc39b071d 0x1e4a510c4870912 0x24c12d4a2386b6) (w 0x4dc0bf40939112 0xfe44744a25811e 0x962474c34b069e 0x17410b4a2780ae))) (q (q (w 0x126a10bc4b50966 0x2340c0449b9212 0x12d44d184e69453 0x28ae006897e89cf) (w 0xbe2516c35b0f21 0xf642884a2f8186 0x28c622385508a23 0x1a2a519c2130969)) (q (w 0x8844584a358782 0x28e60cd804b146f 0x1ff22ebc59f0bad 0xe6c1c8497592ea) (w 0x271a51dc46b0723 0xe0c2564a3d8426 0x21a431d886a895b 0x28fe42587b08c77)))) (q (q (q (w 0x290627382390969 0x1aba521c2690ce5 0xd6c2494a4582a2 0x240e1ad8902948f) (w 0xbe2524c2950595 0x177c19b4a4b863e 0x2c00686948bbf 0x293635080070d42)) (q (w 0x3400580070c2d 0x8240644a4f8efe 0x3400381a294a3 0x4ac08d86b894a7) (w 0x6f40f9825694ab 0x3bc070869a94af 0x9410d825894b3 0x4ac356421b8006))) (q (q (w 0x117c4ee4a5b8242 0x1be622f86f893bb 0x296434b80e30e49 0x3e005800e94bb) (w 0x2c00680070bcd 0x344dd4a5f8ef6 0x26464c885569377 0xb32530c5590cd1)) (q (w 0x10c4bd4a6381de 0x1ac2532c24d0492 0x99c19d4a678236 0xb5c0c6833894d3) (w 0x29b614982ce94d7 0xab40d44a6f8166 0x261a156c48303b2 0x29c01c498787b2))))))) (q (q (q (q (q (q (w 0xe0c3c6403986e6 0x29e1da83b306b6 0x1efc39781c70f19 0x156c40547bf849a) (w 0x1adc22b83da9017 0x63436d4a718ebe 0x2344b14a738d46 0x15641e087ae92c7)) (q (w 0x1c9452e867494eb 0x29de03886d28ceb 0x1f32468c30f11a1 0x29ee4df8a79826e) (w 0x5f253cca7902fd 0x29f609c897792ee 0x81a53fc23d138d 0x2a06124824d0086))) (q (q (w 0x25aa541c1b509cd 0x640e64a85811a 0x2a2604186d2950f 0x1fe209ec13d0f99) (w 0x2340bf4a8b826a 0x21e0438820951b 0x34a410c62f0955 0x2443e64a8f826e)) (q (w 0x2a4e093855e9523 0x155a266c59d0999 0xbac2ba855b0fca 0xc1c3928767052a) (w 0x20845304a9583e6 0x1f1c3ad4a97897e 0x9e43fb4a998872 0x2a5439c4a9b84fa)))) (q (q (q (w 0x29240b782ec952b 0x156c2e285cf0aee 0x5be3b38295060e 0x45c0958a990a85) (w 0x1f942bb85d10cb6 0x1d7c23c84b5097a 0x1d8c36983070ab6 0x2a663928767052a)) (q (w 0x11c4236845313f1 0x2a7e46b83db153b 0x63c0c4867f0d6e 0x29ac19c869b1543) (w 0x156c3af816f0bb6 0x17ec1f0416f860e 0x144c28b859f0a36 0x19140fc81230256))) (q (q (w 0x156c45589b70ba2 0xb5416987e5060e 0x1d743b0847302de 0x1d9c14a86d30dda) (w 0x1ce454a8a990e4a 0x1a6c3af8aa082df 0x9cc4d445fb831a 0x1a6c54586b6952b)) (q (w 0x19fc3e68197032a 0x2a660468091011e 0x1f32550c25f13f5 0x20fc0138aa380b2) (w 0x5fc41ec0c3107a 0x3cc0bd4aa58302 0x13f44ec854282f7 0x12d45208873097a))))) (q (q (q (q (w 0x276629a875f0716 0x1d8c4ea84731305 0x260c4ec82569307 0x45c0f98183011e) (w 0xbac3f080dd037a 0x1fd4524899305da 0x17142e786430aee 0x156c19c85db0bba)) (q (w 0x1c943b38295060e 0x25ca2eec4790ec2 0x7cc12f84bb144e 0x260e3f089b7122e) (w 0x24404789c10f99 0x7cc12f825893b3 0x5fa513c9b7122e 0x276451389bf0fce))) (q (q (w 0x157a4c1c4791306 0x1ac1db856506be 0x17d4096812f03f2 0x19a42e889b7144e) (w 0x1d2c3ad87e10706 0xc1c2ad86ed0eba 0x289e3b187610e72 0x260c51389d91549)) (q (w 0xb4c16a8767052a 0x1ce42ee82d70d36 0x26fc2ea45dd8e4a 0x211c0f987cd0ffe) (w 0x20fc08b80c3107a 0x2a640c0817f01ba 0x11e42ee87390e4a 0x15da0b7c16f0ece)))) (q (q (q (w 0x27ec55145d58fc2 0x1ada2eec0c304b2 0x65c0ca869b14f6 0x2a640c0817f0186) (w 0x20f6035825a8fff 0x20ea4c1c1bd04a9 0x96412d81f3037a 0x3743f087ba9077)) (q (w 0x17424ecc1810ac2 0x19fa513c7e11106 0x3b42af4a7b811a 0xc9419387f69533) (w 0xc9e47f844a864b 0x148a0f4c02503d1 0x168c2b2452387e2 0x2a8e14a87668b47))) (q (q (w 0xcd2552c7250e72 0x1b4c52e825f0fd2 0x1fa6392869b05ae 0x1fa444b806b1075) (w 0x1b4c52e855505ae 0x19d22aac69b0e4a 0x14541e787e511de 0x1e943ad854f0a32)) (q (w 0x172c2e385730c8a 0x155417f87671492 0x27dc34d8a5d05ae 0x5bc3b487250e72) (w 0x20ba2aacaa50da6 0x246c3fb45c78236 0x108413c827d093e 0x157416887650fbe)))))) (q (q (q (q (q (w 0x1d7c12f833b066a 0x3b401f855e8b97 0x46c451817301ce 0x19d622387d8807f) (w 0x57c113803f0ac9 0xbb42e9858d0ae6 0xcec19c82d505a6 0x1c94376875d0e96)) (q (w 0x276a01fc11b0872 0x1f7c228815f893e 0x172c01f855d0eca 0x1d7c22c86b70b8e) (w 0x1ada01fc6750da6 0xfe01f830508b2 0xc1408d866d14cd 0xfc34d84590d6e))) (q (q (w 0x1ce455285550cea 0x1b4c0b787690e4a 0x1f3201fc6d30bf6 0x27042b089bf00ae) (w 0x3cc3e742279336 0x442aac17d02fe 0xb4c10f85650abe 0x4b419c82eb05aa)) (q (w 0x17842ba8117025e 0x117c2ab86610ba2 0x1d743a582270eb6 0x1da439287390dda) (w 0x89e552803f02de 0xb2c06e85c905d9 0x17142e787250e72 0x1a6c16b83390bb6)))) (q (q (q (w 0xfc3928aa5044e 0x163647988be844f 0x171e3af855d0eca 0x117c0b381170ba1) (w 0x3562b0875b01aa 0xcdc2ed88931309 0xa5406a869b05ae 0x9ec3b383250fee)) (q (w 0x2342e3825f04ee 0x29e206ac7ff0cfe 0x5fa0bdc17b137e 0x19fc0468a290bba) (w 0x171c11380d50ffe 0x1c940b78769007e 0x4d43e640d58e72 0x26fc0bd8555011e))) (q (q (w 0x2a42113c03f02f7 0x9de0be8181026a 0x9dc09a80bd02cd 0x2764048808f0f9a) (w 0x1a6c16b8767052a 0xfc2e38725044e 0x35639c80d505fe 0x1d9a0b3c3ff02d5)) (q (w 0xcec2ed85cf10ba 0x1adc182825f02d7 0x89e39c872501aa 0x11b4237841b13f1) (w 0x45c3d6888284ef 0x1d843b3885d08e6 0x1d8c321862b0b9e 0x9e413e87f7057a))))) (q (q (q (q (w 0x1adc182855d0eca 0x10cc011888684f7 0x45c441817d02fe 0x1da413d8227064b) (w 0xcd42ed803f02de 0x1a6c0c9872505ae 0x35435b830513ee 0x74a113c25f0e72)) (q (w 0x8d410d83290362 0x1f9c2e84235847a 0x9ee4df8555022e 0xc9416b88310ba1) (w 0x1d9c14a827b0d36 0x1adc182803f0e4a 0x140a13dc73901aa 0x8d2192c5470a56))) (q (q (w 0x8d6192854b10a2 0x153c292852d1411 0x1d7c2ae8765046a 0x89c06a816f0ed2) (w 0x19fc13b869a844f 0x89c13d87ff0326 0x35435b803f0ebe 0x89e14a85d081ab)) (q (w 0x30c3e5899d02a9 0x111c51483c902fe 0x5bc3b4875f0fbe 0xfe01f808d01aa) (w 0x3540b784590ed1 0x26042ea85da846b 0x97c223803f0cfe 0x1adc06a816f0ed2)))) (q (q (q (w 0x5aa13dc739046a 0x1d7c0af876504e6 0x19fc35b8195060a 0x111c228803f1106) (w 0x1d7c11a827b0fbe 0x5bc3b487250e72 0x28143b2403f81aa 0x1da43af803f0aba)) (q (w 0x216a01fc0d502de 0x99c48b40d58396 0x5be1e5847082d7 0x123c24983690939) (w 0xa4c53785d0846b 0x20d213dc5570b9a 0xb4c0fd81f50102 0x202c124824d05aa))) (q (q (w 0x71c13d85570b76 0x11c213dc55b060e 0x19fc1e588c50dca 0x97c13382650eca) (w 0x16cc30c43258ebe 0x20941d383548aab 0xebc24945618a0a 0x4c2b4861b08ea)) (q (w 0xa4c2e2861d059a 0x177c2ed81fb052a 0x202c30c8555132e 0xa4e0e383070ab6) (w 0x1bb43ae874b04f5 0x1f6c55182ea84f7 0x1f821d7c2490b6a 0x11c43af80d10886))))))))) (q (q (q (q (q (q (q (q (w 0x2a0c490447588da 0x110c1aa837308f2 0x7cc23a87e10892 0x11c4236827b075e) (w 0xb5c34d842101fa 0x1d2c0e3829305a2 0x1da418386ed0ebe 0x1c943b08325094a)) (q (w 0xa4e18383ae84f7 0xe9c1d4803b0a11 0x11c423788730842 0x9943b2867f0796) (w 0xee3af825f04ce 0xa4c192c1c70ec1 0x9ec3b181fd0076 0x1da401f870f0e4a))) (q (q (w 0x48c549427b8e72 0x2a621d7c5650527 0x7f4432447581ce 0x155643987d28a13) (w 0x21ca2d9c87308e1 0x16d6237847108ae 0x148e28985230a2d 0x15b42d086510376)) (q (w 0x1dc2b445c78aca 0x7d412445cb80fa 0x175626985048ba7 0x1b4a2eec3cb08dd) (w 0xfec2b045df94ba 0x17ee22c89f68ac3 0x65c49183cb0cfd 0x10941f0461d8ebe)))) (q (q (q (w 0x6ec28985170a3e 0x15ac2e3861b0bfe 0x7f40fd81f50ad2 0x292442e82eb0166) (w 0x17142e786430aee 0x176c0e381c5037e 0x109614a8337132e 0x5a42a9852701ad)) (q (w 0x10644ef83a50746 0x16d423688730842 0xbfc18286b708b2 0x27f449b40d78ebe) (w 0xc944c941698842 0x187419a85db0b8a 0x15743b281690d36 0x1d7c3ae874b084a))) (q (q (w 0x1c3c01d85350dda 0x289a01dc0d70e4a 0x1d9422c84470aba 0x1a6c210816908da) (w 0xa5406b803b05ae 0x1c9439c875f0ece 0x1fda01dc27b007e 0x8e425c403f8942)) (q (w 0xa043fb40d78462 0xad42a641698506 0x11cc28b427b8572 0xa0e44489668503) (w 0x1342192c0750cfd 0xe5426843a391fa 0x22ac31684ae884b 0x18a411a451f88e6))))) (q (q (q (q (w 0x11b22e7c56d0b8b 0x18761e2861b90e6 0x11ba1e2c3c510e5 0xf243ef461d8c3a) (w 0x1a6a315c9230c3a 0x3442da4643832e 0xf243e5466d88a6 0x1b9609d817c8ceb)) (q (w 0x119214dc5c30535 0x82441645c380e6 0x1e9647a82ca8e73 0xbe417e82330655) (w 0x158c2c281328f5b 0x258425087308ac7 0xcfc1a1840e8b0b 0x67405c829a8f9f))) (q (q (w 0xb54137833c8537 0xc6e2eb831a8fb3 0x15922ebc35b1089 0x1fc2b147e785a6) (w 0x176c41347e980f2 0xb5c337480b8aee 0x20c36648258cf2 0x29740728690905f)) (q (w 0x20ee13386609063 0x26ea432c00b14a5 0x1d441c48838f0e 0x12c4482483984ca) (w 0xc543ce405d80ba 0x4743b944b18d82 0x157c31848878d82 0x225e09587b89113)))) (q (q (q (w 0x23be3ad80ef0e4d 0x4f2092c1250bc9 0x1ed4258413d8282 0x3400741418672) (w 0x4ac390400f800e 0x193e1b5864e8963 0x10a241dc55d1075 0x207a1eac42b07aa)) (q (w 0x100c087481f838e 0x10c2b448f587f6 0x24161d0816491fb 0x2c003800d0c29) (w 0x229e09b88a69237 0x145a4b3c44f0aa1 0x1f724c0c29507b2 0x1bc63b586f10e9a))) (q (q (w 0x1d36281823d1059 0x4b6096812f0ad1 0x4a609483890859 0x7b41c4c23110c9) (w 0x26160e38a1a8fbb 0x1e524cbca430dbd 0x19c24cdc74503fa 0x1bca4ddc67b0236)) (q (w 0x1bce006800b000e 0x1bca4ecc35b0f1d 0x1a0c00746f38eda 0x85e2698216801f) (w 0x276e3a4812b0eed 0x5fa48dc6bb1235 0x16a4efc085029a 0x7c01c405b810a)))))) (q (q (q (q (q (w 0xab60cc82ac8073 0x2a524d3c463134d 0x11840944a278aba 0x11860628a2e8253) (w 0x126a3dac55d0f69 0xfdc474449b88fe 0x22c60cd88b091d3 0x1332517c19b146d)) (q (w 0xd2c0af44cd8902 0xe8e24083a282bf 0xb2053c45d014d 0x119c4d5402d833a) (w 0x26ae1a689fc88cf 0x19224a6c45f1299 0x15643d7445d88ba 0x158651085608c93))) (q (q (w 0x240a1eac45f07a9 0xd3c48e445f88c6 0xfe64ea83e707f2 0x129e3078645094d) (w 0x1b123d7c0e31145 0x110435a48a38242 0x59c23649038e76 0x62c338416788a6)) (q (w 0x28de21c8276923b 0x1b02452c8a50d21 0x11c2521c6df030a 0x110c22289f907b6) (w 0x61448e4a5384ee 0x106c45f491d914a 0xd6c3b74a6788da 0x1a32537c40d1176)))) (q (q (q (w 0xf044d34a7980ea 0x1f3e3e7874a9507 0x1dba11ec23d09cd 0x452548c6bd0242) (w 0x1a9a49dc4711276 0x1cc3464a439486 0x17a44a64a938dc6 0x1ab40c88672952b)) (q (w 0x1b520c8c91d114a 0x2192452ca5b14aa 0x68c273491d8412 0x296e0a580d294ab) (w 0x185254cc85505f9 0x23f230ac1470272 0x145a47ec1a90026 0xa02551c19d033e))) (q (q (w 0x28b4206428187b2 0xe741c74a2d9176 0x21341198216871f 0x28842a483268467) (w 0xac615982b0864f 0xea159c47312dd 0x7ac48e4aa588c6 0x245248ec25b04ba)) (q (w 0xa12553c34f073e 0x139428242858426 0x177e41885de9553 0x19ba4bbc14f12ed) (w 0x21d42374aab832a 0x53c5524aad9066 0x64c0cb8670955f 0x2aae555868e9563))))) (q (q (q (q (w 0x2ace34481970d4d 0x18ea52ac1ab14a9 0x69c52a4ab584e6 0x29562318768834f) (w 0x1f92231c4630d6d 0x9cc46d497792ee 0x2ade18a886891b7 0x1cbc359863d0e41)) (q (w 0x7b411882848c7b 0xa1628284b50a02 0x1d8c3b28ab70ed1 0x10745564ab98d6e) (w 0x17f2556c7e108e2 0x2ad255dc1470296 0x27e4440887f062a 0x21f44198a5501a2))) (q (q (w 0x2ab421c83b908c6 0x1f842248443088e 0x21f63c1835488c7 0x1f944198aaf0f8d) (w 0x14ca231c4630fc2 0x6cc245848705c2 0xb44299487f8372 0xbf410a81a29103)) (q (w 0x25252ac4631216 0x20cc17e89f90426 0x8c52a8009018a 0x110c4bb817d02fe) (w 0x118c3f2814f155a 0x20cc3f0814f0f8e 0x12ca04ac7e5154a 0x2302231c4850912)))) (q (q (q (w 0x2ac455547e189a6 0x1a640c986b48fcb 0x15de04a85769067 0x25de3cc894d0eed) (w 0x19c2451c8a30eed 0x1b7252ac18f0312 0x2532552c6d50e0a 0x25448b4aab9166)) (q (w 0x1c0604a8700922f 0x2ab634e81930d71 0x2abe36a81890d71 0x255a558c18d0d1d) (w 0x71c2db4ab58fa6 0x135c4e545b7812a 0x135e28385050942 0x253255ec3c908e1))) (q (q (w 0x2ac2306c8690c1a 0xe0c44e4ab18312 0x23fe26988fe957f 0xcda560c1950d01) (w 0x2543304ac384ce 0x1a440c986ac8cc3 0x6243624ab19562 0x2b1e2ad8776958b)) (q (w 0x2b2634281c70cf1 0x68a4d9c55b1365 0xbfc4e34acb8422 0x1cc2566c33904be) (w 0x1792567c78f038e 0x25433343818702 0x1ab40ca86728ccf 0x2b36566833c95a3))))))) (q (q (q (q (q (q (w 0x2b42447c095111d 0xf2c3454a5594aa 0x2540b84ad188e2 0x5d604a817482e3) (w 0x5ca204c0950811 0x2540bb4173812a 0x10ae04a842a82ef 0x109a214c0950851)) (q (w 0x2542064427812a 0x103e04a840e881b 0x10b2205c0950815 0x2541d9442d812a) (w 0xed604a83b48767 0xeda1d8c0950761 0x25441143b7812a 0x1e8e04a87a29047))) (q (q (w 0x155a3ddc0950f75 0x2544554557812a 0x1ede04a87b69157 0xbc2334c0950cd1) (w 0x2543dc42f1812a 0x143604a850c8f73 0x76a471c09511c5 0x2544da41db812a)) (q (w 0x26de04a89b6936b 0x1ea21ccc0950731 0x25427847a9812a 0x1ac604a86b089e3) (w 0x1742456c0951159 0x25453a45d1812a 0x298604a8a6094eb 0x142254bc095152d)))) (q (q (q (w 0x2543244509812a 0x5ae04a816a8c93 0x264228fc0950a3d 0x2543f84991812a) (w 0x22de04a88b68fe3 0x20ea454c0951151 0x254113483b812a 0x29be04a8a6e844f)) (q (w 0x1f3a3d7c0950f5d 0x25425347cf812a 0x202e04a880a894f 0x225a516c0951459) (w 0x1c0444f4095812a 0x14bc28047018ab6 0x11c42378873074e 0x23cc06848978f0e))) (q (q (w 0x23ce1e3878712ae 0x95c3ba81f30959 0x9941e781db112a 0x18b43018335081e) (w 0x17e42f885f30bc2 0x24740ed43358f2e 0xcd44d3806b00ea 0x79c16f86a901ca)) (q (w 0xb4415a88830652 0x13e426e82ff0a66 0x1ccc1ad84bd08ee 0x1e1c3b3854b0a9e) (w 0x1b0c0ca88510772 0x9640ed41e78f22 0xca60358075056b 0xf1c3ef852503cd))))) (q (q (q (q (w 0x10641e5868b0786 0x225c479878701a2 0x79c2ad879e83cf 0xcd6303840c83cf) (w 0x11de52e85df0d99 0x1022256c55b0ed1 0x137651187930ca6 0x1e4a27cc55b0e69)) (q (w 0x156c3c545df8ab6 0x1e2e2ad8a788ca7 0x18861ad8621076d 0x1e6244bc55b0dc5) (w 0xd6c20748f38ab6 0x96401281d2923b 0x24e0e98092804b 0x96232ec65d0a65))) (q (q (w 0x1d8a0f4c25703d2 0x1d6a053c383014e 0x19fa53cc76f134e 0x1cc0ba4a7794ee) (w 0x13d4116849a95a7 0x15842384ad589ee 0x1d1c496879e95af 0x1e7c18a86c295b3)) (q (w 0x2b7608d817295b7 0x17961f780bb0bc9 0x11c00c81d912f5 0x5cc126824b0166) (w 0xaac2cc85bb02ea 0x126e0f1849a8033 0x178419e80190675 0x5f409a85ec8033)))) (q (q (q (w 0xcda453c8a711d6 0x15a40d482d30602 0x6fc0e281f503f6 0x17842dd824d0496) (w 0x3d454785ec92f7 0x3cc2f64adf81e6 0x20c0bb4ae181ea 0x43c1d080ae82ef)) (q (w 0x2b8e25c8796815f 0x2b96236881b021d 0x196a4a7c14b129d 0x1a2a573c5430aee) (w 0x1b0c20f8195157a 0x2ba63c384590fbe 0xec4575c37b0ced 0x19241ad85f70f2e))) (q (q (w 0x11e43b387910f6e 0x1e7c2ad87cb0772 0x26ac3cd827315d2 0x1e1c0ca86c312ae) (w 0x2b7c4534aed8d16 0x196c4c4894a914f 0x18343a387970aee 0x45c02c814b0eea)) (q (w 0x10e406989df00b6 0x229c36183150ab6 0x16e574879f15da 0x99c2ab897b0e65) (w 0x51c035871d0e8e 0x6040be8a290162 0x1e1402d8ae10bda 0x23ac2ad87030eae)))))) (q (q (q (q (q (w 0x16e574879f15da 0x624306ca9f0d85 0x2bb43c3805b0dc2 0xf2c210847080b7) (w 0x16e576805b0f36 0x229e19b85770bb5 0x16d202dc05b13ed 0x1a2c3c3845313f2)) (q (w 0x1aa40c986c3032e 0x235c3c3861b00b6 0x64c36181970d16 0xbc202dc05b0d52) (w 0xc54534445383fa 0x54406389d49297 0x18fc42c800a9313 0x17bc1d949df8422))) (q (q (w 0xf6444745ef90d6 0x2ba61dc83b095bf 0x1cc2576c3d90859 0xf0c2da4aef90be) (w 0x2bc64d9865310e6 0x137423984b30f31 0xf643c98479092a 0x21b41d38ac70a02)) (q (w 0x12b420e841103ce 0x26cc32988730786 0x194c402887290db 0x1342402c86d1366) (w 0x12bc11180431112 0x181c31689010952 0xf74312861f0bee 0x125426e848d0c42)))) (q (q (q (w 0x79c3cc84730a02 0x1c1c1c9841109d2 0x288c3c9837b0eb2 0x21cc1e18805073e) (w 0x137625689b30ca6 0x228c3a485dd0509 0x13741c58ac71122 0xe7c38c879308f2)) (q (w 0x79c578880506f6 0xf0c256841d0822 0x156c4d9865310e6 0x13762ad8748850b) (w 0x184c2ba885d09f1 0x204c36288a30732 0x79c56383d90ab6 0x11c21ccc4dd1366))) (q (q (w 0x5f444b44dd850a 0x103c08b80dd01de 0x17cc30786030852 0x269c1ec84f90be2) (w 0x21d42ef8ac706b6 0x12b40f386530872 0x13e64d983c70772 0x1ac26e828508da)) (q (w 0x96410983988be7 0x13f427c878b03b6 0x255c43a84791182 0xf0c1e584ad0872) (w 0x194c4d984dd078e 0xe66142846d0be6 0x1e00580071455 0xf1c142887508d9))))) (q (q (q (q (w 0x2e4d984dd0ca6 0x183c213843908d9 0xf641c189dd0be2 0x26cc0f3800b158e) (w 0x13741dc84ad050a 0x177a005c39911e6 0x2e256800b06b6 0x1dca142c55d0f35)) (q (w 0xe662ae876507b2 0x1d12012c02504ad 0xb7429944ad852a 0x13e612e81da89bb) (w 0x1d122efc55d10f9 0x157436045f38aba 0x187e2ae87728c27 0x1a9a310c55d0dbd))) (q (q (w 0x15743b246258aba 0x10a41cc82848ca7 0x13422c8c5910c1e 0x1fb400546c58c62) (w 0x2314234c4691266 0x1d66223891e8e33 0x1dec21388030cc9 0x1db421c838307b2)) (q (w 0x21cc3f6875f0efe 0x1c64208800b0eb2 0x115449c466583ce 0x1996234800b0cca) (w 0x121c29887df10a1 0x11a400586650f8a 0x15142804469883a 0x15162ae878e8a63)))) (q (q (q (w 0x88c00a80b91329 0x10422e84af05d2 0x11cc1ad88850926 0x17d43aa878f136a) (w 0x1914302862f0c46 0x102c300860f085a 0x10442ae838307b2 0x11a43298285047e)) (q (w 0x1fcc47d889085d3 0x37407186210a8a 0x194c208828505d2 0xe0c23484210c4a) (w 0xba64fc846e81c7 0x1a2403a87f30509 0x76c2a2855d05d2 0x194c208838301c6))) (q (q (w 0x10642ef845506a2 0x38e0058469083a 0x177c22a839f1269 0x11a40058419083a) (w 0x10642ef8455122a 0x11a4071861f083a 0x136449a40e38016 0x177c22a855d0f2a)) (q (w 0x38c005841d0832 0x116423640e388d2 0x1176071846c85d3 0x76a234cabd126d) (w 0x17cc03587950f62 0x269c4ee81bd038e 0x17342fa82cd1492 0x39420786090c0a)))))))) (q (q (q (q (q (q (q (w 0xd6c2ae873105ae 0xa1432983d90a8a 0xed445984288bbf 0x181430085f50c1e) (w 0xadc40d817c8be7 0x394353810f0226 0xe642f9840f01ba 0x1f7c21c8373050a)) (q (w 0x194c22e84470c3e 0x157400580e30f06 0x1f2c2ef86248be7 0x111c30f87df0be6) (w 0x1574005878308ba 0x36606c810e8bbf 0x177c2f9c35b0a89 0x177e2ae86530e62))) (q (q (w 0xb34209829701a9 0x160c2e6802b0596 0x200420783850c12 0xa1416b80e50732) (w 0x1d5437f87310a8a 0x187c1b284390f02 0x194c22c8613088e 0x38c2348689077a)) (q (w 0x177c1dc87cb0c4a 0x1e0c005845d0fbe 0xae32985f30aba 0x221c0c4859115dd) (w 0x10e4329802b0c42 0x184c223861f0aba 0xae005845d08b2 0x282206ac7d3126d)))) (q (q (q (w 0x149429580d10a62 0x2c3af80d4850b 0x79c1ec802b01c6 0x38c06a41e78056) (w 0x1db21ccc02b0016 0x2c1cc87ed088e 0x8dc28141e783ce 0xef6020855e8733)) (q (w 0x38c015848901a9 0x1494406445d8016 0x152c2458a088a63 0x122c14245318a62) (w 0xa1600580e30056 0x1bcc52f865f149d 0xe641dc81eb0fee 0x153428085030fc2))) (q (q (w 0x1154142853304f6 0x11e42988439088e 0xac0f380e30016 0x121c46440e388ba) (w 0x1174071852b093e 0x244a005c00b0056 0x1fc4390402b8aee 0x153a071c7bf0e82)) (q (w 0xf6420741e78896 0x9ee2698a0083d7 0xa16259839b1181 0x19821ccc2131599) (w 0x181c207439b85fe 0x1176133802a8897 0x22aa053c0a70765 0x4a40924531931e))))) (q (q (q (q (w 0x183c21f843b085a 0x22ac382835d06ae 0x13c2092c3830cae 0x12ba094c48308fa) (w 0x4921abc19b033e 0xf6432b8129067e 0xe0c455862d06ae 0x65453d86d2824b)) (q (w 0x2c33041298312 0x17ba094c12906af 0x25d43b1443b8706 0x16541bd83830ae2) (w 0x2c0c78173100e 0x19a221fc3c10076 0x152e1d985458bea 0xa1c06b858386f6))) (q (q (w 0x2c10986af10b2 0x51c0a587cd0122 0x56c21540d78076 0x1604307833b013e) (w 0xecc2fc85f10bc2 0x2c06b87630706 0x1d941e08097022e 0xec09c86b70ffe)) (q (w 0x25c21f86d2812f 0x76c4b281170eca 0x15942d382070496 0xbfc155822b03c2) (w 0xcec19e809f0142 0x1d742f085bb0b02 0x13a4171800b0dda 0x1d8c1c2803b0782)))) (q (q (q (w 0x252c26740978706 0x16742bd863300ca 0x8bc19e82ab0352 0xcf42bf81e3013e) (w 0x16e43d385db0676 0x12f43fe870f142a 0x25c32089a909ea 0xf0400586ed0eba)) (q (w 0xe141be837b0076 0x253a032c3830ec6 0x5f407a87cd1216 0x1a6c09c87fb14fa) (w 0x6540cb86d30d6e 0xe0c3b18065031e 0xf042a540658076 0x17a455583b2812f))) (q (q (w 0x1c043db86d30bee 0x994330409f8706 0x13341be83b28143 0x9ac4a885430652) (w 0x178432d825f04de 0x155c2bb86610bee 0x2840ed82130f6e 0x65418a809f0ec6)) (q (w 0x13a421c83b90dda 0x239c2ab409f8eb6 0x1da4005809e8143 0x21d44ab86b70fbe) (w 0x27e1e5867f0ebe 0x35e3698a7702e5 0x1fec4758a5b0f99 0x1a6c01d81890da6)))))) (q (q (q (q (q (w 0x21cc54e415b8326 0x1adc3af81e191ae 0x21dc334415b82b6 0x5f409c803a8457) (w 0x63c369422f81ea 0x8be0ad867f045e 0x19fc11781950d6d 0x56c33f864302b6)) (q (w 0x26ac4ab8a66845f 0x29c4080804c84df 0x1960328096809b 0x13423684490eb6) (w 0x1c3c132826f0eca 0x1ffc0be87cd00d6 0x1b4c09e87fb12d6 0x6540c7869b0d6e))) (q (q (w 0x8bc005803b032e 0x1363af815b0cfe 0x1d42ac826900c9 0xba422487690eb6) (w 0x19fc0bd870f08da 0x1d7c1378765153e 0xe9447b803a80cb 0x1941ed8a7108de)) (q (w 0x1eda032c1570ebe 0x4f62b980978016 0x1e423a415b82e2 0x8be3af8a9e82f7) (w 0x362052c0a51209 0x1a6a06cc34b06de 0x20c0b94269845e 0xca63178668850f)))) (q (q (q (w 0x12fc2ac8577115d 0x23ac2cb817e86df 0x3743f5437d939a 0x1341be81810d36) (w 0x2c13383251512 0x1c940e3803b00d6 0x99c3f8437d8e1e 0xdf438787250016)) (q (w 0xb5c134437d8ec2 0x1343d1802b0d6e 0x33415042698e4a 0x9dc33a87de870b) (w 0x19fc03a87f0887f 0xa9c05a8566899b 0x173419c82c9059a 0x155c138826d0bc2))) (q (q (w 0x2c2bb44cf8056 0x139e23c84e68a97 0x6bc49882370049 0x13a410984e7036a) (w 0x2632273c03b06fa 0x159e299876110c2 0x13d435b83b90b69 0x146429f832d062a)) (q (w 0x12fc33386550ace 0x2c3af84e70ec6 0x152c32d863905a2 0xb5c34d84210ed2) (w 0x56405144e78e4a 0x238c24b83d5005e 0x6a43b084390af2 0x12f411682ff0aa2))))) (q (q (q (q (w 0x289c13984f50cc2 0x183c33485f50782 0x111c431402f9156 0xbc1e0875b09ea) (w 0x9cc02686ed0eba 0x19fc139833b05fe 0x1d7c02686b7087e 0x15f42ed82d305aa)) (q (w 0x1d9c2a584e70c72 0x2c39282d70d36 0x1a6c273842105d2 0x15ba017c72505ae) (w 0x9c418d8667054e 0x176c19c833d044a 0x1bb43ae81570aee 0x28e29a82e3009a))) (q (q (w 0x53c369817b02e5 0x45c026874b0dda 0x25bc287842c82af 0x7cc0ab875b0706) (w 0xa2417c82f7022e 0x183c2b982c9059a 0x22ac3db87d70c5e 0x1d8c2b286670cd2)) (q (w 0xbfc112830d04e2 0x176c19c833d0732 0x1adc02686ed0eba 0x2c3b3802f0146) (w 0x15dc01d872506fa 0x26b423b40a38016 0x19fc166822f01ba 0x226413985cd0d6e)))) (q (q (q (w 0x15dc2ed802b0aae 0x2c01780a30ed2 0xbe01d8725009a 0x1d7c21f8a371571) (w 0x1a6c33f80a3845e 0xce419d82d704e6 0x13a4392804d05fe 0x2c32d85db094a)) (q (w 0x27a410e859e82af 0x144c29185190c9a 0x149c4f441598a6a 0x2340bc417b836a) (w 0x1eec06e84770272 0x4ca116c31b054e 0x5405c89550082 0x11dc0ba82cb0f72))) (q (q (w 0x6a454285890da6 0xce444c830f0d6e 0x1bb43ae869b05ae 0xb8c392804d0e96) (w 0x15cc017837d0076 0x2c2ab85cd0f6e 0x28da05cc26d04e2 0x13a41178ab90ebe)) (q (w 0x1a6c05c88ce8267 0x2c392804d0266 0x1da432d85db094a 0x19fc1398a748173) (w 0x56205cc7690172 0xb4c160876710c2 0x1d7413987d9067a 0x13a4392804d0dda))))))) (q (q (q (q (q (q (w 0x191c2ed84a5005e 0x2e40ab800b0cce 0xb5c051869a8267 0x10fa051c4e90e4a) (w 0x23412d41598ebe 0x8be01781bd06fa 0x1b4c23b87a50d61 0x97c01d8725045e)) (q (w 0x1ada117c1590d36 0x9b40ac822f045a 0x28c015833904e2 0x2e429a81330cfe) (w 0x155c2b985cd02ae 0x134376875d0f6e 0xdf401d82e30e4a 0x196c2ed84a50016))) (q (q (w 0x1ada051c00b0aee 0x24c417f83230252 0x95c12f87b1125e 0xbc0de803b0426) (w 0x2e61be80a30ec6 0x95c27484791481 0x28c3b181bd0426 0x4a601d837d005e)) (q (w 0x15244b2842f13d9 0x84c25a84bb147e 0xdf409480b908f2 0x1d8c01781bd0076) (w 0x84c426402f8146 0x280c01f85028147 0x7cc10484ab097a 0x2e61ed8532807f)))) (q (q (q (w 0x136c2a381298d36 0x2b344e8850305ae 0xfc4e3802503d2 0xec3af8725009a) (w 0x19a431785770bb6 0xfe01787650016 0xb5c26d84fb0251 0xcf42938a0305a2)) (q (w 0x176c01f825f1536 0xec3b084730aee 0x1d8c3af8725009a 0x28c01787650016) (w 0xbc3b2803b0ece 0x140c53f882c807f 0x228427d865c8147 0x2a6c3af84b5139e))) (q (q (w 0x4ce16082348253 0xb5446885130c52 0xac33086230c8e 0x1d8c23986690cce) (w 0x1d8402686ed0eba 0x55c109812882af 0x160a0abc76504be 0x141c03584bb0772)) (q (w 0x940f482591372 0x6a20acc02f0eca 0x70c2638297127a 0x123c2558513003a) (w 0x18bc323848d0546 0x199c24a87f70c46 0x26e4239851f0cd2 0x84c1048763105a))))) (q (q (q (q (w 0x2c0ab815903e6 0x1c943a586ed0eba 0xbc3b2803b0ece 0x763b0803f0ed2) (w 0x13142b683590bd5 0x123c25581c3098e 0x1254311862f091a 0x1d8c41684730cd2)) (q (w 0x5640f982130412 0x1d2c376875d0076 0x1d8401787650e4a 0x1da4005851b0a3a) (w 0x18bc29c84aa82af 0x1d8c23986690cc2 0x1d8402681f30426 0x12a451c84aa82b3))) (q (q (w 0x198431782d50a72 0x1d8c23986690056 0x55c12f81590252 0x1d8400e851d0016) (w 0x1343ae803f0ed2 0x1d9401d82e30e4a 0x11e411f8767005e 0x153429387f6803b)) (q (w 0xc7c017876509a6 0x35a01fc03b0fee 0xf2c3b240d7822e 0x23b406b4129805e) (w 0x1d8206bc04d086a 0x1d8c25d81f30b6e 0x27c06b875b0706 0xdec33f8075078e)))) (q (q (q (w 0x4a433f80750766 0x155c3db85990bee 0xbc3b287250076 0xee423c801d0e1e) (w 0x83c0f6803e813f 0xec42685d50f8a 0xfe23c802f0eca 0xa206bc3250495)) (q (w 0xb5c06e869b0062 0xa5c3e682c9059e 0x98433f87170162 0x1ec040807504c6) (w 0xa8c124848f00d6 0x71c2db836303a2 0x12843b0849f0fee 0xbc3b28725092a))) (q (q (w 0x155c2e685bb0ece 0x7438786690c46 0x35e13480d68053 0x83c014850704be) (w 0x1d9401d81f3042a 0x16ec01f8769005e 0x27c00e870f0aae 0x7406b870e8253)) (q (w 0x212c02880ac81af 0x994283867f0052 0xfc3b480d704be 0x7438785570b76) (w 0xbc3b289b1013e 0xa623c81290976 0x150c285832d0591 0xecc1a38397115a)))))) (q (q (q (q (q (w 0x15dc32d824312b6 0x1edc2fb85570b9a 0x14413484cc80a3 0x124424783eb06b2) (w 0x1fdc0e383550546 0x12542508761093e 0x1c943a586ed0eba 0x1d9c01787650ebe)) (q (w 0x7438786690c46 0x19436940518ed2 0xb5c03a869b0032 0x1e8c015867f0d6e) (w 0x196283825f04d2 0x1bb43ae802900a2 0x1da4392804d0e96 0x743878557007e))) (q (q (w 0xbc3b289b1013e 0x12f425d837b1346 0xa623c8129096a 0x280c1d384fb0171) (w 0x1d8201fc92f0a4e 0x5a433f80750fe2 0xb4416b869b007e 0x1d7c026825f0056)) (q (w 0x26143b040518eca 0x14428380ad892a 0xbc3b287250076 0x188c3b1809f0ece) (w 0x7438780290cd2 0x1d9c056872480a3 0x7433486230e1e 0x155c028876900ca)))) (q (q (q (w 0x1bb43ae80290ec6 0x1d94392804d0e96 0x27c00e870f005e 0xe0c115401d8016) (w 0xbe1b980d88053 0xeca028c00b0aad 0x1ce4051406586f6 0x28e1ec86f8813f)) (q (w 0x1b82056c7270e5e 0x28e36a86dd0146 0x20d205cc4fd08dd 0xbbc021801303f2) (w 0x1edc2b987b902e6 0x196206bc8ab0fb6 0xeec2f540d98a8a 0x16441f4129877e))) (q (q (w 0x3fc374817f0302 0xc143e1833a80b3 0x3fe08b86b30e42 0x12f43db89c31529) (w 0xbcc39787270052 0x64c07f87b1029e 0x1a5c0bf81170016 0x7cc4fd825f01ea)) (q (w 0x1acc02c802704ba 0x3fe139866080b3 0xd5a02cc0590301 0x5660ca8157860a) (w 0x1cc420880d50e69 0x1ccc541866b0a1a 0x196c2ba872b0e4a 0x15dc2ab85f70bd2))))) (q (q (q (q (w 0x2c393872d0f6e 0x1acc0a381490e42 0x24404786e900d6 0x5a602c808d0cf2) (w 0x70e1ad83350f6d 0x29820e8c607012d 0x1cd41da87310bea 0x111c43a83b9078e)) (q (w 0xf6423684710e4e 0x744206840f0822 0x74399872d06b6 0x1ac395817d01ba) (w 0x1c9a02cc16900b2 0x1cac439416992de 0x8b613989168457 0x65c1158ab50e62))) (q (q (w 0x116439a84570e56 0x286434b8a8d0cf2 0x8ae02c85a502fa 0x1a423783a502c9) (w 0x24437480bd0456 0x5fc2d28a8d02fa 0x1cb20b2c72100b2 0x8ae1ec840f06b6)) (q (w 0x8aa117c00b0ccd 0x37400e873303a2 0x4ec04887270302 0x59602c81651286) (w 0x199c39986030455 0x2c06e8727003a 0x59409c817d1426 0x70a02cc72b00b2)))) (q (q (q (w 0xc1c57341658016 0x8ae0c486fc8387 0x1afa12bc00b1155 0x12ba12cc7990882) (w 0x62435f42698652 0xc96005802a85df 0x1ccc370805b08c9 0x253c10a890c8653)) (q (w 0xbc614a82f0868f 0x1eda124c2670491 0x12a43a943598ab2 0xf8a1b1c341068a) (w 0xdf6206840f07da 0x70c29f83f50a41 0xeee2bb865b060e 0xb5418183af02e5))) (q (q (w 0x19842cc80ed05a6 0x2c2ab88230056 0xbb41808564875f 0x1f9a1dfc16d08ea) (w 0xefc3dc87bb0526 0x2c2ab8575005a 0xb5403c807f005b 0xcec19e83af0606)) (q (w 0xebe00585770bb6 0x7b62ea81ed0f89 0x21ba1dfc45908dd 0xdde086811106ee) (w 0x12ca10ac2151389 0x163c46643d5871e 0xe842b0445784e6 0x127e13c86c88923)))))))))) (q (q (w 0x186a262c26710d5 0x7aa266c95711ae 0xc8426f41eb86b6 0x99c36f44db88aa) (w 0x1dd4030877089bf 0xcd619a809680c3 0x18628a83d900c1 0x1b6a273c60714dd)) (w 0x4fb8106 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412526041763293757582),(5,129),(6,1026919682631073939),(7,810742502202146832),(12,71947061667895795938931637699494535182),(14,86),(18,96768768688296),(20,576520133112717354),(21,70372502667296),(22,1115127104275570395223909618900013957127421958),(23,63173790476715710720688274),(28,114910240563337),(29,1523798),(31,626470506071591772415824634009),(38,704545),(40,432),(44,11745353782),(45,933921),(46,15906463915),(47,16616688715103144019930474951534026758),(48,916146359274931756155043242034),(49,1032474637155697984122497769489),(50,183632065593358),(52,66498447057536491931697290),(67,842269899086766219),(73,6494042136250133119110),(74,4722776342873476685846),(75,428),(79,76171219020335034714685615),(80,70372771168288),(81,104580717454763505706319898),(82,564566249851293671611146838159),(83,1504330924509757454),(86,104580717454739866206519322),(87,4624936612328326437093035213947016),(92,132507057750193),(95,87421241958547),(100,103366643761299),(101,120960977551507),(104,132506453704913),(105,87421510361227),(106,139104396017880),(107,11693206324639258850398830625206598190873434079250),(108,4722848424660730306640),(113,91282533294870901417173006),(116,12618090908207934595091),(126,1769677),(127,576522878737186833),(146,38690238431659348105814047),(148,15053052125886106181698),(150,122407096840672632358789126),(153,7302553856236453104770742550421544),(158,287),(160,792357796324418884868403224608),(171,32438814507037),(172,32438814482449),(173,17594266632214),(175,132506453614768),(178,56630755123222),(179,117110606110860),(180,13356424552914931335210),(181,563012079788089376),(183,16175005841),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288055334031802390),(189,1139542662825083061),(200,711654513233231905),(208,8412526042313250930856),(209,94018043199622),(210,98416089710726),(211,9298240006262598221958),(212,14905419600110310195234),(213,95117554827398),(214,99515601338502),(221,194620672491619),(224,2089335797133173826439968242941962),(225,576529479028670523),(230,10847144907794660253702),(232,343),(233,11275657350),(237,1425454),(240,15302107281),(243,9335151504965135564988),(244,128104917229738),(245,12618090917005437362198),(246,1139543212648169641),(247,900821639964467334),(248,139102986313901),(257,10994520702001000833034),(258,2150183021712667094620374800023562),(259,10994736881380184383498),(261,792729753295634571),(266,1058449279075737739),(267,76473450479738993033724076),(268,1053937981860438154),(269,70729023428980979902242951),(275,4722884429816101527578),(277,11806492700365767827485),(278,563012079787966481),(279,420),(281,76473450479738993235148974),(282,108816532138533191453835302),(285,96218677100583),(286,76171182140359338062487722),(292,1360149213027319846),(299,416),(300,9298212941231439978587),(308,576519582752784426),(311,132506453254297),(315,125359090770065),(317,9335137998015148130492),(320,111829881547431942942285874),(321,8633913992795529773222),(322,1062978719844090065),(323,1288055334098952218),(325,11585118260682304167978),(329,117570471193471488694116358),(332,1378133375638200343),(333,282270278373146871828672757766),(335,12483723443),(336,12081062034),(342,1819518574713471015),(344,139102986346675),(345,13355960682153648021546),(346,96768432914478),(350,1139543212648267957),(372,16980312221),(375,1053928081825472543),(376,4722884429266077171738),(388,8043496572600890507354),(395,1026941676018147540),(396,15302615257),(397,2515266397298923014271456770277404),(402,3758489632),(403,9335137990317962666160),(404,1288116362497679374),(410,48384350666774),(419,8670811975195317911691),(427,4026925088),(428,28723617905),(433,199027308986435),(439,563013732679901244),(442,9335137998015148269772),(443,68916926097749931902288020),(444,16443138194),(446,846853145309220564801958363154),(448,145657470238016244339653328211612732047366),(450,14161445043),(452,1026919682966642856),(453,15772377293),(455,121510666264714),(456,128656887865482),(460,96722736381154323641860128),(461,103912439152672),(464,125359158403281),(465,307042983687456028022492430370),(471,247607957310063221429000994847),(472,183623811153990),(473,183623811153934),(474,183623811121166),(475,183623408467982),(477,112434824153656015725223988),(478,117570471080877648846643206),(479,16980246685),(482,125358889902225),(486,131955691233424),(488,247615514129579596624601300998),(490,8707921672962987212938),(493,125358889861273),(496,12470404365078758055954),(497,12470512453668838203410),(508,1053962719663898762),(516,1540279456911474758),(517,1540279456911474710),(518,1540279456911376406),(519,1540278906820018198),(530,13429788193594314154028),(531,1558296054712647754),(532,1558296054712647706),(533,1558296054712582170),(534,1558295504352788506),(541,37783101309053013345042446),(543,139103522988177),(549,1932092074401251350),(550,128657558593683),(553,4722848400468722704410),(555,38689795462062363858124817),(558,576522878468874272),(559,465561775529117575924051373723523234676770),(560,103366643605651),(561,15772459210),(562,10551929453568162258958),(563,576486592974413846),(564,139103523504273),(570,117570471175457090184601610),(571,10604445719),(572,227),(584,1085492869354692784),(589,31738066224965565326655522),(590,1621357445551554600),(591,72846193157825370428661928),(593,131957033337000),(595,8458081755156015649691427482067026),(598,8855274888140710928435),(600,837719562094108699),(603,71032804635589902595661994),(610,13577366650333239574575),(614,125357748625553),(615,21269960407058144420950095176262762528),(616,13429788193594314162220),(619,72846451538343741617324062),(621,139101979762861),(622,1099005866924220569),(623,1080950775276232734),(624,1135039063399416012),(625,1080994218401956012),(626,1135037413930541228),(627,15828288263189386944534),(632,576524531696156754),(636,93469629595694),(637,86868264083471),(644,4722848401019082522671),(648,13651113095330339184727),(655,4722884455657577725994),(657,112443752373284640605503538),(664,576524531696025650),(670,129207784521837),(674,2744448),(677,413),(682,132506453639369),(683,3539072),(687,14351864145614343323654),(689,1825580289944514897476308764278790),(690,14315123789751604543522),(692,14942159955973048975366),(693,15089733908562725388294),(694,15089887040847405711394),(696,3481969),(697,3514655),(698,3547451),(699,3383424),(706,1049437680767467574),(710,16175104220),(716,3547423),(717,2271877479334687806636249575604240),(719,14794739135668052885538),(720,3187043),(721,10884029392041627942946),(722,96217939001483),(723,3186987),(725,14647165200672710262850),(728,129207783759947),(729,15302525132),(730,15302525085),(731,4722830383870988599310),(733,3547439),(734,9335115476168116633800),(737,10551929453568162258961),(738,123323641973908741550309414),(739,503638508409663170661393010583121042931746),(740,10671538203),(741,122406174417886809864421391),(742,3547447),(743,59485224696296469153607600217912557602),(744,576493741612089370),(745,11142099159290017587238),(747,13208332681419566800943),(748,711649014735487006),(750,16175038609),(752,3547457),(753,3318099),(754,16617236416925606785221221818539524102),(755,80273610948710),(756,3514715),(757,15052993570294320398402),(758,80273610948722),(762,3481935),(763,3514703),(765,16979828889),(766,1080944184179867760),(769,3449175),(771,3514711),(774,1026904837411717148),(775,3416411),(776,11437373169657520209951),(778,6899798441129537486876),(779,1053922586415644778),(780,1441220604195176496),(782,15302623377),(785,3481959),(789,16980410513),(790,3416427),(791,3481963),(795,10551929453568162258970),(797,37783101309053563100954672),(798,777497073694557694128294322202),(799,842269349196808334),(802,3416435),(803,3449203),(804,563012083009585200),(807,289712427452832603640900894772),(810,3449191),(816,70372771102752),(817,119852807610407),(819,3440768),(820,3473536),(821,4722884453457749278807),(822,132506453778589),(826,13490135185),(827,9298240006267967611082),(842,684627416971264024),(866,14315231909132372639788),(868,1026919683100868776),(869,1139543208419901470),(882,120407194837142),(884,80273610948662),(887,842260551895662682),(888,539769061058762446553242501160),(894,11806492700365767835677),(898,576519582350270546),(900,1135006073687965820),(904,8670987639222433071242),(905,15089945614031377539106),(906,72846340947973834312122568),(909,16980336848),(911,16980336856),(934,9298244509318241558704),(976,289712427268365146958739079202),(977,68722698223645),(980,4722884455657577693222),(981,86441553801713007995387935),(982,9298001285247925452954),(983,86441406101644783734988825),(984,1058448728514674830),(985,11142297321521979711530),(986,1441214006924009504),(987,3506304),(988,576478346570055702),(989,576491542320398358),(990,1080949679992578107),(992,8633918497494601515146),(995,125359091310746),(996,1139543212648317130),(997,13960290457),(999,22951780374),(1000,134155989352601),(1001,16175005897),(1002,990912328639144093),(1003,3449143),(1005,3416379),(1006,1049464069583937707),(1007,139103523545288),(1008,9335137998015014060236),(1009,3481903),(1010,85772108693537),(1012,1825580289944514910987658006249487),(1014,16980418780),(1015,2028466291749552949036331521163270),(1016,4722830383871055749134),(1018,3416445),(1020,87421510426771),(1021,102815008759955),(1028,1139544862318485692),(1029,576491541783379985),(1031,981847947531182163),(1032,119853613244499),(1033,138548934582331),(1034,102265051201597),(1035,102265051299901),(1036,247615514129584100224161562642),(1038,8633787858466026315806),(1039,13208337187767973240879),(1040,1914089222441812010),(1041,576478346570022926),(1042,83572547854352),(1043,11806492698715896414225),(1044,1670866251771428886),(1045,1062963873080819824),(1046,9298244509318241452204),(1047,86865042857999),(1048,711652309847171095),(1049,837755302798901281),(1051,2170465435547780508135207559380998),(1052,4722636724688629530641),(1053,62126433886240),(1054,96768768655375),(1056,990912328639144095),(1057,1802441),(1058,13208332681418425950255),(1059,129207784136843),(1060,129207784259693),(1062,1139543212648317098),(1063,139104597278781),(1065,13651108582383788974135),(1066,98416425255046),(1067,990912328639144083),(1069,247615514018863101733507317766),(1070,11585073225236054728730),(1071,86441553801710807428620317),(1074,1026919682631098536),(1075,131951059410991),(1076,14020088508102268911676),(1080,1103507267595632840),(1081,15302598860),(1082,125359158419656),(1084,1914056233065988110),(1085,13208332681419164295238),(1087,15369699480),(1088,134155989614649),(1089,98967590600818),(1091,8855419025868774957083),(1093,120410617782426),(1094,14765629585),(1095,576511335945879578),(1097,10671472667),(1098,1053963273782313164),(1100,1441220603993653277),(1101,986391685037965471),(1102,13356005721448725102666),(1103,12765709907790410276893),(1105,9298140883638609731611),(1106,981871590654828571),(1107,70372771168304),(1108,576478346570022929),(1109,3408000),(1112,247605539200129040543652315146),(1114,10671570967),(1115,576493741612023834),(1116,9335151511563212128465),(1117,12618090910408166268950),(1118,15906570445),(1119,132506453770452),(1120,1062978719844090060),(1121,12618090910408166268998),(1122,1745104),(1123,98416962257043),(1125,76473561182725833286451372),(1126,1288047087694594065),(1129,2028456387322249135360833805762570),(1130,66498742214450520209424524),(1131,13758603409),(1132,12507189738243388162054),(1133,1657395039200706577),(1134,981886983818403975),(1135,10671538191),(1136,145657470096019569166547312004427082432546),(1138,11437373169657520111641),(1140,131955691249808),(1143,119852807479319),(1144,125359024185546),(1146,995412625906122888),(1148,1062978719844114637),(1150,16616688715104353277841031299877453839),(1151,1139543212648112304),(1153,8043618171438351753274),(1155,1085496717980950733),(1156,13318999609771288756258),(1159,102815746965650),(1160,1058449279075721355),(1162,120960977633482),(1163,68723436552224),(1164,76171182131347189529133243),(1165,810742502202245148),(1166,1540287703248683030),(1167,1053963273782329548),(1168,65289816507438526236926088),(1169,16980410576),(1170,1441249196128043040),(1171,10671570959),(1172,1139544862318362829),(1173,11806492736649853075488),(1174,1441220604195110944),(1175,139102986395829),(1176,103366643843242),(1178,139104060408025),(1181,65288783417697960520188038),(1183,693632411564777501),(1184,2150183023526277184971203076702218),(1186,648596970684858415),(1187,1058448728716075162),(1188,94018647244934),(1189,96718788498665282604367901),(1190,1558304301117038618),(1192,14020966716625668972576),(1193,14315123789751940145186),(1194,122407096840658888262115334),(1195,125359158263965),(1196,11806492700365566509081),(1197,14905419600110645796898),(1198,851283146058317978),(1199,102816485294234),(1200,98967590600758),(1201,1085463728873529489),(1202,1058449279075868826),(1203,1139540462795194525),(1204,1085463728604979342),(1205,102815008792718),(1206,66196437098682903925309578),(1208,842260551895662646),(1209,1058470171877130378),(1211,104581381609640741120475162),(1212,1950085030084952078),(1213,589390329183402363656569190938310137233422),(1214,102816082509963),(1215,788210208669253766),(1216,111829881506892948957519927),(1217,792729753094307879),(1218,108203104088588605979025455),(1219,111829918476942290041921591),(1220,8634062617628936134794),(1221,11031603344631304355874),(1224,576487143736950822),(1225,11437499272096421175334),(1226,163425616307353245215308726278),(1227,8855148803289835233310),(1228,986404327542382734),(1229,8855491099955487432747),(1230,10201784459),(1231,14832787602),(1232,132506990543049),(1233,129207784546474),(1234,86871082655759),(1237,16174882969),(1238,102815008792726),(1239,8855274911783164182555),(1240,1085496717980573866),(1243,68723436568618),(1244,1135039612953428137),(1245,6862891436128740794384),(1246,54408008319308528850780190),(1247,96217938993287),(1248,120407194804371),(1252,86867257647134),(1253,810742502202261534),(1257,1139513522142945450),(1258,1053962723422060682),(1259,788217356300238983),(1260,131948912238663),(1261,9298140900131283918875),(1262,1504261105521393734),(1263,68915671611061580860604555),(1264,788217355763310608),(1265,103366643671179),(1266,1135026967362044060),(1267,63229100056630),(1268,9335151511563211866284),(1269,806231754809622662),(1270,8670987648018593210506),(1271,1058470170803527855),(1272,1135028616763613340),(1273,138553096478876),(1274,788223404620783751),(1275,1802393),(1276,125358554357905),(1277,96768768532615),(1278,132506453614745),(1279,8892141388778314014750),(1281,139104060137653),(1282,139104396017885),(1283,1085482419764977679),(1284,1085492869287575764),(1285,1080994218401956011),(1286,842269899086880907),(1287,6936818041062713122950),(1288,129758144315435),(1289,125359023693978),(1291,7969822201690302128264),(1292,716156463526002742),(1293,13208386729564038815782),(1294,96768767614991),(1295,119860794843274),(1296,16175112368),(1297,138546787311687),(1298,96217939026059),(1300,96217938968721),(1302,1540281106246066198),(1303,247606446115881703097323814922),(1304,139104060399804),(1305,1062978719843836079),(1306,79172488536145),(1309,1053963273580929162),(1310,1058449279075877039),(1312,9298240006267967250602),(1313,8855148809893817745441),(1314,8080516174183870578843),(1315,1612345298024849446),(1316,11437499272096421175318),(1317,1139513522210095258),(1318,810742502202212376),(1320,846779546028318867),(1321,125359023661201),(1322,86871888756769),(1323,96768767647783),(1324,83566574952471),(1326,10200801303),(1327,98967590600806),(1328,28455182449),(1329,11437373169657520111647),(1330,3367548648892260790728930442054176270729756678),(1331,132506453770393),(1332,11806492730052850343968),(1333,11806492700915456532505),(1334,11437247068317056942099),(1337,86871619977249),(1340,1504322128349626382),(1342,103366643671197),(1344,747805852612901954708832616486),(1345,12322934004626560786446),(1347,10847144907794660253719),(1349,87421711753363),(1350,96217939001489),(1351,87421711687819),(1352,981870487519322139),(1353,1134993977180651535),(1355,563012083009732650),(1356,6899847980176555196550),(1358,125358822367377),(1359,125354862911633),(1360,96217401974833),(1361,203417369329699),(1362,70730203939511060128219166),(1363,130306893635789),(1364,76171219020328988810018988),(1366,981870490875019297),(1367,981871590655082529),(1368,86871888822305),(1369,1080947483117223969),(1371,14020088508102268911645),(1373,8855279415932480438384),(1374,14497161361),(1375,13356005721448725102683),(1376,981863889644036125),(1377,11806492730052850417711),(1378,1134992876326101023),(1380,79167991635984),(1381,842269349062525062),(1383,131948911910951),(1384,132505647595536),(1385,1288047087694561297),(1386,500916914047718826033879856722011572469794),(1387,132505983910064),(1388,11807051216542442586144),(1389,138548935016509),(1390,10551803340134145040398),(1391,4722884447410435317786),(1392,716156463526002802),(1393,1062960574143283306),(1394,7969804172997873025160),(1396,183632468197446),(1397,9298240006267967610955),(1398,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a27ec3150ce1 0x1cc33c449b86d6 0x14560da89d28a1b 0x79a271ca0b09c6) (w 0x141a0f3c34b0a4a 0x1284283434b84fe 0x11b41fe83168a43 0xff62308182862f)) (q (w 0x862230c2671335 0x1852292c085011a 0x83c4d845398296 0x57e1a6815e841f) (w 0x24aa0c2c1850f5d 0x1574534453f8ab6 0x79e1a981e68a8f 0x252a2acc3a7154d))) (q (q (w 0x244c445618aba 0x124651084908acf 0x1382102c19b0409 0xd0c2f244e189c6) (w 0x15be0a589de89c7 0xcea1a3c009068d 0x156c0e145798016 0x156e047856e8387)) (q (w 0x119201fc2dd007d 0x275a16ec5630082 0x73c12a456381ea 0x3bc48e41cf8122) (w 0x10400a829a84ab 0x15be12f883c8537 0x22522bdc14f0f8d 0x22fc1e183f706ea)))) (q (q (q (w 0x29e21bac71b0fda 0x2a0c3b740a7814e 0x15fe3ad86810ee6 0x20422c0c5451505) (w 0x186298864500c2 0xa1428287dd0a01 0x1aca142c9a309aa 0xa143f044d5823a)) (q (w 0x1edc2b982868a03 0x1b7c1398672850f 0x162604186de8b07 0x204c35a83150e91) (w 0x127e13e849e8b1f 0x10de21a899f086d 0x164639680ef0db5 0x16560de81c709f1))) (q (q (w 0xfee1fd83a10e29 0x44a290c27d0a41 0xd6c2c840338066 0x1592204c40b0812) (w 0x7742a189510452 0x81219dc33b0672 0xbb41758047043e 0x16760a28a128b2f)) (q (w 0x1eea2dcc4030229 0x210c43845d581ba 0x19822efc45905d2 0x1fd412b45e58b06) (w 0x150c2d884268bdf 0x22ac552865b0c1e 0x10e436983d90aee 0x11e437088750daa))))) (q (q (q (q (w 0x255c35683150016 0x16c636c87df0dc6 0x17c636c81890d75 0x11c41b884ff0945) (w 0xbec3a144a3835e 0x2b8a2f9c1170242 0x95a2fcc37b0706 0x17e421586018c1e)) (q (w 0x1dd421c82310242 0x7c422c86c3088e 0x6d4498442b8472 0x8dc118842b0e8e) (w 0xa5441489868857 0x1a3c35c86b301ca 0x17e634786b305ae 0x64c23889f90cdd))) (q (q (w 0x17e418281590cc2 0x116417085330a32 0x566005844708a2 0x2484238837306a9) (w 0xb8416888a685c3 0x11640db81b504be 0xc140f8845508a2 0x7c425181590016)) (q (w 0x97c0da81af036e 0xf6414a853082b3 0x11640ac86b90d66 0x153428c81f1088e) (w 0x10ac00582370472 0xe0c25c85f282b3 0x183c214842706f6 0x145435a42e19156)))) (q (q (q (w 0xf6421c82e08853 0x7c422c82390852 0x8e600582370462 0x56411c85150e75) (w 0x7c422382310856 0x564498803a82b3 0x56611b8231036a 0xeca0f8c3050d7d)) (q (w 0xadc08742378706 0x1aec3ef42398226 0x233433c42b788b2 0x1ee43db80ef0ae6) (w 0x10a616b869c85c3 0x19e2215c18f08ad 0x12c43934457831e 0x12c600585e48947))) (q (q (w 0x179636f81890d81 0x1dcc3ca82810f1d 0x13d22f9c7650f36 0xc1445b45f984ce) (w 0x174c2b246098242 0x174e16982d512a6 0x184e0fd807b0b6d 0x123a30ac0eb14d9)) (q (w 0xa1230dc1e303b2 0x11cc3a04285920e 0x279c397461f8e86 0x18960fe87b28c43) (w 0x258c4df80f31291 0x1272320ca29151a 0x2c2a246438c52 0x195e2d782068ca7)))))) (q (q (q (q (q (w 0x196626988f90fc1 0x1e342f48aeb084d 0x1d8431d80971022 0x21d418a876f08f2) (w 0x1a1421f86750f26 0x1dec0c981950d46 0xee413384e90872 0x1e4c18a883a8c77)) (q (w 0xb4c16a8ad48cbb 0x19a4015883b0ae2 0x1bdc32e87df06ca 0x1dec1dc82670aba) (w 0x16ca31dc72d0c76 0x112435e863b0ef6 0x1f4c3c7463b888a 0x111443a88730c76))) (q (q (w 0x63c36f463b8ef6 0x115c366465d8d12 0x19bc341826e88af 0x6232fc18d031e) (w 0x1b84345807180e2 0x99403846658eae 0x1e14288875c80e3 0x1446241847d0ed6)) (q (w 0x1a1a030c0611155 0x1b7233fc6850502 0x1a0e36d86d50502 0xf6a038c0710aad) (w 0xea623882770752 0xdd211ec23d0969 0x8444ae43db888e 0x5e225aca0f0ab6)))) (q (q (q (w 0x5e604880f511ba 0x1c4c28586510775 0x12fc14584ab136e 0x155c2ba8a610c5e) (w 0x13ca1ddc30706de 0x26dc1dd850b0c9e 0x18bc2b8828b0956 0xfd42ab857514c2)) (q (w 0x70c1cb830706de 0xdac470428b897e 0x13cc16a83970516 0x29842b886190c92) (w 0xdbc1fa85570bc2 0x70e25f81c3060e 0x177c0b380671195 0x116423788d713f2))) (q (q (w 0xee4139864880cf 0x1e1c0f085b50d16 0x8f45208a3c82cf 0x7cc4b9423d8426) (w 0x26ac43a8a668517 0x11142aa887486d7 0x71c472436f8b1a 0x1d9c399879105ae)) (q (w 0x2c38e85570b9a 0x2b5c23743bb8d52 0x1e7c18a860c87eb 0x284345850b887e) (w 0xeec38e8787104e 0x16c00585770bb6 0xeec3c3850a8aab 0x2b8401987de8a17))))) (q (q (q (q (w 0x1fec4f1879f0bda 0x1e1c3618817062a 0x2b62019c2ff0776 0x11b4019845914fa) (w 0x1984285866505fe 0x155c38e87850e06 0xb4400585770bb6 0xeec210805b0aaa)) (q (w 0x994568879a8067 0x108438e803304ce 0x8542f640338776 0x108417488170ff6) (w 0xeee01989bf05fe 0xbfc5478215102d 0x142e16b802a842b 0x17b44fd873304be))) (q (q (w 0x2c0c080c3042a 0x16c019808d151a 0x15742858732842b 0x16c345879b04e6) (w 0x8561dd86a9042a 0x16941ddc479108d 0x113c0f389148a17 0x16c3b387ab0eea)) (q (w 0x1ccc00585570b32 0xcc4f78747102e 0x11e410a86e105fe 0x165402e855083cf) (w 0xb9c3ba82cf089e 0x25943a388170f56 0x18dc194811700d6 0x79c3b3873301de)))) (q (q (q (w 0x2c2ab85990b9a 0x1b8417f805b0066 0xb2a0f3c791042a 0x173407087b905ce) (w 0x1e1c25a42158aae 0x25f401943298066 0x9c01187b0896b 0x215406189468aab)) (q (w 0x155601985550bda 0xeee2aa83bb096a 0x45c06e805b02b5 0x1b8225ac14b0dc2) (w 0x21c506868b15a6 0xb3c39940878066 0x15560de80dd0512 0x9742aa839b05e9))) (q (q (w 0xca4370882300d6 0x15cc2e6808704be 0x84406e87b70aae 0x16c25a800b0066) (w 0x17b40618a98810f 0x28d44154211810e 0x17dc25e82370772 0x2c3cb87b70052)) (q (w 0x1dd40f980c3151a 0x21c2f683bb0ace 0x844019825300d6 0x16c03588230dc2) (w 0x5fa11bc00b01ba 0x75413a42f58186 0x220c25f84c70cc2 0x1b0c191831d0f3e))))))) (q (q (q (q (q (q (w 0x1fc4aa811d0b7e 0x1c0c41188a902e2 0xbfc019823f0eae 0xbd213ac7b70ae6) (w 0xa413a86e1046e 0x37402d85670eea 0x8240f983bb0f2e 0x2c0198a0f0422)) (q (w 0xa604385ed0186 0x1d5c0ba829b02e1 0xb5c550802a810f 0x1aa4399800b0066) (w 0x1aa2108c00315c2 0xde416b89e9007e 0xbfc17c87330542 0x18fc12f86610056))) (q (q (w 0x14019878713f6 0x2c3dc81170046 0xa410886e101ba 0x285a01fc05b0776) (w 0x1ccc16b86a90842 0x59c3cd421185a2 0x1b0c108888304fa 0x824330802b062a)) (q (w 0xcc4fd825d04be 0x9c1dd879700b6 0x2c01480230042 0x9ea010c03f0f3e) (w 0x1e1c033402791fe 0x82428a402989d2 0x38404382ca807f 0x28a43708733099e)))) (q (q (q (w 0x205c182830d0042 0x10fc01486a90d86 0x9cc3eb85730d16 0x79c01586670f6e) (w 0xcc3c387850e06 0xa617f855d09d2 0x1d1a033c5290809 0x16c01983990a7e)) (q (w 0x28417387ba810f 0xdf2108c00b0f72 0x255c56d42378bfe 0x11b412ec7870fbe) (w 0xac16b86a90842 0x9d602d800b0cc2 0xfac26382d50f41 0x25442a085430142))) (q (q (w 0x3f421c825d06aa 0x1e1c3c2870308da 0x196c2ed879700b6 0x1a2a13dc00b0aee) (w 0x1e1c3248273078a 0x394516429b8772 0x1d9c22f82e78d52 0x1e6c06883eb0836)) (q (w 0x1c0c13d84110536 0x1e5c3c887870eae 0x1edc30385f70772 0xb9c3ba427b8016) (w 0x3441ba841b0ece 0xa6e23684110f0e 0x27e4345827304e9 0x11b414d879b0832))))) (q (q (q (q (w 0x1e1c13d879f0fbe 0x9d600587b70c0e 0x11bc248825d1249 0x9ee005805b08e2) (w 0xac16b84210d51 0x9ea14dc00b00b6 0x9d400585770bb6 0x15dc32d8ab684f7)) (q (w 0x255c3cf800b0d86 0x1e5c3c384390fbe 0x9d4237827b0f36 0x59e0b386c284eb) (w 0x284014879f1132 0x16c33a86a905ae 0x15dc2ed82750f2e 0x59e18a81668053))) (q (q (w 0x44a13dc4591085 0xfc0bd8883006e 0x1e7c13d88170042 0xb4416b86a902ce) (w 0x1984015829b05fe 0x13a4014868b04e6 0x9d43cb805b0066 0x59e3c389fc8053)) (q (w 0xb5c015825f02bd 0x1e6c02d81670d52 0xa600582750052 0x5fc1e88117111d) (w 0x17dc035806f0762 0x1d9c3db835b0b02 0x1e443c287030eea 0x249c2c0406f86ca)))) (q (q (q (w 0x111c33b8767085e 0xee423c879100de 0xf2434583c70f36 0x1be42184390016) (w 0x1b8403985810ecd 0xf1c3cd879100de 0xa400583c90d16 0x1be3c383490b66)) (q (w 0xd5423684030221 0x1e1c01082131346 0x1bc019802908f2 0x7cc0f440218842) (w 0x1004304825f0a66 0xd543ba86c30cc2 0x3f443a895704ba 0x16c019878708da))) (q (q (w 0x1aa421080210e8e 0x2c03782d105ae 0x1e7c01381e68043 0xac04382ff04be) (w 0x15dc2ed80210142 0xa402d87870016 0x62c56940218e66 0xa441eb85168053)) (q (w 0x18c4319855f0b56 0x77c27684d10746 0xda402280170452 0x16ec50d824f1322) (w 0x191433486230aae 0x11cc13483951156 0xce16e81708057 0x245a02dc54513b9)))))) (q (q (q (q (q (w 0x19ba037c273031e 0x11cc55f408784e6 0x59e300894c82bf 0x15d44c98a5705d5) (w 0x68a0b8c2950b9a 0xbaa0f3c137026a 0x7a614a89930482 0x1cc212ec0f5005d)) (q (w 0x35213ac6a701ca 0x111c219427b87b6 0x1cbc31081688523 0xa6e287802082d3) (w 0x7216ec23f0e21 0x22ec00e42e781de 0xe1c25742f58822 0x5342d242018402))) (q (q (w 0x1c1429b84f0863b 0xe0c334862f0952 0x21ec02d43298016 0x26542d6835f0b56) (w 0x19541c182690406 0xc9202dc00b0cce 0x179433042038b06 0xdd600587450f7a)) (q (w 0x2ac452a85f114a5 0x26ac2d8827686fb 0xa1e0058286870f 0x1b3a1ccc18f0d09) (w 0x2b0a1cdc6e30c32 0x2c45443a38016 0x19cc0c6866e8777 0x65c0c78690878b)))) (q (q (q (w 0x1bc39d43c5878a 0x4ac18382ec80df 0xf2640c83b2878f 0x77414a82d30b2d) (w 0xf5e07a81aa87a3 0x2b221edc00b0ba9 0x2c19e440180ea 0xcde0058336867b)) (q (w 0x150a20cc00b09e9 0x2c279441b8016 0x1246005854088bf 0x13da19cc00b0671) (w 0x2c41144af8016 0x133e00587ba896b 0x1c12268c00b0cd1 0x2c33544ed8016))) (q (q (w 0x13d6005895889e7 0x13c227bc00b0f51 0x2c2e844f18016 0x14de0058a6a8a1f) (w 0x147a284c00b0a11 0x2c4c8451f8016 0x150e00588268a83 0x119a2a2c00b0fe1)) (q (w 0x2c45b44678016 0x155e00588388aab 0x129a113c00b044d 0x2c40544a78016) (w 0x25600580948ab7 0x622aec00b0b6d 0x2c56f40198016 0x15c60058ad48acf))))) (q (q (q (q (w 0x38a2bbc00b12f5 0x2c11540e38016 0xbc600582f08457 0x1bf206bc00b01ad) (w 0x2c09245958016 0x9a60058268824b 0x14c206cc00b01b1 0x2c2c045318016)) (q (w 0x10ae005842a8b03 0xb820a0c00b0281 0x2c07f42e18016 0x28600580a081ff) (w 0x114a2cbc00b11b5 0x2c19d44538016 0x16ae00586128677 0x1172038c00b00e1))) (q (q (w 0x2c0e1445d8016 0x18600580608387 0x8522d6c00b0bf1 0x2c01542158016) (w 0xae3de87448017 0x9622dbc7d7045d 0x11040b342598706 0x16fe16b80a082cf)) (q (w 0x133a2dbc5b70599 0x11cc41045d1852a 0x152c2ed45d589a2 0x1d0c27b87408bbf) (w 0x106424d845e8bdb 0x1d044c287208937 0x193429145f98e86 0x1cc416b85d08bff)))) (q (q (q (w 0xa5422946018d4e 0x1826090856688a7 0x65434b843f0cf1 0x165a306c72b0326) (w 0x14642784613897a 0xf0c0f689290c42 0x147c39741ed88aa 0x13640f980450936)) (q (w 0x15444988569097a 0xc4402f81a9013a 0xd5c16c80fb05fe 0x7b43988273064a) (w 0x136c497896103aa 0x1b9c394887308aa 0x15f41ec872b0e46 0x6c306854b0c72))) (q (q (w 0x1a5c06f86b31186 0x25c30388bb0842 0x11600e84110e4e 0xb6c07c805f02b9) (w 0xc14090859509ea 0x1b9c39480450e42 0x152c2c585db0e46 0x1acc461801b0c1a)) (q (w 0x22ec210869701be 0x104439380970c0e 0x17743984045803a 0x182418284391076) (w 0x5f4044897080bf 0x76c02f87210302 0x11dc02286791452 0x22ec30680dd0842)))))))) (q (q (q (q (q (q (q (w 0x7420880970c0e 0x2452022c6b30e4e 0x24d202fc43107ee 0x11422388730ab2) (w 0x1cac18c40458e56 0x25c30388bb0e4e 0x76a04ec01d0822 0x18f437480918122)) (q (w 0x15ec02981170292 0xe2c395818102fa 0x14e0288575088a 0x110406fc5c90acd) (w 0x108423b80530e4e 0x1cac04e80dd10e6 0x7402287350d66 0x13340148678808b))) (q (q (w 0x297434b80970ae6 0x114395841d0842 0xe9446a40298d9a 0x294034405386aa) (w 0x14c1a783ff133a 0x210c237817f02fa 0x22ea029c13b0892 0x13cc396406983a2)) (q (w 0x10840298727003a 0x104401480450e56 0x1160c986b28053 0x1a5a029c72b087d) (w 0x782022c053008a 0x11602280538e56 0x19e40cb85fb0d2d 0x654359409d808a)))) (q (q (q (w 0x1160228679013a 0x7404ec6090041 0x18f45088554814b 0xcda07cc7350e42) (w 0x2bc2ed80fb84be 0x42408583a90a96 0x1cac13b83a1020e 0x177c19b40af85a2)) (q (w 0x1cd418a82d104be 0x34a083c6b3008a 0x286404280a9009e 0x2bc4f2827711ea) (w 0x64c34b872b14a6 0x1b340228735062a 0x1acc0ca86790312 0x40c0c0404f820e))) (q (q (w 0x11c402780350072 0x1a5c39a8315015e 0x1140c486cd0326 0x13e35981950cf2) (w 0x2a61a7840306ed 0x24fc0a580a50e41 0x231405480391432 0x294c39382770872)) (q (w 0x13c39581890d9a 0x1a5c0ca8679006a 0x3e201ac6b30326 0x15d4385811712e2) (w 0x4140288a2902fa 0x116c4f2839d074e 0x9dc18a8031006a 0x1cac0ca867914a6))))) (q (q (q (q (w 0x62436681930d2e 0xc602287350d66 0x286437480bf0219 0x64c34b80850112) (w 0x62436681950cf2 0xd6018804f0d66 0x2161d085b913f1 0xd404283a90155)) (q (w 0x19e413b804f0062 0x1acc0c981950d2e 0xd602980318e56 0x13e3958a9f0061) (w 0xcdc39082ff1221 0x1cbc2a585db0c32 0x289438580750876 0xee408a8a1905a2))) (q (q (w 0xdcc3938273021e 0x1124398841f0f96 0x1cac22b826f12ae 0x19e401880450e6a) (w 0x27da042c9f7009e 0x21450c817d02c2 0x18e42cb40a58062 0x15c25c854b097a)) (q (w 0x1c9c21d872f00aa 0x11c439884490772 0x1cac132826f08da 0x19e403a80450e6a) (w 0x404512870b009e 0x4dc0bf808502fa 0x13c22b80a50062 0xd40cb86788063)))) (q (q (q (w 0x284a018c0310d2e 0x11dc04a40358276 0x5ca027c0310d9a 0x11dc25a4057827a) (w 0x2562c0872c810b 0x1cb438580750b01 0x19b439280590e62 0x19e4399802908da)) (q (w 0x1cc203ac72b00a6 0x7433c826f012a 0x1d439586cd0a1a 0x1434042409580a6) (w 0x14c03a86cd0062 0x188c2684053812a 0x21621c84ec80eb 0x163204ac45506a9))) (q (q (w 0x14c2052c1b7140a 0x4cc29140a987b2 0x167c2b6864d0c52 0x173a055c2d305aa) (w 0x82401240af84c6 0x7bc47a40bf835e 0xb2207cc4030222 0x1aea080c2cb150e)) (q (w 0x16cc081c6a10326 0x41e08b8566820b 0x1f9408189f90209 0x40e22c845108aa) (w 0x246a082c47912e5 0x5f2007c00f032a 0x2482084c0f315ca 0x25420f803705be)))))) (q (q (q (q (q (w 0x1144081800f0366 0xae415f893a801f 0x8e407a84dd0362 0x107c3e5837106e6) (w 0x3c22881b9012a 0x8341eb400f8206 0x6d43fd8515005e 0x4240d540378f96)) (q (w 0x1412e4109836a 0x6fc2b883a28217 0x1f3c28881c10e8a 0xa3414a8297059a) (w 0x18e43038647033a 0x8bc26785e10b9a 0x219c028854b012e 0x76c047820a821b))) (q (q (w 0x3740228159021a 0x424004803d005e 0x248416880370216 0x1f2c4d583b906e6) (w 0x87404a8365083e 0x40c00781b5036e 0x3e52a844708a2 0x19d415b81890b61)) (q (w 0x215a017c00f0206 0x4bc17840378a92 0x7cc11d82c8807b 0x1f5c42e82f1065e) (w 0xa5412b87db045e 0x256323822e808b 0x14c2081c41100d1 0xf6411385670a76)))) (q (q (q (w 0x17bc4344109852a 0x226444d85f08217 0xd4435d845b0656 0x6e40d9870906a6) (w 0xd9c1c0410d836e 0x109c253804907e6 0xf642b38069081e 0x1dfc08684490eda)) (q (w 0x72c39f81db1466 0x29241448297038e 0x11ec24284cf059a 0x1c243a786f50912) (w 0x180c02885cd0bc2 0x6e412b860f045e 0x43621c81b70366 0x5f40c0803915c9))) (q (q (w 0x43406e80ef0db2 0x297c43f847108da 0x14cc168872b003a 0x6e4010848b090e) (w 0x5fa01cc1b70366 0x118c007890f0a4a 0x21fc1bd80a1137a 0x1cfc30786d9084e)) (q (w 0x182412b8117023a 0x111c3b683d90ace 0xadc22c82ff0872 0xb4401c854d0fda) (w 0x6cc1a681b90a66 0x122424381b70916 0x59201cc01d0042 0x104421086a101ca))))) (q (q (q (q (w 0x297c00e872b0072 0xe60db81b30372 0x81a086c4bf0ba9 0x11243ea410f8446) (w 0x45601c843e8223 0x1d12090c1d10815 0x112c04b412f88ba 0x4de01c82848267)) (q (w 0x1504028840112f1 0x57601c87de82b3 0x12da0b0c0390f8d 0xe406841af8072) (w 0x6c601c887281a3 0x16f2006c0390019 0xe449141b38072 0x6e601c88f0836f))) (q (q (w 0x27e20f6c0390d91 0xe450441ef8072 0x68601c81a08413 0x16d2105c03904ed) (w 0xe454f420d8072 0x8ee01c88648473 0x1a12ec03910e9 0xe423440078072)) (q (w 0xa1601c8a9c84ef 0x9ba06ac03901a9 0xe4509426f8072 0xae601c8388856f) (w 0xc5a15fc03906ed 0xe42ce42cb8072 0xb6e01c83fa85b3 0x127a0f0c03903c1)))) (q (q (q (w 0xe428042df8072 0xc6601c836a862f 0x187219bc03906dd 0xe42c6434d8072) (w 0xd4601c862a869f 0xe1a1a9c03914a5 0xe413d43558072 0xd9e01c85b284f7)) (q (w 0x19b2013c039004d 0xe401a436b8072 0x2ec46c83e2806b 0xd6c0b2813307da) (w 0x12d40ad804100fe 0x2ee1e483b48073 0xc920b2c5830af1 0xf44496436f858a))) (q (q (w 0x214a1bbc3070a7e 0x25604a8343068a 0xee424a834b0cf9 0xedc1d8848d00e6) (w 0x1f3c30285f50c46 0xd141a0833f01de 0x4ca1a5c7510e96 0xd0e3a58343067e)) (q (w 0x1ac1c0c653076d 0x37419f83410302 0xd0e1a586d10686 0x1c340e380750925) (w 0x1d441a2833f0686 0xd1419f88448687 0x1c3411786550ea2 0xe1e11089408697))))))) (q (q (q (q (q (q (w 0x25639b80950041 0x1ac27587b106c5 0x124c1db83b1037a 0x19542fa862f091a) (w 0xd0419f822f09a2 0x1d543a8834b068a 0x5d204ac0950686 0x17842cc833d0ade)) (q (w 0x25604a8722867f 0xa8211bc56b046d 0x64c2ca42b18562 0xd0e0cb85428683) (w 0x6641b787290031 0x1442338083049a 0xd1604a84d10fc6 0x254040807b0abd))) (q (q (w 0x20632c82bc80f7 0xedc21683bd0c15 0xaf604a885b082e 0x6640cf8a470ded) (w 0x20604083168697 0x1a2218bc09511a5 0x1b7c5218187022a 0xac05043638d82)) (q (w 0x77447e8adc86df 0xdd42b9828f043e 0x56c287855506de 0x1b7c3c086ff012e) (w 0x179401586c10e8a 0x18dc3b2402b812a 0x15cc185879d06c6 0x45c14a80970a1e)))) (q (q (q (w 0x5443a281490dbe 0xc2e398813f0d82 0x276403c807f046d 0x3bc31b85930c06) (w 0x108c37f80b10eca 0x1cc40a486df022e 0x45c02b80950616 0x1a2202bc1490dbe)) (q (w 0x1b7c521818706a6 0x52402b81878d82 0xafc2194057827e 0x215406080571116) (w 0xabc06680050012 0x9d4300413f853e 0x4fc3b280210e8a 0xab40e58568827f))) (q (q (w 0x2540778611059e 0x61e08881868293 0x14dc16882bf0d4d 0x152c2ed82ff0142) (w 0xa7e0be8186846f 0x1b7a156c0ef0969 0x15c498823702fa 0x162415642378e62)) (q (w 0x30411b42ad8dbe 0xa7c445829d10ae 0x2442a80cd027e 0xab2060c057000a) (w 0x30410981db02fa 0x1cc40028855053e 0x15c066800913aa 0xaa060c765027e))))) (q (q (q (q (w 0x30417c402b935e 0x3bc398413f80ae 0x8de36f84670eca 0x100c0b187fb01b5) (w 0x33e42080cf0576 0x3cc39885bf0d4d 0x4fc17f8237019e 0x44436040cf80ae)) (q (w 0x61a06dc6a70326 0x33e06780db0ff6 0x24067896d03b5 0x276420740cf80ae) (w 0xf3c36f873101de 0x25c30380cf0eca 0x15c06780c702fa 0x11cc3ca40c18182))) (q (q (w 0x2c415b802a819f 0xae060802100ae 0x180206dc0570ff2 0x36c02b817d01ba) (w 0xac01080c10e8a 0x25c2fb80ba8057 0xee43b288df00af 0x2c421c843d08de)) (q (w 0x3cc3b987810dfe 0x1fe409a86c10056 0x1dcc04e87648183 0xac0028abb0e8a) (w 0x3043fc81350d82 0x30616b8342813b 0x103206dc2d70681 0x44604b860713b2)))) (q (q (q (w 0x104c02b83b90419 0x9d40bf806b0222 0x1e0437f80b10eca 0xac3b9809d0d4e) (w 0x176c06d4057826a 0x1b0404e86a70a96 0x1cc202bc73100ae 0x1a9c17c82ff0b7e)) (q (w 0x15c3a28147013a 0x11c41dc80ba81b7 0x36a088c4110826 0x51c004800513d6) (w 0x1a9c0c980570e8a 0x1a206dc6c1013a 0x1e0437f80b10222 0x37404e86a70ee6))) (q (q (w 0x26b43b2896b00d6 0x1d1406d80970bee 0x15e010802b00ae 0x1a24039865d0969) (w 0x1b7c39880ef0472 0xeea034c76500ae 0x1a240c5873114b2 0x15c36f80690d4e)) (q (w 0x1b7c52c810280e7 0x84034873100ae 0x1cc142802b0ee6 0x221c0ad40698eca) (w 0xac02b86df00d2 0xae02b80690bca 0x1b7c01580ef0ec9 0x1a6398802b80ae)))))) (q (q (q (q (q (w 0x2039c095106d 0x2542b44001812a 0x36e04a856a813b 0x157a081c0950bd5) (w 0x2544aa4111812a 0x4fe04a81c0826b 0x172a0b1c09514c9 0x25423a4187812a)) (q (w 0x70604a82928317 0x4b211bc0950fd1 0x25400c412d812a 0x9d604a85768033) (w 0xb206bc09501ad 0x2541d7402d812a 0x4a604a81288527 0x70a038c09500e1))) (q (q (w 0x25400541c3812a 0xce04a80328017 0xe202dc09500b5 0x2b3c2db4039812a) (w 0xcea04ac73103b6 0xdac1a7429f85fe 0x86e10d8282855b 0x1552157c65f14a9)) (q (w 0xa5c16742bf8236 0x1d603a8a1a8617 0x1421a0c117050d 0x1e418b43438032) (w 0x1e241c984b5066a 0xf741e984110e0e 0x1aac0c681b10242 0xe6a090c4210822)))) (q (q (q (w 0x4f40bb43358b06 0x22e0458968827b 0x8da0bbc8e907cd 0x3a60f5835b01d2) (w 0xbb21b1c2ff06ad 0x1a9a176c2eb008e 0x179432e818d0472 0x191c055436b8dbe)) (q (w 0xc9423983030c46 0x245c1ab84d1045e 0xdbe37f87810f2a 0xbaa1bac1110ac9) (w 0x1f5c2ba8a49065e 0xe2614a822f00a2 0x13da005c00b0ba9 0xd6c1c04393837a))) (q (q (w 0xe6e25687308703 0x1dba1cec2d10649 0xce21d0c7710baa 0x163c11342a7854e) (w 0x65e0cb867a874b 0x89a1d3cac50dc5 0x62436743a9914a 0xac2fe43af8d6a)) (q (w 0x89c19785d0876b 0x40e2b68102876f 0xd0a13fc27f03b5 0xb04175434384ce) (w 0x1ec2b285d303ea 0xb54169832f04ea 0x13da160c5bb0666 0x9a200bc015002e))))) (q (q (q (q (w 0xb3a1ddc0470092 0x18fc0ed43bd852a 0xf2618385be8787 0x71c2eb829b059d) (w 0x1c9c26a815a8537 0xeec0b943d380a6 0xf8e29081da87af 0x7360e6809d0b51)) (q (w 0x29241e8c32d07a1 0xef607783bc87cf 0xfb639685c30d09 0x18205fc279017d) (w 0x17ca13cc5190512 0xe6e12b86450736 0x1a021fbc1110c4d 0x1be36a877700de))) (q (q (w 0x1b8c36e83d90651 0xca6369881d0daa 0x1f6c2a585db06ed 0x664127437784ae) (w 0x14c35943fb8336 0x100612f835687ff 0x119a080c5a30201 0x1184126440b81de)) (q (w 0xccc531440d849e 0x107e0c58564882f 0xeda218c1150e69 0x120422f443381de) (w 0x2742d7443b88fe 0x1e403f802c887b 0xa4c25a826d04e2 0x81403c8adc887f)))) (q (q (q (w 0x11060fc82ea80f3 0x1bfa222c0ed02e9 0x1c6a225c1990492 0x111c13d82cb1172) (w 0x17c0a183908597 0x1124237846d056e 0x50e18282be80bf 0x159215bc98303b5)) (q (w 0x131c25542bf8382 0x1094134439183f2 0x194429182e50956 0xc04181856d0c6a) (w 0x12aa212c22f0c8e 0x1d20fcc1f90452 0xc9421281df03ae 0x1a8a114c4730142))) (q (q (w 0x19c222bc6bd04de 0xf3c148445f822a 0x15cc03c81428523 0x9cc22f4079812e) (w 0xa3c06b445f8d82 0x35e0ad850f016a 0x84212dc25b03b5 0x155c346421181de)) (q (w 0xe6411c8a72851f 0x1a6408a87488473 0x8e41be43998cf6 0x16ec1fd80188473) (w 0x118e133834488c3 0xcf616a82710679 0xea03fc07f0889 0x8c4013444581de))))))))) (q (q (q (q (q (q (q (q (w 0x9e119884d042e 0x11cc11481f90155 0x1df41bb879883f3 0x8c64db8792842f) (w 0x1c1a0fcc1f906dd 0x66c0cf86fb152e 0xb4c10f82be8467 0x14fc4db822705aa)) (q (w 0x1e043ce8293060e 0x1fc2a585db0dfe 0xa4e14a80970ae6 0x7360ec81990399) (w 0x7662368abd04b9 0xdbe359811b050d 0x292409181cd059d 0x113c0174123852a))) (q (q (w 0xd3420e825c839b 0xfc41f041d983b2 0x4f21a6c5170a26 0x2874167413d81de) (w 0xf8611787d7096a 0x4f6018813d0099 0x1ca227c10d0015 0xa5c146844f06c2)) (q (w 0x17e416785ed0932 0x1d04375873d038e 0x19543eb87430e42 0x27432b4361845e) (w 0x15742a28047043e 0x113e07380ed02da 0x11a63a081eb0e75 0x2b4c4dd41d183a2)))) (q (q (q (w 0x11d604b857302b6 0x240a6838d086d 0x265c4d28544829b 0x1a640728468871b) (w 0xc744df81a6886f 0x16020d3c9c103b6 0x27cc2d8447b80d6 0x11fe156834f066e)) (q (w 0x76a109c21303b5 0x8fc10c427d84fa 0x23e04781da8433 0x76a046c08d03b5) (w 0x9440ed425384a6 0x12064bf81da84a3 0x76a242c97d03b5 0x27d40ed4487937e))) (q (q (w 0x122e4f681da8913 0x76a0d0c1a103b5 0x28a40ed449393c2 0x86e10d81da893f) (w 0x76a253ca5103b5 0x16940ed44ab948a 0x9e11f8026895b 0x76a25bc23f0f81)) (q (w 0x24c0ed44b9951a 0x1e00381da8127 0x76a263c94703b5 0x28cc0ed405980b2) (w 0x9601281da899b 0x76a04fc09f03b5 0x158c0ed41cf839e 0xb7e16f81da89ab))))) (q (q (q (q (w 0x76a26dc64103b5 0x28940ed417982f2 0x8f611e81da89d7 0x76a01fc03f03b5) (w 0x2b2c0ed417182e2 0x11602281da89db 0x76a05fc0bf03b5 0xa0c0ed44f58a16)) (q (w 0xcfe19f81da8507 0x76a04ac23f0129 0xf840ed408b8116 0x76e18e81da847f) (w 0x26604d80990499 0xc940de825f04b5 0x26e02885cd1326 0xb0204ec0f10139))) (q (q (w 0xbc01042c18c2a 0x19ea017c2e908da 0x88c102427784ee 0xb3406e849e840b) (w 0x9cc12d867b037a 0x1442e6832504be 0x5f40f38972863b 0x16042f341e78dca)) (q (w 0x3cc240849300d6 0x1a9a079c48703ce 0x3c40b141e7890e 0x1ecc16786150336) (w 0xb961728163838e 0x15143d98043070d 0x171a1c3c6eb0e82 0xa5418181630dee)))) (q (q (q (w 0xcf422e82ab070e 0x152c2ed82671076 0x191c02885cd0b76 0x11f42894163845e) (w 0x3c408843e18906 0x2d421e447d8c2a 0x4c0cd8221040e 0x264c16482cd0086)) (q (w 0x10f60e385450f66 0x264c18081bf0b8d 0x1d0437b82950606 0x120613383a3087a) (w 0xe8e133843d0745 0xb0656782c11325 0x74409981170521 0x1442cc80ef0c6e))) (q (q (w 0x19ea148c74106b6 0xc9418e8273011a 0x1c7c25e83d4863b 0x1a642cb842108da) (w 0x13d418e82d70732 0x14d43a282910d9e 0x742a5863908f2 0x80c08a88308523)) (q (w 0x1442e682111492 0x540cc82be8407 0x84623283bd0c6e 0x84435685fb0d21) (w 0xf441ab8303060a 0x166410182d705a6 0xf8402885750b9a 0xafe1178647052a)))))) (q (q (q (q (q (w 0x23433780f30ce1 0x165404d827301ca 0x176c23c83251492 0x13d402885cd0a96) (w 0x19c430988c087ab 0x45438f80f308aa 0x18e423c842108da 0xd5c18284f50a96)) (q (w 0xa541f083d507a2 0x1442ba822f0c8e 0x14b42a740f3894a 0x3cc34782e908b2) (w 0xf441ab82ff060a 0xcf415f83d505ae 0x15d42a585db094a 0x191c14a83e100a2))) (q (q (w 0xb5415f40f3845e 0xb5c0f342038406 0x13d41da80910136 0x7414880f30406) (w 0x6c413b40f3894a 0x12cc25e84d90b2e 0x1d141ad83b106f6 0x6dc1dc804d0e82)) (q (w 0xf1446b8ab083cf 0xbe01784210362 0xcc40f988490831 0x5f408b822705e2) (w 0xee423c8a4901ba 0x81420c42038b9a 0xb4c1e882ed05d6 0x1294101832f05aa)))) (q (q (q (w 0x80e14a85750772 0xed404888930089 0xf8401784f50406 0x17dc32381e7052a) (w 0x14404b822f0c72 0x11e407981b70a96 0x58c00e40458042 0xcf4169838681e7)) (q (w 0x1d1409782671076 0x16ec2a585db0e7a 0xf84079416380a2 0x6da102c22f0c8e) (w 0x11b4089815d06e6 0xb5c06e86a70842 0x2b3c4c982cf05a2 0x12940b18295040a))) (q (q (w 0x11402885cd0a6a 0x152c31c81e68227 0x44c23c80970bee 0xb3c009811083cf) (w 0x15940e385450c2a 0xbac0cd81f50b8e 0xcbc16a82d305da 0xf8402682670902)) (q (w 0x1bfc1604013852a 0x79c14a83e10026 0x14d42528113009a 0x17342dd854b0bb6) (w 0x8bc32380510aea 0x1a32022c021008a 0xc9404d8273011a 0xf840b580f28137))))) (q (q (q (q (w 0x44e14a822f0c8e 0x152c2ed80130f39 0x1442ba85cd0b76 0xcea0b5c22f0c8e) (w 0x44418a81610872 0x10407481170232 0x3bc232863703a2 0x176c32d807f003a)) (q (w 0xd642a585730c0e 0x1d043a487450d9e 0x1fe02286eb0e7a 0x10fa08cc2850d19) (w 0x1b8c383879d088a 0x8bc32383e106ee 0x114252807f052a 0x69c1c7867680ff))) (q (q (w 0x1a640b0c42108da 0x1143a2831d05ae 0x79e03f84f508f2 0x26c16b81610d55) (w 0x191c1f083770f3a 0x13d40f38295045e 0x11e402284a500fe 0x63c0f0867a80ff)) (q (w 0x10ca04dc6cf075e 0x58602686e313b6 0x110c0f3c1ef14a9 0x6c41b3846d0892) (w 0xdc444042058716 0x11b42d883350a32 0xf340d7812b0152 0x176c0f0820d00de)))) (q (q (q (w 0x89c1d481f30a96 0x8140b08307136e 0x1141b5809b052a 0x1fc037c04d08f2) (w 0x69c01a88328153 0x5f421c8106806b 0x10dc06e842108da 0x181c01a873b03a2)) (q (w 0x1143a4874506b2 0xd6054807f009a 0x80c22181ef1565 0x6c41b381a708da) (w 0x121c55941078716 0x7841068203076a 0x7ac184412b89ea 0x12e445a817d0fca))) (q (q (w 0x163c11381171522 0x69e04b8607009a 0x191c1f081070256 0x152c028822f0c72) (w 0x2a427a8035052a 0x44201ac04500fe 0xb3c30a80f105da 0xc1c29f807f8ba6)) (q (w 0x1e7437f8acf003a 0x16ec2a585db0226 0xf8402885750b9a 0x8bc3238163052a) (w 0x2a601a8045094a 0x125c081406f80de 0x12bc26584c90a36 0x10e41dc841b0922))))))) (q (q (q (q (q (q (w 0x1a64210846d08e2 0xb5c19782d505a6 0x1d243a283a304ce 0x176c375873d0e82) (w 0x16ec2a5865b0c72 0x198a081c0510b9a 0x4b4210846d0c76 0x71c0e281a90d46)) (q (w 0xb3c16b82d505a6 0x7d408b88b5099e 0xc1c4db82270336 0x40c14a83e102d6) (w 0x173432380a900de 0x129401a8051045e 0xcfa01ac021008a 0xf2022c2d701c2))) (q (q (w 0x1854078811103f6 0x264c16785d3003a 0x1c1c3c98777038e 0xf8402885cd0b76) (w 0xf61178647052a 0x1ecc15582d505c9 0x17342dd8357064a 0x149c404406f80a2)) (q (w 0xbac13e82b905fe 0x21340d981f311fe 0x2682054c90709a6 0x1f240d9837b15d2) (w 0x179a070c90709a6 0x14da081c4871516 0x1b8c35582d7042a 0x161a083c54b0bb6)))) (q (q (q (w 0x3ac07881310002 0x15d4267850f05da 0x11f4167412b80a2 0x14fc2d581318ba6) (w 0x1b1c36d86e3038e 0x17342dd854b0bb6 0x9c00e840b00a2 0x1ec2e94163806a)) (q (w 0x71c1c089930c2a 0xb3a0b5c7070f26 0x9044ad8615013a 0x245c169819b03f6) (w 0xf840b5853f136e 0x16ec2a585db052a 0x8bc32380510b9a 0x5ae2eb8740813b))) (q (q (w 0x202054c0a90101 0x240c06f40e181c2 0x374077826f0d9e 0xcdc39d8469086e) (w 0x741ad80e10e92 0x17dc23c80350e82 0x89a06fc0970c0e 0xcdc156858f1146)) (q (w 0xa541f080a906ee 0x8bc2ba864701be 0xd423c84a500a2 0xaf428d84908153) (w 0x9bc1b6858f1206 0x13cc07280f101d6 0x1cec234843707b2 0x7440f835b066e))))) (q (q (q (q (w 0x1bac39e87410e92 0x196c23c8035004e 0x17a430385f70a96 0x2a41178655012e) (w 0x58c0a682dc81bf 0xdec117864707c2 0x9c14a801d013a 0x2a406f8479006a)) (q (w 0x66c1208130813b 0x245c4db853f05da 0x7404e803d060e 0x191c06f829507c2) (w 0x176c2dd85cd0aea 0x9c2a58051045e 0x8401a84790152 0x136c07c89e4804f))) (q (q (w 0x27c40bc80dd0842 0xd3c0408469086e 0xd404d8337055a 0x26e23c8027009a) (w 0x163c1d484f5034d 0x20404b86070136 0xd40138479066e 0xaf204dc035055a)) (q (w 0x10841b689e507d6 0xf6407280f101d6 0xab41ad881f09e6 0x1d0439d8469086e) (w 0x17a430385f70dd6 0x2761178655012e 0x2a4445a81c7059d 0xa5402885cd0752)))) (q (q (q (w 0xc1c1568227022e 0x191c288809d007a 0x11e4040822f0136 0xd40138337009a) (w 0x66408040278042 0x264c181830103ae 0x1442e680a1064a 0xa54117864707c2)) (q (w 0xf608b84b8806b 0x12e44ce80c302a9 0x1ae204dc7e5093e 0x3ec0b8409d9582) (w 0x91c13a40a98bc2 0x45c28782f10662 0x264c1f0819902fa 0x173432380dd01d6))) (q (q (w 0x134028822f099e 0x7a430c40c3852a 0xc1c2f085cd0aea 0x3c40e282ce81bf) (w 0x11cc1c8852281c3 0x48c169864b005a 0x18dc30881c1024e 0x17342cc80ef08ca)) (q (w 0xf8412b862d00a2 0xb61178647052a 0x6640a48127076d 0x1442e680ef077a) (w 0x4aa07cc295009a 0x1b1c18381c30666 0xe4428e80f90dbe 0x144c4c082570c5a)))))) (q (q (q (q (q (w 0x11cc28b83dd07c2 0x13414a822f0c8e 0x9b4180837481f3 0x2840cc81cb016e) (w 0x17344c98a49064a 0x191c14a83e100a2 0x152c2ed833d045e 0x1bfc0fc878e81f7)) (q (w 0xf8412b862d0caa 0x4061178647052a 0x4ae08b813b0749 0x5fc08b80dd076d) (w 0x9c16541318302 0x5561878a2e8277 0xd5c169826d1161 0x227402581550142))) (q (q (w 0xcf409d8749021a 0x1d0430f87430e8a 0x18b42a585db0e7a 0x1e3a0aac02704ae) (w 0x84400e40cf819e 0xf241c8851d0d22 0x1442e68599020e 0x144c1f082570c5a)) (q (w 0x41e14a822f0c8e 0x11cc36d82e7087d 0xa541f0819f019e 0x5920b1c22f0c8e) (w 0xb20b2c6e3060e 0x59423283bd002a 0xcf40838353003a 0x16642a585db0466)))) (q (q (q (w 0x85c0b180510b9a 0xb414986de805b 0xb609d8155004e 0x41e3c9822d0d09) (w 0xf3c0b1c1db13a9 0x85c08384730a2e 0xa54016812b0972 0x9c09d822f0c8e)) (q (w 0x5dc0b1416582aa 0x4ac25c81650056 0x9c0aa813b005a 0x13bc1b185528057) (w 0x10c4a683b30872 0xf7c28c805b0776 0x17dc28b851307e2 0x8bc32380970bd2))) (q (q (w 0x130426184bd0566 0x95c31683830952 0xecc1f78128805b 0xeec021894d085a) (w 0xb414688b10ada 0xacc1c184a90986 0x18b404b85e90bee 0x1d0439e86eb04ae)) (q (w 0xac39d87430c3e 0x152c2ed8745067a 0x57c3a4402d804e 0x1d0c3a2873b005a) (w 0x9c12b862d0e82 0xd2c21f402d8056 0x195400e868301de 0x8bc323829507c2))))) (q (q (q (q (w 0x11b41b2815c80b7 0x3c420883f3057a 0x261c27980e501d6 0x741ad81eb07b2) (w 0x17dc37d878d0ee2 0xf8404b85e90c0e 0x9c1178647052a 0x10a424a87d08253)) (q (w 0xd6c07d848d05a2 0x146400e82810402 0x195423985170a26 0x95c316822f0c8e) (w 0x203c04240fb852a 0x1a8c00e842108da 0x3ec01a876f05ae 0x216015802d0252))) (q (q (w 0x14d404281010f29 0x16a042c02d004e 0x16e01680270056 0x1dbc083803d0211) (w 0x16c07d801d0f26 0x9c042802b042e 0x9c015839b005a 0xa0416385ec8057)) (q (w 0x1d0c39d81d106b6 0x19fa016c0270e82 0xf6053857f0782 0x16e098806b011a) (w 0xe6c0168295005e 0x191c04b85f70596 0xac0268027045e 0xd4c0f08832810b)))) (q (q (q (w 0x12fc01685970cf6 0x18e43a187450e92 0x9c11786470a96 0x236042802b009a) (w 0xbbc0c781e10d0d 0x48408c40fb8dba 0x63c077837d01f2 0x138a080c04d0312)) (q (w 0x21a41bf81cb092e 0x227427b848d044e 0x1b8c4e48201060e 0x196c23985170202) (w 0x95c31686550a96 0x191c14a83e1009a 0x1b6a080c36b045e 0x8cc07d81010472))) (q (q (w 0x1604343410186d6 0x160434641078f1a 0xb4c08381c30f26 0xed452482330666) (w 0x5f4035809101ba 0x76c09581310972 0xf8402885cd0202 0x2341178647052a)) (q (w 0x9c015804d010a 0x49407c876e8203 0x58434180fb0312 0x191c0428295009a) (w 0xac080808d045e 0x4041cd805b004e 0xac026808d052a 0x8bc32380970bee)))))))) (q (q (q (q (q (q (w 0xa5c2ff402b804e 0x5c02dc0730b3e 0xb4c20682490442 0x4bc0e384990a8e) (w 0x187c2fc87430e8a 0x176c375873d0e82 0x195402885bb0a96 0xac013822f0c8e)) (q (w 0xf840798794810b 0xac0428647052a 0x264a046c027045e 0x14240e38625065a) (w 0x259c33140f3852a 0x6a40e284bd025a 0x117419e82490936 0x3cc3c7881504ce))) (q (q (w 0x112c17f83010606 0x2340fe84530a12 0x176c042829507c2 0x17342dd854b0c72) (w 0xac117864700a2 0xaa427840858a6a 0x92420380730a2e 0x211424c80f101d6)) (q (w 0x1d0c3a28361038e 0x1cf43a0861f0bf2 0x191c32a80510b76 0x2360158027045e) (w 0x152c2ed80130f29 0x1442ba85cd0b76 0xac013822f0c8e 0x214026808d0a6a)))) (q (q (q (w 0x45c45a85908027 0x7f422980f30712 0x214026808d0026 0xac02885cd0b76) (w 0x22741d6840c8027 0x1d143a481c7108a 0x16ec3a0861f0e86 0x18b4117865500a2)) (q (w 0x4c015802704ae 0x9c0898794810b 0x8c2046c0850056 0x3e614a81fd01e6) (w 0xc1c0e3807f0099 0x1e643c6808d01be 0xa541f080f90df6 0x191c0158013010a))) (q (q (w 0x8bc2dd85cd0aea 0x48a009c02700a2 0x119431b8127002a 0x1a3200ac3bd01de) (w 0x1b8c1d3818f03c2 0x1fe0cd844a8057 0x21625f83130935 0x1afa009c0130041)) (q (w 0x1a12046c687032a 0x36435e410181b2 0x3660268101032a 0xa0a080c15d08dd) (w 0x402083c1bd04be 0x26ac04680d90772 0x9c04d8115013a 0x1772046c01304f6))))) (q (q (q (q (w 0x187c0b5409b88b2 0x17740cb8698813b 0xe6206cc45904de 0x36435a8193032a) (w 0xa3418d40d98a6a 0x74c16481d50203 0x894141821b037a 0x9c050832504be)) (q (w 0x1cf437580a50a6a 0x42602885cd0026 0xda4089c9090939 0x74c2f68a1b03aa) (w 0x97c141821b037a 0x2841928311061a 0x1cf437580a509d2 0x8bc32a87410e86))) (q (q (w 0x46600980270042 0xb2411282630201 0x1442e680a1064a 0x7dc13087b28203) (w 0x40418680ae8243 0x187c05580a1064a 0x1bac29a801309d2 0x191c32a81c70e7a)) (q (w 0x1442dd8121045e 0x48e01387430e82 0xc92093c4410155 0x2940138993020e) (w 0x41e00980510b9a 0x15d42398425024d 0x95c316865500a2 0x8bc323829507c2)))) (q (q (q (w 0x13ac081412785aa 0x1d8407882ce8207 0xa0c2b281bd0222 0xbb412f826b023e) (w 0x1af440a815710ba 0x1a8c26d86850206 0x14d42748027024e 0x1442ba85cd014a)) (q (w 0x8bc323829507c2 0xb5416b82d30026 0xcb41764103820e 0x3c430a806f0222) (w 0xb3c37d85d3003a 0x17342dd81c701e6 0xa541f080510aea 0x422037c22f0c8e))) (q (q (w 0x1ad2078c1230232 0x9ac13783570622 0xb5c05583990d32 0x1cf430f874101e2) (w 0x4c27480270dd6 0x8bc32386550a6a 0x2052079c10701e3 0x71c05086850136)) (q (w 0x4c4c980f30a86 0x1442e6854b0bb6 0xf9c1ab409b81e2 0x8440cc81270606) (w 0x16641de80ef002a 0xf8402885750b9a 0xb4c1178647052a 0x9bc0f8401585aa)))))) (q (q (q (q (q (w 0x15d41e886a506ae 0x191c14a83e100a2 0xb3a079c2d7045e 0x2a8c37b84f7080e) (w 0x1b2c07981030332 0x294274801d002a 0x191c02885cd0026 0x3c414a809b045e)) (q (w 0x142200ac0270a6a 0x1bc3c68457060a 0xa5404d82d7002a 0x84009802701e2) (w 0x2a422c884e802b 0x146402880c3011a 0xbc06c829500c2 0x54009827b009a))) (q (q (w 0xee4053409b804e 0x23403583bf0153 0x25c2fb802709f2 0x22d416781bd03e6) (w 0x89c08b857505d6 0x36414a809b065e 0x1734009802f04f6 0x38a046c01500a2)) (q (w 0x22d4167808d048e 0xcbc11382eb022e 0x36414a809b0666 0x1442dd85cd0aea) (w 0x54009802f004e 0xb6c49440158042 0x1b41eb408d8692 0x1e8a036c0510b32)))) (q (q (q (w 0x5c019814904d6 0xa04077846507ba 0x16642898517003a 0x8bc32380510b9a) (w 0x49c3c9403380da 0x26e4012406d8e0e 0x245c4db825f03e6 0x1c1c114402580da)) (q (w 0x152c2ed853f006a 0xa541f082570c5a 0x96012822f0c8e 0xce4192830f015d) (w 0x8bc32a854b0bb6 0x1b616a85ce806b 0x71c090803505a6 0x1d0c30f87410e92))) (q (q (w 0x4c27486eb0e7a 0x8bc32a80510b76 0x37a04dc027002a 0x3e43cc878d00de) (w 0xab42c7406f8136 0x152c2ed80130672 0xb0c019409b802a 0x1cec1a9867b08ea)) (q (w 0x1a6413786b5113e 0x4c367809b05ae 0x1d0c37580970bd2 0x1d243a080270c3e) (w 0x100c49d4033802a 0x136c24380fd08b6 0x26e4210846d0632 0x16fc168825f0d32))))) (q (q (q (w 0xab42c780a106ae 0x4c01380150066 0x4c27480248067 0x540198295042e) (w 0xcdc0164025804e 0x191c012804d0026 0xcdc557402d845e 0x11fc15783c703c2)) (q (w 0x1442ba80130056 0xb414a8025002a 0xcdc15681a68067 0x94098808f0026) (w 0x4e019802d002a 0x1442e685bb00dd 0x960098027002a 0x9c11786550139))) (q (q (w 0xb6012804d0026 0x174c17686150221 0x1e3406f8307038e 0x38407c86fb0f32) (w 0x134016829507c2 0x15d43238013004a 0x14411785bb0b9a 0x4e0108027002a)) (w 0x561e5827f07e9 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,810742502202130478),(5,20605366676720917908702815054700265506),(6,98967590600851),(7,9335047882586253582369),(9,1523767),(10,16174424110),(11,517972787932028935),(12,1072086298937728802744458010638),(14,86),(16,114),(20,14563565622),(21,138549069316129),(23,16979836961),(24,442401),(26,170159794741746027358635914324319280578592),(27,76473302833720013427794067),(28,282281462117727544507394940950),(29,1523798),(30,503673403180170672870044961926380521930766),(31,139100771688494),(34,130872344540039350153633817),(38,704545),(39,711652310115639350),(40,432),(41,1286198),(43,131952066846832),(44,10670751790),(45,276878198096094069708012885209620697684364234598924294),(46,15906463915),(47,15705268381),(48,8634058074994229567538),(49,1032474637155697984122497769489),(50,183632065593358),(51,8117540287063797440660),(52,16107331696),(54,487302960712060675306537977972070140919842),(56,3689560502618242146321),(57,264949393471234821048244518918),(58,517972787999858726),(60,17614299331203142851646336048474349597),(61,1751926095852224527),(63,166042362306595),(64,1139543212648317146),(66,61147023387113378019959293590521643042),(67,684626315781218328),(69,1085458779393286190),(70,9335151512112833700045),(71,87420772114478),(72,87420772081710),(73,6494010605554243780654),(74,1080925486978555926),(75,428),(76,11142198237931459846161),(79,76171219020335034714685486),(80,4026990624),(81,104580717454763505706319898),(82,16980517037),(83,1504330933032583182),(84,1504330933033639950),(85,4126125166682962754164105734556009662746296354),(86,104580717454739866206519322),(92,132507057750193),(93,6774572423133787505701352387002382),(95,132503701921838),(96,1441182120482643985),(100,103366643761299),(101,120960977551507),(103,1080992561147805795),(104,16174973137),(105,87421510361227),(106,16980517080),(107,19109822904841900322993826641530314778),(109,1841990940500246534),(116,465525387689586834457206067663668479442959),(125,128653464518689),(126,1769677),(127,62126433763345),(128,168799163673609464380221772162253975715868),(130,129207247388810),(133,563012083009683516),(134,4612203994514123972650),(135,10994750418568285085706),(136,1751918947952836614),(137,277330306792363168098576302114),(138,16979796113),(144,11142315362309238022189),(146,4612203991214515216415),(153,47834259308566),(154,14942272545964605792262),(155,1085496717980836020),(158,25840738099226),(159,255045873156951779398740230154),(160,96723363809133159824875552),(161,32438411845661),(166,129207314407563),(172,79168058810410),(173,17594266632214),(174,16980353224),(179,563008783400542234),(180,13356496671533005455402),(183,16175005841),(185,1288047087694594062),(186,1288047087694561294),(189,1139542662825083061),(194,10551929455767118389273),(195,14942074387581001416719),(197,14351814606019314769930),(200,711654513233231905),(208,810744701494034478),(209,94018043199622),(210,98416089710726),(213,95117554827398),(214,99515601338502),(216,1777868),(217,1139540462795325640),(219,2072784),(220,14698619082),(221,194620672491619),(230,9335047917221809381409),(231,6494019618801819115566),(236,1794193),(237,120407194689582),(240,1286289),(243,954878030572126241),(245,12618090917005437362198),(246,98968060395688),(259,10994736881380184383498),(260,132505916866772),(261,14765203601),(263,1085496717980688557),(265,129205167022126),(268,1053936882281431087),(277,1441184320109928477),(279,420),(282,108816532138533191453835302),(283,222846737750271085600548470799),(285,98967590625448),(286,9298240006267967332398),(287,53194765430097064021450774),(292,1360149213027319846),(296,97318256042030),(297,97318255845422),(298,12618036865013211652127),(299,416),(300,9298212941230567546955),(301,96768164479022),(302,14832853192),(308,58830449360938),(311,16174522521),(316,9039958558289265844311),(318,132503030800430),(319,132503030603822),(323,25840670990362),(325,1058470171876868139),(327,76167639856494208654589984),(332,1378133375638200343),(333,886458763679773548573985464342),(335,7870515857367744014935588197384224),(336,12081062034),(339,1441182670641324064),(342,1974429),(344,139102986330258),(345,13355960682153648021546),(346,96768432914478),(347,792727002435403815),(364,14698373277),(367,1085466478256726062),(368,648566177244897306),(371,3691241495),(378,1540350377290588182),(389,11437499269896189689875),(395,247614305093047990154204168202),(396,16175030425),(397,2515266397298923014271456770277404),(402,3758489632),(403,9335137990317962666160),(404,76170960693819721980370974),(411,1974491),(412,175925887434784),(414,1441214006856851488),(416,85215305531423),(417,34155843964615892427595790),(418,26391433445407),(419,1058448727440834699),(421,24025686051),(422,916177787546131378791088799762),(424,2072721),(425,14698094737),(426,1085454381883727902),(427,4026925088),(437,131951999451169),(439,5755649893065363292191),(444,16443138194),(448,56630687907854),(450,14161445043),(454,72541378996580017582235678),(455,121510666264714),(457,752164366870962246),(462,12415533088),(464,8634058074444004016170),(465,53175408126124311449108911534423597103),(477,58830448975883),(481,842268248410013742),(482,86871620321313),(489,981814407728455702),(493,83016886444082),(497,132505111175214),(502,10552186184589136625695),(507,1625818158386462726),(508,1053962719663898762),(509,166029410197518),(510,6936818032266620067982),(511,442396),(512,11878760480),(516,1540317939885596754),(519,1540278906820018198),(523,93694961001327506592374815),(525,1711436585126035516),(527,2028377149487147582856308617043978),(531,1558296054712647754),(532,981868287690743863),(533,508939745322287121),(536,84122371326006),(541,202317723639856),(550,128657558593683),(551,2150190451166623591223145204506647),(555,132497996480536),(558,62126165450784),(559,9335133450979777060892),(560,130869909538296972857040910),(561,62125561348127),(562,10551929453568162258958),(563,25840670990358),(571,10604445719),(572,227),(573,644076876033875985),(575,138554639630366),(578,102814673100846),(579,87421443170350),(580,765704855117422638),(581,8670987648018592907310),(585,716152614697680912),(591,87421241925678),(593,981886976972283931),(595,846779545893888046),(597,8080516174183534911534),(598,87421510311982),(600,8855148803290573307934),(602,17594266599438),(603,8633918497493259206703),(604,87421510361134),(610,13577366650333239574575),(611,1058448728715903022),(614,1062978719843835950),(616,424),(618,716157013416009774),(619,72846451538343741617324062),(622,1099005866924220569),(623,1080950775276232734),(624,1080994218401956027),(626,1135037413930541228),(627,15828288263189386944534),(630,842267148361449518),(635,517972787932479526),(636,93469629595694),(637,86868264083471),(638,702640715096104976),(647,32989308665882),(648,24832065637),(668,842260551895662620),(670,129207784521837),(672,26391433527334),(674,463901001410535438),(675,1441214007192444960),(677,413),(685,30789479956497),(686,463901001343385614),(688,11806479219253095694365),(690,14315123789751604543522),(691,517964540790104090),(697,3514655),(700,175925887369248),(704,508963388580306958),(706,1049437680767467574),(708,1080950779504091151),(712,86868264411159),(716,3547423),(717,2271877479334687806636249575604240),(720,3187043),(723,3186987),(726,1657386792527724591),(728,121509457936414),(733,3547439),(735,32989040082969),(738,123323641973908741550309414),(742,3547447),(743,59485224696296469153607600217912557602),(746,517973337956999210),(748,711649014735487006),(750,16175038609),(751,321),(752,3547457),(753,3318099),(755,80273610948710),(756,3514715),(763,3514703),(766,1080944184179867760),(771,3514711),(775,3416411),(779,1053922586415644778),(781,1612345298024603689),(784,128650578780214),(785,3481959),(790,3416427),(791,3481963),(795,10551929453568162258970),(801,1837530227665338408),(802,3416435),(803,3449203),(804,563012083009585200),(810,3449191),(817,119852807610407),(826,13490135185),(833,916146359275120907338318757918),(842,684627416971264024),(866,14315231909132372639788),(869,1139543208419901470),(884,80273610948662),(887,842260551895662682),(888,539769061058762446553242501160),(934,9298244509318241558704),(977,68722698223645),(982,9298001285247925452954),(985,11142297321521979711530),(986,1441214006924009504),(1003,3449143),(1009,3481903),(1010,85772108693537),(1015,2028466291749552949036331521163270),(1018,3416445),(1021,102815008759955),(1038,8633787858466026315806),(1042,83572547854352),(1046,9298244509318241452204),(1047,86865042857999),(1048,711652309847171095),(1053,62126433886240),(1058,13208332681418425950255),(1059,129207784136843),(1066,98416425255046),(1071,86441553801710807428620317),(1075,131951059410991),(1084,1914056233065988110),(1091,8855419025868774957083),(1094,14765629585),(1100,1441220603993653277),(1102,13356005721448725102666),(1103,12765709907790410276893),(1112,247605539200129040543652315146),(1118,15906570445),(1123,98416962257043),(1126,1288047087694594065),(1143,119852807479319),(1146,995412625906122888),(1151,1139543212648112304),(1159,102815746965650),(1164,76171182131347189529133243),(1167,1053963273782329548),(1168,65289816507438526236926088),(1175,139102986395829),(1186,648596970684858415),(1193,14315123789751940145186),(1197,14905419600110645796898),(1199,102816485294234),(1200,98967590600758),(1205,102815008792718),(1209,1058470171877130378),(1211,104581381609640741120475162),(1218,108203104088588605979025455),(1221,11031603344631304355874),(1228,986404327542382734),(1230,10201784459),(1233,129207784546474),(1234,86871082655759),(1244,1135039612953428137),(1252,86867257647134),(1253,810742502202261534),(1258,1053962723422060682),(1266,1135026967362044060),(1268,9335151511563211866284),(1279,8892141388778314014750),(1281,139104060137653),(1283,1085482419764977679),(1295,119860794843274),(1297,138546787311687),(1304,139104060399804),(1309,1053963273580929162),(1317,1139513522210095258),(1318,810742502202212376),(1322,86871888756769),(1324,83566574952471),(1326,10200801303),(1329,11437373169657520111647),(1344,747805852612901954708832616486),(1353,1134993977180651535),(1361,203417369329699),(1364,76171219020328988810018988),(1366,981870490875019297),(1368,86871888822305),(1371,14020088508102268911645),(1380,79167991635984),(1383,131948911910951),(1398,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x35a012c26f14a9 0xa9403c40278c36 0x143c050821f04e2 0x46c182814306ae) (w 0xce1558084805b 0x602037c01300b1 0x11cc0134079811e 0x46c11583050c46)) (q (w 0x1acc26885db005a 0x1b34029872d0a96 0x4c39086e70e52 0x9e03780130e62) (w 0xe4170835314b9 0x14c359803b0236 0x4c39086e70d9a 0x4c39680270846))) (q (q (w 0xb40b38430804f 0xc142158679009e 0x14c39384a30d66 0x1c8439486cd0e62) (w 0x82a013c0270026 0x9a016c6750b62 0xc1441d402780de 0x1cc439080530d66)) (q (w 0x4c01880270026 0xa94466859a804f 0x143c2cc821f03ba 0x1440a180a106ae) (w 0x1ca4359811b060a 0x13a400987210dce 0xe6013826f004e 0x9bc009836f0e41)))) (q (q (q (w 0x1a5a01cc039004e 0x1c8402986b3030a 0xe402885990026 0xc400986cd0076) (w 0x7ac35140398026 0x139c04b403b8d3a 0xe60378038809f 0x19e2037c2ad004d)) (q (w 0xc141ab826502de 0x1c8401880290d66 0xe403780270026 0x1e6451184f68027) (w 0x4c01040278f26 0xac201cc2e30027 0x1be009890f085e 0x1bc06480cd006d))) (q (q (w 0xde44f440378026 0x12141c289d480df 0x216009895f05fa 0x4a047c10d0dc5) (w 0xc7c009409b853a 0x2be1098012813b 0x4a061c1530025 0x51400940d782a2)) (q (w 0x37e0a7801281b3 0x4a070c14b0025 0x51c00940e38272 0x3ce17b801281e3) (w 0x4a07cc2fb0025 0xc8c009410385f2 0x42617e8012820f 0x4a08cc039040d))))) (q (q (q (q (w 0xbcc009411b8642 0x48e3fd8012823f 0x4a093c6ef0025 0x25ac0094129925e) (w 0x32606480128257 0x4a096c9190025 0x122c009412f890a 0x4e601c82988263)) (q (w 0x4a09dc3c30025 0xe445841439406 0x51e01c8a80828b 0x4a0a4ca4b0025) (w 0x12ac009414b894e 0x54601c831a829f 0x4a0a9c039046d 0x1eb400941558a72))) (q (q (w 0x57e25b801282af 0x4a0b0c4c70025 0x27c0094163899a 0x5961a38012813f) (w 0x4a0b5c4e10025 0x243c009416f87fa 0x5de107801282e3 0x4a0bcc2d90025)) (q (w 0xfc0094185847a 0x6564af8012807f 0x43a0cbc4ed0025 0x2fc009410f8072) (w 0x2fe01c80e88027 0x402074c039089d 0x3fc33c40398072 0x188428b40ff8e62)))) (q (q (q (w 0x2d607380b5016e 0x1194167806b056d 0x2de2e6859901de 0x140c065839f123d) (w 0x3413e84a1064e 0x22a065c1030292 0x1cbc374835b0726 0xb840ad86370b22)) (q (w 0x1cd2045c0510b32 0x4c2080c72d021a 0x1bc0794199908e 0x4bc098406f8192) (w 0x40a064c4790332 0x46c0a541318512 0x59c093400d801a 0x5c208dc11702aa))) (q (q (w 0x52e0578161118e 0x10e425e85670741 0x1a094c1290286 0x4ec15a84f903ca) (w 0x28ec21a413b832a 0x34455482088287 0x1b6c04786dc82ab 0x1ddc0868770811f)) (q (w 0x1b520b3c7730ede 0x66e36d86dd0566 0x1acc39a83150af1 0x4741ff419f80a6) (w 0x12d40b9846511de 0x47604b8573003a 0x1cbc359889f0e69 0x1cc2029c72700a6)))))) (q (q (q (q (q (w 0x1b7a080c72f0202 0x434342408f811e 0xd4c54986890d0e 0x5cc0ad88cd14b2) (w 0x40404780970ae6 0x67e2ef819e821b 0x12ec0b1842f0171 0x11da05cc0af029e)) (q (w 0x45c170815b06a6 0x454029414f803a 0xb840ad863708ee 0x7404b85e90ae6) (w 0x17c0f38470834f 0x496092879280bf 0x5600a80250789 0x612012c3290db5))) (q (q (w 0x58425d8163006e 0x9541f64037815e 0x50c2238101003a 0x181c2b9842106a6) (w 0x4bc4ea83cf012e 0x11e401b808503e6 0x1044204801c82c3 0x54c55b878c82c7)) (q (w 0x2c40348a2306b6 0x5d400e83f9081e 0x108c0b08a5902b6 0x191455185730fea) (w 0x111c080843904ae 0x58c0a1808503e6 0x25c30389d5079e 0x23c23c8037025e)))) (q (q (q (w 0x7cc0b18143088e 0x181c4ea8085079e 0x4bc23c8037012e 0x6c42364037866e) (w 0x2bc25d89a3085e 0x1740dc88bc815f 0x28c4086405d82d6 0x45c0f9811f00ba)) (q (w 0x17623c8037015e 0x1762080c14f006d 0x4044e584b10912 0xfc03782ff013a) (w 0xdc05780c301ae 0x51202ec05d08f2 0x2274169826d0096 0x207419e88990f46))) (q (q (w 0x23c36f86e30d5a 0x1b5c36d86cd0dba 0x18b42f0805d029e 0x11e4057825700a2) (w 0x27a025c03701b2 0x1e8c246825f092a 0x1ab44e48623103a 0x134436d86cb0dc6)) (q (w 0x4c05c801d0116 0x36406b80c30096 0xde23c8037022e 0x27a2025c2ff0261) (w 0x1a0202ec10304f2 0x117c139811510be 0x16fc1ab88870076 0x3bc02e82ff020e))))) (q (q (q (q (w 0x5a40cd801d034e 0x15cc12b862d03e6 0xdc06480970c0e 0x2dc1e9405d807e) (w 0x69c08e825f02da 0xbfc00e868306ae 0x17408480f90512 0x32412b864500a2)) (q (w 0x4943c6405d806e 0x2da045c16703d6 0x3e414482ff0802 0x22c0f980510212) (w 0x181c307805301de 0x95c02e801d012e 0x17401280370192 0x28a02ec0370192))) (q (q (w 0x95c307801d034e 0x17408b80370192 0x14bc296808c80bb 0x174045c0d50362) (w 0x40c15d8404811b 0x14ac002828907d2 0x26e404981a1047e 0xf2c0688013013e)) (q (w 0x5b412b860f00a6 0x234064811d034e 0xea002c03700ba 0x1c022852909ba) (w 0x1e13e84ff04a2 0x40c088829f004d 0xa2414b81bd0872 0x96c0028011033a)))) (q (q (q (w 0x1c4dc8093047e 0x1040b6806b0276 0x4c0d3811d00a6 0x25c30387f50c1e) (w 0x144400e80510bc2 0x32412b8645011a 0x1741e580d1006e 0xd2c3d180be800b)) (q (w 0x97c13f8a9307da 0x1423584e50a0a 0x25c30385730026 0x13c20884d10c46) (w 0x9408e81a702da 0x174046801d0192 0x940d38117006e 0x1601b808d0192))) (q (q (w 0x82003c1f301f1 0x61402f4005800a 0xcdc23681cd0886 0x97444681908023) (w 0x4420e84210362 0xcc4085401182f2 0xdac07d802b0c92 0x10e423883b9005e)) (q (w 0x44064801508da 0x13a00ac00508f2 0x44208842108ee 0x140268479002a) (w 0x16042fe40058042 0x1ac04884930bce 0x37c0ed817f089a 0x179c23d85fc8023))))))) (q (q (q (q (q (q (w 0x121c256817f0926 0x52c00240158246 0x9406f8198804b 0x42012c00508f2) (w 0x94002801d0632 0x15e42df8086804f 0xbe008801c8057 0xba01bc99d00f1)) (q (w 0x552017c005004a 0x32c129882d0a5e 0xfe4066899907ca 0xdc4ea8013010a) (w 0x9e0128005004e 0x12c1ed402f805e 0x37401d82d70b7e 0x65c0b480910306))) (q (q (w 0x181c00e817103e6 0xbc268862f012e 0x3fa01bc005004a 0x37417f803b0b7e) (w 0x25c303818302de 0xbfc01581688083 0x1784084810303e6 0xae268862f00a2)) (q (w 0x1ac01582890079 0x12e401b80690082 0x8bc32380970bee 0x74012802f002a) (w 0x3e200ac021000a 0x12b40d681970656 0x108409184d501aa 0x16fc01d402b855a)))) (q (q (q (w 0x60c0b780dd05fe 0x52201ec0970c0e 0xee41f1800d0136 0x9404b85f7014e) (w 0x1a941628074801b 0xce424a803b0d46 0x94c17f874d0b7e 0x25c30381090206)) (q (w 0x26e2020c0510bc2 0x10404d81ed05be 0x16401e806b001a 0x84017801d006e) (w 0x5400980250056 0x159c093400d800a 0x108423684870872 0x13040314013822e))) (q (q (w 0x1dcc3b8868106fe 0x8942b381510de2 0xb5c23683250872 0x104420a84130b7e) (w 0xee406e804f0076 0x95c0db83510302 0xa3429a80970c0e 0x14640ea8061033a)) (q (w 0x47c09489e90476 0x25c2f480ad03e6 0x8bc3238511022e 0x34012801301be) (w 0x5601f8005003a 0x293434a825f039d 0xbfc04e85bf0af2 0xae02885e100de))))) (q (q (q (q (w 0xac0cb80910029 0x2b407880e1007e 0x37c08b80970bd2 0x7400680250026) (w 0x9645764015800a 0x10a444c402b8ace 0x17a401587770d72 0xbe02885e1012e)) (q (w 0x4c017808b0029 0x38c08b801d015a 0x3406f80970bd2 0x360108005004a) (w 0x7406f80270021 0x11c2008c025000a 0x7402784110152 0x8406e80970bee))) (q (q (w 0x140be817f00d6 0x11b200ac0250022 0x127c21c80dd05ea 0x4c55687e50ace) (w 0x840718117003a 0x25c303800d002a 0x13ea002c0050022 0x36133824b0f66)) (q (w 0x4625a80e902e5 0x12009c0830a89 0x262c0a3401588c6 0x1eca013c221004b) (w 0x1b6c3668037800e 0x20ec13382ff002a 0x5600284d10fc6 0xf6111898b021d)))) (q (q (q (w 0x15cc01fc5890021 0x1cc436f86ff012e 0x129400a80050f1e 0x3b418680728083) (w 0x2540508263016a 0x4840558039064a 0x19143f186230016 0x1e5412b84d109ee)) (q (w 0x1e3c5678041019e 0x1bfc3c086df0e62 0x560028535002a 0x1c26887e30019) (w 0xd0a003c83b05fe 0x1b9c394800d905e 0x462003c0070073 0xc3c2b280430b4e))) (q (q (w 0xcf4124824d0626 0x1b8c0e382671076 0x1b1c36b86db0d9a 0x13442ed87e3000e) (w 0x1e4a003c4a50a96 0xbfc01b878d0066 0x99c41d845d00fe 0x13443f1854b0c72)) (q (w 0xeac44e40338072 0x71c40e84f7098a 0x1b6c36686dd0dc6 0x152c31686390066) (w 0xb22003c00704ae 0xfa019c28d05a6 0xde36f86ff094a 0x1e54090806d0069)))))) (q (q (q (q (q (w 0x1f5c0198037019e 0x8bc2b987e30c46 0x1e74567809709a2 0x1bfc3c087310f1e) (w 0x1e0028015000e 0x1af200ac1f30211 0x140e38ac903c2 0x9241448014806b)) (q (w 0x6240c78035059e 0x1f8c018804d01de 0x1411787d709a2 0x2640168672802b) (w 0x10c348803d0b5a 0x92412682d705aa 0x71c1d182670066 0x5436386d70db6))) (q (q (w 0x176c1b58031094a 0x13443f1854b0c72 0x56002822f0fae 0xa5c03e807301f5) (w 0x924167824d05aa 0x10ec01a8a630066 0x3bc1338189031e 0x18e4018804d000a)) (q (w 0x1f5c26887e30a96 0x272427b4035845e 0x1b6c01bc6dd038e 0x1340028015006a) (w 0xe6003836b0062 0x6cc1a2825f11fd 0x4dc26980810d96 0x119a01ec00502ee)))) (q (q (q (w 0x444362403f85ce 0x175413481c9072a 0x10626887e3049e 0x13dc11a835f07ed) (w 0x98c13080410482 0x20c1a280b30776 0x1884397828708ce 0x13a401f86e70e5a)) (q (w 0x10626886230a6a 0xf402080a50d95 0xf601c8479000a 0x25c2b983fb0021) (w 0x20c008c4d10fc6 0x93c02381188083 0x7fc06d85c48087 0x157405a80ed03be))) (q (q (w 0x8bc32384b50a8a 0x134431181c7091e 0x1062528040808b 0x19201fc03f0009) (w 0x7cc26b84bb0772 0x1b6c2a2855d04be 0x27fc50384d6808f 0x25c2fb8047134a)) (q (w 0x1423c8039007e 0x442398044807f 0x20c26887e307f6 0x116002801189d2) (w 0x25c2b984650ec1 0x1160028083008a 0x15740ef81f70225 0x272400e40478a8a))))) (q (q (q (q (w 0x1b6c40e88450097 0xfc2688623008a 0x141a01fc039000a 0x144230825f0796) (w 0x1b9c39480710cf2 0x13a40bb8585105e 0x4e415340458d9a 0x87409f851d0a26)) (q (w 0x191c2a585db0e52 0x72400085c1045e 0x97c00c40018dce 0x1ca437389611372) (w 0x77c06d86428033 0x1d4126801b06d2 0x400c401b89ee 0x5cc05a83bb0036))) (q (q (w 0x1cd437384e9096a 0x1f8c04b857300a2 0x1cb4117864709a2 0x114417872f0c42) (w 0x1401e803f0d9a 0x1512000c03908f2 0x63422b40198666 0x20c00c403d8312)) (q (w 0xc407781c7059a 0x1411787d7009a 0x660008039007a 0x11e40bb86cb08fd) (w 0xc400c86db006e 0xe40028001009a 0xb5401382488003 0x66133883b0f6a)))) (q (q (q (w 0x1ca4366800d0e61 0x7cc0ca400d8dce 0xde0e38540804f 0x1201cc87909a1) (w 0xd3201fc6db068a 0x5cc07382c7026a 0x71412284b508ca 0x191c04b85730bc6)) (q (w 0x62c1854045845e 0x1141278077030e 0x134411787e30fae 0x256c4a985a10376) (w 0x41518005007e 0x1b6c3bc86f7094a 0xc2a01fc001004e 0x10401f404581ce))) (q (q (w 0x9c01b4041800a 0x7201bc005004f 0x1ec14b82cf01d6 0x254c0ca81f30aba) (w 0x71c00082a3006e 0x1401f822f0fae 0xde02086d70d8e 0x1b34394882f08c1)) (q (w 0x7201fc00500a2 0x4fc02480418702 0x10c3968729000a 0x129425a81730166) (w 0x13443f180970ae6 0x9842d3882f000a 0x4151803f12a6 0xdc36687290dce)))))))) (q (q (q (q (q (q (w 0x6fc20f4037800a 0x93425a81f703fe 0x20c26887e30072 0x1de437b82a3000a) (w 0x15cc232801c807f 0x1140c34043812e 0xfc4ad8043048a 0x8bc3eb80010546)) (q (w 0x1b6c3bc86f7000a 0x13da01fc0370f1a 0x20c021c6dd0096 0x1401f81c70a8a) (w 0x9842e74045806e 0x1b1c36b881d04c6 0x415180450022 0x1344311800709d2))) (q (q (w 0x1401f81c7006e 0x7dc05a813e8023 0xe412684b503fe 0x8bc32384d10fc6) (w 0x6c130813e807f 0x1ca437384e90546 0x5cc01f80b50776 0x15cc151882f096a)) (q (w 0x191c26887e3012e 0x1b343968729045e 0xdc008872f0c42 0x1e0008005000e) (w 0x4600280130079 0x1400880270db5 0x4600080070062 0x71c11787d7082d)))) (q (q (q (w 0xc40268005007a 0xd5423b4013800e 0x8bc33987d7059a 0x1b6c0e382650666) (w 0x1c01880050026 0x5400340118022 0xd43c740138022 0x1c00880130db6)) (q (w 0x1c01380308027 0x600980050002 0x1f5c01884170099 0x71c00084df045e) (w 0x4400380310026 0xa1c3664001800a 0x141a08000800f 0x12ec1bd80408023))) (q (q (w 0x1b6c23c855d03e6 0x103a009c011000a 0xd5441840158536 0x7436d89c9002a) (w 0x188c3eb8013134a 0x25c268822f0c0e 0x1400380050022 0x92009c001022e)) (q (w 0x151c133833d0626 0x1b8c36f81c70066 0x4436386d70db6 0x1f8c2a585db094a) (w 0x4c11787d709a2 0x14009800d000a 0x1b7c0bb86ca801b 0x1f8c3eb80330032))))) (q (q (q (q (w 0x152c268822f0bb6 0x71c36b86c7094a 0x11e400280110db6 0xd04366400d801a) (w 0x360068001000a 0x4436d81c70085 0x13da006c005001a 0x78c02d400b8016)) (q (w 0x191c00b8243064a 0x7dc1178655130a 0x17340e380330016 0x99c023400b80a2) (w 0x16ec019800b049a 0x26141b480510b9a 0x71c27b822f0caa 0x45c00680068017))) (q (q (w 0x5ea003c0050002 0xe5c213400d813a 0xd7418b87ef0176 0x45c09e80048023) (w 0x2952000c0070002 0xc2009cab1005a 0x1400981e1071a 0x5600086db000e)) (q (w 0x1c00a82ad0025 0x68c0b840018002 0x5f40118944800f 0x21540c1401382fe) (w 0x86200ac005128a 0x57c0b882a1036a 0x66044817e802f 0x1aac35385610d1d)))) (q (q (q (w 0x1a00dc14105ae 0x2a003c00102ca 0x1a94351869308e6 0x1540b8400b8d3e) (w 0x7640094017802e 0x96000814d000a 0x10e42ee826700ad 0x4cc0248010804f)) (q (w 0x104c1ec8567084e 0x9c02786630076 0x191c1fd824f0a22 0x17dc30385e90b76) (w 0xe404b8051045e 0x7cc06e801d0162 0x5fc42a806b0212 0x1c012800502fa))) (q (q (w 0x219a008c00102ca 0x9e23c81590102 0x19c104402d800a 0xe3c29e841a8067) (w 0x104443380330872 0x196c23c804f02b2 0x2f406380dd0a96 0xb40ab8005051e)) (q (w 0x5bc08482ff03e6 0x444a280150306 0x140038165003a 0x2512008c0250002) (w 0x4ac002816503c2 0xb32008c0110002 0x13f434640159592 0x60a012c55b0142)))))) (q (q (q (q (q (w 0x4400080f7002e 0x3140af402d800a 0x14000800902fa 0x2092008c011005a) (w 0xb60ac802504ca 0x6400180130009 0x5a001c0010022 0x48c0be80f5000e)) (q (w 0x1e002800102fe 0x64c35e40038006 0x140f0855d0d46 0x7cc018800700d6) (w 0x8c06988550212 0x4001817d02fe 0x140b289448007 0xc0be817f0046))) (q (q (w 0x2400b40078002 0x5fc0118005128a 0x1c001800102fa 0x6b419580f28007) (w 0x3840d281ab0346 0x400180f101c6 0xf2c50f812c800f 0x13c208847101fa)) (q (w 0x2240c0801d01ba 0x3841a88479000e 0x26000800301be 0xc07080df0209) (w 0x7cc01340118002 0xc06f80050022 0xa2c01340118002 0x7cc016401388f2)))) (q (q (q (w 0x4c23c87e512e6 0x38c06f80e1000a 0x4e00480010006 0x178400d80ad0039) (w 0x38c04b80510bd2 0x2ab200bc11701be 0xa200cc04d0056 0xf2c238801d005e)) (q (w 0x25c2f48019002e 0xd4407180df022e 0x4c0008003000a 0xb5c0728014802f) (w 0x74056800b0182 0x38c00b87e50a6a 0x17a402885cd0bc2 0x406f8013012e))) (q (q (w 0x2e0028003022e 0x9940cf802f0039 0x45c0058025104a 0x1f94002801301be) (w 0x400180e3002e 0x2600480108017 0x3d40c0801f11e9 0x2400389e50023)) (q (w 0x38c06f842108da 0x1e000800b0006 0x341b9839d1241 0x11440ae800f10ce) (w 0x10840db846d01aa 0x1c000800301c6 0x160058115000a 0x3c4070811b0c2d))))) (q (w 0x10e42f489770022 0x108423689e5012e 0xc06f80e3022e 0x1400380010016) (w 0x42 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h60 h61 h80 h95 h96 h97 h112 h123 h124 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1043,(R u98 Z2160 98),Z3718⟩,⟨(R u39 Z319 39),Z1224,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨Z595,(R u32 Z1501 32),(R (R Z2906 u119 119) u128 128),Z4010⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1860,Z3399,Z4145⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1081 18),(R u124 (R u112 Z2268 112) 124),Z3787⟩,⟨Z378,(R (R Z1285 u91 91) u121 121),(R u124 Z2691 124),Z3933⟩,⟨Z628,Z1535,(R Z2989 u60 60),(R Z4034 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1942 98),Z3493,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1130,Z2339,Z3832⟩,⟨(R u65 Z440 65),Z1343,Z2756,Z3957⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),(R Z3200 u61 61),(R Z4059 u115 115)⟩,⟨Z924,(R u39 Z2021 39),Z3559,Z924⟩⟩,⟨⟨Z261,(R u32 Z1184 32),(R u63 Z2398 63),Z3880⟩,⟨Z518,(R (R Z1441 u91 91) u96 96),Z2800,(R Z3978 u121 121)⟩,⟨Z704,Z1766,Z3318,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u18 Z984 18),Z2086,Z3619,(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1051,(R Z2191 u59 59),Z3724⟩,⟨Z331,Z1235,(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨Z607,Z1507,(R Z2911 u128 128),Z4016⟩,⟨(R u32 Z780 32),Z1872,Z3447,Z4151⟩⟩,⟨⟨Z139,(R u18 Z1089 18),(R Z2299 u61 61),Z3800⟩,⟨(R Z400 u80 80),(R u18 Z1297 18),(R (R Z2721 u55 55) u61 61),(R Z3937 u121 121)⟩,⟨Z633,(R Z1547 u96 96),(R u124 Z3007 124),(R Z4042 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),Z3505,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1151 u31 31) u55 55),(R u112 Z2359 112),Z3840⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2767,Z3962⟩,⟨Z657,(R u98 Z1735 98),Z3223,Z4064⟩,⟨Z936,(R u112 Z2055 112),Z3575,Z936⟩⟩,⟨⟨(R Z296 u66 66),Z1192,(R u112 Z2472 112),Z3884⟩,⟨Z525,Z1464,Z2859,(R Z3984 u91 91)⟩,⟨(R Z721 u80 80),(R u34 Z1802 34),Z3325,(R Z4123 u107 107)⟩,⟨(R u82 Z1000 82),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3639,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨Z88,Z1063,Z2223,Z3739⟩,⟨Z343,Z1245,(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨(R Z614 u80 80),(R u32 Z1514 32),(R (R Z2933 u59 59) u61 61),Z4024⟩,⟨Z788,(R (R Z1901 u97 97) u103 103),Z3462,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨Z172,(R u82 Z1103 82),(R (R Z2323 u111 111) u125 125),Z3810⟩,⟨Z406,(R u82 Z1319 82),Z2736,Z3943⟩,⟨Z640,(R u32 Z1620 32),(R u124 Z3111 124),(R Z4046 u91 91)⟩,⟨(R u82 Z907 82),(R (R u39 Z1979 39) u55 55),Z3525,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1156,(R u112 Z2367 112),Z3849⟩,⟨Z460,Z1394,Z2779,Z3967⟩,⟨Z663,(R u98 Z1740 98),(R (R Z3227 u125 125) u128 128),(R Z4091 u115 115)⟩,⟨(R (R Z965 u91 91) u115 115),Z2065,Z3591,(R (R Z965 u91 91) u115 115)⟩⟩,⟨⟨Z308,(R u32 Z1200 32),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3896⟩,⟨Z532,(R (R Z1473 u31 31) u61 61),(R Z2880 u55 55),Z3997⟩,⟨(R Z747 u31 31),(R u98 Z1837 98),Z3335,Z4128⟩,⟨(R u82 Z1012 82),(R u34 Z2125 34),Z3682,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1072,(R u124 (R u112 Z2261 112) 124),Z3765⟩,⟨Z362,Z1256,Z2654,Z3924⟩,⟨Z619,Z1520,Z2965,Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),Z1929,Z3467,Z4161⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1115 82),Z2329,Z3826⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨Z647,(R u32 (R Z1629 u31 31) 32),Z3195,(R Z4054 u107 107)⟩,⟨(R u82 Z914 82),Z2011,Z3542,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1179 u95 95) u119 119),(R u112 Z2371 112),Z3868⟩,⟨(R Z510 u66 66),(R u32 Z1406 32),Z2787,Z3974⟩,⟨Z679,(R u39 Z1752 39),(R u63 Z3266 63),Z4101⟩,⟨(R u18 Z972 18),Z2076,Z3613,(R u18 Z972 18)⟩⟩,⟨⟨(R u39 Z315 39),Z1212,(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z3901 u91 91)⟩,⟨Z568,(R (R Z1496 u95 95) u125 125),Z2897,(R Z4006 u115 115)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1841 98),Z3357,(R Z4141 u115 115)⟩,⟨Z1032,(R u98 Z2148 98),Z3688,Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1044,(R u98 Z2161 98),Z3719⟩,⟨(R u39 Z320 39),Z1227,(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨Z599,(R u32 Z1502 32),(R (R Z2907 u119 119) u128 128),(R Z4011 u121 121)⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1866 39),Z3439,Z4146⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1083 18),Z2276,Z3789⟩,⟨Z379,Z1288,(R Z2696 u115 115),(R Z3934 u115 115)⟩,⟨Z630,Z1536,(R Z2991 u60 60),(R Z4036 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1943 98),Z3495,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1132,(R u112 Z2356 112),Z3833⟩,⟨(R u65 Z443 65),Z1344,Z2757,(R Z3958 u121 121)⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),(R Z3201 u61 61),Z4060⟩,⟨Z926,(R u112 Z2051 112),Z3560,Z926⟩⟩,⟨⟨Z262,(R u32 Z1187 32),(R u63 (R u39 Z2399 39) 63),Z3881⟩,⟨Z519,Z1447,Z2802,Z3980⟩,⟨Z716,(R (R (R (R Z1793 u97 97) u103 103) u107 107) u115 115),Z3321,(R Z4119 u107 107)⟩,⟨(R u18 Z985 18),Z2089,Z3620,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1052,(R Z2193 u59 59),Z3725⟩,⟨Z332,Z1236,(R u98 (R u82 Z2587 82) 98),(R Z3915 u121 121)⟩,⟨Z611,Z1510,Z2921,(R Z4017 u91 91)⟩,⟨Z782,Z1886,Z3451,Z4152⟩⟩,⟨⟨Z146,(R u18 Z1093 18),(R Z2300 u61 61),Z3801⟩,⟨(R Z401 u80 80),(R u18 Z1299 18),(R (R Z2722 u55 55) u61 61),Z3939⟩,⟨Z634,(R Z1552 u96 96),(R u124 (R u123 Z3099 123) 124),(R Z4043 u91 91)⟩,⟨(R u82 Z902 82),(R u39 Z1959 39),Z3517,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1153 u31 31) u55 55),Z2361,Z3842⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),Z2768,Z3963⟩,⟨Z658,(R u98 Z1736 98),(R (R Z3224 u125 125) u128 128),(R Z4081 u107 107)⟩,⟨Z937,(R u112 Z2057 112),Z3578,Z937⟩⟩,⟨⟨Z300,(R u32 Z1196 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3885⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),Z2871,Z3985⟩,⟨(R Z723 u80 80),(R u34 Z1811 34),Z3327,Z4125⟩,⟨(R u82 Z1007 82),Z2117,Z3641,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1064,Z2227,Z3741⟩,⟨(R Z348 u103 103),Z1247,(R (R Z2620 u55 55) u59 59),Z3920⟩,⟨(R Z616 u80 80),(R u32 Z1515 32),(R (R Z2934 u59 59) u61 61),Z4026⟩,⟨(R u32 Z789 32),Z1905,Z3463,(R Z4157 u115 115)⟩⟩,⟨⟨Z176,(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),Z3813⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R (R Z2747 u119 119) u125 125),(R Z3944 u91 91)⟩,⟨Z643,(R u32 Z1623 32),(R (R u124 Z3123 124) u128 128),(R (R Z4047 u91 91) u121 121)⟩,⟨(R u82 Z909 82),(R (R u39 Z1982 39) u55 55),Z3536,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1158,(R u112 Z2368 112),Z3854⟩,⟨Z472,(R u32 Z1395 32),Z2781,(R Z3970 u107 107)⟩,⟨Z664,(R u98 Z1742 98),(R Z3229 u128 128),Z4093⟩,⟨(R (R Z967 u91 91) u115 115),Z2067,Z3595,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨(R u39 Z309 39),(R u32 Z1202 32),Z2499,Z3897⟩,⟨Z539,Z1481,(R Z2881 u55 55),Z3998⟩,⟨(R Z748 u31 31),(R u98 Z1838 98),Z3337,Z4129⟩,⟨Z1023,(R u34 Z2131 34),Z3683,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1074,(R u112 Z2262 112),Z3773⟩,⟨Z373,Z1260,(R Z2671 u60 60),(R Z3929 u107 107)⟩,⟨Z621,Z1525,Z2971,Z4030⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),Z3488,(R Z4162 u121 121)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1119 82),Z2335,Z3827⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),(R (R Z2752 u119 119) u125 125),Z3954⟩,⟨Z648,(R u32 (R Z1630 u31 31) 32),Z3196,Z4055⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2014 39),Z3543,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1180 u95 95) u119 119),Z2380,Z3873⟩,⟨(R Z511 u66 66),(R u32 Z1411 32),Z2793,(R Z3975 u115 115)⟩,⟨Z691,(R u39 Z1763 39),(R u63 (R u32 Z3268 32) 63),(R Z4114 u107 107)⟩,⟨(R u18 Z974 18),Z2077,Z3614,(R u18 Z974 18)⟩⟩,⟨⟨(R u39 Z316 39),Z1214,Z2541,Z3902⟩,⟨Z573,(R (R Z1497 u95 95) u125 125),Z2898,Z4007⟩,⟨(R (R Z772 u80 80) u111 111),Z1852,Z3378,(R Z4142 u115 115)⟩,⟨Z1037,(R u98 Z2154 98),Z3703,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1046,Z2166,Z3721⟩,⟨Z328,(R Z1229 u96 96),(R u98 (R u82 Z2577 82) 98),(R Z3912 u115 115)⟩,⟨Z600,(R u32 Z1503 32),(R (R Z2909 u119 119) u128 128),(R Z4012 u121 121)⟩,⟨Z778,(R u39 Z1867 39),Z3445,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1087 18),Z2289,Z3791⟩,⟨Z383,(R u18 Z1290 18),Z2700,Z3935⟩,⟨Z631,Z1545,(R u124 Z3003 124),(R (R Z4039 u91 91) u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1944 98),Z3496,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1135,(R u112 Z2357 112),Z3835⟩,⟨(R u65 Z446 65),Z1349,Z2761,Z3960⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z3220,Z4061⟩,⟨Z934,(R u112 Z2052 112),Z3572,Z934⟩⟩,⟨⟨(R Z272 u2 2),(R u32 Z1190 32),(R u63 Z2401 63),Z3882⟩,⟨Z522,Z1452,Z2804,Z3981⟩,⟨(R Z719 u80 80),Z1799,Z3323,(R Z4120 u107 107)⟩,⟨(R u82 Z997 82),Z2097,Z3632,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1057,(R Z2195 u59 59),Z3733⟩,⟨Z334,Z1239,(R (R Z2615 u55 55) u59 59),Z3917⟩,⟨(R Z612 u80 80),(R u32 Z1512 32),Z2922,Z4020⟩,⟨(R u32 Z783 32),Z1898,Z3456,(R Z4153 u115 115)⟩⟩,⟨⟨Z159,(R u18 Z1094 18),(R Z2302 u61 61),Z3803⟩,⟨(R Z403 u80 80),(R u18 Z1303 18),(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨Z637,(R u32 Z1617 32),(R u124 (R u123 Z3100 123) 124),(R (R Z4044 u91 91) u115 115)⟩,⟨(R u82 Z903 82),(R u39 Z1971 39),Z3521,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1154 u31 31) u55 55),Z2363,Z3847⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2776,(R Z3964 u91 91)⟩,⟨Z659,(R u98 Z1737 98),(R (R Z3225 u125 125) u128 128),Z4083⟩,⟨Z940,(R Z2060 u103 103),Z3579,Z940⟩⟩,⟨⟨Z302,(R u32 Z1197 32),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3886⟩,⟨Z529,(R (R Z1470 u31 31) u61 61),Z2872,(R Z3995 u107 107)⟩,⟨Z735,(R u34 Z1813 34),Z3328,Z4126⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3672,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,Z2232,Z3756⟩,⟨(R Z349 u103 103),Z1248,Z2647,Z3921⟩,⟨(R Z617 u80 80),(R u32 Z1516 32),(R (R Z2935 u59 59) u61 61),Z4027⟩,⟨(R u32 Z791 32),(R u34 Z1911 34),Z3464,Z4158⟩⟩,⟨⟨Z184,(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3817⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),(R (R Z2748 u119 119) u125 125),Z3945⟩,⟨Z645,(R u32 (R Z1627 u31 31) 32),Z3177,(R Z4049 u91 91)⟩,⟨(R u82 Z910 82),(R (R u39 Z1983 39) u55 55),Z3538,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1176 u95 95),(R u112 Z2369 112),Z3861⟩,⟨Z497,(R u32 Z1399 32),Z2782,Z3971⟩,⟨Z669,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3235 63),Z4095⟩,⟨Z970,Z2070,Z3596,Z970⟩⟩,⟨⟨(R u39 Z310 39),Z1205,Z2511,Z3899⟩,⟨Z543,(R Z1494 u95 95),(R Z2883 u55 55),Z4002⟩,⟨(R Z749 u31 31),(R u98 Z1839 98),Z3339,(R Z4130 u121 121)⟩,⟨Z1025,(R u34 Z2134 34),Z3684,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1076,(R u124 (R u112 Z2266 112) 124),Z3784⟩,⟨Z374,Z1267,(R Z2673 u60 60),Z3930⟩,⟨Z622,Z1532,Z2972,(R Z4031 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z3489,Z4164⟩⟩,⟨⟨Z194,(R u82 Z1120 82),Z2336,Z3829⟩,⟨(R u65 Z434 65),(R u82 Z1332 82),Z2753,(R Z3955 u115 115)⟩,⟨Z650,(R u32 (R Z1631 u31 31) 32),(R Z3198 u61 61),Z4057⟩,⟨Z917,(R u39 Z2015 39),Z3546,Z917⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1181 u95 95) u119 119),(R u63 Z2394 63),Z3874⟩,⟨Z512,(R u124 Z1436 124),Z2794,Z3976⟩,⟨Z692,(R u39 Z1764 39),(R u63 (R u32 Z3273 32) 63),(R Z4116 u107 107)⟩,⟨(R u18 Z981 18),Z2080,Z3615,(R u18 Z981 18)⟩⟩,⟨⟨Z317,Z1215,(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z588,(R (R Z1499 u95 95) u125 125),Z2901,Z4008⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u39 Z1854 39),Z3392,Z4143⟩,⟨Z1038,(R u98 Z2157 98),Z3704,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1048,Z2185,Z3722⟩,⟨Z329,(R Z1234 u96 96),(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨Z601,(R u32 Z1504 32),(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨Z779,(R u39 Z1868 39),Z3446,(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1088 18),(R Z2297 u61 61),Z3793⟩,⟨Z386,(R u18 Z1293 18),Z2706,Z3936⟩,⟨Z632,Z1546,(R u124 Z3004 124),(R Z4040 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1948 98),Z3498,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1141,(R u112 Z2358 112),Z3837⟩,⟨(R u65 Z447 65),Z1355,Z2762,Z3961⟩,⟨Z656,(R u34 (R Z1729 u2 2) 34),Z3221,(R Z4062 u121 121)⟩,⟨Z935,(R u112 Z2054 112),Z3574,Z935⟩⟩,⟨⟨Z287,(R u32 Z1191 32),(R u63 (R u39 Z2402 39) 63),Z3883⟩,⟨Z524,Z1453,Z2805,(R Z3983 u91 91)⟩,⟨(R Z720 u80 80),(R u34 Z1801 34),Z3324,(R (R Z4121 u107 107) u121 121)⟩,⟨(R u82 Z998 82),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3635,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1058,(R Z2196 u59 59),Z3735⟩,⟨Z340,Z1242,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨(R Z613 u80 80),(R u32 Z1513 32),Z2932,(R Z4023 u107 107)⟩,⟨(R u32 Z785 32),(R (R Z1900 u97 97) u103 103),Z3460,(R Z4154 u115 115)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1095 18),Z2311,Z3806⟩,⟨(R Z405 u80 80),(R u82 Z1316 82),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨Z638,(R u32 Z1618 32),(R u124 (R u123 Z3105 123) 124),(R Z4045 u91 91)⟩,⟨(R u82 Z906 82),(R u39 Z1976 39),Z3524,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1155 u31 31) u55 55),Z2365,Z3848⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),Z2778,Z3965⟩,⟨Z660,(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),Z4088⟩,⟨Z949,Z2064,Z3589,Z949⟩⟩,⟨⟨(R u39 Z307 39),(R u32 Z1199 32),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3895⟩,⟨Z531,(R (R Z1471 u31 31) u61 61),Z2875,(R Z3996 u107 107)⟩,⟨Z737,(R u98 Z1836 98),Z3333,(R Z4127 u115 115)⟩,⟨(R u82 Z1010 82),(R u34 Z2122 34),Z3680,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1070,(R (R Z2249 u48 48) u60 60),Z3763⟩,⟨Z353,Z1251,Z2653,(R Z3923 u91 91)⟩,⟨Z618,Z1519,(R (R Z2938 u59 59) u61 61),(R Z4028 u115 115)⟩,⟨(R u32 Z794 32),(R u34 Z1916 34),Z3465,(R Z4159 u121 121)⟩⟩,⟨⟨Z187,(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),(R Z2749 u119 119),(R Z3950 u107 107)⟩,⟨Z646,(R u32 (R Z1628 u31 31) 32),Z3194,Z4051⟩,⟨(R u82 Z912 82),(R (R u39 Z1984 39) u55 55),Z3540,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),(R u112 Z2370 112),Z3866⟩,⟨(R Z509 u66 66),(R u32 Z1400 32),Z2783,Z3973⟩,⟨Z671,(R u39 Z1751 39),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4097 u121 121)⟩,⟨(R u18 Z971 18),Z2074,Z3602,(R u18 Z971 18)⟩⟩,⟨⟨Z314,Z1211,Z2513,Z3900⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z1495 u95 95) u125 125),(R Z2884 u55 55),(R Z4005 u115 115)⟩,⟨(R Z750 u31 31),(R u98 Z1840 98),Z3341,Z4132⟩,⟨Z1027,(R u98 Z2145 98),Z3686,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),(R u112 Z2267 112),Z3786⟩,⟨Z377,(R (R Z1283 u91 91) u121 121),(R u124 Z2690 124),Z3932⟩,⟨Z624,Z1533,Z2975,Z4033⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),Z3491,(R Z4166 u121 121)⟩⟩,⟨⟨(R u1 Z195 1),Z1129,Z2337,Z3830⟩,⟨(R u65 Z437 65),(R u82 Z1334 82),Z2755,Z3956⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),(R Z3199 u61 61),Z4058⟩,⟨Z922,(R u39 Z2017 39),Z3550,Z922⟩⟩,⟨⟨Z249,Z1182,(R u63 (R u39 Z2396 39) 63),Z3875⟩,⟨Z516,(R u124 Z1440 124),Z2799,Z3977⟩,⟨Z695,(R u39 Z1765 39),Z3317,(R Z4117 u107 107)⟩,⟨(R u18 Z983 18),Z2083,Z3617,(R u18 Z983 18)⟩⟩,⟨⟨(R u39 Z318 39),Z1218,(R u34 (R u18 Z2557 18) 34),(R Z3907 u107 107)⟩,⟨Z590,Z1500,Z2904,Z4009⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u39 Z1855 39),Z3397,Z4144⟩,⟨Z1039,(R u98 Z2158 98),Z3706,Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
